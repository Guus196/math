import PlanarTriangulation

namespace EhrhartCells.Homogeneous

open HiveLocal

/-- A row `(q,u,v)` of positive height represents the point `(u/q,v/q)`. -/
def scale (k : Int) (p : Row) : Row := (k * p.1, k * p.2.1, k * p.2.2)

def add (p x : Row) : Row := (p.1 + x.1, p.2.1 + x.2.1, p.2.2 + x.2.2)

def blend (a b c r : Row) : Row :=
  add (add (scale r.1 a) (scale r.2.1 b)) (scale r.2.2 c)

def slack (r p : Row) : Int := p.1 * r.1 + p.2.1 * r.2.1 + p.2.2 * r.2.2

def det (a b c : Row) : Int :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) +
  a.2.1 * (b.2.2 * c.1 - b.1 * c.2.2) +
  a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

macro "homogeneous_ring" : tactic =>
  `(tactic| ((try simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul,
      Int.mul_neg, Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero]) <;>
      (try simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]) <;> omega))

theorem slack_scale (r p : Row) (k : Int) : slack r (scale k p) = k * slack r p := by
  simp only [slack, scale]
  homogeneous_ring

theorem slack_add (r p x : Row) : slack r (add p x) = slack r p + slack r x := by
  simp only [slack, add]
  homogeneous_ring

theorem slack_edge (r a b : Row) (k l : Int) :
    slack r (add (scale k a) (scale l b)) = k * slack r a + l * slack r b := by
  rw [slack_add, slack_scale, slack_scale]

theorem slack_blend (r a b c w : Row) :
    slack r (blend a b c w) = w.1 * slack r a + w.2.1 * slack r b + w.2.2 * slack r c := by
  simp only [blend, slack_add, slack_scale]

theorem det_cycle (a b c : Row) : det b c a = det a b c := by
  simp only [det]
  homogeneous_ring

theorem det_scale (a b c : Row) (j k l : Int) :
    det (scale j a) (scale k b) (scale l c) = (j * k * l) * det a b c := by
  simp only [det, scale]
  homogeneous_ring

theorem det_equal_height (d : Int) (a b c : Pt) :
    det (d, a.1, a.2) (d, b.1, b.2) (d, c.1, c.2) = d * turn a b c := by
  simp only [det, turn]
  homogeneous_ring

def cramer (a b c p : Row) : Row := (det p b c, det a p c, det a b p)

theorem cramer_scale (a b c p : Row) (m : Int) :
    cramer a b c (scale m p) = scale m (cramer a b c p) := by
  simp only [cramer, scale, det]
  congr 2 <;> homogeneous_ring

theorem cramer_add (a b c p x : Row) :
    cramer a b c (add p x) = add (cramer a b c p) (cramer a b c x) := by
  apply Prod.ext
  · simp only [cramer, add, det]
    homogeneous_ring
  · apply Prod.ext <;> simp only [cramer, add, det] <;> homogeneous_ring

theorem cramer_blend (a b c w : Row) :
    cramer a b c (blend a b c w) = scale (det a b c) w := by
  simp only [cramer, blend, scale, add, det]
  congr 2 <;> homogeneous_ring

theorem blend_cramer (a b c p : Row) :
    blend a b c (cramer a b c p) = scale (det a b c) p := by
  simp only [cramer, blend, scale, add, det]
  congr 2 <;> homogeneous_ring

/-- Shared sign convention for closed triangles and open interiors. -/
def Coeff (strict : Bool) (z : Int) : Prop := if strict then 0 < z else 0 ≤ z

def Signs (strict : Bool) (w : Row) : Prop :=
  Coeff strict w.1 ∧ Coeff strict w.2.1 ∧ Coeff strict w.2.2

theorem coeff_mul_iff {strict : Bool} {k z : Int} (hk : 0 < k) :
    Coeff strict (k * z) ↔ Coeff strict z := by
  cases strict
  · change 0 ≤ k * z ↔ 0 ≤ z
    constructor
    · intro h
      exact Int.le_of_mul_le_mul_left (by simpa only [Int.mul_zero] using h : k * 0 ≤ k * z) hk
    · exact Int.mul_nonneg (Int.le_of_lt hk)
  · change 0 < k * z ↔ 0 < z
    constructor
    · intro h
      exact Int.lt_of_mul_lt_mul_left (by simpa only [Int.mul_zero] using h : k * 0 < k * z)
        (Int.le_of_lt hk)
    · exact Int.mul_pos hk

theorem signs_scale_iff {strict : Bool} {k : Int} {w : Row} (hk : 0 < k) :
    Signs strict (scale k w) ↔ Signs strict w := by
  simp only [Signs, scale, coeff_mul_iff hk]

structure Triangle where
  a : Row
  b : Row
  c : Row
  a_pos : 0 < a.1
  b_pos : 0 < b.1
  c_pos : 0 < c.1
  oriented : 0 < det a b c

namespace Triangle

def Member (T : Triangle) (strict : Bool) (p : Row) : Prop :=
  Signs strict (cramer T.a T.b T.c p)

instance (T : Triangle) (strict : Bool) (p : Row) : Decidable (T.Member strict p) := by
  cases strict
  · exact inferInstanceAs (Decidable (0 ≤ det p T.b T.c ∧ 0 ≤ det T.a p T.c ∧ 0 ≤ det T.a T.b p))
  · exact inferInstanceAs (Decidable (0 < det p T.b T.c ∧ 0 < det T.a p T.c ∧ 0 < det T.a T.b p))

def Valid (T : Triangle) (r : Row) : Prop :=
  0 ≤ slack r T.a ∧ 0 ≤ slack r T.b ∧ 0 ≤ slack r T.c

theorem member_iff_blend (T : Triangle) (strict : Bool) (p : Row) :
    T.Member strict p ↔
      ∃ (m : Int) (w : Row), 0 < m ∧ Signs strict w ∧
        blend T.a T.b T.c w = scale m p := by
  constructor
  · intro hm
    exact ⟨det T.a T.b T.c, cramer T.a T.b T.c p, T.oriented, hm, blend_cramer ..⟩
  · rintro ⟨m, w, hm, hw, eq⟩
    have same := congrArg (cramer T.a T.b T.c) eq
    rw [cramer_blend, cramer_scale] at same
    have h := (signs_scale_iff T.oriented).mpr hw
    rw [same] at h
    exact (signs_scale_iff hm).mp h

theorem slack_nonneg (T : Triangle) (r p : Row) (valid : T.Valid r)
    (mem : T.Member false p) : 0 ≤ slack r p := by
  obtain ⟨m, w, hm, hw, eq⟩ := (T.member_iff_blend false p).mp mem
  have h := congrArg (slack r) eq
  rw [slack_blend, slack_scale] at h
  have h₁ := Int.mul_nonneg hw.1 valid.1
  have h₂ := Int.mul_nonneg hw.2.1 valid.2.1
  have h₃ := Int.mul_nonneg hw.2.2 valid.2.2
  exact (coeff_mul_iff (strict := false) hm).mp (by change 0 ≤ m * slack r p; omega)

theorem slack_nonpos (T : Triangle) (r p : Row)
    (ha : slack r T.a ≤ 0) (hb : slack r T.b ≤ 0) (hc : slack r T.c ≤ 0)
    (mem : T.Member false p) : slack r p ≤ 0 := by
  obtain ⟨m, w, hm, hw, eq⟩ := (T.member_iff_blend false p).mp mem
  have h := congrArg (slack r) eq
  rw [slack_blend, slack_scale] at h
  have h₁ := Int.mul_nonpos_of_nonneg_of_nonpos hw.1 ha
  have h₂ := Int.mul_nonpos_of_nonneg_of_nonpos hw.2.1 hb
  have h₃ := Int.mul_nonpos_of_nonneg_of_nonpos hw.2.2 hc
  apply Int.le_of_mul_le_mul_left (a := m) _ hm
  rw [Int.mul_zero]
  omega

def cycle (T : Triangle) : Triangle :=
  ⟨T.b, T.c, T.a, T.b_pos, T.c_pos, T.a_pos, by rw [det_cycle]; exact T.oriented⟩

theorem cycle_member_iff (T : Triangle) (strict : Bool) (p : Row) :
    T.cycle.Member strict p ↔ T.Member strict p := by
  change (Coeff strict (det p T.c T.a) ∧ Coeff strict (det T.b p T.a) ∧
    Coeff strict (det T.b T.c p)) ↔
    (Coeff strict (det p T.b T.c) ∧ Coeff strict (det T.a p T.c) ∧
    Coeff strict (det T.a T.b p))
  rw [det_cycle T.a p T.c, det_cycle T.a T.b p, det_cycle p T.b T.c]
  exact ⟨fun ⟨b, c, a⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨b, c, a⟩⟩

theorem cycle_valid_iff (T : Triangle) (r : Row) : T.cycle.Valid r ↔ T.Valid r :=
  ⟨fun ⟨b, c, a⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨b, c, a⟩⟩

end Triangle

def Separated (T U : Triangle) : Prop :=
  ∀ p : Row, T.Member true p → U.Member true p → False

end EhrhartCells.Homogeneous

#print axioms EhrhartCells.Homogeneous.cramer_blend
#print axioms EhrhartCells.Homogeneous.blend_cramer
#print axioms EhrhartCells.Homogeneous.Triangle.member_iff_blend

