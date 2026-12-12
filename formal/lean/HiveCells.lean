import EhrhartPartitions

namespace EhrhartCells

open HiveLocal HiveRigidity HiveTriangle HiveEhrhart

/-- At scale `d` the three vertices have integral lifts. A positively
    oriented projected minor ensures relative dimension exactly two. -/
structure HiveTriangleLift (n : Nat) (h : Height) (d : Nat) where
  degree_pos : 0 < d
  a : Fiber n h d
  b : Fiber n h d
  c : Fiber n h d
  p : Pt
  q : Pt
  independent : 0 < determinant (difference b.val a.val) (difference c.val a.val) p q

namespace HiveTriangleLift

variable {n : Nat} {h : Height} {d : Nat} (T : HiveTriangleLift n h d)

def delta : Int :=
  determinant (difference T.b.val T.a.val) (difference T.c.val T.a.val) T.p T.q

def modulus : Nat := d * T.delta.toNat

theorem delta_pos : 0 < T.delta := T.independent

theorem modulus_pos : 0 < T.modulus := Nat.mul_pos T.degree_pos (by have := T.delta_pos; omega)

theorem modulus_cast : (T.modulus : Int) = (d : Int) * T.delta := by
  simp only [modulus, Int.natCast_mul, Int.toNat_of_nonneg (Int.le_of_lt T.delta_pos)]

def row (x : Pt) : Row := (T.a.val x, T.b.val x, T.c.val x)

def cone : Cone := ⟨d, T.degree_pos, T.modulus, T.modulus_pos, (hiveSites n).map T.row⟩

private def centered (t : Int) (y : Height) : Height :=
  fun p => (d : Int) * y p - t * T.a.val p

/-- Cramer's rule with the fixed positive denominator `d * delta`. -/
def coordinates (t : Int) (y : Height) : Row :=
  let j := determinant (T.centered t y) (difference T.c.val T.a.val) T.p T.q
  let k := determinant (difference T.b.val T.a.val) (T.centered t y) T.p T.q
  (T.delta * t - j - k, j, k)

def rowTotal (r : Row) : Int := r.1 + r.2.1 + r.2.2

def sumVertices (r : Row) : Height := vertexSum T.a.val T.b.val T.c.val r.1 r.2.1 r.2.2

def InPlane (t : Int) (y : Height) : Prop :=
  ∀ p, (T.modulus : Int) * y p = T.sumVertices (T.coordinates t y) p

def signedLower (F : Facets) (r : Row) : Prop :=
  (if F.1 then 0 < r.1 else 0 ≤ r.1) ∧
  (if F.2.1 then 0 < r.2.1 else 0 ≤ r.2.1) ∧
  (if F.2.2 then 0 < r.2.2 else 0 ≤ r.2.2)

def InCell (F : Facets) (t : Int) (y : Height) : Prop :=
  T.InPlane t y ∧ signedLower F (T.coordinates t y)

abbrev GeometricCell (F : Facets) (t : Nat) := {y : Fiber n h t // T.InCell F t y.val}

def castWeights (u : Weights) : Row := (u.1, u.2.1, u.2.2)

theorem coordinates_total (t : Int) (y : Height) :
    rowTotal (T.coordinates t y) = T.delta * t := by
  simp only [rowTotal, coordinates]
  omega

theorem combination_minor_left (u v : Height) (p q : Pt) (a b : Int) :
    determinant (combination u v a b) v p q = a * determinant u v p q := by
  simp only [determinant, combination, Int.add_mul, Int.mul_sub, Int.mul_assoc]
  rw [Int.mul_comm (v p) (v q)]
  omega

theorem combination_minor_right (u v : Height) (p q : Pt) (a b : Int) :
    determinant u (combination u v a b) p q = b * determinant u v p q := by
  simp only [determinant, combination, Int.mul_add, Int.mul_sub]
  rw [Int.mul_left_comm (u p) a, Int.mul_left_comm (u q) a,
    Int.mul_left_comm (u p) b, Int.mul_left_comm (u q) b, Int.mul_comm (u p) (u q)]
  omega

private theorem det_scale_left (u v : Height) (p q : Pt) (a : Int) :
    determinant (fun x => a * u x) v p q = a * determinant u v p q := by
  simp only [determinant, Int.mul_assoc, Int.mul_sub]

private theorem det_scale_right (u v : Height) (p q : Pt) (a : Int) :
    determinant u (fun x => a * v x) p q = a * determinant u v p q := by
  simp only [determinant, Int.mul_left_comm (u p), Int.mul_left_comm (u q), Int.mul_sub]

theorem coordinates_of_representation {y : Height} {t m : Int} {r : Row}
    (grade : (d : Int) * rowTotal r = m * t)
    (eq : ∀ p, m * y p = T.sumVertices r p) :
    m * (T.coordinates t y).1 = (T.modulus : Int) * r.1 ∧
      m * (T.coordinates t y).2.1 = (T.modulus : Int) * r.2.1 ∧
      m * (T.coordinates t y).2.2 = (T.modulus : Int) * r.2.2 := by
  have centered_eq :
      (fun p => m * T.centered t y p) =
        combination (difference T.b.val T.a.val) (difference T.c.val T.a.val)
          ((d : Int) * r.2.1) ((d : Int) * r.2.2) := by
    have grade' : (d : Int) * r.1 + (d : Int) * r.2.1 + (d : Int) * r.2.2 = m * t := by
      simpa only [rowTotal, Int.mul_add] using grade
    apply (barycentric_recenter_iff grade').mp
    funext x
    rw [Int.mul_left_comm m (d : Int), eq x]
    simp only [sumVertices, vertexSum, Int.mul_add, Int.mul_assoc]
  have left := congrArg (fun x => determinant x (difference T.c.val T.a.val) T.p T.q) centered_eq
  have right := congrArg (fun x => determinant (difference T.b.val T.a.val) x T.p T.q) centered_eq
  simp only [combination_minor_left] at left
  simp only [combination_minor_right] at right
  have j : m * (T.coordinates t y).2.1 = (T.modulus : Int) * r.2.1 := by
    change determinant (fun p => m * T.centered t y p) (difference T.c.val T.a.val) T.p T.q =
      ((d : Int) * r.2.1) * T.delta at left
    rw [det_scale_left] at left
    change m * determinant (T.centered t y) (difference T.c.val T.a.val) T.p T.q =
      (T.modulus : Int) * r.2.1
    rw [left, modulus_cast]
    ac_rfl
  have k : m * (T.coordinates t y).2.2 = (T.modulus : Int) * r.2.2 := by
    change determinant (difference T.b.val T.a.val) (fun p => m * T.centered t y p) T.p T.q =
      ((d : Int) * r.2.2) * T.delta at right
    rw [det_scale_right] at right
    change m * determinant (difference T.b.val T.a.val) (T.centered t y) T.p T.q =
      (T.modulus : Int) * r.2.2
    rw [right, modulus_cast]
    ac_rfl
  have sum := congrArg (fun x => m * x) (T.coordinates_total t y)
  have rg : m * (T.delta * t) = (T.modulus : Int) * rowTotal r := by
    rw [Int.mul_left_comm m T.delta, ← grade, modulus_cast, ← Int.mul_assoc,
      Int.mul_comm T.delta (d : Int)]
  simp only [rowTotal, Int.mul_add, rg] at sum
  exact ⟨by omega, j, k⟩

theorem plane_of_representation {y : Height} {t m : Int} {r : Row} (hm : m ≠ 0)
    (grade : (d : Int) * rowTotal r = m * t)
    (eq : ∀ p, m * y p = T.sumVertices r p) : T.InPlane t y := by
  obtain ⟨i, j, k⟩ := T.coordinates_of_representation grade eq
  intro p
  apply Int.eq_of_mul_eq_mul_left hm
  rw [Int.mul_left_comm m (T.modulus : Int), eq p]
  simp only [sumVertices, vertexSum, Int.mul_add, ← Int.mul_assoc, i, j, k]

theorem signedLower_cast (F : Facets) (u : Weights) :
    signedLower F (castWeights u) ↔ lower F u := by
  have one (b : Bool) (x : Nat) :
      (if b then 0 < (x : Int) else 0 ≤ (x : Int)) ↔ offset b ≤ x := by
    cases b <;> simp [offset] <;> omega
  exact and_congr (one F.1 u.1) (and_congr (one F.2.1 u.2.1) (one F.2.2 u.2.2))

/-- Arbitrary positive denominators and the fixed Cramer denominator
    describe the same half-open triangle. -/
theorem mem_of_rational_weights {F : Facets} {t : Int} {y : Height} :
    T.InCell F t y ↔
      ∃ (m : Int) (r : Row), 0 < m ∧ signedLower F r ∧
        (d : Int) * rowTotal r = m * t ∧ ∀ p, m * y p = T.sumVertices r p := by
  constructor
  · rintro ⟨plane, signs⟩
    refine ⟨T.modulus, T.coordinates t y, by have := T.modulus_pos; omega, signs, ?_, plane⟩
    rw [T.coordinates_total, T.modulus_cast, Int.mul_assoc]
  · rintro ⟨m, r, hm, signs, grade, eq⟩
    obtain ⟨i, j, k⟩ := T.coordinates_of_representation grade eq
    have positive : (0 : Int) < T.modulus := by have := T.modulus_pos; omega
    refine ⟨T.plane_of_representation (Int.ne_of_gt hm) grade eq, ?_⟩
    have transfer (b : Bool) (x z : Int) (he : m * x = (T.modulus : Int) * z)
        (sign : if b then 0 < z else 0 ≤ z) : if b then 0 < x else 0 ≤ x := by
      cases b
      · have prod : 0 ≤ m * x := by
          rw [he]
          exact Int.mul_nonneg (Int.le_of_lt positive) sign
        exact Int.nonneg_of_mul_nonneg_left (by rwa [Int.mul_comm]) hm
      · have prod : 0 < m * x := by rw [he]; exact Int.mul_pos positive sign
        change 0 < x
        apply Classical.byContradiction
        intro hx
        have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hm) (show x ≤ 0 by omega)
        omega
    exact ⟨transfer F.1 _ _ i signs.1, transfer F.2.1 _ _ j signs.2.1,
      transfer F.2.2 _ _ k signs.2.2⟩

private theorem grade_cast {t : Nat} {u : Weights} :
    T.cone.degree * total u = T.cone.modulus * t ↔
      (d : Int) * rowTotal (castWeights u) = (T.modulus : Int) * t := by
  change d * (u.1 + u.2.1 + u.2.2) = T.modulus * t ↔
    (d : Int) * ((u.1 : Int) + u.2.1 + u.2.2) = (T.modulus : Int) * t
  exact_mod_cast (Iff.rfl : d * (u.1 + u.2.1 + u.2.2) = T.modulus * t ↔
    d * (u.1 + u.2.1 + u.2.2) = T.modulus * t)

private theorem dot_rim {t : Nat} {u : Weights}
    (grade : T.cone.degree * total u = T.cone.modulus * t) {p : Pt} (outside : ¬ Interior n p) :
    dot (T.row p) u = (T.modulus : Int) * scaled t h p := by
  have grade' := (T.grade_cast).mp grade
  calc
    _ = ((d : Int) * rowTotal (castWeights u)) * h p := by
      simp only [dot, row, T.a.property.2 p outside, T.b.property.2 p outside,
        T.c.property.2 p outside, scaled, castWeights, rowTotal, Int.mul_add, Int.add_mul]
      ac_rfl
    _ = _ := by rw [grade', scaled, Int.mul_assoc]

theorem slack_of_representation {y : Height} {m : Int} {r : Row}
    (eq : ∀ p, m * y p = T.sumVertices r p) (e : Segment) :
    m * rh y e = r.1 * rh T.a.val e + r.2.1 * rh T.b.val e + r.2.2 * rh T.c.val e := by
  have es := eq e.src
  have ed := eq e.dst
  have e₁ := eq e.tips.1
  have e₂ := eq e.tips.2
  simp only [sumVertices, vertexSum] at es ed e₁ e₂
  simp only [rh, slack, Int.mul_sub, Int.mul_add]
  omega

private theorem hive_of_representation {t : Nat} {y : Height} {r : Weights}
    (grade : T.cone.degree * total r = T.cone.modulus * t)
    (eq : ∀ p, (T.modulus : Int) * y p = dot (T.row p) r) :
    Feasible n y ∧ ∀ p, ¬ Interior n p → y p = scaled t h p := by
  have positive : (0 : Int) < T.modulus := by have := T.modulus_pos; omega
  constructor
  · intro e dom
    have repr (p : Pt) : (T.modulus : Int) * y p = T.sumVertices (castWeights r) p := by
      simpa only [sumVertices, vertexSum, castWeights, dot, row, Int.mul_comm] using eq p
    have slack_eq := T.slack_of_representation repr e
    simp only [castWeights] at slack_eq
    have nonnegative : 0 ≤ (T.modulus : Int) * rh y e := by
      rw [slack_eq]
      exact Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by omega) (T.a.property.1 e dom))
        (Int.mul_nonneg (by omega) (T.b.property.1 e dom)))
        (Int.mul_nonneg (by omega) (T.c.property.1 e dom))
    exact Int.nonneg_of_mul_nonneg_left (by rwa [Int.mul_comm]) positive
  · intro p outside
    exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt positive) ((eq p).trans (T.dot_rim grade outside))

private theorem all_rows_integral {t : Nat} {u : Weights} (hu : T.cone.slice t u) (p : Pt) :
    (T.modulus : Int) ∣ dot (T.row p) u := by
  by_cases inside : Interior n p
  · have board : Inside n p := by
      obtain ⟨x, y⟩ := p
      simp only [Inside, Interior] at inside ⊢
      omega
    exact hu.1 _ (List.mem_map.mpr ⟨p, mem_hiveSites board, rfl⟩)
  · rw [T.dot_rim hu.2 inside]
    exact Int.dvd_mul_right ..

def realize {F : Facets} {t : Nat} (u : Cell T.cone F t) : GeometricCell T F t := by
  let y : Height := fun p => dot (T.row p) u.val / (T.modulus : Int)
  have eq (p : Pt) : (T.modulus : Int) * y p = dot (T.row p) u.val :=
    Int.mul_ediv_cancel_of_dvd (T.all_rows_integral u.property.1 p)
  refine ⟨⟨y, T.hive_of_representation u.property.1.2 eq⟩, ?_⟩
  apply (T.mem_of_rational_weights).mpr
  refine ⟨T.modulus, castWeights u.val, by have := T.modulus_pos; omega,
    (signedLower_cast F u.val).mpr u.property.2, ?_, ?_⟩
  · exact (T.grade_cast).mp u.property.1.2
  · intro p
    simpa [sumVertices, vertexSum, row, dot, castWeights, Int.mul_comm] using eq p

theorem realize_value {F : Facets} {t : Nat} (u : Cell T.cone F t) (p : Pt) :
    (T.realize u).val.val p = dot (T.row p) u.val / (T.modulus : Int) := rfl

theorem realize_coordinates {F : Facets} {t : Nat} (u : Cell T.cone F t) :
    T.coordinates (t : Int) (T.realize u).val.val = castWeights u.val := by
  have eq (p : Pt) : (T.modulus : Int) * (T.realize u).val.val p =
      T.sumVertices (castWeights u.val) p := by
    rw [realize_value, Int.mul_ediv_cancel_of_dvd (T.all_rows_integral u.property.1 p)]
    simp [dot, row, sumVertices, vertexSum, castWeights, Int.mul_comm]
  have grade : (d : Int) * rowTotal (castWeights u.val) = (T.modulus : Int) * t := by
    exact (T.grade_cast).mp u.property.1.2
  obtain ⟨a, b, c⟩ := T.coordinates_of_representation grade eq
  have nz : (T.modulus : Int) ≠ 0 := by have := T.modulus_pos; omega
  exact Prod.ext (Int.eq_of_mul_eq_mul_left nz a)
    (Prod.ext (Int.eq_of_mul_eq_mul_left nz b) (Int.eq_of_mul_eq_mul_left nz c))

private theorem castWeights_injective {u v : Weights} (eq : castWeights u = castWeights v) :
    u = v := by
  obtain ⟨a, b, c⟩ := u
  obtain ⟨x, y, z⟩ := v
  simp only [castWeights, Prod.mk.injEq] at eq ⊢
  exact ⟨by omega, by omega, by omega⟩

theorem realize_injective {F : Facets} {t : Nat} {u v : Cell T.cone F t}
    (eq : T.realize u = T.realize v) : u = v := by
  apply Subtype.ext
  apply castWeights_injective
  rw [← T.realize_coordinates u, ← T.realize_coordinates v, eq]

theorem realize_surjective {F : Facets} {t : Nat} (x : GeometricCell T F t) :
    ∃ u : Cell T.cone F t, T.realize u = x := by
  let r := T.coordinates (t : Int) x.val.val
  let u : Weights := (r.1.toNat, r.2.1.toNat, r.2.2.toNat)
  have nonneg (b : Bool) (z : Int) (s : if b then 0 < z else 0 ≤ z) : 0 ≤ z := by
    cases b
    · exact s
    · exact Int.le_of_lt s
  have casts : castWeights u = r := by
    simp only [u, castWeights, Int.toNat_of_nonneg (nonneg F.1 r.1 x.property.2.1),
      Int.toNat_of_nonneg (nonneg F.2.1 r.2.1 x.property.2.2.1),
      Int.toNat_of_nonneg (nonneg F.2.2 r.2.2 x.property.2.2.2)]
  have eq (p : Pt) : (T.modulus : Int) * x.val.val p = dot (T.row p) u := by
    have plane := x.property.1 p
    rw [← show r = T.coordinates (t : Int) x.val.val from rfl, ← casts] at plane
    simpa [sumVertices, vertexSum, castWeights, dot, row, Int.mul_comm] using plane
  have grade : (d : Int) * rowTotal (castWeights u) = (T.modulus : Int) * t := by
    rw [casts, T.coordinates_total, T.modulus_cast, Int.mul_assoc]
  have all : T.cone.integral u := by
    intro w mem
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨x.val.val p, (eq p).symm⟩
  let value : Cell T.cone F t := ⟨u, ⟨all, (T.grade_cast).mpr grade⟩,
    (signedLower_cast F u).mp (casts.symm ▸ x.property.2)⟩
  refine ⟨value, Subtype.ext (Subtype.ext (funext fun p => ?_))⟩
  rw [realize_value]
  apply Int.eq_of_mul_eq_mul_left (show (T.modulus : Int) ≠ 0 by have := T.modulus_pos; omega)
  rw [Int.mul_ediv_cancel_of_dvd (T.all_rows_integral value.property.1 p)]
  exact (eq p).symm

def lattice_bijection (F : Facets) (t : Nat) :
    Bijection (Cell T.cone F t) (GeometricCell T F t) :=
  ⟨T.realize, fun _ _ => T.realize_injective, T.realize_surjective⟩

def combineRows (x y : Row) (a b : Int) : Row :=
  (a * x.1 + b * y.1, a * x.2.1 + b * y.2.1, a * x.2.2 + b * y.2.2)

theorem coordinates_linear (s t a b : Int) (x y : Height) :
    T.coordinates (a * s + b * t) (combination x y a b) =
      combineRows (T.coordinates s x) (T.coordinates t y) a b := by
  have lin : T.centered (a * s + b * t) (combination x y a b) =
      combination (T.centered s x) (T.centered t y) a b := by
    funext p
    simp only [centered, combination, Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_assoc,
      Int.mul_left_comm (d : Int) a, Int.mul_left_comm (d : Int) b]
    omega
  have left (v : Height) : determinant (combination (T.centered s x) (T.centered t y) a b) v
      T.p T.q = a * determinant (T.centered s x) v T.p T.q +
        b * determinant (T.centered t y) v T.p T.q := by
    simp only [determinant, combination, Int.add_mul, Int.mul_sub, Int.mul_assoc]
    omega
  have right (v : Height) : determinant v (combination (T.centered s x) (T.centered t y) a b)
      T.p T.q = a * determinant v (T.centered s x) T.p T.q +
        b * determinant v (T.centered t y) T.p T.q := by
    simp only [determinant, combination, Int.mul_add, Int.mul_sub,
      Int.mul_left_comm (v T.p) a, Int.mul_left_comm (v T.p) b,
      Int.mul_left_comm (v T.q) a, Int.mul_left_comm (v T.q) b]
    omega
  apply Prod.ext
  · simp only [coordinates, combineRows, lin, left, right, Int.mul_add, Int.mul_sub,
      Int.mul_left_comm T.delta a, Int.mul_left_comm T.delta b]
    omega
  · simp only [coordinates, combineRows, lin, left, right]

private theorem sumVertices_linear (x y : Row) (a b : Int) (p : Pt) :
    T.sumVertices (combineRows x y a b) p =
      a * T.sumVertices x p + b * T.sumVertices y p := by
  simp only [sumVertices, vertexSum, combineRows, Int.add_mul, Int.mul_add, Int.mul_assoc]
  ac_rfl

theorem inPlane_combine_iff {s t a b : Int} {x y : Height}
    (ha : a ≠ 0) (hy : T.InPlane t y) :
    T.InPlane (a * s + b * t) (combination x y a b) ↔ T.InPlane s x := by
  simp only [InPlane, coordinates_linear, sumVertices_linear, combination, Int.mul_add,
    Int.mul_left_comm (T.modulus : Int) a, Int.mul_left_comm (T.modulus : Int) b]
  constructor
  · intro eq p
    apply Int.eq_of_mul_eq_mul_left ha
    have atP := eq p
    rw [hy p] at atP
    omega
  · intro eq p
    rw [eq p, hy p]

theorem projection_injective {t : Int} {x y : Height} (hx : T.InPlane t x) (hy : T.InPlane t y)
    (p : x T.p = y T.p) (q : x T.q = y T.q) : x = y := by
  have same : T.coordinates t x = T.coordinates t y := by
    simp only [coordinates, determinant, centered, p, q]
  funext s
  apply Int.eq_of_mul_eq_mul_left (show (T.modulus : Int) ≠ 0 by have := T.modulus_pos; omega)
  rw [hx s, hy s, same]

theorem inCell_scale_iff {t m : Int} {y : Height} {F : Facets} (hm : 0 < m) :
    T.InCell F (m * t) (fun p => m * y p) ↔ T.InCell F t y := by
  have hscale : combination y y m 0 = fun p => m * y p := by
    funext p
    simp [combination]
  have coords : T.coordinates (m * t) (fun p => m * y p) =
      combineRows (T.coordinates t y) (T.coordinates t y) m 0 := by
    simpa only [Int.zero_mul, Int.add_zero, hscale] using T.coordinates_linear t t m 0 y y
  unfold InCell
  apply and_congr
  · simp only [InPlane, coords, sumVertices_linear, Int.zero_mul, Int.add_zero,
      Int.mul_left_comm (T.modulus : Int) m]
    exact ⟨fun h p => Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hm) (h p), fun h p => by rw [h p]⟩
  · have sign (b : Bool) (x : Int) :
        (if b then 0 < m * x else 0 ≤ m * x) ↔ if b then 0 < x else 0 ≤ x := by
      cases b
      · change 0 ≤ m * x ↔ 0 ≤ x
        exact ⟨fun hp => Int.nonneg_of_mul_nonneg_left (by rwa [Int.mul_comm]) hm,
          Int.mul_nonneg (Int.le_of_lt hm)⟩
      · change 0 < m * x ↔ 0 < x
        refine ⟨fun hp => Classical.byContradiction fun nonpos => ?_, Int.mul_pos hm⟩
        have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hm) (show x ≤ 0 by omega)
        omega
    simp only [coords, signedLower, combineRows, Int.zero_mul, Int.add_zero, sign]

end HiveTriangleLift

end EhrhartCells

#print axioms EhrhartCells.HiveTriangleLift.coordinates_of_representation
#print axioms EhrhartCells.HiveTriangleLift.mem_of_rational_weights
#print axioms EhrhartCells.HiveTriangleLift.realize_coordinates
#print axioms EhrhartCells.HiveTriangleLift.lattice_bijection
#print axioms EhrhartCells.HiveTriangleLift.coordinates_linear
#print axioms EhrhartCells.HiveTriangleLift.inPlane_combine_iff
#print axioms EhrhartCells.HiveTriangleLift.projection_injective
#print axioms EhrhartCells.HiveTriangleLift.inCell_scale_iff

