import HomogeneousTriangles

namespace EhrhartCells.Homogeneous

open HiveLocal

def cellFacets (strict : Bool) : Facets := if strict then allOpen else allClosed

private theorem signs_iff (strict : Bool) (w : Row) :
    Signs strict w ↔ HiveTriangleLift.signedLower (cellFacets strict) w := by
  cases strict <;> rfl

private theorem planar_member_iff {rows : List Row} {d : Nat} (T : Triangle)
    (S : PlanarTriangle rows d)
    (a : T.a = ((d : Int), S.a.1, S.a.2))
    (b : T.b = ((d : Int), S.b.1, S.b.2))
    (c : T.c = ((d : Int), S.c.1, S.c.2))
    (strict : Bool) (q : Nat) (u v : Int) :
    T.Member strict ((q : Int), u, v) ↔ S.InCell (cellFacets strict) q u v := by
  have coord (w : Row) :
      blend T.a T.b T.c w =
        ((d : Int) * HiveTriangleLift.rowTotal w, S.weightedX w, S.weightedY w) := by
    rw [a, b, c]
    apply Prod.ext
    · simp only [blend, add, scale, HiveTriangleLift.rowTotal]
      homogeneous_ring
    · rfl
  rw [T.member_iff_blend]
  constructor
  · rintro ⟨m, w, hm, hw, eq⟩
    rw [coord, scale] at eq
    exact ⟨m, w, hm, (signs_iff strict w).mp hw,
      congrArg Prod.fst eq, (congrArg (fun z : Row => z.2.1) eq).symm,
      (congrArg (fun z : Row => z.2.2) eq).symm⟩
  · rintro ⟨m, w, hm, hw, height, x, y⟩
    refine ⟨m, w, hm, (signs_iff strict w).mpr hw, ?_⟩
    rw [coord, scale]
    exact Prod.ext height (Prod.ext x.symm y.symm)

namespace Triangle

private def rescale (T : Triangle) {i j k : Int} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    Triangle where
  a := scale i T.a
  b := scale j T.b
  c := scale k T.c
  a_pos := Int.mul_pos hi T.a_pos
  b_pos := Int.mul_pos hj T.b_pos
  c_pos := Int.mul_pos hk T.c_pos
  oriented := by rw [det_scale]; exact Int.mul_pos (Int.mul_pos (Int.mul_pos hi hj) hk) T.oriented

private theorem cramer_rescale (a b c p : Row) (i j k : Int) :
    cramer (scale i a) (scale j b) (scale k c) p =
      ((j * k) * det p b c, (i * k) * det a p c, (i * j) * det a b p) := by
  apply Prod.ext
  · simp only [cramer, scale, det]
    homogeneous_ring
  · apply Prod.ext <;> simp only [cramer, scale, det] <;> homogeneous_ring

private theorem rescale_member_iff (T : Triangle) {i j k : Int}
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (strict : Bool) (p : Row) :
    (T.rescale hi hj hk).Member strict p ↔ T.Member strict p := by
  change Signs strict (cramer (scale i T.a) (scale j T.b) (scale k T.c) p) ↔
    Signs strict (cramer T.a T.b T.c p)
  rw [cramer_rescale]
  simp only [Signs,
    coeff_mul_iff (Int.mul_pos hi hj), coeff_mul_iff (Int.mul_pos hi hk),
    coeff_mul_iff (Int.mul_pos hj hk), cramer]

private theorem rescale_valid (T : Triangle) {i j k : Int}
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (r : Row) (valid : T.Valid r) :
    (T.rescale hi hj hk).Valid r := by
  simp only [Valid, rescale, slack_scale]
  exact ⟨Int.mul_nonneg (Int.le_of_lt hi) valid.1,
    Int.mul_nonneg (Int.le_of_lt hj) valid.2.1,
    Int.mul_nonneg (Int.le_of_lt hk) valid.2.2⟩

private theorem height_eq {p : Row} {d : Nat} (positive : 0 < p.1) (dvd : p.1.toNat ∣ d) :
    (scale ((d / p.1.toNat : Nat) : Int) p).1 = (d : Int) := by
  have eq := congrArg (fun n : Nat => (n : Int)) (Nat.div_mul_cancel dvd)
  simpa only [Int.natCast_mul, Int.toNat_of_nonneg (Int.le_of_lt positive)] using eq

private theorem multiplier_pos {p : Row} {d : Nat} (hd : 0 < d)
    (hp : 0 < p.1) (dvd : p.1.toNat ∣ d) : 0 < ((d / p.1.toNat : Nat) : Int) := by
  have h := height_eq hp dvd
  change ((d / p.1.toNat : Nat) : Int) * p.1 = (d : Int) at h
  by_cases positive : 0 < ((d / p.1.toNat : Nat) : Int)
  · exact positive
  · have nonpos := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hp)
      (show ((d / p.1.toNat : Nat) : Int) ≤ 0 by omega)
    rw [Int.mul_comm] at nonpos
    omega

private def atHeight (T : Triangle) {d : Nat} (hd : 0 < d)
    (ha : T.a.1.toNat ∣ d) (hb : T.b.1.toNat ∣ d) (hc : T.c.1.toNat ∣ d) : Triangle :=
  T.rescale (multiplier_pos hd T.a_pos ha) (multiplier_pos hd T.b_pos hb)
    (multiplier_pos hd T.c_pos hc)

private def asPlanar (T : Triangle) {rows : List Row} {d : Nat}
    (hd : 0 < d) (ha : T.a.1 = (d : Int)) (hb : T.b.1 = (d : Int)) (hc : T.c.1 = (d : Int))
    (valid : ∀ r ∈ rows, T.Valid r) : PlanarTriangle rows d where
  a := (T.a.2.1, T.a.2.2)
  b := (T.b.2.1, T.b.2.2)
  c := (T.c.2.1, T.c.2.2)
  oriented := by
    have a : ((d : Int), T.a.2.1, T.a.2.2) = T.a := by rw [← ha]
    have b : ((d : Int), T.b.2.1, T.b.2.2) = T.b := by rw [← hb]
    have c : ((d : Int), T.c.2.1, T.c.2.2) = T.c := by rw [← hc]
    have pos := T.oriented
    rw [← a, ← b, ← c, det_equal_height] at pos
    exact (coeff_mul_iff (strict := true) (show (0 : Int) < (d : Int) by omega)).mp pos
  aInside := fun r mem => by
    have h := (valid r mem).1
    simpa only [slack, ha] using h
  bInside := fun r mem => by
    have h := (valid r mem).2.1
    simpa only [slack, hb] using h
  cInside := fun r mem => by
    have h := (valid r mem).2.2
    simpa only [slack, hc] using h

/-- Normalize all three vertices to a positive common multiple of their heights. -/
def normalize (T : Triangle) {rows : List Row} {d : Nat}
    (hd : 0 < d) (ha : T.a.1.toNat ∣ d) (hb : T.b.1.toNat ∣ d) (hc : T.c.1.toNat ∣ d)
    (valid : ∀ r ∈ rows, T.Valid r) : PlanarTriangle rows d :=
  (T.atHeight hd ha hb hc).asPlanar hd (height_eq T.a_pos ha) (height_eq T.b_pos hb)
    (height_eq T.c_pos hc) (fun r mem => T.rescale_valid
      (multiplier_pos hd T.a_pos ha) (multiplier_pos hd T.b_pos hb)
      (multiplier_pos hd T.c_pos hc) r (valid r mem))

theorem normalize_member_iff (T : Triangle) {rows : List Row} {d : Nat}
    (hd : 0 < d) (ha : T.a.1.toNat ∣ d) (hb : T.b.1.toNat ∣ d) (hc : T.c.1.toNat ∣ d)
    (valid : ∀ r ∈ rows, T.Valid r) (strict : Bool) (q : Nat) (u v : Int) :
    (T.normalize hd ha hb hc valid).InCell (cellFacets strict) q u v ↔
      T.Member strict ((q : Int), u, v) := by
  let U := T.atHeight hd ha hb hc
  let S := T.normalize hd ha hb hc valid
  have a : U.a = ((d : Int), S.a.1, S.a.2) :=
    Prod.ext (height_eq T.a_pos ha) rfl
  have b : U.b = ((d : Int), S.b.1, S.b.2) :=
    Prod.ext (height_eq T.b_pos hb) rfl
  have c : U.c = ((d : Int), S.c.1, S.c.2) :=
    Prod.ext (height_eq T.c_pos hc) rfl
  exact (planar_member_iff U S a b c strict q u v).symm.trans
    (T.rescale_member_iff (multiplier_pos hd T.a_pos ha) (multiplier_pos hd T.b_pos hb)
      (multiplier_pos hd T.c_pos hc) strict ((q : Int), u, v))

private def heightProduct (T : Triangle) : Nat := T.a.1.toNat * T.b.1.toNat * T.c.1.toNat

private theorem heightProduct_pos (T : Triangle) : 0 < T.heightProduct := by
  have ha := T.a_pos
  have hb := T.b_pos
  have hc := T.c_pos
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

end Triangle

private def commonDegree : List Triangle → Nat
  | [] => 1
  | T :: cells => T.heightProduct * commonDegree cells

private theorem commonDegree_pos (cells : List Triangle) : 0 < commonDegree cells := by
  induction cells with
  | nil => decide
  | cons T cells ih => exact Nat.mul_pos T.heightProduct_pos ih

private theorem heightProduct_dvd {T : Triangle} {cells : List Triangle} (mem : T ∈ cells) :
    T.heightProduct ∣ commonDegree cells := by
  induction cells with
  | nil => simp at mem
  | cons U cells ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih tail) _

private def normalizeIn (cells : List Triangle) {rows : List Row}
    (valid : ∀ T ∈ cells, ∀ r ∈ rows, T.Valid r) (T : Triangle) (mem : T ∈ cells) :
    PlanarTriangle rows (commonDegree cells) :=
  T.normalize (commonDegree_pos cells)
    (Nat.dvd_trans (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ T.b.1.toNat) T.c.1.toNat)
      (heightProduct_dvd mem))
    (Nat.dvd_trans (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ T.a.1.toNat) T.c.1.toNat)
      (heightProduct_dvd mem))
    (Nat.dvd_trans (Nat.dvd_mul_left _ (T.a.1.toNat * T.b.1.toNat)) (heightProduct_dvd mem))
    (valid T mem)

private theorem normalizeIn_member_iff {cells : List Triangle} {rows : List Row}
    (valid : ∀ T ∈ cells, ∀ r ∈ rows, T.Valid r) {T : Triangle} (mem : T ∈ cells)
    (strict : Bool) (q : Nat) (u v : Int) :
    (normalizeIn cells valid T mem).InCell (cellFacets strict) q u v ↔
      T.Member strict ((q : Int), u, v) :=
  T.normalize_member_iff _ _ _ _ _ strict q u v

/-- Export the homogeneous subdivision to the unchanged K115 contract. -/
def toPlanarTriangulation {rows : List Row} (cells : List Triangle)
    (valid : ∀ T ∈ cells, ∀ r ∈ rows, T.Valid r)
    (covered : ∀ (q : Nat), 0 < q → ∀ u v : Int, HiveTriangleLift.HalfPlaneSystem rows q u v →
      ∃ T ∈ cells, T.Member false ((q : Int), u, v))
    (apart : cells.Pairwise Separated) : RationalPlanarTriangulation rows where
  degree := commonDegree cells
  degree_pos := commonDegree_pos cells
  triangles := cells.pmap (normalizeIn cells valid) (fun _ mem => mem)
  covered := by
    intro q hq u v ok
    obtain ⟨T, mem, inside⟩ := covered q hq u v ok
    exact ⟨normalizeIn cells valid T mem, List.mem_pmap_of_mem mem,
      (normalizeIn_member_iff valid mem false q u v).mpr inside⟩
  disjoint := by
    refine apart.pmap (fun _ mem => mem) ?_
    intro T ht U hu separated q _ u v left right
    exact separated ((q : Int), u, v)
      ((normalizeIn_member_iff valid ht true q u v).mp left)
      ((normalizeIn_member_iff valid hu true q u v).mp right)

end EhrhartCells.Homogeneous

namespace EhrhartCells

open Homogeneous

/-- In the K115 representation, the union of closed triangles is exactly
    the feasible set at every positive rational denominator. -/
theorem RationalPlanarTriangulation.closed_coverage_iff {rows : List Row}
    (tr : RationalPlanarTriangulation rows) (q : Nat) (hq : 0 < q) (u v : Int) :
    (∃ S ∈ tr.triangles, S.InCell allClosed q u v) ↔
      HiveTriangleLift.HalfPlaneSystem rows q u v := by
  constructor
  · intro ⟨S, _, inside⟩ r hr
    let d : Int := tr.degree
    have hd : 0 < d := by
      have positive := tr.degree_pos
      exact Int.ofNat_lt.mpr positive
    let T : Triangle :=
      ⟨(d, S.a.1, S.a.2), (d, S.b.1, S.b.2), (d, S.c.1, S.c.2), hd, hd, hd, by
        rw [det_equal_height]
        exact Int.mul_pos hd S.oriented⟩
    have member := (planar_member_iff T S rfl rfl rfl false q u v).mpr inside
    exact T.slack_nonneg r ((q : Int), u, v)
      ⟨S.aInside r hr, S.bInside r hr, S.cInside r hr⟩ member
  · exact tr.covered q hq u v

end EhrhartCells

#print axioms EhrhartCells.Homogeneous.Triangle.normalize_member_iff
#print axioms EhrhartCells.Homogeneous.toPlanarTriangulation
#print axioms EhrhartCells.RationalPlanarTriangulation.closed_coverage_iff

