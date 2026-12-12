import InteriorTotals
import PolyNewton

/-!
Ehrhart reciprocity for the existing LR polynomial in arbitrary rank.
A congruence at one sufficiently large positive argument suffices for
each negative evaluation. In particular the codegree is at most d+1
for any growth exponent d, including d=0.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open EhrhartCells.TypeA.Kostant (factorial factorial_positive)
open PolynomialGrowth

variable {n k d : Nat} {b : PartitionBoundary n}

theorem alt_unit (k : Nat) : (altSign k).natAbs = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [altSign, Int.natAbs_neg, ih]

theorem cleared_reciprocity (pos : 1 ≤ signedStretch b 1)
    (S : HiveSimplex n (boundaryHeight b) k d) (wide : Wide S)
    {D : Int} {coeffs : List Int}
    (law : ∀ t : Nat, evaluate coeffs t = D * (signedStretch b t : Int))
    {t : Nat} (ht : 0 < t) :
    evaluate coeffs (-(t : Int)) = altSign k * (D * (interiorCount b t : Int)) := by
  obtain ⟨base⟩ := LeanCycles.base_hive (count_fiber b 1) pos
  obtain ⟨R⟩ := reference_exists base (pieces b)
  have same : ∀ a ∈ pieces b, Wide a.2.simplex → a.2.k = k :=
    fun a _ h => wide_dimension a.2.simplex S h wide
  let diff := factorial k * (evaluate coeffs (-(t : Int)) -
    altSign k * (D * (interiorCount b t : Int)))
  let m := diff.natAbs + t + 1
  let p := commonScale n (boundaryHeight b)
  let u := p * m - t
  have large : t < p * m := Nat.lt_of_lt_of_le (by omega : t < m)
    (Nat.le_mul_of_pos_left m (commonScale_pos _ _))
  have hu : 0 < u := by omega
  have pair : t + u = p * m := by omega
  have congr := R.total_congruence ht pair same
  rw [R.whole_total hu rfl, R.interior_total ht rfl] at congr
  have step : (m : Int) ∣ -(t : Int) - (u : Int) := by
    refine ⟨-(p : Int), ?_⟩
    rw [Int.mul_neg, Int.mul_comm (m : Int) (p : Int), ← Int.natCast_mul, ← pair]
    omega
  have polynomial := dvd_scale (dvd_evaluate_sub step coeffs) (factorial k)
  rw [law u] at polynomial
  have both := Int.dvd_add polynomial (dvd_scale congr D)
  have divides : (m : Int) ∣ diff := by
    obtain ⟨q, hq⟩ := both
    refine ⟨q, ?_⟩
    rw [← hq]
    dsimp only [diff]
    simp only [Int.mul_sub]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs divides
    (by rw [Int.natAbs_ofNat]; omega)
  exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp zero).resolve_left (Int.ne_of_gt (factorial_positive k)))

/-- Independent of the chosen numerator and of any degree certificate. -/
theorem reciprocity (pos : 1 ≤ signedStretch b 1) {D : Int} (Dpos : 0 < D)
    {coeffs : List Int} (law : ∀ t : Nat, evaluate coeffs t = D * (signedStretch b t : Int))
    {t : Nat} (ht : 0 < t) :
    (evaluate coeffs (-(t : Int))).natAbs = D.toNat * interiorCount b t := by
  obtain ⟨_, S, wide⟩ := wide_exists b pos
  rw [cleared_reciprocity pos S wide law ht, Int.natAbs_mul, alt_unit, Nat.one_mul,
    Int.natAbs_mul, Int.natAbs_ofNat]
  have eq : D.natAbs = D.toNat := by omega
  rw [eq]

theorem count_pos_iff {α : Type} {a : Nat} (count : HasCount α a) :
    0 < a ↔ Nonempty α := by
  obtain ⟨xs, _, all, rfl⟩ := count
  constructor
  · intro pos
    cases xs with
    | nil => simp at pos
    | cons x _ => exact ⟨x⟩
  · rintro ⟨x⟩
    exact List.length_pos_of_mem (all x)

theorem interior_pos_iff (pos : 1 ≤ signedStretch b 1) (t : Nat) :
    0 < interiorCount b t ↔ FlatFixing b t := by
  rw [count_pos_iff (count_inner b t)]
  constructor
  · rintro ⟨S, inner⟩
    obtain ⟨base⟩ := LeanCycles.base_hive (count_fiber b 1) pos
    exact GrowthBary.flatFixing_of_relInterior inner base
  · intro fix
    obtain ⟨S, inner⟩ := GrowthBary.relInterior_of_flatFixing fix
    exact ⟨S, inner⟩

theorem negative_nonzero_iff (pos : 1 ≤ signedStretch b 1) {D : Int} (Dpos : 0 < D)
    {coeffs : List Int} (law : ∀ t : Nat, evaluate coeffs t = D * (signedStretch b t : Int))
    {t : Nat} (ht : 0 < t) :
    evaluate coeffs (-(t : Int)) ≠ 0 ↔ FlatFixing b t := by
  rw [← Int.natAbs_pos, reciprocity pos Dpos law ht, ← interior_pos_iff pos t]
  constructor
  · intro p
    apply Classical.byContradiction
    intro no
    rw [Nat.eq_zero_of_not_pos no, Nat.mul_zero] at p
    omega
  · exact Nat.mul_pos (by omega)

theorem affine_pow (a c : Int) : ∀ k : Nat,
    PolyLe (fun t => (a * (t : Int) + c) ^ k) (k + 1)
  | 0 => polyLe_congr (fun _ => by simp) (polyLe_const 1)
  | k + 1 => by
    have x := polyLe_scale a (polyLe_mulX (affine_pow a c k))
    have y := polyLe_scale c (polyLe_mono (affine_pow a c k) (Nat.le_succ _))
    refine polyLe_congr (fun t => ?_) (polyLe_add x y)
    show a * ((t : Int) * (a * (t : Int) + c) ^ k) + c * (a * (t : Int) + c) ^ k =
      (a * (t : Int) + c) ^ (k + 1)
    rw [← Int.mul_assoc, ← Int.add_mul, Int.pow_succ, Int.mul_comm]

theorem affine_evaluate (a c : Int) : ∀ coeffs : List Int,
    PolyLe (fun t => evaluate coeffs (a * (t : Int) + c)) coeffs.length
  | [] => ⟨[], by simp, fun _ => rfl⟩
  | x :: xs => by
    have head := polyLe_scale x (affine_pow a c xs.length)
    have tail := polyLe_mono (affine_evaluate a c xs) (Nat.le_succ _)
    exact polyLe_add head tail

theorem shifted_evaluate (c : Int) (coeffs : List Int) :
    PolyLe (fun t => evaluate coeffs ((t : Int) + c)) coeffs.length :=
  polyLe_congr (fun t => by rw [Int.one_mul]) (affine_evaluate 1 c coeffs)

/-- A polynomial of degree at most d with nonzero constant cannot vanish
    at all of -1, ..., -(d+1). -/
theorem first_nonzero {coeffs : List Int} (len : coeffs.length ≤ d + 1)
    (origin : evaluate coeffs 0 ≠ 0) :
    ∃ t : Nat, 1 ≤ t ∧ t ≤ d + 1 ∧ evaluate coeffs (-(t : Int)) ≠ 0 := by
  apply Classical.byContradiction
  intro none
  let s := -((d + 1 : Nat) : Int)
  have all := zero_of_polyLe (d + 1) (polyLe_mono (shifted_evaluate s coeffs) len) (by
    intro j small
    have eq : (j : Int) + s = -((d + 1 - j : Nat) : Int) := by dsimp only [s]; omega
    rw [eq]
    exact Classical.byContradiction fun nz => none ⟨d + 1 - j, by omega, by omega, nz⟩)
  have z := all (d + 1)
  rw [show ((d + 1 : Nat) : Int) + s = 0 by dsimp only [s]; omega] at z
  exact origin z

theorem reaches_interior (pos : 1 ≤ signedStretch b 1)
    (growth : LeanCycles.GrowthDegree (signedStretch b) d) :
    ∃ t : Nat, 1 ≤ t ∧ t ≤ d + 1 ∧ FlatFixing b t := by
  have base : 0 < signedMultiplicity b := by rw [← stretch_one]; exact pos
  obtain ⟨_, hD, _, len, law, zero⟩ := (growthDegree_iff b base d).mp growth
  obtain ⟨t, ht, le, nz⟩ := first_nonzero len (by rw [zero]; omega)
  exact ⟨t, ht, le, (negative_nonzero_iff pos hD law ht).mp nz⟩

theorem codegree_le (pos : 1 ≤ signedStretch b 1)
    (growth : LeanCycles.GrowthDegree (signedStretch b) d)
    {least : Nat} (minimal : ∀ index, 1 ≤ index → FlatFixing b index → least ≤ index) :
    least ≤ d + 1 := by
  obtain ⟨t, ht, le, fix⟩ := reaches_interior pos growth
  exact Nat.le_trans (minimal t ht fix) le

theorem flat_of_le {t r : Nat} (fix : FlatFixing b r) (le : r ≤ t) : FlatFixing b t := by
  induction le with
  | refl => exact fix
  | step _ ih => exact GrowthBary.flatFixing_succ ih

theorem interior_at_degree (pos : 1 ≤ signedStretch b 1)
    (growth : LeanCycles.GrowthDegree (signedStretch b) d) :
    FlatFixing b (d + 1) := by
  obtain ⟨_, _, le, fix⟩ := reaches_interior pos growth
  exact flat_of_le fix le

theorem codegree_from_polynomial (pos : 1 ≤ signedStretch b 1)
    {D : Int} (Dpos : 0 < D) {coeffs : List Int}
    (law : ∀ t : Nat, evaluate coeffs t = D * (signedStretch b t : Int))
    {r : Nat} (fix : FlatFixing b r)
    (minimal : ∀ j, 1 ≤ j → FlatFixing b j → r ≤ j)
    {t : Nat} (ht : 0 < t) :
    evaluate coeffs (-(t : Int)) = 0 ↔ t < r := by
  have iff := negative_nonzero_iff pos Dpos law ht
  constructor
  · intro zero
    apply Classical.byContradiction
    intro bigger
    exact iff.mpr (flat_of_le fix (by omega)) zero
  · intro small
    exact Classical.byContradiction fun nz => absurd (minimal t ht (iff.mp nz))
      (Nat.not_le_of_lt small)

end InteriorLR

#print axioms InteriorLR.reciprocity
#print axioms InteriorLR.negative_nonzero_iff
#print axioms InteriorLR.codegree_le
#print axioms InteriorLR.interior_at_degree
#print axioms InteriorLR.codegree_from_polynomial
