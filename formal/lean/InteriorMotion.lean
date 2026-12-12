import InteriorShift

/-!
The integral displacement lattice is exactly the integer kernel of the
rim and the forced flat equations. Translating a section back to the
usual LR normalization does not change any on-board rhombus slack.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

open GrowthBary (FlatOn InSpan)

variable {v : Height} {s : Nat}

theorem Displacement.rim (h : Displacement b v) (p : Pt) (out : ¬ Interior n p) : v p = 0 := by
  obtain ⟨_, X, Y, eq⟩ := h
  rw [eq, X.property.2 p out, Y.property.2 p out, Int.sub_self]

theorem Displacement.flat {S : Fiber n (boundaryHeight b) s} (h : Displacement b v)
    (inner : RelInterior b S) : FlatOn n S.val v := by
  obtain ⟨t, X, Y, eq⟩ := h
  intro e dom zero
  rw [funext eq, GrowthBary.rh_sub, inner e dom zero t X, inner e dom zero t Y, Int.sub_zero]

/-- Every integral direction that annihilates the flats at a single
    witness is an actual difference of hives after dilation. -/
theorem move_at (S : Fiber n (boundaryHeight b) s)
    (rim : ∀ p, ¬ Interior n p → v p = 0) (flat : FlatOn n S.val v) :
    Displacement b v := by
  obtain ⟨m, _, bound⟩ := exists_uniform_bound (LeanCycles.gridSegments n)
    (fun e => (rh v e).natAbs) 0
  let X := dilate m S
  let Y : Fiber n (boundaryHeight b) (m*s) := ⟨fun p => X.val p + v p, by
    intro e dom
    change 0 ≤ rh (fun p => (m : Int) * S.val p + v p) e
    rw [GrowthBary.rh_add, GrowthBary.rh_smul]
    have nonneg := S.property.1 e dom
    by_cases zero : rh S.val e = 0
    · rw [flat e dom zero, zero, Int.mul_zero, Int.add_zero]
      exact Int.le_refl _
    · have h := bound e (LeanCycles.domain_in_grid dom)
      have le := Int.mul_le_mul_of_nonneg_left (show 1 ≤ rh S.val e by omega) (Int.ofNat_nonneg m)
      rw [Int.mul_one] at le
      omega,
    fun p out => by simp only [X.property.2 p out, rim p out, Int.add_zero]⟩
  refine ⟨m*s, Y, X, fun p => ?_⟩
  change v p = X.val p + v p - X.val p
  omega

theorem displacement_iff {S : Fiber n (boundaryHeight b) s} (inner : RelInterior b S) :
    Displacement b v ↔ (∀ p, ¬ Interior n p → v p = 0) ∧ FlatOn n S.val v :=
  ⟨fun h => ⟨h.rim, h.flat inner⟩, fun h => move_at S h.1 h.2⟩

theorem displacement_basis (pos : 1 ≤ signedStretch b 1)
    (growth : GrowthDegree (signedStretch b) d) :
    ∃ vs : List Height, vs.length ≤ d ∧ ∀ v, Displacement b v → InSpan vs v := by
  obtain ⟨X⟩ := LeanCycles.base_hive (count_fiber b 1) pos
  obtain ⟨vs, len, _, span⟩ := small_basis pos growth X
  refine ⟨vs, len, ?_⟩
  rintro v ⟨t, Y, Z, eq⟩
  refine GrowthBary.inSpan_congr (fun p => ?_) (GrowthBary.inSpan_sub (span t Y) (span t Z))
  dsimp only
  rw [eq]
  omega

namespace Shift
variable {b' : PartitionBoundary n} {A : Height}

/-- Same LR array, with the origin translated to agree with the other rim. -/
def rerim {h h' : Height} (old : HasPartitionBoundary h b) (new : HasPartitionBoundary h' b)
    (Y : Fiber n h s) : Fiber n h' s := toHive new (fromHive old Y)

theorem rerim_label {h h' : Height} (old : HasPartitionBoundary h b)
    (new : HasPartitionBoundary h' b) (Y : Fiber n h s) {p : Pt} (inside : Inside n p) :
    (rerim old new Y).val p = Y.val p + (scaled s h' (0,0) - scaled s h (0,0)) := by
  let a := fromHive old Y
  let i := (p.1+p.2).toNat
  let j := p.2.toNat
  have hi : i ≤ n := by unfold Inside at inside; dsimp only [i]; omega
  have hj : j ≤ i := by unfold Inside at inside; dsimp only [i, j]; omega
  have siteEq : site i j = p := by
    unfold Inside at inside
    apply Prod.ext <;> dsimp only [site, i, j] <;> omega
  have left := toHive_labels old a hi hj
  have right := toHive_labels new a hi hj
  rw [siteEq, show toHive old a = Y from toHive_fromHive old Y] at left
  rw [siteEq] at right
  change (toHive new a).val p = _
  rw [left, right]
  unfold cumulative
  omega

theorem rerim_rh {h h' : Height} (old : HasPartitionBoundary h b)
    (new : HasPartitionBoundary h' b) (Y : Fiber n h s) {e : Segment}
    (dom : DomainRhombus (Inside n) e) : rh (rerim old new Y).val e = rh Y.val e := by
  obtain ⟨a, c, f, g⟩ := dom
  unfold rh slack
  rw [rerim_label old new Y a, rerim_label old new Y c,
    rerim_label old new Y f, rerim_label old new Y g]
  omega

def liftHive (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    (Y : Fiber n (boundaryHeight b') s) : Fiber n (boundaryHeight b) s :=
  (restore ok (rerim (boundaryHeight_rim b') rim Y)).val

theorem lift_rh (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    (Y : Fiber n (boundaryHeight b') s) {e : Segment} (dom : DomainRhombus (Inside n) e) :
    rh (liftHive ok rim Y).val e = rh Y.val e + (s : Int)*rh A e := by
  change rh (fun p => (rerim (boundaryHeight_rim b') rim Y).val p + (s : Int)*A p) e = _
  rw [GrowthBary.rh_add, GrowthBary.rh_smul, rerim_rh _ _ _ dom]

theorem nested (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    {W : Fiber n (boundaryHeight b') s} (inner : RelInterior b' W)
    (hv : Displacement b' v) : Displacement b v := by
  apply move_at (liftHive ok rim W) hv.rim
  intro e dom zero
  rw [lift_rh ok rim W dom] at zero
  have := Int.mul_nonneg (Int.ofNat_nonneg s) (ok e dom)
  have := W.property.1 e dom
  exact hv.flat inner e dom (by omega)

end Shift
end InteriorLR

#print axioms InteriorLR.move_at
#print axioms InteriorLR.displacement_iff
#print axioms InteriorLR.displacement_basis
#print axioms InteriorLR.Shift.rerim_rh
#print axioms InteriorLR.Shift.lift_rh
#print axioms InteriorLR.Shift.nested
