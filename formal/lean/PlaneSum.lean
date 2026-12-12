import PlaneCentroid

/-!
# A scale-three criterion under a sum property at the centroid

`PlaneCentroid` decides the two laws by the value `f 6 ≤ 28`, because a preserving cycle
at `H = x + y + z` only gives an integral hive at scale six. A secure cycle at `H` already
gives one at scale three.

* `secure_parallel_of_value` (unconditional): if `f s ≤ (s+1)(s+2)/2`, every cycle secure
  at an integral hive of the plane at scale `s` is parallel to the plane. At the centroid
  this needs only `f 3 ≤ 10`.
* `CentroidSums`: every cycle preserving at the centroid of a noncollinear triple is a
  sum of cycles secure there. Under this hypothesis the two laws are equivalent to
  `f 3 ≤ 10` (`c3_two_laws_iff_three_of_sums`). **`CentroidSums` is not proved.** Its
  analogue for an arbitrary integral hive is false (informal `GL₅` example in
  `census/split_counterexample.py`), so a proof must use that the hive is the centroid of
  a triple with coefficient three.
-/

namespace LeanPlane

open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR EhrhartCells

/-- A secure cycle at a plane hive of scale `s` is parallel when `f s` is at most the
number of lattice points of the `s`-fold triangle. -/
theorem secure_parallel_of_value {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (x y z : Fiber n h 1) {p q : Pt}
    (nonzero : determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0)
    {s : Nat} (u : Fiber n h s) (hu : RatPlane x.val y.val z.val s u.val)
    (value : signedStretch b s ≤ triangleCount s) {c : Cycle n} (sec : Secure u.val c) :
    RatParallel x.val y.val z.val c.increment := by
  obtain ⟨w, eq⟩ := (secure_iff_fiber_neighbor u c).mp sec
  have plane : RatPlane x.val y.val z.val s w.val := by
    apply Classical.byContradiction
    intro off
    have := off_plane_count rim x y z nonzero w off
    omega
  obtain ⟨m, i, j, k, hm, sum, e⟩ := plane
  obtain ⟨m', i', j', k', hm', sum', e'⟩ := hu
  refine ⟨m * m', m' * j - m * j', m' * k - m * k', Int.mul_ne_zero hm hm', fun r => ?_⟩
  have e1 := e r
  have e2 := e' r
  have e3 : w.val r = u.val r + c.increment r := congrFun eq r
  rw [e3] at e1
  have total : i = m * (s : Int) - j - k := by omega
  have total' : i' = m' * (s : Int) - j' - k' := by omega
  subst total total'
  have f1 := congrArg (m' * ·) e1
  have f2 := congrArg (m * ·) e2
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm] at f1 f2 ⊢
  omega

theorem parallel_list {n : Nat} {x y z : Height} (cs : List (Cycle n))
    (all : ∀ a ∈ cs, RatParallel x y z a.increment) :
    RatParallel x y z (fun r => (cs.map fun a => a.increment r).sum) := by
  have weighted := parallel_sum (x := x) (y := y) (z := z) (cs.map fun a => ((1 : Int), a)) (by
    intro kc mem
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
    exact all a ha)
  have eq : (fun r => (cs.map fun a => a.increment r).sum) =
      (fun r => ((cs.map fun a => ((1 : Int), a)).map fun kc => kc.1 * kc.2.increment r).sum) := by
    funext r
    simp only [List.map_map, Function.comp_def, Int.one_mul]
  rw [eq]
  exact weighted

/-- At the centroid of every noncollinear triple, every preserving cycle is a sum of
secure cycles. Not proved; false for arbitrary hives. -/
def CentroidSums (n : Nat) (h : Height) : Prop :=
  ∀ (x y z : Fiber n h 1) (p q : Pt),
    determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0 →
    ∀ c : Cycle n, Preserving (centroidHeight x.val y.val z.val) c →
      ∃ cs : List (Cycle n), (∀ a ∈ cs, Secure (centroidHeight x.val y.val z.val) a) ∧
        ∀ r, c.increment r = (cs.map fun a => a.increment r).sum

theorem tangent_of_sums {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (sums : CentroidSums n h)
    (three : signedStretch b 3 ≤ 10) : CentroidTangent n h := by
  intro x y z p q nz c pres
  obtain ⟨cs, sec, eq⟩ := sums x y z p q nz c pres
  have all : ∀ a ∈ cs, RatParallel x.val y.val z.val a.increment := fun a mem =>
    secure_parallel_of_value rim x y z nz (fiberAdd (fiberAdd x y) z) (centroid_plane x y z)
      three (sec a mem)
  have total := parallel_list cs all
  have same : c.increment = fun r => (cs.map fun a => a.increment r).sum := funext eq
  rw [same]
  exact total

/-- **Conditional scale-three criterion.** -/
theorem c3_two_laws_iff_three_of_sums {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3)
    (sums : CentroidSums n (HiveLRArrays.boundaryHeight b)) :
    ((∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t)) ↔
      signedStretch b 3 ≤ 10 := by
  constructor
  · rintro (l | r)
    · rw [l 3]
      decide
    · rw [r 3]
      decide
  · intro small
    exact c3_two_laws_of_tangent b three
      (tangent_of_sums (HiveLRArrays.boundaryHeight_rim b) sums small)

end LeanPlane

#print axioms LeanPlane.secure_parallel_of_value
#print axioms LeanPlane.parallel_list
#print axioms LeanPlane.tangent_of_sums
#print axioms LeanPlane.c3_two_laws_iff_three_of_sums
#print LeanPlane.CentroidSums
#check @LeanPlane.secure_parallel_of_value
#check @LeanPlane.c3_two_laws_iff_three_of_sums
