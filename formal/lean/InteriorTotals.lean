import InteriorBoxes
import InteriorPerturb
import InteriorRank

/-! Sum the two perturbation identities over the actual LR fibres. -/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior)
open PolynomialGrowth
open EhrhartCells.TypeA.Kostant (factorial)

variable {n : Nat} {b : PartitionBoundary n} {cs : Pieces n (boundaryHeight b)}

abbrev Inner (b : PartitionBoundary n) (t : Nat) :=
  {y : Fiber n (boundaryHeight b) t // RelInterior b y}

theorem count_fiber (b : PartitionBoundary n) (t : Nat) :
    HasCount (Fiber n (boundaryHeight b) t) (signedStretch b t) :=
  (littlewood_richardson_hives (boundaryHeight_rim b)).hiveCount t

theorem count_inner_exists (b : PartitionBoundary n) (t : Nat) :
    ∃ a : Nat, HasCount (Inner b t) a := by
  classical
  obtain ⟨xs, nd, all, _⟩ := count_fiber b t
  exact ⟨_, count_of_list (xs := xs.filter (fun y => decide (RelInterior b y)))
    (nd.filter _) (fun y => by simp [List.mem_filter, all y])⟩

noncomputable def interiorCount (b : PartitionBoundary n) (t : Nat) : Nat :=
  Classical.choose (count_inner_exists b t)

theorem count_inner (b : PartitionBoundary n) (t : Nat) :
    HasCount (Inner b t) (interiorCount b t) := Classical.choose_spec (count_inner_exists b t)

noncomputable def pieces (b : PartitionBoundary n) : Pieces n (boundaryHeight b) :=
  chains n (boundaryHeight b) (notIn n []) []

namespace Reference
variable (R : Reference b cs)

open Classical in
noncomputable def size (back : Bool) (c : Part b) (t : Nat) : Nat :=
  if wide : Wide c.simplex then
    let C := c.simplex.cone (R.facets false c) (R.hasClosed c wide)
    if back then dualCount C (commonScale n (boundaryHeight b)) t
    else C.cellCount (commonScale n (boundaryHeight b)) t
  else 0

theorem size_count (back : Bool) (c : Part b) (t : Nat) :
    HasCount {y : Fiber n (boundaryHeight b) t // R.Meets back c t y.val}
      (R.size back c t) := by
  by_cases wide : Wide c.simplex
  · have eq : (fun y : Fiber n (boundaryHeight b) t => R.Meets back c t y.val) =
        (fun y => c.simplex.Contains (R.facets back c) t y.val) :=
      funext fun _ => propext ⟨fun h => h.2, fun h => ⟨wide, h⟩⟩
    rw [eq, size, dif_pos wide]
    cases back with
    | false =>
      exact (c.simplex.lattice_bijection (strict := R.facets false c)
        (closed := R.hasClosed c wide) t).count
        ((c.simplex.cone _ (R.hasClosed c wide)).count_cell (commonScale_pos _ _) t)
    | true =>
      exact count_dual_lattice c.simplex (R.facets false c) (R.hasClosed c wide)
        (commonScale_pos _ _) t
  · rw [size, dif_neg wide]
    exact ⟨[], by simp, fun a => absurd a.property.1 wide, rfl⟩

noncomputable def total (back : Bool) (t : Nat) : Int :=
  (cs.map (fun a => a.1 * (R.size back a.2 t : Int))).sum

theorem total_hits (back : Bool) {t : Nat} (pos : 0 < t)
    (pull : pieces b = cs)
    {xs : List (Fiber n (boundaryHeight b) t)} (nd : xs.Nodup) (all : ∀ x, x ∈ xs) :
    R.total back t = (xs.map (fun y => hit (back = true → RelInterior b y))).sum := by
  have one (y : Fiber n (boundaryHeight b) t) := (R.perturb_identity back pos y pull).symm
  rw [sum_map_congr _ one, sum_comm]
  unfold total
  apply sum_map_congr
  intro a
  rw [sum_map_mul, ← count_hits nd all (R.size_count back a.2 t)]

theorem whole_total {t : Nat} (pos : 0 < t) (pull : pieces b = cs) :
    R.total false t = (signedStretch b t : Int) := by
  obtain ⟨xs, nd, all, len⟩ := count_fiber b t
  rw [R.total_hits false pos pull nd all]
  have yes (y : Fiber n (boundaryHeight b) t) :
      hit (false = true → RelInterior b y) = 1 := hit_pos (by simp)
  rw [sum_map_congr _ yes, sum_map_one, len]

theorem interior_total {t : Nat} (pos : 0 < t) (pull : pieces b = cs) :
    R.total true t = (interiorCount b t : Int) := by
  obtain ⟨xs, nd, all, _⟩ := count_fiber b t
  rw [R.total_hits true pos pull nd all, count_hits nd all (count_inner b t)]
  apply sum_map_congr
  intro y
  exact hit_congr ⟨fun h => h rfl, fun h _ => h⟩

theorem has_wide (base : 1 ≤ signedStretch b 1) (pull : pieces b = cs)
    (R : Reference b cs) : ∃ a ∈ cs, Wide a.2.simplex := by
  apply Classical.byContradiction
  intro none
  have eq := R.whole_total (Nat.one_pos) pull
  have zero (a : Int × Part b) (mem : a ∈ cs) : a.1 * (R.size false a.2 1 : Int) = 0 := by
    rw [size, dif_neg (fun w => none ⟨a, mem, w⟩), Int.natCast_zero, Int.mul_zero]
  unfold total at eq
  rw [sum_map_congr_mem _ zero, sum_map_zero] at eq
  omega

theorem opposite_term {t u m K : Nat} (pos : 0 < t)
    (pair : t + u = commonScale n (boundaryHeight b) * m)
    (a : Int × Part b) (same : Wide a.2.simplex → a.2.k = K) :
    (m : Int) ∣ factorial K * (a.1 * (R.size false a.2 u : Int)) -
      altSign K * (factorial K * (a.1 * (R.size true a.2 t : Int))) := by
  by_cases wide : Wide a.2.simplex
  · have z := dvd_scale (cell_reciprocity (a.2.simplex.cone _ (R.hasClosed a.2 wide))
      (commonScale_pos _ _) pos pair) a.1
    rw [← same wide, size, size, dif_pos wide, dif_pos wide]
    simp only [Bool.false_eq_true, if_false, if_true]
    simp only [Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at z ⊢
    exact z
  · rw [size, size, dif_neg wide, dif_neg wide]
    simp

theorem total_congruence {t u m K : Nat} (pos : 0 < t)
    (pair : t + u = commonScale n (boundaryHeight b) * m)
    (same : ∀ a ∈ cs, Wide a.2.simplex → a.2.k = K) :
    (m : Int) ∣ factorial K * R.total false u -
      altSign K * (factorial K * R.total true t) := by
  have step (ls : Pieces n (boundaryHeight b)) (sub : ∀ a ∈ ls, a ∈ cs) :
      (m : Int) ∣ factorial K * (ls.map (fun a => a.1 * (R.size false a.2 u : Int))).sum -
        altSign K * (factorial K * (ls.map (fun a => a.1 * (R.size true a.2 t : Int))).sum) := by
    induction ls with
    | nil => simp
    | cons a rest ih =>
      have head := R.opposite_term pos pair a (same a (sub _ List.mem_cons_self))
      have tail := ih (fun x mem => sub x (List.mem_cons_of_mem _ mem))
      simp only [List.map_cons, List.sum_cons, Int.mul_add]
      rw [show ∀ x y z w : Int, x + y - (z + w) = x - z + (y - w) from by
        intro x y z w; omega]
      exact Int.dvd_add head tail
  exact step cs (fun _ mem => mem)

end Reference

/-- A spanning simplex exists without any extra dissection hypothesis. -/
theorem wide_exists (b : PartitionBoundary n) (pos : 1 ≤ signedStretch b 1) :
    ∃ k, ∃ S : HiveSimplex n (boundaryHeight b) k (commonScale n (boundaryHeight b)), Wide S := by
  obtain ⟨base⟩ := LeanCycles.base_hive (count_fiber b 1) pos
  obtain ⟨R⟩ := reference_exists base (pieces b)
  obtain ⟨a, _, wide⟩ := R.has_wide pos rfl
  exact ⟨_, a.2.simplex, wide⟩

end InteriorLR

#print axioms InteriorLR.Reference.whole_total
#print axioms InteriorLR.Reference.interior_total
#print axioms InteriorLR.Reference.total_congruence
#print axioms InteriorLR.wide_exists
