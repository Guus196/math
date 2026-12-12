import InteriorLoss

/-! Exact loss under any feasible shift with positive surviving multiplicity.
    The comparison uses the forced flats of two individual interior hives. -/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Shift
open GrowthBary (InSpan rhVec Tri)
variable {b' : PartitionBoundary n} {s t : Nat} {A : Height}

theorem tri_join {xs ys : RowChain} (left : Tri xs) (right : Tri ys)
    (cross : ∀ x ∈ xs, ∀ y ∈ ys, x.2 y.1 = 0) : Tri (xs ++ ys) := by
  induction xs with
  | nil => exact right
  | cons x xs ih =>
    obtain ⟨prior, nz, old⟩ := left
    refine ⟨ih prior (fun z hz => cross z (List.mem_cons_of_mem _ hz)), nz, ?_⟩
    intro z hz
    exact (List.mem_append.mp hz).elim (old z) (cross x List.mem_cons_self z)

theorem loss_lower (pos : 1 ≤ signedStretch b 1) (pos' : 1 ≤ signedStretch b' 1)
    (growth : GrowthDegree (signedStretch b) d) (degree' : ExactDegree b' j)
    (sub : ∀ v, Displacement b' v → Displacement b v)
    {ls : RowChain} (tri : Tri ls) (real : Realized b ls)
    (zero : ∀ r ∈ ls, ∀ v, Displacement b' v → rh v r.1 = 0) : j + ls.length ≤ d := by
  obtain ⟨ms, tr, full, len⟩ := full_rows pos' degree'
  have cross : ∀ x ∈ ms, ∀ y ∈ ls, x.2 y.1 = 0 := by
    intro x hx y hy
    obtain ⟨v, hv, eq⟩ := full _ hx
    rw [eq]
    exact zero y hy v hv
  have bound := row_rank pos growth (tri_join tr tri cross) (by
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨v, hv, eq⟩ := full r h
      exact ⟨v, sub v hv, eq⟩
    · exact real r h)
  rwa [List.length_append, len] at bound

/-- Codimension is the minimum number of new rhombus measurements
    needed to specialize all old displacements. The extremal list
    has a concrete triangular family of realized pivots. -/
theorem codimension (pos : 1 ≤ signedStretch b 1) (pos' : 1 ≤ signedStretch b' 1)
    (degree : ExactDegree b d) (degree' : ExactDegree b' j)
    (sub : ∀ v, Displacement b' v → Displacement b v)
    {S : Fiber n (boundaryHeight b) t} (inner : RelInterior b S)
    {W : Fiber n (boundaryHeight b') s} (inner' : RelInterior b' W) :
    (∃ ls : RowChain, Tri ls ∧ Realized b ls ∧
      (∀ r ∈ ls, DomainRhombus (Inside n) r.1 ∧ rh W.val r.1 = 0 ∧ rh S.val r.1 ≠ 0) ∧
      Controls b b' (ls.map Prod.fst) ∧ d = j + ls.length) ∧
    ∀ es, Controls b b' es → d ≤ j + es.length := by
  have minimal : ∀ es, Controls b b' es → d ≤ j + es.length :=
    fun _ ctrl => degree.2 _ (degree_loss pos pos' ctrl degree'.1)
  let E (e : Segment) := DomainRhombus (Inside n) e ∧ rh W.val e = 0 ∧ rh S.val e ≠ 0
  obtain ⟨ls, tri, real, rows, force⟩ := pick_rows pos degree.1 E
  have ctrl : Controls b b' (ls.map Prod.fst) := by
    intro v hv zero
    apply move_at W hv.rim
    intro e dom flat
    by_cases h : rh S.val e = 0
    · exact hv.flat inner e dom h
    · exact force v hv zero e ⟨dom, flat, h⟩
  have le := minimal _ ctrl
  rw [List.length_map] at le
  refine ⟨⟨ls, tri, real, rows, ctrl, Nat.le_antisymm le ?_⟩, minimal⟩
  exact loss_lower pos pos' degree.1 degree' sub tri real
    (fun r hr _ hv => hv.flat inner' r.1 (rows r hr).1 (rows r hr).2.1)

/-- Applicable to every feasible pattern cut with at least one base
    survivor. The witnesses can be taken at the first interior scales. -/
theorem cut_codimension (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    (pos' : 1 ≤ signedStretch b' 1) (degree : ExactDegree b d) (degree' : ExactDegree b' j)
    {S : Fiber n (boundaryHeight b) t} (inner : RelInterior b S)
    {W : Fiber n (boundaryHeight b') s} (inner' : RelInterior b' W) :
    ∃ es : List Segment, (∀ e ∈ es, DomainRhombus (Inside n) e ∧
      rh W.val e = 0 ∧ rh S.val e ≠ 0) ∧ Controls b b' es ∧ d = j + es.length := by
  have pos := Nat.le_trans pos' (subcount ok rim 1)
  obtain ⟨⟨ls, _, _, rows, ctrl, eq⟩, _⟩ := codimension pos pos' degree degree'
    (fun _ => nested ok rim inner') inner inner'
  refine ⟨ls.map Prod.fst, ?_, ctrl, by rwa [List.length_map]⟩
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact rows r hr

/-- Equal degree is equivalent to equality of displacement lattices,
    including integrality, with no supplied margin. -/
theorem equal_degree_iff (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    (pos' : 1 ≤ signedStretch b' 1) (degree : ExactDegree b d) (degree' : ExactDegree b' j) :
    d = j ↔ ∀ v, Displacement b v ↔ Displacement b' v := by
  have pos := Nat.le_trans pos' (subcount ok rim 1)
  obtain ⟨S, inner⟩ := GrowthBary.relInterior_of_flatFixing (interior_at_degree pos degree.1)
  obtain ⟨W, inner'⟩ := GrowthBary.relInterior_of_flatFixing (interior_at_degree pos' degree'.1)
  obtain ⟨es, _, ctrl, eq⟩ := cut_codimension ok rim pos' degree degree' inner inner'
  constructor
  · intro same v
    have empty : es = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [empty] at ctrl
    exact ⟨fun h => ctrl v h (fun _ m => absurd m List.not_mem_nil), nested ok rim inner'⟩
  · intro same
    have le := degree.2 _ (degree_loss pos pos' (es := []) (fun v hv _ => (same v).mp hv) degree'.1)
    simp only [List.length_nil, Nat.add_zero] at le
    omega

end Shift
end InteriorLR

#print axioms InteriorLR.Shift.codimension
#print axioms InteriorLR.Shift.cut_codimension
#print axioms InteriorLR.Shift.equal_degree_iff
