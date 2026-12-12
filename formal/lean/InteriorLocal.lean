import InteriorSites

/-!
Different patches can use different base pairs. Only the local relative
height is constrained, up to a height with zero rhombus slacks. Global
compatibility or strict positivity of a double hive is unnecessary.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Half
open HiveLocal.Dir

def Exposed (b : PartitionBoundary n) (p : Pt) : Prop :=
  ∃ (X Y : Fiber n (boundaryHeight b) 1) (L : Height),
    (∀ e, DomainRhombus (Inside n) e → rh L e = 0) ∧
    Patch n (fun z => X.val z + Y.val z) p ∧
    ∀ z, Near 3 p z → 0 ≤ Y.val z - X.val z - L z ∧ Y.val z - X.val z - L z ≤ 1

/-- A patch of a compatible double hive has the required two witnesses.
    They can be chosen independently from patch to patch. -/
theorem exposed_of_double {p : Pt} (S : Fiber n (boundaryHeight b) 2)
    (compat : Compatible n S.val) (ready : Patch n S.val p) : Exposed b p := by
  obtain ⟨X, Y, sum, bits⟩ := decomposes (u := 1) S compat
  exact ⟨X, Y, fun _ => 0, fun e _ => by simp [rh, slack],
    (funext sum).symm ▸ ready, fun z _ => by simpa using bits z⟩

theorem exposed_of_step {p : Pt} (X Y : Fiber n (boundaryHeight b) 1)
    (a : Cycle n) (eq : Y.val = fun z => X.val z + a.increment z)
    (ready : Patch n (fun z => X.val z + Y.val z) p) : Exposed b p := by
  by_cases positive : ∀ z, 0 ≤ a.increment z
  · refine ⟨X, Y, fun _ => 0, fun e _ => by simp [rh, slack], ready, fun z _ => ?_⟩
    simp only [eq]
    have := cycle_unit a z
    have := positive z
    omega
  · obtain ⟨u, neg⟩ : ∃ u, a.increment u < 0 := by
      apply Classical.byContradiction
      intro none
      exact positive (fun z => Int.le_of_not_gt fun h => none ⟨z, h⟩)
    refine ⟨X, Y, fun _ => -1, fun e _ => by simp [rh, slack], ready, fun z _ => ?_⟩
    simp only [eq]
    have := cycle_unit a z
    have := cycle_range a z u
    omega

theorem legal_shift {X L : Height} {q : Pt} {v : Int}
    (flat : ∀ e, DomainRhombus (Inside n) e → rh L e = 0)
    (ok : Legal n (fun p => X p - L p) q v) : Legal n X q v := by
  rcases ok with ⟨left, lower⟩ | ⟨right, raise⟩
  · refine Or.inl ⟨left, fun e dom corner => ?_⟩
    have h := lower e dom corner
    rwa [GrowthBary.rh_sub, flat e dom, Int.sub_zero] at h
  · refine Or.inr ⟨right, fun e dom corner => ?_⟩
    have h := raise e dom corner
    rwa [GrowthBary.rh_sub, flat e dom, Int.sub_zero] at h

def FreeAt (b : PartitionBoundary n) (q : Pt) : Prop :=
  ∃ (X : Fiber n (boundaryHeight b) 1) (v : Int), Interior n q ∧ Legal n X.val q v

theorem exposed_free {p : Pt} (witness : Exposed b p) :
    ∃ q, (q = p ∨ Adj p q) ∧ FreeAt b q := by
  obtain ⟨X, Y, L, flat, patch, bits⟩ := witness
  let S (z : Pt) := X.val z + Y.val z - L z
  have clear (q : Pt) (near : q = p ∨ Adj p q) : Clear n S q := by
    intro e dom touch
    unfold S
    rw [GrowthBary.rh_sub, flat e dom, Int.sub_zero]
    exact (patch q near).2 e dom touch
  obtain ⟨q, near, mobile⟩ := mobile_near (clear p (.inl rfl)) (fun i => clear _ (.inr ⟨i, rfl⟩))
  have around (z : Pt) (hz : Near 2 q z) :
      X.val z = low S z ∧ Y.val z - L z = high S z := by
    have close := near_adj near
    have := bits z (by unfold Near at *; omega)
    dsimp only [low, high, S]
    omega
  refine ⟨q, near, ?_⟩
  rcases mobile_legal mobile with ⟨v, ok⟩ | ⟨v, ok⟩
  · exact ⟨X, v, (patch q near).1, legal_near ok (fun z hz => (around z hz).1)⟩
  · exact ⟨Y, v, (patch q near).1, legal_shift flat (legal_near ok (fun z hz => (around z hz).2))⟩

def star (p : Pt) : List Pt :=
  p :: [neighbor p d0, neighbor p d1, neighbor p d2, neighbor p d3, neighbor p d4, neighbor p d5]

theorem star_member {p q : Pt} (near : q = p ∨ Adj p q) : p ∈ star q := by
  rcases near with rfl | edge
  · exact List.mem_cons_self
  obtain ⟨i, eq⟩ := adj_symm edge
  cases i <;> simp [star, eq]

theorem free_sites (pos : 1 ≤ signedStretch b 1) :
    ∃ ps : List Pt, ps.length ≤ signedStretch b 1 - 1 ∧ ∀ q, FreeAt b q → q ∈ ps := by
  obtain ⟨ps, size, distinguish⟩ := base_sites pos
  refine ⟨ps, size, fun q free => ?_⟩
  obtain ⟨X, v, inside, ok⟩ := free
  apply Classical.byContradiction
  intro absent
  have eq : X = edited X inside ok := by
    apply distinguish
    intro z hz
    have ne : z ≠ q := by intro e; exact absent (e ▸ hz)
    simp [edited, edit, pulse, ne]
  have atq := congrArg (fun Z : Fiber n (boundaryHeight b) 1 => Z.val q) eq
  change X.val q = X.val q + pulse q v q at atq
  rw [pulse, if_pos rfl] at atq
  exact legal_nonzero ok (by omega)

/-- The union over all ordered local pairs is small. This is a linear
    estimate in the base multiplicity even for different local choices. -/
theorem exposed_sites (pos : 1 ≤ signedStretch b 1) :
    ∃ ps : List Pt, ps.length ≤ 7 * (signedStretch b 1 - 1) ∧ ∀ p, Exposed b p → p ∈ ps := by
  obtain ⟨qs, size, includeFree⟩ := free_sites pos
  refine ⟨qs.flatMap star, ?_, fun p witness => ?_⟩
  · have length : (qs.flatMap star).length = 7 * qs.length := by
      clear size includeFree
      induction qs with
      | nil => simp
      | cons q qs ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, show (star q).length = 7 by rfl]
        omega
    omega
  · obtain ⟨q, near, free⟩ := exposed_free witness
    exact List.mem_flatMap.mpr ⟨q, includeFree q free, star_member near⟩

end Half
end InteriorLR

#print axioms InteriorLR.Half.exposed_of_double
#print axioms InteriorLR.Half.exposed_of_step
#print axioms InteriorLR.Half.exposed_free
#print axioms InteriorLR.Half.exposed_sites
