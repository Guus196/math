import InteriorHidden

/-! A constructive list for the bounded branch, with a precise necessary
    obstruction in the same rank for any ordinary LR law outside it. -/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Shift

def Bound (c : Nat) : Nat := 2*c - 1

def Listed (b : PartitionBoundary n) (c : Nat) : Prop :=
  (∃ F ∈ Samples.candidates c (Bound c) 1, ∀ t, signedStretch b t = F t) ∧
  ∀ r, 1 ≤ r → Late b r → signedStretch b r ≤
    ((2*Bound c+1)^Bound c*(Bound c+1))^Bound c*c

/-- Either both the candidate list and the canonical-scale estimate
    apply, or there is a terminal obstruction of no greater multiplicity.
    The second branch is a necessary condition, not an asserted example. -/
theorem alternative (b : PartitionBoundary n) (c : Nat) (hc : 1 ≤ c)
    (base : signedMultiplicity b = c) :
    Listed b c ∨ ∃ (a : PartitionBoundary n) (j r : Nat),
      2 ≤ signedMultiplicity a ∧ signedMultiplicity a ≤ c ∧
      (∀ s, signedStretch a s ≤ signedStretch b s) ∧ ExactDegree a j ∧
      2*signedMultiplicity a ≤ j ∧ 4 ≤ j ∧ Terminal a j ∧
      2 ≤ r ∧ r < j ∧ Late a r ∧ FlatFixing a r ∧
      (∀ X : Fiber n (boundaryHeight a) (j-2), ¬Thin a X) ∧
      Obstruction a (fun x => 2*x) r := by
  have eq : signedStretch b 1 = c := by rw [stretch_one, base]
  have pos : 1 ≤ signedStretch b 1 := by omega
  obtain ⟨d, deg⟩ := exact_degree_exists pos
  by_cases small : d < 2*c
  · have growth := LeanCycles.growth_mono (show d ≤ Bound c by unfold Bound; omega) deg.1
    refine Or.inl ⟨Samples.candidates_cover eq hc growth (Nat.le_refl _) (fun _ h _ => h), ?_⟩
    intro r hr late
    have le := canonical_cover pos growth hr late
    rwa [eq] at le
  · obtain ⟨a,j,r,good,counts,degree,big,low,term,hr,early,late,fix,th,ob⟩ :=
      twice_obstruction pos deg (by omega)
    rw [stretch_one] at good big
    have lower := counts 1
    rw [eq, stretch_one] at lower
    exact Or.inr ⟨a,j,r,good,lower,counts,degree,big,low,term,hr,early,late,fix,th,ob⟩

end Shift
end InteriorLR

#print axioms InteriorLR.Shift.alternative
