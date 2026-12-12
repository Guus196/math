import ArraysCore
import FlatsCode
import EffLeanMain

namespace CoreVisibility
open HiveFlowTransport EhrhartCells LeanCycles ArraysWindow FlatsCode

def Residual {rank : Nat} (boundary : PartitionBoundary rank) : Prop :=
  (∃ letters, CoreBoundary boundary letters) ∧ ¬ BaseVisible boundary

theorem prefix_bound (values : Nat → Nat) (limit index : Nat) (small : index ≤ limit) :
    values index ≤ ((List.range (limit + 1)).map values).sum :=
  le_sum_of_mem (List.mem_map.mpr ⟨index, List.mem_range.mpr (by omega), rfl⟩)

theorem all_positive_scales {values : Nat → Nat} {degree : Nat}
    (growth : GrowthDegree values degree) :
    ∃ bound : Nat, ∀ scale, 1 ≤ scale → values scale ≤ bound * scale ^ degree := by
  obtain ⟨factor, start, tailBound⟩ := growth
  let early := ((List.range (start + 1)).map values).sum
  refine ⟨factor + early, fun scale pos => ?_⟩
  by_cases late : start ≤ scale
  · exact Nat.le_trans (tailBound scale late) (Nat.mul_le_mul_right _ (by omega))
  · have limit : values scale ≤ early := prefix_bound values start scale (by omega)
    have power : 1 ≤ scale ^ degree := Nat.pow_pos pos
    exact Nat.le_trans (by omega : values scale ≤ factor + early)
      (by simpa using Nat.mul_le_mul_left (factor + early) power)

theorem ktt33_iff_residual_growth :
    EffLean.KTT33 ↔ ∃ exponent : Nat → Nat, ∀ (rank : Nat) (boundary : PartitionBoundary rank),
      Residual boundary → GrowthDegree (signedStretch boundary) (exponent (signedStretch boundary 1)) := by
  constructor
  · intro finite
    obtain ⟨exponent, growth⟩ := ktt33_iff_degree_bound.mp finite
    refine ⟨exponent, fun rank boundary remaining => ?_⟩
    obtain ⟨⟨letters, core⟩, _⟩ := remaining
    exact growth rank boundary (Nat.le_trans (by decide : 1 ≤ 2) core.2.2)
  · rintro ⟨exponent, growth⟩ count positive
    obtain ⟨visibleDegree, visibleGrowth⟩ := degree_bound_baseVisible
    let degree := fun base => exponent base + visibleDegree base
    refine ktt33_at_of_core count positive (((List.range (count + 1)).map degree).sum) ?_
    intro rank boundary letters core divides
    have order := prefix_bound degree count (signedStretch boundary 1)
      (Nat.le_of_dvd positive divides)
    apply all_positive_scales
    by_cases visible : BaseVisible boundary
    · exact growth_mono (Nat.le_trans (Nat.le_add_left _ _) order)
        (visibleGrowth rank boundary visible)
    · exact growth_mono (Nat.le_trans (Nat.le_add_right _ _) order)
        (growth rank boundary ⟨⟨letters, core⟩, visible⟩)

end CoreVisibility

#check @CoreVisibility.ktt33_iff_residual_growth
#print axioms CoreVisibility.ktt33_iff_residual_growth
