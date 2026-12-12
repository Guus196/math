import EffLeanLR
import EffLeanFulton
import EffLeanSumset
import EffLeanSharp
import EffLeanMain

/-!
# Endpoints of the day-12 `effective-lean` round

Prints the exact hypotheses (`#print` of every definition that occurs in an endpoint type),
the endpoint types (`#check @`) and their axioms (`#print axioms`). The replay of record
(`build.sh`) fails on any axiom other than `propext`, `Classical.choice`, `Quot.sound`.
-/

/-! ## Interface definitions (the unformalized geometry enters only through these) -/

#print EffLean.PairData
#print EffLean.PairData.Below
#print EffLean.Factor
#print EffLean.Reduction
#print EffLean.JetLengths
#print EffLean.JetData
#print EffLean.AxisFunctions
#print EffLean.ThreeFlag
#print EffLean.KTT33
#print LeanCycles.GrowthDegree

/-! ## Arithmetic definitions -/

#print EffLean.pairs
#print EffLean.multichoose
#print EffLean.R
#print EffLean.P
#print EffLean.S
#print EffLean.Qstar
#print EffLean.Qbound
#print EffLean.Q1a
#print EffLean.Admissible
#print EffLean.splitMax
#print EffLean.divMax
#print EffLean.entries
#print EffLean.stepVal
#print EffLean.table
#print EffLean.degreeBound
#print EffLean.D5a

/-! ## Main endpoints (conditional on `ThreeFlagAbove` and `Reduction`; `c = 1` unconditional) -/

#print EffLean.ThreeFlagAbove
#check @EffLean.ktt33_effective
#print axioms EffLean.ktt33_effective
#check @EffLean.ktt33_effective_closed
#print axioms EffLean.ktt33_effective_closed
#check @EffLean.lr_bounds_of_reductions_above
#print axioms EffLean.lr_bounds_of_reductions_above
#check @EffLean.lr_growth_of_axis_bound_above
#print axioms EffLean.lr_growth_of_axis_bound_above
#check @EffLean.growth_of_one
#print axioms EffLean.growth_of_one
#check @EffLean.threeFlagAbove_of_threeFlag
#print axioms EffLean.threeFlagAbove_of_threeFlag
#check @GrowthBary.fulton_all_ranks
#print axioms GrowthBary.fulton_all_ranks
#check @LeanCycles.ktt33_of_degree_bound
#print axioms LeanCycles.ktt33_of_degree_bound

/-! ## LR endpoints with the realization for every `c ≥ 1` (`ThreeFlag`) -/

#check @EffLean.lr_bounds_of_growth
#print axioms EffLean.lr_bounds_of_growth

#check @EffLean.effective_ktt33
#print axioms EffLean.effective_ktt33
#check @EffLean.effective_ktt33_closed
#print axioms EffLean.effective_ktt33_closed
#check @EffLean.lr_bounds_of_reductions
#print axioms EffLean.lr_bounds_of_reductions
#check @EffLean.ktt33_of_reductions
#print axioms EffLean.ktt33_of_reductions
#check @EffLean.ktt33_of_axis_bound
#print axioms EffLean.ktt33_of_axis_bound
#check @EffLean.lr_growth_of_axis_bound
#print axioms EffLean.lr_growth_of_axis_bound

/-! ## The induction of effective §2.2 -/

#check @EffLean.degree_bound_of_reductions
#print axioms EffLean.degree_bound_of_reductions
#check @EffLean.effective_degree_bound
#print axioms EffLean.effective_degree_bound
#check @EffLean.effective_degree_bound_1a
#print axioms EffLean.effective_degree_bound_1a
#check @EffLean.effective_degree_bound_closed
#print axioms EffLean.effective_degree_bound_closed
#check @EffLean.factor_bound
#print axioms EffLean.factor_bound
#check @EffLean.divisible_bound
#print axioms EffLean.divisible_bound

/-! ## The irregularity estimate of effective §1.5 (unconditional arithmetic) -/

#check @EffLean.irregularity_bound
#print axioms EffLean.irregularity_bound
#check @EffLean.irregularity_bound_1a
#print axioms EffLean.irregularity_bound_1a
#check @EffLean.jet_bound
#print axioms EffLean.jet_bound
#check @EffLean.jet_core
#print axioms EffLean.jet_core
#check @EffLean.chain_bound
#print axioms EffLean.chain_bound
#check @EffLean.four_b
#print axioms EffLean.four_b
#check @EffLean.product_length_le
#print axioms EffLean.product_length_le

/-! ## The recursion (5), the closed form (5a) and values (unconditional arithmetic) -/

#check @EffLean.degreeBound_admissible
#print axioms EffLean.degreeBound_admissible
#check @EffLean.D5a_admissible
#print axioms EffLean.D5a_admissible
#check @EffLean.degreeBound_eq_of_admissible
#print axioms EffLean.degreeBound_eq_of_admissible
#check @EffLean.degreeBound_Q1a_eq
#print axioms EffLean.degreeBound_Q1a_eq
#check @EffLean.D5a_prod
#print axioms EffLean.D5a_prod
#check @EffLean.D5a_growth
#print axioms EffLean.D5a_growth
#check @EffLean.D5a_le_explicit
#print axioms EffLean.D5a_le_explicit
#check @EffLean.Admissible.sum_le_prod
#print axioms EffLean.Admissible.sum_le_prod
#check @EffLean.Admissible.split_mul
#print axioms EffLean.Admissible.split_mul
#check @EffLean.succ_le_multichoose
#print axioms EffLean.succ_le_multichoose
#check @EffLean.le_multichoose
#print axioms EffLean.le_multichoose
#check @EffLean.R_closed
#print axioms EffLean.R_closed
#check @EffLean.Qstar_mono
#print axioms EffLean.Qstar_mono
#check @EffLean.Qstar_le_Q1a
#print axioms EffLean.Qstar_le_Q1a
#check @EffLean.Qbound_values
#print axioms EffLean.Qbound_values
#check @EffLean.Q1a_values
#print axioms EffLean.Q1a_values
#check @EffLean.Qjet_values
#print axioms EffLean.Qjet_values
#check @EffLean.degreeBound_Qbound_values
#print axioms EffLean.degreeBound_Qbound_values
#check @EffLean.degreeBound_Q1a_values
#print axioms EffLean.degreeBound_Q1a_values
#check @EffLean.degreeBound_Qjet_values
#print axioms EffLean.degreeBound_Qjet_values
#check @EffLean.D5a_values
#print axioms EffLean.D5a_values

/-! ## Product-span inequalities for actual LR coefficients (unconditional, all ranks) -/

#print EffLean.lexLt
#print EffLean.addFib
#check @EffLean.sumset_count
#print axioms EffLean.sumset_count
#check @EffLean.fiber_sumset
#print axioms EffLean.fiber_sumset
#check @EffLean.stretch_superadditive
#print axioms EffLean.stretch_superadditive
#check @EffLean.stretch_linear_lower
#print axioms EffLean.stretch_linear_lower
#check @EffLean.stretch_step_lower
#print axioms EffLean.stretch_step_lower
#check @EffLean.stretch_divisibility
#print axioms EffLean.stretch_divisibility
#check @EffLean.stretch_split
#print axioms EffLean.stretch_split

/-! ## Consistency and sharpness of the formalized interface -/

#check @EffLean.jetLengths_sharp_4
#print axioms EffLean.jetLengths_sharp_4
#check @EffLean.jetLengths_sharp_5
#print axioms EffLean.jetLengths_sharp_5
#check @EffLean.jetData_sharp_4
#print axioms EffLean.jetData_sharp_4
#check @EffLean.jetData_sharp_5
#print axioms EffLean.jetData_sharp_5
#check @EffLean.degree_bound_attained_5
#print axioms EffLean.degree_bound_attained_5
#check @EffLean.degree_bound_attained_6
#print axioms EffLean.degree_bound_attained_6

/-! ### Sharpness for every `m` (unconditional) -/

#check @EffLean.chain_extremal
#print axioms EffLean.chain_extremal
#check @EffLean.jetLengths_sharp
#print axioms EffLean.jetLengths_sharp
#check @EffLean.jetData_sharp
#print axioms EffLean.jetData_sharp
#check @EffLean.qbound_exact
#print axioms EffLean.qbound_exact
#check @EffLean.qstar_exact
#print axioms EffLean.qstar_exact
#check @EffLean.terminal_attained
#print axioms EffLean.terminal_attained
#check @EffLean.Dq_values
#print axioms EffLean.Dq_values
#check @EffLean.Dq_growth
#print axioms EffLean.Dq_growth
#check @EffLean.Dq_admissible
#print axioms EffLean.Dq_admissible
#check @EffLean.degreeBound_Qbound_eq
#print axioms EffLean.degreeBound_Qbound_eq
#check @EffLean.Dq_le_D5a
#print axioms EffLean.Dq_le_D5a
#check @EffLean.Dq_le_explicit
#print axioms EffLean.Dq_le_explicit
#check @EffLean.degree_bound_attained
#print axioms EffLean.degree_bound_attained

/-! ### Main endpoint with the refined bound in closed form -/

#print EffLean.Dq
#check @EffLean.ktt33_effective_refined
#print axioms EffLean.ktt33_effective_refined
