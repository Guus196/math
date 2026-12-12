import RealizeLR
import RealizeRow
import RealizeCol
import RealizeDiag
import RealizeRow2
import RealizeCol2
import RealizeHyp

/-!
# Realize · endpoints

`#print` of the definitions the statements use, then `#check` and `#print axioms` of every
main theorem of the round. The LR objects are the existing ones: `EhrhartCells.signedStretch`
(the count of integral hives of `t·b`, `littlewood_richardson_hives`) and `EffLean.KTT33`.
-/

#print EffLean.KTT33
#print EhrhartCells.signedStretch
#print LeanCycles.GrowthDegree
#print EffLean.Dq

#print Realize.HiveSum
#print Realize.weight
#print Realize.ProperDilation
#print Realize.HiveDecomposable
#print Realize.Irreducible
#print Realize.Bounded
#print Realize.IrreducibleBounded
#print Realize.LongIrreducible
#print Realize.lrDeg
#print Realize.lrPair
#print Realize.lrAxis
#print Realize.flatBoundary
#print Realize.reduceCols
#print Realize.dropPart
#print Realize.dropRow
#print Realize.lowerRow
#print Realize.liftRow
#print Realize.Lighter
#print Realize.RowReduced
#print Realize.RowReducedBounded
#print Realize.LongRowReduced
#print Realize.dropLastPart
#print Realize.dropCol
#print Realize.lowerCol
#print Realize.liftCol
#print Realize.liftColH

#print Realize.SameParts
#print Realize.dropRow2
#print Realize.vertGap
#print Realize.dropCol2
#print Realize.horizGap
#print Realize.dropHyp
#print Realize.northDiff
#print Realize.restrictH
#print Realize.liftHypH
#print Realize.eastDiff
#print Realize.dropLast
#print Realize.extPart
#print Realize.extBoundary

#check @Realize.growth_mul
#print axioms Realize.growth_mul
#check @Realize.growth_dilate
#print axioms Realize.growth_dilate
#check @Realize.stretch_dilate
#print axioms Realize.stretch_dilate
#check @Realize.dilation_reduces
#print axioms Realize.dilation_reduces
#check @Realize.stretch_le_mul_of_hiveSum
#print axioms Realize.stretch_le_mul_of_hiveSum
#check @Realize.growth_of_hiveSum
#print axioms Realize.growth_of_hiveSum
#check @Realize.weight_add
#print axioms Realize.weight_add
#check @Realize.growth_step
#print axioms Realize.growth_step
#check @Realize.growth_of_irreducible_upto
#print axioms Realize.growth_of_irreducible_upto
#check @Realize.growth_of_irreducible
#print axioms Realize.growth_of_irreducible
#check @Realize.bounded_upto
#print axioms Realize.bounded_upto
#check @Realize.ktt33_iff_irreducible_bounded
#print axioms Realize.ktt33_iff_irreducible_bounded
#check @Realize.minimal_counterexample
#print axioms Realize.minimal_counterexample
#check @Realize.growth_of_longIrreducible
#print axioms Realize.growth_of_longIrreducible
#check @Realize.lrFlag
#print axioms Realize.lrFlag
#check @Realize.lrFlag_all
#print axioms Realize.lrFlag_all
#check @Realize.ktt33_of_lr_reductions
#print axioms Realize.ktt33_of_lr_reductions
#check @Realize.lr_reduction_one
#print axioms Realize.lr_reduction_one
#check @Realize.lr_reduction_dilation
#print axioms Realize.lr_reduction_dilation
#check @Realize.lr_reduction_decomposable
#print axioms Realize.lr_reduction_decomposable
#check @Realize.lr_reduction_of_bound
#print axioms Realize.lr_reduction_of_bound
#check @Realize.lr_reduce
#print axioms Realize.lr_reduce
#check @Realize.ktt33_effective_lr
#print axioms Realize.ktt33_effective_lr
#check @Realize.ktt33_realized
#print axioms Realize.ktt33_realized
#check @Realize.lrDeg_le_Dq
#print axioms Realize.lrDeg_le_Dq
#check @Realize.rh_flat
#print axioms Realize.rh_flat
#check @Realize.hiveSum_of_flat
#print axioms Realize.hiveSum_of_flat
#check @Realize.hiveDecomposable_of_columns
#print axioms Realize.hiveDecomposable_of_columns
#check @Realize.horn_last
#print axioms Realize.horn_last
#check @Realize.horn_last_part
#print axioms Realize.horn_last_part
#check @Realize.irreducible_no_columns
#print axioms Realize.irreducible_no_columns
#check @Realize.horn_first
#print axioms Realize.horn_first
#check @Realize.forced_row
#print axioms Realize.forced_row
#check @Realize.stretch_dropRow
#print axioms Realize.stretch_dropRow
#check @Realize.weight_dropRow
#print axioms Realize.weight_dropRow
#check @Realize.lighter_of_tight
#print axioms Realize.lighter_of_tight
#check @Realize.stretch_le_one_of_rank
#print axioms Realize.stretch_le_one_of_rank
#check @Realize.rowReduced_rank
#print axioms Realize.rowReduced_rank
#check @Realize.rowReduced_shape
#print axioms Realize.rowReduced_shape
#check @Realize.growth_of_rowReduced_upto
#print axioms Realize.growth_of_rowReduced_upto
#check @Realize.bounded_upto_rowReduced
#print axioms Realize.bounded_upto_rowReduced
#check @Realize.ktt33_iff_rowReduced_bounded
#print axioms Realize.ktt33_iff_rowReduced_bounded
#check @Realize.minimal_counterexample_rowReduced
#print axioms Realize.minimal_counterexample_rowReduced
#check @Realize.growth_of_longRowReduced
#print axioms Realize.growth_of_longRowReduced
#check @Realize.ktt33_rowReduced
#print axioms Realize.ktt33_rowReduced
#check @Realize.irreducible_nu_pos
#print axioms Realize.irreducible_nu_pos
#check @Realize.rowReduced_shape_all
#print axioms Realize.rowReduced_shape_all
#check @Realize.minimal_counterexample_shape
#print axioms Realize.minimal_counterexample_shape
#check @Realize.horn_left
#print axioms Realize.horn_left
#check @Realize.forced_col
#print axioms Realize.forced_col
#check @Realize.stretch_dropCol
#print axioms Realize.stretch_dropCol
#check @Realize.weight_dropCol
#print axioms Realize.weight_dropCol
#check @Realize.lighter_of_colTight
#print axioms Realize.lighter_of_colTight
#check @Realize.rowReduced_shape_full
#print axioms Realize.rowReduced_shape_full
#check @Realize.minimal_counterexample_full
#print axioms Realize.minimal_counterexample_full
#check @Realize.rowReduced_final
#print axioms Realize.rowReduced_final
#check @Realize.minimal_counterexample_final
#print axioms Realize.minimal_counterexample_final
#check @Realize.bh_outer
#print axioms Realize.bh_outer
#check @Realize.eastDiff_lo
#print axioms Realize.eastDiff_lo
#check @Realize.eastDiff_hi
#print axioms Realize.eastDiff_hi
#check @Realize.forced_diag
#print axioms Realize.forced_diag
#check @Realize.drop_rim
#print axioms Realize.drop_rim
#check @Realize.lift_feasible
#print axioms Realize.lift_feasible
#check @Realize.stretch_same
#print axioms Realize.stretch_same
#check @Realize.weight_same
#print axioms Realize.weight_same
#check @Realize.sameParts_dropLast
#print axioms Realize.sameParts_dropLast
#check @Realize.sameParts_ext
#print axioms Realize.sameParts_ext
#check @Realize.dilation_extends
#print axioms Realize.dilation_extends
#check @Realize.hiveSum_extends
#print axioms Realize.hiveSum_extends
#check @Realize.decomposable_extends
#print axioms Realize.decomposable_extends
#check @Realize.irreducible_drop
#print axioms Realize.irreducible_drop
#check @Realize.lighter_drop
#print axioms Realize.lighter_drop
#check @Realize.rowReduced_drop
#print axioms Realize.rowReduced_drop
#check @Realize.minimal_counterexample_rank
#print axioms Realize.minimal_counterexample_rank
#check @Realize.rankExact_of_rowReduced
#print axioms Realize.rankExact_of_rowReduced
#check @Realize.ktt33_rankExact
#print axioms Realize.ktt33_rankExact
#check @Realize.diag_nat
#print axioms Realize.diag_nat
#check @Realize.vertGap_step
#print axioms Realize.vertGap_step
#check @Realize.vertGap_mono
#print axioms Realize.vertGap_mono
#check @Realize.vertGap_first
#print axioms Realize.vertGap_first
#check @Realize.vertGap_last
#print axioms Realize.vertGap_last
#check @Realize.horn_row2
#print axioms Realize.horn_row2
#check @Realize.forced_row2
#print axioms Realize.forced_row2
#check @Realize.rim_consistent2
#print axioms Realize.rim_consistent2
#check @Realize.lowerRow2_inside
#print axioms Realize.lowerRow2_inside
#check @Realize.lowerRow2_feasible
#print axioms Realize.lowerRow2_feasible
#check @Realize.lowerRow2_inj
#print axioms Realize.lowerRow2_inj
#check @Realize.liftRow2_upper
#print axioms Realize.liftRow2_upper
#check @Realize.liftRow2_feasible
#print axioms Realize.liftRow2_feasible
#check @Realize.liftRow2_inj
#print axioms Realize.liftRow2_inj
#check @Realize.stretch_dropRow2
#print axioms Realize.stretch_dropRow2
#check @Realize.weight_dropRow2
#print axioms Realize.weight_dropRow2
#check @Realize.lighter_of_tight2
#print axioms Realize.lighter_of_tight2
#check @Realize.rowReduced_row2
#print axioms Realize.rowReduced_row2
#check @Realize.stretch_le_one_of_rank2
#print axioms Realize.stretch_le_one_of_rank2
#check @Realize.rowReduced_rank3
#print axioms Realize.rowReduced_rank3
#check @Realize.minimal_counterexample_sym
#print axioms Realize.minimal_counterexample_sym
#check @Realize.ktt33_symExact
#print axioms Realize.ktt33_symExact
#check @Realize.horizGap_step
#print axioms Realize.horizGap_step
#check @Realize.horizGap_mono
#print axioms Realize.horizGap_mono
#check @Realize.horizGap_first
#print axioms Realize.horizGap_first
#check @Realize.horizGap_last
#print axioms Realize.horizGap_last
#check @Realize.horn_col2
#print axioms Realize.horn_col2
#check @Realize.forced_col2
#print axioms Realize.forced_col2
#check @Realize.rim_consistent_col2
#print axioms Realize.rim_consistent_col2
#check @Realize.lowerCol2_inside
#print axioms Realize.lowerCol2_inside
#check @Realize.lowerCol2_feasible
#print axioms Realize.lowerCol2_feasible
#check @Realize.lowerCol2_inj
#print axioms Realize.lowerCol2_inj
#check @Realize.liftCol2_right
#print axioms Realize.liftCol2_right
#check @Realize.liftCol2_feasible
#print axioms Realize.liftCol2_feasible
#check @Realize.liftCol2_inj
#print axioms Realize.liftCol2_inj
#check @Realize.stretch_dropCol2
#print axioms Realize.stretch_dropCol2
#check @Realize.weight_dropCol2
#print axioms Realize.weight_dropCol2
#check @Realize.lighter_of_col2Tight
#print axioms Realize.lighter_of_col2Tight
#check @Realize.rowReduced_col2
#print axioms Realize.rowReduced_col2
#check @Realize.minimal_counterexample_explicit
#print axioms Realize.minimal_counterexample_explicit
#check @Realize.ktt33_explicit
#print axioms Realize.ktt33_explicit
#check @Realize.northDiff_step
#print axioms Realize.northDiff_step
#check @Realize.northDiff_lo
#print axioms Realize.northDiff_lo
#check @Realize.northDiff_hi
#print axioms Realize.northDiff_hi
#check @Realize.bh_hyp_outer
#print axioms Realize.bh_hyp_outer
#check @Realize.horn_hyp_gap
#print axioms Realize.horn_hyp_gap
#check @Realize.horn_hyp
#print axioms Realize.horn_hyp
#check @Realize.forced_hyp
#print axioms Realize.forced_hyp
#check @Realize.inner_hyp
#print axioms Realize.inner_hyp
#check @Realize.restrictH_rim
#print axioms Realize.restrictH_rim
#check @Realize.liftHyp_rim
#print axioms Realize.liftHyp_rim
#check @Realize.rh_eq_on
#print axioms Realize.rh_eq_on
#check @Realize.lowerHyp_inside
#print axioms Realize.lowerHyp_inside
#check @Realize.lowerHyp_feasible
#print axioms Realize.lowerHyp_feasible
#check @Realize.lowerHyp_inj
#print axioms Realize.lowerHyp_inj
#check @Realize.liftHyp_inside
#print axioms Realize.liftHyp_inside
#check @Realize.liftHyp_feasible
#print axioms Realize.liftHyp_feasible
#check @Realize.liftHyp_inj
#print axioms Realize.liftHyp_inj
#check @Realize.stretch_dropHyp
#print axioms Realize.stretch_dropHyp
#check @Realize.weight_dropHyp
#print axioms Realize.weight_dropHyp
#check @Realize.lighter_of_hypTight
#print axioms Realize.lighter_of_hypTight
#check @Realize.rowReduced_hyp
#print axioms Realize.rowReduced_hyp
#check @Realize.minimal_counterexample_strict
#print axioms Realize.minimal_counterexample_strict
#check @Realize.ktt33_strict
#print axioms Realize.ktt33_strict
