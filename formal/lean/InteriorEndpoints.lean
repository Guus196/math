import InteriorThree
import InteriorStrict
import InteriorSamples
import InteriorResolve
import InteriorReduce
import InteriorSectionGap
import InteriorAlternative
import InteriorRankTest

#print GeneralLR.signedMultiplicity
#print EhrhartCells.signedStretch
#print PolynomialGrowth.evaluate
#print GrowthBary.FlatFixing
#print GrowthBary.RelInterior
#print LeanCycles.GrowthDegree
#print InteriorLR.ExactDegree
#print InteriorLR.Inner
#print InteriorLR.interiorCount
#check @InteriorLR.cell_reciprocity
#print axioms InteriorLR.cell_reciprocity
#check @InteriorLR.count_dual_lattice
#print axioms InteriorLR.count_dual_lattice
#check @InteriorLR.reference_exists
#print axioms InteriorLR.reference_exists
#check @InteriorLR.Reference.perturb_identity
#print axioms InteriorLR.Reference.perturb_identity
#check @InteriorLR.wide_exists
#print axioms InteriorLR.wide_exists
#check @InteriorLR.count_inner
#print axioms InteriorLR.count_inner
#check @InteriorLR.reciprocity
#print axioms InteriorLR.reciprocity
#check @InteriorLR.negative_nonzero_iff
#print axioms InteriorLR.negative_nonzero_iff
#check @InteriorLR.codegree_from_polynomial
#print axioms InteriorLR.codegree_from_polynomial
#check @InteriorLR.codegree_le
#print axioms InteriorLR.codegree_le
#check @InteriorLR.interior_at_degree
#print axioms InteriorLR.interior_at_degree
#check @InteriorLR.signed_reciprocity
#print axioms InteriorLR.signed_reciprocity
#check @InteriorLR.degree_of_span
#print axioms InteriorLR.degree_of_span
#check @InteriorLR.degree_lt_fiber
#print axioms InteriorLR.degree_lt_fiber
#check @InteriorLR.degree_bound_at_flat
#print axioms InteriorLR.degree_bound_at_flat
#check @InteriorLR.lr_codegree_sandwich
#print axioms InteriorLR.lr_codegree_sandwich
#print InteriorLR.extension
#print InteriorLR.volume
#print InteriorLR.Late
#print InteriorLR.OneResidue
#check @InteriorLR.extension_law
#print axioms InteriorLR.extension_law
#check @InteriorLR.offset_diff_zero
#print axioms InteriorLR.offset_diff_zero
#check @InteriorLR.volume_pos
#print axioms InteriorLR.volume_pos
#check @InteriorLR.volume_shift
#print axioms InteriorLR.volume_shift
#check @InteriorLR.late_identity
#print axioms InteriorLR.late_identity
#check @InteriorLR.late_volume
#print axioms InteriorLR.late_volume
#check @InteriorLR.late_degree
#print axioms InteriorLR.late_degree
#check @InteriorLR.late_laws
#print axioms InteriorLR.late_laws
#check @InteriorLR.reversible_closure
#print axioms InteriorLR.reversible_closure
#check @InteriorLR.reversible_rank
#print axioms InteriorLR.reversible_rank
#check @InteriorLR.boundary_ge_twice_degree
#print axioms InteriorLR.boundary_ge_twice_degree
#check @InteriorLR.improved_sandwich
#print axioms InteriorLR.improved_sandwich
#check @InteriorLR.cycle_mod
#print axioms InteriorLR.cycle_mod
#check @InteriorLR.one_residue_rank
#print axioms InteriorLR.one_residue_rank
#check @InteriorLR.boundary_with_residue
#print axioms InteriorLR.boundary_with_residue
#check @InteriorLR.boundary_growth
#print axioms InteriorLR.boundary_growth
#check @InteriorLR.cubic_boundary
#print axioms InteriorLR.cubic_boundary
#check @InteriorLR.cubic_four
#print axioms InteriorLR.cubic_four
#check @InteriorLR.degree_small_strict
#print axioms InteriorLR.degree_small_strict
#check @InteriorLR.three_degree_le_three
#print axioms InteriorLR.three_degree_le_three
#check @InteriorLR.three_rank_four
#print axioms InteriorLR.three_rank_four
#check @InteriorLR.three_length_four
#print axioms InteriorLR.three_length_four
#print InteriorLR.Half.Strict
#print InteriorLR.Half.Compatible
#print InteriorLR.Half.Patch
#print InteriorLR.Half.Apart
#check @InteriorLR.Half.decomposes
#print axioms InteriorLR.Half.decomposes
#check @InteriorLR.Half.mobile_near
#print axioms InteriorLR.Half.mobile_near
#check @InteriorLR.Half.packing
#print axioms InteriorLR.Half.packing
#check @InteriorLR.Half.strict_count
#print axioms InteriorLR.Half.strict_count
#check @InteriorLR.Half.grid_bound
#print axioms InteriorLR.Half.grid_bound
#check @InteriorLR.Half.exp_degree
#print axioms InteriorLR.Half.exp_degree
#check @InteriorLR.Half.strict_growth
#print axioms InteriorLR.Half.strict_growth
#check @InteriorLR.Half.strict_two_laws
#print axioms InteriorLR.Half.strict_two_laws
#print InteriorLR.Approx.Classes
#print InteriorLR.Approx.Block
#print InteriorLR.Samples.law
#print InteriorLR.Samples.candidates
#check @InteriorLR.small_basis
#print axioms InteriorLR.small_basis
#check @InteriorLR.fiber_sites
#print axioms InteriorLR.fiber_sites
#check @InteriorLR.Approx.box
#print axioms InteriorLR.Approx.box
#check @InteriorLR.Approx.round
#print axioms InteriorLR.Approx.round
#check @InteriorLR.Approx.radix_step
#print axioms InteriorLR.Approx.radix_step
#check @InteriorLR.Approx.classes_le
#print axioms InteriorLR.Approx.classes_le
#check @InteriorLR.Approx.coset_map
#print axioms InteriorLR.Approx.coset_map
#check @InteriorLR.Approx.ratio
#print axioms InteriorLR.Approx.ratio
#check @InteriorLR.linear_cover
#print axioms InteriorLR.linear_cover
#check @InteriorLR.canonical_cover
#print axioms InteriorLR.canonical_cover
#check @InteriorLR.strict_two_cover
#print axioms InteriorLR.strict_two_cover
#check @InteriorLR.Samples.reconstruct
#print axioms InteriorLR.Samples.reconstruct
#check @InteriorLR.Samples.agree
#print axioms InteriorLR.Samples.agree
#check @InteriorLR.Samples.candidates_length
#print axioms InteriorLR.Samples.candidates_length
#check @InteriorLR.Samples.candidates_cover
#print axioms InteriorLR.Samples.candidates_cover
#print InteriorLR.Separates
#print InteriorLR.Half.Exposed
#print InteriorLR.Half.Known
#print InteriorLR.Shift.Holds
#print InteriorLR.Shift.Descent
#print InteriorLR.Shift.Reduced
#print InteriorLR.Corner.edge
#print InteriorLR.Corner.trim
#check @InteriorLR.growth_of_sites
#print axioms InteriorLR.growth_of_sites
#check @InteriorLR.min_sites
#print axioms InteriorLR.min_sites
#check @InteriorLR.base_sites
#print axioms InteriorLR.base_sites
#check @InteriorLR.Half.exposed_of_double
#print axioms InteriorLR.Half.exposed_of_double
#check @InteriorLR.Half.exposed_of_step
#print axioms InteriorLR.Half.exposed_of_step
#check @InteriorLR.Half.exposed_free
#print axioms InteriorLR.Half.exposed_free
#check @InteriorLR.Half.exposed_sites
#print axioms InteriorLR.Half.exposed_sites
#check @InteriorLR.Half.tied_all
#print axioms InteriorLR.Half.tied_all
#check @InteriorLR.Half.local_growth
#print axioms InteriorLR.Half.local_growth
#check @InteriorLR.Half.local_laws
#print axioms InteriorLR.Half.local_laws
#check @InteriorLR.Shift.section_count
#print axioms InteriorLR.Shift.section_count
#check @InteriorLR.Shift.strict_loss
#print axioms InteriorLR.Shift.strict_loss
#check @InteriorLR.Shift.transfer
#print axioms InteriorLR.Shift.transfer
#check @InteriorLR.Shift.degree_iff
#print axioms InteriorLR.Shift.degree_iff
#check @InteriorLR.Shift.exact_degree
#print axioms InteriorLR.Shift.exact_degree
#check @InteriorLR.Corner.holds_iff
#print axioms InteriorLR.Corner.holds_iff
#check @InteriorLR.Corner.drops
#print axioms InteriorLR.Corner.drops
#check @InteriorLR.Corner.cut_rim
#print axioms InteriorLR.Corner.cut_rim
#check @InteriorLR.Shift.one_survivor
#print axioms InteriorLR.Shift.one_survivor
#check @InteriorLR.Shift.descent_effect
#print axioms InteriorLR.Shift.descent_effect
#check @InteriorLR.Shift.reduce_degree
#print axioms InteriorLR.Shift.reduce_degree
#check @InteriorLR.Shift.reduced_laws
#print axioms InteriorLR.Shift.reduced_laws
#check @InteriorLR.Corner.reduction
#print axioms InteriorLR.Corner.reduction
#check @InteriorLR.Corner.reduced_width
#print axioms InteriorLR.Corner.reduced_width
#check @InteriorLR.Corner.singleton_corner
#print axioms InteriorLR.Corner.singleton_corner
#print InteriorLR.Displacement
#print InteriorLR.Shift.Controls
#print InteriorLR.Shift.Nontrivial
#print InteriorLR.Shift.Terminal
#check @InteriorLR.move_at
#print axioms InteriorLR.move_at
#check @InteriorLR.displacement_iff
#print axioms InteriorLR.displacement_iff
#check @InteriorLR.displacement_basis
#print axioms InteriorLR.displacement_basis
#check @InteriorLR.Shift.rerim_rh
#print axioms InteriorLR.Shift.rerim_rh
#check @InteriorLR.Shift.lift_rh
#print axioms InteriorLR.Shift.lift_rh
#check @InteriorLR.Shift.nested
#print axioms InteriorLR.Shift.nested
#check @InteriorLR.Shift.degree_loss
#print axioms InteriorLR.Shift.degree_loss
#check @InteriorLR.Shift.degree_of_new_flats
#print axioms InteriorLR.Shift.degree_of_new_flats
#check @InteriorLR.Shift.row_rank
#print axioms InteriorLR.Shift.row_rank
#check @InteriorLR.Shift.full_rows
#print axioms InteriorLR.Shift.full_rows
#check @InteriorLR.Shift.codimension
#print axioms InteriorLR.Shift.codimension
#check @InteriorLR.Shift.cut_codimension
#print axioms InteriorLR.Shift.cut_codimension
#check @InteriorLR.Shift.equal_degree_iff
#print axioms InteriorLR.Shift.equal_degree_iff
#check @InteriorLR.Shift.lift_interior
#print axioms InteriorLR.Shift.lift_interior
#check @InteriorLR.Shift.interior_le
#print axioms InteriorLR.Shift.interior_le
#check @InteriorLR.Shift.codegree_mono
#print axioms InteriorLR.Shift.codegree_mono
#check @InteriorLR.Corner.loss_iff
#print axioms InteriorLR.Corner.loss_iff
#check @InteriorLR.Shift.rim_order
#print axioms InteriorLR.Shift.rim_order
#check @InteriorLR.Shift.normalize
#print axioms InteriorLR.Shift.normalize
#check @InteriorLR.Shift.normalize_cut
#print axioms InteriorLR.Shift.normalize_cut
#check @InteriorLR.Shift.terminal_exists
#print axioms InteriorLR.Shift.terminal_exists
#check @InteriorLR.Shift.terminal_codegree
#print axioms InteriorLR.Shift.terminal_codegree
#check @InteriorLR.Shift.Terminal.raw_loss
#print axioms InteriorLR.Shift.Terminal.raw_loss
#check @InteriorLR.Shift.Terminal.no_margin
#print axioms InteriorLR.Shift.Terminal.no_margin
#check @InteriorLR.Shift.Terminal.squarefree
#print axioms InteriorLR.Shift.Terminal.squarefree
#check @InteriorLR.Shift.section_diff
#print axioms InteriorLR.Shift.section_diff
#check @InteriorLR.Shift.rank_below
#print axioms InteriorLR.Shift.rank_below
#check @InteriorLR.Shift.below_mod
#print axioms InteriorLR.Shift.below_mod
#check @InteriorLR.Shift.refine_order
#print axioms InteriorLR.Shift.refine_order
#check @InteriorLR.Shift.separated_gap
#print axioms InteriorLR.Shift.separated_gap
#check @InteriorLR.Shift.violated_gap
#print axioms InteriorLR.Shift.violated_gap
#check @InteriorLR.Shift.missed_interior
#print axioms InteriorLR.Shift.missed_interior
#check @InteriorLR.Shift.gap
#print axioms InteriorLR.Shift.gap
#print InteriorLR.Shift.Thin
#print InteriorLR.Shift.ThinSet
#print InteriorLR.Shift.Obstruction
#print InteriorLR.Shift.Bound
#print InteriorLR.Shift.Listed
#check @InteriorLR.Shift.Thin.upper
#print axioms InteriorLR.Shift.Thin.upper
#check @InteriorLR.Shift.inner_lower
#print axioms InteriorLR.Shift.inner_lower
#check @InteriorLR.Shift.Thin.shift
#print axioms InteriorLR.Shift.Thin.shift
#check @InteriorLR.Shift.Thin.late
#print axioms InteriorLR.Shift.Thin.late
#check @InteriorLR.Shift.thin_of_test
#print axioms InteriorLR.Shift.thin_of_test
#check @InteriorLR.short_volume
#print axioms InteriorLR.short_volume
#check @InteriorLR.Shift.Thin.degree
#print axioms InteriorLR.Shift.Thin.degree
#check @InteriorLR.Shift.Thin.explicit
#print axioms InteriorLR.Shift.Thin.explicit
#check @InteriorLR.Shift.thin_laws
#print axioms InteriorLR.Shift.thin_laws
#check @InteriorLR.Shift.thin_sum_bound
#print axioms InteriorLR.Shift.thin_sum_bound
#check @InteriorLR.Shift.double_unique
#print axioms InteriorLR.Shift.double_unique
#check @InteriorLR.Shift.thin_degree_gain
#print axioms InteriorLR.Shift.thin_degree_gain
#check @InteriorLR.Shift.obstruction_of_minimal
#print axioms InteriorLR.Shift.obstruction_of_minimal
#check @InteriorLR.Shift.descend
#print axioms InteriorLR.Shift.descend
#check @InteriorLR.Shift.twice_obstruction
#print axioms InteriorLR.Shift.twice_obstruction
#check @InteriorLR.Shift.fixed_at_scale
#print axioms InteriorLR.Shift.fixed_at_scale
#check @InteriorLR.Shift.Terminal.detect
#print axioms InteriorLR.Shift.Terminal.detect
#check @InteriorLR.Shift.Terminal.no_common
#print axioms InteriorLR.Shift.Terminal.no_common
#check @InteriorLR.Shift.alternative
#print axioms InteriorLR.Shift.alternative
#print InteriorLR.Shift.Tight
#print InteriorLR.Shift.SpansTight
#print InteriorLR.Shift.RankObstruction
#check @InteriorLR.Shift.tight_span
#print axioms InteriorLR.Shift.tight_span
#check @InteriorLR.Shift.tight_loss
#print axioms InteriorLR.Shift.tight_loss
#check @InteriorLR.Shift.rank_obstruction_of_minimal
#print axioms InteriorLR.Shift.rank_obstruction_of_minimal
#check @InteriorLR.Shift.tight_descend
#print axioms InteriorLR.Shift.tight_descend
