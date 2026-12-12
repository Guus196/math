import PolyNewton

/-!
# Endpoints of the day 12 poly round

Exact statements and standard axiom reports of the main theorems, together with
the library definitions they are about.
-/

#print HiveDichotomy.LR.RationalPolynomialLaw
#print HiveDichotomy.LR.EventualRationalPolynomialLaw
#print EhrhartCells.signedStretch
#print GeneralLR.signedMultiplicity
#print PolynomialGrowth.evaluate
#print HiveDichotomy.LR.LRPolynomialDegreeBridge
#print LeanCycles.GrowthDegree
#print EhrhartCells.Poly.tri
#print SchurBridge.partD
#print EhrhartCells.Poly.PolyLe
#print EhrhartCells.Poly.diff
#print EhrhartCells.Poly.diffIter
#print EhrhartCells.Poly.nsum
#print EhrhartCells.Poly.binom
#print EhrhartCells.Poly.fact
#print EhrhartCells.Poly.falling

#check @EhrhartCells.Poly.signed_lr_rational_polynomial_law
#check @EhrhartCells.Poly.signed_lr_polynomial_all_scales
#check @EhrhartCells.Poly.signed_lr_law_iff
#check @EhrhartCells.Poly.signed_lr_law_of_scale
#check @EhrhartCells.Poly.signed_lr_law_of_occupied
#check @EhrhartCells.Poly.count_identity
#check @EhrhartCells.Poly.chains_identity
#check @EhrhartCells.Poly.exact_of_shift_congruent
#check @EhrhartCells.Poly.cons_contains_iff
#check @EhrhartCells.Poly.signed_lr_positive_of_growth
#check @EhrhartCells.Poly.signed_lr_monomials_of_growth
#check @EhrhartCells.Poly.signed_lr_saturation_of_growth
#check @EhrhartCells.Poly.signed_lr_degree_iff
#check @EhrhartCells.Poly.signed_lr_degree_bridge
#check @EhrhartCells.Poly.signed_lr_degree_bridge_iff
#check @EhrhartCells.Poly.growthDegree_iff
#check @EhrhartCells.Poly.ktt33_iff_exact_degree_bound
#check @EhrhartCells.Poly.two_mul_tri
#check @EhrhartCells.Poly.stretch_le_pow
#check @EhrhartCells.Poly.signed_lr_degree_bound
#check @EhrhartCells.Poly.rank_three_line
#check @EhrhartCells.Poly.rank_three_saturation
#check @EhrhartCells.Poly.lr_growth_degree_le
#check @EhrhartCells.Poly.lr_finite_laws_bounded_rank
#check @EhrhartCells.Poly.entry_zero_of_row
#check @EhrhartCells.Poly.rowArray_eq_of_free_rows
#check @EhrhartCells.Poly.stretch_le_pow_rows
#check @EhrhartCells.Poly.growth_degree_of_length
#check @EhrhartCells.Poly.signed_lr_degree_bound_length
#check @EhrhartCells.Poly.lr_finite_laws_bounded_length
#check @EhrhartCells.Poly.line_of_linear_growth
#check @EhrhartCells.Poly.three_parts_line
#check @EhrhartCells.Poly.three_parts_saturation
#check @EhrhartCells.Poly.two_letter_growth_degree
#check @EhrhartCells.Poly.two_letter_exact_degree
#check @EhrhartCells.Poly.two_letter_two
#check @EhrhartCells.Poly.two_letter_three
#check @EhrhartCells.Poly.zero_of_polyLe
#check @EhrhartCells.Poly.polyLe_diff
#check @EhrhartCells.Poly.stretch_difference_zero
#check @EhrhartCells.Poly.stretch_eq_of_agree
#check @EhrhartCells.Poly.length_stretch_eq_of_agree
#check @EhrhartCells.Poly.two_letter_stretch_eq_of_agree
#check @EhrhartCells.Poly.two_letter_difference_zero
#check @EhrhartCells.Poly.newton_all
#check @EhrhartCells.Poly.newton_trunc
#check @EhrhartCells.Poly.stretch_newton
#check @EhrhartCells.Poly.binom_absorb
#check @EhrhartCells.Poly.fact_mul_binom
#check @EhrhartCells.Poly.stretch_factorial_law
#check @EhrhartCells.Poly.signed_lr_factorial_law
#check @EhrhartCells.Poly.two_letter_factorial_law
#check @LeanUniform.two_letter_sharp_growth

#print axioms EhrhartCells.Poly.signed_lr_rational_polynomial_law
#print axioms EhrhartCells.Poly.signed_lr_polynomial_all_scales
#print axioms EhrhartCells.Poly.signed_lr_law_iff
#print axioms EhrhartCells.Poly.signed_lr_law_of_scale
#print axioms EhrhartCells.Poly.signed_lr_law_of_occupied
#print axioms EhrhartCells.Poly.count_identity
#print axioms EhrhartCells.Poly.chains_identity
#print axioms EhrhartCells.Poly.exact_of_shift_congruent
#print axioms EhrhartCells.Poly.cons_contains_iff
#print axioms EhrhartCells.Poly.signed_lr_positive_of_growth
#print axioms EhrhartCells.Poly.signed_lr_monomials_of_growth
#print axioms EhrhartCells.Poly.signed_lr_saturation_of_growth
#print axioms EhrhartCells.Poly.signed_lr_degree_iff
#print axioms EhrhartCells.Poly.signed_lr_degree_bridge
#print axioms EhrhartCells.Poly.signed_lr_degree_bridge_iff
#print axioms EhrhartCells.Poly.growthDegree_iff
#print axioms EhrhartCells.Poly.ktt33_iff_exact_degree_bound
#print axioms EhrhartCells.Poly.two_mul_tri
#print axioms EhrhartCells.Poly.stretch_le_pow
#print axioms EhrhartCells.Poly.signed_lr_degree_bound
#print axioms EhrhartCells.Poly.rank_three_line
#print axioms EhrhartCells.Poly.rank_three_saturation
#print axioms EhrhartCells.Poly.lr_growth_degree_le
#print axioms EhrhartCells.Poly.lr_finite_laws_bounded_rank
#print axioms EhrhartCells.Poly.entry_zero_of_row
#print axioms EhrhartCells.Poly.rowArray_eq_of_free_rows
#print axioms EhrhartCells.Poly.stretch_le_pow_rows
#print axioms EhrhartCells.Poly.growth_degree_of_length
#print axioms EhrhartCells.Poly.signed_lr_degree_bound_length
#print axioms EhrhartCells.Poly.lr_finite_laws_bounded_length
#print axioms EhrhartCells.Poly.line_of_linear_growth
#print axioms EhrhartCells.Poly.three_parts_line
#print axioms EhrhartCells.Poly.three_parts_saturation
#print axioms EhrhartCells.Poly.two_letter_growth_degree
#print axioms EhrhartCells.Poly.two_letter_exact_degree
#print axioms EhrhartCells.Poly.two_letter_two
#print axioms EhrhartCells.Poly.two_letter_three
#print axioms EhrhartCells.Poly.zero_of_polyLe
#print axioms EhrhartCells.Poly.polyLe_diff
#print axioms EhrhartCells.Poly.stretch_difference_zero
#print axioms EhrhartCells.Poly.stretch_eq_of_agree
#print axioms EhrhartCells.Poly.length_stretch_eq_of_agree
#print axioms EhrhartCells.Poly.two_letter_stretch_eq_of_agree
#print axioms EhrhartCells.Poly.two_letter_difference_zero
#print axioms EhrhartCells.Poly.newton_all
#print axioms EhrhartCells.Poly.newton_trunc
#print axioms EhrhartCells.Poly.stretch_newton
#print axioms EhrhartCells.Poly.binom_absorb
#print axioms EhrhartCells.Poly.fact_mul_binom
#print axioms EhrhartCells.Poly.stretch_factorial_law
#print axioms EhrhartCells.Poly.signed_lr_factorial_law
#print axioms EhrhartCells.Poly.two_letter_factorial_law
#print axioms LeanUniform.two_letter_sharp_growth
