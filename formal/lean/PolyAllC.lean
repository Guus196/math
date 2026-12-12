import AllCCollinear
import PolyExact

/-!
# Consequences for ordinary LR positivity under quadratic growth

`AllCPositivity.signed_lr_positive_of_polynomial` and
`AllCPositivity.signed_lr_monomials_of_polynomial` (overnight round of
11 December, directory `overnight/allc-lean`, compiled here unchanged) assume the
rational polynomial law at every scale as an explicit hypothesis. The theorem
`signed_lr_rational_polynomial_law` of this round discharges that hypothesis
whenever the multiplicity is positive. Quadratic growth remains a hypothesis.
-/

namespace EhrhartCells.Poly

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR PolynomialGrowth

/-- Monomial positivity with constant term one, for positive multiplicity and
    quadratic growth, at every natural scale. -/
theorem signed_lr_positive_of_growth {n : Nat} (b : PartitionBoundary n)
    (positive : 0 < signedMultiplicity b) (growth : GrowthAtMostTwo (signedStretch b)) :
    ∃ D a b' c : Int, 0 < D ∧
      (∀ t : Nat, a * ((t : Int) * t) + b' * t + c = D * (signedStretch b t : Int)) ∧
      0 ≤ a ∧ 0 ≤ b' ∧ c = D :=
  AllCPositivity.signed_lr_positive_of_polynomial b growth
    (signed_lr_rational_polynomial_law b positive)

/-- Natural-number form: `D * f(t) = A t² + B t + D` at every scale. -/
theorem signed_lr_monomials_of_growth {n : Nat} (b : PartitionBoundary n)
    (positive : 0 < signedMultiplicity b) (growth : GrowthAtMostTwo (signedStretch b)) :
    ∃ D A B : Nat, 0 < D ∧ ∀ t : Nat, A * (t * t) + B * t + D = D * signedStretch b t :=
  AllCPositivity.signed_lr_monomials_of_polynomial b growth
    (signed_lr_rational_polynomial_law b positive)

/-- Saturation under quadratic growth: multiplicity zero forces every positive
    dilate to have no hive. -/
theorem signed_lr_saturation_of_growth {n : Nat} (b : PartitionBoundary n)
    (zero : signedMultiplicity b = 0) (growth : GrowthAtMostTwo (signedStretch b)) :
    ∀ t : Nat, 0 < t → signedStretch b t = 0 := by
  intro t tpos
  refine Classical.byContradiction fun ne => ?_
  obtain ⟨D, A, B, Dpos, law⟩ := AllCPositivity.signed_lr_monomials_of_polynomial b growth
    (signed_lr_law_of_scale b tpos (by omega))
  have one := law 1
  rw [stretch_one, zero] at one
  omega

end EhrhartCells.Poly

#print axioms EhrhartCells.Poly.signed_lr_positive_of_growth
#print axioms EhrhartCells.Poly.signed_lr_monomials_of_growth
#print axioms EhrhartCells.Poly.signed_lr_saturation_of_growth
