import LRAxes
import PolynomialGrowth

namespace HiveDichotomy.LR

/-- Polynomiality in every natural degree, expressed with one positive
denominator for the finitely many rational coefficients. -/
def RationalPolynomialLaw (f : Nat → Nat) : Prop :=
  ∃ D : Int, 0 < D ∧ ∃ coefficients : List Int,
    ∀ t : Nat, PolynomialGrowth.evaluate coefficients t = D * (f t : Int)

theorem lrPolynomialDegreeBridge_of_polynomiality {f : Nat → Nat}
    (polynomiality : RationalPolynomialLaw f) : LRPolynomialDegreeBridge f := by
  intro growth
  obtain ⟨D, positive, coefficients, law⟩ := polynomiality
  obtain ⟨C, N, bound⟩ := growth
  obtain ⟨a, b, c, evaluates⟩ :=
    PolynomialGrowth.degree_at_most_two C N D coefficients bound law
  exact ⟨⟨D, positive, a, b, c⟩, evaluates⟩

#print axioms lrPolynomialDegreeBridge_of_polynomiality

end HiveDichotomy.LR
