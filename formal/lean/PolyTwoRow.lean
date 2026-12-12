import PolyRows
import SharpTwoRow

/-!
# Content with at most two parts: exact degree at every scale

`overnight/lean-sharp` proves, for every boundary of any rank whose `μ` has at most two
nonzero parts and `c = f(1) ≥ 1`, the growth bound `f(t) ≤ C t^(c-1)` for `t ≥ 1`
(`LeanUniform.two_letter_sharp_growth`), and that `c - 1` is the least uniform exponent.
`overnight/lean-uniform` notes that the polynomial form of such a degree bound was not
formal there, because polynomiality was not available. With the exact law of this round
(`signed_lr_degree_iff`) it is:

* `two_letter_exact_degree`: `D·f` is one integer polynomial with at most `c` coefficients
  (degree at most `c - 1`) at every natural scale, constant term `D`;
* `two_letter_two`: for `c = 2`, `f(t) = t + 1` at every scale;
* `two_letter_three`: for `c = 3`, `D·f(t) = A t² + B t + D` with natural `A`, `B` and
  `D > 0` (nonnegative monomial coefficients).

All three hold in every rank, with `λ` and `ν` arbitrary.
-/

namespace EhrhartCells.Poly

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR PolynomialGrowth HiveLRArrays
open SchurBridge (partD)

/-- lean-sharp's bound as a lean-cycles growth degree `c - 1`. -/
theorem two_letter_growth_degree {n : Nat} (b : PartitionBoundary n)
    (mu : ∀ i, 2 ≤ i → partD b.mu i = 0) (positive : 0 < signedMultiplicity b) :
    LeanCycles.GrowthDegree (signedStretch b) (signedMultiplicity b - 1) := by
  have pos : 1 ≤ signedStretch b 1 := by rw [stretch_one]; omega
  obtain ⟨factor, growth⟩ := LeanUniform.two_letter_sharp_growth b mu pos
  rw [stretch_one] at growth
  exact ⟨factor, 1, fun t ht => growth t ht⟩

/-- **Two-part content, exact degree.** If `μ` has at most two nonzero parts and `c ≥ 1`,
    then `D·f` is one integer polynomial with at most `c` coefficients at every natural
    scale, with constant term `D`, in every rank. -/
theorem two_letter_exact_degree {n : Nat} (b : PartitionBoundary n)
    (mu : ∀ i, 2 ≤ i → partD b.mu i = 0) (positive : 0 < signedMultiplicity b) :
    ∃ D : Int, 0 < D ∧ ∃ coefficients : List Int,
      coefficients.length ≤ signedMultiplicity b ∧
      (∀ t : Nat, evaluate coefficients t = D * (signedStretch b t : Int)) ∧
        evaluate coefficients 0 = D := by
  obtain ⟨D, hD, cs, length, law, zero⟩ :=
    (signed_lr_degree_iff b positive (signedMultiplicity b - 1)).mp
      (two_letter_growth_degree b mu positive)
  exact ⟨D, hD, cs, by omega, law, zero⟩

/-- **Two-part content, `c = 2`.** `f(t) = t + 1` at every natural scale, in every rank. -/
theorem two_letter_two {n : Nat} (b : PartitionBoundary n)
    (mu : ∀ i, 2 ≤ i → partD b.mu i = 0) (two : signedMultiplicity b = 2) (t : Nat) :
    signedStretch b t = t + 1 := by
  have growth : LeanCycles.GrowthDegree (signedStretch b) 1 := by
    have g := two_letter_growth_degree b mu (by omega)
    rw [two] at g
    exact g
  rw [line_of_linear_growth b (by omega) growth t, two]
  simp

/-- **Two-part content, `c = 3`: nonnegative monomial coefficients.** `D·f(t) = A t² + B t + D`
    at every natural scale with natural `A`, `B` and `D > 0`, in every rank. -/
theorem two_letter_three {n : Nat} (b : PartitionBoundary n)
    (mu : ∀ i, 2 ≤ i → partD b.mu i = 0) (three : signedMultiplicity b = 3) :
    ∃ D A B : Nat, 0 < D ∧ ∀ t : Nat, A * (t * t) + B * t + D = D * signedStretch b t := by
  obtain ⟨C, M, bound⟩ := two_letter_growth_degree b mu (by omega)
  rw [three] at bound
  refine signed_lr_monomials_of_growth b (by omega) ⟨C, M, fun t ht => ?_⟩
  have le := bound t ht
  have sq : t ^ (3 - 1) = t * t := by
    show t ^ 2 = t * t
    rw [Nat.pow_succ, Nat.pow_one]
  rw [sq, ← Nat.mul_assoc] at le
  exact le

end EhrhartCells.Poly

#print axioms EhrhartCells.Poly.two_letter_growth_degree
#print axioms EhrhartCells.Poly.two_letter_exact_degree
#print axioms EhrhartCells.Poly.two_letter_two
#print axioms EhrhartCells.Poly.two_letter_three
