import PolyAllC

/-!
# Degree certificates at every scale

With the law at every natural scale (`signed_lr_polynomial_all_scales`), a growth bound
`f(t) ≤ C·t^d` on a tail is equivalent to one exact law with at most `d + 1` integer
coefficients (`signed_lr_degree_iff`). The leading-coefficient estimate is
`AllCPositivity.eventual_leading_zero_pow` of the 11 December round
(`overnight/allc-lean/AllCCollinear.lean`, compiled here unchanged).

Consequences for the library's LR axioms (`HiveDichotomy.LR`, `LRAxes.lean`), whose
`LRPolynomialDegreeBridge` is declared there as an external input:
`signed_lr_degree_bridge` proves it for every boundary with positive multiplicity, and
`signed_lr_degree_bridge_iff` says exactly when it holds for a boundary.
-/

namespace EhrhartCells.Poly

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR PolynomialGrowth

/-- Leading zero coefficients can be dropped: a law at every scale and a bound
    `f(t) ≤ C t^d` for `t ≥ N` give a law with at most `d + 1` coefficients and the
    same denominator. -/
theorem short_law {f : Nat → Nat} (C N d : Nat) (D : Int)
    (growth : ∀ t : Nat, N ≤ t → f t ≤ C * t ^ d) :
    ∀ cs : List Int, (∀ t : Nat, evaluate cs t = D * (f t : Int)) →
      ∃ short : List Int, short.length ≤ d + 1 ∧
        ∀ t : Nat, evaluate short t = D * (f t : Int)
  | [], law => ⟨[], by simp, law⟩
  | c :: cs, law => by
      by_cases degree : d + 1 ≤ cs.length
      · have zero : c = 0 :=
          AllCPositivity.eventual_leading_zero_pow C N 0 d D c cs degree growth
            (fun t _ => law t)
        refine short_law C N d D growth cs (fun t => ?_)
        have value := law t
        simp only [evaluate, zero, Int.zero_mul, Int.zero_add] at value
        exact value
      · exact ⟨c :: cs, by simp only [List.length_cons]; omega, law⟩

/-- Conversely, a law with at most `d + 1` coefficients bounds the growth by `t^d`. -/
theorem growth_of_short_law {f : Nat → Nat} {d : Nat} {D : Int} (positive : 0 < D)
    {cs : List Int} (length : cs.length ≤ d + 1)
    (law : ∀ t : Nat, evaluate cs t = D * (f t : Int)) :
    ∀ t : Nat, 1 ≤ t → f t ≤ coefficientMass cs * t ^ d := by
  intro t ht
  have bound := evaluation_bound cs t ht
  rw [law t, Int.natAbs_mul, Int.natAbs_ofNat] at bound
  have one : 1 ≤ D.natAbs := Int.natAbs_pos.mpr (by omega)
  have power : t ^ (cs.length - 1) ≤ t ^ d := Nat.pow_le_pow_right ht (by omega)
  calc f t = 1 * f t := (Nat.one_mul _).symm
    _ ≤ D.natAbs * f t := Nat.mul_le_mul_right _ one
    _ ≤ coefficientMass cs * t ^ (cs.length - 1) := bound
    _ ≤ coefficientMass cs * t ^ d := Nat.mul_le_mul_left _ power

/-- **Degree certificate at every scale.** For positive multiplicity, a bound
    `f(t) ≤ C t^d` on a tail holds for some `C` exactly when `D·f` is one integer
    polynomial with at most `d + 1` coefficients at every natural scale, with constant
    term `D`. -/
theorem signed_lr_degree_iff {n : Nat} (b : PartitionBoundary n)
    (positive : 0 < signedMultiplicity b) (d : Nat) :
    (∃ C N : Nat, ∀ t : Nat, N ≤ t → signedStretch b t ≤ C * t ^ d) ↔
      ∃ D : Int, 0 < D ∧ ∃ coefficients : List Int, coefficients.length ≤ d + 1 ∧
        (∀ t : Nat, evaluate coefficients t = D * (signedStretch b t : Int)) ∧
          evaluate coefficients 0 = D := by
  constructor
  · rintro ⟨C, N, growth⟩
    obtain ⟨D, Dpos, cs, law, atZero⟩ := signed_lr_polynomial_all_scales b positive
    obtain ⟨short, length, shortLaw⟩ := short_law C N d D growth cs law
    refine ⟨D, Dpos, short, length, shortLaw, ?_⟩
    have same : evaluate short 0 = evaluate cs 0 := by
      have := (shortLaw 0).trans (law 0).symm
      simpa using this
    exact same.trans atZero
  · rintro ⟨D, Dpos, cs, length, law, _⟩
    exact ⟨coefficientMass cs, 1, growth_of_short_law Dpos length law⟩

/-- The library's external degree input (`LRPolynomialDegreeBridge`: quadratic growth
    gives a quadratic law at every scale) holds for every positive multiplicity. -/
theorem signed_lr_degree_bridge {n : Nat} (b : PartitionBoundary n)
    (positive : 0 < signedMultiplicity b) : LRPolynomialDegreeBridge (signedStretch b) :=
  lrPolynomialDegreeBridge_of_polynomiality (signed_lr_rational_polynomial_law b positive)

/-- Exactly when the degree input holds for a boundary: quadratic growth must force a
    hive at some positive scale. -/
theorem signed_lr_degree_bridge_iff {n : Nat} (b : PartitionBoundary n) :
    LRPolynomialDegreeBridge (signedStretch b) ↔
      (GrowthAtMostTwo (signedStretch b) → ∃ t : Nat, 0 < t ∧ 0 < signedStretch b t) := by
  constructor
  · intro bridge growth
    obtain ⟨P, law⟩ := bridge growth
    refine Classical.byContradiction fun none => ?_
    have vanish : ∀ t : Nat, 0 < t → signedStretch b t = 0 := fun t tpos =>
      Classical.byContradiction fun ne => none ⟨t, tpos, by omega⟩
    have zero := law 0
    have one := law 1
    have two := law 2
    have three := law 3
    rw [signed_lr_stretch_zero (HiveLRArrays.boundaryHeight_rim b)] at zero
    rw [vanish 1 (by decide)] at one
    rw [vanish 2 (by decide)] at two
    rw [vanish 3 (by decide)] at three
    simp only [Quadratic.numerator] at zero one two three
    have denominator := P.positive
    simp at zero one two three
    omega
  · intro occupied growth
    obtain ⟨t, tpos, value⟩ := occupied growth
    exact lrPolynomialDegreeBridge_of_polynomiality
      ((signed_lr_law_iff b).mpr ⟨t, tpos, value⟩) growth

end EhrhartCells.Poly

#print axioms EhrhartCells.Poly.short_law
#print axioms EhrhartCells.Poly.growth_of_short_law
#print axioms EhrhartCells.Poly.signed_lr_degree_iff
#print axioms EhrhartCells.Poly.signed_lr_degree_bridge
#print axioms EhrhartCells.Poly.signed_lr_degree_bridge_iff
