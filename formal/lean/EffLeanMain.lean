import EffLeanFulton
import EffLeanSharp

/-!
# Effective route: the main endpoint with the refined degree bound in closed form

`ktt33_effective` states the conclusions with `D(c) = degreeBound Qbound c`, the solution of
the recursion (5) with the refined terminal bound `Q*` of the rounding note.
`EffLeanSharp.degreeBound_Qbound_eq` shows `degreeBound Qbound c = Dq c = c - 1 + Q*(c-1)` for
every `c`, and `degree_bound_attained` shows that no smaller function of `c` follows from the
formalized interface. This module restates the main endpoint with `Dq` directly
(`ktt33_effective_refined`), so its degree bound is explicit:

  `Dq c = c - 1 + Q*(c-1)`, `Q*(m) = R₁⋯R_{m-2} - (1 + R₁ + R₁R₂ + ⋯ + R₁⋯R_{m-3}) - (m-2)`,
  `R_j = 1 + 2^(j-1) (C(m,2) - 1)`; values `0, 1, 2, 4, 61, 6831, 2776591` at `c = 1, …, 7`.
-/

namespace EffLean

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays PolynomialGrowth

variable {X : Type}

/-- **Main endpoint, refined bound in closed form.** Same hypotheses as `ktt33_effective`
    (three-flag realization for `c ≥ 2`, the local reductions of effective §2.2 with
    jet-length data in the terminal case); degree bound `Dq c = c - 1 + Q*(c-1)`. -/
theorem ktt33_effective_refined (I : PairData X) (F : AxisFunctions I)
    (flag : ThreeFlagAbove I F) (reduce : ∀ x, 1 ≤ I.base x → Reduction I JetData x) :
    KTT33 ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      LeanCycles.GrowthDegree (signedStretch b) (Dq (signedStretch b 1))) ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      ∃ coefficients : List Int,
        coefficients.length ≤ Dq (signedStretch b 1) + 1 ∧
        (∀ t : Nat, evaluate coefficients t =
          (Poly.fact (Dq (signedStretch b 1)) : Int) * (signedStretch b t : Int)) ∧
        evaluate coefficients 0 = (Poly.fact (Dq (signedStretch b 1)) : Int)) ∧
    (∀ (n n' : Nat) (b : PartitionBoundary n) (b' : PartitionBoundary n'),
      1 ≤ signedStretch b 1 → signedStretch b' 1 = signedStretch b 1 →
      (∀ t, 1 ≤ t → t ≤ Dq (signedStretch b 1) → signedStretch b t = signedStretch b' t) →
      ∀ t, signedStretch b t = signedStretch b' t) :=
  lr_bounds_of_reductions_above I F flag JetData Qbound Dq Dq_admissible
    (fun _ _ h => irregularity_bound h) reduce

end EffLean
