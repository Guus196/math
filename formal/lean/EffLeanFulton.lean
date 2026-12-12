import EffLeanLR
import BaryCore

/-!
# Effective route: no quiver input at `c = 1`

The case `c = 1` of the LR conclusions needs neither the three-flag realization nor the
quiver side: Fulton's conjecture (Knutson–Tao–Woodward) in every rank is proved in the hive
model by the day-12 growth round, `GrowthBary.fulton_all_ranks` (`c = 1 ⇒ f(t) = 1` for all
`t`). Hence the realization is needed only for `c ≥ 2` (`ThreeFlagAbove`, implied by
`ThreeFlag`), and the final endpoints `ktt33_effective`, `ktt33_effective_closed` use only it.
-/

namespace EffLean

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays PolynomialGrowth

variable {X : Type}

/-- **Three-flag realization for `c ≥ 2` only.** -/
def ThreeFlagAbove (I : PairData X) (F : AxisFunctions I) : Prop :=
  ∀ (n : Nat) (b : PartitionBoundary n), 2 ≤ signedStretch b 1 →
    ∃ x, ∀ t, signedStretch b t = F.funA x t

theorem threeFlagAbove_of_threeFlag (I : PairData X) (F : AxisFunctions I)
    (flag : ThreeFlag I F) : ThreeFlagAbove I F :=
  fun n b hb => flag n b (by omega)

theorem one_le_pow_of_pos (t : Nat) (ht : 1 ≤ t) : ∀ d, 1 ≤ t ^ d
  | 0 => by rw [Nat.pow_zero]; exact Nat.le_refl 1
  | d + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul (one_le_pow_of_pos t ht d) ht

/-- `c = 1`: the stretch is identically one (`GrowthBary.fulton_all_ranks`), so it has every
    growth degree. -/
theorem growth_of_one {n : Nat} (b : PartitionBoundary n) (one : signedStretch b 1 = 1)
    (d : Nat) : LeanCycles.GrowthDegree (signedStretch b) d := by
  have hm : signedMultiplicity b = 1 := by rw [← Poly.stretch_one b]; exact one
  refine ⟨1, 1, fun t ht => ?_⟩
  rw [GrowthBary.fulton_all_ranks b hm t, Nat.one_mul]
  exact one_le_pow_of_pos t ht d

/-- An axis bound for pairs with `c ≥ 2` and the realization for `c ≥ 2` give the uniform
    growth bound for every LR stretch with `c ≥ 1`. -/
theorem lr_growth_of_axis_bound_above (I : PairData X) (F : AxisFunctions I)
    (flag : ThreeFlagAbove I F) (D : Nat → Nat)
    (bound : ∀ x, 2 ≤ I.base x → I.degA x ≤ D (I.base x)) :
    ∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      LeanCycles.GrowthDegree (signedStretch b) (D (signedStretch b 1)) := by
  intro n b hb
  by_cases h1 : signedStretch b 1 = 1
  · exact growth_of_one b h1 _
  · obtain ⟨x, hx⟩ := flag n b (by omega)
    have hbase : I.base x = signedStretch b 1 := by rw [hx 1, F.at_one]
    have hd := bound x (by omega)
    rw [hbase] at hd
    exact growth_congr hx (LeanCycles.growth_mono hd (F.growth x))

/-- **Conditional KTT 3.3 with explicit bounds, realization only for `c ≥ 2`.** -/
theorem lr_bounds_of_reductions_above (I : PairData X) (F : AxisFunctions I)
    (flag : ThreeFlagAbove I F)
    (Irr : Nat → Nat → Prop) (Q D : Nat → Nat) (adm : Admissible Q D)
    (irr : ∀ m g, Irr m g → g ≤ Q m) (reduce : ∀ x, 1 ≤ I.base x → Reduction I Irr x) :
    KTT33 ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      LeanCycles.GrowthDegree (signedStretch b) (D (signedStretch b 1))) ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      ∃ coefficients : List Int,
        coefficients.length ≤ D (signedStretch b 1) + 1 ∧
        (∀ t : Nat, evaluate coefficients t =
          (Poly.fact (D (signedStretch b 1)) : Int) * (signedStretch b t : Int)) ∧
        evaluate coefficients 0 = (Poly.fact (D (signedStretch b 1)) : Int)) ∧
    (∀ (n n' : Nat) (b : PartitionBoundary n) (b' : PartitionBoundary n'),
      1 ≤ signedStretch b 1 → signedStretch b' 1 = signedStretch b 1 →
      (∀ t, 1 ≤ t → t ≤ D (signedStretch b 1) → signedStretch b t = signedStretch b' t) →
      ∀ t, signedStretch b t = signedStretch b' t) :=
  lr_bounds_of_growth D (lr_growth_of_axis_bound_above I F flag D
    (fun x hx => (degree_bound_of_reductions I Irr Q D adm irr reduce x (by omega)).1))

/-- **Main endpoint (refined recursion).** Realization for `c ≥ 2`, the local reductions of
    effective §2.2 with jet-length data in the terminal case; `D(c) = degreeBound Qbound c`
    (0, 1, 2, 4, 61, 6831 for `c = 1, …, 6`). -/
theorem ktt33_effective (I : PairData X) (F : AxisFunctions I) (flag : ThreeFlagAbove I F)
    (reduce : ∀ x, 1 ≤ I.base x → Reduction I JetData x) :
    KTT33 ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      LeanCycles.GrowthDegree (signedStretch b) (degreeBound Qbound (signedStretch b 1))) ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      ∃ coefficients : List Int,
        coefficients.length ≤ degreeBound Qbound (signedStretch b 1) + 1 ∧
        (∀ t : Nat, evaluate coefficients t =
          (Poly.fact (degreeBound Qbound (signedStretch b 1)) : Int) * (signedStretch b t : Int)) ∧
        evaluate coefficients 0 = (Poly.fact (degreeBound Qbound (signedStretch b 1)) : Int)) ∧
    (∀ (n n' : Nat) (b : PartitionBoundary n) (b' : PartitionBoundary n'),
      1 ≤ signedStretch b 1 → signedStretch b' 1 = signedStretch b 1 →
      (∀ t, 1 ≤ t → t ≤ degreeBound Qbound (signedStretch b 1) →
        signedStretch b t = signedStretch b' t) →
      ∀ t, signedStretch b t = signedStretch b' t) :=
  lr_bounds_of_reductions_above I F flag JetData Qbound (degreeBound Qbound)
    (degreeBound_admissible Qbound) (fun _ _ h => irregularity_bound h) reduce

/-- **Main endpoint (closed form (5a), every `c`).** Same hypotheses;
    `D(c) = D5a c ≤ 1 + 2^C(c-3,2)·C(c-1,2)^(c-3)`. -/
theorem ktt33_effective_closed (I : PairData X) (F : AxisFunctions I)
    (flag : ThreeFlagAbove I F) (reduce : ∀ x, 1 ≤ I.base x → Reduction I JetData x) :
    KTT33 ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      LeanCycles.GrowthDegree (signedStretch b) (D5a (signedStretch b 1))) ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      ∃ coefficients : List Int,
        coefficients.length ≤ D5a (signedStretch b 1) + 1 ∧
        (∀ t : Nat, evaluate coefficients t =
          (Poly.fact (D5a (signedStretch b 1)) : Int) * (signedStretch b t : Int)) ∧
        evaluate coefficients 0 = (Poly.fact (D5a (signedStretch b 1)) : Int)) ∧
    (∀ (n n' : Nat) (b : PartitionBoundary n) (b' : PartitionBoundary n'),
      1 ≤ signedStretch b 1 → signedStretch b' 1 = signedStretch b 1 →
      (∀ t, 1 ≤ t → t ≤ D5a (signedStretch b 1) → signedStretch b t = signedStretch b' t) →
      ∀ t, signedStretch b t = signedStretch b' t) :=
  lr_bounds_of_reductions_above I F flag JetData Q1a D5a D5a_admissible
    (fun _ _ h => irregularity_bound_1a h) reduce

end EffLean
