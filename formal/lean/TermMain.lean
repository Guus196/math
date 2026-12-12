import EffLeanMain
import TermGeneric

/-!
# Terminal case, part 5: the main endpoint with structural terminal data

`EffLean.ktt33_effective_refined` assumes, at every object `x` with `1 ≤ I.base x`, a local
reduction `Reduction I JetData x`, whose terminal constructor carries the numerical certificate
`JetData (I.base x - 1) (gA + gB)`. Here the terminal constructor carries the structural data
`TermLin.TerminalJet` instead (an Albanese model and a jet model, `TermJet`), and the certificate
is derived (`TermLin.jetData_of_terminal`). Every other constructor of `Reduction` is unchanged:
`Reduction` is monotone in its terminal predicate (`reduction_mono`). `ktt33_terminal_trace`
takes the Albanese data with the trace identity of the transposes (`TermLin.TerminalJetTrace`,
`TermTrace`), from which the absence of an independent transversal is derived as well.
`ktt33_terminal_irreducible` moreover derives the jet model's generic position from an irreducible
family with upper semicontinuous lengths (`TermLin.TerminalJetIrr`, `TermGeneric`).
-/

namespace TermMain

open EffLean
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays PolynomialGrowth

variable {X : Type}

/-- `Reduction` is monotone in the terminal certificate. -/
theorem reduction_mono {I : PairData X} {Irr Irr' : Nat → Nat → Prop}
    (h : ∀ m g, Irr m g → Irr' m g) {x : X} (hx : Reduction I Irr x) : Reduction I Irr' x := by
  cases hx with
  | fulton a b c => exact .fulton a b c
  | shrink y a b c d => exact .shrink y a b c d
  | decompose fs a b c d => exact .decompose fs a b c d
  | isotropic a b c => exact .isotropic a b c
  | divisibleB y t a b c d e => exact .divisibleB y t a b c d e
  | divisibleA y t a b c d e => exact .divisibleA y t a b c d e
  | split y₁ y₂ z₁ z₂ a b c d e f g k => exact .split y₁ y₂ z₁ z₂ a b c d e f g k
  | terminal gA gB a b c d => exact .terminal gA gB a b c (h _ _ d)

/-- **Main endpoint with structural terminal data.** Same conclusions as
    `EffLean.ktt33_effective_refined` (KTT 3.3, growth degree `Dq c`, the factorial law, and
    agreement on `1, …, Dq c`), with the terminal case of the local reductions given by an
    Albanese model and a jet model (`TermLin.TerminalJet`) instead of the numerical certificate
    `JetData`. -/
theorem ktt33_terminal_structural (I : PairData X) (F : AxisFunctions I)
    (flag : ThreeFlagAbove I F)
    (reduce : ∀ x, 1 ≤ I.base x → Reduction I TermLin.TerminalJet x) :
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
  ktt33_effective_refined I F flag
    (fun x hx => reduction_mono (fun _ _ h => TermLin.jetData_of_terminal h) (reduce x hx))

/-- **Main endpoint with structural terminal data and the trace identity.** As
    `ktt33_terminal_structural`, with the Albanese data given by the transposes `D_i^*` and the
    trace condition (for every `B`, some `I + B D_i^*` is injective) instead of the absence of an
    independent transversal (`TermLin.TerminalJetTrace`). -/
theorem ktt33_terminal_trace (I : PairData X) (F : AxisFunctions I)
    (flag : ThreeFlagAbove I F)
    (reduce : ∀ x, 1 ≤ I.base x → Reduction I TermLin.TerminalJetTrace x) :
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
  ktt33_terminal_structural I F flag
    (fun x hx => reduction_mono (fun _ _ h => TermLin.terminalJet_of_trace h) (reduce x hx))

/-- **Main endpoint with an irreducible family.** As `ktt33_terminal_trace`, with the jet model's
    generic position derived from irreducibility of `𝓛^n` and upper semicontinuity of lengths
    (`TermLin.TerminalJetIrr`, `TermGeneric`). -/
theorem ktt33_terminal_irreducible (I : PairData X) (F : AxisFunctions I)
    (flag : ThreeFlagAbove I F)
    (reduce : ∀ x, 1 ≤ I.base x → Reduction I TermLin.TerminalJetIrr x) :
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
  ktt33_terminal_trace I F flag
    (fun x hx => reduction_mono (fun _ _ h => TermLin.terminalJetTrace_of_irr h) (reduce x hx))

end TermMain
