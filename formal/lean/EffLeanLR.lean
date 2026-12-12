import EffLeanInduction
import EffLeanClosed
import PolyNewton

/-!
# Effective route, from the quiver induction to ordinary LR finiteness

The LR side is the actual library: `signedStretch b t = c^{tν}_{tλ,tμ}` (all ranks, the
signed Jacobi–Trudi coefficient, equal to the number of LR tableaux and of integral hives,
`GeneralLR.littlewood_richardson`, `littlewood_richardson_hives`).

The bridge from quivers to LR is R1 I.2 with C.1 (Derksen–Weyman §7.1): for every partition
triple with positive LR coefficient there is an orthogonal pair `(a, b)` of the triple flag
quiver whose function `t ↦ a ∘ (t b)` **equals** `t ↦ c^{tν}_{tλ,tμ}` at every scale. This is
the hypothesis `ThreeFlag`, stated as an identity of functions; `AxisFunctions` records that
`d_A` bounds the growth of `t ↦ a ∘ (t b)` (it is its degree).

Results:
* `lr_growth_of_axis_bound`, `ktt33_of_axis_bound`: an axis bound `d_A ≤ D(c)` on the quiver
  side gives `c^{tν}_{tλ,tμ} = O(t^{D(c)})` for every LR boundary, and KTT 3.3 (finitely many
  stretch functions for each `c ≥ 1`, all ranks) through `LeanCycles.ktt33_of_degree_bound`;
* `ktt33_of_reductions`: the same from the local reductions of effective §2.2;
* `lr_bounds_of_reductions`: for any terminal certificate bounded by `Q` and any admissible
  `D`, KTT 3.3 together with the explicit degree bound `D(c)`, the exact law
  `D(c)!·f = ` integer polynomial with at most `D(c)+1` coefficients
  (`EhrhartCells.Poly.stretch_factorial_law`), and determination of `f` by `f(1), …, f(D(c))`
  among all boundaries with the same `c` (`EhrhartCells.Poly.stretch_eq_of_agree`);
* `effective_ktt33`: the instance with the jet-length certificates of §1.5 and the refined
  recursion `degreeBound Qbound` (0, 1, 2, 4, 61, 6831 for c = 1..6);
* `effective_ktt33_closed`: the instance with the closed form (5a), valid for every `c`
  (`D5a c ≤ 1 + 2^C(c-3,2)·C(c-1,2)^(c-3)`).
-/

namespace EffLean

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays PolynomialGrowth

variable {X : Type}

/-- The first-axis functions `t ↦ a ∘ (t b)` of the pairs, with `c = a ∘ b` and growth
    degree at most `d_A`. -/
structure AxisFunctions (I : PairData X) where
  funA : X → Nat → Nat
  at_one : ∀ x, funA x 1 = I.base x
  growth : ∀ x, LeanCycles.GrowthDegree (funA x) (I.degA x)

/-- **Three-flag realization** (R1 I.2, C.1; Derksen–Weyman §7.1): every ordinary LR stretch
    with `c ≥ 1` is, at every scale, the function `t ↦ a ∘ (t b)` of some pair. -/
def ThreeFlag (I : PairData X) (F : AxisFunctions I) : Prop :=
  ∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
    ∃ x, ∀ t, signedStretch b t = F.funA x t

/-- KTT 3.3 for ordinary LR coefficients in all ranks: for each `c ≥ 1` finitely many functions
    `t ↦ c^{tν}_{tλ,tμ}` with `c^ν_{λμ} = c`. -/
def KTT33 : Prop :=
  ∀ c, 1 ≤ c → ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
    signedStretch b 1 = c → ∃ F ∈ laws, ∀ t : Nat, signedStretch b t = F t

theorem growth_congr {f g : Nat → Nat} {d : Nat} (e : ∀ t, f t = g t)
    (h : LeanCycles.GrowthDegree g d) : LeanCycles.GrowthDegree f d := by
  obtain ⟨C, M, bound⟩ := h
  exact ⟨C, M, fun t ht => by rw [e t]; exact bound t ht⟩

/-- An axis bound on the quiver side gives the LR growth bound, uniformly in the rank. -/
theorem lr_growth_of_axis_bound (I : PairData X) (F : AxisFunctions I) (flag : ThreeFlag I F)
    (D : Nat → Nat) (bound : ∀ x, 1 ≤ I.base x → I.degA x ≤ D (I.base x)) :
    ∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      LeanCycles.GrowthDegree (signedStretch b) (D (signedStretch b 1)) := by
  intro n b hb
  obtain ⟨x, hx⟩ := flag n b hb
  have hbase : I.base x = signedStretch b 1 := by rw [hx 1, F.at_one]
  have hd := bound x (by omega)
  rw [hbase] at hd
  exact growth_congr hx (LeanCycles.growth_mono hd (F.growth x))

/-- ... and hence KTT 3.3 (`LeanCycles.ktt33_of_degree_bound`). -/
theorem ktt33_of_axis_bound (I : PairData X) (F : AxisFunctions I) (flag : ThreeFlag I F)
    (D : Nat → Nat) (bound : ∀ x, 1 ≤ I.base x → I.degA x ≤ D (I.base x)) : KTT33 :=
  fun c hc => LeanCycles.ktt33_of_degree_bound D (lr_growth_of_axis_bound I F flag D bound) c hc

/-- **KTT 3.3 from the local reductions of effective §2.2**, for any terminal certificate
    `Irr` bounded by `Q` and any admissible `D`. -/
theorem ktt33_of_reductions (I : PairData X) (F : AxisFunctions I) (flag : ThreeFlag I F)
    (Irr : Nat → Nat → Prop) (Q D : Nat → Nat) (adm : Admissible Q D)
    (irr : ∀ m g, Irr m g → g ≤ Q m) (reduce : ∀ x, 1 ≤ I.base x → Reduction I Irr x) :
    KTT33 :=
  ktt33_of_axis_bound I F flag D
    (fun x hx => (degree_bound_of_reductions I Irr Q D adm irr reduce x hx).1)

/-- **From a uniform growth bound to the four LR conclusions.** If every stretch with `c ≥ 1`
    is `O(t^{D(c)})`, then:
    1. KTT 3.3 holds in all ranks;
    2. (the hypothesis, restated);
    3. `D(c)!·c^{tν}_{tλ,tμ}` is one integer polynomial with at most `D(c)+1` coefficients at
       every natural `t`, with constant term `D(c)!`;
    4. two boundaries (of any ranks) with the same `c ≥ 1` whose stretches agree at
       `t = 1, …, D(c)` agree at every scale. -/
theorem lr_bounds_of_growth (D : Nat → Nat)
    (growth : ∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      LeanCycles.GrowthDegree (signedStretch b) (D (signedStretch b 1))) :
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
      ∀ t, signedStretch b t = signedStretch b' t) := by
  refine ⟨fun c hc => LeanCycles.ktt33_of_degree_bound D growth c hc, growth, ?_, ?_⟩
  · intro n b hb
    have pos : 0 < signedMultiplicity b := by rw [← Poly.stretch_one b]; omega
    exact Poly.stretch_factorial_law b pos (growth n b hb)
  · intro n n' b b' hb hb' agree
    have pos : 0 < signedMultiplicity b := by rw [← Poly.stretch_one b]; omega
    have pos' : 0 < signedMultiplicity b' := by rw [← Poly.stretch_one b']; omega
    have g' := growth n' b' (by omega)
    rw [hb'] at g'
    exact Poly.stretch_eq_of_agree b b' pos pos' (growth n b hb) g' agree

/-- **Conditional KTT 3.3 with explicit bounds, for any admissible `D`.** Assume the
    three-flag realization and that every pair with `c ≥ 1` admits one of the local reductions
    of effective §2.2, the terminal certificates being bounded by `Q`. Then the four
    conclusions of `lr_bounds_of_growth` hold with `D`. -/
theorem lr_bounds_of_reductions (I : PairData X) (F : AxisFunctions I) (flag : ThreeFlag I F)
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
  lr_bounds_of_growth D (lr_growth_of_axis_bound I F flag D
    (fun x hx => (degree_bound_of_reductions I Irr Q D adm irr reduce x hx).1))

/-- **Effective conditional KTT 3.3** (refined recursion). The terminal case carries the
    jet-length data of §1.5 (`JetData`, bounded by `Qbound` in `EffLeanJet`), and
    `D(c) = degreeBound Qbound c` (0, 1, 2, 4, 61, 6831 for c = 1, …, 6). -/
theorem effective_ktt33 (I : PairData X) (F : AxisFunctions I) (flag : ThreeFlag I F)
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
  lr_bounds_of_reductions I F flag JetData Qbound (degreeBound Qbound)
    (degreeBound_admissible Qbound) (fun _ _ h => irregularity_bound h) reduce

/-- **Effective conditional KTT 3.3, closed form (5a) for every `c`.** The same hypotheses;
    `D(c) = D5a c = 1 + Π_{j=1}^{c-3}(1 + 2^(j-1)[C(c-1,2) - 1])` (`D5a_prod`), which equals the
    recursion (5) with the bound (1a) (`degreeBound_Q1a_eq`) and is at most
    `1 + 2^C(c-3,2)·C(c-1,2)^(c-3)` (`D5a_le_explicit`). -/
theorem effective_ktt33_closed (I : PairData X) (F : AxisFunctions I) (flag : ThreeFlag I F)
    (reduce : ∀ x, 1 ≤ I.base x → Reduction I JetData x) :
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
  lr_bounds_of_reductions I F flag JetData Q1a D5a D5a_admissible
    (fun _ _ h => irregularity_bound_1a h) reduce

/-- The quiver-side degree bound with the closed form (5a). -/
theorem effective_degree_bound_closed (I : PairData X)
    (reduce : ∀ x, 1 ≤ I.base x → Reduction I JetData x) :
    ∀ x, 1 ≤ I.base x → I.degA x ≤ D5a (I.base x) ∧ I.degB x ≤ D5a (I.base x) :=
  degree_bound_of_reductions I JetData Q1a D5a D5a_admissible
    (fun _ _ h => irregularity_bound_1a h) reduce

end EffLean
