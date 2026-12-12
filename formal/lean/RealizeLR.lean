import RealizeCore

/-!
# Realize · the concrete LR instantiation of the effective interface

`effective-lean` proved `ktt33_effective_refined` for an abstract object type `X` with
`PairData`, `AxisFunctions` and the three-flag hypothesis `ThreeFlagAbove`. Here `X` is the
type of actual LR boundaries, `(n : Nat) × PartitionBoundary n`, with

* `base x = c = f_b(1)`,
* `degA x = lrDeg x`, the **least** growth exponent of `f_b = signedStretch b`
  (it exists by `Poly.lr_growth_degree_le`; it is the degree for `c ≥ 1` by `Poly.growthDegree_iff`),
* `degB x = 0` and `vertices x = 0`: no second axis and no quiver is used, so every `d_B`
  condition of `Reduction` is the trivial `0 ≤ …` and the order `Below` is lexicographic in
  `(c, |ν|)`,
* `size x = weight b = |ν|`.

`lrAxis` (with `funA x = signedStretch b`) and `lrFlag` are **proved**: `AxisFunctions` and
`ThreeFlagAbove` are no longer hypotheses (`ktt33_of_lr_reductions`).

The `Reduction` cases are then proved for actual LR boundaries: `fulton` for `c = 1`, `split`
for proper dilations (`y₁ = y₂ = z₁ = z₂ = b₀`), `split` or `shrink` for hive sums. The
remaining case is the irreducible class. For it the only available constructor is `terminal`,
and its certificate carries **no geometric content** for LR: `JetData m (Q*(m))` holds
numerically (`EffLean.qbound_exact`), so `terminal` is equivalent to `d ≤ Dq(c)`. This is
stated as the explicit remaining hypothesis on the long irreducible boundaries
(`ktt33_effective_lr`), not hidden in a certificate.
-/

namespace Realize

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays PolynomialGrowth

/-! ## 1. The least growth exponent -/

/-- Actual LR objects: a rank and a partition boundary of that rank. -/
abbrev LRObj := (n : Nat) × PartitionBoundary n

theorem lr_growth_exists (x : LRObj) : ∃ d, LeanCycles.GrowthDegree (signedStretch x.2) d :=
  ⟨_, Poly.lr_growth_degree_le x.2⟩

/-- The least growth exponent of `t ↦ c^{tν}_{tλ,tμ}`. -/
noncomputable def lrDeg (x : LRObj) : Nat :=
  Classical.choose (exists_least (P := fun d => LeanCycles.GrowthDegree (signedStretch x.2) d) _
    (Classical.choose_spec (lr_growth_exists x)))

theorem lrDeg_spec (x : LRObj) : LeanCycles.GrowthDegree (signedStretch x.2) (lrDeg x) ∧
    ∀ e, LeanCycles.GrowthDegree (signedStretch x.2) e → lrDeg x ≤ e :=
  Classical.choose_spec (exists_least (P := fun d => LeanCycles.GrowthDegree (signedStretch x.2) d)
    _ (Classical.choose_spec (lr_growth_exists x)))

theorem lrDeg_le {x : LRObj} {e : Nat} (h : LeanCycles.GrowthDegree (signedStretch x.2) e) :
    lrDeg x ≤ e :=
  (lrDeg_spec x).2 e h

/-! ## 2. The instantiation -/

/-- The concrete `PairData` of actual LR boundaries. -/
noncomputable def lrPair : EffLean.PairData LRObj where
  base x := signedStretch x.2 1
  degA := lrDeg
  degB _ := 0
  vertices _ := 0
  size x := weight x.2

/-- The axis functions are the LR stretching functions themselves (proved, not assumed). -/
noncomputable def lrAxis : EffLean.AxisFunctions lrPair where
  funA x := signedStretch x.2
  at_one _ := rfl
  growth x := (lrDeg_spec x).1

/-- The realization hypothesis holds for the identity realization (proved, not assumed). -/
theorem lrFlag : EffLean.ThreeFlagAbove lrPair lrAxis :=
  fun n b _ => ⟨⟨n, b⟩, fun _ => rfl⟩

theorem lrFlag_all : EffLean.ThreeFlag lrPair lrAxis :=
  fun n b _ => ⟨⟨n, b⟩, fun _ => rfl⟩

/-- **The effective route without `AxisFunctions` and `ThreeFlagAbove`.** Only the reductions
    for actual LR objects remain. -/
theorem ktt33_of_lr_reductions
    (reduce : ∀ x : LRObj, 1 ≤ lrPair.base x → EffLean.Reduction lrPair EffLean.JetData x) :
    EffLean.KTT33 ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      LeanCycles.GrowthDegree (signedStretch b) (EffLean.Dq (signedStretch b 1))) ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      ∃ coefficients : List Int,
        coefficients.length ≤ EffLean.Dq (signedStretch b 1) + 1 ∧
        (∀ t : Nat, evaluate coefficients t =
          (Poly.fact (EffLean.Dq (signedStretch b 1)) : Int) * (signedStretch b t : Int)) ∧
        evaluate coefficients 0 = (Poly.fact (EffLean.Dq (signedStretch b 1)) : Int)) ∧
    (∀ (n n' : Nat) (b : PartitionBoundary n) (b' : PartitionBoundary n'),
      1 ≤ signedStretch b 1 → signedStretch b' 1 = signedStretch b 1 →
      (∀ t, 1 ≤ t → t ≤ EffLean.Dq (signedStretch b 1) → signedStretch b t = signedStretch b' t) →
      ∀ t, signedStretch b t = signedStretch b' t) :=
  EffLean.ktt33_effective_refined lrPair lrAxis lrFlag reduce

/-! ## 3. Reductions proved for actual LR objects -/

/-- `c = 1`: the Fulton case (`d_A = 0`). -/
theorem lr_reduction_one {Irr : Nat → Nat → Prop} (x : LRObj) (one : signedStretch x.2 1 = 1) :
    EffLean.Reduction lrPair Irr x :=
  EffLean.Reduction.fulton one (Nat.le_zero.mp (lrDeg_le (EffLean.growth_of_one x.2 one 0))) rfl

/-- **Imprimitive dilations** give the `split` case with `y₁ = y₂ = z₁ = z₂ = b₀`. -/
theorem lr_reduction_dilation {Irr : Nat → Nat → Prop} {n : Nat} (b : PartitionBoundary n)
    (two : 2 ≤ signedStretch b 1) (dil : ProperDilation b) :
    EffLean.Reduction lrPair Irr ⟨n, b⟩ := by
  obtain ⟨b₀, k, hk, pos₀, e⟩ := dil
  subst e
  obtain ⟨c0, sum, transfer⟩ := dilation_reduces b₀ k hk pos₀ two
  have deg : lrDeg ⟨n, b₀.scale k⟩ ≤ lrDeg ⟨n, b₀⟩ + lrDeg ⟨n, b₀⟩ :=
    Nat.le_trans (lrDeg_le (x := ⟨n, b₀.scale k⟩) (transfer _ (lrDeg_spec ⟨n, b₀⟩).1))
      (Nat.le_add_right _ _)
  exact EffLean.Reduction.split ⟨n, b₀⟩ ⟨n, b₀⟩ ⟨n, b₀⟩ ⟨n, b₀⟩ c0 c0 sum deg c0 c0 sum
    (Nat.zero_le _)

/-- **Hive sums** give `shrink` (inert summand with `c = 1`, same function, smaller `|ν|`) or
    `split` (both summands with `c ≥ 2`). -/
theorem lr_reduction_decomposable {Irr : Nat → Nat → Prop} {n : Nat} (b : PartitionBoundary n)
    (dec : HiveDecomposable b) :
    EffLean.Reduction lrPair Irr ⟨n, b⟩ := by
  obtain ⟨b₁, b₂, sum, h₁, h₂, w₁, w₂⟩ := dec
  have cs := EffLean.stretch_split b b₁ b₂ sum.1 1 h₁ h₂
  have ws := weight_add sum.1
  have le := stretch_le_mul_of_hiveSum sum
  by_cases e₁ : signedStretch b₁ 1 = 1
  · have f₁ := stretch_eq_one b₁ e₁
    have le' : ∀ t, signedStretch b t ≤ signedStretch b₂ t := fun t => by
      have := le t
      rw [f₁ t, Nat.one_mul] at this
      exact this
    have c₂ : signedStretch b₂ 1 = signedStretch b 1 := by
      have := le' 1
      omega
    have lw : weight b₂ < weight b := by omega
    exact EffLean.Reduction.shrink ⟨n, b₂⟩ c₂ (Or.inr ⟨c₂, Or.inr ⟨rfl, lw⟩⟩)
      (lrDeg_le (x := ⟨n, b⟩) (growth_of_le le' (lrDeg_spec ⟨n, b₂⟩).1)) (Nat.le_refl _)
  by_cases e₂ : signedStretch b₂ 1 = 1
  · have f₂ := stretch_eq_one b₂ e₂
    have le' : ∀ t, signedStretch b t ≤ signedStretch b₁ t := fun t => by
      have := le t
      rw [f₂ t, Nat.mul_one] at this
      exact this
    have c₁ : signedStretch b₁ 1 = signedStretch b 1 := by
      have := le' 1
      omega
    have lw : weight b₁ < weight b := by omega
    exact EffLean.Reduction.shrink ⟨n, b₁⟩ c₁ (Or.inr ⟨c₁, Or.inr ⟨rfl, lw⟩⟩)
      (lrDeg_le (x := ⟨n, b⟩) (growth_of_le le' (lrDeg_spec ⟨n, b₁⟩).1)) (Nat.le_refl _)
  have two₁ : 2 ≤ signedStretch b₁ 1 := by omega
  have two₂ : 2 ≤ signedStretch b₂ 1 := by omega
  have deg : lrDeg ⟨n, b⟩ ≤ lrDeg ⟨n, b₁⟩ + lrDeg ⟨n, b₂⟩ :=
    lrDeg_le (x := ⟨n, b⟩)
      (growth_of_hiveSum sum (lrDeg_spec ⟨n, b₁⟩).1 (lrDeg_spec ⟨n, b₂⟩).1)
  exact EffLean.Reduction.split ⟨n, b₁⟩ ⟨n, b₂⟩ ⟨n, b₁⟩ ⟨n, b₂⟩ two₁ two₂ cs deg two₁ two₂ cs
    (Nat.zero_le _)

/-- The `terminal` constructor from the bound `d ≤ Dq(c)`. For LR its certificate is purely
    numerical (`EffLean.qbound_exact`); this is **not** a geometric input. -/
theorem lr_reduction_of_bound {n : Nat} (b : PartitionBoundary n) (two : 2 ≤ signedStretch b 1)
    (bound : LeanCycles.GrowthDegree (signedStretch b) (EffLean.Dq (signedStretch b 1))) :
    EffLean.Reduction lrPair EffLean.JetData ⟨n, b⟩ :=
  EffLean.Reduction.terminal (EffLean.Qbound (signedStretch b 1 - 1)) 0 two
    (lrDeg_le (x := ⟨n, b⟩) bound) (Nat.zero_le _)
    (by rw [Nat.add_zero]; exact (EffLean.qbound_exact _).1)

/-- Every LR object admits a `Reduction`, given the bound on the long irreducible class only. -/
theorem lr_reduce
    (irr : ∀ (n : Nat) (b : PartitionBoundary n), LongIrreducible EffLean.Dq b →
      LeanCycles.GrowthDegree (signedStretch b) (EffLean.Dq (signedStretch b 1))) :
    ∀ x : LRObj, 1 ≤ lrPair.base x → EffLean.Reduction lrPair EffLean.JetData x := by
  intro ⟨n, b⟩ pos
  have pos' : 1 ≤ signedStretch b 1 := pos
  by_cases one : signedStretch b 1 = 1
  · exact lr_reduction_one ⟨n, b⟩ one
  have two : 2 ≤ signedStretch b 1 := by omega
  by_cases hdil : ProperDilation b
  · exact lr_reduction_dilation b two hdil
  by_cases hdec : HiveDecomposable b
  · exact lr_reduction_decomposable b hdec
  apply lr_reduction_of_bound b two
  by_cases long : ∀ N, (∀ r, N ≤ r → b.nu.atIndex r = 0) →
      EffLean.Dq (signedStretch b 1) < Poly.tri (N - 1)
  · exact irr n b ⟨⟨two, hdil, hdec⟩, long⟩
  · refine Classical.byContradiction fun ng => long fun N hN => ?_
    refine Classical.byContradiction fun hlt => ng ?_
    exact LeanCycles.growth_mono (by omega) (Poly.growth_degree_of_length b hN)

/-! ## 4. Effective endpoints -/

/-- **KTT 3.3 with `D(c) = Dq(c)` from the long irreducible class**, through the effective-lean
    induction with the concrete instantiation. -/
theorem ktt33_effective_lr
    (irr : ∀ (n : Nat) (b : PartitionBoundary n), LongIrreducible EffLean.Dq b →
      LeanCycles.GrowthDegree (signedStretch b) (EffLean.Dq (signedStretch b 1))) :
    EffLean.KTT33 ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      LeanCycles.GrowthDegree (signedStretch b) (EffLean.Dq (signedStretch b 1))) ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      ∃ coefficients : List Int,
        coefficients.length ≤ EffLean.Dq (signedStretch b 1) + 1 ∧
        (∀ t : Nat, evaluate coefficients t =
          (Poly.fact (EffLean.Dq (signedStretch b 1)) : Int) * (signedStretch b t : Int)) ∧
        evaluate coefficients 0 = (Poly.fact (EffLean.Dq (signedStretch b 1)) : Int)) ∧
    (∀ (n n' : Nat) (b : PartitionBoundary n) (b' : PartitionBoundary n'),
      1 ≤ signedStretch b 1 → signedStretch b' 1 = signedStretch b 1 →
      (∀ t, 1 ≤ t → t ≤ EffLean.Dq (signedStretch b 1) → signedStretch b t = signedStretch b' t) →
      ∀ t, signedStretch b t = signedStretch b' t) :=
  ktt33_of_lr_reductions (lr_reduce irr)

/-- **The same, through the LR-only induction** (`growth_of_longIrreducible`), with no
    `PairData` at all. -/
theorem ktt33_realized
    (irr : ∀ (n : Nat) (b : PartitionBoundary n), LongIrreducible EffLean.Dq b →
      LeanCycles.GrowthDegree (signedStretch b) (EffLean.Dq (signedStretch b 1))) :
    EffLean.KTT33 ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      LeanCycles.GrowthDegree (signedStretch b) (EffLean.Dq (signedStretch b 1))) ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      ∃ coefficients : List Int,
        coefficients.length ≤ EffLean.Dq (signedStretch b 1) + 1 ∧
        (∀ t : Nat, evaluate coefficients t =
          (Poly.fact (EffLean.Dq (signedStretch b 1)) : Int) * (signedStretch b t : Int)) ∧
        evaluate coefficients 0 = (Poly.fact (EffLean.Dq (signedStretch b 1)) : Int)) ∧
    (∀ (n n' : Nat) (b : PartitionBoundary n) (b' : PartitionBoundary n'),
      1 ≤ signedStretch b 1 → signedStretch b' 1 = signedStretch b 1 →
      (∀ t, 1 ≤ t → t ≤ EffLean.Dq (signedStretch b 1) → signedStretch b t = signedStretch b' t) →
      ∀ t, signedStretch b t = signedStretch b' t) :=
  EffLean.lr_bounds_of_growth EffLean.Dq
    (growth_of_longIrreducible EffLean.Dq EffLean.Dq_admissible.mono EffLean.Dq_admissible.split irr)

/-- The induction bound for actual LR objects: `lrDeg ≤ Dq(c)` (least exponent form). -/
theorem lrDeg_le_Dq
    (irr : ∀ (n : Nat) (b : PartitionBoundary n), LongIrreducible EffLean.Dq b →
      LeanCycles.GrowthDegree (signedStretch b) (EffLean.Dq (signedStretch b 1))) :
    ∀ x : LRObj, 1 ≤ lrPair.base x → lrDeg x ≤ EffLean.Dq (lrPair.base x) := fun x hx =>
  (EffLean.degree_bound_of_reductions lrPair EffLean.JetData EffLean.Qbound EffLean.Dq
    EffLean.Dq_admissible (fun _ _ h => EffLean.irregularity_bound h) (lr_reduce irr) x hx).1

end Realize
