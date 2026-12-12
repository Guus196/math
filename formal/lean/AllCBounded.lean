import AllCAllScales

/-!
# Bounded stretches and the final trichotomy

Two distinct integral hives `y₁ ≠ y₂` at scale `t` give the `s + 1` distinct
hives `j·y₂ + (s - j)·y₁` at scale `s·t`. Hence a stretch that is bounded on a
tail and has positive base count is identically one (a Fulton-type statement
proved here only under boundedness).

Main result, `signed_lr_trichotomy`: arbitrary rank, positive base count `c`,
quadratic growth as the only further hypothesis. At least one of the
following descriptions applies (they may overlap).

1. The Pick law `2 f(t) = (c + k - 2) t² + (c - k) t + 2` holds at every
   natural scale.
2. `f(t) = 1` for every natural `t`.
3. The integral hives are collinear at every positive scale,
   `f(t) ≤ t·ν₁ + 1`, and every rational polynomial agreeing with `f` on a
   tail is `(β t + γ)/D` with `β > 0`.

In cases 1 and 2 the LR stretching polynomial has nonnegative monomial
coefficients and constant term one at every scale. Case 3 is the one
remaining open case of the growth-only statement. Under the classical
all-scale polynomiality, `signed_lr_positive_of_polynomial` covers it too.
-/

namespace AllCPositivity

open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR EhrhartCells PolynomialGrowth HiveLRArrays

/-- `j·y₂ + (s - j)·y₁` is an integral hive at scale `s·t`. -/
def blendHive {n : Nat} {h : Height} {t : Nat} (y₁ y₂ : Fiber n h t) (s j : Nat)
    (hj : j ≤ s) : Fiber n h (s * t) :=
  ⟨fun p => (j : Int) * y₂.val p + ((s - j : Nat) : Int) * y₁.val p, fun e dom => by
      have h₁ := y₁.property.1 e dom
      have h₂ := y₂.property.1 e dom
      have expand : rh (fun p => (j : Int) * y₂.val p + ((s - j : Nat) : Int) * y₁.val p) e =
          (j : Int) * rh y₂.val e + ((s - j : Nat) : Int) * rh y₁.val e := by
        simp only [rh, slack, Int.mul_add, Int.mul_sub]
        omega
      rw [expand]
      exact Int.add_nonneg (Int.mul_nonneg (by omega) h₂) (Int.mul_nonneg (by omega) h₁),
    fun p hp => by
      simp only [y₁.property.2 p hp, y₂.property.2 p hp, scaled]
      rw [← Int.add_mul, ← Int.natCast_add, Nat.add_sub_cancel' hj, Int.natCast_mul,
        Int.mul_assoc]⟩

/-- Two distinct hives at scale `t` force at least `s + 1` hives at scale `s·t`. -/
theorem blend_lower_bound {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) {t : Nat} {y₁ y₂ : Fiber n h t} (ne : y₁ ≠ y₂)
    (s : Nat) : s + 1 ≤ signedStretch b (s * t) := by
  obtain ⟨p0, hp0⟩ : ∃ p0, y₂.val p0 ≠ y₁.val p0 :=
    Classical.byContradiction fun none => ne (Subtype.ext (funext fun p =>
      (Classical.byContradiction fun d => none ⟨p, fun eq => d eq.symm⟩)))
  let code : Fin (s + 1) → Fiber n h (s * t) := fun j =>
    blendHive y₁ y₂ s j.val (by omega)
  have injective : ∀ ⦃i j⦄, code i = code j → i = j := by
    intro i j same
    have atP := congrArg (fun y : Fiber n h (s * t) => y.val p0) same
    simp only [code, blendHive] at atP
    have ci : ((s - i.val : Nat) : Int) = (s : Int) - i.val := by have := i.isLt; omega
    have cj : ((s - j.val : Nat) : Int) = (s : Int) - j.val := by have := j.isLt; omega
    rw [ci, cj, Int.sub_mul, Int.sub_mul] at atP
    have zero : ((i.val : Int) - j.val) * (y₂.val p0 - y₁.val p0) = 0 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    rcases Int.mul_eq_zero.mp zero with eq | eq
    · exact Fin.ext (by omega)
    · exact absurd (by omega) hp0
  exact count_le_of_injection code injective (fin_count (s + 1))
    ((littlewood_richardson_hives rim).hiveCount (s * t))

/-- **Bounded stretches are trivial.** If `c ≥ 1` and the stretch is bounded
    on a tail, then it equals one at every scale. -/
theorem bounded_stretch_is_one {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (base : 1 ≤ signedMultiplicity b)
    (bounded : ∃ K N : Nat, ∀ t : Nat, N ≤ t → signedStretch b t ≤ K) (t : Nat) :
    signedStretch b t = 1 := by
  obtain ⟨K, N, bound⟩ := bounded
  let model := littlewood_richardson_hives rim
  cases t with
  | zero => exact signed_lr_stretch_zero rim
  | succ t =>
    have scaleOne : HasCount (Fiber n h 1) (signedMultiplicity b) := by
      have counted : HasCount (Fiber n h 1) (signedStretch b 1) := model.hiveCount 1
      rwa [stretch_at_one] at counted
    obtain ⟨xs, _, _, len⟩ := scaleOne
    obtain ⟨x0, _⟩ : ∃ x0, x0 ∈ xs := by
      cases xs with
      | nil => simp at len; omega
      | cons x _ => exact ⟨x, List.mem_cons_self⟩
    have atLeast : 1 ≤ signedStretch b (t + 1) := by
      have := blendHive x0 x0 (t + 1) 0 (by omega)
      have mul : (t + 1) * 1 = t + 1 := Nat.mul_one _
      rw [mul] at this
      exact count_le_of_injection (fun _ : Fin 1 => this) (fun i j _ => Fin.ext (by omega))
        (fin_count 1) (model.hiveCount (t + 1))
    have atMost : signedStretch b (t + 1) ≤ 1 := by
      apply Classical.byContradiction
      intro two
      obtain ⟨ys, nodup, _, len⟩ : HasCount (Fiber n h (t + 1)) (signedStretch b (t + 1)) :=
        model.hiveCount (t + 1)
      match ys, nodup, len with
      | y₁ :: y₂ :: _, nodup, _ =>
        have ne : y₁ ≠ y₂ := by
          intro eq
          simp [eq] at nodup
        have lower := blend_lower_bound rim ne (K + N + 1)
        have upper := bound ((K + N + 1) * (t + 1)) (by
          have := Nat.le_mul_of_pos_right (K + N + 1) (show 0 < t + 1 by omega)
          omega)
        omega
      | [], _, len => simp at len; omega
      | [_], _, len => simp at len; omega
    omega

/-- **Trichotomy for LR stretching under quadratic growth.** Arbitrary rank,
    any positive base count. -/
theorem signed_lr_trichotomy {n : Nat} (b : PartitionBoundary n)
    (base : 1 ≤ signedMultiplicity b) (growth : GrowthAtMostTwo (signedStretch b)) :
    (∃ k : Nat, k ≤ signedMultiplicity b ∧ 2 ≤ signedMultiplicity b + k ∧
      ∀ t : Nat, 2 * (signedStretch b t : Int) =
        ((signedMultiplicity b : Int) + k - 2) * ((t : Int) * t) +
          ((signedMultiplicity b : Int) - k) * t + 2) ∨
    (∀ t : Nat, signedStretch b t = 1) ∨
    ((∀ d : Nat, 0 < d → ¬ SpreadAt n (HiveLRArrays.boundaryHeight b) d) ∧
      (∀ t : Nat, signedStretch b t ≤ t * (b.nu.atIndex 0).natAbs + 1) ∧
      ∀ (D : Int) (cs : List Int) (M : Nat), 0 < D →
        (∀ t : Nat, M ≤ t → evaluate cs t = D * (signedStretch b t : Int)) →
        ∃ β γ : Int, (∀ x : Int, evaluate cs x = β * x + γ) ∧ 0 < β) := by
  let rim := HiveLRArrays.boundaryHeight_rim b
  by_cases spread : ∃ d : Nat, 0 < d ∧ SpreadAt n (HiveLRArrays.boundaryHeight b) d
  · obtain ⟨d, hd, sp⟩ := spread
    obtain ⟨k, _, inside, two, pick⟩ := pick_law_of_spread_somewhere rim hd sp growth
    exact Or.inl ⟨k, inside, two, pick⟩
  · have flat : ∀ d : Nat, 0 < d → ¬ SpreadAt n (HiveLRArrays.boundaryHeight b) d :=
      fun d hd sp => spread ⟨d, hd, sp⟩
    obtain ⟨D, hD, cs, M, law⟩ := signed_lr_eventual b
    obtain ⟨a, b₀, c₀, form, _, sb, _, linear⟩ := signed_lr_eventual_signs rim growth D cs M hD law
    obtain ⟨za, _⟩ := linear flat
    by_cases slope : b₀ = 0
    · refine Or.inr (Or.inl (bounded_stretch_is_one rim base ⟨c₀.natAbs, M, fun t ht => ?_⟩))
      have value := law t ht
      rw [form, za, slope] at value
      simp only [Int.zero_mul, Int.zero_add] at value
      have nonneg : (0 : Int) ≤ signedStretch b t := by omega
      have le : (signedStretch b t : Int) ≤ D * signedStretch b t := by
        have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ D by omega) nonneg
        simpa only [Int.one_mul] using this
      have cabs := Int.le_natAbs (a := c₀)
      omega
    · refine Or.inr (Or.inr ⟨flat, flat_growth rim flat, fun D' cs' M' hD' law' => ?_⟩)
      obtain ⟨a', b', c', form', _, sb', _, linear'⟩ :=
        signed_lr_eventual_signs rim growth D' cs' M' hD' law'
      obtain ⟨za', _⟩ := linear' flat
      refine ⟨b', c', fun x => by rw [form' x, za', Int.zero_mul, Int.zero_add], ?_⟩
      -- both laws describe the same stretch on a common tail
      apply Classical.byContradiction
      intro nonpos
      have zero' : b' = 0 := by omega
      have common : ∀ t : Nat, M + M' ≤ t →
          D' * (b₀ * t + c₀) = D * c' := by
        intro t ht
        have v := law t (by omega)
        have v' := law' t (by omega)
        rw [form, za, Int.zero_mul, Int.zero_add] at v
        rw [form', za', zero'] at v'
        simp only [Int.zero_mul, Int.zero_add] at v'
        rw [v, v', Int.mul_left_comm]
      have e1 := common (M + M') (by omega)
      have e2 := common (M + M' + 1) (by omega)
      have step : D' * b₀ = 0 := by
        simp only [Int.mul_add, Int.natCast_add, Int.natCast_one, Int.mul_one] at e1 e2
        omega
      rcases Int.mul_eq_zero.mp step with h | h
      · omega
      · exact slope h

end AllCPositivity

#print axioms AllCPositivity.blendHive
#print axioms AllCPositivity.blend_lower_bound
#print axioms AllCPositivity.bounded_stretch_is_one
#print axioms AllCPositivity.signed_lr_trichotomy
