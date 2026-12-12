import EffLeanArith

/-!
# Effective route, the jet-length recursion (4a)–(4c) of effective §1.5

All statements are about natural numbers: the lengths `b_k` of the intrinsic jet algebra
modulo `k` general linear sections, the quotient lengths `ℓ_i` in (4a), and the lengths
in the two-ideal exact sequences behind (4c). The geometry that produces these numbers
(trace identity, fold obstruction, geometric monodromy, Artin-algebra exact sequences) is
**not** formalized; it enters only through the hypotheses of `JetLengths` below.

What is proved:

* `four_b`: (4a) and `ℓ_i ≤ (i-1)·b₁` give (4b), `b₀ + (m-2) ≤ C(m,2)·b₁`;
* `product_length_le`: subadditivity over products gives `ℓ_i ≤ (i-1)·b₁`;
* `chain_bound`: the two-ideal exact sequences give (4c), `s·b_k ≤ b_{k-1} + C(s,2)·b_{k+1}`;
* `jet_core`: (4b), (4c) at `s = 2R_k` and `b_r = 1` give `g ≤ Q*(m,r)` (rounding note:
  the subtraction is retained at every stage);
* `irregularity_bound`: for Albanese rank `r ≤ m-2` (with `g = 0` at `r = 0`),
  `g ≤ Q*(m) = Q*(m, m-2)`, and `g ≤ Q1a m`, the bound (1a).
-/

namespace EffLean

/-- Subadditivity of quotient lengths: if `ℓ(B/(uv)) ≤ ℓ(B/(u)) + ℓ(B/(v))`, `ℓ(B/(1)) = 0`
    and every factor has length `≤ B`, a product of `k` factors has length `≤ k·B`. -/
theorem product_length_le {α : Type} (len : List α → Nat) (B : Nat) (h0 : len [] = 0)
    (hsub : ∀ u v, len (u :: v) ≤ len [u] + len v) :
    ∀ us : List α, (∀ u ∈ us, len [u] ≤ B) → len us ≤ us.length * B
  | [], _ => by rw [h0]; exact Nat.zero_le _
  | u :: us, h => by
    have ih := product_length_le len B h0 hsub us (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have hu := h u (List.mem_cons_self ..)
    have e : (u :: us).length * B = us.length * B + B := by
      simp only [List.length_cons]; exact Nat.succ_mul _ _
    rw [e]
    have := hsub u us
    omega

/-- **(4b) from (4a).** If `g + (m-1) ≤ Σ_{i=2}^{m} ℓ_i` and `ℓ_i ≤ (i-1)·b₁`, then
    `b₀ + (m-2) ≤ R₁·b₁` with `b₀ = g+1` and `R₁ = C(m,2)`. -/
theorem four_b {m g b1 : Nat} (ℓ : Nat → Nat) (hm : 2 ≤ m)
    (h4a : g + (m - 1) ≤ sumBelow (fun j => ℓ (j + 2)) (m - 1))
    (hsub : ∀ j, j + 2 ≤ m → ℓ (j + 2) ≤ (j + 1) * b1) :
    g + 1 + (m - 2) ≤ R m 1 * b1 := by
  have h1 : sumBelow (fun j => ℓ (j + 2)) (m - 1) ≤ sumBelow (fun j => (j + 1) * b1) (m - 1) :=
    sumBelow_le (m - 1) (fun j hj => hsub j (by omega))
  rw [sumBelow_linear] at h1
  have e : m - 1 + 1 = m := by omega
  rw [e] at h1
  show g + 1 + (m - 2) ≤ pairs m * b1
  omega

/-- **(4c) from the two-ideal exact sequences.** Let `L_j = ℓ(B/(u₁⋯u_j))`, `M_j = ℓ(B/(u₁⋯u_{j-1}, u_j))`
    and `I_j = ℓ(B/((u₁⋯u_{j-1}) ∩ (u_j)))`. The surjection gives `I_j ≤ L_j`, the exact sequence
    `I_j + M_j = L_{j-1} + b_k`, and subadditivity in `B/(u_j)` gives `M_j ≤ (j-1)·b_{k+1}`.
    Then `j·b_k ≤ L_j + C(j,2)·b_{k+1}`. -/
theorem chain_bound (bk bk1 s : Nat) (L M I : Nat → Nat) (h0 : L 0 = 0)
    (step : ∀ j, 1 ≤ j → j ≤ s →
      I j ≤ L j ∧ I j + M j = L (j - 1) + bk ∧ M j ≤ (j - 1) * bk1) :
    ∀ j, j ≤ s → j * bk ≤ L j + pairs j * bk1 := by
  intro j
  induction j with
  | zero => intro _; rw [h0]; simp [pairs]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    obtain ⟨h1, h2, h3⟩ := step (j + 1) (by omega) hj
    have e0 : j + 1 - 1 = j := by omega
    rw [e0] at h2 h3
    have e1 : (j + 1) * bk = j * bk + bk := Nat.succ_mul j bk
    have e2 : pairs (j + 1) * bk1 = pairs j * bk1 + j * bk1 := by
      show (pairs j + j) * bk1 = _
      exact Nat.add_mul _ _ _
    rw [e1, e2]
    omega

/-- **Strictness propagates and the subtraction is retained** (rounding note). From (4b) with
    `m ≥ 3`, (4c) at `s = 2R_k` for `1 ≤ k < r` and `b_r = 1`, the irregularity `g = b₀ - 1`
    satisfies `g ≤ Q*(m,r)`. -/
theorem jet_core {m r g : Nat} (b : Nat → Nat) (hm : 3 ≤ m) (hr : 1 ≤ r)
    (hb0 : b 0 = g + 1) (hbr : b r = 1)
    (h4b : b 0 + (m - 2) ≤ R m 1 * b 1)
    (h4c : ∀ k, 1 ≤ k → k < r →
      2 * R m k * b k ≤ b (k - 1) + pairs (2 * R m k) * b (k + 1)) :
    g ≤ Qstar m r := by
  -- strictness: b_{k-1} < R_k b_k
  have strict : ∀ k, 1 ≤ k → k ≤ r → b (k - 1) < R m k * b k := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk
      by_cases k0 : k = 0
      · subst k0
        show b 0 < R m 1 * b 1
        omega
      · have prev := ih (by omega) (by omega)
        have c := h4c k (by omega) (by omega)
        have hR := R_succ (m := m) (by omega) k (by omega)
        have hpos := R_pos (m := m) (by omega) k
        have ep : pairs (2 * R m k) * b (k + 1) = R m k * (R m (k + 1) * b (k + 1)) := by
          rw [pairs_double, ← Nat.mul_assoc]
          have : 2 * R m k - 1 = R m (k + 1) := by omega
          rw [this]
        have e2 : 2 * R m k * b k = 2 * (R m k * b k) := Nat.mul_assoc _ _ _
        rw [ep, e2] at c
        have lt : R m k * b k < R m k * (R m (k + 1) * b (k + 1)) := by omega
        have e3 : k + 1 - 1 = k := by omega
        rw [e3]
        exact Nat.lt_of_mul_lt_mul_left lt
  -- accumulation: b₀ + (m-2) + S_k ≤ P_k b_k + 1
  have acc : ∀ k, 1 ≤ k → k ≤ r → b 0 + (m - 2) + S m k ≤ P m k * b k + 1 := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk
      by_cases k0 : k = 0
      · subst k0
        show b 0 + (m - 2) + (0 + 1) ≤ 1 * R m 1 * b 1 + 1
        rw [Nat.one_mul]
        omega
      · have prev := ih (by omega) (by omega)
        have st := strict (k + 1) (by omega) hk
        have e3 : k + 1 - 1 = k := by omega
        rw [e3] at st
        have mono : P m k * (b k + 1) ≤ P m k * (R m (k + 1) * b (k + 1)) :=
          Nat.mul_le_mul_left _ st
        rw [Nat.mul_succ] at mono
        show b 0 + (m - 2) + (S m k + P m k) ≤ P m k * R m (k + 1) * b (k + 1) + 1
        rw [Nat.mul_assoc]
        omega
  have final := acc r hr (Nat.le_refl r)
  rw [hbr, Nat.mul_one, hb0] at final
  unfold Qstar
  rw [if_neg (by omega)]
  omega

/-- Jet-length data of effective §1.5 for an `m`-sheeted cover whose base has Albanese image
    dimension `r ≥ 1` and irregularity `g`:
    * `b k` is the generic length of the intrinsic jet algebra modulo `k` general members of the
      linear family (`b₀ = g+1`, `b_r = 1` by spanning);
    * `ℓ i` is the length of `A_i/(L_i)` in (4a), with (4a) in the form `g + (m-1) ≤ Σ_{i=2}^m ℓ_i`
      and `ℓ_i ≤ (i-1)·b₁` (`product_length_le`);
    * for `1 ≤ k < r`, the lengths of the two-ideal exact sequences behind (4c), for a chain of
      `s = 2R_k` general members. -/
def JetLengths (m r g : Nat) : Prop :=
  ∃ b ℓ : Nat → Nat,
    b 0 = g + 1 ∧ b r = 1 ∧
    g + (m - 1) ≤ sumBelow (fun j => ℓ (j + 2)) (m - 1) ∧
    (∀ j, j + 2 ≤ m → ℓ (j + 2) ≤ (j + 1) * b 1) ∧
    ∀ k, 1 ≤ k → k < r → ∃ L M I : Nat → Nat, L 0 = 0 ∧
      (∀ j, 1 ≤ j → j ≤ 2 * R m k →
        I j ≤ L j ∧ I j + M j = L (j - 1) + b k ∧ M j ≤ (j - 1) * b (k + 1)) ∧
      L (2 * R m k) ≤ b (k - 1)

/-- The output of effective §1.1–1.5 for an `m`-sheeted cover with irregularity `g`:
    the Albanese image dimension `r` satisfies `r ≤ m - 2`; `r = 0` forces `g = 0`; and for
    `r ≥ 1` the jet lengths exist. -/
def JetData (m g : Nat) : Prop :=
  ∃ r, r ≤ m - 2 ∧ (r = 0 → g = 0) ∧ (1 ≤ r → JetLengths m r g)

theorem jet_bound {m r g : Nat} (hr : 1 ≤ r) (hrm : r ≤ m - 2) (h : JetLengths m r g) :
    g ≤ Qstar m r := by
  obtain ⟨b, ℓ, hb0, hbr, h4a, hsub, hchain⟩ := h
  have hm : 3 ≤ m := by omega
  have h4b := four_b ℓ (by omega) h4a hsub
  rw [← hb0] at h4b
  refine jet_core b hm hr hb0 hbr h4b ?_
  intro k hk hkr
  obtain ⟨L, M, I, hL0, hstep, hLs⟩ := hchain k hk hkr
  have := chain_bound (b k) (b (k + 1)) (2 * R m k) L M I hL0 hstep (2 * R m k) (Nat.le_refl _)
  omega

/-- **Irregularity bound (effective §1.5 with the rounding note).** -/
theorem irregularity_bound {m g : Nat} (h : JetData m g) : g ≤ Qbound m := by
  obtain ⟨r, hrm, h0, h1⟩ := h
  by_cases hr : r = 0
  · rw [h0 hr]; exact Nat.zero_le _
  · have hm : 3 ≤ m := by omega
    exact Nat.le_trans (jet_bound (by omega) hrm (h1 (by omega))) (Qstar_mono hm hrm)

/-- The same data give the bound (1a). -/
theorem irregularity_bound_1a {m g : Nat} (h : JetData m g) : g ≤ Q1a m :=
  Nat.le_trans (irregularity_bound h) (Qstar_le_Q1a m)

end EffLean
