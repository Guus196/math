import EffLeanArith

/-!
# Effective route, the closed form (5a) for every `c` (Lean 4.19.0, core only)

`overnight/effective/proof.md` §2 states that the terminal bound (1a) gives the admissible
closed form

  `D(1) = 0`, `D(2) = 1`, `D(c) = 1 + Π_{j=1}^{c-3} (1 + 2^(j-1) [C(c-1,2) - 1])` for `c ≥ 3`, (5a)

with `log₂ D(c) ≤ c²/2 + O(c log c)`. Its proof: the first entry of (5) equals (5a); check
`c ≤ 5` by substitution; for `c ≥ 6` the last product factor is at least `(c-1)²` and the
other factors increase with `c`, so `D(c) - 1 ≥ (c-1)² (D(c-1) - 1)`, which dominates the
split and divisibility entries because `D(c-1) ≥ 2`.

This module proves all of it for every `c`:

* `D5a c = c - 1 + Q1a (c - 1)` (the first entry of (5)) equals `1 + P (c-1) (c-3)` for
  `c ≥ 3` (`D5a_prod`), i.e. the displayed product, with `R_closed`;
* `D5a_growth`: `1 + (c-1)² (D5a (c-1) - 1) ≤ D5a c` for `c ≥ 6`;
* `D5a_admissible : Admissible Q1a D5a`;
* `degreeBound_Q1a_eq : degreeBound Q1a c = D5a c` for every `c`: the recursion (5) with the
  bound (1a) has exactly the closed form (5a) (`degreeBound_eq_of_admissible`);
* `D5a_le_explicit`: `D5a c ≤ 1 + 2^C(c-3,2) · C(c-1,2)^(c-3)` for `c ≥ 3`, the explicit form of
  `log₂ D(c) ≤ c²/2 + O(c log c)`.
-/

namespace EffLean

/-! ## 1. Elementary monotonicity -/

theorem mono_of_step (f : Nat → Nat) (h : ∀ c, f c ≤ f (c + 1)) :
    ∀ a b, a ≤ b → f a ≤ f b := by
  intro a b hab
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ b ih =>
    by_cases e : a = b + 1
    · subst e; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (h b)

theorem pairs_step (s : Nat) : pairs s ≤ pairs (s + 1) := by
  show pairs s ≤ pairs s + s
  omega

theorem pairs_mono {a b : Nat} (h : a ≤ b) : pairs a ≤ pairs b :=
  mono_of_step pairs pairs_step a b h

theorem pred_le_pairs (m : Nat) : m - 1 ≤ pairs m := by
  have h := two_mul_pairs m
  by_cases hm : 3 ≤ m
  · have : 3 * m ≤ m * m := Nat.mul_le_mul_right m hm
    omega
  · have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide

/-- `R m k` increases with `m` (closed form `1 + 2^(k-1) (C(m,2) - 1)`). -/
theorem R_mono_m {m m' : Nat} (hm : 2 ≤ m) (h : m ≤ m') : ∀ k, R m k ≤ R m' k
  | 0 => Nat.le_refl _
  | k + 1 => by
    rw [R_closed hm k, R_closed (Nat.le_trans hm h) k]
    exact Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (pairs_mono h) 1)) 1

theorem P_mono_m {m m' : Nat} (hm : 2 ≤ m) (h : m ≤ m') : ∀ k, P m k ≤ P m' k
  | 0 => Nat.le_refl _
  | k + 1 => by
    show P m k * R m (k + 1) ≤ P m' k * R m' (k + 1)
    exact Nat.mul_le_mul (P_mono_m hm h k) (R_mono_m hm h (k + 1))

theorem pairs_le_P {m : Nat} (hm : 2 ≤ m) : ∀ k, 1 ≤ k → pairs m ≤ P m k
  | 0, h => absurd h (by decide)
  | 1, _ => by
    show pairs m ≤ 1 * pairs m
    omega
  | k + 2, _ => by
    show pairs m ≤ P m (k + 1) * R m (k + 2)
    have h1 := pairs_le_P hm (k + 1) (by omega)
    have h2 : P m (k + 1) * 1 ≤ P m (k + 1) * R m (k + 2) :=
      Nat.mul_le_mul_left _ (R_pos hm (k + 2))
    omega

/-! ## 2. The closed form -/

/-- **The closed form (5a)**, written as the first entry `c - 1 + Q(c-1)` of (5) with the
    terminal bound (1a). See `D5a_prod` for the displayed product. -/
def D5a (c : Nat) : Nat := c - 1 + Q1a (c - 1)

theorem D5a_values : [D5a 1, D5a 2, D5a 3, D5a 4, D5a 5, D5a 6, D5a 7] =
    [0, 1, 2, 4, 67, 7031, 2801836] := by
  decide

/-- `D5a c = 1 + R₁ ⋯ R_{c-3}` with `R_j = 1 + 2^(j-1)(C(c-1,2) - 1)` (`R_closed`), for `c ≥ 3`. -/
theorem D5a_prod (c : Nat) (hc : 3 ≤ c) : D5a c = 1 + P (c - 1) (c - 3) := by
  unfold D5a Q1a
  by_cases h : c - 1 - 2 = 0
  · have : c = 3 := by omega
    subst this
    decide
  · rw [if_neg h]
    have e : c - 1 - 2 = c - 3 := by omega
    rw [e]
    have h1 := pairs_le_P (m := c - 1) (by omega) (c - 3) (by omega)
    have h2 := pred_le_pairs (c - 1)
    omega

/-- The last factor: `m² ≤ 1 + 2^(m-3) (C(m,2) - 1)` for `m = j + 5 ≥ 5`. -/
theorem sq_le_R_last (j : Nat) :
    (j + 5) * (j + 5) ≤ 1 + 2 ^ (j + 2) * (pairs (j + 5) - 1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have e1 : 2 ^ (j + 1 + 2) = 2 * 2 ^ (j + 2) := by
      rw [show j + 1 + 2 = (j + 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have e2 : pairs (j + 1 + 5) = pairs (j + 5) + (j + 5) := rfl
    have e3 : (j + 1 + 5) * (j + 1 + 5) = (j + 5 + 1) * (j + 5 + 1) := rfl
    rw [e1, e2, e3, sq_succ]
    have hp : pairs (j + 5) - 1 ≤ pairs (j + 5) + (j + 5) - 1 := by omega
    have h3 : 2 * 2 ^ (j + 2) * (pairs (j + 5) - 1) ≤
        2 * 2 ^ (j + 2) * (pairs (j + 5) + (j + 5) - 1) := Nat.mul_le_mul_left _ hp
    have h4 : 2 * 2 ^ (j + 2) * (pairs (j + 5) - 1) = 2 * (2 ^ (j + 2) * (pairs (j + 5) - 1)) :=
      Nat.mul_assoc _ _ _
    have h6 : 3 * (j + 5) ≤ (j + 5) * (j + 5) := Nat.mul_le_mul_right _ (by omega)
    omega

/-- **The growth step of (5a)**: `D(c) - 1 ≥ (c-1)² (D(c-1) - 1)` for `c ≥ 6`. -/
theorem D5a_growth (c : Nat) (hc : 6 ≤ c) :
    1 + (c - 1) * (c - 1) * (D5a (c - 1) - 1) ≤ D5a c := by
  obtain ⟨j, rfl⟩ : ∃ j, c = j + 6 := ⟨c - 6, by omega⟩
  rw [D5a_prod (j + 6) (by omega), D5a_prod (j + 6 - 1) (by omega)]
  have e1 : j + 6 - 1 = j + 5 := by omega
  have e2 : j + 6 - 3 = (j + 2) + 1 := by omega
  have e3 : j + 5 - 1 = j + 4 := by omega
  have e4 : j + 5 - 3 = j + 2 := by omega
  rw [e1, e2, e3, e4]
  show 1 + (j + 5) * (j + 5) * (1 + P (j + 4) (j + 2) - 1) ≤
    1 + P (j + 5) (j + 2) * R (j + 5) (j + 2 + 1)
  rw [R_closed (m := j + 5) (by omega) (j + 2)]
  have hP : P (j + 4) (j + 2) ≤ P (j + 5) (j + 2) := P_mono_m (by omega) (by omega) (j + 2)
  have hR := sq_le_R_last j
  have e5 : 1 + P (j + 4) (j + 2) - 1 = P (j + 4) (j + 2) := by omega
  rw [e5, Nat.mul_comm ((j + 5) * (j + 5))]
  exact Nat.add_le_add_left (Nat.mul_le_mul hP hR) 1

theorem D5a_step (c : Nat) : D5a c ≤ D5a (c + 1) := by
  by_cases hc : 5 ≤ c
  · have g := D5a_growth (c + 1) (by omega)
    have e : c + 1 - 1 = c := by omega
    rw [e] at g
    have : 1 * 1 * (D5a c - 1) ≤ c * c * (D5a c - 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    omega
  · have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

theorem D5a_mono : ∀ a b, a ≤ b → D5a a ≤ D5a b := mono_of_step D5a D5a_step

theorem two_le_D5a (c : Nat) (hc : 3 ≤ c) : 2 ≤ D5a c :=
  Nat.le_trans (by decide : 2 ≤ D5a 3) (D5a_mono 3 c hc)

/-- The split entries for `c ≤ 5`, by substitution. -/
theorem D5a_split_small : ∀ p < 5, ∀ q < 5, 2 ≤ p → 2 ≤ q → p + q - 1 ≤ 5 →
    D5a p + D5a q ≤ D5a (p + q - 1) := by
  decide

/-- The divisibility entries for `c ≤ 5`, by substitution. -/
theorem D5a_div_small : ∀ c < 6, ∀ t < 6, 2 ≤ t → t + 1 ≤ c →
    1 + t * t * (D5a (1 + (c - 1) / t) - 1) ≤ D5a c := by
  decide

/-- **(5a) is admissible** for the terminal bound (1a), for every `c`. -/
theorem D5a_admissible : Admissible Q1a D5a where
  one := by decide
  mono := D5a_mono
  terminal := fun _ _ => Nat.le_refl _
  split := by
    intro p q hp hq
    by_cases hc : p + q - 1 ≤ 5
    · exact D5a_split_small p (by omega) q (by omega) hp hq hc
    · have g := D5a_growth (p + q - 1) (by omega)
      have hpD := D5a_mono p (p + q - 1 - 1) (by omega)
      have hqD := D5a_mono q (p + q - 1 - 1) (by omega)
      have h2 := two_le_D5a (p + q - 1 - 1) (by omega)
      have h25 : 5 * 5 ≤ (p + q - 1 - 1) * (p + q - 1 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h3 := Nat.mul_le_mul_right (D5a (p + q - 1 - 1) - 1) h25
      omega
  divisible := by
    intro c t ht htc
    by_cases hc : c ≤ 5
    · exact D5a_div_small c (by omega) t (by omega) ht htc
    · have g := D5a_growth c (by omega)
      have hq : (c - 1) / t * 2 ≤ c - 1 :=
        Nat.le_trans (Nat.mul_le_mul_left _ ht) (Nat.div_mul_le_self _ _)
      have hD := D5a_mono (1 + (c - 1) / t) (c - 1) (by omega)
      have htt : t * t ≤ (c - 1) * (c - 1) := Nat.mul_le_mul (by omega) (by omega)
      have hm := Nat.mul_le_mul htt (Nat.sub_le_sub_right hD 1)
      omega

/-! ## 3. Exactness: the recursion (5) with (1a) is the closed form (5a) -/

theorem foldr_max_le (g : Nat → Nat) (B : Nat) :
    ∀ l : List Nat, (∀ p ∈ l, 2 ≤ p → g p ≤ B) →
      l.foldr (fun p acc => if 2 ≤ p then max (g p) acc else acc) 0 ≤ B
  | [], _ => Nat.zero_le _
  | p :: l, h => by
    have ih := foldr_max_le g B l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.foldr]
    by_cases hp : 2 ≤ p
    · rw [if_pos hp]
      exact Nat.max_le.mpr ⟨h p (List.mem_cons_self ..) hp, ih⟩
    · rw [if_neg hp]
      exact ih

/-- If an admissible `D` vanishes at `0` and never exceeds the first entry of (5), then it is
    the solution `degreeBound Q` of the recursion (5). -/
theorem degreeBound_eq_of_admissible {Q D : Nat → Nat} (adm : Admissible Q D) (h0 : D 0 = 0)
    (first : ∀ c, 2 ≤ c → D c ≤ c - 1 + Q (c - 1)) : ∀ c, degreeBound Q c = D c := by
  have key : ∀ c, ∀ k, k ≤ c → degreeBound Q k = D k := by
    intro c
    induction c with
    | zero =>
      intro k hk
      have : k = 0 := by omega
      subst this
      rw [degreeBound_zero, h0]
    | succ c ih =>
      intro k hk
      by_cases e : k ≤ c
      · exact ih k e
      · have : k = c + 1 := by omega
        subst this
        by_cases hc : c = 0
        · subst hc; rw [degreeBound_one, adm.one]
        · rw [degreeBound_entries Q c (by omega)]
          have L : ∀ j, j ≤ c → (table Q c).getD j 0 = D j := fun j hj =>
            (table_getD Q c j hj).trans (ih j hj)
          have hfirst : c + 1 - 1 + Q (c + 1 - 1) = D (c + 1) :=
            Nat.le_antisymm (adm.terminal (c + 1) (by omega)) (first (c + 1) (by omega))
          apply Nat.le_antisymm
          · simp only [entries]
            refine Nat.max_le.mpr ⟨hfirst.symm ▸ Nat.le_refl _, Nat.max_le.mpr ⟨?_, ?_⟩⟩
            · rw [show c + 1 - 1 = c by omega, L c (Nat.le_refl _)]
              exact adm.mono _ _ (by omega)
            · refine Nat.max_le.mpr ⟨?_, ?_⟩
              · apply foldr_max_le
                intro p hp h2
                have hpc : p ≤ c := by have := List.mem_range.mp hp; omega
                show (table Q c).getD p 0 + (table Q c).getD (c + 1 + 1 - p) 0 ≤ D (c + 1)
                rw [L p hpc, L (c + 1 + 1 - p) (by omega)]
                have s := adm.split p (c + 1 + 1 - p) h2 (by omega)
                rwa [show p + (c + 1 + 1 - p) - 1 = c + 1 by omega] at s
              · apply foldr_max_le
                intro t ht h2
                have htc : t ≤ c := by have := List.mem_range.mp ht; omega
                have hq : (c + 1 - 1) / t * 2 ≤ c + 1 - 1 :=
                  Nat.le_trans (Nat.mul_le_mul_left _ h2) (Nat.div_mul_le_self _ _)
                show 1 + t * t * ((table Q c).getD (1 + (c + 1 - 1) / t) 0 - 1) ≤ D (c + 1)
                rw [L (1 + (c + 1 - 1) / t) (by omega)]
                exact adm.divisible (c + 1) t h2 (by omega)
          · rw [← hfirst]
            simp only [entries]
            exact Nat.le_max_left _ _
  exact fun c => key c c (Nat.le_refl _)

/-- **The recursion (5) with the bound (1a) is exactly the closed form (5a)**, for every `c`. -/
theorem degreeBound_Q1a_eq (c : Nat) : degreeBound Q1a c = D5a c :=
  degreeBound_eq_of_admissible D5a_admissible (by decide) (fun _ _ => Nat.le_refl _) c

/-! ## 4. Size of (5a) -/

theorem R_le_pow (m : Nat) (hm : 2 ≤ m) (k : Nat) : R m (k + 1) ≤ 2 ^ k * pairs m := by
  rw [R_closed hm k]
  obtain ⟨p, hp⟩ : ∃ p, pairs m = p + 1 := ⟨pairs m - 1, by have := pairs_pos hm; omega⟩
  rw [hp, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
  have : 0 < 2 ^ k := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  omega

theorem P_le_pow (m : Nat) (hm : 2 ≤ m) : ∀ k, P m k ≤ 2 ^ pairs k * pairs m ^ k
  | 0 => by
    show 1 ≤ 2 ^ 0 * pairs m ^ 0
    simp
  | k + 1 => by
    show P m k * R m (k + 1) ≤ 2 ^ (pairs k + k) * pairs m ^ (k + 1)
    have h := Nat.mul_le_mul (P_le_pow m hm k) (R_le_pow m hm k)
    have e : 2 ^ pairs k * pairs m ^ k * (2 ^ k * pairs m) =
        2 ^ (pairs k + k) * pairs m ^ (k + 1) := by
      rw [Nat.pow_add, Nat.pow_succ, Nat.mul_mul_mul_comm]
    rw [e] at h
    exact h

/-- **Explicit size of (5a)**: `D(c) ≤ 1 + 2^C(c-3,2) · C(c-1,2)^(c-3)` for `c ≥ 3`; hence
    `log₂ D(c) ≤ c²/2 + O(c log c)`. -/
theorem D5a_le_explicit (c : Nat) (hc : 3 ≤ c) :
    D5a c ≤ 1 + 2 ^ pairs (c - 3) * pairs (c - 1) ^ (c - 3) := by
  rw [D5a_prod c hc]
  exact Nat.add_le_add_left (P_le_pow (c - 1) (by omega) (c - 3)) 1

end EffLean
