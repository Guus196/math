/-!
# Effective route to KTT 3.3, arithmetic layer (Lean 4.19.0, core only)

Day 12 round `effective-lean`. This module formalizes the purely arithmetic parts of
`overnight/effective/proof.md` §§1.5, 2 and of `overnight/consequences/effective-rounding.md`:

* `pairs s = C(s,2)` and `multichoose k n = C(k+n-1,n)` (multisets), with the inequalities
  used for repeated isotropic factors in §2.2 (`n ≤ h-1`, `k-1 ≤ h-1`);
* the sequence `R₁ = C(m,2)`, `R_{k+1} = 2R_k - 1`, its products `P_k = R₁⋯R_k`, the
  partial sums `S_k = P₀ + ⋯ + P_{k-1}` and the refined irregularity bound
  `Q*(m,r) = P_r - S_r - (m-2)` of the rounding note, with the (1a) form
  `P_r - (m-1)` and the closed form `R_k = 1 + 2^(k-1)(C(m,2)-1)`;
* the degree recursion (5) for an arbitrary terminal bound `Q`, computed by a table
  (`degreeBound`), and the abstract notion `Admissible Q D` of a bound satisfying the four
  entries of (5); `degreeBound Q` is admissible (`degreeBound_admissible`);
* the list form of `D(p)+D(q) ≤ D(p+q-1) ≤ D(pq)` (`sum_le_prod`).

The jet-length recursion (4a)–(4c) is in `EffLeanJet`.
-/

namespace EffLean

/-! ## 1. Elementary functions -/

/-- `pairs s = s(s-1)/2 = C(s,2)`. -/
def pairs : Nat → Nat
  | 0 => 0
  | s + 1 => pairs s + s

theorem sq_succ (s : Nat) : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

theorem two_mul_pairs (s : Nat) : 2 * pairs s + s = s * s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [pairs]
    rw [sq_succ]
    omega

/-- `C(2R, 2) = R (2R - 1)`. -/
theorem pairs_double (R : Nat) : pairs (2 * R) = R * (2 * R - 1) := by
  have h := two_mul_pairs (2 * R)
  have e1 : (2 * R) * (2 * R) = 4 * (R * R) := by
    rw [Nat.mul_mul_mul_comm]
  have e2 : R * (2 * R - 1) = 2 * (R * R) - R := by
    rw [Nat.mul_sub_one, Nat.mul_left_comm]
  rw [e1] at h
  rw [e2]
  omega

/-- Pascal's binomial coefficients. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | a + 1, b + 1 => choose a b + choose a (b + 1)

theorem choose_zero_right (a : Nat) : choose a 0 = 1 := by
  cases a <;> rfl

theorem choose_succ_succ (a b : Nat) : choose (a + 1) (b + 1) = choose a b + choose a (b + 1) :=
  rfl

theorem choose_eq_zero : ∀ a b, a < b → choose a b = 0
  | _, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => by
    rw [choose_succ_succ, choose_eq_zero a b (by omega), choose_eq_zero a (b + 1) (by omega)]

theorem choose_self : ∀ a, choose a a = 1
  | 0 => rfl
  | a + 1 => by rw [choose_succ_succ, choose_self a, choose_eq_zero a (a + 1) (by omega)]

theorem choose_one_right : ∀ a, choose a 1 = a
  | 0 => rfl
  | a + 1 => by rw [choose_succ_succ, choose_zero_right, choose_one_right a]; omega

theorem choose_succ_self : ∀ n, choose (n + 1) n = n + 1
  | 0 => rfl
  | n + 1 => by
    rw [choose_succ_succ, choose_succ_self n, choose_self]

theorem choose_le_succ (a b : Nat) : choose a b ≤ choose (a + 1) b := by
  cases b with
  | zero => rw [choose_zero_right, choose_zero_right]; exact Nat.le_refl _
  | succ b => rw [choose_succ_succ]; exact Nat.le_add_left _ _

theorem choose_mono (b : Nat) {a a' : Nat} (h : a ≤ a') : choose a b ≤ choose a' b := by
  induction a' with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ a' ih =>
    by_cases e : a = a' + 1
    · subst e; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (choose_le_succ a' b)

/-- `C(k+n, n+1) ≥ k`. -/
theorem le_choose_diag (k : Nat) : ∀ n, k ≤ choose (k + n) (n + 1)
  | 0 => by rw [Nat.add_zero, choose_one_right]; exact Nat.le_refl _
  | n + 1 => by
    have ih := le_choose_diag k n
    have e : k + (n + 1) = (k + n) + 1 := by omega
    rw [e, choose_succ_succ]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Number of multisets of size `n` from `k` types, `h = C(k+n-1, n)` (`h_i` in §2.2). -/
def multichoose (k n : Nat) : Nat := if n = 0 then 1 else if k = 0 then 0 else choose (k + n - 1) n

/-- A repeated active factor (`k ≥ 2` sections, multiplicity `n`) has
    `h = C(k+n-1,n) ≥ n+1`, so its contribution `n` is at most `h - 1`. -/
theorem succ_le_multichoose {k n : Nat} (hk : 2 ≤ k) : n + 1 ≤ multichoose k n := by
  unfold multichoose
  by_cases hn : n = 0
  · rw [if_pos hn]; omega
  · rw [if_neg hn, if_neg (by omega)]
    have := choose_mono n (show n + 1 ≤ k + n - 1 by omega)
    rw [choose_succ_self] at this
    exact this

/-- ... and `h ≥ k` for `n ≥ 1`, so its contribution `k - 1` is at most `h - 1`. -/
theorem le_multichoose {k n : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n) : k ≤ multichoose k n := by
  unfold multichoose
  rw [if_neg (by omega), if_neg (by omega)]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have e : k + (j + 1) - 1 = k + j := by omega
  rw [e]
  exact le_choose_diag k j

/-! ## 2. Lists: sums and products -/

/-- Sum of a list of naturals. -/
def sumL : List Nat → Nat
  | [] => 0
  | a :: l => a + sumL l

/-- Product of a list of naturals. -/
def prodL : List Nat → Nat
  | [] => 1
  | a :: l => a * prodL l

/-- `Σ_{j < n} f j`. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow f n + f n

theorem sumBelow_le {f g : Nat → Nat} : ∀ n, (∀ j, j < n → f j ≤ g j) →
    sumBelow f n ≤ sumBelow g n
  | 0, _ => Nat.le_refl _
  | n + 1, h => by
    simp only [sumBelow]
    exact Nat.add_le_add (sumBelow_le n (fun j hj => h j (by omega))) (h n (by omega))

/-- `Σ_{j < n} (j+1)·B = C(n+1, 2)·B`. -/
theorem sumBelow_linear (B : Nat) : ∀ n, sumBelow (fun j => (j + 1) * B) n = pairs (n + 1) * B
  | 0 => by simp [sumBelow, pairs]
  | n + 1 => by
    simp only [sumBelow]
    rw [sumBelow_linear B n]
    show pairs (n + 1) * B + (n + 1) * B = (pairs (n + 1) + (n + 1)) * B
    exact (Nat.add_mul _ _ _).symm

/-! ## 3. The jet-length sequence and the refined irregularity bound -/

/-- `R m k`: `R₁ = C(m,2)`, `R_{k+1} = 2R_k - 1` (effective §1.5). `R m 0 = 1` is a dummy. -/
def R (m : Nat) : Nat → Nat
  | 0 => 1
  | 1 => pairs m
  | k + 2 => 2 * R m (k + 1) - 1

/-- `P m k = R₁ ⋯ R_k`. -/
def P (m : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => P m k * R m (k + 1)

/-- `S m k = P₀ + ⋯ + P_{k-1}` (so `S m k = 1 + Σ_{i=1}^{k-1} P_i` for `k ≥ 1`). -/
def S (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => S m k + P m k

/-- The refined bound of `consequences/effective-rounding.md`:
    `Q*(m,r) = Π_{j≤r} R_j - Σ_{i=1}^{r-1} Π_{j≤i} R_j - m + 1` for `r ≥ 1`, and `0` at `r = 0`. -/
def Qstar (m r : Nat) : Nat := if r = 0 then 0 else P m r - (S m r + (m - 2))

/-- `Q*(m) = Q*(m, m-2)`, the bound used for an `m`-sheeted cover (Albanese rank `≤ m-2`). -/
def Qbound (m : Nat) : Nat := Qstar m (m - 2)

/-- The bound (1a) of effective §1.5, `Π_{j≤r} R_j - m + 1` for `r ≥ 1`. -/
def Q1a (m : Nat) : Nat := if m - 2 = 0 then 0 else P m (m - 2) - (m - 1)

theorem pairs_pos {m : Nat} (hm : 2 ≤ m) : 1 ≤ pairs m := by
  have h := two_mul_pairs m
  have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
  omega

theorem pairs_ge_three {m : Nat} (hm : 3 ≤ m) : 3 ≤ pairs m := by
  have h := two_mul_pairs m
  have : 3 * m ≤ m * m := Nat.mul_le_mul_right m hm
  omega

theorem R_pos {m : Nat} (hm : 2 ≤ m) : ∀ k, 1 ≤ R m k
  | 0 => Nat.le_refl _
  | 1 => pairs_pos hm
  | k + 2 => by
    have := R_pos hm (k + 1)
    simp only [R]
    omega

theorem R_ge_three {m : Nat} (hm : 3 ≤ m) : ∀ k, 1 ≤ k → 3 ≤ R m k
  | 0, h => by omega
  | 1, _ => pairs_ge_three hm
  | k + 2, _ => by
    have := R_ge_three hm (k + 1) (by omega)
    simp only [R]
    omega

theorem R_succ {m : Nat} (hm : 2 ≤ m) (k : Nat) (hk : 1 ≤ k) : R m (k + 1) + 1 = 2 * R m k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := R_pos hm (j + 1)
  show 2 * R m (j + 1) - 1 + 1 = 2 * R m (j + 1)
  omega

/-- Closed form `R_k = 1 + 2^(k-1) (C(m,2) - 1)`, as displayed in (1a). -/
theorem R_closed {m : Nat} (hm : 2 ≤ m) : ∀ k, R m (k + 1) = 1 + 2 ^ k * (pairs m - 1)
  | 0 => by
    have := pairs_pos hm
    simp only [R, Nat.pow_zero, Nat.one_mul]
    omega
  | k + 1 => by
    have ih := R_closed hm k
    show 2 * R m (k + 1) - 1 = 1 + 2 ^ (k + 1) * (pairs m - 1)
    rw [ih, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    omega

theorem P_pos {m : Nat} (hm : 2 ≤ m) : ∀ k, 1 ≤ P m k
  | 0 => Nat.le_refl _
  | k + 1 => by
    simp only [P]
    exact Nat.mul_le_mul (P_pos hm k) (R_pos hm (k + 1))

/-- Monotonicity in the Albanese rank (the increment is `(R_{r+1}-2)·P_r ≥ 0`). -/
theorem Qstar_succ_le {m : Nat} (hm : 3 ≤ m) (r : Nat) : Qstar m r ≤ Qstar m (r + 1) := by
  by_cases hr : r = 0
  · subst hr; simp [Qstar]
  · have h3 := R_ge_three hm (r + 1) (by omega)
    have hP : P m r * 2 ≤ P m r * R m (r + 1) := Nat.mul_le_mul_left _ (by omega)
    simp only [Qstar, hr, if_false, Nat.add_one_ne_zero, P, S]
    omega

theorem Qstar_mono {m : Nat} (hm : 3 ≤ m) {r r' : Nat} (h : r ≤ r') : Qstar m r ≤ Qstar m r' := by
  induction r' with
  | zero =>
    have : r = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ r' ih =>
    by_cases e : r = r' + 1
    · subst e; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Qstar_succ_le hm r')

/-- The refined bound never exceeds the (1a) bound. -/
theorem Qstar_le_Q1a (m : Nat) : Qbound m ≤ Q1a m := by
  unfold Qbound Q1a Qstar
  by_cases h : m - 2 = 0
  · simp [h]
  · simp only [h, if_false]
    have : 1 ≤ S m (m - 2) := by
      obtain ⟨j, hj⟩ : ∃ j, m - 2 = j + 1 := ⟨m - 3, by omega⟩
      rw [hj]
      simp only [S]
      have : P m j ≥ 1 := P_pos (by omega) j
      omega
    omega

/-! ## 4. The degree recursion (5) and admissible bounds -/

/-- Maximum over `2 ≤ p ≤ c-1` of `D p + D (c+1-p)` (split entry of (5); `0` if empty). -/
def splitMax (D : Nat → Nat) (c : Nat) : Nat :=
  (List.range c).foldr (fun p acc => if 2 ≤ p then max (D p + D (c + 1 - p)) acc else acc) 0

/-- Maximum over `2 ≤ t ≤ c-1` of `1 + t²(D(1 + ⌊(c-1)/t⌋) - 1)` (divisibility entry). -/
def divMax (D : Nat → Nat) (c : Nat) : Nat :=
  (List.range c).foldr
    (fun t acc => if 2 ≤ t then max (1 + t * t * (D (1 + (c - 1) / t) - 1)) acc else acc) 0

/-- The four entries of (5) at `c ≥ 2`, given the values `D` at smaller arguments. -/
def entries (Q D : Nat → Nat) (c : Nat) : Nat :=
  max (c - 1 + Q (c - 1)) (max (D (c - 1)) (max (splitMax D c) (divMax D c)))

/-- One step of the recursion, reading earlier values from a table. -/
def stepVal (Q : Nat → Nat) (L : List Nat) (c : Nat) : Nat :=
  if c ≤ 1 then 0 else entries Q (fun k => L.getD k 0) c

/-- The table `[D 0, …, D c]` of the recursion (5). -/
def table (Q : Nat → Nat) : Nat → List Nat
  | 0 => [0]
  | c + 1 => table Q c ++ [stepVal Q (table Q c) (c + 1)]

/-- **The degree recursion (5)** of effective §2, for the terminal bound `Q`. -/
def degreeBound (Q : Nat → Nat) (c : Nat) : Nat := (table Q c).getD c 0

/-- A bound satisfying every entry of (5), with `D 1 = 0` and monotonicity. The induction
    of `EffLeanInduction` works for every admissible `D`; `degreeBound Q` is the least one. -/
structure Admissible (Q D : Nat → Nat) : Prop where
  one : D 1 = 0
  mono : ∀ a b, a ≤ b → D a ≤ D b
  terminal : ∀ c, 2 ≤ c → c - 1 + Q (c - 1) ≤ D c
  split : ∀ p q, 2 ≤ p → 2 ≤ q → D p + D q ≤ D (p + q - 1)
  divisible : ∀ c t, 2 ≤ t → t + 1 ≤ c → 1 + t * t * (D (1 + (c - 1) / t) - 1) ≤ D c

theorem le_foldr_max (g : Nat → Nat) : ∀ (l : List Nat) (init p : Nat), p ∈ l → 2 ≤ p →
    g p ≤ l.foldr (fun q acc => if 2 ≤ q then max (g q) acc else acc) init
  | [], _, _, h, _ => nomatch h
  | q :: l, init, p, h, hp => by
    rw [List.foldr_cons]
    cases List.mem_cons.mp h with
    | inl e =>
      subst e
      rw [if_pos hp]
      exact Nat.le_max_left _ _
    | inr h' =>
      have ih := le_foldr_max g l init p h' hp
      by_cases hq : 2 ≤ q
      · rw [if_pos hq]; exact Nat.le_trans ih (Nat.le_max_right _ _)
      · rw [if_neg hq]; exact ih

theorem table_length (Q : Nat → Nat) : ∀ c, (table Q c).length = c + 1
  | 0 => rfl
  | c + 1 => by simp [table, table_length Q c]

theorem getD_append_left (l l' : List Nat) (k : Nat) (h : k < l.length) :
    (l ++ l').getD k 0 = l.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_last (l : List Nat) (x k : Nat) (h : k = l.length) :
    (l ++ [x]).getD k 0 = x := by
  subst h
  simp [List.getD_eq_getElem?_getD]

theorem table_prefix (Q : Nat → Nat) (c k : Nat) (hk : k ≤ c) :
    (table Q (c + 1)).getD k 0 = (table Q c).getD k 0 := by
  simp only [table]
  exact getD_append_left _ _ k (by rw [table_length]; omega)

theorem table_getD (Q : Nat → Nat) : ∀ c k, k ≤ c → (table Q c).getD k 0 = degreeBound Q k := by
  intro c
  induction c with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this; rfl
  | succ c ih =>
    intro k hk
    by_cases h : k ≤ c
    · rw [table_prefix Q c k h, ih k h]
    · have : k = c + 1 := by omega
      subst this; rfl

theorem degreeBound_succ (Q : Nat → Nat) (c : Nat) :
    degreeBound Q (c + 1) = stepVal Q (table Q c) (c + 1) := by
  simp only [degreeBound, table]
  exact getD_append_last _ _ _ (by rw [table_length])

theorem degreeBound_entries (Q : Nat → Nat) (c : Nat) (hc : 1 ≤ c) :
    degreeBound Q (c + 1) = entries Q (fun k => (table Q c).getD k 0) (c + 1) := by
  rw [degreeBound_succ]
  simp only [stepVal]
  rw [if_neg (by omega)]

theorem degreeBound_zero (Q : Nat → Nat) : degreeBound Q 0 = 0 := rfl

theorem degreeBound_one (Q : Nat → Nat) : degreeBound Q 1 = 0 := rfl

theorem degreeBound_step (Q : Nat → Nat) (c : Nat) : degreeBound Q c ≤ degreeBound Q (c + 1) := by
  by_cases hc : c = 0
  · subst hc; rw [degreeBound_zero]; exact Nat.zero_le _
  · rw [degreeBound_entries Q c (by omega)]
    have e : (table Q c).getD (c + 1 - 1) 0 = degreeBound Q c := table_getD Q c _ (by omega)
    calc degreeBound Q c = (table Q c).getD (c + 1 - 1) 0 := e.symm
      _ ≤ entries Q (fun k => (table Q c).getD k 0) (c + 1) :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

theorem degreeBound_mono (Q : Nat → Nat) (a b : Nat) (h : a ≤ b) :
    degreeBound Q a ≤ degreeBound Q b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ b ih =>
    by_cases e : a = b + 1
    · subst e; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (degreeBound_step Q b)

/-- `degreeBound Q` satisfies every entry of (5). -/
theorem degreeBound_admissible (Q : Nat → Nat) : Admissible Q (degreeBound Q) where
  one := degreeBound_one Q
  mono := degreeBound_mono Q
  terminal := by
    intro c hc
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [degreeBound_entries Q c' (by omega)]
    exact Nat.le_max_left _ _
  split := by
    intro p q hp hq
    obtain ⟨c', hc'⟩ : ∃ c', p + q - 1 = c' + 1 := ⟨p + q - 2, by omega⟩
    rw [hc', degreeBound_entries Q c' (by omega)]
    have hpq : c' + 1 + 1 - p = q := by omega
    have hmem : p ∈ List.range (c' + 1) := List.mem_range.mpr (by omega)
    have key : (table Q c').getD p 0 + (table Q c').getD (c' + 1 + 1 - p) 0 ≤
        splitMax (fun k => (table Q c').getD k 0) (c' + 1) :=
      le_foldr_max (fun p => (table Q c').getD p 0 + (table Q c').getD (c' + 1 + 1 - p) 0)
        (List.range (c' + 1)) 0 p hmem hp
    rw [hpq, table_getD Q c' p (by omega), table_getD Q c' q (by omega)] at key
    exact Nat.le_trans key (Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  divisible := by
    intro c t ht htc
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [degreeBound_entries Q c' (by omega)]
    have hmem : t ∈ List.range (c' + 1) := List.mem_range.mpr (by omega)
    have key : 1 + t * t * ((table Q c').getD (1 + (c' + 1 - 1) / t) 0 - 1) ≤
        divMax (fun k => (table Q c').getD k 0) (c' + 1) :=
      le_foldr_max
        (fun t => 1 + t * t * ((table Q c').getD (1 + (c' + 1 - 1) / t) 0 - 1))
        (List.range (c' + 1)) 0 t hmem ht
    have hdiv : (c' + 1 - 1) / t ≤ c' - 1 := by
      apply Nat.div_le_of_le_mul
      have : 2 * (c' - 1) ≤ t * (c' - 1) := Nat.mul_le_mul_right _ ht
      omega
    rw [table_getD Q c' _ (by omega)] at key
    exact Nat.le_trans key (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

/-- `degreeBound Q c ≥ c - 1` for every `c` (from the terminal entry). -/
theorem Admissible.pred_le {Q D : Nat → Nat} (adm : Admissible Q D) (c : Nat) (hc : 2 ≤ c) :
    c - 1 ≤ D c :=
  Nat.le_trans (Nat.le_add_right _ _) (adm.terminal c hc)

/-- `D(p) + D(q) ≤ D(pq)` for `p, q ≥ 2` (effective §2.2: `D(p)+D(q) ≤ D(p+q-1) ≤ D(pq)`). -/
theorem Admissible.split_mul {Q D : Nat → Nat} (adm : Admissible Q D) (p q : Nat)
    (hp : 2 ≤ p) (hq : 2 ≤ q) : D p + D q ≤ D (p * q) := by
  have h1 : p + q - 1 ≤ p * q := by
    have a1 : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp
    have a2 : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq
    omega
  exact Nat.le_trans (adm.split p q hp hq) (adm.mono _ _ h1)

theorem prodL_pos : ∀ hs : List Nat, (∀ h ∈ hs, 1 ≤ h) → 1 ≤ prodL hs
  | [], _ => Nat.le_refl _
  | h :: hs, hh => by
    simp only [prodL]
    exact Nat.mul_le_mul (hh h (List.mem_cons_self ..))
      (prodL_pos hs (fun x hx => hh x (List.mem_cons_of_mem _ hx)))

/-- **Several active factors.** `Σ D(h_i) ≤ D(Π h_i)` for factors `h_i ≥ 1`. -/
theorem Admissible.sum_le_prod {Q D : Nat → Nat} (adm : Admissible Q D) :
    ∀ hs : List Nat, (∀ h ∈ hs, 1 ≤ h) → sumL (hs.map D) ≤ D (prodL hs)
  | [], _ => by simp [sumL, prodL]
  | h :: hs, hh => by
    simp only [List.map, sumL, prodL]
    have ih := adm.sum_le_prod hs (fun x hx => hh x (List.mem_cons_of_mem _ hx))
    have h1 : 1 ≤ h := hh h (List.mem_cons_self ..)
    have hP := prodL_pos hs (fun x hx => hh x (List.mem_cons_of_mem _ hx))
    by_cases e : h = 1
    · subst e
      rw [adm.one, Nat.one_mul]
      omega
    · by_cases f : prodL hs = 1
      · rw [f, Nat.mul_one]
        rw [f, adm.one] at ih
        omega
      · exact Nat.le_trans (Nat.add_le_add_left ih _) (adm.split_mul h _ (by omega) (by omega))

/-! ## 5. Values -/

/-- The terminal bound obtained from (1) of effective §1.4: `t₁ = 1`,
    `t_{j+1} = t_j + C(t_j + r, r) - 1`, `H = t_{m-1}`, `Q = H^r - 1` at `r = m - 2`. -/
def tSeq (r : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => tSeq r j + choose (tSeq r j + r) r - 1

def Qjet (m : Nat) : Nat := if m < 3 then 0 else (tSeq (m - 2) (m - 2)) ^ (m - 2) - 1

theorem Qbound_values : [Qbound 1, Qbound 2, Qbound 3, Qbound 4, Qbound 5] = [0, 0, 1, 57, 6826] := by
  decide

theorem Q1a_values : [Q1a 1, Q1a 2, Q1a 3, Q1a 4, Q1a 5] = [0, 0, 1, 63, 7026] := by
  decide

theorem Qjet_values : [Qjet 1, Qjet 2, Qjet 3, Qjet 4] = [0, 0, 1, 143] := by
  decide

/-- Refined recursion: `0, 1, 2, 4, 61, 6831` (rounding note). -/
theorem degreeBound_Qbound_values :
    [degreeBound Qbound 1, degreeBound Qbound 2, degreeBound Qbound 3, degreeBound Qbound 4,
      degreeBound Qbound 5, degreeBound Qbound 6] = [0, 1, 2, 4, 61, 6831] := by
  decide

/-- (1a) choice: `0, 1, 2, 4, 67, 7031` (effective (5a)). -/
theorem degreeBound_Q1a_values :
    [degreeBound Q1a 1, degreeBound Q1a 2, degreeBound Q1a 3, degreeBound Q1a 4,
      degreeBound Q1a 5, degreeBound Q1a 6] = [0, 1, 2, 4, 67, 7031] := by
  decide

/-- (1) choice: `D(2..5) = 1, 2, 4, 147` (effective §2, below (5)). -/
theorem degreeBound_Qjet_values :
    [degreeBound Qjet 2, degreeBound Qjet 3, degreeBound Qjet 4, degreeBound Qjet 5] =
      [1, 2, 4, 147] := by
  decide

end EffLean
