import LatticeLaws

/-!
# The free-row prefix model of two-letter LR stretching

Lean 4.19.0, standard library only (plus the vendored `LatticeLaws` snapshot of
`overnight/lean-dickson`, used here only for `CountOf` and list lemmas).

After the forced dominoes (columns of height two) are removed, an LR tableau of content
`(m₁, m₂)` is a choice of free twos in rows of free widths `f 0, …, f (n-1)`, subject to
the ballot condition. With `P i` the number of free twos in the first `i` rows the
conditions are, for `i < n`,

  `P i ≤ P (i+1) ≤ P i + f i`,   `P i + P (i+1) ≤ f 0 + ⋯ + f (i-1)`,

with `P 0 = 0` and `P i = M` for `i ≥ n` (`Sol n f M P`). Scale `t` multiplies all data
by `t` (`sc t`). This is the two-row Kostka (SL₂ tensor product) model.

Main facts proved here:
* `deg_count_one`: if `M = 0` or some row satisfies `N ≤ M + f j` (`N` the total free
  width), any two solutions at the same scale coincide; with one solution at scale one the
  count is `1` at every scale.
* `many_solutions`: if all `n` rows are positive, `M ≥ 1`, `2M ≤ N` and `M + f j < N` for
  every row (the non-degenerate case), there are at least `n - 2` solutions at scale one,
  given explicitly as interval bumps of the minimal solution.
-/

namespace LeanUniform

open LatticeLaws (CountOf length_le_of_nodup_subset)

/-- Prefix sums: `pre f i = f 0 + ⋯ + f (i - 1)`. -/
def pre (f : Nat → Int) : Nat → Int
  | 0 => 0
  | i + 1 => pre f i + f i

theorem pre_zero (f : Nat → Int) : pre f 0 = 0 := rfl
theorem pre_succ (f : Nat → Int) (i : Nat) : pre f (i + 1) = pre f i + f i := rfl

/-- Solutions of the prefix model: `n` rows of free widths `f`, `M` free twos. -/
structure Sol (n : Nat) (f : Nat → Int) (M : Int) (P : Nat → Int) : Prop where
  zero : P 0 = 0
  top : ∀ i, n ≤ i → P i = M
  up : ∀ i, i < n → P i ≤ P (i + 1)
  cap : ∀ i, i < n → P (i + 1) ≤ P i + f i
  ballot : ∀ i, i < n → P i + P (i + 1) ≤ pre f i

/-- Data scaled by `t`. -/
def sc (t : Nat) (g : Nat → Int) : Nat → Int := fun i => (t : Int) * g i

theorem pre_sc (t : Nat) (f : Nat → Int) : ∀ i, pre (sc t f) i = (t : Int) * pre f i
  | 0 => by simp [pre]
  | i + 1 => by
    rw [pre_succ, pre_succ, pre_sc t f i, Int.mul_add]
    rfl

theorem Sol.scale {n : Nat} {f : Nat → Int} {M : Int} {P : Nat → Int} (h : Sol n f M P)
    (t : Nat) : Sol n (sc t f) ((t : Int) * M) (sc t P) where
  zero := by simp [sc, h.zero]
  top i hi := by simp [sc, h.top i hi]
  up i hi := Int.mul_le_mul_of_nonneg_left (h.up i hi) (Int.ofNat_zero_le t)
  cap i hi := by
    have := Int.mul_le_mul_of_nonneg_left (h.cap i hi) (Int.ofNat_zero_le t)
    simp only [sc]
    rw [Int.mul_add] at this
    exact this
  ballot i hi := by
    have := Int.mul_le_mul_of_nonneg_left (h.ballot i hi) (Int.ofNat_zero_le t)
    simp only [sc]
    rw [pre_sc, ← Int.mul_add]
    exact this

/-! ## Telescoping -/

theorem Sol.tele {n : Nat} {f : Nat → Int} {M : Int} {P : Nat → Int} (h : Sol n f M P) :
    ∀ j i, i ≤ j → j ≤ n → P i ≤ P j ∧ P j - P i ≤ pre f j - pre f i
  | 0, i, hij, _ => by
    have : i = 0 := by omega
    subst this
    omega
  | j + 1, i, hij, hjn => by
    by_cases e : i = j + 1
    · subst e
      omega
    · obtain ⟨a, b⟩ := h.tele j i (by omega) (by omega)
      have u := h.up j (by omega)
      have c := h.cap j (by omega)
      have p : pre f (j + 1) = pre f j + f j := rfl
      constructor <;> omega

/-- Ballot invariant: `2 P i ≤ f 0 + ⋯ + f (i-1)`. -/
theorem Sol.half {n : Nat} {f : Nat → Int} {M : Int} {P : Nat → Int} (h : Sol n f M P) :
    ∀ i, i ≤ n → 2 * P i ≤ pre f i
  | 0, _ => by rw [h.zero, pre_zero]; omega
  | i + 1, hi => by
    have b := h.ballot i (by omega)
    have c := h.cap i (by omega)
    have p : pre f (i + 1) = pre f i + f i := rfl
    omega

theorem Sol.top_le {n : Nat} {f : Nat → Int} {M : Int} {P : Nat → Int} (h : Sol n f M P) :
    0 ≤ M ∧ 2 * M ≤ pre f n := by
  have t1 := h.tele n 0 (Nat.zero_le n) (Nat.le_refl n)
  have z := h.zero
  have tp := h.top n (Nat.le_refl n)
  have hf := h.half n (Nat.le_refl n)
  constructor <;> omega

/-! ## The degenerate case: at most one solution -/

/-- Degeneracy: no free twos, or one row at least as wide as all free ones together. -/
def Degenerate (n : Nat) (f : Nat → Int) (M : Int) : Prop :=
  M = 0 ∨ ∃ j, j < n ∧ pre f n ≤ M + f j

theorem Sol.eq_zero_of {n : Nat} {f : Nat → Int} {M : Int} {P : Nat → Int} (h : Sol n f M P)
    (hM : M = 0) (i : Nat) : P i = 0 := by
  by_cases hi : n ≤ i
  · rw [h.top i hi, hM]
  · have t1 := h.tele i 0 (Nat.zero_le i) (by omega)
    have t2 := h.tele n i (by omega) (Nat.le_refl n)
    have z := h.zero
    have tp := h.top n (Nat.le_refl n)
    omega

theorem Sol.eq_of_wide {n : Nat} {f : Nat → Int} {M : Int} {P : Nat → Int} (h : Sol n f M P)
    {j : Nat} (hj : j < n) (hd : pre f n ≤ M + f j) (i : Nat) :
    P i = if i ≤ j then 0 else if i ≤ n then pre f i - f j else M := by
  have z := h.zero
  have topn := h.top n (Nat.le_refl n)
  have t1 := h.tele n (j + 1) (by omega) (Nat.le_refl n)
  have b := h.ballot j hj
  have tj := h.tele j 0 (Nat.zero_le j) (by omega)
  have p : pre f (j + 1) = pre f j + f j := rfl
  have Pj : P j = 0 := by omega
  have Pj1 : P (j + 1) = pre f j := by omega
  by_cases h1 : i ≤ j
  · rw [if_pos h1]
    have a1 := h.tele j i h1 (by omega)
    have a2 := h.tele i 0 (Nat.zero_le i) (by omega)
    omega
  · rw [if_neg h1]
    by_cases h2 : i ≤ n
    · rw [if_pos h2]
      have a1 := h.tele i (j + 1) (by omega) h2
      have a2 := h.tele n i h2 (Nat.le_refl n)
      omega
    · rw [if_neg h2]
      exact h.top i (by omega)

theorem Sol.unique_of_degenerate {n : Nat} {f : Nat → Int} {M : Int} {P Q : Nat → Int}
    (deg : Degenerate n f M) (hP : Sol n f M P) (hQ : Sol n f M Q) : P = Q := by
  funext i
  rcases deg with hM | ⟨j, hj, hd⟩
  · rw [hP.eq_zero_of hM i, hQ.eq_zero_of hM i]
  · rw [hP.eq_of_wide hj hd i, hQ.eq_of_wide hj hd i]

theorem Degenerate.scale {n : Nat} {f : Nat → Int} {M : Int} (deg : Degenerate n f M)
    (t : Nat) : Degenerate n (sc t f) ((t : Int) * M) := by
  rcases deg with hM | ⟨j, hj, hd⟩
  · left
    rw [hM, Int.mul_zero]
  · right
    refine ⟨j, hj, ?_⟩
    rw [pre_sc]
    have := Int.mul_le_mul_of_nonneg_left hd (Int.ofNat_zero_le t)
    rw [Int.mul_add] at this
    exact this

/-- **Degenerate laws are constant.** With one solution at scale one, the count is `1`
at every scale. -/
theorem deg_count_one {n : Nat} {f : Nat → Int} {M : Int} (deg : Degenerate n f M)
    {P₁ : Nat → Int} (h1 : Sol n f M P₁) (t : Nat) :
    CountOf (Sol n (sc t f) ((t : Int) * M)) 1 := by
  refine ⟨[sc t P₁], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
    fun P => ⟨fun hP => ?_, fun hP => ?_⟩, rfl⟩
  · rw [Sol.unique_of_degenerate (deg.scale t) hP (h1.scale t)]
    simp
  · rw [List.mem_singleton.mp hP]
    exact h1.scale t

/-! ## The non-degenerate case: many solutions -/

theorem crossing (g : Nat → Int) (K : Int) :
    ∀ n, g 0 ≤ K → K < g n → ∃ κ, κ < n ∧ g κ ≤ K ∧ K < g (κ + 1)
  | 0, h0, hn => by omega
  | n + 1, h0, hn => by
    by_cases h : K < g n
    · obtain ⟨κ, a, b, c⟩ := crossing g K n h0 h
      exact ⟨κ, by omega, b, c⟩
    · exact ⟨n, by omega, by omega, hn⟩

/-- Positive rows: prefix sums grow by at least one per row. -/
theorem pre_grow {n : Nat} {f : Nat → Int} (pos : ∀ i, i < n → 1 ≤ f i) :
    ∀ j i, i ≤ j → j ≤ n → pre f i + ((j - i : Nat) : Int) ≤ pre f j
  | 0, i, hij, _ => by
    have : i = 0 := by omega
    subst this
    simp
  | j + 1, i, hij, hjn => by
    by_cases e : i = j + 1
    · subst e
      simp
    · have a := pre_grow pos j i (by omega) (by omega)
      have b := pos j (by omega)
      have p : pre f (j + 1) = pre f j + f j := rfl
      omega

/-- Indicator of the interval `[p, q]`. -/
def ind (p q i : Nat) : Int := if p ≤ i ∧ i ≤ q then 1 else 0

theorem ind_in {p q i : Nat} (a : p ≤ i) (b : i ≤ q) : ind p q i = 1 := by
  simp [ind, a, b]

theorem ind_out {p q i : Nat} (h : i < p ∨ q < i) : ind p q i = 0 := by
  unfold ind
  rw [if_neg (by omega)]

/-- Raise `P` by one on the interval `[p, q]`. -/
def bump (p q : Nat) (P : Nat → Int) : Nat → Int := fun i => P i + ind p q i

theorem ind_cases (p q i : Nat) (hpq : p ≤ q) :
    (i + 1 < p ∧ ind p q i = 0 ∧ ind p q (i + 1) = 0) ∨
    (i + 1 = p ∧ ind p q i = 0 ∧ ind p q (i + 1) = 1) ∨
    (p ≤ i ∧ i < q ∧ ind p q i = 1 ∧ ind p q (i + 1) = 1) ∨
    (i = q ∧ ind p q i = 1 ∧ ind p q (i + 1) = 0) ∨
    (q < i ∧ ind p q i = 0 ∧ ind p q (i + 1) = 0) := by
  rcases (show i + 1 < p ∨ i + 1 = p ∨ (p ≤ i ∧ i < q) ∨ i = q ∨ q < i by omega)
    with c | c | c | c | c
  · exact Or.inl ⟨c, ind_out (by omega), ind_out (by omega)⟩
  · exact Or.inr (Or.inl ⟨c, ind_out (by omega), ind_in (by omega) (by omega)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c.1, c.2, ind_in (by omega) (by omega),
      ind_in (by omega) (by omega)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, ind_in (by omega) (by omega),
      ind_out (by omega)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, ind_out (by omega), ind_out (by omega)⟩)))

theorem bump_sol {n : Nat} {f : Nat → Int} {M : Int} {P : Nat → Int} (h : Sol n f M P)
    {p q : Nat} (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q < n)
    (L1 : ∀ i, i + 1 = p → P (i + 1) + 1 ≤ P i + f i)
    (L2 : ∀ i, i + 1 = p → P i + P (i + 1) + 1 ≤ pre f i)
    (I : ∀ i, p ≤ i → i < q → P i + P (i + 1) + 2 ≤ pre f i)
    (R1 : P q + 1 ≤ P (q + 1))
    (R2 : P q + P (q + 1) + 1 ≤ pre f q) :
    Sol n f M (bump p q P) where
  zero := by
    show P 0 + ind p q 0 = 0
    have e : ind p q 0 = 0 := ind_out (by omega)
    have z := h.zero
    omega
  top i hi := by
    show P i + ind p q i = M
    have e : ind p q i = 0 := ind_out (by omega)
    have z := h.top i hi
    omega
  up i hi := by
    show P i + ind p q i ≤ P (i + 1) + ind p q (i + 1)
    have u := h.up i hi
    rcases ind_cases p q i hpq with ⟨c, e0, e1⟩ | ⟨c, e0, e1⟩ | ⟨c1, c2, e0, e1⟩ |
      ⟨c, e0, e1⟩ | ⟨c, e0, e1⟩
    · omega
    · omega
    · omega
    · have r := R1
      rw [← c] at r
      omega
    · omega
  cap i hi := by
    show P (i + 1) + ind p q (i + 1) ≤ P i + ind p q i + f i
    have u := h.cap i hi
    rcases ind_cases p q i hpq with ⟨c, e0, e1⟩ | ⟨c, e0, e1⟩ | ⟨c1, c2, e0, e1⟩ |
      ⟨c, e0, e1⟩ | ⟨c, e0, e1⟩
    · omega
    · have := L1 i c
      omega
    · omega
    · omega
    · omega
  ballot i hi := by
    show P i + ind p q i + (P (i + 1) + ind p q (i + 1)) ≤ pre f i
    have u := h.ballot i hi
    rcases ind_cases p q i hpq with ⟨c, e0, e1⟩ | ⟨c, e0, e1⟩ | ⟨c1, c2, e0, e1⟩ |
      ⟨c, e0, e1⟩ | ⟨c, e0, e1⟩
    · omega
    · have := L2 i c
      omega
    · have := I i c1 c2
      omega
    · have r := R2
      rw [← c] at r
      omega
    · omega

theorem bump_ne {P : Nat → Int} {p q : Nat} (hpq : p ≤ q) : bump p q P ≠ P := by
  intro e
  have := congrFun e p
  simp only [bump, ind_in (Nat.le_refl p) hpq] at this
  omega

theorem bump_inj {P : Nat → Int} {p q p' q' : Nat} (hpq : p ≤ q) (hpq' : p' ≤ q')
    (e : bump p q P = bump p' q' P) : p = p' ∧ q = q' := by
  have key : ∀ i, ind p q i = ind p' q' i := by
    intro i
    have := congrFun e i
    simp only [bump] at this
    omega
  have mem : ∀ {a b i : Nat}, ind a b i = 1 → a ≤ i ∧ i ≤ b := by
    intro a b i hi
    by_cases c : a ≤ i ∧ i ≤ b
    · exact c
    · rw [ind_out (by omega)] at hi
      omega
  have h1 := mem ((key p).symm.trans (ind_in (Nat.le_refl p) hpq))
  have h2 := mem ((key p').trans (ind_in (Nat.le_refl p') hpq'))
  have h3 := mem ((key q).symm.trans (ind_in hpq (Nat.le_refl q)))
  have h4 := mem ((key q').trans (ind_in hpq' (Nat.le_refl q')))
  omega

theorem nodup_map_on {α β : Type} {g : α → β} : ∀ {l : List α}, l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) → (l.map g).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, nd, inj => by
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_, nodup_map_on tail
      (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))⟩
    intro mem
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp mem
    exact fresh ((inj b (by simp [hb]) a (by simp) eq) ▸ hb)

/-- Pairs `(p, q)` of the two explicit families. -/
def pairs (κ n s : Nat) : List (Nat × Nat) :=
  (List.range' 2 (κ - 1)).map (fun p => (p, κ)) ++
    (List.range' (κ + 1) (n - 2 - κ)).map (fun q => (s, q))

theorem mem_pairs {κ n s : Nat} {x : Nat × Nat} (hx : x ∈ pairs κ n s) :
    (2 ≤ x.1 ∧ x.1 ≤ κ ∧ x.2 = κ) ∨ (x.1 = s ∧ κ + 1 ≤ x.2 ∧ x.2 + 2 ≤ n) := by
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    have := List.mem_range'_1.mp hp
    left
    show 2 ≤ p ∧ p ≤ κ ∧ κ = κ
    omega
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    have := List.mem_range'_1.mp hq
    right
    show s = s ∧ κ + 1 ≤ q ∧ q + 2 ≤ n
    omega

theorem nodup_pairs (κ n s : Nat) : (pairs κ n s).Nodup := by
  unfold pairs
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · exact nodup_map_on List.nodup_range' (fun x _ y _ e => (Prod.mk.inj e).1)
  · exact nodup_map_on List.nodup_range' (fun x _ y _ e => (Prod.mk.inj e).2)
  · intro a ha b hb e
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    have := List.mem_range'_1.mp hq
    have := (Prod.mk.inj e).2
    omega

theorem length_pairs (κ n s : Nat) : (pairs κ n s).length = (κ - 1) + (n - 2 - κ) := by
  simp [pairs]

/-- **Many solutions in the non-degenerate case.** All `n` rows positive, `M ≥ 1`,
`2M ≤ N` and `M + f j < N` for every row: at least `n - 2` solutions at scale one. -/
theorem many_solutions {n : Nat} {f : Nat → Int} {M : Int}
    (pos : ∀ i, i < n → 1 ≤ f i) (hM : 1 ≤ M) (hhalf : 2 * M ≤ pre f n)
    (nd : ∀ j, j < n → M + f j < pre f n) {k : Nat} (hc : CountOf (Sol n f M) k) :
    n ≤ k + 2 := by
  -- the crossing row
  obtain ⟨K, hK⟩ : ∃ K : Int, K = pre f n - M := ⟨_, rfl⟩
  obtain ⟨κ, hκn, hκ1, hκ2⟩ := crossing (pre f) K n (by simp [pre]; omega) (by omega)
  have grow := pre_grow pos
  have hκpos : 1 ≤ κ := by
    have f0 := nd 0 (by omega)
    rcases Nat.eq_zero_or_pos κ with c | c
    · subst c
      have e : pre f (0 + 1) = f 0 := by simp [pre]
      omega
    · exact c
  have psucc : ∀ i, pre f (i + 1) = pre f i + f i := fun i => rfl
  -- the minimal solution
  obtain ⟨star, star_lo, star_hi, star_top⟩ : ∃ star : Nat → Int,
      (∀ i, i ≤ κ → star i = 0) ∧ (∀ i, κ < i → i ≤ n → star i = pre f i - K) ∧
      (∀ i, n ≤ i → star i = M) := by
    refine ⟨fun i => if i ≤ κ then 0 else if i < n then pre f i - K else M,
      fun i hi => by simp [hi], fun i h1 h2 => ?_, fun i hi => ?_⟩
    · simp only [if_neg (show ¬ i ≤ κ by omega)]
      by_cases h3 : i < n
      · rw [if_pos h3]
      · rw [if_neg h3, show i = n by omega]
        omega
    · simp only [if_neg (show ¬ i ≤ κ by omega), if_neg (show ¬ i < n by omega)]
  have fκ := nd κ hκn
  have Nhalf : pre f n ≤ 2 * K := by omega
  have hstar : Sol n f M star := by
    refine ⟨star_lo 0 (Nat.zero_le _), star_top, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rcases (show i + 1 ≤ κ ∨ i = κ ∨ κ < i by omega) with c | c | c
      · rw [star_lo i (by omega), star_lo (i + 1) c]; omega
      · subst c
        rw [star_lo i (Nat.le_refl _), star_hi (i + 1) (by omega) (by omega)]; omega
      · rw [star_hi i c (by omega), star_hi (i + 1) (by omega) (by omega)]
        have := pos i hi
        have := psucc i
        omega
    · rcases (show i + 1 ≤ κ ∨ i = κ ∨ κ < i by omega) with c | c | c
      · rw [star_lo i (by omega), star_lo (i + 1) c]
        have := pos i hi
        omega
      · subst c
        rw [star_lo i (Nat.le_refl _), star_hi (i + 1) (by omega) (by omega)]
        have := psucc i
        omega
      · rw [star_hi i c (by omega), star_hi (i + 1) (by omega) (by omega)]
        have := psucc i
        omega
    · rcases (show i + 1 ≤ κ ∨ i = κ ∨ κ < i by omega) with c | c | c
      · rw [star_lo i (by omega), star_lo (i + 1) c]
        have := grow i 0 (Nat.zero_le i) (by omega)
        simp [pre] at this
        omega
      · subst c
        rw [star_lo i (Nat.le_refl _), star_hi (i + 1) (by omega) (by omega)]
        have := psucc i
        omega
      · rw [star_hi i c (by omega), star_hi (i + 1) (by omega) (by omega)]
        have := grow n (i + 1) (by omega) (Nat.le_refl n)
        omega
  -- lower bounds on prefix sums
  have pre_ge : ∀ i, i ≤ n → (i : Int) ≤ pre f i := by
    intro i hi
    have := grow i 0 (Nat.zero_le i) hi
    simp [pre] at this
    omega
  -- the second family starts at κ + 1 (room in row κ) or at κ (row κ full)
  obtain ⟨s, hs1, hs2, hsroom, hsfull⟩ : ∃ s : Nat, κ ≤ s ∧ s ≤ κ + 1 ∧
      (pre f κ < K → s = κ + 1) ∧ (¬ pre f κ < K → s = κ) := by
    by_cases room : pre f κ < K
    · exact ⟨κ + 1, by omega, by omega, fun _ => rfl, fun h => absurd room h⟩
    · exact ⟨κ, by omega, by omega, fun h => absurd h room, fun _ => rfl⟩
  have famA : ∀ p, 2 ≤ p → p ≤ κ → Sol n f M (bump p κ star) := by
    intro p hp hpκ
    refine bump_sol hstar (by omega) hpκ hκn ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [star_lo (i + 1) (by omega), star_lo i (by omega)]
      have := pos i (by omega)
      omega
    · intro i hi
      rw [star_lo (i + 1) (by omega), star_lo i (by omega)]
      have := pre_ge i (by omega)
      omega
    · intro i h1 h2
      rw [star_lo (i + 1) (by omega), star_lo i (by omega)]
      have := pre_ge i (by omega)
      omega
    · rw [star_lo κ (Nat.le_refl _), star_hi (κ + 1) (by omega) (by omega)]; omega
    · rw [star_lo κ (Nat.le_refl _), star_hi (κ + 1) (by omega) (by omega)]
      have := psucc κ
      omega
  have famB : ∀ q, κ + 1 ≤ q → q + 2 ≤ n → Sol n f M (bump s q star) := by
    intro q hq1 hq2
    have inner : ∀ i, κ < i → i < q →
        star i + star (i + 1) + 2 ≤ pre f i := by
      intro i h1 h2
      rw [star_hi i h1 (by omega), star_hi (i + 1) (by omega) (by omega)]
      have := grow n (i + 1) (by omega) (Nat.le_refl n)
      omega
    have R1 : star q + 1 ≤ star (q + 1) := by
      rw [star_hi q (by omega) (by omega), star_hi (q + 1) (by omega) (by omega)]
      have := pos q (by omega)
      have := psucc q
      omega
    have R2 : star q + star (q + 1) + 1 ≤ pre f q := by
      rw [star_hi q (by omega) (by omega), star_hi (q + 1) (by omega) (by omega)]
      have := grow n (q + 1) (by omega) (Nat.le_refl n)
      omega
    by_cases room : pre f κ < K
    · have hs : s = κ + 1 := hsroom room
      rw [hs]
      refine bump_sol hstar (by omega) hq1 (by omega) ?_ ?_ (fun i h1 h2 => inner i (by omega) h2)
        R1 R2
      · intro i hi
        have : i = κ := by omega
        subst this
        rw [star_lo i (Nat.le_refl _), star_hi (i + 1) (by omega) (by omega)]
        have := psucc i
        omega
      · intro i hi
        have : i = κ := by omega
        subst this
        rw [star_lo i (Nat.le_refl _), star_hi (i + 1) (by omega) (by omega)]
        have := psucc i
        omega
    · have hs : s = κ := hsfull room
      have full : pre f κ = K := by omega
      -- row κ full forces κ ≥ 2
      have f0 := nd 0 (by omega)
      have hκ2' : 2 ≤ κ := by
        rcases (show κ = 0 ∨ κ = 1 ∨ 2 ≤ κ by omega) with c | c | c
        · subst c; simp [pre] at full; omega
        · subst c
          have : pre f 1 = f 0 := by simp [pre]
          omega
        · exact c
      rw [hs]
      refine bump_sol hstar (by omega) (by omega) (by omega) ?_ ?_ ?_ R1 R2
      · intro i hi
        rw [star_lo (i + 1) (by omega), star_lo i (by omega)]
        have := pos i (by omega)
        omega
      · intro i hi
        rw [star_lo (i + 1) (by omega), star_lo i (by omega)]
        have := pre_ge i (by omega)
        omega
      · intro i h1 h2
        rcases (show i = κ ∨ κ < i by omega) with c | c
        · subst c
          rw [star_lo i (Nat.le_refl _), star_hi (i + 1) (by omega) (by omega)]
          have := grow n (i + 1) (by omega) (Nat.le_refl n)
          omega
        · exact inner i c h2
  -- the explicit list
  let pts : List (Nat → Int) := star :: (pairs κ n s).map (fun x => bump x.1 x.2 star)
  have ordered : ∀ x ∈ pairs κ n s, 1 ≤ x.1 ∧ x.1 ≤ x.2 := by
    intro x hx
    rcases mem_pairs hx with h | h <;> omega
  have valid : ∀ P ∈ pts, Sol n f M P := by
    intro P hP
    rcases List.mem_cons.mp hP with e | hP
    · rw [e]; exact hstar
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hP
      rcases mem_pairs hx with h | h
      · rw [h.2.2]; exact famA x.1 h.1 h.2.1
      · rw [h.1]; exact famB x.2 h.2.1 h.2.2
  have nodup : pts.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, nodup_map_on (nodup_pairs κ n s) ?_⟩
    · intro mem
      obtain ⟨x, hx, e⟩ := List.mem_map.mp mem
      exact bump_ne (ordered x hx).2 e
    · intro x hx y hy e
      obtain ⟨a, b⟩ := bump_inj (ordered x hx).2 (ordered y hy).2 e
      exact Prod.ext a b
  obtain ⟨l, _, mem, len⟩ := hc
  have le := length_le_of_nodup_subset nodup (fun P hP => (mem P).mp (valid P hP))
  have lp : pts.length = 1 + ((κ - 1) + (n - 2 - κ)) := by
    simp only [pts, List.length_cons, List.length_map, length_pairs]
    omega
  omega

end LeanUniform

#print axioms LeanUniform.Sol.scale
#print axioms LeanUniform.Sol.unique_of_degenerate
#print axioms LeanUniform.deg_count_one
#print axioms LeanUniform.many_solutions
