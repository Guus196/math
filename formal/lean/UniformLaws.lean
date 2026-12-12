import UniformModel

/-!
# Finitely many laws for the prefix model

For a fixed number `n` of rows the solutions of `Sol n f M` are the lattice points
`y = Φ z` of one fixed subgroup `LL n ⊆ ℤ^(3n+4)` below `t · b(f, M)` (`count_transfer`),
so the theorem `LatticeLaws.finite_laws_int` of `overnight/lean-dickson` gives finitely
many laws for each `(n, c)` (`fixed_rows_finite_laws`). Together with the dichotomy of
`UniformModel` this gives finitely many laws for **all** numbers of positive rows at once
(`model_finite_laws`): degenerate data have the constant law `1`, and non-degenerate data
with count `c` have at most `c + 2` rows.
-/

namespace LeanUniform

open LatticeLaws (CountOf Vec IsSubgroup FeasZ finite_laws_int exists_of_count)

/-- Row values: for `i < n` the rows `3i, 3i+1, 3i+2` are `z i - z (i+1)`, `z (i+1) - z i`
and `z i + z (i+1)`; then `z 0`, `-z 0`, `z n`, `-z n`. -/
def rowv (n : Nat) (z : Nat → Int) (k : Nat) : Int :=
  if k < 3 * n then
    if k % 3 = 0 then z (k / 3) - z (k / 3 + 1)
    else if k % 3 = 1 then z (k / 3 + 1) - z (k / 3)
    else z (k / 3) + z (k / 3 + 1)
  else if k = 3 * n then z 0
  else if k = 3 * n + 1 then -z 0
  else if k = 3 * n + 2 then z n
  else -z n

/-- Right-hand sides: `0`, `f i`, `pre f i`; then `0`, `0`, `M`, `-M`. -/
def rhs (n : Nat) (f : Nat → Int) (M : Int) (k : Nat) : Int :=
  if k < 3 * n then
    if k % 3 = 0 then 0
    else if k % 3 = 1 then f (k / 3)
    else pre f (k / 3)
  else if k = 3 * n then 0
  else if k = 3 * n + 1 then 0
  else if k = 3 * n + 2 then M
  else -M

section rows
variable (n : Nat) (z : Nat → Int) (f : Nat → Int) (M : Int)

theorem rowv_0 {i : Nat} (hi : i < n) : rowv n z (3 * i) = z i - z (i + 1) := by
  have h1 : 3 * i < 3 * n := by omega
  have h2 : 3 * i % 3 = 0 := by omega
  have h3 : 3 * i / 3 = i := by omega
  simp only [rowv, if_pos h1, if_pos h2, h3]

theorem rowv_1 {i : Nat} (hi : i < n) : rowv n z (3 * i + 1) = z (i + 1) - z i := by
  have h1 : 3 * i + 1 < 3 * n := by omega
  have h2 : ¬ (3 * i + 1) % 3 = 0 := by omega
  have h2' : (3 * i + 1) % 3 = 1 := by omega
  have h3 : (3 * i + 1) / 3 = i := by omega
  simp only [rowv, if_pos h1, if_neg h2, if_pos h2', h3]

theorem rowv_2 {i : Nat} (hi : i < n) : rowv n z (3 * i + 2) = z i + z (i + 1) := by
  have h1 : 3 * i + 2 < 3 * n := by omega
  have h2 : ¬ (3 * i + 2) % 3 = 0 := by omega
  have h2' : ¬ (3 * i + 2) % 3 = 1 := by omega
  have h3 : (3 * i + 2) / 3 = i := by omega
  simp only [rowv, if_pos h1, if_neg h2, if_neg h2', h3]

theorem rowv_3 : rowv n z (3 * n) = z 0 := by
  have h1 : ¬ 3 * n < 3 * n := by omega
  simp only [rowv, if_neg h1, ↓reduceIte]

theorem rowv_4 : rowv n z (3 * n + 1) = -z 0 := by
  have h1 : ¬ 3 * n + 1 < 3 * n := by omega
  have h2 : ¬ 3 * n + 1 = 3 * n := by omega
  simp only [rowv, if_neg h1, if_neg h2, ↓reduceIte]

theorem rowv_5 : rowv n z (3 * n + 2) = z n := by
  have h1 : ¬ 3 * n + 2 < 3 * n := by omega
  have h2 : ¬ 3 * n + 2 = 3 * n := by omega
  have h3 : ¬ 3 * n + 2 = 3 * n + 1 := by omega
  simp only [rowv, if_neg h1, if_neg h2, if_neg h3, ↓reduceIte]

theorem rowv_6 : rowv n z (3 * n + 3) = -z n := by
  have h1 : ¬ 3 * n + 3 < 3 * n := by omega
  have h2 : ¬ 3 * n + 3 = 3 * n := by omega
  have h3 : ¬ 3 * n + 3 = 3 * n + 1 := by omega
  have h4 : ¬ 3 * n + 3 = 3 * n + 2 := by omega
  simp only [rowv, if_neg h1, if_neg h2, if_neg h3, if_neg h4]

theorem rhs_0 {i : Nat} (hi : i < n) : rhs n f M (3 * i) = 0 := by
  have h1 : 3 * i < 3 * n := by omega
  have h2 : 3 * i % 3 = 0 := by omega
  simp only [rhs, if_pos h1, if_pos h2]

theorem rhs_1 {i : Nat} (hi : i < n) : rhs n f M (3 * i + 1) = f i := by
  have h1 : 3 * i + 1 < 3 * n := by omega
  have h2 : ¬ (3 * i + 1) % 3 = 0 := by omega
  have h2' : (3 * i + 1) % 3 = 1 := by omega
  have h3 : (3 * i + 1) / 3 = i := by omega
  simp only [rhs, if_pos h1, if_neg h2, if_pos h2', h3]

theorem rhs_2 {i : Nat} (hi : i < n) : rhs n f M (3 * i + 2) = pre f i := by
  have h1 : 3 * i + 2 < 3 * n := by omega
  have h2 : ¬ (3 * i + 2) % 3 = 0 := by omega
  have h2' : ¬ (3 * i + 2) % 3 = 1 := by omega
  have h3 : (3 * i + 2) / 3 = i := by omega
  simp only [rhs, if_pos h1, if_neg h2, if_neg h2', h3]

theorem rhs_3 : rhs n f M (3 * n) = 0 := by
  have h1 : ¬ 3 * n < 3 * n := by omega
  simp only [rhs, if_neg h1, ↓reduceIte]

theorem rhs_4 : rhs n f M (3 * n + 1) = 0 := by
  have h1 : ¬ 3 * n + 1 < 3 * n := by omega
  have h2 : ¬ 3 * n + 1 = 3 * n := by omega
  simp only [rhs, if_neg h1, if_neg h2, ↓reduceIte]

theorem rhs_5 : rhs n f M (3 * n + 2) = M := by
  have h1 : ¬ 3 * n + 2 < 3 * n := by omega
  have h2 : ¬ 3 * n + 2 = 3 * n := by omega
  have h3 : ¬ 3 * n + 2 = 3 * n + 1 := by omega
  simp only [rhs, if_neg h1, if_neg h2, if_neg h3, ↓reduceIte]

theorem rhs_6 : rhs n f M (3 * n + 3) = -M := by
  have h1 : ¬ 3 * n + 3 < 3 * n := by omega
  have h2 : ¬ 3 * n + 3 = 3 * n := by omega
  have h3 : ¬ 3 * n + 3 = 3 * n + 1 := by omega
  have h4 : ¬ 3 * n + 3 = 3 * n + 2 := by omega
  simp only [rhs, if_neg h1, if_neg h2, if_neg h3, if_neg h4]

end rows

/-- Every row index below `3n + 4` has one of the seven shapes. -/
theorem row_shape {n k : Nat} (hk : k < 3 * n + 4) :
    (∃ i, i < n ∧ (k = 3 * i ∨ k = 3 * i + 1 ∨ k = 3 * i + 2)) ∨
      k = 3 * n ∨ k = 3 * n + 1 ∨ k = 3 * n + 2 ∨ k = 3 * n + 3 := by
  by_cases h : k < 3 * n
  · exact Or.inl ⟨k / 3, by omega, by omega⟩
  · right
    omega

/-- Row values only see `z 0, …, z n`. -/
theorem rowv_congr {n : Nat} {z z' : Nat → Int} (h : ∀ i, i ≤ n → z i = z' i) {k : Nat}
    (hk : k < 3 * n + 4) : rowv n z k = rowv n z' k := by
  rcases row_shape hk with ⟨i, hi, e | e | e⟩ | e | e | e | e <;> subst e
  · rw [rowv_0 n z hi, rowv_0 n z' hi, h i (by omega), h (i + 1) (by omega)]
  · rw [rowv_1 n z hi, rowv_1 n z' hi, h i (by omega), h (i + 1) (by omega)]
  · rw [rowv_2 n z hi, rowv_2 n z' hi, h i (by omega), h (i + 1) (by omega)]
  · rw [rowv_3, rowv_3, h 0 (by omega)]
  · rw [rowv_4, rowv_4, h 0 (by omega)]
  · rw [rowv_5, rowv_5, h n (by omega)]
  · rw [rowv_6, rowv_6, h n (by omega)]

theorem rowv_add {n : Nat} (z z' : Nat → Int) {k : Nat} (hk : k < 3 * n + 4) :
    rowv n (fun i => z i + z' i) k = rowv n z k + rowv n z' k := by
  rcases row_shape hk with ⟨i, hi, e | e | e⟩ | e | e | e | e <;> subst e
  · simp only [rowv_0 n _ hi] <;> omega
  · simp only [rowv_1 n _ hi] <;> omega
  · simp only [rowv_2 n _ hi] <;> omega
  · simp only [rowv_3] <;> omega
  · simp only [rowv_4] <;> omega
  · simp only [rowv_5] <;> omega
  · simp only [rowv_6] <;> omega

theorem rowv_neg {n : Nat} (z : Nat → Int) {k : Nat} (hk : k < 3 * n + 4) :
    rowv n (fun i => -z i) k = -rowv n z k := by
  rcases row_shape hk with ⟨i, hi, e | e | e⟩ | e | e | e | e <;> subst e
  · simp only [rowv_0 n _ hi] <;> omega
  · simp only [rowv_1 n _ hi] <;> omega
  · simp only [rowv_2 n _ hi] <;> omega
  · simp only [rowv_3] <;> omega
  · simp only [rowv_4] <;> omega
  · simp only [rowv_5] <;> omega
  · simp only [rowv_6] <;> omega

theorem rowv_zero {n : Nat} {k : Nat} (hk : k < 3 * n + 4) :
    rowv n (fun _ => 0) k = 0 := by
  rcases row_shape hk with ⟨i, hi, e | e | e⟩ | e | e | e | e <;> subst e
  · simp only [rowv_0 n _ hi] <;> omega
  · simp only [rowv_1 n _ hi] <;> omega
  · simp only [rowv_2 n _ hi] <;> omega
  · simp only [rowv_3] <;> omega
  · simp only [rowv_4] <;> omega
  · simp only [rowv_5] <;> omega
  · simp only [rowv_6] <;> omega

/-- The fixed subgroup of attainable row vectors. -/
def LL (n : Nat) (y : Vec (3 * n + 4)) : Prop :=
  ∃ z : Nat → Int, ∀ k : Fin (3 * n + 4), y k = rowv n z k.val

theorem LL_subgroup (n : Nat) : IsSubgroup (LL n) where
  zero := ⟨fun _ => 0, fun k => by
    show (0 : Int) = rowv n (fun _ => 0) k.val
    rw [rowv_zero k.isLt]⟩
  add := by
    intro x y hx hy
    obtain ⟨z, hz⟩ := hx
    obtain ⟨z', hz'⟩ := hy
    refine ⟨fun i => z i + z' i, fun k => ?_⟩
    show x k + y k = rowv n (fun i => z i + z' i) k.val
    rw [rowv_add z z' k.isLt, ← hz k, ← hz' k]
  neg := by
    intro x hx
    obtain ⟨z, hz⟩ := hx
    refine ⟨fun i => -z i, fun k => ?_⟩
    show -x k = rowv n (fun i => -z i) k.val
    rw [rowv_neg z k.isLt, ← hz k]

def bvec (n : Nat) (f : Nat → Int) (M : Int) : Fin (3 * n + 4) → Int := fun k => rhs n f M k.val

/-- Feasibility of the row vector of `z` is exactly the model at scale `t` on `z 0, …, z n`. -/
theorem rows_feasible_iff {n : Nat} {f : Nat → Int} {M : Int} {t : Nat} (z : Nat → Int) :
    (∀ k : Fin (3 * n + 4), rowv n z k.val ≤ (t : Int) * bvec n f M k) ↔
      (z 0 = 0 ∧ z n = (t : Int) * M ∧ ∀ i, i < n → z i ≤ z (i + 1) ∧
        z (i + 1) ≤ z i + (t : Int) * f i ∧ z i + z (i + 1) ≤ (t : Int) * pre f i) := by
  constructor
  · intro h
    have g : ∀ k (hk : k < 3 * n + 4), rowv n z k ≤ (t : Int) * rhs n f M k :=
      fun k hk => h ⟨k, hk⟩
    have a3 := g (3 * n) (by omega)
    have a4 := g (3 * n + 1) (by omega)
    have a5 := g (3 * n + 2) (by omega)
    have a6 := g (3 * n + 3) (by omega)
    rw [rowv_3, rhs_3] at a3
    rw [rowv_4, rhs_4] at a4
    rw [rowv_5, rhs_5] at a5
    rw [rowv_6, rhs_6] at a6
    rw [Int.mul_zero] at a3 a4
    rw [Int.mul_neg] at a6
    refine ⟨by omega, by omega, fun i hi => ?_⟩
    have b0 := g (3 * i) (by omega)
    have b1 := g (3 * i + 1) (by omega)
    have b2 := g (3 * i + 2) (by omega)
    rw [rowv_0 n z hi, rhs_0 n f M hi, Int.mul_zero] at b0
    rw [rowv_1 n z hi, rhs_1 n f M hi] at b1
    rw [rowv_2 n z hi, rhs_2 n f M hi] at b2
    refine ⟨by omega, by omega, b2⟩
  · rintro ⟨h0, hn, hrows⟩ ⟨k, hk⟩
    show rowv n z k ≤ (t : Int) * rhs n f M k
    rcases row_shape hk with ⟨i, hi, e | e | e⟩ | e | e | e | e <;> subst e
    · rw [rowv_0 n z hi, rhs_0 n f M hi, Int.mul_zero]
      have := (hrows i hi).1
      omega
    · rw [rowv_1 n z hi, rhs_1 n f M hi]
      have := (hrows i hi).2.1
      omega
    · rw [rowv_2 n z hi, rhs_2 n f M hi]
      exact (hrows i hi).2.2
    · rw [rowv_3, rhs_3]
      omega
    · rw [rowv_4, rhs_4]
      omega
    · rw [rowv_5, rhs_5]
      omega
    · rw [rowv_6, rhs_6, Int.mul_neg]
      omega

theorem sol_iff_rows {n : Nat} {f : Nat → Int} {M : Int} {t : Nat} (P : Nat → Int) :
    Sol n (sc t f) ((t : Int) * M) P ↔
      ((P 0 = 0 ∧ P n = (t : Int) * M ∧ ∀ i, i < n → P i ≤ P (i + 1) ∧
        P (i + 1) ≤ P i + (t : Int) * f i ∧ P i + P (i + 1) ≤ (t : Int) * pre f i) ∧
        ∀ i, n ≤ i → P i = (t : Int) * M) := by
  constructor
  · intro h
    refine ⟨⟨h.zero, h.top n (Nat.le_refl n), fun i hi => ⟨h.up i hi, ?_, ?_⟩⟩, h.top⟩
    · exact h.cap i hi
    · have := h.ballot i hi
      rw [pre_sc] at this
      exact this
  · rintro ⟨⟨h0, _, hrows⟩, htop⟩
    refine ⟨h0, htop, fun i hi => (hrows i hi).1, fun i hi => (hrows i hi).2.1,
      fun i hi => ?_⟩
    rw [pre_sc]
    exact (hrows i hi).2.2

/-- Encoding of a solution as a feasible row vector, and decoding. -/
def enc (n : Nat) (P : Nat → Int) : Vec (3 * n + 4) := fun k => rowv n P k.val

open Classical in
noncomputable def dec (n : Nat) (N : Int) (y : Vec (3 * n + 4)) : Nat → Int :=
  if h : LL n y then fun i => if i ≤ n then Classical.choose h i else N else fun _ => 0

theorem dec_spec {n : Nat} {N : Int} {y : Vec (3 * n + 4)} (h : LL n y) :
    (∀ i, i ≤ n → dec n N y i = Classical.choose h i) ∧ (∀ i, n < i → dec n N y i = N) ∧
      ∀ k : Fin (3 * n + 4), y k = rowv n (Classical.choose h) k.val := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, Classical.choose_spec h⟩
  · simp only [dec, dif_pos h, if_pos hi]
  · simp only [dec, dif_pos h, if_neg (show ¬ i ≤ n by omega)]

/-- Two vectors with the same rows agree on `0, …, n`. -/
theorem eq_of_rows {n : Nat} {z z' : Nat → Int}
    (h : ∀ k, k < 3 * n + 4 → rowv n z k = rowv n z' k) : ∀ i, i ≤ n → z i = z' i
  | 0, _ => by
    have := h (3 * n) (by omega)
    rw [rowv_3, rowv_3] at this
    exact this
  | i + 1, hi => by
    have ih := eq_of_rows h i (by omega)
    have := h (3 * i + 1) (by omega)
    rw [rowv_1 n z (i := i) (by omega), rowv_1 n z' (i := i) (by omega)] at this
    omega

/-- **Transfer of counts.** At every scale, the model and the lattice slack vectors of the
fixed subgroup `LL n` have the same count. -/
theorem count_transfer (n : Nat) (f : Nat → Int) (M : Int) (t k : Nat) :
    CountOf (Sol n (sc t f) ((t : Int) * M)) k ↔
      CountOf (FeasZ (LL n) (bvec n f M) t) k := by
  have encF : ∀ P, Sol n (sc t f) ((t : Int) * M) P → FeasZ (LL n) (bvec n f M) t (enc n P) := by
    intro P hP
    obtain ⟨rows, _⟩ := (sol_iff_rows (n := n) (f := f) (M := M) (t := t) P).mp hP
    exact ⟨⟨P, fun k => rfl⟩,
      (rows_feasible_iff (n := n) (f := f) (M := M) (t := t) P).mpr rows⟩
  have decS : ∀ y, FeasZ (LL n) (bvec n f M) t y → Sol n (sc t f) ((t : Int) * M)
      (dec n ((t : Int) * M) y) := by
    intro y hy
    obtain ⟨hL, hle⟩ := hy
    obtain ⟨lo, up, hrow⟩ := dec_spec (N := (t : Int) * M) hL
    have feas : ∀ k : Fin (3 * n + 4), rowv n (Classical.choose hL) k.val ≤
        (t : Int) * bvec n f M k := fun k => by
      rw [← hrow k]
      exact hle k
    obtain ⟨h0, hn, hrows⟩ :=
      (rows_feasible_iff (n := n) (f := f) (M := M) (t := t) _).mp feas
    refine (sol_iff_rows (n := n) (f := f) (M := M) (t := t) _).mpr
      ⟨⟨?_, ?_, fun i hi => ?_⟩, fun i hi => ?_⟩
    · rw [lo 0 (Nat.zero_le n), h0]
    · rw [lo n (Nat.le_refl n), hn]
    · rw [lo i (by omega), lo (i + 1) (by omega)]
      exact hrows i hi
    · rcases Nat.lt_or_ge n i with c | c
      · exact up i c
      · have e : i = n := by omega
        rw [e, lo n (Nat.le_refl n), hn]
  have decEnc : ∀ P, Sol n (sc t f) ((t : Int) * M) P →
      dec n ((t : Int) * M) (enc n P) = P := by
    intro P hP
    have hL : LL n (enc n P) := ⟨P, fun k => rfl⟩
    obtain ⟨lo, up, hrow⟩ := dec_spec (N := (t : Int) * M) hL
    have same := eq_of_rows (n := n) (z := Classical.choose hL) (z' := P)
      (fun k hk => (hrow ⟨k, hk⟩).symm)
    funext i
    rcases Nat.lt_or_ge n i with c | c
    · rw [up i c, hP.top i (by omega)]
    · rw [lo i c, same i c]
  have encDec : ∀ y, FeasZ (LL n) (bvec n f M) t y → enc n (dec n ((t : Int) * M) y) = y := by
    intro y hy
    obtain ⟨hL, _⟩ := hy
    obtain ⟨lo, _, hrow⟩ := dec_spec (N := (t : Int) * M) hL
    funext k
    show rowv n (dec n ((t : Int) * M) y) k.val = y k
    rw [hrow k]
    exact rowv_congr lo k.isLt
  constructor
  · exact LatticeLaws.CountOf.bij (enc n) (dec n ((t : Int) * M)) encF decS decEnc encDec
  · exact LatticeLaws.CountOf.bij (dec n ((t : Int) * M)) (enc n) decS encF encDec decEnc

theorem sc_one (g : Nat → Int) : sc 1 g = g := by
  funext i
  show ((1 : Nat) : Int) * g i = g i
  omega

/-- **Fixed number of rows.** For every `n` and `c ≥ 1` there is a finite list of laws
containing `t ↦ #Sol n (t f) (t M)` for all data with count `c` at scale one. -/
theorem fixed_rows_finite_laws (n c : Nat) (hc : 0 < c) :
    ∃ laws : List (Nat → Nat), ∀ (f : Nat → Int) (M : Int), CountOf (Sol n f M) c →
      ∃ F ∈ laws, ∀ t, CountOf (Sol n (sc t f) ((t : Int) * M)) (F t) := by
  obtain ⟨laws, hl⟩ := finite_laws_int (LL_subgroup n) c hc
  refine ⟨laws, fun f M h1 => ?_⟩
  have h1' : CountOf (Sol n (sc 1 f) (((1 : Nat) : Int) * M)) c := by
    rw [sc_one]
    have e : (((1 : Nat) : Int) * M) = M := by omega
    rw [e]
    exact h1
  obtain ⟨F, hF, law⟩ := hl (bvec n f M) ((count_transfer n f M 1 c).mp h1')
  exact ⟨F, hF, fun t => (count_transfer n f M t (F t)).mpr (law t)⟩

/-- **All numbers of positive rows at once.** For every `c ≥ 1` there is one finite list of
laws containing `t ↦ #Sol n (t f) (t M)` for every `n`, all positive widths `f` and every
`M` with count `c` at scale one. -/
theorem model_finite_laws (c : Nat) (hc : 0 < c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (f : Nat → Int) (M : Int),
      (∀ i, i < n → 1 ≤ f i) → CountOf (Sol n f M) c →
        ∃ F ∈ laws, ∀ t, CountOf (Sol n (sc t f) ((t : Int) * M)) (F t) := by
  have each := fun n : Nat => fixed_rows_finite_laws n c hc
  obtain ⟨G, hG⟩ := Classical.axiomOfChoice each
  refine ⟨(fun _ => 1) :: (List.range (c + 3)).flatMap G, fun n f M pos h1 => ?_⟩
  obtain ⟨P₁, hP₁⟩ := exists_of_count h1 hc
  by_cases deg : Degenerate n f M
  · exact ⟨fun _ => 1, List.mem_cons_self, fun t => deg_count_one deg hP₁ t⟩
  · have hM : M ≠ 0 := fun e => deg (Or.inl e)
    have nd : ∀ j, j < n → M + f j < pre f n := by
      intro j hj
      apply Classical.byContradiction
      intro hn
      exact deg (Or.inr ⟨j, hj, by omega⟩)
    obtain ⟨M0, M2⟩ := hP₁.top_le
    have le := many_solutions pos (by omega) M2 nd h1
    obtain ⟨F, hF, law⟩ := hG n f M h1
    refine ⟨F, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨n, ?_, hF⟩), law⟩
    exact List.mem_range.mpr (by omega)

end LeanUniform

#print axioms LeanUniform.count_transfer
#print axioms LeanUniform.fixed_rows_finite_laws
#print axioms LeanUniform.model_finite_laws
