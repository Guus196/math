import AnyContent

/-!
# Window reduction of LR arrays with arbitrary content (day 12, `arrays`)

For a skew shape `S` (`TwoLetter.Good`) and an arbitrary content list `μ`, the pilot's
`AnyContent.Valid S μ v` describes LR tableaux by their letter-count arrays
`v (i, k)` = number of letters `k + 1` in row `i` (`AnyContent.vec_bijection`).

`cap S i k` is the right end of the cells of row `i` that lie under fewer than `k`
cells of the skew shape (depth `< k`). Column strictness forces every letter `≤ k`
(index `< k`) of row `i` into those cells (`prefix_le_cap`). The number of cells of
depth `l` is the *depth profile* `ρ_l = Σ_i (cap S i (l+1) - cap S i l)`; it is the
conjugate of the column heights.

**Window hypothesis** (`Window S μ j`): `μ_l = ρ_l` for every letter index `l` outside
the window `{j, j+1}`. Then every letter outside the window is forced
(`forced_value`), and the arrays are in bijection with the two-letter arrays of the
band shape `cap(·, j+2) / cap(·, j)` with content `(μ_j, μ_{j+1})`
(`window_bijection`; counting form `window_count` in `ArraysBridge`). No hypothesis on the
number of rows, on the length of `μ` beyond `S.rows ≤ μ.length`, or on the size of the
entries.
-/

namespace ArraysWindow

open GeneralLR (Skew out_eq_zero)
open TwoLetter (Good wd rsum)
open AnyContent (Valid)

/-! ## Sums -/

theorem rs_congr {f g : Nat → Int} : ∀ m, (∀ x, x < m → f x = g x) → rsum f m = rsum g m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [rsum]
    rw [rs_congr m (fun x hx => h x (by omega)), h m (by omega)]

theorem rs_le {f g : Nat → Int} : ∀ m, (∀ x, x < m → f x ≤ g x) → rsum f m ≤ rsum g m
  | 0, _ => Int.le_refl 0
  | m + 1, h => by
    simp only [rsum]
    have := rs_le m (fun x hx => h x (by omega))
    have := h m (by omega)
    omega

theorem rs_eq_of_le {f g : Nat → Int} : ∀ m, (∀ x, x < m → f x ≤ g x) →
    rsum f m = rsum g m → ∀ x, x < m → f x = g x
  | 0, _, _, x, hx => absurd hx (Nat.not_lt_zero x)
  | m + 1, h, e, x, hx => by
    simp only [rsum] at e
    have hle := rs_le m (fun y hy => h y (by omega))
    have hm := h m (by omega)
    have em : f m = g m := by omega
    have er : rsum f m = rsum g m := by omega
    by_cases hxm : x < m
    · exact rs_eq_of_le m (fun y hy => h y (by omega)) er x hxm
    · have : x = m := by omega
      subst this
      exact em

theorem rs_zero_of {f : Nat → Int} : ∀ m, (∀ x, x < m → f x = 0) → rsum f m = 0
  | 0, _ => rfl
  | m + 1, h => by
    simp only [rsum]
    rw [rs_zero_of m (fun x hx => h x (by omega)), h m (by omega)]
    rfl

theorem rs_add' (f g : Nat → Int) : ∀ m, rsum (fun x => f x + g x) m = rsum f m + rsum g m
  | 0 => rfl
  | m + 1 => by
    simp only [rsum]
    rw [rs_add' f g m]
    omega

theorem rs_sub' (f g : Nat → Int) : ∀ m, rsum (fun x => f x - g x) m = rsum f m - rsum g m
  | 0 => rfl
  | m + 1 => by
    simp only [rsum]
    rw [rs_sub' f g m]
    omega

theorem rs_tele (g : Nat → Int) : ∀ m, rsum (fun x => g (x + 1) - g x) m = g m - g 0
  | 0 => by simp [rsum]
  | m + 1 => by
    simp only [rsum]
    rw [rs_tele g m]
    omega

theorem rs_shift (f : Nat → Int) : ∀ m, rsum f (m + 1) = f 0 + rsum (fun x => f (x + 1)) m
  | 0 => by simp [rsum]
  | m + 1 => by
    rw [rsum, rs_shift f m, rsum]
    omega

theorem rs_swap (v : Nat × Nat → Int) (m : Nat) : ∀ k,
    rsum (fun i => rsum (fun l => v (i, l)) k) m = rsum (fun l => rsum (fun i => v (i, l)) m) k
  | 0 => rs_zero_of m (fun _ _ => rfl)
  | k + 1 => by
    simp only [rsum]
    rw [rs_add' (fun i => rsum (fun l => v (i, l)) k) (fun i => v (i, k)) m, rs_swap v m k]

theorem rs_mono {f : Nat → Int} (h : ∀ x, 0 ≤ f x) : ∀ {a b : Nat}, a ≤ b → rsum f a ≤ rsum f b
  | a, 0, hab => by
    have : a = 0 := by omega
    subst this
    exact Int.le_refl _
  | a, b + 1, hab => by
    by_cases e : a = b + 1
    · subst e
      exact Int.le_refl _
    · have := rs_mono h (show a ≤ b by omega)
      have := h b
      simp only [rsum]
      omega

/-! ## Basic facts on good shapes -/

theorem inn_anti_le {S : Skew} (hS : Good S) : ∀ {i i' : Nat}, i ≤ i' → S.inn i' ≤ S.inn i
  | i, 0, h => by
    have : i = 0 := by omega
    subst this
    exact Nat.le_refl _
  | i, i' + 1, h => by
    by_cases e : i = i' + 1
    · subst e
      exact Nat.le_refl _
    · exact Nat.le_trans (hS.inn_anti i') (inn_anti_le hS (by omega))

theorem out_anti_le {S : Skew} (hS : Good S) : ∀ {i i' : Nat}, i ≤ i' → S.out i' ≤ S.out i
  | i, 0, h => by
    have : i = 0 := by omega
    subst this
    exact Nat.le_refl _
  | i, i' + 1, h => by
    by_cases e : i = i' + 1
    · subst e
      exact Nat.le_refl _
    · exact Nat.le_trans (hS.out_anti i') (out_anti_le hS (by omega))

theorem out_beyond {S : Skew} {i : Nat} (h : S.rows ≤ i) : S.out i = 0 := out_eq_zero h

theorem inn_beyond {S : Skew} (hS : Good S) {i : Nat} (h : S.rows ≤ i) : S.inn i = 0 := by
  have := hS.inn_le i
  rw [out_beyond h] at this
  omega

theorem wd_eq {S : Skew} (hS : Good S) (i : Nat) : wd S i = (S.out i : Int) - S.inn i := by
  have := hS.inn_le i
  simp only [wd, Skew.width]
  omega

/-! ## The depth cut `cap` -/

/-- Right end of the cells of row `i` at depth `< k` (under fewer than `k` cells). -/
def cap (S : Skew) (i k : Nat) : Nat :=
  if k ≤ i then min (S.out i) (S.inn (i - k)) else S.out i

theorem cap_of_lt {S : Skew} {i k : Nat} (h : i < k) : cap S i k = S.out i := by
  simp only [cap, if_neg (show ¬ k ≤ i by omega)]

theorem cap_of_le {S : Skew} {i k : Nat} (h : k ≤ i) : cap S i k = min (S.out i) (S.inn (i - k)) := by
  simp only [cap, if_pos h]

theorem cap_zero {S : Skew} (hS : Good S) (i : Nat) : cap S i 0 = S.inn i := by
  rw [cap_of_le (Nat.zero_le i), Nat.sub_zero]
  have := hS.inn_le i
  omega

theorem inn_le_cap {S : Skew} (hS : Good S) (i k : Nat) : S.inn i ≤ cap S i k := by
  have h1 := hS.inn_le i
  by_cases h : k ≤ i
  · rw [cap_of_le h]
    have := inn_anti_le hS (show i - k ≤ i by omega)
    omega
  · rw [cap_of_lt (by omega)]
    exact h1

theorem cap_le_out (S : Skew) (i k : Nat) : cap S i k ≤ S.out i := by
  by_cases h : k ≤ i
  · rw [cap_of_le h]
    omega
  · rw [cap_of_lt (by omega)]
    exact Nat.le_refl _

theorem cap_succ {S : Skew} (hS : Good S) (i k : Nat) : cap S i k ≤ cap S i (k + 1) := by
  by_cases h : k + 1 ≤ i
  · rw [cap_of_le h, cap_of_le (show k ≤ i by omega)]
    have := inn_anti_le hS (show i - (k + 1) ≤ i - k by omega)
    omega
  · rw [cap_of_lt (show i < k + 1 by omega)]
    exact cap_le_out S i k

theorem cap_mono {S : Skew} (hS : Good S) (i : Nat) : ∀ {k k' : Nat}, k ≤ k' → cap S i k ≤ cap S i k'
  | k, 0, h => by
    have : k = 0 := by omega
    subst this
    exact Nat.le_refl _
  | k, k' + 1, h => by
    by_cases e : k = k' + 1
    · subst e
      exact Nat.le_refl _
    · exact Nat.le_trans (cap_mono hS i (by omega)) (cap_succ hS i k')

theorem cap_beyond {S : Skew} {i : Nat} (h : S.rows ≤ i) (k : Nat) : cap S i k = 0 := by
  have := cap_le_out S i k
  rw [out_beyond h] at this
  omega

/-- Moving one row down and one depth up. -/
theorem cap_diag {S : Skew} (hS : Good S) (i k : Nat) : cap S (i + 1) (k + 1) ≤ cap S i k := by
  have ho := hS.out_anti i
  by_cases h : k ≤ i
  · rw [cap_of_le (show k + 1 ≤ i + 1 by omega), cap_of_le h,
      show i + 1 - (k + 1) = i - k by omega]
    omega
  · rw [cap_of_lt (show i + 1 < k + 1 by omega), cap_of_lt (show i < k by omega)]
    exact ho

/-- Moving one row down at the same depth. -/
theorem cap_down {S : Skew} (hS : Good S) (i k : Nat) : cap S (i + 1) k ≤ cap S i k := by
  have ho := hS.out_anti i
  by_cases h : k ≤ i
  · rw [cap_of_le (show k ≤ i + 1 by omega), cap_of_le h]
    have := inn_anti_le hS (show i - k ≤ i + 1 - k by omega)
    omega
  · by_cases h' : k = i + 1
    · subst h'
      rw [cap_of_le (Nat.le_refl _), cap_of_lt (show i < i + 1 by omega)]
      omega
    · rw [cap_of_lt (show i + 1 < k by omega), cap_of_lt (show i < k by omega)]
      exact ho

/-- The row below is cut by the row above. -/
theorem cap_below {S : Skew} (hS : Good S) (i k : Nat) :
    min (S.out (i + 1)) (cap S i k) ≤ cap S (i + 1) (k + 1) := by
  have ho := hS.out_anti i
  by_cases h : k ≤ i
  · rw [cap_of_le (show k + 1 ≤ i + 1 by omega), cap_of_le h,
      show i + 1 - (k + 1) = i - k by omega]
    omega
  · rw [cap_of_lt (show i + 1 < k + 1 by omega), cap_of_lt (show i < k by omega)]
    omega

/-- Depth counts decrease along diagonals. -/
theorem cap_diff {S : Skew} (hS : Good S) (i k : Nat) :
    (cap S (i + 1) (k + 2) : Int) - cap S (i + 1) (k + 1) ≤ (cap S i (k + 1) : Int) - cap S i k := by
  have ho := hS.out_anti i
  by_cases h : k + 1 ≤ i
  · rw [cap_of_le (show k + 2 ≤ i + 1 by omega), cap_of_le (show k + 1 ≤ i + 1 by omega),
      cap_of_le h, cap_of_le (show k ≤ i by omega),
      show i + 1 - (k + 2) = i - (k + 1) by omega, show i + 1 - (k + 1) = i - k by omega]
    have := inn_anti_le hS (show i - (k + 1) ≤ i - k by omega)
    omega
  · by_cases h' : k = i
    · subst h'
      rw [cap_of_lt (show k + 1 < k + 2 by omega), cap_of_le (Nat.le_refl _),
        cap_of_lt (show k < k + 1 by omega), cap_of_le (Nat.le_refl _), Nat.sub_self, Nat.sub_self]
      omega
    · rw [cap_of_lt (show i + 1 < k + 2 by omega), cap_of_lt (show i + 1 < k + 1 by omega),
        cap_of_lt (show i < k + 1 by omega), cap_of_lt (show i < k by omega)]
      omega

/-- A cell of depth `k + 1` lies under a cell of depth `k`, and not beyond the row. -/
theorem cap_min {S : Skew} (hS : Good S) (i k : Nat) :
    min (cap S i k) (cap S (i + 1) (k + 2)) ≤ cap S (i + 1) (k + 1) := by
  have ho := hS.out_anti i
  have h2 := cap_le_out S (i + 1) (k + 2)
  by_cases h : k ≤ i
  · rw [cap_of_le (show k + 1 ≤ i + 1 by omega), cap_of_le h,
      show i + 1 - (k + 1) = i - k by omega]
    omega
  · rw [cap_of_lt (show i + 1 < k + 1 by omega), cap_of_lt (show i < k by omega)]
    omega

/-- Cells of depth `k + 2` in row `m + 2` lie under the second letter of the band
`[cap(·,k), cap(·,k+2))` in row `m + 1`. -/
theorem cap_tail {S : Skew} (hS : Good S) (m k : Nat) :
    (cap S (m + 2) (k + 3) : Int) - cap S (m + 2) (k + 2) ≤ 0 ∨
    (cap S (m + 2) (k + 3) : Int) - cap S (m + 2) (k + 2) ≤
      (cap S (m + 1) (k + 2) : Int) - cap S m k := by
  have ho1 : S.out (m + 1) ≤ S.out m := hS.out_anti m
  have ho2 : S.out (m + 2) ≤ S.out (m + 1) := hS.out_anti (m + 1)
  by_cases h : k + 1 ≤ m
  · rw [cap_of_le (show k + 3 ≤ m + 2 by omega), cap_of_le (show k + 2 ≤ m + 2 by omega),
      cap_of_le (show k + 2 ≤ m + 1 by omega), cap_of_le (show k ≤ m by omega),
      show m + 2 - (k + 3) = m - (k + 1) by omega, show m + 2 - (k + 2) = m - k by omega,
      show m + 1 - (k + 2) = m - (k + 1) by omega]
    have := inn_anti_le hS (show m - (k + 1) ≤ m - k by omega)
    omega
  · by_cases h' : k = m
    · subst h'
      rw [cap_of_lt (show k + 2 < k + 3 by omega), cap_of_le (show k + 2 ≤ k + 2 by omega),
        cap_of_lt (show k + 1 < k + 2 by omega), cap_of_le (Nat.le_refl k), Nat.sub_self,
        Nat.sub_self]
      omega
    · rw [cap_of_lt (show m + 2 < k + 3 by omega), cap_of_lt (show m + 2 < k + 2 by omega)]
      omega

/-! ## Prefix sums of a valid array -/

/-- Number of letters with index `< k` in row `i`. -/
def pre (v : Nat × Nat → Int) (i k : Nat) : Int := rsum (fun l => v (i, l)) k

theorem pre_succ (v : Nat × Nat → Int) (i k : Nat) : pre v i (k + 1) = pre v i k + v (i, k) := rfl

theorem pre_zero (v : Nat × Nat → Int) (i : Nat) : pre v i 0 = 0 := rfl

theorem rsum_two (f : Nat → Int) : rsum f 2 = f 0 + f 1 := by
  show rsum f 0 + f 0 + f 1 = f 0 + f 1
  simp [rsum]

theorem pre_le_width {S : Skew} {μ : List Nat} {v : Nat × Nat → Int} (hv : Valid S μ v) (i : Nat)
    {k : Nat} (hk : k ≤ μ.length) : pre v i k ≤ wd S i := by
  rw [← hv.rowsum i]
  exact rs_mono (fun l => hv.nonneg i l) hk

theorem pre_beyond {S : Skew} {μ : List Nat} {v : Nat × Nat → Int} (hv : Valid S μ v) {i : Nat}
    (hi : S.rows ≤ i) (k : Nat) : pre v i k = 0 :=
  rs_zero_of k (fun l _ => hv.beyond i l (Or.inl hi))

/-- **Column strictness.** The letters with index `< k` of row `i` lie in cells of depth
`< k`. -/
theorem prefix_le_cap {S : Skew} (hS : Good S) {μ : List Nat} {v : Nat × Nat → Int}
    (hv : Valid S μ v) : ∀ k, k ≤ μ.length → ∀ i, pre v i k ≤ (cap S i k : Int) - S.inn i
  | 0, _, i => by
    rw [cap_zero hS, pre_zero]
    omega
  | k + 1, hk, i => by
    by_cases hi : S.rows ≤ i
    · rw [pre_beyond hv hi, cap_beyond hi, inn_beyond hS hi]
      omega
    · have hw := pre_le_width hv i hk
      rw [wd_eq hS] at hw
      by_cases hik : i < k + 1
      · rw [cap_of_lt hik]
        omega
      · obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + 1 := ⟨i - 1, by omega⟩
        have hc := hv.col i0 k (by omega) (by omega)
        have ih := prefix_le_cap hS hv k (by omega) i0
        have hb := cap_below hS i0 k
        change (S.inn (i0 + 1) : Int) + pre v (i0 + 1) (k + 1) ≤ S.inn i0 + pre v i0 k at hc
        omega

/-! ## The depth profile and the window hypothesis -/

/-- The number of cells of depth exactly `l`. -/
def depthCount (S : Skew) (l : Nat) : Int :=
  rsum (fun i => (cap S i (l + 1) : Int) - cap S i l) S.rows

/-- **Window hypothesis.** The content agrees with the depth profile at every letter index
outside the window `{j, j + 1}`. -/
def Window (S : Skew) (μ : List Nat) (j : Nat) : Prop :=
  ∀ l, l < μ.length → l ≠ j → l ≠ j + 1 → (μ.getD l 0 : Int) = depthCount S l

theorem total_pre {S : Skew} {μ : List Nat} {v : Nat × Nat → Int} (hv : Valid S μ v) (k : Nat) :
    rsum (fun i => pre v i k) S.rows = rsum (fun l => (μ.getD l 0 : Int)) k := by
  unfold pre
  rw [rs_swap v S.rows k]
  exact rs_congr k (fun l _ => hv.content l)

theorem total_cap {S : Skew} (hS : Good S) (k : Nat) :
    rsum (fun i => (cap S i k : Int) - S.inn i) S.rows = rsum (fun l => depthCount S l) k := by
  have e : ∀ i, (cap S i k : Int) - S.inn i =
      rsum (fun l => (cap S i (l + 1) : Int) - cap S i l) k := by
    intro i
    rw [rs_tele (fun l => (cap S i l : Int)) k, cap_zero hS]
  rw [rs_congr S.rows (fun i _ => e i)]
  exact rs_swap (fun p => (cap S p.1 (p.2 + 1) : Int) - cap S p.1 p.2) S.rows k

/-- Away from the window, the number of letters with index `< k` equals the number of
cells of depth `< k`. -/
theorem prefix_total {S : Skew} (hS : Good S) {μ : List Nat} {j : Nat} (hK : S.rows ≤ μ.length)
    (hj : j + 2 ≤ μ.length) (hW : Window S μ j) {v : Nat × Nat → Int} (hv : Valid S μ v) :
    ∀ k, k ≤ μ.length → (k ≤ j ∨ j + 2 ≤ k) →
      rsum (fun l => (μ.getD l 0 : Int)) k = rsum (fun l => depthCount S l) k := by
  have step : ∀ l, l < μ.length → l ≠ j → l ≠ j + 1 →
      rsum (fun l => (μ.getD l 0 : Int)) (l + 1) - rsum (fun l => depthCount S l) (l + 1) =
      rsum (fun l => (μ.getD l 0 : Int)) l - rsum (fun l => depthCount S l) l := by
    intro l hl h1 h2
    have := hW l hl h1 h2
    simp only [rsum]
    omega
  have top : rsum (fun l => (μ.getD l 0 : Int)) μ.length =
      rsum (fun l => depthCount S l) μ.length := by
    rw [← total_pre hv, ← total_cap hS]
    apply rs_congr
    intro i hi
    rw [show pre v i μ.length = wd S i from hv.rowsum i, wd_eq hS, cap_of_lt (by omega)]
  have up : ∀ k, k ≤ j → rsum (fun l => (μ.getD l 0 : Int)) k = rsum (fun l => depthCount S l) k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have := step k (by omega) (by omega) (by omega)
      have := ih (by omega)
      omega
  have down : ∀ m, j + 2 + m ≤ μ.length →
      rsum (fun l => (μ.getD l 0 : Int)) (μ.length - m) =
        rsum (fun l => depthCount S l) (μ.length - m) := by
    intro m
    induction m with
    | zero => intro _; simpa using top
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := step (μ.length - (m + 1)) (by omega) (by omega) (by omega)
      rw [show μ.length - (m + 1) + 1 = μ.length - m by omega] at h2
      omega
  intro k hk hkj
  rcases hkj with hkj | hkj
  · exact up k hkj
  · have := down (μ.length - k) (by omega)
    rwa [show μ.length - (μ.length - k) = k by omega] at this

theorem prefix_eq {S : Skew} (hS : Good S) {μ : List Nat} {j : Nat} (hK : S.rows ≤ μ.length)
    (hj : j + 2 ≤ μ.length) (hW : Window S μ j) {v : Nat × Nat → Int} (hv : Valid S μ v)
    {k : Nat} (hk : k ≤ μ.length) (hkj : k ≤ j ∨ j + 2 ≤ k) (i : Nat) :
    pre v i k = (cap S i k : Int) - S.inn i := by
  by_cases hi : i < S.rows
  · have hsum : rsum (fun i => pre v i k) S.rows =
        rsum (fun i => (cap S i k : Int) - S.inn i) S.rows := by
      rw [total_pre hv, total_cap hS, prefix_total hS hK hj hW hv k hk hkj]
    exact rs_eq_of_le S.rows (fun i _ => prefix_le_cap hS hv k hk i) hsum i hi
  · rw [pre_beyond hv (by omega), cap_beyond (by omega), inn_beyond hS (by omega)]
    omega

/-- **Forced letters.** Outside the window, row `i` contains exactly the cells of depth `l`
as letters `l + 1`. -/
theorem forced_value {S : Skew} (hS : Good S) {μ : List Nat} {j : Nat} (hK : S.rows ≤ μ.length)
    (hj : j + 2 ≤ μ.length) (hW : Window S μ j) {v : Nat × Nat → Int} (hv : Valid S μ v)
    {l : Nat} (hl : l < μ.length) (h1 : l ≠ j) (h2 : l ≠ j + 1) (i : Nat) :
    v (i, l) = (cap S i (l + 1) : Int) - cap S i l := by
  have e1 := prefix_eq hS hK hj hW hv (k := l + 1) (by omega) (by omega) i
  have e0 := prefix_eq hS hK hj hW hv (k := l) (by omega) (by omega) i
  rw [pre_succ] at e1
  omega

theorem window_sum {S : Skew} (hS : Good S) {μ : List Nat} {j : Nat} (hK : S.rows ≤ μ.length)
    (hj : j + 2 ≤ μ.length) (hW : Window S μ j) {v : Nat × Nat → Int} (hv : Valid S μ v) (i : Nat) :
    v (i, j) + v (i, j + 1) = (cap S i (j + 2) : Int) - cap S i j := by
  have e2 := prefix_eq hS hK hj hW hv (k := j + 2) hj (Or.inr (Nat.le_refl _)) i
  have e0 := prefix_eq hS hK hj hW hv (k := j) (by omega) (Or.inl (Nat.le_refl _)) i
  have e : pre v i (j + 2) = pre v i j + v (i, j) + v (i, j + 1) := rfl
  omega

/-! ## The band shape and the two-letter content -/

def capList (S : Skew) (k : Nat) : List Nat := List.ofFn (fun i : Fin S.rows => cap S i k)

theorem length_capList (S : Skew) (k : Nat) : (capList S k).length = S.rows := by
  simp [capList]

theorem getD_capList (S : Skew) (k i : Nat) : (capList S k).getD i 0 = cap S i k := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < S.rows
  · rw [List.getElem?_eq_getElem (by rw [length_capList]; exact h)]
    simp [capList]
  · rw [List.getElem?_eq_none (by rw [length_capList]; omega), cap_beyond (by omega)]
    rfl

/-- The cells of depth `j` and `j + 1`, as the skew shape `cap(·, j+2) / cap(·, j)`. -/
def band (S : Skew) (j : Nat) : Skew := ⟨capList S (j + 2), capList S j⟩

theorem band_rows (S : Skew) (j : Nat) : (band S j).rows = S.rows := length_capList S (j + 2)

theorem band_out (S : Skew) (j i : Nat) : (band S j).out i = cap S i (j + 2) := getD_capList S _ i

theorem band_inn (S : Skew) (j i : Nat) : (band S j).inn i = cap S i j := getD_capList S _ i

theorem band_good {S : Skew} (hS : Good S) (j : Nat) : Good (band S j) where
  inn_anti i := by rw [band_inn, band_inn]; exact cap_down hS i j
  out_anti i := by rw [band_out, band_out]; exact cap_down hS i (j + 2)
  inn_le i := by rw [band_inn, band_out]; exact cap_mono hS i (by omega)

theorem band_wd {S : Skew} (hS : Good S) (j i : Nat) :
    wd (band S j) i = (cap S i (j + 2) : Int) - cap S i j := by
  rw [wd_eq (band_good hS j), band_out, band_inn]

/-- The two contents of the window. -/
def pair (μ : List Nat) (j : Nat) : List Nat := [μ.getD j 0, μ.getD (j + 1) 0]

theorem length_pair (μ : List Nat) (j : Nat) : (pair μ j).length = 2 := rfl

/-- Keep the two window letters. -/
def restrict (j : Nat) (v : Nat × Nat → Int) : Nat × Nat → Int :=
  fun p => if p.2 < 2 then v (p.1, j + p.2) else 0

/-- Fill in the forced letters. -/
def extend (S : Skew) (K j : Nat) (w : Nat × Nat → Int) : Nat × Nat → Int :=
  fun p => if p.2 = j then w (p.1, 0) else if p.2 = j + 1 then w (p.1, 1)
    else if p.2 < K then (cap S p.1 (p.2 + 1) : Int) - cap S p.1 p.2 else 0

theorem restrict_zero (j : Nat) (v : Nat × Nat → Int) (i : Nat) : restrict j v (i, 0) = v (i, j) := by
  simp [restrict]

theorem restrict_one (j : Nat) (v : Nat × Nat → Int) (i : Nat) :
    restrict j v (i, 1) = v (i, j + 1) := by
  simp [restrict]

theorem extend_j (S : Skew) (K j : Nat) (w : Nat × Nat → Int) (i : Nat) :
    extend S K j w (i, j) = w (i, 0) := by
  simp [extend]

theorem extend_j1 (S : Skew) (K j : Nat) (w : Nat × Nat → Int) (i : Nat) :
    extend S K j w (i, j + 1) = w (i, 1) := by
  simp [extend]

theorem extend_other (S : Skew) {K j l : Nat} (w : Nat × Nat → Int) (i : Nat) (h1 : l ≠ j)
    (h2 : l ≠ j + 1) (hl : l < K) : extend S K j w (i, l) = (cap S i (l + 1) : Int) - cap S i l := by
  simp [extend, h1, h2, hl]

theorem extend_beyond (S : Skew) {K j l : Nat} (w : Nat × Nat → Int) (i : Nat) (hj : j + 2 ≤ K)
    (hl : K ≤ l) : extend S K j w (i, l) = 0 := by
  simp [extend, show l ≠ j by omega, show l ≠ j + 1 by omega, show ¬ l < K by omega]

theorem rsum_one (f : Nat → Int) : rsum f 1 = f 0 := by
  show rsum f 0 + f 0 = f 0
  simp [rsum]

/-! ## The two directions -/

theorem restrict_valid {S : Skew} (hS : Good S) {μ : List Nat} {j : Nat} (hK : S.rows ≤ μ.length)
    (hj : j + 2 ≤ μ.length) (hW : Window S μ j) {v : Nat × Nat → Int} (hv : Valid S μ v) :
    Valid (band S j) (pair μ j) (restrict j v) where
  beyond i k h := by
    rw [band_rows, length_pair] at h
    by_cases hk : k < 2
    · simp only [restrict, if_pos hk]
      exact hv.beyond i (j + k) (Or.inl (by omega))
    · simp only [restrict, if_neg hk]
  nonneg i k := by
    by_cases hk : k < 2
    · simp only [restrict, if_pos hk]
      exact hv.nonneg _ _
    · simp only [restrict, if_neg hk]
      exact Int.le_refl 0
  rowsum i := by
    rw [length_pair, rsum_two, restrict_zero, restrict_one, band_wd hS]
    exact window_sum hS hK hj hW hv i
  content k := by
    rw [band_rows]
    match k with
    | 0 =>
      rw [rs_congr S.rows (fun i _ => restrict_zero j v i)]
      exact hv.content j
    | 1 =>
      rw [rs_congr S.rows (fun i _ => restrict_one j v i)]
      exact hv.content (j + 1)
    | k + 2 =>
      rw [rs_zero_of S.rows (fun i _ => by simp only [restrict]; rw [if_neg (by omega)])]
      simp [pair]
  ballot i k hi hk := by
    rw [band_rows] at hi
    rw [length_pair] at hk
    have k0 : k = 0 := by omega
    subst k0
    show rsum (fun x => restrict j v (x, 1)) i + restrict j v (i, 1) ≤
      rsum (fun x => restrict j v (x, 0)) i
    rw [rs_congr i (fun x _ => restrict_one j v x), rs_congr i (fun x _ => restrict_zero j v x),
      restrict_one]
    exact hv.ballot i j hi (by omega)
  col i k hi hk := by
    rw [band_rows] at hi
    rw [length_pair] at hk
    rw [band_inn, band_inn]
    have p0 := prefix_eq hS hK hj hW hv (k := j) (by omega) (Or.inl (Nat.le_refl _)) i
    have p1 := prefix_eq hS hK hj hW hv (k := j) (by omega) (Or.inl (Nat.le_refl _)) (i + 1)
    have p2 := prefix_eq hS hK hj hW hv (k := j + 2) hj (Or.inr (Nat.le_refl _)) (i + 1)
    have e2 : pre v (i + 1) (j + 2) = pre v (i + 1) j + v (i + 1, j) + v (i + 1, j + 1) := rfl
    have e1 : pre v (i + 1) (j + 1) = pre v (i + 1) j + v (i + 1, j) := rfl
    have e1' : pre v i (j + 1) = pre v i j + v (i, j) := rfl
    have c0 := hv.col i j hi (by omega)
    have c1 := hv.col i (j + 1) hi (by omega)
    change (S.inn (i + 1) : Int) + pre v (i + 1) (j + 1) ≤ S.inn i + pre v i j at c0
    change (S.inn (i + 1) : Int) + pre v (i + 1) (j + 2) ≤ S.inn i + pre v i (j + 1) at c1
    match k with
    | 0 =>
      have : rsum (fun l => restrict j v (i + 1, l)) (0 + 1) = v (i + 1, j) := by
        simp [rsum, restrict]
      have : rsum (fun l => restrict j v (i, l)) 0 = 0 := rfl
      omega
    | 1 =>
      have : rsum (fun l => restrict j v (i + 1, l)) (1 + 1) = v (i + 1, j) + v (i + 1, j + 1) := by
        simp [rsum, restrict]
      have : rsum (fun l => restrict j v (i, l)) 1 = v (i, j) := by
        simp [rsum, restrict]
      omega

theorem band_row {S : Skew} (hS : Good S) {μ : List Nat} {j : Nat} {w : Nat × Nat → Int}
    (hw : Valid (band S j) (pair μ j) w) (i : Nat) :
    w (i, 0) + w (i, 1) = (cap S i (j + 2) : Int) - cap S i j := by
  have h := hw.rowsum i
  rw [length_pair, rsum_two, band_wd hS] at h
  exact h

theorem band_col0 {S : Skew} {μ : List Nat} {j : Nat} {w : Nat × Nat → Int}
    (hw : Valid (band S j) (pair μ j) w) {i : Nat} (hi : i + 1 < S.rows) :
    (cap S (i + 1) j : Int) + w (i + 1, 0) ≤ cap S i j := by
  have h := hw.col i 0 (by rw [band_rows]; exact hi) (by rw [length_pair]; omega)
  rw [band_inn, band_inn] at h
  have e1 : rsum (fun l => w (i + 1, l)) (0 + 1) = w (i + 1, 0) := by simp [rsum]
  have e0 : rsum (fun l => w (i, l)) 0 = 0 := rfl
  omega

theorem band_col1 {S : Skew} {μ : List Nat} {j : Nat} {w : Nat × Nat → Int}
    (hw : Valid (band S j) (pair μ j) w) {i : Nat} (hi : i + 1 < S.rows) :
    (cap S (i + 1) j : Int) + w (i + 1, 0) + w (i + 1, 1) ≤ cap S i j + w (i, 0) := by
  have h := hw.col i 1 (by rw [band_rows]; exact hi) (by rw [length_pair]; omega)
  rw [band_inn, band_inn] at h
  have e1 : rsum (fun l => w (i + 1, l)) (1 + 1) = w (i + 1, 0) + w (i + 1, 1) := by simp [rsum]
  have e0 : rsum (fun l => w (i, l)) 1 = w (i, 0) := by simp [rsum]
  omega

/-- Prefix sums of the extended array. -/
theorem extend_pre {S : Skew} (hS : Good S) {μ : List Nat} {j : Nat} (hj : j + 2 ≤ μ.length)
    {w : Nat × Nat → Int} (hw : Valid (band S j) (pair μ j) w) (i : Nat) :
    ∀ k, k ≤ μ.length → pre (extend S μ.length j w) i k =
      (if k = j + 1 then (cap S i j : Int) + w (i, 0) else cap S i k) - S.inn i
  | 0, _ => by
    rw [pre_zero, if_neg (by omega), cap_zero hS]
    omega
  | k + 1, hk => by
    rw [pre_succ, extend_pre hS hj hw i k (by omega)]
    have hrow := band_row hS hw i
    by_cases h1 : k = j
    · rw [h1, extend_j, if_neg (by omega), if_pos rfl]
      omega
    · by_cases h2 : k = j + 1
      · rw [h2, extend_j1, if_pos rfl, if_neg (by omega), show j + 1 + 1 = j + 2 from rfl]
        omega
      · rw [extend_other S w i h1 h2 (by omega), if_neg h2, if_neg (by omega)]
        omega

theorem extend_valid {S : Skew} (hS : Good S) {μ : List Nat} {j : Nat} (hK : S.rows ≤ μ.length)
    (hj : j + 2 ≤ μ.length) (hW : Window S μ j) {w : Nat × Nat → Int}
    (hw : Valid (band S j) (pair μ j) w) : Valid S μ (extend S μ.length j w) where
  beyond i k h := by
    rcases h with h | h
    · have w0 := hw.beyond i 0 (Or.inl (by rw [band_rows]; exact h))
      have w1 := hw.beyond i 1 (Or.inl (by rw [band_rows]; exact h))
      by_cases h1 : k = j
      · rw [h1, extend_j]
        exact w0
      · by_cases h2 : k = j + 1
        · rw [h2, extend_j1]
          exact w1
        · by_cases h3 : k < μ.length
          · rw [extend_other S w i h1 h2 h3, cap_beyond h, cap_beyond h]
            omega
          · exact extend_beyond S w i hj (by omega)
    · exact extend_beyond S w i hj h
  nonneg i k := by
    by_cases h1 : k = j
    · rw [h1, extend_j]
      exact hw.nonneg i 0
    · by_cases h2 : k = j + 1
      · rw [h2, extend_j1]
        exact hw.nonneg i 1
      · by_cases h3 : k < μ.length
        · rw [extend_other S w i h1 h2 h3]
          have := cap_succ hS i k
          omega
        · rw [extend_beyond S w i hj (by omega)]
          exact Int.le_refl 0
  rowsum i := by
    show pre (extend S μ.length j w) i μ.length = wd S i
    rw [extend_pre hS hj hw i μ.length (Nat.le_refl _), if_neg (by omega), wd_eq hS]
    by_cases hi : i < S.rows
    · rw [cap_of_lt (by omega)]
    · rw [cap_beyond (by omega), out_beyond (by omega)]
  content k := by
    by_cases h1 : k = j
    · rw [h1, rs_congr S.rows (fun i _ => extend_j S μ.length j w i)]
      have := hw.content 0
      rw [band_rows] at this
      exact this
    · by_cases h2 : k = j + 1
      · rw [h2, rs_congr S.rows (fun i _ => extend_j1 S μ.length j w i)]
        have := hw.content 1
        rw [band_rows] at this
        exact this
      · by_cases h3 : k < μ.length
        · rw [rs_congr S.rows (fun i _ => extend_other S w i h1 h2 h3)]
          exact (hW k h3 h1 h2).symm
        · rw [rs_zero_of S.rows (fun i _ => extend_beyond S w i hj (by omega))]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          rfl
  ballot i k hi hk := by
    by_cases hkj : k = j
    · rw [hkj]
      have hb := hw.ballot i 0 (by rw [band_rows]; exact hi) (by rw [length_pair]; omega)
      rw [rs_congr i (fun x _ => extend_j1 S μ.length j w x),
        rs_congr i (fun x _ => extend_j S μ.length j w x), extend_j1]
      exact hb
    · show rsum (fun x => extend S μ.length j w (x, k + 1)) (i + 1) ≤
          rsum (fun x => extend S μ.length j w (x, k)) i
      rw [rs_shift]
      have first : extend S μ.length j w (0, k + 1) ≤ 0 := by
        by_cases h1 : k + 1 = j
        · rw [h1, extend_j]
          have r := band_row hS hw 0
          rw [cap_of_lt (show 0 < j + 2 by omega), cap_of_lt (show 0 < j by omega)] at r
          have := hw.nonneg 0 0
          have := hw.nonneg 0 1
          omega
        · rw [extend_other S w 0 h1 (by omega) hk, cap_of_lt (show 0 < k + 1 + 1 by omega),
            cap_of_lt (show 0 < k + 1 by omega)]
          omega
      have point : ∀ x, x < i →
          extend S μ.length j w (x + 1, k + 1) ≤ extend S μ.length j w (x, k) := by
        intro x hx
        by_cases h1 : k + 1 = j
        · rw [h1, extend_j, extend_other S w x (by omega) (by omega) (by omega)]
          have hc := band_col0 hw (i := x) (by omega)
          have hr := band_row hS hw (x + 1)
          have hn := hw.nonneg (x + 1) 1
          have hm := cap_min hS x j
          have hd := cap_diff hS x k
          rw [show k + 2 = j + 1 by omega, h1] at hd
          rw [h1]
          omega
        · by_cases h2 : k = j + 1
          · rw [h2, extend_j1, extend_other S w (x + 1) (by omega) (by omega) (by omega)]
            rcases x with _ | m
            · rw [cap_of_lt (show 0 + 1 < j + 1 + 1 + 1 by omega),
                cap_of_lt (show 0 + 1 < j + 1 + 1 by omega)]
              have := hw.nonneg 0 1
              omega
            · show (cap S (m + 2) (j + 3) : Int) - cap S (m + 2) (j + 2) ≤ w (m + 1, 1)
              have ht := cap_tail hS m j
              have hc := band_col0 hw (i := m) (by omega)
              have hr := band_row hS hw (m + 1)
              have hn := hw.nonneg (m + 1) 1
              omega
          · rw [extend_other S w (x + 1) h1 (by omega) hk,
              extend_other S w x hkj h2 (by omega)]
            exact cap_diff hS x k
      have := rs_le i point
      omega
  col i k hi hk := by
    have p1 := extend_pre hS hj hw (i + 1) (k + 1) (by omega)
    have p0 := extend_pre hS hj hw i k (by omega)
    change (S.inn (i + 1) : Int) + pre (extend S μ.length j w) (i + 1) (k + 1) ≤
      S.inn i + pre (extend S μ.length j w) i k
    rw [p1, p0]
    by_cases h1 : k = j
    · rw [if_pos (show k + 1 = j + 1 by omega), if_neg (show ¬ k = j + 1 by omega), h1]
      have := band_col0 hw (i := i) hi
      omega
    · by_cases h2 : k = j + 1
      · rw [if_neg (show ¬ k + 1 = j + 1 by omega), if_pos h2, show k + 1 = j + 2 by omega]
        have := band_col1 hw (i := i) hi
        have := band_row hS hw (i + 1)
        omega
      · rw [if_neg (show ¬ k + 1 = j + 1 by omega), if_neg h2]
        have := cap_diag hS i k
        omega

theorem restrict_extend {S : Skew} {μ : List Nat} {j : Nat} {w : Nat × Nat → Int}
    (hw : Valid (band S j) (pair μ j) w) : restrict j (extend S μ.length j w) = w := by
  funext p
  rcases p with ⟨i, k⟩
  by_cases hk : k < 2
  · simp only [restrict, if_pos hk]
    match k, hk with
    | 0, _ => exact extend_j S μ.length j w i
    | 1, _ => exact extend_j1 S μ.length j w i
  · simp only [restrict, if_neg hk]
    exact (hw.beyond i k (Or.inr (by rw [length_pair]; omega))).symm

theorem extend_restrict {S : Skew} (hS : Good S) {μ : List Nat} {j : Nat} (hK : S.rows ≤ μ.length)
    (hj : j + 2 ≤ μ.length) (hW : Window S μ j) {v : Nat × Nat → Int} (hv : Valid S μ v) :
    extend S μ.length j (restrict j v) = v := by
  funext p
  rcases p with ⟨i, k⟩
  by_cases h1 : k = j
  · rw [h1, extend_j, restrict_zero]
  · by_cases h2 : k = j + 1
    · rw [h2, extend_j1, restrict_one]
    · by_cases h3 : k < μ.length
      · rw [extend_other S _ i h1 h2 h3, forced_value hS hK hj hW hv h3 h1 h2 i]
      · rw [extend_beyond S _ i hj (by omega), hv.beyond i k (Or.inr (by omega))]

/-- **Window reduction for LR arrays.** Restriction to the window and extension by the
forced letters are inverse bijections between the LR arrays of `S` with content `μ` and
the two-letter LR arrays of the band shape with content `(μ_j, μ_{j+1})`. -/
theorem window_bijection {S : Skew} (hS : Good S) {μ : List Nat} {j : Nat}
    (hK : S.rows ≤ μ.length) (hj : j + 2 ≤ μ.length) (hW : Window S μ j) :
    (∀ v, Valid S μ v →
      Valid (band S j) (pair μ j) (restrict j v) ∧ extend S μ.length j (restrict j v) = v) ∧
    (∀ w, Valid (band S j) (pair μ j) w →
      Valid S μ (extend S μ.length j w) ∧ restrict j (extend S μ.length j w) = w) :=
  ⟨fun _ hv => ⟨restrict_valid hS hK hj hW hv, extend_restrict hS hK hj hW hv⟩,
   fun _ hw => ⟨extend_valid hS hK hj hW hw, restrict_extend hw⟩⟩

#print axioms prefix_le_cap
#print axioms prefix_eq
#print axioms forced_value
#print axioms restrict_valid
#print axioms extend_valid
#print axioms window_bijection

end ArraysWindow
