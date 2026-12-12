import ArraysBlocks

/-!
# Row cuts of LR arrays (day 12, `arrays`)

Row `i` of an LR array holds only letters `≤ i` (`upper_zero`, from the lattice condition), so
the rows `< K` hold at most the letters `< K` and `Σ_{i<K} (ν_i - λ_i) ≤ Σ_{l<K} μ_l`. The
**row cut** `RowCut S μ K` is equality: then the rows `< K` hold exactly the letters `< K`, and
every LR array splits uniquely into

* an LR array of the top rows (`rowTop`: rows `< K` of `ν/λ`, the other rows empty) with
  content `μ_0, …, μ_{K-1}` (`headList`), and
* an LR array of the bottom rows (`rowBot`: rows `K, K+1, …` of `ν/λ` moved up by `K`) with
  content `μ_K, μ_{K+1}, …` (`tailList`);

conversely every such pair glues to an LR array (`rowcut_bijection`), provided only that
`μ` is weakly decreasing (the lattice condition across the cut). So the counts multiply
(`rowcut_count`).
-/

namespace ArraysWindow

open GeneralLR (Skew dilate)
open TwoLetter (Good wd rsum)
open TwoLetterStretch (base scaled)
open AnyContent (Valid)
open HiveEhrhart (HasCount count_of_bijection count_unique)

/-! ## Row `i` holds only letters `≤ i` -/

theorem rs_nonneg {f : Nat → Int} (h : ∀ x, 0 ≤ f x) (m : Nat) : 0 ≤ rsum f m :=
  rs_mono h (Nat.zero_le m)

theorem cum_zero {S : Skew} {μ : List Nat} {v : Nat × Nat → Int} (hv : Valid S μ v) :
    ∀ i k, i < k → rsum (fun j => v (j, k)) (i + 1) = 0 := by
  intro i
  induction i with
  | zero =>
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    show rsum (fun j => v (j, k' + 1)) 0 + v (0, k' + 1) = 0
    have e0 : rsum (fun j => v (j, k' + 1)) 0 = 0 := rfl
    have e1 : rsum (fun j => v (j, k')) 0 = 0 := rfl
    have n0 := hv.nonneg 0 (k' + 1)
    by_cases h : 0 < S.rows ∧ k' + 1 < μ.length
    · have b := hv.ballot 0 k' h.1 h.2
      omega
    · have := hv.beyond 0 (k' + 1) (by omega)
      omega
  | succ i ih =>
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h1 := ih (k' + 1) (by omega)
    have h2 := ih k' (by omega)
    show rsum (fun j => v (j, k' + 1)) (i + 1) + v (i + 1, k' + 1) = 0
    have n0 := hv.nonneg (i + 1) (k' + 1)
    by_cases h : i + 1 < S.rows ∧ k' + 1 < μ.length
    · have b := hv.ballot (i + 1) k' h.1 h.2
      omega
    · have := hv.beyond (i + 1) (k' + 1) (by omega)
      omega

/-- **Row `i` holds only letters `≤ i`.** -/
theorem upper_zero {S : Skew} {μ : List Nat} {v : Nat × Nat → Int} (hv : Valid S μ v)
    {i k : Nat} (h : i < k) : v (i, k) = 0 := by
  have e := cum_zero hv i k h
  have s := rs_nonneg (fun j => hv.nonneg j k) i
  have n := hv.nonneg i k
  change rsum (fun j => v (j, k)) i + v (i, k) = 0 at e
  omega

/-- Entries of an empty row vanish. -/
theorem empty_row {S : Skew} {μ : List Nat} {v : Nat × Nat → Int} (hv : Valid S μ v)
    {i : Nat} (h : wd S i = 0) (l : Nat) : v (i, l) = 0 := by
  by_cases hl : l < μ.length
  · have e : (0 : Int) = v (i, l) :=
      rs_eq_of_le (f := fun _ => (0 : Int)) (g := fun l => v (i, l)) μ.length
        (fun l _ => hv.nonneg i l)
        (by rw [show rsum (fun l => v (i, l)) μ.length = wd S i from hv.rowsum i, h]
            exact rs_zero_of _ (fun _ _ => rfl)) l hl
    exact e.symm
  · exact hv.beyond i l (Or.inr (by omega))

theorem entry_zero_of_pre {v : Nat × Nat → Int} {i K : Nat} (hn : ∀ l, 0 ≤ v (i, l))
    (h : pre v i K = 0) {l : Nat} (hl : l < K) : v (i, l) = 0 := by
  have e : (0 : Int) = v (i, l) :=
    rs_eq_of_le (f := fun _ => (0 : Int)) (g := fun l => v (i, l)) K (fun l _ => hn l)
      (by show rsum (fun _ => (0 : Int)) K = pre v i K
          rw [h]
          exact rs_zero_of _ (fun _ _ => rfl)) l hl
  exact e.symm

/-- A row `i < K` is filled by its letters `< K`. -/
theorem pre_full {S : Skew} {μ : List Nat} {v : Nat × Nat → Int} (hv : Valid S μ v)
    {K : Nat} (hK : K ≤ μ.length) {i : Nat} (hi : i < K) : pre v i K = wd S i := by
  rw [← hv.rowsum i]
  have e : rsum (fun l => v (i, l)) (μ.length - K + K) =
      rsum (fun l => v (i, l)) K + rsum (fun l => v (i, l + K)) (μ.length - K) :=
    rs_split (fun l => v (i, l)) K (μ.length - K)
  rw [show μ.length - K + K = μ.length by omega] at e
  rw [e, rs_zero_of _ (fun l _ => upper_zero hv (show i < l + K by omega))]
  show pre v i K = pre v i K + 0
  omega

/-- Partial column sums are bounded by the content. -/
theorem partial_le_content {S : Skew} {μ : List Nat} {v : Nat × Nat → Int} (hv : Valid S μ v)
    (i k : Nat) : rsum (fun j => v (j, k)) i ≤ (μ.getD k 0 : Int) := by
  rw [← hv.content k]
  by_cases h : i ≤ S.rows
  · exact rs_mono (fun j => hv.nonneg j k) h
  · have e := rs_trunc (f := fun j => v (j, k)) (m := S.rows)
      (fun x hx => hv.beyond x k (Or.inl hx)) i (by omega)
    omega

/-- The lattice inequality also holds at rows beyond the shape. -/
theorem ballot_all {S : Skew} {μ : List Nat} {v : Nat × Nat → Int} (hv : Valid S μ v)
    (i k : Nat) (hk : k + 1 < μ.length) :
    rsum (fun j => v (j, k + 1)) i + v (i, k + 1) ≤ rsum (fun j => v (j, k)) i := by
  by_cases hi : i < S.rows
  · exact hv.ballot i k hi hk
  · rw [hv.beyond i (k + 1) (Or.inl (by omega)),
      rs_trunc (f := fun j => v (j, k + 1)) (m := S.rows)
        (fun x hx => hv.beyond x (k + 1) (Or.inl hx)) i (by omega),
      rs_trunc (f := fun j => v (j, k)) (m := S.rows)
        (fun x hx => hv.beyond x k (Or.inl hx)) i (by omega)]
    by_cases h0 : S.rows = 0
    · rw [h0]
      show (0 : Int) + 0 ≤ 0
      omega
    · obtain ⟨s, hs⟩ : ∃ s, S.rows = s + 1 := ⟨S.rows - 1, by omega⟩
      rw [hs]
      have b := hv.ballot s k (by omega) hk
      have n := hv.nonneg s k
      show rsum (fun j => v (j, k + 1)) s + v (s, k + 1) + 0 ≤ rsum (fun j => v (j, k)) s + v (s, k)
      omega

/-! ## The row cut -/

/-- **Row cut at `K`**: the rows `< K` hold exactly the letters `< K`. -/
def RowCut (S : Skew) (μ : List Nat) (K : Nat) : Prop :=
  rsum (fun l => (μ.getD l 0 : Int)) K = rsum (fun i => wd S i) K

/-- On a row cut, the rows `≥ K` hold no letter `< K`. -/
theorem rowcut_low {S : Skew} {μ : List Nat} {v : Nat × Nat → Int} (hv : Valid S μ v)
    {K : Nat} (hK : K ≤ μ.length) (hC : RowCut S μ K) {i : Nat}
    (hi : K ≤ i) : pre v i K = 0 := by
  by_cases hiR : i < S.rows
  · have tot := total_pre hv K
    have e : rsum (fun i => pre v i K) (S.rows - K + K) =
        rsum (fun i => pre v i K) K + rsum (fun j => pre v (j + K) K) (S.rows - K) :=
      rs_split (fun i => pre v i K) K (S.rows - K)
    rw [show S.rows - K + K = S.rows by omega] at e
    have top : rsum (fun i => pre v i K) K = rsum (fun i => wd S i) K :=
      rs_congr K (fun j hj => pre_full hv hK hj)
    have hC' := hC
    unfold RowCut at hC'
    have zero : rsum (fun j => pre v (j + K) K) (S.rows - K) = 0 := by omega
    have each : (0 : Int) = pre v (i - K + K) K :=
      rs_eq_of_le (f := fun _ => (0 : Int)) (g := fun j => pre v (j + K) K) (S.rows - K)
        (fun j _ => rs_nonneg (fun l => hv.nonneg (j + K) l) K)
        (by rw [zero]; exact rs_zero_of _ (fun _ _ => rfl)) (i - K) (by omega)
    rw [show i - K + K = i by omega] at each
    exact each.symm
  · exact pre_beyond hv (by omega) K

/-! ## The two shapes -/

def topOut (S : Skew) (K : Nat) : List Nat :=
  List.ofFn (fun i : Fin S.rows => if (i : Nat) < K then S.out i else 0)
def topInn (S : Skew) (K : Nat) : List Nat :=
  List.ofFn (fun i : Fin S.rows => if (i : Nat) < K then S.inn i else 0)
def botOut (S : Skew) (K : Nat) : List Nat := List.ofFn (fun i : Fin S.rows => S.out (i + K))
def botInn (S : Skew) (K : Nat) : List Nat := List.ofFn (fun i : Fin S.rows => S.inn (i + K))

/-- The rows `< K` (the other rows empty). -/
def rowTop (S : Skew) (K : Nat) : Skew := ⟨topOut S K, topInn S K⟩
/-- The rows `≥ K`, moved up by `K`. -/
def rowBot (S : Skew) (K : Nat) : Skew := ⟨botOut S K, botInn S K⟩

theorem rt_rows (S : Skew) (K : Nat) : (rowTop S K).rows = S.rows := List.length_ofFn
theorem rb_rows (S : Skew) (K : Nat) : (rowBot S K).rows = S.rows := List.length_ofFn

theorem rt_out (S : Skew) (K i : Nat) : (rowTop S K).out i = if i < K then S.out i else 0 := by
  have e : (rowTop S K).out i = if i < S.rows then (if i < K then S.out i else 0) else 0 :=
    getD_ofFn_fun (fun x => if x < K then S.out x else 0) i
  rw [e]
  by_cases h : i < S.rows
  · rw [if_pos h]
  · rw [if_neg h, out_beyond (show S.rows ≤ i by omega)]
    by_cases h' : i < K
    · rw [if_pos h']
    · rw [if_neg h']

theorem rt_inn {S : Skew} (hS : Good S) (K i : Nat) :
    (rowTop S K).inn i = if i < K then S.inn i else 0 := by
  have e : (rowTop S K).inn i = if i < S.rows then (if i < K then S.inn i else 0) else 0 :=
    getD_ofFn_fun (fun x => if x < K then S.inn x else 0) i
  rw [e]
  by_cases h : i < S.rows
  · rw [if_pos h]
  · rw [if_neg h, inn_beyond hS (show S.rows ≤ i by omega)]
    by_cases h' : i < K
    · rw [if_pos h']
    · rw [if_neg h']

theorem rb_out (S : Skew) (K i : Nat) : (rowBot S K).out i = S.out (i + K) := by
  have e : (rowBot S K).out i = if i < S.rows then S.out (i + K) else 0 :=
    getD_ofFn_fun (fun x => S.out (x + K)) i
  rw [e]
  by_cases h : i < S.rows
  · rw [if_pos h]
  · rw [if_neg h, out_beyond (show S.rows ≤ i + K by omega)]

theorem rb_inn {S : Skew} (hS : Good S) (K i : Nat) : (rowBot S K).inn i = S.inn (i + K) := by
  have e : (rowBot S K).inn i = if i < S.rows then S.inn (i + K) else 0 :=
    getD_ofFn_fun (fun x => S.inn (x + K)) i
  rw [e]
  by_cases h : i < S.rows
  · rw [if_pos h]
  · rw [if_neg h, inn_beyond hS (show S.rows ≤ i + K by omega)]

theorem rt_good {S : Skew} (hS : Good S) (K : Nat) : Good (rowTop S K) where
  inn_anti i := by
    rw [rt_inn hS, rt_inn hS]
    by_cases h : i + 1 < K
    · rw [if_pos h, if_pos (show i < K by omega)]
      exact hS.inn_anti i
    · rw [if_neg h]
      exact Nat.zero_le _
  out_anti i := by
    rw [rt_out, rt_out]
    by_cases h : i + 1 < K
    · rw [if_pos h, if_pos (show i < K by omega)]
      exact hS.out_anti i
    · rw [if_neg h]
      exact Nat.zero_le _
  inn_le i := by
    rw [rt_inn hS, rt_out]
    by_cases h : i < K
    · rw [if_pos h, if_pos h]
      exact hS.inn_le i
    · rw [if_neg h, if_neg h]
      exact Nat.le_refl 0

theorem rb_good {S : Skew} (hS : Good S) (K : Nat) : Good (rowBot S K) where
  inn_anti i := by
    rw [rb_inn hS, rb_inn hS, show i + 1 + K = i + K + 1 by omega]
    exact hS.inn_anti _
  out_anti i := by
    rw [rb_out, rb_out, show i + 1 + K = i + K + 1 by omega]
    exact hS.out_anti _
  inn_le i := by
    rw [rb_inn hS, rb_out]
    exact hS.inn_le _

theorem rt_wd {S : Skew} (hS : Good S) (K i : Nat) :
    wd (rowTop S K) i = if i < K then wd S i else 0 := by
  rw [wd_eq (rt_good hS K), rt_out, rt_inn hS]
  by_cases h : i < K
  · rw [if_pos h, if_pos h, if_pos h, wd_eq hS]
  · rw [if_neg h, if_neg h, if_neg h]
    rfl

theorem rb_wd {S : Skew} (hS : Good S) (K i : Nat) : wd (rowBot S K) i = wd S (i + K) := by
  rw [wd_eq (rb_good hS K), rb_out, rb_inn hS, wd_eq hS]

/-! ## Splitting and gluing arrays by rows -/

def topRows (K : Nat) (v : Nat × Nat → Int) : Nat × Nat → Int :=
  fun p => if p.1 < K then v p else 0

def botRows (K : Nat) (v : Nat × Nat → Int) : Nat × Nat → Int :=
  fun p => v (p.1 + K, p.2 + K)

def rglue (K : Nat) (v₁ v₂ : Nat × Nat → Int) : Nat × Nat → Int :=
  fun p => if p.1 < K then v₁ p else if p.2 < K then 0 else v₂ (p.1 - K, p.2 - K)

theorem tr_lo {K : Nat} {v : Nat × Nat → Int} {i k : Nat} (h : i < K) :
    topRows K v (i, k) = v (i, k) := if_pos h

theorem tr_hi {K : Nat} {v : Nat × Nat → Int} {i k : Nat} (h : K ≤ i) :
    topRows K v (i, k) = 0 := if_neg (Nat.not_lt.mpr h)

theorem rg_lo {K : Nat} {v₁ v₂ : Nat × Nat → Int} {i k : Nat} (h : i < K) :
    rglue K v₁ v₂ (i, k) = v₁ (i, k) := if_pos h

theorem rg_mid {K : Nat} {v₁ v₂ : Nat × Nat → Int} {i k : Nat} (h : K ≤ i) (hk : k < K) :
    rglue K v₁ v₂ (i, k) = 0 := by
  show (if i < K then v₁ (i, k) else if k < K then 0 else v₂ (i - K, k - K)) = 0
  rw [if_neg (Nat.not_lt.mpr h), if_pos hk]

theorem rg_hi {K : Nat} {v₁ v₂ : Nat × Nat → Int} {i k : Nat} (h : K ≤ i) (hk : K ≤ k) :
    rglue K v₁ v₂ (i, k) = v₂ (i - K, k - K) := by
  show (if i < K then v₁ (i, k) else if k < K then 0 else v₂ (i - K, k - K)) = _
  rw [if_neg (Nat.not_lt.mpr h), if_neg (Nat.not_lt.mpr hk)]

theorem pre_br (K : Nat) (v : Nat × Nat → Int) (i : Nat) :
    ∀ k, pre (botRows K v) i k = pre v (i + K) (k + K) - pre v (i + K) K
  | 0 => by
    rw [Nat.zero_add]
    show (0 : Int) = pre v (i + K) K - pre v (i + K) K
    omega
  | k + 1 => by
    rw [pre_succ, pre_br K v i k, show k + 1 + K = k + K + 1 by omega, pre_succ]
    show pre v (i + K) (k + K) - pre v (i + K) K + v (i + K, k + K) =
      pre v (i + K) (k + K) + v (i + K, k + K) - pre v (i + K) K
    omega

theorem pre_rg_lo (K : Nat) (v₁ v₂ : Nat × Nat → Int) {i : Nat} (h : i < K) (k : Nat) :
    pre (rglue K v₁ v₂) i k = pre v₁ i k := rs_congr k (fun _ _ => rg_lo h)

theorem pre_rg_mid (K : Nat) (v₁ v₂ : Nat × Nat → Int) {i : Nat} (h : K ≤ i) (k : Nat)
    (hk : k ≤ K) : pre (rglue K v₁ v₂) i k = 0 :=
  rs_zero_of k (fun _ hl => rg_mid h (by omega))

theorem pre_rg_hi (K : Nat) (v₁ v₂ : Nat × Nat → Int) {i : Nat} (h : K ≤ i) :
    ∀ k, pre (rglue K v₁ v₂) i (k + K) = pre v₂ (i - K) k
  | 0 => by
    rw [Nat.zero_add, pre_rg_mid K v₁ v₂ h K (Nat.le_refl K)]
    rfl
  | k + 1 => by
    rw [show k + 1 + K = k + K + 1 by omega, pre_succ, pre_rg_hi K v₁ v₂ h k, pre_succ,
      rg_hi h (by omega), show k + K - K = k by omega]

/-! ## The two parts of a valid array are valid -/

/-- For letters `< K` the top part agrees with the whole array (rows `≥ K` hold none). -/
theorem tr_eq {S : Skew} {μ : List Nat} {v : Nat × Nat → Int} (hv : Valid S μ v) {K : Nat}
    (hlow : ∀ i, K ≤ i → pre v i K = 0) {i k : Nat} (hk : k < K) :
    topRows K v (i, k) = v (i, k) := by
  by_cases hi : i < K
  · exact tr_lo hi
  · rw [tr_hi (by omega), entry_zero_of_pre (fun l => hv.nonneg i l) (hlow i (by omega)) hk]

theorem top_rows_valid {S : Skew} (hS : Good S) {μ : List Nat} {K : Nat} (hK : K ≤ μ.length)
    {v : Nat × Nat → Int} (hv : Valid S μ v) (hlow : ∀ i, K ≤ i → pre v i K = 0) :
    Valid (rowTop S K) (headList μ K) (topRows K v) where
  beyond i k h := by
    rw [rt_rows, length_headList] at h
    by_cases hi : i < K
    · rw [tr_lo hi]
      rcases h with h | h
      · exact hv.beyond i k (Or.inl h)
      · exact upper_zero hv (by omega)
    · exact tr_hi (by omega)
  nonneg i k := by
    by_cases hi : i < K
    · rw [tr_lo hi]; exact hv.nonneg i k
    · rw [tr_hi (by omega)]; exact Int.le_refl 0
  rowsum i := by
    rw [length_headList, rt_wd hS]
    by_cases hi : i < K
    · rw [if_pos hi, rs_congr K (fun l _ => (tr_lo hi : topRows K v (i, l) = v (i, l)))]
      exact pre_full hv hK hi
    · rw [if_neg hi]
      exact rs_zero_of K (fun _ _ => tr_hi (by omega))
  content k := by
    rw [rt_rows, getD_headList]
    by_cases hk : k < K
    · rw [if_pos hk]
      exact (rs_congr _ (fun i _ => tr_eq hv hlow hk)).trans (hv.content k)
    · rw [if_neg hk]
      refine rs_zero_of _ (fun i _ => ?_)
      by_cases hi : i < K
      · rw [tr_lo hi]
        exact upper_zero hv (by omega)
      · exact tr_hi (by omega)
  ballot i k hi hk := by
    rw [rt_rows] at hi
    rw [length_headList] at hk
    rw [rs_congr i (fun j _ => (tr_eq hv hlow (show k + 1 < K by omega) :
        topRows K v (j, k + 1) = v (j, k + 1))),
      rs_congr i (fun j _ => (tr_eq hv hlow (show k < K by omega) : topRows K v (j, k) = v (j, k))),
      (tr_eq hv hlow (show k + 1 < K by omega) : topRows K v (i, k + 1) = v (i, k + 1))]
    exact hv.ballot i k hi (by omega)
  col i k hi hk := by
    rw [rt_rows] at hi
    rw [length_headList] at hk
    rw [rt_inn hS, rt_inn hS,
      rs_congr (k + 1) (fun l hl => (tr_eq hv hlow (show l < K by omega) :
        topRows K v (i + 1, l) = v (i + 1, l))),
      rs_congr k (fun l hl => (tr_eq hv hlow (show l < K by omega) : topRows K v (i, l) = v (i, l)))]
    by_cases h1 : i + 1 < K
    · rw [if_pos h1, if_pos (show i < K by omega)]
      exact hv.col i k hi (by omega)
    · rw [if_neg h1]
      have z : rsum (fun l => v (i + 1, l)) (k + 1) = 0 :=
        rs_zero_of (k + 1) (fun l hl =>
          entry_zero_of_pre (fun l => hv.nonneg (i + 1) l) (hlow (i + 1) (by omega))
            (show l < K by omega))
      have p := rs_nonneg (fun l => hv.nonneg i l) k
      rw [z]
      omega

theorem bot_rows_valid {S : Skew} (hS : Good S) {μ : List Nat} {K : Nat} (hK : K ≤ μ.length)
    {v : Nat × Nat → Int} (hv : Valid S μ v) (hlow : ∀ i, K ≤ i → pre v i K = 0) :
    Valid (rowBot S K) (tailList μ K) (botRows K v) where
  beyond i k h := by
    rw [rb_rows, length_tailList] at h
    show v (i + K, k + K) = 0
    rcases h with h | h
    · exact hv.beyond (i + K) (k + K) (Or.inl (by omega))
    · exact hv.beyond (i + K) (k + K) (Or.inr (by omega))
  nonneg i k := hv.nonneg (i + K) (k + K)
  rowsum i := by
    rw [length_tailList, rb_wd hS]
    show pre (botRows K v) i (μ.length - K) = _
    rw [pre_br, show μ.length - K + K = μ.length by omega, hlow (i + K) (by omega)]
    have r : pre v (i + K) μ.length = wd S (i + K) := hv.rowsum (i + K)
    rw [r]
    omega
  content k := by
    rw [rb_rows, getD_tailList]
    have e1 : rsum (fun i => v (i, k + K)) (S.rows + K) =
        rsum (fun i => v (i, k + K)) K + rsum (fun i => v (i + K, k + K)) S.rows :=
      rs_split (fun i => v (i, k + K)) K S.rows
    have e2 : rsum (fun i => v (i, k + K)) (S.rows + K) = rsum (fun i => v (i, k + K)) S.rows :=
      rs_trunc (fun x hx => hv.beyond x (k + K) (Or.inl hx)) _ (by omega)
    have e3 : rsum (fun i => v (i, k + K)) K = 0 :=
      rs_zero_of K (fun i hi => upper_zero hv (by omega))
    have e4 : rsum (fun i => botRows K v (i, k)) S.rows =
        rsum (fun i => v (i + K, k + K)) S.rows := rfl
    by_cases hk : k < μ.length - K
    · rw [if_pos hk, e4]
      have := hv.content (k + K)
      omega
    · rw [if_neg hk]
      exact rs_zero_of _ (fun i _ => hv.beyond (i + K) (k + K) (Or.inr (by omega)))
  ballot i k hi hk := by
    rw [length_tailList] at hk
    have b := ballot_all hv (i + K) (k + K) (by omega)
    have s1 : rsum (fun j => v (j, k + K + 1)) (i + K) =
        rsum (fun j => v (j, k + K + 1)) K + rsum (fun j => v (j + K, k + K + 1)) i :=
      rs_split (fun j => v (j, k + K + 1)) K i
    have s2 : rsum (fun j => v (j, k + K)) (i + K) =
        rsum (fun j => v (j, k + K)) K + rsum (fun j => v (j + K, k + K)) i :=
      rs_split (fun j => v (j, k + K)) K i
    have z1 : rsum (fun j => v (j, k + K + 1)) K = 0 :=
      rs_zero_of K (fun j hj => upper_zero hv (by omega))
    have z2 : rsum (fun j => v (j, k + K)) K = 0 :=
      rs_zero_of K (fun j hj => upper_zero hv (by omega))
    have e1 : rsum (fun j => botRows K v (j, k + 1)) i =
        rsum (fun j => v (j + K, k + K + 1)) i :=
      rs_congr i (fun j _ => by
        show v (j + K, k + 1 + K) = v (j + K, k + K + 1)
        rw [show k + 1 + K = k + K + 1 by omega])
    have e2 : rsum (fun j => botRows K v (j, k)) i = rsum (fun j => v (j + K, k + K)) i := rfl
    have e3 : botRows K v (i, k + 1) = v (i + K, k + K + 1) := by
      show v (i + K, k + 1 + K) = v (i + K, k + K + 1)
      rw [show k + 1 + K = k + K + 1 by omega]
    rw [e1, e2, e3]
    omega
  col i k hi hk := by
    rw [rb_rows] at hi
    rw [length_tailList] at hk
    rw [rb_inn hS, rb_inn hS]
    show (S.inn (i + 1 + K) : Int) + pre (botRows K v) (i + 1) (k + 1) ≤
      S.inn (i + K) + pre (botRows K v) i k
    rw [pre_br, pre_br, show k + 1 + K = k + K + 1 by omega, hlow (i + 1 + K) (by omega),
      hlow (i + K) (by omega), show i + 1 + K = i + K + 1 by omega]
    by_cases h : i + K + 1 < S.rows
    · have c := hv.col (i + K) (k + K) h (by omega)
      change (S.inn (i + K + 1) : Int) + pre v (i + K + 1) (k + K + 1) ≤
        S.inn (i + K) + pre v (i + K) (k + K) at c
      omega
    · rw [pre_beyond hv (show S.rows ≤ i + K + 1 by omega),
        inn_beyond hS (show S.rows ≤ i + K + 1 by omega)]
      have p := rs_nonneg (fun l => hv.nonneg (i + K) l) (k + K)
      change (0 : Int) ≤ pre v (i + K) (k + K) at p
      omega

/-! ## Gluing -/

theorem top_empty {S : Skew} (hS : Good S) {μ : List Nat} {K : Nat} {v₁ : Nat × Nat → Int}
    (h₁ : Valid (rowTop S K) (headList μ K) v₁) {i : Nat} (hi : K ≤ i) (l : Nat) :
    v₁ (i, l) = 0 :=
  empty_row h₁ (by rw [rt_wd hS, if_neg (by omega)]) l

theorem top_letters {K : Nat} {S : Skew} {μ : List Nat} {v₁ : Nat × Nat → Int}
    (h₁ : Valid (rowTop S K) (headList μ K) v₁) (i : Nat) {l : Nat} (hl : K ≤ l) :
    v₁ (i, l) = 0 :=
  h₁.beyond i l (Or.inr (by rw [length_headList]; exact hl))

theorem rg_eq_top {S : Skew} (hS : Good S) {μ : List Nat} {K : Nat} {v₁ v₂ : Nat × Nat → Int}
    (h₁ : Valid (rowTop S K) (headList μ K) v₁) {i l : Nat} (hl : l < K) :
    rglue K v₁ v₂ (i, l) = v₁ (i, l) := by
  by_cases hi : i < K
  · exact rg_lo hi
  · rw [rg_mid (by omega) hl, top_empty hS h₁ (by omega)]

theorem pre_top_full {S : Skew} {μ : List Nat} {K : Nat} {v₁ : Nat × Nat → Int}
    (h₁ : Valid (rowTop S K) (headList μ K) v₁) (i : Nat) {k : Nat} (hk : K ≤ k) :
    pre v₁ i k = wd (rowTop S K) i := by
  rw [← (show pre v₁ i K = wd (rowTop S K) i from by
    have := h₁.rowsum i
    rw [length_headList] at this
    exact this)]
  exact rs_trunc (fun x hx => top_letters h₁ i hx) k hk

theorem glue_rows_valid {S : Skew} (hS : Good S) {μ : List Nat} {K : Nat} (hK : K ≤ μ.length)
    (hR : K ≤ S.rows) (hμ : ∀ k, μ.getD (k + 1) 0 ≤ μ.getD k 0) {v₁ v₂ : Nat × Nat → Int}
    (h₁ : Valid (rowTop S K) (headList μ K) v₁) (h₂ : Valid (rowBot S K) (tailList μ K) v₂) :
    Valid S μ (rglue K v₁ v₂) where
  beyond i k h := by
    by_cases hi : i < K
    · rw [rg_lo hi]
      rcases h with h | h
      · omega
      · exact top_letters h₁ i (by omega)
    · by_cases hk : k < K
      · exact rg_mid (by omega) hk
      · rw [rg_hi (by omega) (by omega)]
        rcases h with h | h
        · have hw : wd (rowBot S K) (i - K) = 0 := by
            rw [rb_wd hS, show i - K + K = i by omega, wd_eq hS, out_beyond h, inn_beyond hS h]
            rfl
          exact empty_row h₂ hw (k - K)
        · exact h₂.beyond (i - K) (k - K) (Or.inr (by rw [length_tailList]; omega))
  nonneg i k := by
    by_cases hi : i < K
    · rw [rg_lo hi]; exact h₁.nonneg i k
    · by_cases hk : k < K
      · rw [rg_mid (by omega) hk]; exact Int.le_refl 0
      · rw [rg_hi (by omega) (by omega)]; exact h₂.nonneg _ _
  rowsum i := by
    show pre (rglue K v₁ v₂) i μ.length = wd S i
    by_cases hi : i < K
    · rw [pre_rg_lo K v₁ v₂ hi, pre_top_full h₁ i hK, rt_wd hS, if_pos hi]
    · have e := pre_rg_hi K v₁ v₂ (show K ≤ i by omega) (μ.length - K)
      rw [show μ.length - K + K = μ.length by omega] at e
      rw [e]
      have r := h₂.rowsum (i - K)
      rw [length_tailList, rb_wd hS, show i - K + K = i by omega] at r
      exact r
  content k := by
    by_cases hk : k < K
    · have t := h₁.content k
      rw [rt_rows, getD_headList, if_pos hk] at t
      exact (rs_congr _ (fun i _ => rg_eq_top hS h₁ hk)).trans t
    · have u := h₂.content (k - K)
      rw [rb_rows, getD_tailList] at u
      have e1 : rsum (fun i => rglue K v₁ v₂ (i, k)) (S.rows - K + K) =
          rsum (fun i => rglue K v₁ v₂ (i, k)) K +
            rsum (fun i => rglue K v₁ v₂ (i + K, k)) (S.rows - K) :=
        rs_split (fun i => rglue K v₁ v₂ (i, k)) K (S.rows - K)
      rw [show S.rows - K + K = S.rows by omega] at e1
      have e2 : rsum (fun i => rglue K v₁ v₂ (i, k)) K = 0 :=
        rs_zero_of K (fun i hi => by rw [rg_lo hi]; exact top_letters h₁ i (by omega))
      have e3 : rsum (fun i => rglue K v₁ v₂ (i + K, k)) (S.rows - K) =
          rsum (fun i => v₂ (i, k - K)) (S.rows - K) :=
        rs_congr _ (fun i _ => by rw [rg_hi (by omega) (by omega), Nat.add_sub_cancel])
      have e4 : rsum (fun i => v₂ (i, k - K)) S.rows =
          rsum (fun i => v₂ (i, k - K)) (S.rows - K) :=
        rs_trunc (fun x hx => empty_row h₂ (by
          rw [rb_wd hS, wd_eq hS, out_beyond (show S.rows ≤ x + K by omega),
            inn_beyond hS (show S.rows ≤ x + K by omega)]
          rfl) (k - K)) S.rows (by omega)
      rw [e1, e2, e3, ← e4]
      by_cases hk' : k < μ.length
      · rw [if_pos (by omega), show k - K + K = k by omega] at u
        rw [u]
        omega
      · rw [if_neg (by omega)] at u
        rw [u, getD_beyond (by omega)]
        omega
  ballot i k hi hk := by
    by_cases c1 : k + 1 < K
    · have b := ballot_all h₁ i k (by rw [length_headList]; exact c1)
      rw [rs_congr i (fun j _ => (rg_eq_top hS h₁ c1 : rglue K v₁ v₂ (j, k + 1) = v₁ (j, k + 1))),
        rs_congr i (fun j _ => (rg_eq_top hS h₁ (show k < K by omega) :
          rglue K v₁ v₂ (j, k) = v₁ (j, k))),
        (rg_eq_top hS h₁ c1 : rglue K v₁ v₂ (i, k + 1) = v₁ (i, k + 1))]
      exact b
    · by_cases c2 : K ≤ k
      · -- both letters in the bottom part
        by_cases hiK : K ≤ i
        · have b := ballot_all h₂ (i - K) (k - K) (by rw [length_tailList]; omega)
          have s : ∀ l, K ≤ l → ∀ m, K ≤ m →
              rsum (fun j => rglue K v₁ v₂ (j, l)) m = rsum (fun j => v₂ (j, l - K)) (m - K) := by
            intro l hl m hm
            have e1 : rsum (fun j => rglue K v₁ v₂ (j, l)) (m - K + K) =
                rsum (fun j => rglue K v₁ v₂ (j, l)) K +
                  rsum (fun j => rglue K v₁ v₂ (j + K, l)) (m - K) :=
              rs_split (fun j => rglue K v₁ v₂ (j, l)) K (m - K)
            rw [show m - K + K = m by omega] at e1
            have z : rsum (fun j => rglue K v₁ v₂ (j, l)) K = 0 :=
              rs_zero_of K (fun j hj => by rw [rg_lo hj]; exact top_letters h₁ j hl)
            have w : rsum (fun j => rglue K v₁ v₂ (j + K, l)) (m - K) =
                rsum (fun j => v₂ (j, l - K)) (m - K) :=
              rs_congr (m - K) (fun j _ => by
                rw [rg_hi (show K ≤ j + K by omega) hl, Nat.add_sub_cancel])
            rw [e1, z, w]
            omega
          rw [s (k + 1) (by omega) i hiK, s k c2 i hiK, rg_hi hiK (by omega),
            show k + 1 - K = k - K + 1 by omega]
          exact b
        · have z1 : rsum (fun j => rglue K v₁ v₂ (j, k + 1)) i = 0 :=
            rs_zero_of i (fun j hj => by
              rw [rg_lo (show j < K by omega)]; exact top_letters h₁ j (by omega))
          have z0 : rsum (fun j => rglue K v₁ v₂ (j, k)) i = 0 :=
            rs_zero_of i (fun j hj => by
              rw [rg_lo (show j < K by omega)]; exact top_letters h₁ j (by omega))
          rw [z1, z0, rg_lo (show i < K by omega), top_letters h₁ i (show K ≤ k + 1 by omega)]
          omega
      · -- the cross pair: letter K - 1 on top, letter K below
        have hk1 : k + 1 = K := by omega
        have rhs : rsum (fun j => rglue K v₁ v₂ (j, k)) i = rsum (fun j => v₁ (j, k)) i :=
          rs_congr i (fun j _ => rg_eq_top hS h₁ (by omega))
        rw [rhs]
        by_cases hiK : K ≤ i
        · have e1 : rsum (fun j => rglue K v₁ v₂ (j, k + 1)) (i - K + K) =
              rsum (fun j => rglue K v₁ v₂ (j, k + 1)) K +
                rsum (fun j => rglue K v₁ v₂ (j + K, k + 1)) (i - K) :=
            rs_split (fun j => rglue K v₁ v₂ (j, k + 1)) K (i - K)
          rw [show i - K + K = i by omega] at e1
          have e2 : rsum (fun j => rglue K v₁ v₂ (j, k + 1)) K = 0 :=
            rs_zero_of K (fun j hj => by rw [rg_lo hj]; exact top_letters h₁ j (by omega))
          have e3 : rsum (fun j => rglue K v₁ v₂ (j + K, k + 1)) (i - K) =
              rsum (fun j => v₂ (j, 0)) (i - K) :=
            rs_congr _ (fun j _ => by
              rw [rg_hi (show K ≤ j + K by omega) (by omega), Nat.add_sub_cancel,
                show k + 1 - K = 0 by omega])
          have e4 : rglue K v₁ v₂ (i, k + 1) = v₂ (i - K, 0) := by
            rw [rg_hi hiK (by omega), show k + 1 - K = 0 by omega]
          have p2 := partial_le_content h₂ (i - K + 1) 0
          rw [getD_tailList] at p2
          change rsum (fun j => v₂ (j, 0)) (i - K) + v₂ (i - K, 0) ≤ _ at p2
          have q1 : rsum (fun j => v₁ (j, k)) i = rsum (fun j => v₁ (j, k)) S.rows := by
            rw [rs_trunc (f := fun j => v₁ (j, k)) (m := K) (fun x hx => top_empty hS h₁ hx k)
                i hiK,
              rs_trunc (f := fun j => v₁ (j, k)) (m := K) (fun x hx => top_empty hS h₁ hx k)
                S.rows hR]
          have c1' := h₁.content k
          rw [rt_rows, getD_headList, if_pos (show k < K by omega)] at c1'
          have mono := hμ k
          rw [hk1] at mono
          rw [e1, e2, e3, e4, q1, c1']
          by_cases hl : 0 < μ.length - K
          · rw [if_pos hl, Nat.zero_add] at p2
            have : ((μ.getD K 0 : Nat) : Int) ≤ ((μ.getD k 0 : Nat) : Int) := by
              exact_mod_cast mono
            omega
          · rw [if_neg hl] at p2
            change rsum (fun j => v₂ (j, 0)) (i - K) + v₂ (i - K, 0) ≤ ((0 : Nat) : Int) at p2
            omega
        · have z : rsum (fun j => rglue K v₁ v₂ (j, k + 1)) i = 0 :=
            rs_zero_of i (fun j hj => by
              rw [rg_lo (show j < K by omega)]; exact top_letters h₁ j (by omega))
          rw [z, rg_lo (show i < K by omega), top_letters h₁ i (show K ≤ k + 1 by omega)]
          have := rs_nonneg (fun j => h₁.nonneg j k) i
          omega
  col i k hi hk := by
    show (S.inn (i + 1) : Int) + pre (rglue K v₁ v₂) (i + 1) (k + 1) ≤
      S.inn i + pre (rglue K v₁ v₂) i k
    by_cases hA : i + 1 < K
    · rw [pre_rg_lo K v₁ v₂ hA, pre_rg_lo K v₁ v₂ (show i < K by omega)]
      by_cases hk' : k < K
      · have c := h₁.col i k (by rw [rt_rows]; exact hi) (by rw [length_headList]; exact hk')
        rw [rt_inn hS, rt_inn hS, if_pos hA, if_pos (show i < K by omega)] at c
        exact c
      · rw [pre_top_full h₁ (i + 1) (show K ≤ k + 1 by omega),
          pre_top_full h₁ i (show K ≤ k by omega), rt_wd hS, rt_wd hS, if_pos hA,
          if_pos (show i < K by omega), wd_eq hS, wd_eq hS]
        have := hS.out_anti i
        omega
    · by_cases hB : i < K
      · -- row i on top, row i + 1 = K below
        have hiK : i + 1 = K := by omega
        have inn1 := hS.inn_anti i
        rw [pre_rg_lo K v₁ v₂ hB]
        by_cases hk' : k + 1 ≤ K
        · rw [pre_rg_mid K v₁ v₂ (show K ≤ i + 1 by omega) (k + 1) hk']
          have := rs_nonneg (fun l => h₁.nonneg i l) k
          change (0 : Int) ≤ pre v₁ i k at this
          omega
        · have e := pre_rg_hi K v₁ v₂ (show K ≤ i + 1 by omega) (k + 1 - K)
          rw [show k + 1 - K + K = k + 1 by omega, show i + 1 - K = 0 by omega] at e
          rw [e, pre_top_full h₁ i (show K ≤ k by omega), rt_wd hS, if_pos hB, wd_eq hS, hiK]
          have w := pre_le_width h₂ 0 (show k + 1 - K ≤ (tailList μ K).length by
            rw [length_tailList]; omega)
          rw [rb_wd hS, Nat.zero_add, wd_eq hS] at w
          have o1 : S.out K ≤ S.out i := by rw [← hiK]; exact hS.out_anti i
          omega
      · -- both rows below
        by_cases hk' : k + 1 ≤ K
        · rw [pre_rg_mid K v₁ v₂ (show K ≤ i + 1 by omega) (k + 1) hk',
            pre_rg_mid K v₁ v₂ (show K ≤ i by omega) k (by omega)]
          have := hS.inn_anti i
          omega
        · have e1 := pre_rg_hi K v₁ v₂ (show K ≤ i + 1 by omega) (k + 1 - K)
          rw [show k + 1 - K + K = k + 1 by omega, show i + 1 - K = i - K + 1 by omega] at e1
          have e0 := pre_rg_hi K v₁ v₂ (show K ≤ i by omega) (k - K)
          rw [show k - K + K = k by omega] at e0
          rw [e1, e0]
          have c := h₂.col (i - K) (k - K) (by rw [rb_rows]; omega)
            (by rw [length_tailList]; omega)
          rw [rb_inn hS, rb_inn hS, show i - K + 1 + K = i + 1 by omega,
            show i - K + K = i by omega] at c
          change (S.inn (i + 1) : Int) + pre v₂ (i - K + 1) (k - K + 1) ≤
            S.inn i + pre v₂ (i - K) (k - K) at c
          rw [show k + 1 - K = k - K + 1 by omega]
          exact c

/-! ## The bijection and the count -/

theorem rglue_split {S : Skew} {μ : List Nat} {K : Nat} {v : Nat × Nat → Int}
    (hv : Valid S μ v) (hlow : ∀ i, K ≤ i → pre v i K = 0) :
    rglue K (topRows K v) (botRows K v) = v := by
  funext p
  rcases p with ⟨i, k⟩
  by_cases hi : i < K
  · rw [rg_lo hi, tr_lo hi]
  · by_cases hk : k < K
    · rw [rg_mid (by omega) hk,
        entry_zero_of_pre (fun l => hv.nonneg i l) (hlow i (by omega)) hk]
    · rw [rg_hi (by omega) (by omega)]
      show v (i - K + K, k - K + K) = v (i, k)
      rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]

theorem top_rglue {S : Skew} (hS : Good S) {μ : List Nat} {K : Nat} {v₁ v₂ : Nat × Nat → Int}
    (h₁ : Valid (rowTop S K) (headList μ K) v₁) : topRows K (rglue K v₁ v₂) = v₁ := by
  funext p
  rcases p with ⟨i, k⟩
  by_cases hi : i < K
  · rw [tr_lo hi, rg_lo hi]
  · rw [tr_hi (by omega), top_empty hS h₁ (by omega)]

theorem bot_rglue (K : Nat) (v₁ v₂ : Nat × Nat → Int) : botRows K (rglue K v₁ v₂) = v₂ := by
  funext p
  rcases p with ⟨i, k⟩
  show rglue K v₁ v₂ (i + K, k + K) = v₂ (i, k)
  rw [rg_hi (by omega) (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel]

/-- **Row-cut bijection.** -/
theorem rowcut_bijection {S : Skew} (hS : Good S) {μ : List Nat} {K : Nat} (hK : K ≤ μ.length)
    (hR : K ≤ S.rows) (hμ : ∀ k, μ.getD (k + 1) 0 ≤ μ.getD k 0) (hC : RowCut S μ K) :
    (∀ v, Valid S μ v → Valid (rowTop S K) (headList μ K) (topRows K v) ∧
        Valid (rowBot S K) (tailList μ K) (botRows K v) ∧
        rglue K (topRows K v) (botRows K v) = v) ∧
    (∀ v₁ v₂, Valid (rowTop S K) (headList μ K) v₁ → Valid (rowBot S K) (tailList μ K) v₂ →
        Valid S μ (rglue K v₁ v₂) ∧ topRows K (rglue K v₁ v₂) = v₁ ∧
        botRows K (rglue K v₁ v₂) = v₂) :=
  ⟨fun _ hv => ⟨top_rows_valid hS hK hv (fun _ hi => rowcut_low hv hK hC hi),
      bot_rows_valid hS hK hv (fun _ hi => rowcut_low hv hK hC hi),
      rglue_split hv (fun _ hi => rowcut_low hv hK hC hi)⟩,
   fun _ _ h₁ h₂ => ⟨glue_rows_valid hS hK hR hμ h₁ h₂, top_rglue hS h₁, bot_rglue K _ _⟩⟩

/-- **Counts multiply across a row cut.** -/
theorem rowcut_count {S : Skew} (hS : Good S) {μ : List Nat} {K : Nat} (hK : K ≤ μ.length)
    (hR : K ≤ S.rows) (hμ : ∀ k, μ.getD (k + 1) 0 ≤ μ.getD k 0) (hC : RowCut S μ K) {a b : Nat}
    (ha : HasCount {w : Nat × Nat → Int // Valid (rowTop S K) (headList μ K) w} a)
    (hb : HasCount {w : Nat × Nat → Int // Valid (rowBot S K) (tailList μ K) w} b) :
    HasCount {v : Nat × Nat → Int // Valid S μ v} (a * b) := by
  have bij := rowcut_bijection hS hK hR hμ hC
  refine count_of_bijection
    (fun p => ⟨rglue K p.1.val p.2.val, (bij.2 _ _ p.1.property p.2.property).1⟩) ?_ ?_
    (count_prod ha hb)
  · rintro ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩ e
    have e' := congrArg (fun w : {v : Nat × Nat → Int // Valid S μ v} =>
      (topRows K w.val, botRows K w.val)) e
    dsimp only at e'
    rw [(bij.2 _ _ hx1 hx2).2.1, (bij.2 _ _ hx1 hx2).2.2, (bij.2 _ _ hy1 hy2).2.1,
      (bij.2 _ _ hy1 hy2).2.2] at e'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    rfl
  · intro v
    obtain ⟨h1, h2, h3⟩ := bij.1 v.val v.property
    exact ⟨(⟨topRows K v.val, h1⟩, ⟨botRows K v.val, h2⟩), Subtype.ext h3⟩

end ArraysWindow

#print axioms ArraysWindow.upper_zero
#print axioms ArraysWindow.glue_rows_valid
#print axioms ArraysWindow.rowcut_bijection
#print axioms ArraysWindow.rowcut_count
