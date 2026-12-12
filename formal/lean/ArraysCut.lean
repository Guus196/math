import ArraysBridge

/-!
# Full-cut factorization of LR arrays (day 12, `arrays`)

For a good skew shape `S`, a content list `μ` and `K ≤ μ.length`, the cut condition
`Cut S μ K` says that the first `K` letters have exactly as many entries as there are cells of
depth `< K`: `Σ_{l<K} μ_l = Σ_{l<K} ρ_l` (the maximum allowed by column strictness,
`prefix_le_cap`). Then every LR array splits uniquely into

* an LR array of the top shape `cap(·, K) / λ` (`topShape`) with content `μ_0, …, μ_{K-1}`
  (`headList`), and
* an LR array of the bottom shape `ν / cap(·, K)` (`botShape`) with content
  `μ_K, μ_{K+1}, …` (`tailList`),

and every such pair glues to an LR array of `S` (`cut_bijection`). The only condition linking
the two parts, the lattice condition between letters `K` and `K + 1`, holds automatically
(`cross_ballot`): a letter `K + 1` in row `s + 1` sits directly under a letter `K` of row `s`.
Hence the counts multiply (`cut_count`).
-/

namespace ArraysWindow

open GeneralLR (Skew dilate)
open TwoLetter (Good wd rsum)
open TwoLetterStretch (base scaled)
open AnyContent (Valid)
open HiveEhrhart (HasCount count_of_bijection count_unique)

/-! ## Counting products -/

/-- Product of counts (same proof as the private `EhrhartCells.count_prod`). -/
theorem count_prod {α β : Type} {a b : Nat}
    (left : HasCount α a) (right : HasCount β b) : HasCount (α × β) (a * b) := by
  obtain ⟨xs, xd, xc, xl⟩ := left
  obtain ⟨ys, yd, yc, yl⟩ := right
  let ps := xs.flatMap (fun x => ys.map (Prod.mk x))
  refine ⟨ps, ?_, ?_, ?_⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => List.pairwise_map.mpr (yd.imp (fun ne eq => ne (congrArg Prod.snd eq))), ?_⟩
    apply xd.imp
    intro x x' ne p hp q hq same
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨y', _, rfl⟩ := List.mem_map.mp hq
    exact ne (congrArg Prod.fst same)
  · intro p
    exact List.mem_flatMap.mpr ⟨p.1, xc p.1, List.mem_map.mpr ⟨p.2, yc p.2, rfl⟩⟩
  · simp [ps, List.length_flatMap, List.map_const', xl, yl]

/-! ## Lists -/

theorem getD_beyond {μ : List Nat} {k : Nat} (h : μ.length ≤ k) : μ.getD k 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

theorem getD_ofFn_fun {m : Nat} (f : Nat → Nat) (i : Nat) :
    (List.ofFn (fun l : Fin m => f l)).getD i 0 = if i < m then f i else 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < m
  · rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact h), if_pos h]
    simp
  · rw [List.getElem?_eq_none (by rw [List.length_ofFn]; omega), if_neg h]
    rfl

/-- The first `K` letters. -/
def headList (μ : List Nat) (K : Nat) : List Nat := List.ofFn (fun l : Fin K => μ.getD l 0)

/-- The letters from index `K` on, re-indexed from `0`. -/
def tailList (μ : List Nat) (K : Nat) : List Nat :=
  List.ofFn (fun l : Fin (μ.length - K) => μ.getD (l + K) 0)

theorem length_headList (μ : List Nat) (K : Nat) : (headList μ K).length = K := by
  simp [headList]

theorem length_tailList (μ : List Nat) (K : Nat) : (tailList μ K).length = μ.length - K := by
  simp [tailList]

theorem getD_headList (μ : List Nat) (K l : Nat) :
    (headList μ K).getD l 0 = if l < K then μ.getD l 0 else 0 :=
  getD_ofFn_fun (fun x => μ.getD x 0) l

theorem getD_tailList (μ : List Nat) (K l : Nat) :
    (tailList μ K).getD l 0 = if l < μ.length - K then μ.getD (l + K) 0 else 0 :=
  getD_ofFn_fun (fun x => μ.getD (x + K) 0) l

/-! ## The two shapes of a cut -/

/-- Cells of depth `< K`. -/
def topShape (S : Skew) (K : Nat) : Skew := ⟨capList S K, S.inner⟩

/-- Cells of depth `≥ K`. -/
def botShape (S : Skew) (K : Nat) : Skew := ⟨S.outer, capList S K⟩

theorem top_rows (S : Skew) (K : Nat) : (topShape S K).rows = S.rows := length_capList S K
theorem top_out (S : Skew) (K i : Nat) : (topShape S K).out i = cap S i K := getD_capList S K i
theorem top_inn (S : Skew) (K i : Nat) : (topShape S K).inn i = S.inn i := rfl
theorem bot_rows (S : Skew) (K : Nat) : (botShape S K).rows = S.rows := rfl
theorem bot_out (S : Skew) (K i : Nat) : (botShape S K).out i = S.out i := rfl
theorem bot_inn (S : Skew) (K i : Nat) : (botShape S K).inn i = cap S i K := getD_capList S K i

theorem top_good {S : Skew} (hS : Good S) (K : Nat) : Good (topShape S K) where
  inn_anti i := by rw [top_inn, top_inn]; exact hS.inn_anti i
  out_anti i := by rw [top_out, top_out]; exact cap_down hS i K
  inn_le i := by rw [top_inn, top_out]; exact inn_le_cap hS i K

theorem bot_good {S : Skew} (hS : Good S) (K : Nat) : Good (botShape S K) where
  inn_anti i := by rw [bot_inn, bot_inn]; exact cap_down hS i K
  out_anti i := by rw [bot_out, bot_out]; exact hS.out_anti i
  inn_le i := by rw [bot_inn, bot_out]; exact cap_le_out S i K

/-! ## The cut condition -/

/-- **Full cut at `K`**: the first `K` letters fill all cells of depth `< K`. -/
def Cut (S : Skew) (μ : List Nat) (K : Nat) : Prop :=
  rsum (fun l => (μ.getD l 0 : Int)) K = rsum (fun l => depthCount S l) K

theorem cut_prefix {S : Skew} (hS : Good S) {μ : List Nat} {K : Nat} (hK : K ≤ μ.length)
    (hC : Cut S μ K) {v : Nat × Nat → Int} (hv : Valid S μ v) (i : Nat) :
    pre v i K = (cap S i K : Int) - S.inn i := by
  by_cases hi : i < S.rows
  · have hsum : rsum (fun i => pre v i K) S.rows =
        rsum (fun i => (cap S i K : Int) - S.inn i) S.rows := by
      rw [total_pre hv, total_cap hS, hC]
    exact rs_eq_of_le S.rows (fun i _ => prefix_le_cap hS hv K hK i) hsum i hi
  · rw [pre_beyond hv (by omega), cap_beyond (by omega), inn_beyond hS (by omega)]
    omega

/-! ## Splitting and gluing arrays -/

def lowPart (K : Nat) (v : Nat × Nat → Int) : Nat × Nat → Int :=
  fun p => if p.2 < K then v p else 0

def highPart (K : Nat) (v : Nat × Nat → Int) : Nat × Nat → Int :=
  fun p => v (p.1, p.2 + K)

def glue (K : Nat) (v₁ v₂ : Nat × Nat → Int) : Nat × Nat → Int :=
  fun p => if p.2 < K then v₁ p else v₂ (p.1, p.2 - K)

theorem low_lo {K : Nat} {v : Nat × Nat → Int} {i k : Nat} (h : k < K) :
    lowPart K v (i, k) = v (i, k) := if_pos h

theorem low_hi {K : Nat} {v : Nat × Nat → Int} {i k : Nat} (h : K ≤ k) :
    lowPart K v (i, k) = 0 := if_neg (Nat.not_lt.mpr h)

theorem glue_lo {K : Nat} {v₁ v₂ : Nat × Nat → Int} {i k : Nat} (h : k < K) :
    glue K v₁ v₂ (i, k) = v₁ (i, k) := if_pos h

theorem glue_hi {K : Nat} {v₁ v₂ : Nat × Nat → Int} {i k : Nat} (h : K ≤ k) :
    glue K v₁ v₂ (i, k) = v₂ (i, k - K) := if_neg (Nat.not_lt.mpr h)

theorem pre_low (K : Nat) (v : Nat × Nat → Int) (i : Nat) :
    ∀ k, k ≤ K → pre (lowPart K v) i k = pre v i k
  | 0, _ => rfl
  | k + 1, h => by
    rw [pre_succ, pre_succ, pre_low K v i k (by omega), low_lo (by omega)]

theorem pre_high (K : Nat) (v : Nat × Nat → Int) (i : Nat) :
    ∀ k, pre (highPart K v) i k = pre v i (k + K) - pre v i K
  | 0 => by
    rw [Nat.zero_add]
    show (0 : Int) = pre v i K - pre v i K
    omega
  | k + 1 => by
    rw [pre_succ, pre_high K v i k, show k + 1 + K = k + K + 1 by omega, pre_succ]
    show pre v i (k + K) - pre v i K + v (i, k + K) = pre v i (k + K) + v (i, k + K) - pre v i K
    omega

theorem pre_glue_low (K : Nat) (v₁ v₂ : Nat × Nat → Int) (i : Nat) :
    ∀ k, k ≤ K → pre (glue K v₁ v₂) i k = pre v₁ i k
  | 0, _ => rfl
  | k + 1, h => by
    rw [pre_succ, pre_succ, pre_glue_low K v₁ v₂ i k (by omega), glue_lo (by omega)]

theorem pre_glue_high (K : Nat) (v₁ v₂ : Nat × Nat → Int) (i : Nat) :
    ∀ k, pre (glue K v₁ v₂) i (k + K) = pre v₁ i K + pre v₂ i k
  | 0 => by
    rw [Nat.zero_add, pre_glue_low K v₁ v₂ i K (Nat.le_refl K)]
    show pre v₁ i K = pre v₁ i K + 0
    omega
  | k + 1 => by
    rw [show k + 1 + K = k + K + 1 by omega, pre_succ, pre_glue_high K v₁ v₂ i k, pre_succ,
      glue_hi (by omega), show k + K - K = k by omega]
    omega

/-! ## The two parts of a valid array are valid -/

theorem low_valid {S : Skew} (hS : Good S) {μ : List Nat} {K : Nat} (hK : K ≤ μ.length)
    {v : Nat × Nat → Int} (hv : Valid S μ v)
    (hc : ∀ i, pre v i K = (cap S i K : Int) - S.inn i) :
    Valid (topShape S K) (headList μ K) (lowPart K v) where
  beyond i k h := by
    rw [top_rows, length_headList] at h
    by_cases hk : k < K
    · rw [low_lo hk]
      rcases h with h | h
      · exact hv.beyond i k (Or.inl h)
      · omega
    · exact low_hi (by omega)
  nonneg i k := by
    by_cases hk : k < K
    · rw [low_lo hk]; exact hv.nonneg i k
    · rw [low_hi (by omega)]; exact Int.le_refl 0
  rowsum i := by
    rw [length_headList, wd_eq (top_good hS K), top_out, top_inn]
    show pre (lowPart K v) i K = _
    rw [pre_low K v i K (Nat.le_refl K), hc i]
  content k := by
    rw [top_rows, getD_headList]
    by_cases hk : k < K
    · rw [if_pos hk]
      exact (rs_congr _ (fun i _ => low_lo hk)).trans (hv.content k)
    · rw [if_neg hk]
      exact rs_zero_of _ (fun i _ => low_hi (by omega))
  ballot i k hi hk := by
    rw [top_rows] at hi
    rw [length_headList] at hk
    rw [rs_congr i (fun j _ => (low_lo (show k + 1 < K by omega) : lowPart K v (j, k + 1) = _)),
      rs_congr i (fun j _ => (low_lo (show k < K by omega) : lowPart K v (j, k) = _)),
      low_lo (show k + 1 < K by omega)]
    exact hv.ballot i k hi (by omega)
  col i k hi hk := by
    rw [top_rows] at hi
    rw [length_headList] at hk
    rw [top_inn, top_inn]
    show (S.inn (i + 1) : Int) + pre (lowPart K v) (i + 1) (k + 1) ≤
      S.inn i + pre (lowPart K v) i k
    rw [pre_low K v (i + 1) (k + 1) (by omega), pre_low K v i k (by omega)]
    exact hv.col i k hi (by omega)

theorem high_valid {S : Skew} (hS : Good S) {μ : List Nat} {K : Nat} (hK : K ≤ μ.length)
    {v : Nat × Nat → Int} (hv : Valid S μ v)
    (hc : ∀ i, pre v i K = (cap S i K : Int) - S.inn i) :
    Valid (botShape S K) (tailList μ K) (highPart K v) where
  beyond i k h := by
    rw [bot_rows, length_tailList] at h
    show v (i, k + K) = 0
    rcases h with h | h
    · exact hv.beyond i (k + K) (Or.inl h)
    · exact hv.beyond i (k + K) (Or.inr (by omega))
  nonneg i k := hv.nonneg i (k + K)
  rowsum i := by
    rw [length_tailList, wd_eq (bot_good hS K), bot_out, bot_inn]
    show pre (highPart K v) i (μ.length - K) = _
    have r : pre v i μ.length = (S.out i : Int) - S.inn i := by
      rw [← wd_eq hS]
      exact hv.rowsum i
    rw [pre_high, show μ.length - K + K = μ.length by omega, hc i, r]
    omega
  content k := by
    rw [bot_rows, getD_tailList]
    by_cases hk : k < μ.length - K
    · rw [if_pos hk]
      exact hv.content (k + K)
    · rw [if_neg hk]
      exact rs_zero_of _ (fun i _ => hv.beyond i (k + K) (Or.inr (by omega)))
  ballot i k hi hk := by
    rw [bot_rows] at hi
    rw [length_tailList] at hk
    have := hv.ballot i (k + K) hi (by omega)
    rw [show k + K + 1 = k + 1 + K by omega] at this
    exact this
  col i k hi hk := by
    rw [bot_rows] at hi
    rw [length_tailList] at hk
    rw [bot_inn, bot_inn]
    show (cap S (i + 1) K : Int) + pre (highPart K v) (i + 1) (k + 1) ≤
      cap S i K + pre (highPart K v) i k
    rw [pre_high, pre_high, show k + 1 + K = k + K + 1 by omega, hc (i + 1), hc i]
    have := hv.col i (k + K) hi (by omega)
    change (S.inn (i + 1) : Int) + pre v (i + 1) (k + K + 1) ≤ S.inn i + pre v i (k + K) at this
    omega

/-! ## Gluing: the lattice condition across the cut -/

theorem cross_cap {S : Skew} (s K' : Nat) (x : Int)
    (h1 : x + cap S (s + 1) (K' + 1) ≤ cap S s (K' + 1))
    (h2 : x + cap S (s + 1) (K' + 1) ≤ S.out (s + 1)) :
    x + cap (topShape S (K' + 1)) s K' ≤ cap S s (K' + 1) := by
  by_cases h : K' ≤ s
  · rw [cap_of_le h, top_out, top_inn]
    rw [cap_of_le (show K' + 1 ≤ s + 1 by omega), show s + 1 - (K' + 1) = s - K' by omega]
      at h1 h2
    omega
  · rw [cap_of_lt (show s < K' by omega), top_out]
    rw [cap_of_lt (show s + 1 < K' + 1 by omega)] at h2
    omega

theorem cross_row {S : Skew} (hS : Good S) {μ : List Nat} {K' : Nat}
    {v₁ v₂ : Nat × Nat → Int} (h₁ : Valid (topShape S (K' + 1)) (headList μ (K' + 1)) v₁)
    (h₂ : Valid (botShape S (K' + 1)) (tailList μ (K' + 1)) v₂) (s : Nat) :
    v₂ (s + 1, 0) ≤ v₁ (s, K') := by
  have n1 := h₁.nonneg s K'
  by_cases hl : 0 < μ.length - (K' + 1)
  · by_cases hs : s + 1 < S.rows
    · have c := h₂.col s 0 (by rw [bot_rows]; exact hs) (by rw [length_tailList]; exact hl)
      rw [bot_inn, bot_inn] at c
      have e1 : rsum (fun l => v₂ (s + 1, l)) (0 + 1) = v₂ (s + 1, 0) := rsum_one _
      have e0 : rsum (fun l => v₂ (s, l)) 0 = 0 := rfl
      rw [e1, e0] at c
      have w := pre_le_width h₂ (s + 1) (show 1 ≤ (tailList μ (K' + 1)).length by
        rw [length_tailList]; omega)
      rw [wd_eq (bot_good hS _), bot_out, bot_inn] at w
      have e2 : pre v₂ (s + 1) 1 = v₂ (s + 1, 0) := rsum_one _
      rw [e2] at w
      have t1 := prefix_le_cap (top_good hS (K' + 1)) h₁ K'
        (by rw [length_headList]; omega) s
      rw [top_inn] at t1
      have t2 := h₁.rowsum s
      rw [length_headList, wd_eq (top_good hS _), top_out, top_inn] at t2
      have e3 : rsum (fun k => v₁ (s, k)) (K' + 1) = pre v₁ s K' + v₁ (s, K') := rfl
      have cc := cross_cap (S := S) s K' (v₂ (s + 1, 0)) (by omega) (by omega)
      omega
    · rw [h₂.beyond (s + 1) 0 (Or.inl (by rw [bot_rows]; omega))]
      exact n1
  · rw [h₂.beyond (s + 1) 0 (Or.inr (by rw [length_tailList]; omega))]
    exact n1

theorem cross_zero {S : Skew} (hS : Good S) {μ : List Nat} {K' : Nat}
    {v₂ : Nat × Nat → Int} (h₂ : Valid (botShape S (K' + 1)) (tailList μ (K' + 1)) v₂) :
    v₂ (0, 0) = 0 := by
  by_cases hl : 0 < μ.length - (K' + 1)
  · have w := pre_le_width h₂ 0 (show 1 ≤ (tailList μ (K' + 1)).length by
      rw [length_tailList]; omega)
    rw [wd_eq (bot_good hS _), bot_out, bot_inn, cap_of_lt (show 0 < K' + 1 by omega)] at w
    have e : pre v₂ 0 1 = v₂ (0, 0) := rsum_one _
    have := h₂.nonneg 0 0
    omega
  · exact h₂.beyond 0 0 (Or.inr (by rw [length_tailList]; omega))

/-- **Lattice condition across the cut.** -/
theorem cross_ballot {S : Skew} (hS : Good S) {μ : List Nat} {K' : Nat}
    {v₁ v₂ : Nat × Nat → Int} (h₁ : Valid (topShape S (K' + 1)) (headList μ (K' + 1)) v₁)
    (h₂ : Valid (botShape S (K' + 1)) (tailList μ (K' + 1)) v₂) (i : Nat) :
    rsum (fun j => v₂ (j, 0)) i + v₂ (i, 0) ≤ rsum (fun j => v₁ (j, K')) i := by
  have e : rsum (fun j => v₂ (j, 0)) i + v₂ (i, 0) = rsum (fun j => v₂ (j, 0)) (i + 1) := rfl
  rw [e, rs_shift, cross_zero hS h₂]
  have := rs_le i (fun j _ => cross_row hS h₁ h₂ j)
  omega

theorem glue_valid {S : Skew} (hS : Good S) {μ : List Nat} {K : Nat} (hK : K ≤ μ.length)
    {v₁ v₂ : Nat × Nat → Int} (h₁ : Valid (topShape S K) (headList μ K) v₁)
    (h₂ : Valid (botShape S K) (tailList μ K) v₂) : Valid S μ (glue K v₁ v₂) where
  beyond i k h := by
    by_cases hk : k < K
    · rw [glue_lo hk]
      rcases h with h | h
      · exact h₁.beyond i k (Or.inl (by rw [top_rows]; exact h))
      · omega
    · rw [glue_hi (by omega)]
      rcases h with h | h
      · exact h₂.beyond i (k - K) (Or.inl (by rw [bot_rows]; exact h))
      · exact h₂.beyond i (k - K) (Or.inr (by rw [length_tailList]; omega))
  nonneg i k := by
    by_cases hk : k < K
    · rw [glue_lo hk]; exact h₁.nonneg i k
    · rw [glue_hi (by omega)]; exact h₂.nonneg i (k - K)
  rowsum i := by
    show pre (glue K v₁ v₂) i μ.length = wd S i
    have t := h₁.rowsum i
    rw [length_headList, wd_eq (top_good hS K), top_out, top_inn] at t
    have u := h₂.rowsum i
    rw [length_tailList, wd_eq (bot_good hS K), bot_out, bot_inn] at u
    have e := pre_glue_high K v₁ v₂ i (μ.length - K)
    rw [show μ.length - K + K = μ.length by omega] at e
    rw [e, wd_eq hS]
    change pre v₁ i K = _ at t
    change pre v₂ i (μ.length - K) = _ at u
    omega
  content k := by
    by_cases hk : k < K
    · have t := h₁.content k
      rw [top_rows, getD_headList, if_pos hk] at t
      exact (rs_congr _ (fun i _ => glue_lo hk)).trans t
    · have u := h₂.content (k - K)
      rw [bot_rows, getD_tailList] at u
      by_cases hk' : k < μ.length
      · rw [if_pos (by omega), show k - K + K = k by omega] at u
        exact (rs_congr _ (fun i _ => glue_hi (by omega))).trans u
      · rw [if_neg (by omega)] at u
        rw [getD_beyond (by omega)]
        exact (rs_congr _ (fun i _ => glue_hi (by omega))).trans u
  ballot i k hi hk := by
    by_cases c1 : k + 1 < K
    · have := h₁.ballot i k (by rw [top_rows]; exact hi) (by rw [length_headList]; exact c1)
      rw [rs_congr i (fun j _ => (glue_lo c1 : glue K v₁ v₂ (j, k + 1) = _)),
        rs_congr i (fun j _ => (glue_lo (show k < K by omega) : glue K v₁ v₂ (j, k) = _)),
        glue_lo c1]
      exact this
    · by_cases c2 : K ≤ k
      · have := h₂.ballot i (k - K) (by rw [bot_rows]; exact hi)
          (by rw [length_tailList]; omega)
        have e1 : ∀ j, glue K v₁ v₂ (j, k + 1) = v₂ (j, k - K + 1) := fun j => by
          rw [glue_hi (by omega), show k + 1 - K = k - K + 1 by omega]
        rw [rs_congr i (fun j _ => e1 j),
          rs_congr i (fun j _ => (glue_hi c2 : glue K v₁ v₂ (j, k) = _)), e1 i]
        exact this
      · obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
        have hk1 : k = K' := by omega
        subst hk1
        rw [rs_congr i (fun j _ => (glue_hi (Nat.le_refl _) : glue (k + 1) v₁ v₂ (j, k + 1) = _)),
          rs_congr i (fun j _ => (glue_lo (Nat.lt_succ_self k) : glue (k + 1) v₁ v₂ (j, k) = _)),
          glue_hi (Nat.le_refl _), Nat.sub_self]
        exact cross_ballot hS h₁ h₂ i
  col i k hi hk := by
    by_cases c1 : k + 1 ≤ K
    · have := h₁.col i k (by rw [top_rows]; exact hi) (by rw [length_headList]; omega)
      rw [top_inn, top_inn] at this
      show (S.inn (i + 1) : Int) + pre (glue K v₁ v₂) (i + 1) (k + 1) ≤
        S.inn i + pre (glue K v₁ v₂) i k
      rw [pre_glue_low K v₁ v₂ (i + 1) (k + 1) c1, pre_glue_low K v₁ v₂ i k (by omega)]
      exact this
    · have := h₂.col i (k - K) (by rw [bot_rows]; exact hi) (by rw [length_tailList]; omega)
      rw [bot_inn, bot_inn] at this
      have t1 := h₁.rowsum (i + 1)
      rw [length_headList, wd_eq (top_good hS K), top_out, top_inn] at t1
      have t0 := h₁.rowsum i
      rw [length_headList, wd_eq (top_good hS K), top_out, top_inn] at t0
      change pre v₁ (i + 1) K = _ at t1
      change pre v₁ i K = _ at t0
      have g1 := pre_glue_high K v₁ v₂ (i + 1) (k - K + 1)
      rw [show k - K + 1 + K = k + 1 by omega] at g1
      have g0 := pre_glue_high K v₁ v₂ i (k - K)
      rw [show k - K + K = k by omega] at g0
      show (S.inn (i + 1) : Int) + pre (glue K v₁ v₂) (i + 1) (k + 1) ≤
        S.inn i + pre (glue K v₁ v₂) i k
      rw [g1, g0]
      change (cap S (i + 1) K : Int) + pre v₂ (i + 1) (k - K + 1) ≤ cap S i K + pre v₂ i (k - K)
        at this
      omega

/-! ## The bijection and the count -/

theorem glue_split (K : Nat) (v : Nat × Nat → Int) :
    glue K (lowPart K v) (highPart K v) = v := by
  funext p
  rcases p with ⟨i, k⟩
  by_cases h : k < K
  · rw [glue_lo h, low_lo h]
  · rw [glue_hi (by omega)]
    show v (i, k - K + K) = v (i, k)
    rw [Nat.sub_add_cancel (by omega)]

theorem low_glue {S : Skew} {μ : List Nat} {K : Nat} {v₁ v₂ : Nat × Nat → Int}
    (h₁ : Valid (topShape S K) (headList μ K) v₁) : lowPart K (glue K v₁ v₂) = v₁ := by
  funext p
  rcases p with ⟨i, k⟩
  by_cases h : k < K
  · rw [low_lo h, glue_lo h]
  · rw [low_hi (by omega), h₁.beyond i k (Or.inr (by rw [length_headList]; omega))]

theorem high_glue (K : Nat) (v₁ v₂ : Nat × Nat → Int) : highPart K (glue K v₁ v₂) = v₂ := by
  funext p
  rcases p with ⟨i, k⟩
  show glue K v₁ v₂ (i, k + K) = v₂ (i, k)
  rw [glue_hi (by omega), Nat.add_sub_cancel]

/-- **Cut bijection.** -/
theorem cut_bijection {S : Skew} (hS : Good S) {μ : List Nat} {K : Nat} (hK : K ≤ μ.length)
    (hC : Cut S μ K) :
    (∀ v, Valid S μ v → Valid (topShape S K) (headList μ K) (lowPart K v) ∧
        Valid (botShape S K) (tailList μ K) (highPart K v) ∧
        glue K (lowPart K v) (highPart K v) = v) ∧
    (∀ v₁ v₂, Valid (topShape S K) (headList μ K) v₁ → Valid (botShape S K) (tailList μ K) v₂ →
        Valid S μ (glue K v₁ v₂) ∧ lowPart K (glue K v₁ v₂) = v₁ ∧
        highPart K (glue K v₁ v₂) = v₂) :=
  ⟨fun v hv => ⟨low_valid hS hK hv (cut_prefix hS hK hC hv),
      high_valid hS hK hv (cut_prefix hS hK hC hv), glue_split K v⟩,
   fun _ _ h₁ h₂ => ⟨glue_valid hS hK h₁ h₂, low_glue h₁, high_glue K _ _⟩⟩

/-- **Counts multiply across a full cut.** -/
theorem cut_count {S : Skew} (hS : Good S) {μ : List Nat} {K : Nat} (hK : K ≤ μ.length)
    (hC : Cut S μ K) {a b : Nat}
    (ha : HasCount {w : Nat × Nat → Int // Valid (topShape S K) (headList μ K) w} a)
    (hb : HasCount {w : Nat × Nat → Int // Valid (botShape S K) (tailList μ K) w} b) :
    HasCount {v : Nat × Nat → Int // Valid S μ v} (a * b) := by
  have bij := cut_bijection hS hK hC
  refine count_of_bijection
    (fun p => ⟨glue K p.1.val p.2.val, (bij.2 _ _ p.1.property p.2.property).1⟩) ?_ ?_
    (count_prod ha hb)
  · rintro ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩ e
    have e' := congrArg (fun w : {v : Nat × Nat → Int // Valid S μ v} =>
      (lowPart K w.val, highPart K w.val)) e
    dsimp only at e'
    rw [(bij.2 _ _ hx1 hx2).2.1, (bij.2 _ _ hx1 hx2).2.2, (bij.2 _ _ hy1 hy2).2.1,
      (bij.2 _ _ hy1 hy2).2.2] at e'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    rfl
  · intro v
    obtain ⟨h1, h2, h3⟩ := bij.1 v.val v.property
    exact ⟨(⟨lowPart K v.val, h1⟩, ⟨highPart K v.val, h2⟩), Subtype.ext h3⟩

end ArraysWindow

#print axioms ArraysWindow.cross_ballot
#print axioms ArraysWindow.glue_valid
#print axioms ArraysWindow.cut_bijection
#print axioms ArraysWindow.cut_count
