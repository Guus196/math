import Runs
import TwoLetter

/-!
# LR tableaux of any shape and any content as lattice points

New in pilot-opus55. For a skew shape with any number of rows (`Good`) and any
content list `μ`, genuine LR tableaux (`GeneralLR.IsLR`) are in bijection with
the integer arrays `v (i, k)` = number of letters `k+1` in row `i` satisfying the
linear conditions `Valid` (row sums, content, one ballot inequality per row and
adjacent letter pair, one column inequality per adjacent row pair and letter).
-/

namespace AnyContent

open GeneralLR Runs TwoLetter
open IntrinsicLR (Ballot)

/-- Linear conditions on the letter-count array of the rows. -/
structure Valid (S : Skew) (μ : List Nat) (v : Nat × Nat → Int) : Prop where
  beyond : ∀ i k, (S.rows ≤ i ∨ μ.length ≤ k) → v (i, k) = 0
  nonneg : ∀ i k, 0 ≤ v (i, k)
  rowsum : ∀ i, rsum (fun k => v (i, k)) μ.length = wd S i
  content : ∀ k, rsum (fun i => v (i, k)) S.rows = μ.getD k 0
  ballot : ∀ i k, i < S.rows → k + 1 < μ.length →
    rsum (fun j => v (j, k + 1)) i + v (i, k + 1) ≤ rsum (fun j => v (j, k)) i
  col : ∀ i k, i + 1 < S.rows → k < μ.length →
    (S.inn (i + 1) : Int) + rsum (fun l => v (i + 1, l)) (k + 1) ≤
      S.inn i + rsum (fun l => v (i, l)) k

theorem rsum_cast (c : Nat → Nat) (m : Nat) : rsum (fun k => (c k : Int)) m = (asum c m : Int) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [rsum, asum, ih]; push_cast; rfl

/-- Ballot over a word whose rows are runs. -/
theorem ballot_wordUpTo_runs {S : Skew} (T : Filling S) (c : Nat → Nat → Nat) (K : Nat)
    (hrow : ∀ j, rowWord T j = runs (c j) K) :
    ∀ n, Ballot (wordUpTo T n) ↔ ∀ i, i < n → ∀ a, 2 ≤ a → a ≤ K →
      (wordUpTo T i).count a + c i (a - 1) ≤ (wordUpTo T i).count (a - 1) := by
  intro n
  induction n with
  | zero =>
    simp only [wordUpTo]
    constructor
    · intro _ i hi
      omega
    · intro _
      simp [Ballot]
  | succ n ih =>
    simp only [wordUpTo]
    rw [hrow n, ballot_runs, ih]
    constructor
    · rintro ⟨h₁, h₂⟩ i hi
      by_cases hin : i < n
      · exact h₁ i hin
      · have : i = n := by omega
        subst this
        exact h₂
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

/-- In a row that is a run word, the entry at a cell is `letterAt` of its position. -/
theorem entry_letterAt {S : Skew} {T : Filling S} {c : Nat → Nat} {K r : Nat}
    (hrow : rowWord T r = runs c K) (x : Cell S) (hx : x.row = r) :
    T x = letterAt c (x.col - S.inn r) K := by
  subst hx
  obtain ⟨j, hj⟩ := readCell_surjective x
  have hlen : asum c K = S.width x.row := by
    rw [← length_runs, ← hrow, length_rowWord]
  have hj' : j.val < (runs c K).length := by rw [length_runs, hlen]; exact j.isLt
  have he : T x = (runs c K)[j.val] := by
    have := List.getElem_of_eq hrow (by rw [length_rowWord]; exact j.isLt)
    simp only [rowWord, List.getElem_ofFn] at this
    rw [← this, hj]
  rw [he, getElem_runs]
  have hc := congrArg Cell.col hj
  change S.out x.row - 1 - j.val = x.col at hc
  have hl := x.left
  have hr := x.right
  have hjw : j.val < S.width x.row := j.isLt
  unfold Skew.width at hjw hlen
  congr 1
  omega

/-- Counts of a row as a function of the letter index. -/
def rowCounts {S : Skew} (T : Filling S) (i : Nat) : Nat → Nat :=
  fun k => (rowWord T i).count (k + 1)

def encode {S : Skew} (T : Filling S) : Nat × Nat → Int :=
  fun p => ((rowWord T p.1).count (p.2 + 1) : Int)

theorem entry_range {S : Skew} {μ : List Nat} {T : Filling S} (h : IsLR T μ) (x : Cell S) :
    1 ≤ T x ∧ T x ≤ μ.length := by
  obtain ⟨hp, hs⟩ := entry_support h x
  refine ⟨hp, ?_⟩
  apply Classical.byContradiction
  intro hn
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hs
  simp at hs

theorem row_runs {S : Skew} {μ : List Nat} {T : Filling S} (h : IsLR T μ) (i : Nat) :
    rowWord T i = runs (rowCounts T i) μ.length := by
  apply eq_runs (rowWord_descending h.weakRows i)
  intro a ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  exact entry_range h _

theorem asum_rowCounts {S : Skew} {μ : List Nat} {T : Filling S} (h : IsLR T μ) (i : Nat) :
    asum (rowCounts T i) μ.length = S.width i := by
  rw [← length_runs, ← row_runs h i, length_rowWord]

theorem encode_valid {S : Skew} (hS : Good S) {μ : List Nat} {T : Filling S} (h : IsLR T μ) :
    Valid S μ (encode T) := by
  have hrow := row_runs h
  have hrs : ∀ i m, rsum (fun k => encode T (i, k)) m = (asum (rowCounts T i) m : Int) := by
    intro i m
    exact rsum_cast (rowCounts T i) m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k hik
    simp only [encode]
    rcases hik with hi | hk
    · have : (rowWord T i).length = 0 := by rw [length_rowWord, width_zero_beyond hi]
      rw [List.eq_nil_of_length_eq_zero this]
      rfl
    · have : (rowWord T i).count (k + 1) = 0 := by
        apply List.count_eq_zero_of_not_mem
        intro hm
        obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
        have := entry_range h (readCell S i j)
        omega
      rw [this]
      rfl
  · intro i k
    simp [encode]
  · intro i
    rw [hrs, asum_rowCounts h]
    rfl
  · intro k
    have := h.content k
    simp only [word] at this
    have e := count_wordUpTo T (k + 1) S.rows
    rw [this] at e
    rw [e]
    rfl
  · intro i k hi hk
    have hb := h.ballot
    unfold word at hb
    rw [ballot_wordUpTo_runs T (rowCounts T) μ.length hrow] at hb
    have := hb i hi (k + 2) (by omega) (by omega)
    have e1 := count_wordUpTo T (k + 2) i
    have e2 := count_wordUpTo T (k + 1) i
    simp only [show k + 2 - 1 = k + 1 by omega] at this
    simp only [encode, rowCounts, Nat.add_assoc, Nat.reduceAdd] at *
    omega
  · intro i k hi hk
    apply Classical.byContradiction
    intro hn
    rw [hrs, hrs] at hn
    have hia := hS.inn_anti i
    have hoa := hS.out_anti i
    have hcl := hS.inn_le (i + 1)
    have hcl0 := hS.inn_le i
    have hw0 := asum_rowCounts h i
    have hw1 := asum_rowCounts h (i + 1)
    have hm0 := asum_mono (rowCounts T i) (show k ≤ μ.length by omega)
    have hm1 := asum_mono (rowCounts T (i + 1)) (show k + 1 ≤ μ.length by omega)
    unfold Skew.width at hw0 hw1
    let c₀ := S.inn i + asum (rowCounts T i) k
    have hc0 : c₀ < S.out i := by simp only [c₀]; omega
    let x : Cell S := ⟨i, c₀, by simp only [c₀]; omega, hc0⟩
    let y : Cell S := ⟨i + 1, c₀, by simp only [c₀]; omega, by simp only [c₀]; omega⟩
    have hv := h.strictColumns x y rfl rfl
    have hx := entry_letterAt (hrow i) x rfl
    have hy := entry_letterAt (hrow (i + 1)) y rfl
    have hx' : k + 1 ≤ T x := by
      rw [hx]
      exact (le_letterAt_iff _ _ _ k hk).2
        (show asum (rowCounts T i) k ≤ (S.inn i + asum (rowCounts T i) k) - S.inn i by omega)
    have hy' : T y ≤ k + 1 := by
      rw [hy]
      by_cases hk1 : k + 1 < μ.length
      · apply Classical.byContradiction
        intro hn'
        have := (le_letterAt_iff (rowCounts T (i + 1)) (y.col - S.inn (i + 1)) μ.length (k + 1)
          hk1).1 (by omega)
        change asum (rowCounts T (i + 1)) (k + 1) ≤
          (S.inn i + asum (rowCounts T i) k) - S.inn (i + 1) at this
        omega
      · have := letterAt_le (rowCounts T (i + 1)) (y.col - S.inn (i + 1)) μ.length
        omega
    omega

#print axioms encode_valid

/-! ## From arrays to tableaux -/

def cN (v : Nat × Nat → Int) (i : Nat) : Nat → Nat := fun k => (v (i, k)).toNat

def paint (S : Skew) (μ : List Nat) (v : Nat × Nat → Int) : Filling S :=
  fun x => letterAt (cN v x.row) (x.col - S.inn x.row) μ.length

theorem asum_cN {S : Skew} {μ : List Nat} {v : Nat × Nat → Int} (hv : Valid S μ v) (i m : Nat) :
    (asum (cN v i) m : Int) = rsum (fun k => v (i, k)) m := by
  rw [← rsum_cast]
  apply rsum_congr
  intro k
  simp only [cN]
  have := hv.nonneg i k
  omega

theorem asum_cN_width {S : Skew} {μ : List Nat} {v : Nat × Nat → Int} (hv : Valid S μ v) (i : Nat) :
    asum (cN v i) μ.length = S.width i := by
  have := asum_cN hv i μ.length
  rw [hv.rowsum i] at this
  simp only [wd] at this
  omega

theorem rowWord_paint {S : Skew} {μ : List Nat} {v : Nat × Nat → Int} (hv : Valid S μ v) (r : Nat) :
    rowWord (paint S μ v) r = runs (cN v r) μ.length := by
  have hw := asum_cN_width hv r
  apply List.ext_getElem (by simp [hw])
  intro j hj hj'
  rw [getElem_runs]
  simp only [rowWord, List.getElem_ofFn, paint, readCell]
  have hjw : j < S.width r := by simpa using hj
  unfold Skew.width at hw hjw
  congr 1
  omega

theorem count_paint {S : Skew} {μ : List Nat} {v : Nat × Nat → Int} (hv : Valid S μ v)
    (k n : Nat) (hk : k < μ.length) :
    ((wordUpTo (paint S μ v) n).count (k + 1) : Int) = rsum (fun j => v (j, k)) n := by
  rw [count_wordUpTo]
  apply rsum_congr
  intro j
  rw [rowWord_paint hv j, count_runs, if_pos (by omega)]
  simp only [cN, Nat.add_sub_cancel]
  have := hv.nonneg j k
  omega

theorem letterAt_mono (c : Nat → Nat) (K : Nat) {p q : Nat} (h : p ≤ q) :
    letterAt c p K ≤ letterAt c q K := by
  rcases Nat.eq_zero_or_pos (letterAt c p K) with h0 | h0
  · omega
  · have hle := letterAt_le c p K
    have := (le_letterAt_iff c p K (letterAt c p K - 1) (by omega)).1 (by omega)
    have := (le_letterAt_iff c q K (letterAt c p K - 1) (by omega)).2 (by omega)
    omega

theorem paint_isLR {S : Skew} {μ : List Nat} {v : Nat × Nat → Int} (hv : Valid S μ v) :
    IsLR (paint S μ v) μ := by
  have hpos : ∀ x : Cell S, 0 < paint S μ v x := by
    intro x
    have hw := asum_cN_width hv x.row
    have hl := x.left
    have hr := x.right
    have hK : 0 < μ.length := by
      apply Classical.byContradiction
      intro h0
      have : μ.length = 0 := by omega
      rw [this] at hw
      simp only [asum] at hw
      unfold Skew.width at hw
      omega
    have := (le_letterAt_iff (cN v x.row) (x.col - S.inn x.row) μ.length 0 hK).2
      (by simp [asum])
    simp only [paint]
    omega
  refine ⟨hpos, ?_, ?_, ?_, ?_⟩
  · intro x y hr hc
    simp only [paint]
    rw [hr]
    exact letterAt_mono _ _ (by omega)
  · intro x y hr hc
    have hp := hpos x
    have hle := letterAt_le (cN v x.row) (x.col - S.inn x.row) μ.length
    simp only [paint] at hp hle ⊢
    generalize hℓ : letterAt (cN v x.row) (x.col - S.inn x.row) μ.length = ℓ at hp hle
    have hxl := x.left
    have hyl := y.left
    have hyr := y.right
    have hyrow := y.row_lt
    have hA := (le_letterAt_iff (cN v x.row) (x.col - S.inn x.row) μ.length (ℓ - 1) (by omega)).1
      (by omega)
    have hcol := hv.col x.row (ℓ - 1) (by omega) (by omega)
    rw [hr, show ℓ - 1 + 1 = ℓ by omega] at hcol
    have e1 := asum_cN hv x.row (ℓ - 1)
    have e2 := asum_cN hv y.row ℓ
    have hxr := x.right
    by_cases hℓK : ℓ < μ.length
    · have := (le_letterAt_iff (cN v y.row) (y.col - S.inn y.row) μ.length ℓ hℓK).2 (by omega)
      omega
    · have hℓ' : ℓ = μ.length := by omega
      subst hℓ'
      have hw := asum_cN_width hv y.row
      unfold Skew.width at hw
      omega
  · intro k
    by_cases hk : k < μ.length
    · have := count_paint hv k S.rows hk
      rw [hv.content k] at this
      simp only [word]
      omega
    · simp only [word]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      apply List.count_eq_zero_of_not_mem
      intro hm
      have hc := count_wordUpTo (paint S μ v) (k + 1) S.rows
      have hz : rsum (fun j => ((rowWord (paint S μ v) j).count (k + 1) : Int)) S.rows = 0 := by
        rw [← rsum_zero S.rows]
        apply rsum_congr
        intro j
        rw [rowWord_paint hv j, count_runs, if_neg (by omega)]
        rfl
      have := List.count_pos_iff.mpr hm
      omega
  · simp only [word]
    rw [ballot_wordUpTo_runs _ (cN v) μ.length (rowWord_paint hv)]
    intro i hi a ha2 haK
    have hb := hv.ballot i (a - 2) hi (by omega)
    have c1 := count_paint hv (a - 1) i (by omega)
    have c2 := count_paint hv (a - 2) i (by omega)
    rw [show a - 1 + 1 = a by omega] at c1
    rw [show a - 2 + 1 = a - 1 by omega] at c2
    rw [show a - 2 + 1 = a - 1 by omega] at hb
    have := hv.nonneg i (a - 1)
    simp only [cN]
    omega

theorem encode_paint {S : Skew} {μ : List Nat} {v : Nat × Nat → Int} (hv : Valid S μ v) :
    encode (paint S μ v) = v := by
  funext ⟨i, k⟩
  simp only [encode]
  rw [rowWord_paint hv i, count_runs]
  by_cases hk : k < μ.length
  · rw [if_pos (by omega)]
    simp only [cN, Nat.add_sub_cancel]
    have := hv.nonneg i k
    omega
  · rw [if_neg (by omega), hv.beyond i k (Or.inr (by omega))]
    rfl

theorem paint_encode {S : Skew} (hS : Good S) {μ : List Nat} {T : Filling S} (h : IsLR T μ) :
    paint S μ (encode T) = T := by
  have hv := encode_valid hS h
  apply ext_rowWord
  intro i
  rw [rowWord_paint hv i, row_runs h i]
  rfl

def toVec {S : Skew} (hS : Good S) {μ : List Nat} (T : Tableau S μ) :
    {v : Nat × Nat → Int // Valid S μ v} :=
  ⟨encode T.val, encode_valid hS T.property⟩

def ofVec {S : Skew} {μ : List Nat} (v : {v : Nat × Nat → Int // Valid S μ v}) : Tableau S μ :=
  ⟨paint S μ v.val, paint_isLR v.property⟩

/-- **Bijection for every shape and every content.** -/
theorem vec_bijection {S : Skew} (hS : Good S) (μ : List Nat) :
    (∀ T : Tableau S μ, ofVec (toVec hS T) = T) ∧
    (∀ v : {v : Nat × Nat → Int // Valid S μ v}, toVec hS (ofVec v) = v) :=
  ⟨fun T => Subtype.ext (paint_encode hS T.property),
   fun v => Subtype.ext (encode_paint v.property)⟩

#print axioms paint_isLR
#print axioms vec_bijection

end AnyContent
