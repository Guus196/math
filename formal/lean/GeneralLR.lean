import IntrinsicLR

/-!
# Littlewood–Richardson tableaux on skew shapes of arbitrary rank

New in pilot-opus55. `IntrinsicLR` fixes three rows and three letters. Here a
skew shape `outer / inner` has any number of rows and the content is an
arbitrary list. The definitions only use geometric cells, the reading word
(rows top to bottom, each right to left) and the four classical conditions.
Nothing here mentions a parametrisation or an expected number.
The ballot predicate is `IntrinsicLR.Ballot`, which is already rank-free.
-/

namespace GeneralLR

open IntrinsicLR (Ballot ballot_append_run)

/-- A skew diagram `outer / inner`, given by two lists of row lengths.
Row `i` occupies the zero-based columns `[inner_i, outer_i)`; missing
entries count as zero. -/
structure Skew where
  outer : List Nat
  inner : List Nat

def Skew.out (S : Skew) (i : Nat) : Nat := S.outer.getD i 0
def Skew.inn (S : Skew) (i : Nat) : Nat := S.inner.getD i 0
def Skew.width (S : Skew) (i : Nat) : Nat := S.out i - S.inn i
def Skew.rows (S : Skew) : Nat := S.outer.length

/-- A list is a partition when it is weakly decreasing. -/
def IsPartition (l : List Nat) : Prop := l.Pairwise (· ≥ ·)

/-- `inner ⊆ outer` and both are partitions: a genuine skew diagram. -/
def Skew.IsSkew (S : Skew) : Prop :=
  IsPartition S.outer ∧ IsPartition S.inner ∧ ∀ i, S.inn i ≤ S.out i

structure Cell (S : Skew) where
  row : Nat
  col : Nat
  left : S.inn row ≤ col
  right : col < S.out row

theorem Cell.ext {S : Skew} {x y : Cell S} (hr : x.row = y.row) (hc : x.col = y.col) :
    x = y := by
  cases x
  cases y
  cases hr
  cases hc
  rfl

theorem Cell.row_lt {S : Skew} (x : Cell S) : x.row < S.rows := by
  have h := x.right
  apply Decidable.byContradiction
  intro hn
  have hz : S.out x.row = 0 := by
    simp only [Skew.out, Skew.rows] at *
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  omega

theorem out_eq_zero {S : Skew} {i : Nat} (h : S.rows ≤ i) : S.out i = 0 := by
  simp only [Skew.out, Skew.rows] at *
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

abbrev Filling (S : Skew) := Cell S → Nat

/-- The `j`-th cell of row `i`, counted from the right. -/
def readCell (S : Skew) (i : Nat) (j : Fin (S.width i)) : Cell S :=
  ⟨i, S.out i - 1 - j.val, by
    have := j.isLt
    unfold Skew.width at *
    omega, by
    have := j.isLt
    unfold Skew.width at *
    omega⟩

theorem readCell_surjective {S : Skew} (x : Cell S) :
    ∃ j : Fin (S.width x.row), readCell S x.row j = x := by
  have hl := x.left
  have hr := x.right
  refine ⟨⟨S.out x.row - 1 - x.col, by unfold Skew.width; omega⟩, Cell.ext rfl ?_⟩
  dsimp [readCell]
  omega

/-- Row `i` read from right to left. -/
def rowWord {S : Skew} (T : Filling S) (i : Nat) : List Nat :=
  List.ofFn fun j => T (readCell S i j)

@[simp] theorem length_rowWord {S : Skew} (T : Filling S) (i : Nat) :
    (rowWord T i).length = S.width i := by
  simp [rowWord]

/-- Rows `0, …, k-1`, top to bottom. -/
def wordUpTo {S : Skew} (T : Filling S) : Nat → List Nat
  | 0 => []
  | k + 1 => wordUpTo T k ++ rowWord T k

/-- The reading word of the whole skew shape. -/
def word {S : Skew} (T : Filling S) : List Nat := wordUpTo T S.rows

def WeakRows {S : Skew} (T : Filling S) : Prop :=
  ∀ x y : Cell S, x.row = y.row → x.col ≤ y.col → T x ≤ T y

def StrictColumns {S : Skew} (T : Filling S) : Prop :=
  ∀ x y : Cell S, x.row + 1 = y.row → x.col = y.col → T x < T y

/-- Letter `k+1` occurs exactly `μ_k` times (missing parts are zero). -/
def HasContent {S : Skew} (T : Filling S) (μ : List Nat) : Prop :=
  ∀ k : Nat, (word T).count (k + 1) = μ.getD k 0

/-- Littlewood–Richardson tableaux of shape `S` and content `μ`. -/
structure IsLR {S : Skew} (T : Filling S) (μ : List Nat) : Prop where
  positive : ∀ x, 0 < T x
  weakRows : WeakRows T
  strictColumns : StrictColumns T
  content : HasContent T μ
  ballot : Ballot (word T)

abbrev Tableau (S : Skew) (μ : List Nat) := {T : Filling S // IsLR T μ}

/-- Multiply every part by `t`. -/
def dilate (t : Nat) (l : List Nat) : List Nat := l.map (t * ·)

/-- The LR tableaux counted by `c^{tν}_{tλ,tμ}`: shape `tν / tλ`, content `tμ`. -/
abbrev StretchedTableau (lam mu nu : List Nat) (t : Nat) :=
  Tableau ⟨dilate t nu, dilate t lam⟩ (dilate t mu)

/-! ## General structural lemmas -/

theorem rowWord_descending {S : Skew} {T : Filling S} (h : WeakRows T) (i : Nat) :
    (rowWord T i).Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]
  intro j k hj hk hjk
  simp only [rowWord, List.getElem_ofFn]
  exact h _ _ rfl (by simp only [readCell]; omega)

theorem entry_mem_rowWord {S : Skew} (T : Filling S) (x : Cell S) :
    T x ∈ rowWord T x.row := by
  obtain ⟨j, hj⟩ := readCell_surjective x
  exact List.mem_ofFn.mpr ⟨j, congrArg T hj⟩

theorem rowWord_sub_wordUpTo {S : Skew} (T : Filling S) {i k : Nat} (h : i < k) :
    ∀ a ∈ rowWord T i, a ∈ wordUpTo T k := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro a ha
    simp only [wordUpTo, List.mem_append]
    by_cases hik : i < k
    · exact Or.inl (ih hik a ha)
    · have : i = k := by omega
      subst this
      exact Or.inr ha

theorem entry_mem_word {S : Skew} (T : Filling S) (x : Cell S) : T x ∈ word T :=
  rowWord_sub_wordUpTo T x.row_lt _ (entry_mem_rowWord T x)

/-- Every entry is a letter of the content. -/
theorem entry_support {S : Skew} {μ : List Nat} {T : Filling S} (h : IsLR T μ)
    (x : Cell S) : 0 < T x ∧ 0 < μ.getD (T x - 1) 0 := by
  have hp := h.positive x
  refine ⟨hp, ?_⟩
  have hc := h.content (T x - 1)
  rw [show T x - 1 + 1 = T x by omega] at hc
  rw [← hc]
  exact List.count_pos_iff.mpr (entry_mem_word T x)

/-- Two fillings with the same row words are equal. -/
theorem ext_rowWord {S : Skew} {T U : Filling S} (h : ∀ i, rowWord T i = rowWord U i) :
    T = U := by
  funext x
  obtain ⟨j, hj⟩ := readCell_surjective x
  have ht : j.val < (rowWord T x.row).length := by simp
  have he : (rowWord T x.row)[j.val] = (rowWord U x.row)[j.val]'(by simp) :=
    List.getElem_of_eq (h x.row) ht
  simpa only [rowWord, List.getElem_ofFn, hj] using he

theorem count_replicate_eq (a n k : Nat) :
    (List.replicate n a).count k = if k = a then n else 0 := by
  by_cases h : k = a
  · subst k
    simp
  · simp [List.count_replicate, h, Ne.symm h]

/-- A two-letter run: `b` twos followed by `a` ones (right-to-left reading). -/
def run2 (a b : Nat) : List Nat := List.replicate b 2 ++ List.replicate a 1

/-- A descending word in the letters 1 and 2 is a run. -/
theorem eq_run2 {w : List Nat} (hd : w.Pairwise (· ≥ ·)) (h : ∀ x ∈ w, x = 1 ∨ x = 2) :
    w = run2 (w.count 1) (w.count 2) := by
  induction w with
  | nil => simp [run2]
  | cons a w ih =>
    have hd' := (List.pairwise_cons.mp hd)
    have hw := ih hd'.2 (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases h a (List.mem_cons_self) with rfl | rfl
    · -- every later letter is at most 1, hence 1
      have h2 : w.count 2 = 0 :=
        List.count_eq_zero_of_not_mem fun hm => by have := hd'.1 _ hm; omega
      rw [h2] at hw
      simp only [run2, List.replicate_zero, List.nil_append] at hw
      simp [run2, h2, List.count_cons]
      rw [hw]
      simp [List.replicate_succ]
    · rw [hw]
      simp [run2, List.count_cons, List.count_append, count_replicate_eq, List.replicate_succ]

/-- Appending a run to a ballot prefix. -/
theorem ballot_run2 (pre : List Nat) (a b : Nat) :
    Ballot (pre ++ run2 a b) ↔ Ballot pre ∧ pre.count 2 + b ≤ pre.count 1 := by
  rw [run2, ← List.append_assoc, ballot_append_run, ballot_append_run]
  simp

theorem count_run2 (a b k : Nat) :
    (run2 a b).count k = (if k = 2 then b else 0) + (if k = 1 then a else 0) := by
  simp [run2, List.count_append, count_replicate_eq]

/-- The row word of a filling painted as ones then twos (left to right). -/
theorem rowWord_painted {S : Skew} {T : Filling S} {i a b : Nat}
    (hw : S.width i = a + b)
    (hT : ∀ x : Cell S, x.row = i → T x = if x.col < S.inn i + a then 1 else 2) :
    rowWord T i = run2 a b := by
  apply List.ext_getElem (by simp [run2, hw, Nat.add_comm])
  intro j hj hj'
  simp only [rowWord, List.getElem_ofFn]
  rw [hT _ rfl]
  simp only [readCell]
  have hjw : j < S.width i := by simpa using hj
  unfold Skew.width at hw hjw
  simp only [run2, List.getElem_append, List.length_replicate, List.getElem_replicate]
  split <;> split <;> omega

#print axioms Cell.row_lt
#print axioms entry_support
#print axioms ext_rowWord
#print axioms eq_run2
#print axioms ballot_run2
#print axioms rowWord_painted

end GeneralLR
