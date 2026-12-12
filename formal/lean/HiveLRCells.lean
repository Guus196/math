import HiveLRArrays
import IntrinsicLR

/-! Intrinsic Littlewood–Richardson cells for the partition boundary used by HiveLRArrays. -/

namespace HiveLRCells

open HiveLocal HiveRigidity HiveFlowTransport HiveLRArrays
open HiveLocal.Primitive (total total_congr)
open IntrinsicLR (Ballot ballot_row_bound)

variable {n : Nat} {b : PartitionBoundary n}

private theorem atIndex_part (p : Partition n) (r : Fin n) :
    p.atIndex r = (p.part r : Int) := by
  simp [Partition.atIndex, r.isLt]

/-- Row and column indices are zero-based. Only occupied cells can be labelled. -/
structure Cell (b : PartitionBoundary n) where
  row : Fin n
  col : Nat
  left : b.lambda.part row ≤ col
  right : col < b.nu.part row

theorem Cell.ext {x y : Cell b} (hr : x.row = y.row) (hc : x.col = y.col) : x = y := by
  cases x
  cases y
  cases hr
  cases hc
  rfl

abbrev Filling (b : PartitionBoundary n) := Cell b → Nat

def width (b : PartitionBoundary n) (r : Fin n) : Nat :=
  b.nu.part r - b.lambda.part r

def atOffset (b : PartitionBoundary n) (r : Fin n) (j : Fin (width b r)) : Cell b :=
  ⟨r, b.lambda.part r + j.val, by omega, by
    have := j.isLt
    unfold width at this
    omega⟩

private def offset (x : Cell b) : Fin (width b x.row) :=
  ⟨x.col - b.lambda.part x.row, by
    have := x.left
    have := x.right
    unfold width
    omega⟩

@[simp] private theorem atOffset_offset (x : Cell b) : atOffset b x.row (offset x) = x := by
  apply Cell.ext
  · rfl
  · have := x.left
    dsimp [atOffset, offset]
    omega

@[simp] private theorem offset_atOffset (r : Fin n) (j : Fin (width b r)) :
    offset (atOffset b r j) = j := by
  apply Fin.ext
  dsimp [offset, atOffset]
  omega

/-- A row in spatial order, from its left edge to its right edge. -/
def rowLeft (T : Filling b) (r : Fin n) : List Nat :=
  List.ofFn fun j => T (atOffset b r j)

@[simp] theorem length_rowLeft (T : Filling b) (r : Fin n) :
    (rowLeft T r).length = width b r := List.length_ofFn

theorem cell_mem_rowLeft (T : Filling b) (x : Cell b) :
    T x ∈ rowLeft T x.row := by
  apply List.mem_ofFn.mpr
  exact ⟨offset x, congrArg T (atOffset_offset x)⟩

private theorem rowLeft_at_cell (T : Filling b) (x : Cell b) :
    (rowLeft T x.row)[(offset x).val]'(by simp) = T x := by
  simpa only [rowLeft, List.getElem_ofFn] using congrArg T (atOffset_offset x)

theorem rowLeft_eq_nil_iff (T : Filling b) (r : Fin n) :
    rowLeft T r = [] ↔ b.nu.part r ≤ b.lambda.part r := by
  rw [List.eq_nil_iff_length_eq_zero, length_rowLeft, width]
  omega

/-- Each row is read right to left. The zero tail contributes empty lists. -/
def rowWord (T : Filling b) (r : Nat) : List Nat :=
  if hr : r < n then (rowLeft T ⟨r, hr⟩).reverse else []

def readRows (T : Filling b) : Nat → List Nat
  | 0 => []
  | r + 1 => readRows T r ++ rowWord T r

def word (T : Filling b) : List Nat := readRows T n

def WeakRows (T : Filling b) : Prop :=
  ∀ x y, x.row = y.row → x.col ≤ y.col → T x ≤ T y

def StrictColumns (T : Filling b) : Prop :=
  ∀ x y, x.row.val + 1 = y.row.val → x.col = y.col → T x < T y

def HasContent (T : Filling b) : Prop :=
  ∀ s : Nat, ((word T).count (s + 1) : Int) = b.mu.atIndex s

def Contained (b : PartitionBoundary n) : Prop :=
  ∀ r : Fin n, b.lambda.part r ≤ b.nu.part r

structure IsLR (T : Filling b) : Prop where
  contained : Contained b
  positive : ∀ x, 0 < T x
  weakRows : WeakRows T
  strictColumns : StrictColumns T
  content : HasContent T
  ballot : Ballot (word T)

abbrev Tableau (b : PartitionBoundary n) := {T : Filling b // IsLR T}

theorem weakRows_iff (T : Filling b) :
    WeakRows T ↔ ∀ r, (rowLeft T r).Pairwise (· ≤ ·) := by
  constructor
  · intro weak r
    rw [List.pairwise_iff_getElem]
    intro i j hi hj order
    simp only [rowLeft, List.getElem_ofFn]
    exact weak (atOffset b r ⟨i, by simpa using hi⟩)
      (atOffset b r ⟨j, by simpa using hj⟩) rfl (by dsimp [atOffset]; omega)
  · rintro sorted ⟨rx, cx, lx, hx⟩ ⟨ry, cy, ly, hy⟩ same order
    change rx = ry at same
    subst ry
    let x : Cell b := ⟨rx, cx, lx, hx⟩
    let y : Cell b := ⟨rx, cy, ly, hy⟩
    change T x ≤ T y
    change x.col ≤ y.col at order
    by_cases col : x.col = y.col
    · rw [Cell.ext (x := x) (y := y) rfl col]
      exact Nat.le_refl _
    have index : (offset x).val < (offset y).val := by
      dsimp [offset, x, y] at *
      omega
    rw [← rowLeft_at_cell T x, ← rowLeft_at_cell T y]
    exact List.pairwise_iff_getElem.mp (sorted rx) _ _
      (by rw [length_rowLeft]; exact (offset x).isLt)
      (by rw [length_rowLeft]; exact (offset y).isLt) index

private theorem rowWord_descending (T : Filling b) (weak : WeakRows T) (r : Nat) :
    (rowWord T r).Pairwise (· ≥ ·) := by
  unfold rowWord
  split
  · rw [List.pairwise_reverse]
    exact (weakRows_iff T).mp weak _
  · exact List.Pairwise.nil

private theorem readRows_append (T : Filling b) {i j : Nat} (order : i ≤ j) :
    ∃ rest, readRows T j = readRows T i ++ rest := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact ⟨[], rfl⟩
  | succ j ih =>
    by_cases same : i = j + 1
    · exact ⟨[], by simp [same]⟩
    · obtain ⟨rest, eq⟩ := ih (by omega)
      exact ⟨rest ++ rowWord T j, by rw [readRows, eq, List.append_assoc]⟩

private theorem readRows_row_bound (T : Filling b) (weak : WeakRows T)
    (ballot : Ballot (word T)) :
    ∀ i, i ≤ n → ∀ x ∈ readRows T i, x ≤ i := by
  intro i
  induction i with
  | zero => simp [readRows]
  | succ i ih =>
    intro bound x mem
    rw [readRows, List.mem_append] at mem
    rcases mem with mem | mem
    · exact Nat.le_succ_of_le (ih (by omega) x mem)
    · obtain ⟨rest, eq⟩ := readRows_append T bound
      change word T = readRows T i ++ rowWord T i ++ rest at eq
      exact ballot_row_bound (eq ▸ ballot) (ih (by omega))
        (rowWord_descending T weak i) x mem

/-- The alphabet bound follows from row order and ballot alone. -/
theorem row_letter_bound {T : Filling b} (weak : WeakRows T)
    (ballot : Ballot (word T)) (x : Cell b) : T x ≤ x.row.val + 1 := by
  have mem : T x ∈ rowWord T x.row := by
    simpa [rowWord, x.row.isLt] using cell_mem_rowLeft T x
  exact readRows_row_bound T weak ballot (x.row.val + 1) x.row.isLt _ (by
    simp [readRows, mem])

/-- Entry (r,s) counts the positive letter s+1 in row r. -/
def rowCounts (T : Filling b) : Grid :=
  fun r s => (rowWord T r).count (s + 1)

@[simp] theorem rowCounts_at (T : Filling b) (r : Fin n) (s : Nat) :
    rowCounts T r s = ((rowLeft T r).count (s + 1) : Int) := by
  simp [rowCounts, rowWord, r.isLt]

@[simp] theorem readRows_count (T : Filling b) (i s : Nat) :
    ((readRows T i).count (s + 1) : Int) = letterPrefix (rowCounts T) i s := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change ((readRows T (i + 1)).count (s + 1) : Int) =
      letterPrefix (rowCounts T) i s + rowCounts T i s
    rw [readRows, List.count_append, Int.natCast_add, ih]
    rfl

/-- A tail index has no cells and contributes zero occurrences of every letter. -/
theorem rowCounts_zero_tail (T : Filling b) {r : Nat} (out : n ≤ r) (s : Nat) :
    rowCounts T r s = 0 := by
  simp [rowCounts, rowWord, Nat.not_lt_of_ge out]

private theorem rowLeft_positive {T : Filling b} (pos : ∀ x, 0 < T x)
    (r : Fin n) : ∀ a ∈ rowLeft T r, 0 < a := by
  intro a mem
  obtain ⟨j, eq⟩ := List.mem_ofFn.mp mem
  rw [← eq]
  exact pos _

private theorem countP_lt_step (l : List Nat) (k : Nat) :
    l.countP (fun x => decide (x < k + 1)) =
      l.countP (fun x => decide (x < k)) + l.count k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, List.countP_cons, List.count_cons, ih]
    by_cases lt : a < k
    · have ne : a ≠ k := by omega
      simp [lt, show a < k + 1 by omega, ne]
      omega
    · by_cases eq : a = k
      · subst a
        simp [Nat.add_assoc]
      · simp [lt, eq, show ¬ a < k + 1 by omega]

private theorem cumulative_count (l : List Nat) (pos : ∀ a ∈ l, 0 < a) (s : Nat) :
    (l.countP (fun a => decide (a < s + 1)) : Int) =
      total s (fun j => (l.count (j + 1) : Int)) := by
  induction s with
  | zero =>
    have zero : l.countP (fun a => decide (a < 0 + 1)) = 0 :=
      List.countP_eq_zero.mpr (fun a mem yes => by
        have := pos a mem
        have : a < 0 + 1 := of_decide_eq_true yes
        omega)
    rw [zero]
    rfl
  | succ s ih =>
    rw [show s + 1 + 1 = (s + 1) + 1 by rfl, countP_lt_step, Int.natCast_add, total, ih]

theorem rowPrefix_count {T : Filling b} (pos : ∀ x, 0 < T x) (r : Fin n) (s : Nat) :
    rowPrefix (rowCounts T) r s =
      ((rowLeft T r).countP (fun a => decide (a < s + 1)) : Int) := by
  rw [cumulative_count _ (rowLeft_positive pos r)]
  exact total_congr s _ _ (fun j _ => rowCounts_at T r j)


/-- Ballot height for the pair (s+1,s+2). -/
def ballotHeight (w : List Nat) (s : Nat) : Int :=
  (w.count (s + 1) : Int) - w.count (s + 2)

private theorem descending_cut {l : List Nat} (sorted : l.Pairwise (· ≥ ·)) (k : Nat) :
    ∃ p q, l = p ++ q ∧ (∀ a ∈ p, k ≤ a) ∧ (∀ a ∈ q, a < k) := by
  induction l with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons a l ih =>
    by_cases large : k ≤ a
    · obtain ⟨p, q, eq, left, right⟩ := ih sorted.of_cons
      exact ⟨a :: p, q, congrArg (a :: ·) eq, by simpa [large] using left, right⟩
    · refine ⟨[], a :: l, rfl, by simp, ?_⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl | mem
      · omega
      · have := List.rel_of_pairwise_cons sorted mem
        omega

private theorem ballotHeight_append (u v : List Nat) (s : Nat) :
    ballotHeight (u ++ v) s = ballotHeight u s + ballotHeight v s := by
  simp only [ballotHeight, List.count_append, Int.natCast_add]
  omega

private theorem min_row_height {l : List Nat} (sorted : l.Pairwise (· ≥ ·)) (s : Nat) :
    (∀ j, -(l.count (s + 2) : Int) ≤ ballotHeight (l.take j) s) ∧
      ∃ j ≤ l.length, ballotHeight (l.take j) s = -(l.count (s + 2) : Int) := by
  constructor
  · intro j
    have := (List.take_prefix j l).count_le (s + 2)
    unfold ballotHeight
    omega
  · obtain ⟨p, q, eq, left, right⟩ := descending_cut sorted (s + 2)
    refine ⟨p.length, by simp [eq], ?_⟩
    have noSmall : p.count (s + 1) = 0 := List.count_eq_zero_of_not_mem (fun mem => by
      have := left _ mem
      omega)
    have noLarge : q.count (s + 2) = 0 := List.count_eq_zero_of_not_mem (fun mem => by
      have := right _ mem
      omega)
    simp [eq, ballotHeight, noSmall, noLarge]

private theorem prefix_at_row (T : Filling b) (r j : Nat) :
    (readRows T (r + 1)).take ((readRows T r).length + j) =
      readRows T r ++ (rowWord T r).take j := by
  rw [readRows, List.take_append_eq_append_take, List.take_of_length_le (by omega)]
  rw [show (readRows T r).length + j - (readRows T r).length = j by omega]

private theorem row_margin_eq (T : Filling b) (r s : Nat) :
    ballotSlack (rowCounts T) r s =
      ballotHeight (readRows T r) s - ((rowWord T r).count (s + 2) : Int) := by
  simp only [ballotSlack, ← readRows_count, readRows, List.count_append, Int.natCast_add,
    ballotHeight, show s + 1 + 1 = s + 2 by rfl]
  omega

/-- The row's minimum is the array slack, including when either block is empty.
The witness takes all letters at least s+2, before the s+1 block. -/
theorem row_ballot_minimum (T : Filling b) (weak : WeakRows T) (r s : Nat) :
    (∀ j, ballotSlack (rowCounts T) r s ≤
      ballotHeight ((readRows T (r + 1)).take ((readRows T r).length + j)) s) ∧
    ∃ j ≤ (rowWord T r).length, ballotHeight
      ((readRows T (r + 1)).take ((readRows T r).length + j)) s =
        ballotSlack (rowCounts T) r s := by
  obtain ⟨lower, j, bound, exactHeight⟩ := min_row_height (rowWord_descending T weak r) s
  constructor
  · intro k
    rw [prefix_at_row, ballotHeight_append, row_margin_eq]
    have := lower k
    omega
  · refine ⟨j, bound, ?_⟩
    rw [prefix_at_row, ballotHeight_append, exactHeight, row_margin_eq]
    omega

/-- The prefixes of the full reading word that end in row r have the same minimum. -/
theorem word_row_ballot_minimum (T : Filling b) (weak : WeakRows T) (r s : Nat) (hr : r < n) :
    (∀ j ≤ (rowWord T r).length, ballotSlack (rowCounts T) r s ≤
      ballotHeight ((word T).take ((readRows T r).length + j)) s) ∧
    ∃ j ≤ (rowWord T r).length, ballotHeight ((word T).take ((readRows T r).length + j)) s =
      ballotSlack (rowCounts T) r s := by
  obtain ⟨rest, eq⟩ := readRows_append T (show r + 1 ≤ n by omega)
  have take_eq (j : Nat) (hj : j ≤ (rowWord T r).length) :
      (word T).take ((readRows T r).length + j) =
        (readRows T (r + 1)).take ((readRows T r).length + j) := by
    rw [word, eq, List.take_append_of_le_length]
    rw [readRows, List.length_append]
    omega
  obtain ⟨lower, j, hj, attain⟩ := row_ballot_minimum T weak r s
  exact ⟨fun k hk => by rw [take_eq k hk]; exact lower k,
    j, hj, by rw [take_eq j hj]; exact attain⟩

private theorem ballot_iff_height (w : List Nat) :
    Ballot w ↔ ∀ j s, 0 ≤ ballotHeight (w.take j) s := by
  unfold Ballot ballotHeight
  constructor <;> (intro h j s; have := h j s; omega)

theorem ballot_iff_slacks (T : Filling b) (weak : WeakRows T) :
    Ballot (word T) ↔ ∀ r s, r < n → 0 ≤ ballotSlack (rowCounts T) r s := by
  constructor
  · intro ballot r s hr
    obtain ⟨j, _, atMin⟩ := (word_row_ballot_minimum T weak r s hr).2
    have height := (ballot_iff_height _).mp ballot ((readRows T r).length + j) s
    exact atMin ▸ height
  · intro slacks
    apply (ballot_iff_height _).mpr
    change ∀ j s, 0 ≤ ballotHeight ((readRows T n).take j) s
    suffices ∀ i, i ≤ n → ∀ j s, 0 ≤ ballotHeight ((readRows T i).take j) s from
      this n (Nat.le_refl n)
    intro i
    induction i with
    | zero => simp [readRows, ballotHeight]
    | succ r ih =>
      intro hi j s
      by_cases hj : j ≤ (readRows T r).length
      · rw [readRows, List.take_append_of_le_length hj]
        exact ih (by omega) j s
      · have index : j = (readRows T r).length + (j - (readRows T r).length) := by omega
        have lower := (row_ballot_minimum T weak r s).1 (j - (readRows T r).length)
        have nonneg := slacks r s (by omega)
        rw [← index] at lower
        omega

private theorem getElem_lt_iff_countP {l : List Nat} (sorted : l.Pairwise (· ≤ ·))
    (k j : Nat) (hj : j < l.length) :
    l[j] < k ↔ j < l.countP (fun a => decide (a < k)) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    by_cases ha : a < k
    · rw [List.countP_cons_of_pos (p := fun a => decide (a < k)) (decide_eq_true ha)]
      cases j with
      | zero => simp [ha]
      | succ j =>
        simpa using ih sorted.of_cons j (by simpa using hj)
    · have forall_ge : ∀ x ∈ a :: l, k ≤ x := by
        intro x mem
        rcases List.mem_cons.mp mem with rfl | mem
        · omega
        · have := List.rel_of_pairwise_cons sorted mem
          omega
      have zero : (a :: l).countP (fun x => decide (x < k)) = 0 :=
        List.countP_eq_zero.mpr (fun x mem h => by
          have := forall_ge x mem
          have : x < k := of_decide_eq_true h
          omega)
      have := forall_ge (a :: l)[j] (List.getElem_mem hj)
      rw [zero]
      omega

/-- The exclusive right boundary of the cells whose letter is smaller than s+1. -/
def rightBoundary (T : Filling b) (r : Fin n) (s : Nat) : Int :=
  (b.lambda.part r : Int) + rowPrefix (rowCounts T) r s

theorem letter_lt_iff_col_lt {T : Filling b} (pos : ∀ x, 0 < T x)
    (weak : WeakRows T) (x : Cell b) (s : Nat) :
    T x < s + 1 ↔ (x.col : Int) < rightBoundary T x.row s := by
  rw [rightBoundary, rowPrefix_count pos, ← rowLeft_at_cell T x]
  rw [getElem_lt_iff_countP ((weakRows_iff T).mp weak x.row)]
  have left := x.left
  dsimp [offset]
  omega

private theorem rightBoundary_bounds {T : Filling b} (pos : ∀ x, 0 < T x)
    (contained : Contained b) (r : Fin n) (s : Nat) :
    (b.lambda.part r : Int) ≤ rightBoundary T r s ∧ rightBoundary T r s ≤ b.nu.part r := by
  have count : (rowLeft T r).countP (fun a => decide (a < s + 1)) ≤ width b r := by
    rw [← length_rowLeft T r]
    exact List.countP_le_length
  have hi := contained r
  rw [rightBoundary, rowPrefix_count pos]
  unfold width at count
  omega

private theorem columnSlack_eq_diff (T : Filling b) (r : Nat) (hr : r + 1 < n) (s : Nat) :
    columnSlack b (rowCounts T) r s =
      rightBoundary T ⟨r, by omega⟩ s - rightBoundary T ⟨r + 1, hr⟩ (s + 1) := by
  unfold columnSlack rightBoundary
  rw [atIndex_part b.lambda (⟨r, by omega⟩ : Fin n),
    atIndex_part b.lambda (⟨r + 1, hr⟩ : Fin n)]

/-- Strictness at occupied vertical neighbours is exactly the comparison of cutoffs
in each pair of adjacent rows. Columns of the lower row left of the upper row's
inner edge impose no cell-wise comparison. -/
theorem columns_iff_slacks {T : Filling b} (pos : ∀ x, 0 < T x) (weak : WeakRows T)
    (contained : Contained b) :
    StrictColumns T ↔ ∀ r s, r + 1 < n → 0 ≤ columnSlack b (rowCounts T) r s := by
  constructor
  · intro strict r s hr
    rw [columnSlack_eq_diff T r hr s]
    let top : Fin n := ⟨r, by omega⟩
    let bot : Fin n := ⟨r + 1, hr⟩
    change 0 ≤ rightBoundary T top s - rightBoundary T bot (s + 1)
    apply Decidable.byContradiction
    intro violation
    let c := (rightBoundary T top s).toNat
    obtain ⟨topLeft, _⟩ := rightBoundary_bounds pos contained top s
    obtain ⟨_, botRight⟩ := rightBoundary_bounds pos contained bot (s + 1)
    have cEq : (c : Int) = rightBoundary T top s := Int.toNat_of_nonneg (by omega)
    have inner := b.lambda.decreasing top bot (show r ≤ r + 1 by omega)
    have outer := b.nu.decreasing top bot (show r ≤ r + 1 by omega)
    let x : Cell b := ⟨top, c, by omega, by omega⟩
    let y : Cell b := ⟨bot, c, by omega, by omega⟩
    have above : ¬ T x < s + 1 := fun lt => by
      have := (letter_lt_iff_col_lt pos weak x s).mp lt
      change (c : Int) < rightBoundary T top s at this
      omega
    have below : T y < s + 1 + 1 := (letter_lt_iff_col_lt pos weak y (s + 1)).mpr (by
      change (c : Int) < rightBoundary T bot (s + 1)
      omega)
    have ordered := strict x y rfl rfl
    omega
  · intro slacks x y adj col
    let r := x.row.val
    let s := T y - 1
    have hr : r + 1 < n := by have := y.row.isLt; omega
    have top : (⟨r, by omega⟩ : Fin n) = x.row := Fin.ext rfl
    have bot : (⟨r + 1, hr⟩ : Fin n) = y.row := Fin.ext adj
    have le := slacks r s hr
    rw [columnSlack_eq_diff T r hr s, top, bot] at le
    have positive := pos y
    have below : (y.col : Int) < rightBoundary T y.row (s + 1) :=
      (letter_lt_iff_col_lt pos weak y (s + 1)).mp (by dsimp [s]; omega)
    have above : T x < s + 1 := (letter_lt_iff_col_lt pos weak x s).mpr (by omega)
    dsimp [s] at above
    omega


private theorem rowCounts_outside {T : Filling b} (weak : WeakRows T)
    (ballot : Ballot (word T)) (r s : Nat) (out : n ≤ r ∨ r < s) :
    rowCounts T r s = 0 := by
  by_cases hr : r < n
  · have hs : r < s := by omega
    rw [rowCounts_at T ⟨r, hr⟩ s]
    have zero : (rowLeft T ⟨r, hr⟩).count (s + 1) = 0 :=
      List.count_eq_zero_of_not_mem (fun mem => by
        obtain ⟨j, eq⟩ := List.mem_ofFn.mp mem
        have bound := row_letter_bound weak ballot (atOffset b ⟨r, hr⟩ j)
        change T (atOffset b ⟨r, hr⟩ j) ≤ r + 1 at bound
        omega)
    simp [zero]
  · exact rowCounts_zero_tail T (by omega) s

private theorem rowPrefix_full {T : Filling b} (valid : IsLR T) (r : Fin n) :
    rowPrefix (rowCounts T) r n = width b r := by
  rw [rowPrefix_count valid.positive]
  congr 1
  rw [← length_rowLeft T r, List.countP_eq_length]
  intro a mem
  obtain ⟨j, eq⟩ := List.mem_ofFn.mp mem
  apply decide_eq_true
  have bound := row_letter_bound valid.weakRows valid.ballot (atOffset b r j)
  change T (atOffset b r j) ≤ r.val + 1 at bound
  have := r.isLt
  omega

/-- Count the letters of an intrinsic LR filling, without discarding any cell. -/
def toRows (T : Tableau b) : RowArray b where
  entry := rowCounts T.val
  outside := rowCounts_outside T.property.weakRows T.property.ballot
  nonnegative := fun _ _ => Int.ofNat_nonneg _
  rowSum r hr := by
    let i : Fin n := ⟨r, hr⟩
    rw [atIndex_part b.lambda i, atIndex_part b.nu i, rowPrefix_full T.property i]
    have inside := T.property.contained i
    unfold width
    omega
  contentSum s _ := by
    rw [← readRows_count]
    exact T.property.content s
  ballot r s _ hr := (ballot_iff_slacks _ T.property.weakRows).mp T.property.ballot r s hr
  columns r s _ hr :=
    (columns_iff_slacks T.property.positive T.property.weakRows T.property.contained).mp
      T.property.strictColumns r s hr

/-- Increasing constant blocks for letters 1 through m. -/
def sortedBlocks (f : Nat → Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => sortedBlocks f m ++ List.replicate (f m) (m + 1)

private theorem sortedBlocks_mem (f : Nat → Nat) (m : Nat) :
    ∀ a ∈ sortedBlocks f m, 0 < a ∧ a ≤ m := by
  induction m with
  | zero => simp [sortedBlocks]
  | succ m ih =>
    intro a mem
    rw [sortedBlocks, List.mem_append] at mem
    rcases mem with mem | mem
    · have := ih a mem
      omega
    · have := (List.mem_replicate.mp mem).2
      omega

private theorem sortedBlocks_sorted (f : Nat → Nat) (m : Nat) :
    (sortedBlocks f m).Pairwise (· ≤ ·) := by
  induction m with
  | zero => exact List.Pairwise.nil
  | succ m ih =>
    rw [sortedBlocks, List.pairwise_append]
    refine ⟨ih, List.pairwise_of_forall_mem_list (fun _ hx _ hy => ?_), ?_⟩
    · rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
      exact Nat.le_refl _
    · intro a ha c hc
      have := (sortedBlocks_mem f m a ha).2
      have := (List.mem_replicate.mp hc).2
      omega

private theorem sortedBlocks_count (f : Nat → Nat) (m s : Nat) :
    (sortedBlocks f m).count (s + 1) = if s < m then f s else 0 := by
  induction m with
  | zero => simp [sortedBlocks]
  | succ m ih =>
    rw [sortedBlocks, List.count_append, ih, List.count_replicate]
    by_cases same : m = s
    · subst m
      simp
    · have step : (s < m + 1) = (s < m) := propext (by omega)
      simp [step, same]

/-- Row reconstruction is unique among increasing lists with positive letters. -/
theorem eq_sortedBlocks_of_counts {l : List Nat} (sorted : l.Pairwise (· ≤ ·))
    (positive : ∀ a ∈ l, 0 < a) (f : Nat → Nat) (m : Nat)
    (counts : ∀ s, l.count (s + 1) = if s < m then f s else 0) :
    l = sortedBlocks f m := by
  apply List.Perm.eq_of_sorted (le := (· ≤ ·)) (fun _ _ _ _ => Nat.le_antisymm) sorted
    (sortedBlocks_sorted f m)
  apply List.perm_iff_count.mpr
  intro a
  cases a with
  | zero =>
    have left := List.count_eq_zero_of_not_mem (fun mem => Nat.lt_irrefl 0 (positive 0 mem))
    have right := List.count_eq_zero_of_not_mem (fun mem =>
      Nat.lt_irrefl 0 (sortedBlocks_mem f m 0 mem).1)
    rw [left, right]
  | succ s => rw [counts s, sortedBlocks_count]

private theorem sortedBlocks_length {f : Nat → Int} (nonneg : ∀ s, 0 ≤ f s) (m : Nat) :
    ((sortedBlocks (fun s => (f s).toNat) m).length : Int) = total m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sortedBlocks, List.length_append, List.length_replicate, Int.natCast_add, ih,
      Int.toNat_of_nonneg (nonneg m), total]

private theorem total_zero (m : Nat) : total m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [total, ih, Int.add_zero]

private theorem blocks_fit (a : RowArray b) (r : Fin n) :
    (sortedBlocks (fun s => (a.entry r s).toNat) n).length = width b r := by
  have sum := a.rowSum r r.isLt
  rw [atIndex_part b.lambda r, atIndex_part b.nu r] at sum
  have length := sortedBlocks_length (a.nonnegative r) n
  unfold rowPrefix at sum
  unfold width
  omega

theorem contained_of_rows (a : RowArray b) : Contained b := by
  intro r
  have sum := a.rowSum r r.isLt
  rw [atIndex_part b.lambda r, atIndex_part b.nu r] at sum
  have length := sortedBlocks_length (a.nonnegative r) n
  unfold rowPrefix at sum
  omega

/-- Place row blocks into the actual occupied cells, using their left offsets. -/
def paint (a : RowArray b) : Filling b :=
  fun x => (sortedBlocks (fun s => (a.entry x.row s).toNat) n)[(offset x).val]'(by
    rw [blocks_fit a x.row]
    exact (offset x).isLt)

@[simp] theorem rowLeft_paint (a : RowArray b) (r : Fin n) :
    rowLeft (paint a) r = sortedBlocks (fun s => (a.entry r s).toNat) n := by
  apply List.ext_getElem (by rw [length_rowLeft, blocks_fit])
  intro j hj _
  have bound : j < width b r := by simpa only [length_rowLeft] using hj
  change (List.ofFn (fun k : Fin (width b r) => paint a (atOffset b r k)))[j] = _
  rw [List.getElem_ofFn]
  change paint a (atOffset b r ⟨j, bound⟩) = _
  simp only [paint, offset_atOffset]
  rfl

theorem rowCounts_paint (a : RowArray b) : rowCounts (paint a) = a.entry := by
  funext r s
  by_cases hr : r < n
  · let i : Fin n := ⟨r, hr⟩
    rw [rowCounts_at (paint a) i, rowLeft_paint, sortedBlocks_count]
    by_cases hs : s < n
    · rw [if_pos hs, Int.toNat_of_nonneg (a.nonnegative r s)]
    · rw [if_neg hs, a.outside r s (Or.inr (by omega))]
      rfl
  · rw [rowCounts_zero_tail (paint a) (by omega), a.outside r s (Or.inl (by omega))]

theorem paint_isLR (a : RowArray b) : IsLR (paint a) := by
  have contained := contained_of_rows a
  have positive (x : Cell b) : 0 < paint a x := by
    have mem := cell_mem_rowLeft (paint a) x
    rw [rowLeft_paint] at mem
    exact (sortedBlocks_mem _ _ _ mem).1
  have weak : WeakRows (paint a) := by
    apply (weakRows_iff _).mpr
    intro r
    rw [rowLeft_paint]
    exact sortedBlocks_sorted _ _
  refine ⟨contained, positive, weak, ?_, ?_, ?_⟩
  · apply (columns_iff_slacks positive weak contained).mpr
    intro r s hr
    rw [rowCounts_paint]
    exact a.columns_all r s hr
  · intro s
    rw [word, readRows_count, rowCounts_paint]
    by_cases hs : s < n
    · exact a.contentSum s hs
    · unfold Partition.atIndex letterPrefix
      rw [dif_neg hs]
      exact (total_congr n _ (fun _ => 0)
        (fun r hr => a.outside r s (Or.inr (by omega)))).trans (total_zero n)
  · apply (ballot_iff_slacks _ weak).mpr
    intro r s hr
    rw [rowCounts_paint]
    exact a.ballot_all r s hr

def ofRows (a : RowArray b) : Tableau b := ⟨paint a, paint_isLR a⟩

theorem toRows_ofRows (a : RowArray b) : toRows (ofRows a) = a :=
  RowArray.ext (rowCounts_paint a)

theorem ofRows_toRows (T : Tableau b) : ofRows (toRows T) = T := by
  apply Subtype.ext
  funext x
  have row : rowLeft T.val x.row =
      sortedBlocks (fun s => ((toRows T).entry x.row s).toNat) n := by
    apply eq_sortedBlocks_of_counts ((weakRows_iff _).mp T.property.weakRows _)
      (rowLeft_positive T.property.positive _)
    intro s
    by_cases hs : s < n
    · have eq := rowCounts_at T.val x.row s
      change (toRows T).entry x.row s = ↑((rowLeft T.val x.row).count (s + 1)) at eq
      rw [if_pos hs, eq, Int.toNat_ofNat]
    · have eq := (toRows T).outside x.row s (Or.inr (by have := x.row.isLt; omega))
      change rowCounts T.val x.row s = 0 at eq
      rw [rowCounts_at] at eq
      rw [if_neg hs]
      omega
  change paint (toRows T) x = T.val x
  rw [← rowLeft_at_cell (paint (toRows T)) x, ← rowLeft_at_cell T.val x]
  have painted : rowLeft (paint (toRows T)) x.row = rowLeft T.val x.row :=
    (rowLeft_paint _ _).trans row.symm
  have eq := congrArg (fun l : List Nat => l[(offset x).val]?) painted
  have hp : (offset x).val < (rowLeft (paint (toRows T)) x.row).length := by
    rw [length_rowLeft]
    exact (offset x).isLt
  have hT : (offset x).val < (rowLeft T.val x.row).length := by
    rw [length_rowLeft]
    exact (offset x).isLt
  simpa only [List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hT, Option.some.injEq] using eq

theorem rows_bijection (b : PartitionBoundary n) :
    (∀ T : Tableau b, ofRows (toRows T) = T) ∧
      (∀ a : RowArray b, toRows (ofRows a) = a) :=
  ⟨ofRows_toRows, toRows_ofRows⟩


/-- If an occupied lower cell overhangs the upper inner edge, it has no upper neighbour. -/
theorem no_upper_neighbour_of_left_overhang (y : Cell b) (r : Fin n)
    (overhang : y.col < b.lambda.part r) :
    ¬ ∃ x : Cell b, x.row = r ∧ x.col = y.col := by
  rintro ⟨x, row, col⟩
  have left := x.left
  rw [row, col] at left
  omega

/-- An empty row contributes no letters, even when there are occupied rows below it. -/
theorem empty_row (T : Tableau b) (r : Fin n) (empty : b.lambda.part r = b.nu.part r) :
    rowWord T.val r = [] ∧ readRows T.val (r.val + 1) = readRows T.val r ∧
      ∀ s, (toRows T).entry r s = 0 := by
  have left : rowLeft T.val r = [] := (rowLeft_eq_nil_iff _ _).mpr (by omega)
  have read : rowWord T.val r = [] := by simp [rowWord, r.isLt, left]
  exact ⟨read, by simp [readRows, read], fun s => by
    change rowCounts T.val r s = 0
    simp [rowCounts, read]⟩

theorem content_zero_tail (T : Tableau b) {s : Nat} (out : n ≤ s) :
    (word T.val).count (s + 1) = 0 := by
  have count := T.property.content s
  rw [Partition.atIndex, dif_neg (Nat.not_lt_of_ge out)] at count
  omega

/-- Explicit maps obtained by applying the two array–hive maps to the row bijection. -/
def toHive {h : Height} {t : Nat} (boundary : HasPartitionBoundary h b)
    (T : Tableau (b.scale t)) : Fiber n h t :=
  HiveLRArrays.toHive boundary (toRows T)

def fromHive {h : Height} {t : Nat} (boundary : HasPartitionBoundary h b)
    (y : Fiber n h t) : Tableau (b.scale t) :=
  ofRows (HiveLRArrays.fromHive boundary y)

theorem fromHive_toHive {h : Height} {t : Nat} (boundary : HasPartitionBoundary h b)
    (T : Tableau (b.scale t)) : fromHive boundary (toHive boundary T) = T := by
  simp only [fromHive, toHive, HiveLRArrays.fromHive_toHive, ofRows_toRows]

theorem toHive_fromHive {h : Height} {t : Nat} (boundary : HasPartitionBoundary h b)
    (y : Fiber n h t) : toHive boundary (fromHive boundary y) = y := by
  simp only [fromHive, toHive, toRows_ofRows, HiveLRArrays.toHive_fromHive]

/-- Compose the cell–row correspondence with K78's lattice bijection. -/
theorem latticeBijection {h : Height} (boundary : HasPartitionBoundary h b) (t : Nat) :
    ∃ f : Tableau (b.scale t) → Fiber n h t,
      (∀ ⦃x y⦄, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y) := by
  obtain ⟨f, injective, onto⟩ := HiveLRArrays.latticeBijection boundary t
  refine ⟨fun T => f (toRows T), ?_, ?_⟩
  · intro x y same
    have eq := congrArg ofRows (injective same)
    simpa only [ofRows_toRows] using eq
  · intro y
    obtain ⟨a, eq⟩ := onto y
    exact ⟨ofRows a, by simpa only [toRows_ofRows] using eq⟩

def zeroTableau (b : PartitionBoundary n) : Tableau (b.scale 0) :=
  ofRows (zeroArray b)

theorem scale_zero_no_cells (b : PartitionBoundary n) : ¬ Nonempty (Cell (b.scale 0)) := by
  rintro ⟨x⟩
  have bound := x.right
  change x.col < 0 * b.nu.part x.row at bound
  simp at bound

theorem scale_zero_unique (T : Tableau (b.scale 0)) : T = zeroTableau b := by
  rw [← ofRows_toRows T, HiveLRArrays.scale_zero_unique (toRows T)]
  rfl

theorem scale_zero_toHive {h : Height} (boundary : HasPartitionBoundary h b) :
    (toHive boundary (zeroTableau b)).val = fun _ => 0 := by
  simpa only [toHive, zeroTableau, toRows_ofRows] using HiveLRArrays.scale_zero_toHive boundary

/-- The intrinsic model supplies the lattice part of K72's LR interface.
The Schur coefficient count is an input. -/
theorem correspondence_of_tableau_counts {h : Height} {lr : HiveDichotomy.LR.LRCoefficient}
    (boundary : HasPartitionBoundary h b)
    (counts : ∀ t : Nat,
      HiveEhrhart.HasCount (Tableau (b.scale t)) (HiveDichotomy.LR.stretch lr b t)) :
    HiveDichotomy.LR.HiveLRLatticeCorrespondence h b (fun {_} b => Tableau b) lr :=
  ⟨counts, latticeBijection boundary⟩

section ZeroPadding

variable {m : Nat} {c : PartitionBoundary m}

/-- Agreement of the three zero-extended sequences, allowing different row counts. -/
structure SameParts (b : PartitionBoundary n) (c : PartitionBoundary m) : Prop where
  lambda : ∀ r, b.lambda.atIndex r = c.lambda.atIndex r
  mu : ∀ r, b.mu.atIndex r = c.mu.atIndex r
  nu : ∀ r, b.nu.atIndex r = c.nu.atIndex r

theorem SameParts.symm (same : SameParts b c) : SameParts c b :=
  ⟨fun r => (same.lambda r).symm, fun r => (same.mu r).symm, fun r => (same.nu r).symm⟩

private theorem parts_agree {p : Partition n} {q : Partition m}
    (same : ∀ r, p.atIndex r = q.atIndex r) (i : Fin n) (j : Fin m)
    (row : i.val = j.val) : p.part i = q.part j := by
  have eq' : p.atIndex i = q.atIndex j := (same i.val).trans (congrArg q.atIndex row)
  rw [atIndex_part, atIndex_part] at eq'
  exact Int.ofNat_inj.mp eq'

/-- A zero-padding change preserves the row number and absolute column of each cell. -/
def transportCell (same : SameParts b c) (x : Cell b) : Cell c := by
  have bound : x.row.val < m := by
    apply Decidable.byContradiction
    intro out
    have eq := same.nu x.row.val
    rw [atIndex_part b.nu x.row, Partition.atIndex, dif_neg out] at eq
    have right := x.right
    omega
  let j : Fin m := ⟨x.row.val, bound⟩
  exact ⟨j, x.col, parts_agree same.lambda x.row j rfl ▸ x.left,
    parts_agree same.nu x.row j rfl ▸ x.right⟩

@[simp] theorem transportCell_row (same : SameParts b c) (x : Cell b) :
    (transportCell same x).row.val = x.row.val := rfl

@[simp] theorem transportCell_col (same : SameParts b c) (x : Cell b) :
    (transportCell same x).col = x.col := rfl

theorem transportCell_inverse (same : SameParts b c) (x : Cell b) :
    transportCell same.symm (transportCell same x) = x :=
  Cell.ext (Fin.ext rfl) rfl

def transportFilling (same : SameParts b c) (T : Filling b) : Filling c :=
  fun x => T (transportCell same.symm x)

private theorem rowLeft_transport (same : SameParts b c) (T : Filling b)
    (i : Fin n) (j : Fin m) (row : i.val = j.val) :
    rowLeft (transportFilling same T) j = rowLeft T i := by
  have left := parts_agree same.lambda i j row
  have right := parts_agree same.nu i j row
  have length : width c j = width b i := by simp only [width, left, right]
  apply List.ext_getElem (by rw [length_rowLeft, length_rowLeft, length])
  intro k hk hk'
  simp only [rowLeft, List.getElem_ofFn, transportFilling]
  apply congrArg T
  apply Cell.ext
  · apply Fin.ext
    exact row.symm
  · change c.lambda.part j + k = b.lambda.part i + k
    rw [left]

private theorem rowLeft_nil_of_other_tail {T : Filling b} (same : SameParts b c) (i : Fin n)
    (out : ¬ i.val < m) : rowLeft T i = [] := by
  have eq := same.nu i.val
  rw [atIndex_part b.nu i, Partition.atIndex, dif_neg out] at eq
  exact (rowLeft_eq_nil_iff T i).mpr (by omega)

theorem rowWord_transport (same : SameParts b c) (T : Filling b) (r : Nat) :
    rowWord (transportFilling same T) r = rowWord T r := by
  unfold rowWord
  by_cases hn : r < n <;> by_cases hm : r < m
  · rw [dif_pos hn, dif_pos hm, rowLeft_transport same T ⟨r, hn⟩ ⟨r, hm⟩ rfl]
  · rw [dif_pos hn, dif_neg hm, rowLeft_nil_of_other_tail same ⟨r, hn⟩ hm]
    rfl
  · rw [dif_neg hn, dif_pos hm, rowLeft_nil_of_other_tail same.symm ⟨r, hm⟩ hn]
    rfl
  · rw [dif_neg hn, dif_neg hm]

private theorem readRows_transport (same : SameParts b c) (T : Filling b) (r : Nat) :
    readRows (transportFilling same T) r = readRows T r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [readRows, ih, rowWord_transport]

private theorem readRows_stable (T : Filling b) {r : Nat} (bound : n ≤ r) :
    readRows T r = word T := by
  induction r with
  | zero =>
    have : n = 0 := by omega
    exact congrArg (readRows T) this.symm
  | succ r ih =>
    by_cases same : n = r + 1
    · exact congrArg (readRows T) same.symm
    · have ge : n ≤ r := by omega
      simp [readRows, rowWord, Nat.not_lt_of_ge ge, ih ge]

theorem word_transport (same : SameParts b c) (T : Filling b) :
    word (transportFilling same T) = word T := by
  have hn := readRows_stable T (Nat.le_max_left n m)
  have hm := readRows_stable (transportFilling same T) (Nat.le_max_right n m)
  rw [← hm, readRows_transport, hn]

private theorem contained_atIndex (contained : Contained b) (r : Nat) :
    b.lambda.atIndex r ≤ b.nu.atIndex r := by
  by_cases hr : r < n
  · rw [atIndex_part b.lambda ⟨r, hr⟩, atIndex_part b.nu ⟨r, hr⟩]
    have := contained ⟨r, hr⟩
    omega
  · simp [Partition.atIndex, hr]

def transportTableau (same : SameParts b c) (T : Tableau b) : Tableau c := by
  refine ⟨transportFilling same T.val, ?_⟩
  refine ⟨?_, fun x => T.property.positive _, ?_, ?_, ?_, ?_⟩
  · intro j
    have le := contained_atIndex T.property.contained j
    rw [same.lambda, same.nu, atIndex_part c.lambda j, atIndex_part c.nu j] at le
    omega
  · intro x y row order
    have sameRow : x.row.val = y.row.val := congrArg Fin.val row
    exact T.property.weakRows _ _ (Fin.ext sameRow) order
  · intro x y row col
    exact T.property.strictColumns _ _ row col
  · intro s
    rw [word_transport, ← same.mu]
    exact T.property.content s
  · rw [word_transport]
    exact T.property.ballot

/-- Appending or removing zero parts preserves the intrinsic tableaux and their reading words. -/
theorem zero_padding_bijection (same : SameParts b c) :
    (∀ T : Tableau b, transportTableau same.symm (transportTableau same T) = T) ∧
      (∀ U : Tableau c, transportTableau same (transportTableau same.symm U) = U) := by
  constructor
  · intro T
    apply Subtype.ext
    funext x
    exact congrArg T.val (transportCell_inverse same x)
  · intro U
    apply Subtype.ext
    funext x
    exact congrArg U.val (transportCell_inverse same.symm x)

end ZeroPadding

end HiveLRCells

#check HiveLRCells.rows_bijection
#check HiveLRCells.latticeBijection
#check HiveLRCells.correspondence_of_tableau_counts
#check HiveLRCells.zero_padding_bijection

#print axioms HiveLRCells.row_letter_bound
#print axioms HiveLRCells.row_ballot_minimum
#print axioms HiveLRCells.word_row_ballot_minimum
#print axioms HiveLRCells.ballot_iff_slacks
#print axioms HiveLRCells.columns_iff_slacks
#print axioms HiveLRCells.eq_sortedBlocks_of_counts
#print axioms HiveLRCells.rows_bijection
#print axioms HiveLRCells.fromHive_toHive
#print axioms HiveLRCells.toHive_fromHive
#print axioms HiveLRCells.latticeBijection
#print axioms HiveLRCells.rowCounts_zero_tail
#print axioms HiveLRCells.content_zero_tail
#print axioms HiveLRCells.empty_row
#print axioms HiveLRCells.no_upper_neighbour_of_left_overhang
#print axioms HiveLRCells.scale_zero_no_cells
#print axioms HiveLRCells.scale_zero_unique
#print axioms HiveLRCells.scale_zero_toHive
#print axioms HiveLRCells.correspondence_of_tableau_counts
#print axioms HiveLRCells.word_transport
#print axioms HiveLRCells.zero_padding_bijection

