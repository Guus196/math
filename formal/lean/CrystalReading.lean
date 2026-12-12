import CrystalCells

namespace GeneralLR

open HiveFlowTransport HiveLRCells HiveLRArrays
open HiveLocal.Primitive (total)

variable {n : Nat} {b : PartitionBoundary n}

local instance : DecidableEq (Cell b) := fun x y =>
  if h : x.row = y.row ∧ x.col = y.col then isTrue (Cell.ext h.1 h.2)
  else isFalse (fun eq => h ⟨congrArg Cell.row eq, congrArg Cell.col eq⟩)

def rowCells (b : PartitionBoundary n) (r : Fin n) : List (Cell b) :=
  (List.ofFn (atOffset b r)).reverse

def readCells (b : PartitionBoundary n) : Nat → List (Cell b)
  | 0 => []
  | r + 1 => readCells b r ++ if hr : r < n then rowCells b ⟨r, hr⟩ else []

theorem rowCells_row {r : Fin n} {x : Cell b} (mem : x ∈ rowCells b r) : x.row = r := by
  rw [rowCells, List.mem_reverse, List.mem_ofFn] at mem
  obtain ⟨i, rfl⟩ := mem
  rfl

private theorem rowCells_mem (x : Cell b) : x ∈ rowCells b x.row := by
  rw [rowCells, List.mem_reverse, List.mem_ofFn]
  let j : Fin (width b x.row) := ⟨x.col - b.lambda.part x.row, by
    have := x.left
    have := x.right
    unfold width
    omega⟩
  refine ⟨j, Cell.ext rfl ?_⟩
  have := x.left
  change b.lambda.part x.row + (x.col - b.lambda.part x.row) = x.col
  omega

private theorem rowCells_ordered (b : PartitionBoundary n) (r : Fin n) :
    (rowCells b r).Pairwise fun x y => y.col < x.col := by
  rw [rowCells, List.pairwise_reverse, List.pairwise_iff_getElem]
  intro i j _ _ lt
  simp only [List.getElem_ofFn, atOffset]
  omega

private theorem rowCells_nodup (b : PartitionBoundary n) (r : Fin n) : (rowCells b r).Nodup :=
  (rowCells_ordered b r).imp (fun lt (eq : _ = _) => (Nat.ne_of_lt lt) (congrArg Cell.col eq.symm))

theorem rowCells_split (x : Cell b) : ∃ pre post,
    rowCells b x.row = pre ++ x :: post ∧
      (∀ y ∈ pre, x.col < y.col) ∧ (∀ y ∈ post, y.col < x.col) := by
  obtain ⟨pre, post, eq⟩ := List.append_of_mem (rowCells_mem x)
  have ord := rowCells_ordered b x.row
  rw [eq, List.pairwise_append, List.pairwise_cons] at ord
  exact ⟨pre, post, eq, fun y hy => ord.2.2 y hy x (by simp), ord.2.1.1⟩

@[simp] theorem map_rowCells (T : Filling b) (r : Fin n) : (rowCells b r).map T = rowWord T r := by
  simp only [rowCells, rowWord, r.isLt, dite_true, rowLeft, List.map_reverse]
  apply congrArg List.reverse
  refine List.ext_getElem (by simp) ?_
  intro i _ _
  simp

@[simp] theorem map_readCells (T : Filling b) (i : Nat) : (readCells b i).map T = readRows T i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [readCells, readRows, List.map_append, ih]
    by_cases h : i < n
    · rw [dif_pos h, map_rowCells]
    · simp [h, rowWord]

theorem readCells_row {i : Nat} {x : Cell b} (mem : x ∈ readCells b i) : x.row.val < i := by
  induction i with
  | zero => simp [readCells] at mem
  | succ i ih =>
    rw [readCells, List.mem_append] at mem
    rcases mem with old | new
    · exact Nat.lt_succ_of_lt (ih old)
    · split at new
      · have row := rowCells_row new
        rw [row]
        exact Nat.lt_succ_self _
      · simp at new

private theorem readCells_nodup (b : PartitionBoundary n) (i : Nat) : (readCells b i).Nodup := by
  induction i with
  | zero => simp [readCells]
  | succ i ih =>
    rw [readCells]
    split
    · apply List.pairwise_append.mpr
      refine ⟨ih, rowCells_nodup _ _, ?_⟩
      intro x hx y hy eq
      subst y
      have lt := readCells_row hx
      have row := rowCells_row hy
      rw [row] at lt
      exact Nat.lt_irrefl _ lt
    · simpa

private theorem readCells_prefix (b : PartitionBoundary n) {i j : Nat} (le : i ≤ j) :
    (readCells b i).IsPrefix (readCells b j) := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    rw [eq]
    exact ⟨[], by simp⟩
  | succ j ih =>
    by_cases eq : i = j + 1
    · rw [eq]; exact ⟨[], by simp⟩
    · exact List.IsPrefix.trans (ih (by omega)) ⟨_, rfl⟩

private theorem readCells_split (x : Cell b) {pre post : List (Cell b)}
    (row : rowCells b x.row = pre ++ x :: post) : ∃ tail,
    readCells b n = (readCells b x.row.val ++ pre) ++ x :: (post ++ tail) := by
  obtain ⟨tail, prefixEq⟩ := readCells_prefix b x.row.isLt
  refine ⟨tail, ?_⟩
  rw [← prefixEq, readCells, dif_pos x.row.isLt, row]
  simp [List.append_assoc]

theorem readCells_contains (x : Cell b) : x ∈ readCells b n := by
  obtain ⟨pre, post, split, _, _⟩ := rowCells_split x
  obtain ⟨tail, eq⟩ := readCells_split x split
  rw [eq]
  simp

def hit (P : Nat → Bool) (a : Nat) : Int := if P a then 1 else 0

private theorem map_relabel_same (T : Filling b) (x : Cell b) (a : Nat) {l : List (Cell b)}
    (absent : x ∉ l) : l.map (relabel T x a) = l.map T := by
  apply List.map_congr_left
  intro y mem
  exact relabel_other T x a (fun eq => absent (eq ▸ mem))

private theorem countP_relabel (T : Filling b) (x : Cell b) (a : Nat) (P : Nat → Bool)
    {l : List (Cell b)} (nd : l.Nodup) :
    ((l.map (relabel T x a)).countP P : Int) =
      ((l.map T).countP P : Int) + if x ∈ l then hit P a - hit P (T x) else 0 := by
  by_cases mem : x ∈ l
  · obtain ⟨pre, post, rfl⟩ := List.append_of_mem mem
    have nd' := List.pairwise_append.mp nd
    have noPre : x ∉ pre := fun hx => nd'.2.2 _ hx _ (by simp) rfl
    have noPost : x ∉ post := (List.nodup_cons.mp nd'.2.1).1
    simp only [List.map_append, List.map_cons, List.countP_append, List.countP_cons,
      map_relabel_same T x a noPre, map_relabel_same T x a noPost, relabel_self,
      Int.natCast_add, if_pos mem, hit]
    cases P a <;> cases P (T x) <;> simp <;> omega
  · simp [map_relabel_same T x a mem, mem]

theorem rowCounts_relabel (T : Filling b) (x : Cell b) (a : Nat) (r s : Nat) :
    rowCounts (relabel T x a) r s = rowCounts T r s +
      if r = x.row.val then hit (· == s + 1) a - hit (· == s + 1) (T x) else 0 := by
  by_cases hr : r < n
  · let row : Fin n := ⟨r, hr⟩
    have mem : x ∈ rowCells b row ↔ r = x.row.val := by
      constructor
      · exact fun h => (congrArg Fin.val (rowCells_row h)).symm
      · intro same
        rw [show row = x.row from Fin.ext same]
        exact rowCells_mem x
    have eq := countP_relabel T x a (· == s + 1) (rowCells_nodup b row)
    simpa only [map_rowCells, mem, ← List.count_eq_countP, rowCounts] using eq
  · have ne : r ≠ x.row.val := by have := x.row.isLt; omega
    simp [rowCounts_zero_tail _ (Nat.le_of_not_gt hr), ne]

theorem wordCount_relabel (T : Filling b) (x : Cell b) (a : Nat) (s : Nat) :
    ((word (relabel T x a)).count (s + 1) : Int) = ((word T).count (s + 1) : Int) +
      hit (· == s + 1) a - hit (· == s + 1) (T x) := by
  have here := readCells_contains x
  have eq := countP_relabel T x a (· == s + 1) (readCells_nodup b n)
  simp only [map_readCells, ← List.count_eq_countP, if_pos here] at eq
  unfold word
  omega

theorem cutoff_relabel (T : Filling b) (x : Cell b) (a : Nat) (pos : ∀ y, 0 < T y)
    (newPos : 0 < a) (r : Fin n) (s : Nat) :
    rightBoundary (relabel T x a) r s = rightBoundary T r s +
      if r = x.row then hit (fun c => decide (c ≤ s)) a - hit (fun c => decide (c ≤ s)) (T x) else 0 := by
  have newAll (y : Cell b) : 0 < relabel T x a y := by
    classical
    by_cases eq : y = x
    · simpa [eq] using newPos
    · rw [relabel_other _ _ _ eq]; exact pos y
  have mem : x ∈ rowCells b r ↔ r = x.row := by
    constructor
    · exact fun h => (rowCells_row h).symm
    · intro eq; rw [eq]; exact rowCells_mem x
  have h := countP_relabel T x a (fun c => decide (c < s + 1)) (rowCells_nodup b r)
  simp only [map_rowCells, rowWord, r.isLt, dite_true, List.countP_reverse, mem, Nat.lt_succ_iff] at h
  simp only [rightBoundary, rowPrefix_count pos, rowPrefix_count newAll, Nat.lt_succ_iff]
  rw [h, Int.add_assoc]

theorem rowMin_relabel {T : Filling b} (x : Cell b) (k a r : Nat) :
    rowMin (relabel T x a) r k = rowMin T r k +
      (if x.row.val < r then hit (· == k + 1) a - hit (· == k + 1) (T x) else 0) -
      (if x.row.val ≤ r then hit (· == k + 2) a - hit (· == k + 2) (T x) else 0) := by
  have pref (i s : Nat) : letterPrefix (rowCounts (relabel T x a)) i s =
      letterPrefix (rowCounts T) i s +
      if x.row.val < i then hit (· == s + 1) a - hit (· == s + 1) (T x) else 0 := by
    induction i with
    | zero => simp [letterPrefix, total]
    | succ i ih =>
      simp only [letterPrefix, total] at ih ⊢
      rw [ih, rowCounts_relabel]
      by_cases lt : x.row.val < i
      · simp [lt, show i ≠ x.row.val by omega, show x.row.val < i + 1 by omega]
        omega
      · by_cases eq : i = x.row.val
        · simp [lt, eq]
          omega
        · simp [lt, eq, show ¬ x.row.val < i + 1 by omega]
  simp only [rowMin, ballotSlack, pref, Nat.lt_succ_iff, show k + 1 + 1 = k + 2 from rfl]
  omega

private theorem height_append (u v : List Nat) (k : Nat) :
    ballotHeight (u ++ v) k = ballotHeight u k + ballotHeight v k := by
  simp only [ballotHeight, List.count_append, Int.natCast_add]
  omega

private theorem word_mark {T : Filling b} (x : Cell b) {pre post : List (Cell b)}
    (row : rowCells b x.row = pre ++ x :: post) (a : Nat) : ∃ p q : List Nat,
    p = readRows T x.row.val ++ pre.map T ∧ word T = p ++ T x :: q ∧
      word (relabel T x a) = p ++ a :: q := by
  obtain ⟨tail, eq⟩ := readCells_split x row
  have nd := readCells_nodup b n
  rw [eq] at nd
  have parts := List.pairwise_append.mp nd
  have noPre : x ∉ readCells b x.row.val ++ pre := fun hx => parts.2.2 _ hx _ (by simp) rfl
  have noPost : x ∉ post ++ tail := (List.nodup_cons.mp parts.2.1).1
  refine ⟨(readCells b x.row.val ++ pre).map T, (post ++ tail).map T, by simp, ?_, ?_⟩
  · rw [word, ← map_readCells, eq, List.map_append, List.map_cons]
  · rw [word, ← map_readCells, eq, List.map_append, List.map_cons, relabel_self,
      map_relabel_same T x a noPre, map_relabel_same T x a noPost]

theorem lower_mark {T : Filling b} (semi : Semistandard T) (r : Fin n) (k : Nat)
    (has : 0 < rowCounts T r (k + 1)) : ∃ p q : List Nat,
      word T = p ++ (k + 2) :: q ∧ word (relabel T (lowerCell semi r k has) (k + 1)) = p ++ (k + 1) :: q ∧
      ballotHeight (p ++ [k + 2]) k = rowMin T r k := by
  let x := lowerCell semi r k has
  have old : T x = k + 2 := lowerCell_letter semi r k has
  have xCol : (x.col : Int) = rightBoundary T r (k + 1) := lowerCell_col semi r k has
  have xRow : x.row = r := rfl
  obtain ⟨pre, post, row, before, after⟩ := rowCells_split x
  obtain ⟨p, q, pEq, wEq, newEq⟩ := word_mark (T := T) x row (k + 1)
  rw [old] at wEq
  refine ⟨p, q, wEq, newEq, ?_⟩
  have noPlus : (pre.map T).count (k + 1) = 0 := by
    apply List.count_eq_zero_of_not_mem
    rintro h
    obtain ⟨y, mem, eq⟩ := List.mem_map.mp h
    have col := before y mem
    have yRow := rowCells_row (row ▸ List.mem_append_left (x :: post) mem : y ∈ rowCells b x.row)
    have le := semi.weak x y yRow.symm (Nat.le_of_lt col)
    omega
  have noMinus : (post.map T).count (k + 2) = 0 := by
    apply List.count_eq_zero_of_not_mem
    rintro h
    obtain ⟨y, mem, eq⟩ := List.mem_map.mp h
    have col := after y mem
    have yRow := rowCells_row (row ▸ List.mem_append_right pre (List.mem_cons_of_mem x mem) : y ∈ rowCells b x.row)
    have lt := letter_lt_iff_col_lt semi.positive semi.weak y (k + 1)
    rw [yRow, xRow] at lt
    omega
  have count : rowCounts T r (k + 1) = ((pre.map T).count (k + 2) : Int) + 1 := by
    rw [← xRow, rowCounts, ← map_rowCells, row, List.map_append, List.map_cons, old,
      List.count_append, List.count_cons_self, noMinus, Nat.add_zero, Int.natCast_add]
    rfl
  rw [pEq, xRow, height_append, height_append, rowMin_eq, count]
  simp [ballotHeight, noPlus, show k + 2 ≠ k + 1 by omega]
  omega

theorem raise_mark {T : Filling b} (semi : Semistandard T) (r : Fin n) (k : Nat)
    (has : 0 < rowCounts T r k) : ∃ p q : List Nat,
      word T = p ++ (k + 1) :: q ∧ word (relabel T (raiseCell semi r k has) (k + 2)) = p ++ (k + 2) :: q ∧
      ballotHeight p k = rowMin T r k := by
  let x := raiseCell semi r k has
  have old : T x = k + 1 := raiseCell_letter semi r k has
  have xCol : (x.col : Int) = rightBoundary T r (k + 1) - 1 := raiseCell_col semi r k has
  have xRow : x.row = r := rfl
  obtain ⟨pre, post, row, before, after⟩ := rowCells_split x
  obtain ⟨p, q, pEq, wEq, newEq⟩ := word_mark (T := T) x row (k + 2)
  rw [old] at wEq
  refine ⟨p, q, wEq, newEq, ?_⟩
  have noPlus : (pre.map T).count (k + 1) = 0 := by
    apply List.count_eq_zero_of_not_mem
    rintro h
    obtain ⟨y, mem, eq⟩ := List.mem_map.mp h
    have col := before y mem
    have yRow := rowCells_row (row ▸ List.mem_append_left (x :: post) mem : y ∈ rowCells b x.row)
    have lt := letter_lt_iff_col_lt semi.positive semi.weak y (k + 1)
    rw [yRow, xRow] at lt
    omega
  have noMinus : (post.map T).count (k + 2) = 0 := by
    apply List.count_eq_zero_of_not_mem
    rintro h
    obtain ⟨y, mem, eq⟩ := List.mem_map.mp h
    have col := after y mem
    have yRow := rowCells_row (row ▸ List.mem_append_right pre (List.mem_cons_of_mem x mem) : y ∈ rowCells b x.row)
    have le := semi.weak y x yRow (Nat.le_of_lt col)
    omega
  have count : rowCounts T r (k + 1) = ((pre.map T).count (k + 2) : Int) := by
    rw [← xRow, rowCounts, ← map_rowCells, row, List.map_append, List.map_cons, old,
      List.count_append, List.count_cons_of_ne (by omega), noMinus, Nat.add_zero]
  rw [pEq, xRow, height_append, rowMin_eq, count]
  simp [ballotHeight, noPlus]
  omega

end GeneralLR
