import KTT

namespace IntrinsicLR

/-- A partition padded to three parts, including the empty partition. -/
structure Partition where
  first : Nat
  second : Nat
  third : Nat
  second_le_first : second ≤ first
  third_le_second : third ≤ second

def Partition.part (p : Partition) (i : Fin 3) : Nat :=
  if i.val = 0 then p.first else if i.val = 1 then p.second else p.third

/-- The outer and inner partitions of a skew diagram. -/
structure Shape where
  outer : Partition
  inner : Partition
  contained : ∀ i : Fin 3, inner.part i ≤ outer.part i

def Shape.width (S : Shape) (i : Fin 3) : Nat :=
  S.outer.part i - S.inner.part i

/-- Columns are zero-based, so row i occupies [inner_i, outer_i). -/
structure Cell (S : Shape) where
  row : Fin 3
  col : Nat
  left : S.inner.part row ≤ col
  right : col < S.outer.part row

theorem Cell.ext {S : Shape} {x y : Cell S} (hr : x.row = y.row) (hc : x.col = y.col) :
    x = y := by
  cases x
  cases y
  cases hr
  cases hc
  rfl

def readCell (S : Shape) (i : Fin 3) (j : Fin (S.width i)) : Cell S :=
  ⟨i, S.outer.part i - 1 - j.val, by
    have := j.isLt
    unfold Shape.width at *
    omega, by
    have := j.isLt
    unfold Shape.width at *
    omega⟩

theorem readCell_injective (S : Shape) (i : Fin 3)
    {j k : Fin (S.width i)} (h : readCell S i j = readCell S i k) : j = k := by
  apply Fin.ext
  have hj := j.isLt
  have hk := k.isLt
  have hc := congrArg Cell.col h
  change S.outer.part i - 1 - j.val = S.outer.part i - 1 - k.val at hc
  unfold Shape.width at hj hk
  omega

abbrev Filling (S : Shape) := Cell S → Nat

def rowWord {S : Shape} (T : Filling S) (i : Fin 3) : List Nat :=
  List.ofFn fun j => T (readCell S i j)

theorem rowWord_eq_nil_iff {S : Shape} (T : Filling S) (i : Fin 3) :
    rowWord T i = [] ↔ S.inner.part i = S.outer.part i := by
  rw [List.eq_nil_iff_length_eq_zero]
  have hi := S.contained i
  simp only [rowWord, List.length_ofFn, Shape.width]
  omega

/-- Read each row right to left, starting at the top. -/
def word {S : Shape} (T : Filling S) : List Nat :=
  rowWord T 0 ++ rowWord T 1 ++ rowWord T 2

def WeakRows {S : Shape} (T : Filling S) : Prop :=
  ∀ x y, x.row = y.row → x.col ≤ y.col → T x ≤ T y

def StrictColumns {S : Shape} (T : Filling S) : Prop :=
  ∀ x y, x.row.val + 1 = y.row.val → x.col = y.col → T x < T y

def Partition.multiplicity (p : Partition) (k : Nat) : Nat :=
  if k = 1 then p.first else if k = 2 then p.second else if k = 3 then p.third else 0

def HasContent {S : Shape} (T : Filling S) (ν : Partition) : Prop :=
  ∀ k : Nat, (word T).count k = ν.multiplicity k

/-- Counts of adjacent positive letters are ordered in every prefix. -/
def Ballot (w : List Nat) : Prop :=
  ∀ n k : Nat, (w.take n).count (k + 2) ≤ (w.take n).count (k + 1)

/-- The intrinsic conditions use geometric cells and the reading word. -/
structure IsLR {S : Shape} (T : Filling S) (ν : Partition) : Prop where
  positive : ∀ x, 0 < T x
  weakRows : WeakRows T
  strictColumns : StrictColumns T
  content : HasContent T ν
  ballot : Ballot (word T)

abbrev Tableau (S : Shape) (ν : Partition) := {T : Filling S // IsLR T ν}

private theorem ballot_prefix {u v : List Nat} (h : Ballot (u ++ v)) : Ballot u := by
  intro n k
  by_cases hn : n ≤ u.length
  · simpa only [List.take_append_of_le_length hn] using h n k
  · simpa only [List.take_left, List.take_of_length_le (by omega : u.length ≤ n)]
      using h u.length k

private theorem ballot_counts {w : List Nat} (h : Ballot w) (k : Nat) :
    w.count (k + 2) ≤ w.count (k + 1) := by
  simpa only [List.take_length] using h w.length k

/-- In a descending row, a head above the previous bound plus one violates
ballot at the prefix ending at that head. This also covers an empty row. -/
theorem ballot_row_bound {pre row rest : List Nat} {b : Nat}
    (h : Ballot (pre ++ row ++ rest))
    (hpre : ∀ x ∈ pre, x ≤ b) (hrow : row.Pairwise (· ≥ ·)) :
    ∀ x ∈ row, x ≤ b + 1 := by
  cases row with
  | nil => simp
  | cons a tail =>
    have ha : a ≤ b + 1 := by
      apply Decidable.byContradiction
      intro hn
      let k := a - 2
      have he : k + 2 = a := by omega
      have hp₁ : pre.count (k + 1) = 0 :=
        List.count_eq_zero_of_not_mem fun hm => by have := hpre _ hm; omega
      have hp₂ : pre.count a = 0 :=
        List.count_eq_zero_of_not_mem fun hm => by have := hpre _ hm; omega
      have hk : k + 1 ≠ a := by omega
      have hp : Ballot (pre ++ [a]) := by
        apply ballot_prefix (v := tail ++ rest)
        simpa only [List.append_assoc, List.singleton_append, List.cons_append] using h
      have hh := ballot_counts hp k
      simp [he, hp₁, hp₂, hk, Ne.symm hk] at hh
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · have hxa := (List.pairwise_cons.mp hrow).1 _ hx
      omega

private theorem count_replicate_eq (a n k : Nat) :
    (List.replicate n a).count k = if k = a then n else 0 := by
  by_cases h : k = a
  · subst k
    simp
  · simp [List.count_replicate, h, Ne.symm h]

/-- Adding a constant run creates a new upper bound only for the pair
whose larger letter is the run's letter. -/
theorem ballot_append_run (pre : List Nat) (a n : Nat) :
    Ballot (pre ++ List.replicate n a) ↔
      Ballot pre ∧ (2 ≤ a → pre.count a + n ≤ pre.count (a - 1)) := by
  constructor
  · intro h
    refine ⟨ballot_prefix h, fun ha => ?_⟩
    have hk : a - 2 + 2 = a := by omega
    have hj : a - 2 + 1 = a - 1 := by omega
    have hn : a - 1 ≠ a := by omega
    simpa [List.count_append, count_replicate_eq, hk, hj, hn] using ballot_counts h (a - 2)
  · rintro ⟨hpre, hrun⟩ i k
    by_cases hi : i ≤ pre.length
    · simpa only [List.take_append_of_le_length hi] using hpre i k
    rw [List.take_append_eq_append_take, List.take_of_length_le (by omega : pre.length ≤ i),
      List.take_replicate, List.count_append, List.count_append, count_replicate_eq, count_replicate_eq]
    by_cases hk : k + 2 = a
    · have hj : k + 1 ≠ a := by omega
      have he : a - 1 = k + 1 := by omega
      have hr := hrun (by omega : 2 ≤ a)
      have hm := Nat.min_le_right (i - pre.length) n
      simp only [hk, hj, if_true, if_false, Nat.add_zero]
      rw [he] at hr
      omega
    · have hc := ballot_counts hpre k
      simp only [hk, if_false, Nat.add_zero]
      omega

theorem rowWord_descending {S : Shape} {T : Filling S} (h : WeakRows T) (i : Fin 3) :
    (rowWord T i).Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]
  intro j k hj hk hjk
  simp only [rowWord, List.getElem_ofFn]
  have hc : S.outer.part i - 1 - k ≤ S.outer.part i - 1 - j := by omega
  exact h (readCell S i ⟨k, by simpa [rowWord] using hk⟩)
    (readCell S i ⟨j, by simpa [rowWord] using hj⟩) rfl hc

private theorem rowWord_row_bound {S : Shape} {T : Filling S}
    (hw : WeakRows T) (hb : Ballot (word T)) :
    ∀ (i : Fin 3) x, x ∈ rowWord T i → x ≤ i.val + 1 := by
  have h₀ : ∀ x ∈ rowWord T 0, x ≤ 0 + 1 :=
    ballot_row_bound (pre := []) (row := rowWord T 0) (rest := rowWord T 1 ++ rowWord T 2)
      (by simpa [word, List.append_assoc] using hb) (by simp) (rowWord_descending hw 0)
  have h₁ : ∀ x ∈ rowWord T 1, x ≤ 1 + 1 :=
    ballot_row_bound hb h₀ (rowWord_descending hw 1)
  have h₂ : ∀ x ∈ rowWord T 2, x ≤ 2 + 1 :=
    ballot_row_bound (pre := rowWord T 0 ++ rowWord T 1) (rest := [])
      (by simpa only [word, List.append_nil] using hb)
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · have := h₀ _ hx
          omega
        · exact h₁ _ hx) (rowWord_descending hw 2)
  intro i x hx
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have := i.isLt; omega
  rcases hi with hi | hi | hi
  · have e : i = 0 := Fin.ext hi
    subst i
    exact h₀ x hx
  · have e : i = 1 := Fin.ext hi
    subst i
    exact h₁ x hx
  · have e : i = 2 := Fin.ext hi
    subst i
    exact h₂ x hx

theorem readCell_surjective {S : Shape} (x : Cell S) :
    ∃ j : Fin (S.width x.row), readCell S x.row j = x := by
  have hl := x.left
  have hr := x.right
  let j : Fin (S.width x.row) :=
    ⟨S.outer.part x.row - 1 - x.col, by unfold Shape.width; omega⟩
  refine ⟨j, Cell.ext rfl ?_⟩
  dsimp [readCell, j]
  omega

private theorem entry_mem_rowWord {S : Shape} (T : Filling S) (x : Cell S) :
    T x ∈ rowWord T x.row := by
  obtain ⟨j, hj⟩ := readCell_surjective x
  exact List.mem_ofFn.mpr ⟨j, congrArg T hj⟩

/-- The row alphabet is a consequence of row monotonicity and the intrinsic
ballot condition, even for fillings whose entries have no declared upper bound. -/
theorem row_letter_bound {S : Shape} {T : Filling S} (hw : WeakRows T)
    (hb : Ballot (word T)) (x : Cell S) : T x ≤ x.row.val + 1 :=
  rowWord_row_bound hw hb _ _ (entry_mem_rowWord T x)

/-- There are no letters above three, independently of any content assumption. -/
theorem word_count_eq_zero_above_three {S : Shape} {T : Filling S} (hw : WeakRows T)
    (hb : Ballot (word T)) {k : Nat} (hk : 3 < k) : (word T).count k = 0 := by
  apply List.count_eq_zero_of_not_mem
  simp only [word, List.mem_append]
  rintro ((hm | hm) | hm)
  · have := rowWord_row_bound hw hb 0 k hm
    change k ≤ 1 at this
    omega
  · have := rowWord_row_bound hw hb 1 k hm
    change k ≤ 2 at this
    omega
  · have := rowWord_row_bound hw hb 2 k hm
    change k ≤ 3 at this
    omega

#print axioms readCell_injective
#print axioms readCell_surjective
#print axioms rowWord_eq_nil_iff
#print axioms word_count_eq_zero_above_three
#print axioms ballot_row_bound
#print axioms ballot_append_run
#print axioms row_letter_bound


private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have hb := i.isLt
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private def runs (a b c : Nat) : List Nat :=
  List.replicate c 3 ++ List.replicate b 2 ++ List.replicate a 1

private theorem count_runs (a b c k : Nat) :
    (runs a b c).count k =
      (if k = 3 then c else 0) + (if k = 2 then b else 0) + (if k = 1 then a else 0) := by
  simp only [runs, List.count_append, count_replicate_eq]

private theorem runs_descending (a b c : Nat) :
    (runs a b c).Pairwise (· ≥ ·) := by
  simp [runs, List.pairwise_append]
  intros
  omega

private theorem sorted_runs {w : List Nat} (hd : w.Pairwise (· ≥ ·))
    (h : ∀ x ∈ w, 0 < x ∧ x ≤ 3) :
    w = runs (w.count 1) (w.count 2) (w.count 3) := by
  apply List.Perm.eq_of_sorted (le := (· ≥ ·)) (fun _ _ _ _ h₁ h₂ => Nat.le_antisymm h₂ h₁)
    hd (runs_descending _ _ _)
  apply List.perm_iff_count.mpr
  intro k
  rw [count_runs]
  by_cases hk : k = 1 ∨ k = 2 ∨ k = 3
  · rcases hk with rfl | rfl | rfl <;> simp
  · have hn : k ∉ w := fun hm => by have := h _ hm; omega
    rw [List.count_eq_zero_of_not_mem hn]
    simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega]

/-- The nonnegative multiplicities used internally to construct a filling. -/
private structure Counts where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat

private structure Blocks where
  ones : Nat
  twos : Nat
  threes : Nat

private def rowBlocks (s : Counts) (i : Fin 3) : Blocks :=
  if i.val = 0 then ⟨s.a, 0, 0⟩
  else if i.val = 1 then ⟨s.b, s.c, 0⟩
  else ⟨s.d, s.e, s.f⟩

private def rowPattern (s : Counts) (i : Fin 3) : List Nat :=
  let b := rowBlocks s i
  runs b.ones b.twos b.threes

private def extract {S : Shape} (T : Filling S) : Counts :=
  let top := rowWord T 0
  let middle := rowWord T 1
  let bottom := rowWord T 2
  ⟨top.count 1, middle.count 1, middle.count 2, bottom.count 1, bottom.count 2, bottom.count 3⟩

private theorem rowWord_extract {S : Shape} {T : Filling S}
    (hp : ∀ x, 0 < T x) (hw : WeakRows T) (hb : Ballot (word T)) (i : Fin 3) :
    rowWord T i = rowPattern (extract T) i := by
  have hcap := rowWord_row_bound hw hb
  have hzero (i : Fin 3) (k : Nat) (hk : i.val + 1 < k) : (rowWord T i).count k = 0 :=
    List.count_eq_zero_of_not_mem fun hm => by have := hcap i k hm; omega
  have hcanon := sorted_runs (rowWord_descending hw i) (fun x hx => by
    have hu := hcap i x hx
    have hi := i.isLt
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨hp _, by omega⟩)
  rcases fin3_cases i with rfl | rfl | rfl
  · simpa [rowPattern, rowBlocks, extract, hzero 0 2 (by decide), hzero 0 3 (by decide)]
      using hcanon
  · simpa [rowPattern, rowBlocks, extract, hzero 1 3 (by decide)] using hcanon
  · simpa [rowPattern, rowBlocks, extract] using hcanon

private def Fits (S : Shape) (s : Counts) : Prop :=
  ∀ i, (rowPattern s i).length = S.width i

private theorem fits_iff {S : Shape} {s : Counts} :
    Fits S s ↔ s.a = S.width 0 ∧ s.b + s.c = S.width 1 ∧ s.d + s.e + s.f = S.width 2 := by
  have hlen (i : Fin 3) : (rowPattern s i).length =
      (rowBlocks s i).ones + (rowBlocks s i).twos + (rowBlocks s i).threes := by
    simp [rowPattern, runs]
    omega
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [hlen, rowBlocks] using h 0
    · simpa [hlen, rowBlocks] using h 1
    · simpa [hlen, rowBlocks] using h 2
  · rintro ⟨h₀, h₁, h₂⟩ i
    rcases fin3_cases i with rfl | rfl | rfl
    · simpa [hlen, rowBlocks] using h₀
    · simpa [hlen, rowBlocks] using h₁
    · simpa [hlen, rowBlocks] using h₂

private def paint (S : Shape) (s : Counts) : Filling S := fun x =>
  let b := rowBlocks s x.row
  if x.col < S.inner.part x.row + b.ones then 1
  else if x.col < S.inner.part x.row + b.ones + b.twos then 2
  else 3

private theorem get_runs (a b c j : Nat) (hj : j < (runs a b c).length) :
    (runs a b c)[j] = if j < c then 3 else if j < c + b then 2 else 1 := by
  unfold runs
  by_cases h : j < c + b
  · rw [List.getElem_append_left (by simpa using h)]
    by_cases hc : j < c
    · rw [List.getElem_append_left (by simpa using hc)]
      simp [hc]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt hc)]
      simp [hc, h]
  · have hc : ¬ j < c := by omega
    rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h)]
    simp [h, hc]

private theorem rowWord_paint {S : Shape} {s : Counts} (h : Fits S s) (i : Fin 3) :
    rowWord (paint S s) i = rowPattern s i := by
  apply List.ext_getElem (by simpa [rowWord] using (h i).symm)
  intro j hj hj'
  simp only [rowWord, List.getElem_ofFn, paint, readCell, rowPattern]
  rw [get_runs]
  have hi := S.contained i
  have hs := h i
  simp only [rowPattern, runs, List.length_append, List.length_replicate, Shape.width] at hs
  have hl : j < S.outer.part i - S.inner.part i := by simpa [rowWord, Shape.width] using hj
  split <;> (repeat' split) <;> omega

private theorem rowWord_injective {S : Shape} {T U : Filling S}
    (h : ∀ i, rowWord T i = rowWord U i) : T = U := by
  funext x
  obtain ⟨j, hj⟩ := readCell_surjective x
  have ht : j.val < (rowWord T x.row).length := by simp [rowWord]
  have hu : j.val < (rowWord U x.row).length := by simp [rowWord]
  have he : (rowWord T x.row)[j.val] = (rowWord U x.row)[j.val] := by
    apply List.getElem_of_eq (h x.row)
  simpa only [rowWord, List.getElem_ofFn, hj] using he

private theorem fits_extract {S : Shape} {T : Filling S}
    (hp : ∀ x, 0 < T x) (hw : WeakRows T) (hb : Ballot (word T)) : Fits S (extract T) := by
  intro i
  rw [← rowWord_extract hp hw hb i]
  simp [rowWord]

private theorem paint_extract {S : Shape} {T : Filling S}
    (hp : ∀ x, 0 < T x) (hw : WeakRows T) (hb : Ballot (word T)) :
    paint S (extract T) = T := by
  apply rowWord_injective
  intro i
  rw [rowWord_paint (fits_extract hp hw hb) i, ← rowWord_extract hp hw hb i]

private theorem extract_paint {S : Shape} {s : Counts} (h : Fits S s) :
    extract (paint S s) = s := by
  cases s
  simp [extract, rowWord_paint h, rowPattern, rowBlocks, count_runs]

private theorem positive_paint (S : Shape) (s : Counts) (x : Cell S) :
    0 < paint S s x := by
  simp only [paint]
  split <;> (try split) <;> decide

private theorem weakRows_paint (S : Shape) (s : Counts) :
    WeakRows (paint S s) := by
  intro x y hr hc
  simp only [paint]
  rw [hr]
  split <;> (repeat' split) <;> omega


private def readingPattern (s : Counts) : List Nat :=
  rowPattern s 0 ++ rowPattern s 1 ++ rowPattern s 2

private theorem word_paint {S : Shape} {s : Counts} (h : Fits S s) :
    word (paint S s) = readingPattern s := by
  simp only [word, readingPattern, rowWord_paint h]

private theorem ballot_paint_iff {S : Shape} {s : Counts} (h : Fits S s) :
    Ballot (word (paint S s)) ↔ s.c ≤ s.a ∧ s.f ≤ s.c ∧ s.c + s.e ≤ s.a + s.b := by
  have hn : Ballot [] := by simp [Ballot]
  have hone : Ballot (List.replicate s.a 1) := by
    simpa using (ballot_append_run [] 1 s.a).2 ⟨hn, by intro ha; omega⟩
  rw [word_paint h]
  simp [readingPattern, rowPattern, rowBlocks, runs, ← List.append_assoc, ballot_append_run,
    hone, List.count_replicate, and_assoc]

private theorem content_paint_iff {S : Shape} {s : Counts} {ν : Partition} (h : Fits S s) :
    HasContent (paint S s) ν ↔
      s.a + s.b + s.d = ν.first ∧ s.c + s.e = ν.second ∧ s.f = ν.third := by
  unfold HasContent
  rw [word_paint h]
  constructor
  · intro hc
    exact ⟨by simpa [readingPattern, rowPattern, rowBlocks, count_runs, Partition.multiplicity, Nat.add_assoc]
        using hc 1,
      by simpa [readingPattern, rowPattern, rowBlocks, count_runs, Partition.multiplicity, Nat.add_assoc]
        using hc 2,
      by simpa [readingPattern, rowPattern, rowBlocks, count_runs, Partition.multiplicity, Nat.add_assoc]
        using hc 3⟩
  · rintro ⟨h₁, h₂, h₃⟩ k
    simp only [Nat.add_assoc] at h₁
    by_cases hk : k = 1 ∨ k = 2 ∨ k = 3
    · rcases hk with rfl | rfl | rfl <;>
        simp [readingPattern, rowPattern, rowBlocks, count_runs, Partition.multiplicity, Nat.add_assoc, *]
    · simp [readingPattern, rowPattern, rowBlocks, count_runs, Partition.multiplicity,
        show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega]

@[simp] private theorem part_zero (p : Partition) : p.part 0 = p.first := rfl
@[simp] private theorem part_one (p : Partition) : p.part 1 = p.second := rfl
@[simp] private theorem part_two (p : Partition) : p.part 2 = p.third := rfl

private theorem row_ends {S : Shape} {s : Counts} (h : Fits S s) :
    S.inner.first + s.a = S.outer.first ∧
    S.inner.second + s.b + s.c = S.outer.second ∧
    S.inner.third + s.d + s.e + s.f = S.outer.third := by
  obtain ⟨ha, hbc, hdef⟩ := fits_iff.mp h
  have h₀ := S.contained 0
  have h₁ := S.contained 1
  have h₂ := S.contained 2
  simp only [Shape.width, part_zero, part_one, part_two] at *
  omega

private theorem paint_top {S : Shape} {s : Counts} (h : Fits S s)
    (x : Cell S) (hx : x.row = 0) : paint S s x = 1 := by
  have hc : x.col < S.inner.first + s.a := by
    rw [(row_ends h).1]
    simpa [hx] using x.right
  simp [paint, hx, rowBlocks, hc]

private theorem paint_middle {S : Shape} {s : Counts} (h : Fits S s)
    (x : Cell S) (hx : x.row = 1) :
    paint S s x = if x.col < S.inner.second + s.b then 1 else 2 := by
  have hc : x.col < S.inner.second + s.b + s.c := by
    rw [(row_ends h).2.1]
    simpa [hx] using x.right
  simp [paint, hx, rowBlocks, hc]

private theorem paint_bottom {S : Shape} {s : Counts} (x : Cell S) (hx : x.row = 2) :
    paint S s x = if x.col < S.inner.third + s.d then 1
      else if x.col < S.inner.third + s.d + s.e then 2 else 3 := by
  simp [paint, hx, rowBlocks]

/-- At each failed column inequality, the left endpoint of the offending
overlap supplies a pair of actual cells. Outer monotonicity ensures the
upper cell exists there. -/
private theorem columns_paint_iff {S : Shape} {s : Counts} (h : Fits S s) :
    StrictColumns (paint S s) ↔
      S.inner.second + s.b ≤ S.inner.first ∧
      S.inner.third + s.d ≤ S.inner.second ∧
      S.inner.third + s.d + s.e ≤ S.inner.second + s.b := by
  obtain ⟨htop, hmiddle, hbottom⟩ := row_ends h
  have hm₁ := S.inner.second_le_first
  have hm₂ := S.inner.third_le_second
  have hl₁ := S.outer.second_le_first
  have hl₂ := S.outer.third_le_second
  constructor
  · intro hv
    refine ⟨?_, ?_, ?_⟩
    · apply Decidable.byContradiction
      intro hn
      let x : Cell S := ⟨0, S.inner.first, Nat.le_refl _, by
        change S.inner.first < S.outer.first
        omega⟩
      let y : Cell S := ⟨1, S.inner.first, hm₁, by
        change S.inner.first < S.outer.second
        omega⟩
      have hh := hv x y rfl rfl
      have hc : y.col < S.inner.second + s.b := by dsimp [y]; omega
      rw [paint_top h x rfl, paint_middle h y rfl, if_pos hc] at hh
      omega
    · apply Decidable.byContradiction
      intro hn
      let x : Cell S := ⟨1, S.inner.second, Nat.le_refl _, by
        change S.inner.second < S.outer.second
        omega⟩
      let y : Cell S := ⟨2, S.inner.second, hm₂, by
        change S.inner.second < S.outer.third
        omega⟩
      have hh := hv x y rfl rfl
      have hc : y.col < S.inner.third + s.d := by dsimp [y]; omega
      rw [paint_bottom y rfl, if_pos hc] at hh
      have hp := positive_paint S s x
      omega
    · apply Decidable.byContradiction
      intro hn
      let x : Cell S := ⟨1, S.inner.second + s.b, by
        change S.inner.second ≤ S.inner.second + s.b
        omega, by
        change S.inner.second + s.b < S.outer.second
        omega⟩
      let y : Cell S := ⟨2, S.inner.second + s.b, by
        change S.inner.third ≤ S.inner.second + s.b
        omega, by
        change S.inner.second + s.b < S.outer.third
        omega⟩
      have hh := hv x y rfl rfl
      have hc : ¬ x.col < S.inner.second + s.b := by dsimp [x]; omega
      have hd : y.col < S.inner.third + s.d + s.e := by dsimp [y]; omega
      rw [paint_middle h x rfl, if_neg hc, paint_bottom y rfl, if_pos hd] at hh
      split at hh <;> omega
  · rintro ⟨h₁, h₂, h₃⟩ x y hr hc
    rcases fin3_cases x.row with hx | hx | hx
    · have hy : y.row = 1 := by
        apply Fin.ext
        simpa [hx] using hr.symm
      have hleft : S.inner.first ≤ x.col := by simpa [hx] using x.left
      rw [paint_top h x hx, paint_middle h y hy]
      split <;> omega
    · have hy : y.row = 2 := by
        apply Fin.ext
        simpa [hx] using hr.symm
      have hleft : S.inner.second ≤ x.col := by simpa [hx] using x.left
      rw [paint_middle h x hx, paint_bottom y hy]
      split <;> (repeat' split) <;> omega
    · have hy := y.row.isLt
      rw [hx] at hr
      change 3 = y.row.val at hr
      omega

#print axioms paint_extract
#print axioms extract_paint
#print axioms ballot_paint_iff
#print axioms content_paint_iff
#print axioms columns_paint_iff


/-- The boundary of the geometric shape and content, in KTT's coordinates. -/
def Shape.boundary (S : Shape) (ν : Partition) : KTT.Boundary :=
  ⟨S.width 0, S.width 1, S.width 2,
    (S.inner.first : Int) - S.inner.second, (S.inner.second : Int) - S.inner.third,
    ν.first, ν.second, ν.third⟩

private def Counts.toRows (s : Counts) : KTT.Rows :=
  ⟨s.a, s.b, s.c, s.d, s.e, s.f⟩

private def Counts.ofRows (s : KTT.Rows) : Counts :=
  ⟨s.a.toNat, s.b.toNat, s.c.toNat, s.d.toNat, s.e.toNat, s.f.toNat⟩

private theorem Counts.ofRows_toRows (s : Counts) : ofRows (toRows s) = s := by
  cases s
  rfl

private theorem Counts.toRows_of_valid {p : KTT.Boundary} {s : KTT.Rows}
    (h : KTT.valid p s) : toRows (ofRows s) = s := by
  obtain ⟨⟨ha, hb, hc, hd, he, hf⟩, _⟩ := h
  cases s
  simp only [ofRows, toRows, KTT.Rows.mk.injEq] at *
  omega

private theorem valid_iff {S : Shape} {ν : Partition} {s : Counts} :
    KTT.valid (S.boundary ν) s.toRows ↔
      Fits S s ∧
      (s.a + s.b + s.d = ν.first ∧ s.c + s.e = ν.second ∧ s.f = ν.third) ∧
      (S.inner.second + s.b ≤ S.inner.first ∧
        S.inner.third + s.d ≤ S.inner.second ∧
        S.inner.third + s.d + s.e ≤ S.inner.second + s.b) ∧
      (s.c ≤ s.a ∧ s.f ≤ s.c ∧ s.c + s.e ≤ s.a + s.b) := by
  rw [fits_iff]
  simp only [KTT.valid, Counts.toRows, Shape.boundary]
  omega

private theorem paint_isLR_iff {S : Shape} {ν : Partition} {s : Counts} (h : Fits S s) :
    IsLR (paint S s) ν ↔ KTT.valid (S.boundary ν) s.toRows := by
  rw [valid_iff]
  constructor
  · intro ht
    exact ⟨h, (content_paint_iff h).mp ht.content, (columns_paint_iff h).mp ht.strictColumns,
      (ballot_paint_iff h).mp ht.ballot⟩
  · rintro ⟨_, hc, hv, hb⟩
    exact ⟨positive_paint S s, weakRows_paint S s, (columns_paint_iff h).mpr hv,
      (content_paint_iff h).mpr hc, (ballot_paint_iff h).mpr hb⟩

/-- Count the letters 1 in the first row, 1 and 2 in the second row, and
1, 2 and 3 in the third row, in that order. -/
def encode {S : Shape} (T : Filling S) : KTT.Rows :=
  (extract T).toRows

/-- Paint each geometric row from left to right with its multiplicities
of 1, then 2, then 3. The inverse laws use valid rows. -/
def decode (S : Shape) (s : KTT.Rows) : Filling S :=
  paint S (Counts.ofRows s)

theorem encode_valid {S : Shape} {ν : Partition} {T : Filling S}
    (h : IsLR T ν) : KTT.valid (S.boundary ν) (encode T) := by
  apply (paint_isLR_iff (fits_extract h.positive h.weakRows h.ballot)).mp
  rw [paint_extract h.positive h.weakRows h.ballot]
  exact h

theorem decode_isLR {S : Shape} {ν : Partition} {s : KTT.Rows}
    (h : KTT.valid (S.boundary ν) s) : IsLR (decode S s) ν := by
  have hh : KTT.valid (S.boundary ν) (Counts.ofRows s).toRows := by
    rwa [Counts.toRows_of_valid h]
  exact (paint_isLR_iff (valid_iff.mp hh).1).mpr hh

theorem decode_encode {S : Shape} {ν : Partition} {T : Filling S} (h : IsLR T ν) :
    decode S (encode T) = T := by
  unfold decode encode
  rw [Counts.ofRows_toRows]
  exact paint_extract h.positive h.weakRows h.ballot

theorem encode_decode {S : Shape} {ν : Partition} {s : KTT.Rows}
    (h : KTT.valid (S.boundary ν) s) : encode (decode S s) = s := by
  have hh : KTT.valid (S.boundary ν) (Counts.ofRows s).toRows := by
    rwa [Counts.toRows_of_valid h]
  unfold encode decode
  rw [extract_paint (valid_iff.mp hh).1, Counts.toRows_of_valid h]

abbrev ValidRows (S : Shape) (ν : Partition) := {s : KTT.Rows // KTT.valid (S.boundary ν) s}

def toRows {S : Shape} {ν : Partition} (T : Tableau S ν) : ValidRows S ν :=
  ⟨encode T.val, encode_valid T.property⟩

def ofRows {S : Shape} {ν : Partition} (s : ValidRows S ν) : Tableau S ν :=
  ⟨decode S s.val, decode_isLR s.property⟩

/-- For every pair of nested three-part partitions and every three-part
content partition, counting row letters and painting rows are mutual inverses. -/
theorem rows_bijection (S : Shape) (ν : Partition) :
    (∀ T : Tableau S ν, ofRows (toRows T) = T) ∧
    (∀ s : ValidRows S ν, toRows (ofRows s) = s) := by
  exact ⟨fun T => Subtype.ext (decode_encode T.property),
    fun s => Subtype.ext (encode_decode s.property)⟩

/-- A tableau forces the usual balance of skew size and content size. -/
theorem balanced_of_tableau {S : Shape} {ν : Partition} (T : Tableau S ν) :
    (S.boundary ν).balanced := by
  have h := encode_valid T.property
  unfold KTT.valid at h
  unfold KTT.Boundary.balanced
  omega

#check rows_bijection
#print axioms encode_valid
#print axioms decode_isLR
#print axioms decode_encode
#print axioms encode_decode
#print axioms rows_bijection
#print axioms balanced_of_tableau

end IntrinsicLR

