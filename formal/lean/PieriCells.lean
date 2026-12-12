import HiveLRCells

/-! The horizontal-strip condition and the intrinsic LR tableau on one letter. -/

namespace PieriCells

open HiveFlowTransport HiveLRCells
open HiveLocal.Primitive (total total_congr total_sub)

variable {n : Nat} {b : PartitionBoundary n}

/-- Interlacing of two zero-padded partitions, stated using the stored rows. -/
def HorizontalStrip (inner outer : Partition n) : Prop :=
  (∀ i, inner.part i ≤ outer.part i) ∧
    ∀ i j : Fin n, i.val + 1 = j.val → outer.part j ≤ inner.part i

private theorem atIndex_eq (p : Partition n) (i : Fin n) :
    p.atIndex i = (p.part i : Int) := by
  simp [Partition.atIndex, i.isLt]

private theorem adjacent_overlap (b : PartitionBoundary n) (i j : Fin n)
    (next : i.val + 1 = j.val) (overlap : b.lambda.part i < b.nu.part j) :
    ∃ x y : Cell b, x.row.val + 1 = y.row.val ∧ x.col = y.col := by
  have order : i ≤ j := by show i.val ≤ j.val; omega
  let c := b.lambda.part i
  let x : Cell b := ⟨i, c, Nat.le_refl _, Nat.lt_of_lt_of_le overlap (b.nu.decreasing i j order)⟩
  let y : Cell b := ⟨j, c, b.lambda.decreasing i j order, overlap⟩
  exact ⟨x, y, next, rfl⟩

/-- Interlacing is equivalent to containment with at most one skew cell in each column. -/
theorem horizontal_iff_cells (b : PartitionBoundary n) :
    HorizontalStrip b.lambda b.nu ↔
      Contained b ∧ ∀ x y : Cell b, x.col = y.col → x = y := by
  constructor
  · intro ⟨contained, upper⟩
    refine ⟨contained, fun x y col => ?_⟩
    rcases Nat.lt_trichotomy x.row.val y.row.val with lt | eq | gt
    · let j : Fin n := ⟨x.row.val + 1, by have := y.row.isLt; omega⟩
      have h := Nat.le_trans (b.nu.decreasing j y.row (by show j.val ≤ y.row.val; dsimp [j]; omega))
        (upper x.row j rfl)
      have hx := x.left
      have hy := y.right
      omega
    · exact Cell.ext (Fin.ext eq) col
    · let j : Fin n := ⟨y.row.val + 1, by have := x.row.isLt; omega⟩
      have h := Nat.le_trans (b.nu.decreasing j x.row (by show j.val ≤ x.row.val; dsimp [j]; omega))
        (upper y.row j rfl)
      have hx := x.right
      have hy := y.left
      omega
  · intro ⟨contained, unique⟩
    refine ⟨contained, fun i j next => ?_⟩
    apply Classical.byContradiction
    intro notLe
    have h : b.lambda.part i < b.nu.part j := by omega
    obtain ⟨x, y, adjacent, column⟩ := adjacent_overlap b i j next h
    have same := congrArg (fun x : Cell b => x.row.val) (unique x y column)
    change x.row.val = y.row.val at same
    omega

private theorem word_mem (T : Filling b) (x : Cell b) :
    T x ∈ word T := by
  have localMem : T x ∈ rowWord T x.row.val := by
    simpa [rowWord, x.row.isLt] using cell_mem_rowLeft T x
  have prefixMem : ∀ i, x.row.val < i → T x ∈ readRows T i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi
      rw [readRows, List.mem_append]
      by_cases he : x.row.val = i
      · exact Or.inr (he ▸ localMem)
      · exact Or.inl (ih (by omega))
  exact prefixMem n x.row.isLt

/-- Content supported on the first letter forces every intrinsic cell to carry a one. -/
theorem letter_eq_one (T : Tableau b)
    (oneLetter : ∀ s : Nat, 0 < s → b.mu.atIndex s = 0) (x : Cell b) :
    T.val x = 1 := by
  have pos := T.property.positive x
  apply Classical.byContradiction
  intro h
  let s := T.val x - 1
  have hs : 0 < s := by dsimp [s]; omega
  have eq : s + 1 = T.val x := by dsimp [s]; omega
  have count := T.property.content s
  rw [oneLetter s hs, eq] at count
  have zero : (word T.val).count (T.val x) = 0 := by omega
  exact List.count_eq_zero.mp zero (word_mem T.val x)

private theorem word_length (T : Filling b) (inside : Contained b) :
    ((word T).length : Int) = b.nu.size - b.lambda.size := by
  have readLength : ∀ i, i ≤ n →
      ((readRows T i).length : Int) =
        total i (fun r => b.nu.atIndex r - b.lambda.atIndex r) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro bound
      have hi : i < n := by omega
      let r : Fin n := ⟨i, hi⟩
      rw [readRows, List.length_append, Int.natCast_add, ih (by omega), total]
      congr 1
      rw [rowWord, dif_pos hi, List.length_reverse, length_rowLeft,
        atIndex_eq b.nu r, atIndex_eq b.lambda r]
      change ((b.nu.part r - b.lambda.part r : Nat) : Int) = _
      have := inside r
      omega
  rw [word, readLength n (Nat.le_refl _), total_sub]
  rfl

theorem supported_size (p : Partition n)
    (oneLetter : ∀ s : Nat, 0 < s → p.atIndex s = 0) :
    p.size = p.atIndex 0 := by
  cases n with
  | zero => simp [Partition.size, total, Partition.atIndex]
  | succ n =>
    have tail : ∀ i, i ≤ n → total (i + 1) p.atIndex = p.atIndex 0 := by
      intro i
      induction i with
      | zero => simp [total]
      | succ i ih =>
        intro hi
        rw [total, ih (by omega), oneLetter (i + 1) (by omega), Int.add_zero]
    exact tail n (Nat.le_refl _)

private theorem readRows_ones (b : PartitionBoundary n) (i : Nat) :
    ∀ a ∈ readRows (b := b) (fun _ => 1) i, a = 1 := by
  induction i with
  | zero => simp [readRows]
  | succ i ih =>
    intro a ha
    rw [readRows, List.mem_append] at ha
    rcases ha with ha | ha
    · exact ih a ha
    · unfold rowWord at ha
      split at ha
      · rw [List.mem_reverse, rowLeft, List.mem_ofFn] at ha
        obtain ⟨_, eq⟩ := ha
        exact eq.symm
      · simp at ha

theorem strip_of_tableau (T : Tableau b)
    (oneLetter : ∀ s : Nat, 0 < s → b.mu.atIndex s = 0) :
    HorizontalStrip b.lambda b.nu := by
  refine ⟨T.property.contained, fun i j next => ?_⟩
  apply Classical.byContradiction
  intro notLe
  have h : b.lambda.part i < b.nu.part j := by omega
  obtain ⟨x, y, adjacent, column⟩ := adjacent_overlap b i j next h
  have strict := T.property.strictColumns x y adjacent column
  rw [letter_eq_one T oneLetter x, letter_eq_one T oneLetter y] at strict
  omega

/-- Fill each occupied cell of a horizontal strip with one. -/
def ones (b : PartitionBoundary n)
    (oneLetter : ∀ s : Nat, 0 < s → b.mu.atIndex s = 0)
    (strip : HorizontalStrip b.lambda b.nu) : Tableau b := by
  let T : Filling b := fun _ => 1
  have memOne : ∀ a ∈ word T, a = 1 := readRows_ones b n
  refine ⟨T, strip.1, fun _ => Nat.zero_lt_succ _, fun _ _ _ _ => Nat.le_refl _, ?_, ?_, ?_⟩
  · intro x y next col
    have eq := ((horizontal_iff_cells b).mp strip).2 x y col
    have row := congrArg (fun x : Cell b => x.row.val) eq
    change x.row.val = y.row.val at row
    omega
  · intro s
    cases s with
    | zero =>
      have count : (word T).count 1 = (word T).length :=
        List.count_eq_length.mpr (fun a ha => (memOne a ha).symm)
      change ((word T).count 1 : Int) = _
      rw [count, word_length T strip.1, b.balance, supported_size b.mu oneLetter]
      omega
    | succ s =>
      have zero : (word T).count (s + 1 + 1) = 0 := List.count_eq_zero.mpr (fun ha => by
        have := memOne _ ha
        omega)
      rw [zero, oneLetter (s + 1) (by omega)]
      rfl
  · intro i s
    have zero : ((word T).take i).count (s + 2) = 0 := List.count_eq_zero.mpr (fun ha => by
      have := memOne _ (List.mem_of_mem_take ha)
      omega)
    rw [zero]
    exact Nat.zero_le _

theorem ones_unique (T : Tableau b)
    (oneLetter : ∀ s : Nat, 0 < s → b.mu.atIndex s = 0)
    (strip : HorizontalStrip b.lambda b.nu) : ones b oneLetter strip = T := by
  apply Subtype.ext
  funext x
  exact (letter_eq_one T oneLetter x).symm

/-- The two maps give inverse laws between the intrinsic tableaux and the strip witness. -/
theorem horizontal_tableau_bijection (b : PartitionBoundary n)
    (oneLetter : ∀ s : Nat, 0 < s → b.mu.atIndex s = 0) :
    (∀ T : Tableau b, ones b oneLetter (strip_of_tableau T oneLetter) = T) ∧
    (∀ h : HorizontalStrip b.lambda b.nu, strip_of_tableau (ones b oneLetter h) oneLetter = h) :=
  ⟨fun T => ones_unique T oneLetter _, fun _ => rfl⟩

theorem tableau_count (b : PartitionBoundary n)
    (oneLetter : ∀ s : Nat, 0 < s → b.mu.atIndex s = 0)
    [d : Decidable (HorizontalStrip b.lambda b.nu)] :
    HiveEhrhart.HasCount (Tableau b) (if HorizontalStrip b.lambda b.nu then 1 else 0) := by
  by_cases h : HorizontalStrip b.lambda b.nu
  · let T := ones b oneLetter h
    refine ⟨[T], by simp, fun U => ?_, by simp [h]⟩
    simp only [List.mem_singleton]
    exact (ones_unique U oneLetter h).symm
  · exact ⟨[], by simp, fun T => (h (strip_of_tableau T oneLetter)).elim, by simp [h]⟩

end PieriCells

#print axioms PieriCells.horizontal_iff_cells
#print axioms PieriCells.letter_eq_one
#print axioms PieriCells.horizontal_tableau_bijection
#print axioms PieriCells.tableau_count
