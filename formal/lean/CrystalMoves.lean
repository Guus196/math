import CrystalReading

namespace GeneralLR

open HiveFlowTransport HiveLRCells HiveLRArrays

variable {n : Nat} {b : PartitionBoundary n}

abbrev SemiTableau (b : PartitionBoundary n) := {T : Filling b // Semistandard T}

def rowMinimum (T : Filling b) (k : Nat) : Nat → Int
  | 0 => 0
  | i + 1 => min (rowMinimum T k i) (rowMin T i k)

def minHeight (T : Filling b) (k : Nat) : Int := rowMinimum T k n

def endHeight (T : Filling b) (k : Nat) : Int := ballotHeight (word T) k

theorem rowMinimum_properties (T : Filling b) (k m : Nat) :
    rowMinimum T k m ≤ 0 ∧ (∀ r < m, rowMinimum T k m ≤ rowMin T r k) ∧
      (rowMinimum T k m = 0 ∨ ∃ r < m, rowMinimum T k m = rowMin T r k) := by
  induction m with
  | zero => simp [rowMinimum]
  | succ m ih =>
    rw [rowMinimum]
    refine ⟨Int.le_trans (Int.min_le_left ..) ih.1, ?_, ?_⟩
    · intro r hr
      by_cases eq : r = m
      · subst r
        exact Int.min_le_right ..
      · exact Int.le_trans (Int.min_le_left ..) (ih.2.1 r (by omega))
    · by_cases le : rowMinimum T k m ≤ rowMin T m k
      · rw [Int.min_eq_left le]
        rcases ih.2.2 with zero | ⟨r, hr, eq⟩
        · exact Or.inl zero
        · exact Or.inr ⟨r, by omega, eq⟩
      · exact Or.inr ⟨m, by omega, Int.min_eq_right (by omega)⟩

theorem minHeight_spec (T : Filling b) (k : Nat) :
    minHeight T k ≤ 0 ∧ (∀ r < n, minHeight T k ≤ rowMin T r k) ∧
      (minHeight T k = 0 ∨ ∃ r < n, minHeight T k = rowMin T r k) :=
  rowMinimum_properties T k n

theorem minHeight_eq_of_row (T : Filling b) (k : Nat) (r : Fin n)
    (low : rowMin T r k ≤ 0) (least : ∀ j < n, rowMin T r k ≤ rowMin T j k) :
    minHeight T k = rowMin T r k := by
  obtain ⟨_, lower, zero | ⟨i, hi, eq⟩⟩ := minHeight_spec T k
  · have := lower r r.isLt
    omega
  · exact Int.le_antisymm (lower r r.isLt) (eq ▸ least i hi)

theorem minHeight_le_take (T : Filling b) (weak : WeakRows T) (k j : Nat) :
    minHeight T k ≤ ballotHeight ((word T).take j) k := by
  have lower := minHeight_spec T k
  have aux (i : Nat) (hi : i ≤ n) (j : Nat) :
      minHeight T k ≤ ballotHeight ((readRows T i).take j) k := by
    induction i generalizing j with
    | zero => simpa [readRows, ballotHeight] using lower.1
    | succ i ih =>
      by_cases hj : j ≤ (readRows T i).length
      · rw [readRows, List.take_append_of_le_length hj]
        exact ih (by omega) j
      · have idx : j = (readRows T i).length + (j - (readRows T i).length) := by omega
        have bound := (row_ballot_minimum T weak i k).1 (j - (readRows T i).length)
        rw [← idx] at bound
        exact Int.le_trans (lower.2.1 i (by omega)) bound
  exact aux n (Nat.le_refl _) j

theorem minHeight_le_end (T : Filling b) (weak : WeakRows T) (k : Nat) :
    minHeight T k ≤ endHeight T k := by
  simpa only [List.take_length, endHeight] using minHeight_le_take T weak k (word T).length

theorem exists_least_nat {P : Nat → Prop} (some : ∃ r, P r) :
    ∃ r, P r ∧ ∀ j < r, ¬ P j := by
  classical
  obtain ⟨r, hp⟩ := some
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases earlier : ∃ j < r, P j
    · obtain ⟨j, hj, h⟩ := earlier
      exact ih j hj h
    · exact ⟨r, hp, fun j hj h => earlier ⟨j, hj, h⟩⟩

theorem first_min_has_minus (T : Filling b) (k : Nat) (r : Fin n) (neg : rowMin T r k < 0)
    (first : ∀ j < r.val, rowMin T r k < rowMin T j k) : 0 < rowCounts T r (k + 1) := by
  by_cases zero : r.val = 0
  · have h := rowMin_eq T r.val k
    rw [zero] at h
    simp [readRows, ballotHeight] at h
    rw [zero] at neg ⊢
    omega
  · have h := first (r.val - 1) (by omega)
    have eq := rowMin_next T (r.val - 1) k
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r.val)] at eq
    have nn : 0 ≤ rowCounts T (r.val - 1) k := Int.ofNat_nonneg _
    omega

theorem last_min_has_plus (T : Filling b) (k : Nat) (r : Fin n)
    (above : rowMin T r k < endHeight T k)
    (last : ∀ j, r.val < j → j < n → rowMin T r k < rowMin T j k) : 0 < rowCounts T r k := by
  by_cases next : r.val + 1 < n
  · have h := last (r.val + 1) (by omega) next
    have eq := rowMin_next T r.val k
    have nn : 0 ≤ rowCounts T (r.val + 1) (k + 1) := Int.ofNat_nonneg _
    omega
  · have eq : r.val + 1 = n := by have := r.isLt; omega
    have h : endHeight T k = rowMin T r k + rowCounts T r k := by
      rw [endHeight, word, congrArg (readRows T) eq.symm]
      simp only [rowMin_eq, ballotHeight, readRows, rowCounts, List.count_append, Int.natCast_add,
        show k + 1 + 1 = k + 2 from rfl]
      omega
    omega

/-- Lower the letter at the first minimum row. The minimum begins below `-1`,
so this operation leaves the first bad prefix intact. -/
def LowerMove (k : Nat) (T U : SemiTableau b) : Prop :=
  ∃ (r : Fin n) (has : 0 < rowCounts T.val r (k + 1)),
    rowMin T.val r k = minHeight T.val k ∧ minHeight T.val k < -1 ∧
      (∀ j < r.val, rowMin T.val r k < rowMin T.val j k) ∧
      U.val = relabel T.val (lowerCell T.property r k has) (k + 1)

/-- Raise the letter at the last minimum row. -/
def RaiseMove (k : Nat) (T U : SemiTableau b) : Prop :=
  ∃ (r : Fin n) (has : 0 < rowCounts T.val r k),
    rowMin T.val r k = minHeight T.val k ∧ minHeight T.val k < 0 ∧
      minHeight T.val k < endHeight T.val k ∧ k + 2 ≤ n ∧
      (∀ j, r.val < j → j < n → rowMin T.val r k < rowMin T.val j k) ∧
      U.val = relabel T.val (raiseCell T.property r k has) (k + 2)

theorem lower_functional {k : Nat} {T U V : SemiTableau b} (hu : LowerMove k T U) (hv : LowerMove k T V) : U = V := by
  obtain ⟨r, _, rMin, _, first, eq⟩ := hu
  obtain ⟨s, _, sMin, _, first', eq'⟩ := hv
  have same : r = s := by
    apply Fin.ext
    rcases Nat.lt_trichotomy r.val s.val with lt | eq | gt
    · have := first' r lt; omega
    · exact eq
    · have := first s gt; omega
  subst s
  exact Subtype.ext (eq.trans eq'.symm)

theorem raise_functional {k : Nat} {T U V : SemiTableau b} (hu : RaiseMove k T U) (hv : RaiseMove k T V) : U = V := by
  obtain ⟨r, _, rMin, _, _, _, last, eq⟩ := hu
  obtain ⟨s, _, sMin, _, _, _, last', eq'⟩ := hv
  have same : r = s := by
    apply Fin.ext
    rcases Nat.lt_trichotomy r.val s.val with lt | eq | gt
    · have := last s lt s.isLt; omega
    · exact eq
    · have := last' r gt r.isLt; omega
  subst s
  exact Subtype.ext (eq.trans eq'.symm)

private theorem min_relabel_lower {T : Filling b} (x : Cell b) (k r : Nat) (old : T x = k + 2) :
    rowMin (relabel T x (k + 1)) r k = rowMin T r k +
      if r < x.row.val then 0 else if r = x.row.val then 1 else 2 := by
  rw [rowMin_relabel, old]
  have lt1 : k + 1 ≠ k + 2 := by omega
  have lt2 := Ne.symm lt1
  by_cases lt : r < x.row.val
  · simp [hit, lt1, lt2, lt, show ¬x.row.val < r by omega, show ¬x.row.val ≤ r by omega]
  · by_cases eq : r = x.row.val
    · simp [hit, lt1, lt2, eq]
    · simp [hit, lt1, lt2, lt, eq, show x.row.val < r by omega, show x.row.val ≤ r by omega]; omega

private theorem min_relabel_raise {T : Filling b} (x : Cell b) (k r : Nat) (old : T x = k + 1) :
    rowMin (relabel T x (k + 2)) r k = rowMin T r k -
      if r < x.row.val then 0 else if r = x.row.val then 1 else 2 := by
  rw [rowMin_relabel, old]
  have lt1 : k + 1 ≠ k + 2 := by omega
  have lt2 := Ne.symm lt1
  by_cases lt : r < x.row.val
  · simp [hit, lt1, lt2, lt, show ¬x.row.val < r by omega, show ¬x.row.val ≤ r by omega]
  · by_cases eq : r = x.row.val
    · simp [hit, lt1, lt2, eq]
    · simp [hit, lt1, lt2, lt, eq, show x.row.val < r by omega, show x.row.val ≤ r by omega]; omega

private theorem height_relabel_lower {T : Filling b} (x : Cell b) (k : Nat) (old : T x = k + 2) :
    endHeight (relabel T x (k + 1)) k = endHeight T k + 2 := by
  unfold endHeight ballotHeight
  have lo := wordCount_relabel T x (k + 1) k
  have hi := wordCount_relabel T x (k + 1) (k + 1)
  simp [old, hit, show k + 1 + 1 = k + 2 from rfl,
    show ¬k + 1 = k + 2 by omega, show ¬k + 2 = k + 1 by omega] at lo hi
  omega

private theorem height_relabel_raise {T : Filling b} (x : Cell b) (k : Nat) (old : T x = k + 1) :
    endHeight (relabel T x (k + 2)) k = endHeight T k - 2 := by
  unfold endHeight ballotHeight
  have lo := wordCount_relabel T x (k + 2) k
  have hi := wordCount_relabel T x (k + 2) (k + 1)
  simp [old, hit, show k + 1 + 1 = k + 2 from rfl,
    show ¬k + 1 = k + 2 by omega, show ¬k + 2 = k + 1 by omega] at lo hi
  omega

private theorem lower_min_last {k : Nat} {T U : SemiTableau b} (r : Fin n)
    (has : 0 < rowCounts T.val r (k + 1)) (rMin : rowMin T.val r k = minHeight T.val k)
    (neg : minHeight T.val k < -1) (first : ∀ j < r.val, rowMin T.val r k < rowMin T.val j k)
    (eq : U.val = relabel T.val (lowerCell T.property r k has) (k + 1)) :
    rowMin U.val r k = minHeight T.val k + 1 ∧ minHeight U.val k = minHeight T.val k + 1 ∧
      ∀ j, r.val < j → j < n → rowMin U.val r k < rowMin U.val j k := by
  have update (j : Nat) : rowMin U.val j k = rowMin T.val j k +
      if j < r.val then 0 else if j = r.val then 1 else 2 := by
    rw [eq, min_relabel_lower _ _ _ (lowerCell_letter T.property r k has)]
    rfl
  have self : rowMin U.val r k = minHeight T.val k + 1 := by rw [update, rMin]; simp
  have bounds := (minHeight_spec T.val k).2.1
  have least (j : Nat) (hj : j < n) : rowMin U.val r k ≤ rowMin U.val j k := by
    rw [self, update]
    rcases Nat.lt_trichotomy j r.val with lt | eq | gt
    · have f := first j lt; simp [lt]; omega
    · rw [eq, rMin]; simp
    · have le := bounds j hj
      simp [Nat.not_lt_of_ge (Nat.le_of_lt gt), Nat.ne_of_gt gt]
      omega
  refine ⟨self, (minHeight_eq_of_row U.val k r (by omega) least).trans self, ?_⟩
  intro j gt hj
  have le := bounds j hj
  rw [self, update]
  simp [Nat.not_lt_of_ge (Nat.le_of_lt gt), Nat.ne_of_gt gt]
  omega

private theorem raise_min_first {k : Nat} {T U : SemiTableau b} (r : Fin n)
    (has : 0 < rowCounts T.val r k) (rMin : rowMin T.val r k = minHeight T.val k)
    (neg : minHeight T.val k < 0) (last : ∀ j, r.val < j → j < n → rowMin T.val r k < rowMin T.val j k)
    (eq : U.val = relabel T.val (raiseCell T.property r k has) (k + 2)) :
    rowMin U.val r k = minHeight T.val k - 1 ∧ minHeight U.val k = minHeight T.val k - 1 ∧
      ∀ j < r.val, rowMin U.val r k < rowMin U.val j k := by
  have update (j : Nat) : rowMin U.val j k = rowMin T.val j k -
      if j < r.val then 0 else if j = r.val then 1 else 2 := by
    rw [eq, min_relabel_raise _ _ _ (raiseCell_letter T.property r k has)]
    rfl
  have self : rowMin U.val r k = minHeight T.val k - 1 := by rw [update, rMin]; simp
  have bounds := (minHeight_spec T.val k).2.1
  have least (j : Nat) (hj : j < n) : rowMin U.val r k ≤ rowMin U.val j k := by
    rw [self, update]
    rcases Nat.lt_trichotomy j r.val with lt | eq | gt
    · have le := bounds j hj; simp [lt]; omega
    · rw [eq, rMin]; simp
    · have le := last j gt hj
      simp [Nat.not_lt_of_ge (Nat.le_of_lt gt), Nat.ne_of_gt gt]
      omega
  refine ⟨self, (minHeight_eq_of_row U.val k r (by omega) least).trans self, ?_⟩
  intro j lt
  have le := bounds j (Nat.lt_trans lt r.isLt)
  rw [self, update]
  simp [lt]
  omega

theorem lower_heights {k : Nat} {T U : SemiTableau b} (move : LowerMove k T U) :
    minHeight U.val k = minHeight T.val k + 1 ∧ endHeight U.val k = endHeight T.val k + 2 := by
  obtain ⟨r, has, rMin, neg, first, eq⟩ := move
  refine ⟨(lower_min_last r has rMin neg first eq).2.1, ?_⟩
  rw [eq, height_relabel_lower _ _ (lowerCell_letter T.property r k has)]

theorem raise_heights {k : Nat} {T U : SemiTableau b} (move : RaiseMove k T U) :
    minHeight U.val k = minHeight T.val k - 1 ∧ endHeight U.val k = endHeight T.val k - 2 := by
  obtain ⟨r, has, rMin, neg, _, _, last, eq⟩ := move
  refine ⟨(raise_min_first r has rMin neg last eq).2.1, ?_⟩
  rw [eq, height_relabel_raise _ _ (raiseCell_letter T.property r k has)]

theorem lower_raise_inverse {k : Nat} {T U : SemiTableau b} (move : LowerMove k T U) : RaiseMove k U T := by
  have heights := lower_heights move
  obtain ⟨r, has, rMin, neg, first, eq⟩ := move
  let x := lowerCell T.property r k has
  have old : T.val x = k + 2 := lowerCell_letter T.property r k has
  have fit : k + 2 ≤ n := by simpa only [old] using T.property.bounded x
  have endLe := minHeight_le_end T.val T.property.weak k
  have upNeg : minHeight U.val k < 0 := by omega
  have above : minHeight U.val k < endHeight U.val k := by omega
  obtain ⟨rowNow, minNow, last⟩ := lower_min_last r has rMin neg first eq
  have plus := last_min_has_plus U.val k r (by omega) last
  refine ⟨r, plus, by omega, upNeg, above, fit, last, ?_⟩
  have col := lowerCell_col T.property r k has
  have col' := raiseCell_col U.property r k plus
  change (x.col : Int) = _ at col
  change U.val = relabel T.val x (k + 1) at eq
  have row : x.row = r := rfl
  have shifted : rightBoundary U.val r (k + 1) = rightBoundary T.val r (k + 1) + 1 := by
    rw [eq, cutoff_relabel _ _ _ T.property.positive (by omega), old]
    simp [row, hit, show ¬k + 2 ≤ k + 1 by omega]
  have same : raiseCell U.property r k plus = x := Cell.ext rfl (by omega)
  rw [same, eq]
  simpa only [old] using (relabel_back T.val x (k + 1)).symm

theorem raise_lower_inverse {k : Nat} {T U : SemiTableau b} (move : RaiseMove k T U) : LowerMove k U T := by
  have heights := raise_heights move
  obtain ⟨r, has, rMin, neg, _, _, last, eq⟩ := move
  let x := raiseCell T.property r k has
  have old : T.val x = k + 1 := raiseCell_letter T.property r k has
  have downNeg : minHeight U.val k < -1 := by omega
  obtain ⟨rowNow, minNow, first⟩ := raise_min_first r has rMin neg last eq
  have minus := first_min_has_minus U.val k r (by omega) first
  refine ⟨r, minus, by omega, downNeg, first, ?_⟩
  have col := raiseCell_col T.property r k has
  have col' := lowerCell_col U.property r k minus
  change (x.col : Int) = _ at col
  change U.val = relabel T.val x (k + 2) at eq
  have row : x.row = r := rfl
  have shifted : rightBoundary U.val r (k + 1) = rightBoundary T.val r (k + 1) - 1 := by
    rw [eq, cutoff_relabel _ _ _ T.property.positive (by omega), old]
    simp [row, hit, show ¬k + 2 ≤ k + 1 by omega]
    omega
  have same : lowerCell U.property r k minus = x := Cell.ext rfl (by omega)
  rw [same, eq]
  simpa only [old] using (relabel_back T.val x (k + 2)).symm

end GeneralLR
