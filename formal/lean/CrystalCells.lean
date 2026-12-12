import ChainCells

namespace GeneralLR

open HiveFlowTransport HiveLRCells HiveLRArrays
open HiveLocal.Primitive (total total_congr)

variable {n : Nat} {b : PartitionBoundary n}

def rowMin (T : Filling b) (r k : Nat) : Int := ballotSlack (rowCounts T) r k

theorem rowMin_eq (T : Filling b) (r k : Nat) :
    rowMin T r k = ballotHeight (readRows T r) k - rowCounts T r (k + 1) := by
  simp only [rowMin, ballotSlack, letterPrefix, total, ballotHeight, readRows_count]
  omega

theorem rowMin_next (T : Filling b) (r k : Nat) :
    rowMin T (r + 1) k = rowMin T r k + rowCounts T r k - rowCounts T (r + 1) (k + 1) := by
  simp only [rowMin, ballotSlack, letterPrefix, total]
  omega

def relabel (T : Filling b) (x : Cell b) (a : Nat) : Filling b :=
  fun y => if y.row = x.row ∧ y.col = x.col then a else T y

@[simp] theorem relabel_self (T : Filling b) (x : Cell b) (a : Nat) : relabel T x a x = a := by
  simp [relabel]

theorem relabel_other (T : Filling b) (x : Cell b) (a : Nat) {y : Cell b} (ne : y ≠ x) :
    relabel T x a y = T y := by
  apply if_neg
  exact fun h => ne (Cell.ext h.1 h.2)

theorem relabel_back (T : Filling b) (x : Cell b) (a : Nat) : relabel (relabel T x a) x (T x) = T := by
  funext y
  classical
  by_cases eq : y = x
  · simp [eq]
  · rw [relabel_other _ _ _ eq, relabel_other _ _ _ eq]

private theorem relabel_semi {T : Filling b} (semi : Semistandard T) (x : Cell b) {a : Nat}
    (pos : 0 < a) (bounded : a ≤ n)
    (left : ∀ y, y.row = x.row → y.col < x.col → T y ≤ a)
    (right : ∀ y, y.row = x.row → x.col < y.col → a ≤ T y)
    (above : ∀ y, y.row.val + 1 = x.row.val → y.col = x.col → T y < a)
    (below : ∀ y, x.row.val + 1 = y.row.val → y.col = x.col → a < T y) :
    Semistandard (relabel T x a) := by
  classical
  refine ⟨semi.contained, ?_, ?_, ?_, ?_⟩
  · intro y
    by_cases h : y = x
    · simpa [h] using pos
    · rw [relabel_other _ _ _ h]
      exact semi.positive y
  · intro y z row col
    have sameCol : y.col = z.col → y = z := Cell.ext row
    by_cases same : y = z
    · rw [same]; exact Nat.le_refl _
    · have lt : y.col < z.col := Nat.lt_of_le_of_ne col (fun eq => same (sameCol eq))
      by_cases hy : y = x
      · subst y
        rw [relabel_self, relabel_other _ _ _ (Ne.symm same)]
        exact right z row.symm lt
      · by_cases hz : z = x
        · subst z
          rw [relabel_self, relabel_other _ _ _ hy]
          exact left y row lt
        · rw [relabel_other _ _ _ hy, relabel_other _ _ _ hz]
          exact semi.weak y z row col
  · intro y z next col
    have ne : y ≠ z := fun eq => by rw [eq] at next; omega
    by_cases hy : y = x
    · subst y
      rw [relabel_self, relabel_other _ _ _ (Ne.symm ne)]
      exact below z next col.symm
    · by_cases hz : z = x
      · subst z
        rw [relabel_self, relabel_other _ _ _ hy]
        exact above y next col
      · rw [relabel_other _ _ _ hy, relabel_other _ _ _ hz]
        exact semi.strict y z next col
  · intro y
    by_cases h : y = x
    · simpa [h] using bounded
    · rw [relabel_other _ _ _ h]
      exact semi.bounded y

/-- The leftmost occurrence of `k+2` in the given row. -/
def lowerCell {T : Filling b} (semi : Semistandard T) (r : Fin n) (k : Nat)
    (has : 0 < rowCounts T r (k + 1)) : Cell b :=
  ⟨r, (rightBoundary T r (k + 1)).toNat,
    by have h := (cutoff_bounds semi.positive semi.contained r (k + 1)).1; omega,
    by
      have h := (cutoff_bounds semi.positive semi.contained r (k + 2)).2
      have lo := (cutoff_bounds semi.positive semi.contained r (k + 1)).1
      have eq := cutoff_step T r (k + 1)
      change rightBoundary T r (k + 2) = rightBoundary T r (k + 1) + _ at eq
      omega⟩

theorem lowerCell_col {T : Filling b} (semi : Semistandard T) (r : Fin n) (k : Nat)
    (has : 0 < rowCounts T r (k + 1)) :
    ((lowerCell semi r k has).col : Int) = rightBoundary T r (k + 1) :=
  Int.toNat_of_nonneg (Int.le_trans (Int.ofNat_nonneg _)
    (cutoff_bounds semi.positive semi.contained r (k + 1)).1)

theorem lowerCell_letter {T : Filling b} (semi : Semistandard T) (r : Fin n) (k : Nat)
    (has : 0 < rowCounts T r (k + 1)) : T (lowerCell semi r k has) = k + 2 := by
  let x := lowerCell semi r k has
  have lt1 := letter_lt_iff_col_lt semi.positive semi.weak x (k + 1)
  have lt2 := letter_lt_iff_col_lt semi.positive semi.weak x (k + 2)
  change T x < k + 1 + 1 ↔ (x.col : Int) < rightBoundary T r (k + 1) at lt1
  change T x < k + 2 + 1 ↔ (x.col : Int) < rightBoundary T r (k + 2) at lt2
  have col := lowerCell_col semi r k has
  have eq := cutoff_step T r (k + 1)
  change rightBoundary T r (k + 2) = rightBoundary T r (k + 1) + _ at eq
  change (x.col : Int) = rightBoundary T r (k + 1) at col
  change T x = k + 2
  omega

/-- The rightmost occurrence of `k+1` in the given row. -/
def raiseCell {T : Filling b} (semi : Semistandard T) (r : Fin n) (k : Nat)
    (has : 0 < rowCounts T r k) : Cell b :=
  ⟨r, (rightBoundary T r (k + 1) - 1).toNat,
    by
      have h := (cutoff_bounds semi.positive semi.contained r k).1
      have eq := cutoff_step T r k
      omega,
    by
      have lo := (cutoff_bounds semi.positive semi.contained r k).1
      have hi := (cutoff_bounds semi.positive semi.contained r (k + 1)).2
      have eq := cutoff_step T r k
      omega⟩

theorem raiseCell_col {T : Filling b} (semi : Semistandard T) (r : Fin n) (k : Nat)
    (has : 0 < rowCounts T r k) :
    ((raiseCell semi r k has).col : Int) = rightBoundary T r (k + 1) - 1 := by
  have h := (cutoff_bounds semi.positive semi.contained r k).1
  have eq := cutoff_step T r k
  apply Int.toNat_of_nonneg
  omega

theorem raiseCell_letter {T : Filling b} (semi : Semistandard T) (r : Fin n) (k : Nat)
    (has : 0 < rowCounts T r k) : T (raiseCell semi r k has) = k + 1 := by
  let x := raiseCell semi r k has
  have lt1 := letter_lt_iff_col_lt semi.positive semi.weak x k
  have lt2 := letter_lt_iff_col_lt semi.positive semi.weak x (k + 1)
  change T x < k + 1 ↔ (x.col : Int) < rightBoundary T r k at lt1
  change T x < k + 1 + 1 ↔ (x.col : Int) < rightBoundary T r (k + 1) at lt2
  have col := raiseCell_col semi r k has
  have eq := cutoff_step T r k
  change (x.col : Int) = rightBoundary T r (k + 1) - 1 at col
  change T x = k + 1
  omega

theorem lower_semi {T : Filling b} (semi : Semistandard T) (r : Fin n) (k : Nat)
    (has : 0 < rowCounts T r (k + 1))
    (first : ∀ j < r.val, rowMin T r k < rowMin T j k) :
    Semistandard (relabel T (lowerCell semi r k has) (k + 1)) := by
  let x := lowerCell semi r k has
  have old : T x = k + 2 := lowerCell_letter semi r k has
  have xCol : (x.col : Int) = rightBoundary T r (k + 1) := lowerCell_col semi r k has
  have xRow : x.row = r := rfl
  apply relabel_semi semi x (by omega) (by have := semi.bounded x; omega)
  · intro y row col
    have h := letter_lt_iff_col_lt semi.positive semi.weak y (k + 1)
    rw [row, xRow] at h
    omega
  · intro y row col
    have h := semi.weak x y row.symm (Nat.le_of_lt col)
    omega
  · intro y next col
    rw [xRow] at next
    have inter1 := cutoff_interlace semi next k
    have inter2 := cutoff_interlace semi next (k + 1)
    have above := cutoff_step T y.row k
    have here := cutoff_step T r (k + 1)
    have firstMin := first y.row.val (by omega)
    rw [← next, rowMin_next] at firstMin
    rw [next] at firstMin
    have h := letter_lt_iff_col_lt semi.positive semi.weak y k
    omega
  · intro y next col
    have h := semi.strict x y next col.symm
    omega

theorem raise_semi {T : Filling b} (semi : Semistandard T) (r : Fin n) (k : Nat) (fit : k + 2 ≤ n)
    (has : 0 < rowCounts T r k)
    (last : ∀ j, r.val < j → j < n → rowMin T r k < rowMin T j k) :
    Semistandard (relabel T (raiseCell semi r k has) (k + 2)) := by
  let x := raiseCell semi r k has
  have old : T x = k + 1 := raiseCell_letter semi r k has
  have xCol : (x.col : Int) = rightBoundary T r (k + 1) - 1 := raiseCell_col semi r k has
  have xRow : x.row = r := rfl
  apply relabel_semi semi x (by omega) fit
  · intro y row col
    have h := semi.weak y x row (Nat.le_of_lt col)
    omega
  · intro y row col
    have h := letter_lt_iff_col_lt semi.positive semi.weak y (k + 1)
    rw [row, xRow] at h
    omega
  · intro y next col
    have h := semi.strict y x next col
    omega
  · intro y next col
    rw [xRow] at next
    have inter1 := cutoff_interlace semi next k
    have inter2 := cutoff_interlace semi next (k + 1)
    have below := cutoff_step T y.row (k + 1)
    change rightBoundary T y.row (k + 2) = rightBoundary T y.row (k + 1) + _ at below
    have here := cutoff_step T r k
    have lastMin := last y.row.val (by omega) y.row.isLt
    rw [← next, rowMin_next] at lastMin
    rw [next] at lastMin
    have h := letter_lt_iff_col_lt semi.positive semi.weak y (k + 2)
    omega

end GeneralLR
