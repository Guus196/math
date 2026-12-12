import CrystalReflection

namespace GeneralLR

open HiveFlowTransport HiveLRCells PieriPartitions

variable {n : Nat}

def swapAt : Nat → List α → List α
  | 0, a :: c :: tail => c :: a :: tail
  | k + 1, a :: tail => a :: swapAt k tail
  | _, l => l

theorem swapAt_perm (k : Nat) (l : List α) : (swapAt k l).Perm l := by
  induction k generalizing l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨c, tail⟩⟩
    · exact List.Perm.refl _
    · exact List.Perm.refl _
    · exact List.Perm.swap _ _ _
  | succ k ih =>
    cases l with
    | nil => exact List.Perm.refl _
    | cons a l => exact (ih l).cons a

@[simp] theorem swapAt_length (k : Nat) (l : List α) : (swapAt k l).length = l.length :=
  (swapAt_perm k l).length_eq

@[simp] theorem swapAt_twice (k : Nat) (l : List α) : swapAt k (swapAt k l) = l := by
  induction k generalizing l with
  | zero => rcases l with _ | ⟨a, _ | ⟨c, tail⟩⟩ <;> rfl
  | succ k ih => cases l <;> simp [swapAt, ih]

private theorem swapAt_split {k : Nat} {l : List α} (fit : k + 1 < l.length) :
    ∃ pre a c tail, pre.length = k ∧ l = pre ++ a :: c :: tail ∧ swapAt k l = pre ++ c :: a :: tail := by
  induction k generalizing l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨c, tail⟩⟩
    · simp at fit
    · simp at fit
    · exact ⟨[], a, c, tail, rfl, rfl, rfl⟩
  | succ k ih =>
    cases l with
    | nil => simp at fit
    | cons x l =>
      obtain ⟨pre, a, c, tail, len, src, dst⟩ := ih (l := l) (by simp at fit ⊢; omega)
      exact ⟨x :: pre, a, c, tail, by simp [len], congrArg (x :: ·) src, congrArg (x :: ·) dst⟩

theorem determinant_swapAt {order : List (Fin n)} {odd : Bool} (k : Nat) (fit : k + 1 < n)
    (h : (order, odd) ∈ determinantOrders n) : (swapAt k order, !odd) ∈ determinantOrders n := by
  have len : order.length = n := by simpa [rows] using (order_perm h).length_eq
  obtain ⟨pre, a, c, tail, _, src, dst⟩ := swapAt_split (l := order) (k := k) (by omega)
  rw [dst]
  exact determinant_adjacent_swap pre tail a c odd (src ▸ h)

private theorem swapAt_first {l : List α} {k : Nat} (fit : k + 1 < l.length) :
    (swapAt k l)[k]'(by rw [swapAt_length]; omega) = l[k + 1] := by
  induction k generalizing l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨c, tail⟩⟩
    · simp at fit
    · simp at fit
    · rfl
  | succ k ih =>
    cases l with
    | nil => simp at fit
    | cons a l => exact ih (l := l) (by simp at fit ⊢; omega)

private theorem swapAt_second {l : List α} {k : Nat} (fit : k + 1 < l.length) :
    (swapAt k l)[k + 1]'(by rw [swapAt_length]; omega) = l[k]'(by omega) := by
  induction k generalizing l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨c, tail⟩⟩
    · simp at fit
    · simp at fit
    · rfl
  | succ k ih =>
    cases l with
    | nil => simp at fit
    | cons a l => exact ih (l := l) (by simp at fit ⊢; omega)

private theorem swapAt_other {l : List α} {k s : Nat} (hs : s < l.length) (a : s ≠ k) (c : s ≠ k + 1) :
    (swapAt k l)[s]'(by simpa using hs) = l[s] := by
  induction k generalizing l s with
  | zero =>
    cases s with
    | zero => exact False.elim (a rfl)
    | succ s =>
      cases s with
      | zero => exact False.elim (c rfl)
      | succ s =>
        rcases l with _ | ⟨x, _ | ⟨y, tail⟩⟩
        · simp at hs
        · simp at hs
        · rfl
  | succ k ih =>
    cases l with
    | nil => simp at hs
    | cons x l =>
      cases s with
      | zero => rfl
      | succ s => exact ih (by simpa using hs) (by omega) (by omega)

def shifted (mu : Partition n) (r : Fin n) : Int := (mu.part r : Int) - r.val

theorem shifted_decreasing (mu : Partition n) {i j : Fin n} (lt : i.val < j.val) : shifted mu j < shifted mu i := by
  have parts := mu.decreasing i j (Nat.le_of_lt lt)
  unfold shifted
  omega

theorem length_weights_of_length (mu : Partition n) {order : List (Fin n)} (len : order.length = n) :
    (weights mu order).length = n := by simp [weights, len, rows]

theorem weight_at (mu : Partition n) {order : List (Fin n)} (len : order.length = n) (s : Nat) (hs : s < n) :
    (weights mu order)[s]'(by rwa [length_weights_of_length mu len]) = shifted mu (order[s]'(by omega)) + s := by
  simp only [weights, List.getElem_zipWith, rows, List.getElem_finRange, weight, shifted]
  rfl

theorem weights_swapAt (mu : Partition n) {order : List (Fin n)} (len : order.length = n) (k : Nat) (fit : k + 1 < n)
    (s : Nat) (hs : s < n) :
    (weights mu (swapAt k order))[s]'(by rw [length_weights_of_length mu (by simpa)]; exact hs) =
      (weights mu order)[s]'(by rwa [length_weights_of_length mu len]) -
        ((weights mu order)[k]'(by rw [length_weights_of_length mu len]; omega) -
          (weights mu order)[k + 1]'(by rwa [length_weights_of_length mu len]) + 1) * transfer k s := by
  have swappedLen : (swapAt k order).length = n := by simpa
  have hk : k < n := by omega
  rw [weight_at mu swappedLen s hs, weight_at mu len s hs, weight_at mu len k hk, weight_at mu len (k + 1) fit]
  have idx : k + 1 < order.length := by omega
  by_cases a : s = k
  · subst s
    rw [swapAt_first idx]
    simp [transfer]
    omega
  · by_cases c : s = k + 1
    · subst s
      rw [swapAt_second idx]
      simp [transfer, show k + 1 ≠ k by omega]
      omega
    · rw [swapAt_other (l := order) (by omega) a c]
      simp [transfer, a, c]

/-- A word of shifted determinant content can be ballot only at the identity order. -/
theorem ballot_order_identity {b : PartitionBoundary n} {t : Term n}
    (mem : (t.order, t.odd) ∈ determinantOrders n) (h : IsChain b.lambda (weights b.mu t.order) t.path)
    (finish : endpoint b.lambda t.path = b.nu) (ballot : IntrinsicLR.Ballot (word (chainFill b t.path))) :
    t.order = rows n := by
  have perm := order_perm mem
  have len : t.order.length = n := by simpa [rows] using perm.length_eq
  have wlen := length_weights_of_length b.mu len
  have plen := (chain_length h).trans wlen
  have adjacent (j : Nat) (hj : j + 1 < t.order.length) :
      (t.order[j]'(by omega)).val < t.order[j + 1].val := by
    have a := chainFill_counts h finish plen j (by omega)
    have c := chainFill_counts h finish plen (j + 1) (by omega)
    rw [weight_at b.mu len j (by omega)] at a
    rw [weight_at b.mu len (j + 1) (by omega)] at c
    have ordered := ballot (word (chainFill b t.path)).length j
    rw [List.take_length] at ordered
    change (word (chainFill b t.path)).count (j + 1 + 1) ≤ _ at ordered
    have shiftedLt : shifted b.mu t.order[j + 1] < shifted b.mu (t.order[j]'(by omega)) := by omega
    rcases Nat.lt_trichotomy t.order[j].val t.order[j + 1].val with lt | eq | gt
    · exact lt
    · have eqFin : t.order[j] = t.order[j + 1] := Fin.ext eq
      rw [eqFin] at shiftedLt
      omega
    · have reverse := shifted_decreasing b.mu gt
      omega
  apply perm_eq_of_ordered (fun _ _ lt => Nat.not_lt_of_ge (Nat.le_of_lt lt)) perm _ (rows_increasing n)
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i = j
    · subst i
      exact adjacent j hj
    · exact Nat.lt_trans (ih (by omega) (by omega)) (adjacent j hj)

end GeneralLR
