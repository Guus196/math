import CrystalReflection

namespace GeneralLR

open HiveFlowTransport HiveLRCells

variable {n : Nat} {b : PartitionBoundary n}

private def firstTrue (bound : Nat) (test : Nat → Bool) : Nat := (List.range bound).findIdx test

private theorem firstTrue_eq {bound i : Nat} {test : Nat → Bool} (fit : i < bound)
    (yes : test i = true) (earlier : ∀ j < i, test j = false) : firstTrue bound test = i := by
  apply (List.findIdx_eq (by simpa using fit)).mpr
  simpa only [List.getElem_range] using And.intro yes earlier

private theorem firstTrue_spec {bound : Nat} {test : Nat → Bool} (hit : ∃ i < bound, test i = true) :
    firstTrue bound test < bound ∧ test (firstTrue bound test) = true ∧
      ∀ j < firstTrue bound test, test j = false := by
  obtain ⟨i, fit, yes⟩ := hit
  have lt := List.findIdx_lt_length_of_exists (xs := List.range bound)
    (p := test) ⟨i, List.mem_range.mpr fit, yes⟩
  have spec := (List.findIdx_eq lt).mp rfl
  simpa only [firstTrue, List.length_range, List.getElem_range] using And.intro lt spec

private def minimumTest (T : Filling b) (k r : Nat) : Bool :=
  decide (rowMin T r k = minHeight T k)

private theorem minimumTest_hit (T : Filling b) (k : Nat) (neg : minHeight T k < 0) :
    ∃ r < n, minimumTest T k r = true := by
  rcases (minHeight_spec T k).2.2 with zero | ⟨r, hr, eq⟩
  · omega
  · exact ⟨r, hr, decide_eq_true eq.symm⟩

private theorem minimumTest_reverse_hit (T : Filling b) (k : Nat) (neg : minHeight T k < 0) :
    ∃ r < n, minimumTest T k (n - 1 - r) = true := by
  obtain ⟨r, hr, yes⟩ := minimumTest_hit T k neg
  exact ⟨n - 1 - r, by omega, by rwa [show n - 1 - (n - 1 - r) = r by omega]⟩

private def firstMinimumRow (T : Filling b) (k : Nat) (neg : minHeight T k < 0) : Fin n :=
  ⟨firstTrue n (minimumTest T k), (firstTrue_spec (minimumTest_hit T k neg)).1⟩

private def lastMinimumRow (T : Filling b) (k : Nat) (neg : minHeight T k < 0) : Fin n :=
  ⟨n - 1 - firstTrue n (fun r => minimumTest T k (n - 1 - r)), by
    have := (firstTrue_spec (minimumTest_reverse_hit T k neg)).1
    omega⟩

private theorem firstMinimumRow_spec (T : Filling b) (k : Nat) (neg : minHeight T k < 0) :
    let r := firstMinimumRow T k neg
    rowMin T r k = minHeight T k ∧ ∀ j < r.val, rowMin T r k < rowMin T j k := by
  obtain ⟨rLt, yes, earlier⟩ := firstTrue_spec (minimumTest_hit T k neg)
  let r := firstMinimumRow T k neg
  have eq : rowMin T r k = minHeight T k := of_decide_eq_true yes
  refine ⟨eq, ?_⟩
  intro j hj
  have ne : rowMin T j k ≠ minHeight T k := of_decide_eq_false (earlier j hj)
  have le := (minHeight_spec T k).2.1 j (Nat.lt_trans hj r.isLt)
  change rowMin T r k < rowMin T j k
  omega

private theorem lastMinimumRow_spec (T : Filling b) (k : Nat) (neg : minHeight T k < 0) :
    let r := lastMinimumRow T k neg
    rowMin T r k = minHeight T k ∧ ∀ j, r.val < j → j < n → rowMin T r k < rowMin T j k := by
  obtain ⟨iLt, yes, earlier⟩ := firstTrue_spec (minimumTest_reverse_hit T k neg)
  let i := firstTrue n (fun r => minimumTest T k (n - 1 - r))
  let r := lastMinimumRow T k neg
  have rVal : r.val = n - 1 - i := rfl
  have eq : rowMin T r k = minHeight T k := of_decide_eq_true yes
  refine ⟨eq, ?_⟩
  intro j gt hj
  have jLt : n - 1 - j < i := by change r.val < j at gt; omega
  have no := earlier (n - 1 - j) jLt
  rw [show n - 1 - (n - 1 - j) = j by omega] at no
  have ne : rowMin T j k ≠ minHeight T k := of_decide_eq_false no
  have le := (minHeight_spec T k).2.1 j hj
  change rowMin T r k < rowMin T j k
  omega

def lowerStep (T : SemiTableau b) (k : Nat) (neg : minHeight T.val k < -1) : SemiTableau b := by
  let r := firstMinimumRow T.val k (by omega)
  have spec := firstMinimumRow_spec T.val k (by omega)
  change rowMin T.val r k = minHeight T.val k ∧ _ at spec
  have has := first_min_has_minus T.val k r (by have := spec.1; omega) spec.2
  exact ⟨relabel T.val (lowerCell T.property r k has) (k + 1), lower_semi T.property r k has spec.2⟩

theorem lowerStep_spec (T : SemiTableau b) (k : Nat) (neg : minHeight T.val k < -1) :
    LowerMove k T (lowerStep T k neg) := by
  let r := firstMinimumRow T.val k (by omega)
  have spec := firstMinimumRow_spec T.val k (by omega)
  change rowMin T.val r k = minHeight T.val k ∧ _ at spec
  have has := first_min_has_minus T.val k r (by have := spec.1; omega) spec.2
  exact ⟨r, has, spec.1, neg, spec.2, rfl⟩

def raiseStep (T : SemiTableau b) (k : Nat) (fit : k + 2 ≤ n) (neg : minHeight T.val k < 0)
    (above : minHeight T.val k < endHeight T.val k) : SemiTableau b := by
  let r := lastMinimumRow T.val k neg
  have spec := lastMinimumRow_spec T.val k neg
  change rowMin T.val r k = minHeight T.val k ∧ _ at spec
  have has := last_min_has_plus T.val k r (by have := spec.1; omega) spec.2
  exact ⟨relabel T.val (raiseCell T.property r k has) (k + 2), raise_semi T.property r k fit has spec.2⟩

theorem raiseStep_spec (T : SemiTableau b) (k : Nat) (fit : k + 2 ≤ n) (neg : minHeight T.val k < 0)
    (above : minHeight T.val k < endHeight T.val k) : RaiseMove k T (raiseStep T k fit neg above) := by
  let r := lastMinimumRow T.val k neg
  have spec := lastMinimumRow_spec T.val k neg
  change rowMin T.val r k = minHeight T.val k ∧ _ at spec
  have has := last_min_has_plus T.val k r (by have := spec.1; omega) spec.2
  exact ⟨r, has, spec.1, neg, above, fit, spec.2, rfl⟩

private def lowerMany (T : SemiTableau b) (k : Nat) (m : Nat) (bound : (m : Int) ≤ -minHeight T.val k - 1) :
    SemiTableau b :=
  match m with
  | 0 => T
  | m + 1 =>
    let V := lowerStep T k (by omega)
    have h := (lower_heights (lowerStep_spec T k (by omega))).1
    lowerMany V k m (by change _ ≤ -minHeight V.val k - 1; change minHeight V.val k = _ at h; omega)

private theorem lowerMany_spec (T : SemiTableau b) (k : Nat) (m : Nat) (bound : (m : Int) ≤ -minHeight T.val k - 1) :
    Iterate (LowerMove k) m T (lowerMany T k m bound) := by
  induction m generalizing T with
  | zero => exact .zero T
  | succ m ih =>
    rw [lowerMany]
    exact .next (lowerStep_spec T k (by omega)) (ih _ _)

private def raiseMany (T : SemiTableau b) (k : Nat) (m : Nat) (fit : k + 2 ≤ n) (neg : minHeight T.val k < 0)
    (bound : (m : Int) ≤ endHeight T.val k - minHeight T.val k) : SemiTableau b :=
  match m with
  | 0 => T
  | m + 1 =>
    let V := raiseStep T k fit neg (by omega)
    have h := raise_heights (raiseStep_spec T k fit neg (by omega))
    have hmin : minHeight V.val k = minHeight T.val k - 1 := h.1
    have hend : endHeight V.val k = endHeight T.val k - 2 := h.2
    raiseMany V k m fit (by omega) (by omega)

private theorem raiseMany_spec (T : SemiTableau b) (k : Nat) (m : Nat) (fit : k + 2 ≤ n)
    (neg : minHeight T.val k < 0) (bound : (m : Int) ≤ endHeight T.val k - minHeight T.val k) :
    Iterate (RaiseMove k) m T (raiseMany T k m fit neg bound) := by
  induction m generalizing T with
  | zero => exact .zero T
  | succ m ih =>
    rw [raiseMany]
    exact .next (raiseStep_spec T k fit neg (by omega)) (ih _ _ _)

/-- Compute the reflected filling using the sign and magnitude of total height plus one. -/
def reflectFilling (T : SemiTableau b) (i k : Nat) (bad : FirstBad (word T.val) i k) : SemiTableau b :=
  if sign : 0 ≤ endHeight T.val k + 1 then
    raiseMany T k (endHeight T.val k + 1).toNat bad.fit bad.negative_min (by
      have cast := Int.toNat_of_nonneg sign
      have neg := bad.negative_min
      omega)
  else
    lowerMany T k (-(endHeight T.val k + 1)).toNat (by
      have cast := Int.toNat_of_nonneg (show 0 ≤ -(endHeight T.val k + 1) by omega)
      have lower := minHeight_le_end T.val T.property.weak k
      omega)

theorem reflectFilling_spec (T : SemiTableau b) (i k : Nat) (bad : FirstBad (word T.val) i k) :
    CrystalReflect k T (reflectFilling T i k bad) := by
  unfold reflectFilling
  split
  · rename_i h; exact Or.inl ⟨h, raiseMany_spec T k _ _ _ _⟩
  · rename_i h; exact Or.inr ⟨by omega, lowerMany_spec T k _ _⟩

private def violation (w : List Nat) (i k : Nat) : Bool := decide (ballotHeight (w.take i) k < 0)

private def failingPrefix (n : Nat) (w : List Nat) (i : Nat) : Bool := (List.range n).any (violation w i)

def firstBadIndex (n : Nat) (w : List Nat) : Nat := firstTrue (w.length + 1) (failingPrefix n w)

def firstBadPair (n : Nat) (w : List Nat) : Nat := firstTrue n (violation w (firstBadIndex n w))

theorem firstBad_computed (T : SemiTableau b) (bad : ¬IntrinsicLR.Ballot (word T.val)) :
    FirstBad (word T.val) (firstBadIndex n (word T.val)) (firstBadPair n (word T.val)) := by
  obtain ⟨i, k, fail⟩ := exists_firstBad bad
  have hi := fail.index_le
  have hk := fail.fit (T := T)
  let w := word T.val
  have index : firstBadIndex n w = i := by
    apply firstTrue_eq (Nat.lt_succ_of_le hi)
    · exact List.any_eq_true.mpr ⟨k, List.mem_range.mpr (by omega), decide_eq_true fail.bad⟩
    · intro j hj
      cases yes : failingPrefix n w j with
      | false => rfl
      | true =>
        obtain ⟨s, _, h⟩ := List.any_eq_true.mp yes
        have neg : ballotHeight (w.take j) s < 0 := of_decide_eq_true h
        have le := fail.before j hj s
        change 0 ≤ ballotHeight (w.take j) s at le
        omega
  have pair : firstBadPair n w = k := by
    rw [firstBadPair, index]
    apply firstTrue_eq (by omega) (decide_eq_true fail.bad)
    intro s hs
    exact decide_eq_false (by
      intro lt
      have le := fail.leastPair s hs
      change 0 ≤ ballotHeight (w.take i) s at le
      omega)
  rw [index, pair]
  exact fail

end GeneralLR
