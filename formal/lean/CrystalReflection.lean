import CrystalMoves

namespace GeneralLR

open HiveFlowTransport HiveLRCells

variable {n : Nat} {b : PartitionBoundary n}

theorem ballot_iff_prefix_heights (w : List Nat) :
    IntrinsicLR.Ballot w ↔ ∀ i k, 0 ≤ ballotHeight (w.take i) k := by
  unfold IntrinsicLR.Ballot ballotHeight
  constructor <;> (intro h i k; have := h i k; omega)

/-- The first violating prefix, with the least pair index in that prefix. -/
structure FirstBad (w : List Nat) (i k : Nat) : Prop where
  bad : ballotHeight (w.take i) k < 0
  before : ∀ j < i, ∀ s, 0 ≤ ballotHeight (w.take j) s
  leastPair : ∀ s < k, 0 ≤ ballotHeight (w.take i) s

theorem exists_firstBad {w : List Nat} (bad : ¬IntrinsicLR.Ballot w) : ∃ i k, FirstBad w i k := by
  have hit : ∃ i k, ballotHeight (w.take i) k < 0 := by
    apply Classical.byContradiction
    intro none
    apply bad
    apply (ballot_iff_prefix_heights w).mpr
    intro i k
    exact Int.le_of_not_gt (fun h => none ⟨i, k, h⟩)
  obtain ⟨i, atI, earlier⟩ := exists_least_nat hit
  obtain ⟨k, neg, smaller⟩ := exists_least_nat atI
  exact ⟨i, k, neg, fun j hj s => Int.le_of_not_gt (fun h => earlier j hj ⟨s, h⟩),
    fun s hs => Int.le_of_not_gt (smaller s hs)⟩

theorem FirstBad.unique {w : List Nat} {i j k l : Nat} (a : FirstBad w i k) (c : FirstBad w j l) :
    i = j ∧ k = l := by
  have eq : i = j := by
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · have := c.before i lt k; have := a.bad; omega
    · exact eq
    · have := a.before j gt l; have := c.bad; omega
  subst j
  refine ⟨rfl, ?_⟩
  rcases Nat.lt_trichotomy k l with lt | eq | gt
  · have := c.leastPair k lt; have := a.bad; omega
  · exact eq
  · have := a.leastPair l gt; have := c.bad; omega

theorem FirstBad.index_le {w : List Nat} {i k : Nat} (bad : FirstBad w i k) : i ≤ w.length := by
  apply Nat.le_of_not_gt
  intro lt
  have h := bad.before w.length lt k
  have g := bad.bad
  rw [List.take_length] at h
  rw [List.take_of_length_le (Nat.le_of_lt lt)] at g
  omega

theorem FirstBad.height_eq {w : List Nat} {i k : Nat} (bad : FirstBad w i k) :
    ballotHeight (w.take i) k = -1 := by
  have ni : i ≠ 0 := by
    intro eq
    have h := bad.bad
    simp [eq, ballotHeight] at h
  have bound := bad.index_le
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ni
  have jLt : j < w.length := by omega
  have before := bad.before j (by omega) k
  have neg := bad.bad
  rw [List.take_succ_eq_append_getElem jLt] at neg ⊢
  unfold ballotHeight at before neg ⊢
  simp only [List.count_append, List.count_cons, List.count_nil, Int.natCast_add] at neg ⊢
  have minusLe : (if (w[j] == k + 2) = true then (1 : Nat) else 0) ≤ 1 := by split <;> omega
  omega

theorem FirstBad.fit {T : SemiTableau b} {i k : Nat} (bad : FirstBad (word T.val) i k) : k + 2 ≤ n := by
  have nonzero : 0 < ((word T.val).take i).count (k + 2) := by
    have neg := bad.bad
    unfold ballotHeight at neg
    omega
  have mem := List.mem_of_mem_take (List.count_pos_iff.mp nonzero)
  obtain ⟨x, eq⟩ := mem_readRows mem
  simpa only [eq] using T.property.bounded x

theorem FirstBad.negative_min {T : SemiTableau b} {i k : Nat} (bad : FirstBad (word T.val) i k) :
    minHeight T.val k < 0 := Int.lt_of_le_of_lt (minHeight_le_take T.val T.property.weak k i) bad.bad

theorem FirstBad.not_ballot {w : List Nat} {i k : Nat} (bad : FirstBad w i k) : ¬IntrinsicLR.Ballot w := by
  intro ballot
  have h := (ballot_iff_prefix_heights w).mp ballot i k
  have neg := bad.bad
  omega

private theorem take_prefix_agrees {w v : List Nat} {i j : Nat} (same : w.take i = v.take i) (le : j ≤ i) :
    w.take j = v.take j := by
  have h := congrArg (List.take j) same
  simpa only [List.take_take, Nat.min_eq_left le] using h

theorem FirstBad.congr_take {w v : List Nat} {i k : Nat} (bad : FirstBad w i k) (same : w.take i = v.take i) :
    FirstBad v i k := by
  refine ⟨by rw [← same]; exact bad.bad, ?_, ?_⟩
  · intro j hj s
    rw [← take_prefix_agrees same (Nat.le_of_lt hj)]
    exact bad.before j hj s
  · intro s hs
    rw [← same]
    exact bad.leastPair s hs

theorem lower_preserves_firstBad {k i : Nat} {T U : SemiTableau b}
    (move : LowerMove k T U) (bad : FirstBad (word T.val) i k) : FirstBad (word U.val) i k := by
  obtain ⟨r, has, minEq, low, _, fillEq⟩ := move
  obtain ⟨p, q, old, new, height⟩ := lower_mark T.property r k has
  have neg : ballotHeight ((word T.val).take (p.length + 1)) k < -1 := by
    have prefixEq : (word T.val).take (p.length + 1) = p ++ [k + 2] := by
      rw [old, List.take_append_eq_append_take, List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left]
      rfl
    rw [prefixEq, height, minEq]
    exact low
  have iLe : i ≤ p.length := by
    apply Nat.le_of_not_gt
    intro lt
    by_cases eq : i = p.length + 1
    · have h := bad.height_eq
      rw [eq] at h
      omega
    · have h := bad.before (p.length + 1) (by omega) k
      omega
  apply bad.congr_take
  rw [old, fillEq, new, List.take_append_of_le_length iLe, List.take_append_of_le_length iLe]

theorem raise_preserves_firstBad {k i : Nat} {T U : SemiTableau b}
    (move : RaiseMove k T U) (bad : FirstBad (word T.val) i k) : FirstBad (word U.val) i k := by
  obtain ⟨r, has, minEq, low, _, _, _, fillEq⟩ := move
  obtain ⟨p, q, old, new, height⟩ := raise_mark T.property r k has
  have neg : ballotHeight ((word T.val).take p.length) k < 0 := by
    rw [old, List.take_append_of_le_length (Nat.le_refl _), List.take_length, height, minEq]
    exact low
  have iLe : i ≤ p.length := by
    apply Nat.le_of_not_gt
    intro lt
    have h := bad.before p.length lt k
    omega
  apply bad.congr_take
  rw [old, fillEq, new, List.take_append_of_le_length iLe, List.take_append_of_le_length iLe]

/-- Exactly `m` successive moves. -/
inductive Iterate (relation : α → α → Prop) : Nat → α → α → Prop where
  | zero (x : α) : Iterate relation 0 x x
  | next {m : Nat} {x y z : α} : relation x y → Iterate relation m y z → Iterate relation (m + 1) x z

private theorem Iterate.snoc {relation : α → α → Prop} {m : Nat} {x y z : α}
    (walk : Iterate relation m x y) (step : relation y z) : Iterate relation (m + 1) x z := by
  induction walk with
  | zero x => exact .next step (.zero z)
  | next h _ ih => exact .next h (ih step)

theorem Iterate.reverse {r s : α → α → Prop} (inverse : ∀ ⦃x y⦄, r x y → s y x)
    {m : Nat} {x y : α} (walk : Iterate r m x y) : Iterate s m y x := by
  induction walk with
  | zero x => exact .zero x
  | next step _ ih => exact ih.snoc (inverse step)

theorem Iterate.functional {r : α → α → Prop} (single : ∀ ⦃x y z⦄, r x y → r x z → y = z)
    {m : Nat} {x y z : α} (p : Iterate r m x y) (q : Iterate r m x z) : y = z := by
  induction p generalizing z with
  | zero x => cases q; rfl
  | next step rest ih =>
    cases q with
    | next step' rest' =>
      have eq := single step step'
      cases eq
      exact ih rest'

private theorem Iterate.preserve {r : α → α → Prop} {P : α → Prop}
    (step : ∀ ⦃x y⦄, r x y → P x → P y) {m : Nat} {x y : α} (walk : Iterate r m x y)
    (hx : P x) : P y := by
  induction walk with
  | zero => exact hx
  | next h _ ih => exact ih (step h hx)

private theorem lower_end {k m : Nat} {T U : SemiTableau b} (walk : Iterate (LowerMove k) m T U) :
    endHeight U.val k = endHeight T.val k + 2 * (m : Int) := by
  induction walk with
  | zero => simp
  | next step _ ih => have h := (lower_heights step).2; omega

private theorem raise_end {k m : Nat} {T U : SemiTableau b} (walk : Iterate (RaiseMove k) m T U) :
    endHeight U.val k = endHeight T.val k - 2 * (m : Int) := by
  induction walk with
  | zero => simp
  | next step _ ih => have h := (raise_heights step).2; omega

def transfer (k s : Nat) : Int := if s = k then 1 else if s = k + 1 then -1 else 0

private theorem lower_count {k : Nat} {T U : SemiTableau b} (move : LowerMove k T U) (s : Nat) :
    ((word U.val).count (s + 1) : Int) = ((word T.val).count (s + 1) : Int) + transfer k s := by
  obtain ⟨r, has, _, _, _, eq⟩ := move
  rw [eq, wordCount_relabel, lowerCell_letter T.property r k has]
  by_cases a : s = k
  · subst s; simp [transfer, hit, show k + 2 ≠ k + 1 by omega]
  · by_cases c : s = k + 1
    · subst s; simp [transfer, hit, show k + 1 ≠ k by omega, show k + 1 ≠ k + 2 by omega]; omega
    · simp [transfer, hit, a, c, Ne.symm a, Ne.symm c, show k + 1 ≠ s + 1 by omega, show k + 2 ≠ s + 1 by omega]

private theorem lower_counts {k m : Nat} {T U : SemiTableau b} (walk : Iterate (LowerMove k) m T U) (s : Nat) :
    ((word U.val).count (s + 1) : Int) = ((word T.val).count (s + 1) : Int) + (m : Int) * transfer k s := by
  induction walk with
  | zero => simp
  | next step _ ih =>
    rw [ih, lower_count step s, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

private theorem raise_counts {k m : Nat} {T U : SemiTableau b} (walk : Iterate (RaiseMove k) m T U) (s : Nat) :
    ((word U.val).count (s + 1) : Int) = ((word T.val).count (s + 1) : Int) - (m : Int) * transfer k s := by
  have h := lower_counts (walk.reverse (fun {_ _} step => raise_lower_inverse step)) s
  omega

/-- Reflect the unmatched letters in the selected adjacent pair, retaining the
first unmatched larger letter. The signed iteration count is total height plus one. -/
def CrystalReflect (k : Nat) (T U : SemiTableau b) : Prop :=
  (0 ≤ endHeight T.val k + 1 ∧ Iterate (RaiseMove k) (endHeight T.val k + 1).toNat T U) ∨
  (endHeight T.val k + 1 < 0 ∧ Iterate (LowerMove k) (-(endHeight T.val k + 1)).toNat T U)

theorem crystalReflect_functional {k : Nat} {T U V : SemiTableau b}
    (a : CrystalReflect k T U) (c : CrystalReflect k T V) : U = V := by
  rcases a with ⟨nonneg, a⟩ | ⟨neg, a⟩ <;> rcases c with ⟨nn, c⟩ | ⟨ng, c⟩
  · exact Iterate.functional (r := RaiseMove k) (fun {x y z} h g =>
      raise_functional (T := x) (U := y) (V := z) h g) a c
  · omega
  · omega
  · exact Iterate.functional (r := LowerMove k) (fun {x y z} h g =>
      lower_functional (T := x) (U := y) (V := z) h g) a c

theorem crystalReflect_preserves {k i : Nat} {T U : SemiTableau b}
    (reflect : CrystalReflect k T U) (bad : FirstBad (word T.val) i k) : FirstBad (word U.val) i k := by
  rcases reflect with ⟨_, walk⟩ | ⟨_, walk⟩
  · exact walk.preserve (P := fun S => FirstBad (word S.val) i k) (fun {_ _} m h => raise_preserves_firstBad m h) bad
  · exact walk.preserve (P := fun S => FirstBad (word S.val) i k) (fun {_ _} m h => lower_preserves_firstBad m h) bad

theorem crystalReflect_end {k : Nat} {T U : SemiTableau b} (reflect : CrystalReflect k T U) :
    endHeight U.val k + 1 = -(endHeight T.val k + 1) := by
  rcases reflect with ⟨sign, walk⟩ | ⟨sign, walk⟩
  · have cast := Int.toNat_of_nonneg sign
    have eq := raise_end walk
    omega
  · have cast : ((-(endHeight T.val k + 1)).toNat : Int) = -(endHeight T.val k + 1) :=
      Int.toNat_of_nonneg (by omega)
    have eq := lower_end walk
    omega

theorem crystalReflect_inverse {k : Nat} {T U : SemiTableau b} (reflect : CrystalReflect k T U) :
    CrystalReflect k U T := by
  have eq := crystalReflect_end reflect
  rcases reflect with ⟨sign, walk⟩ | ⟨sign, walk⟩
  · by_cases zero : endHeight T.val k + 1 = 0
    · rw [zero] at walk
      cases walk
      exact Or.inl ⟨sign, by rw [zero]; exact .zero T⟩
    · apply Or.inr
      refine ⟨by omega, ?_⟩
      rw [eq, Int.neg_neg]
      exact walk.reverse (fun {_ _} step => raise_lower_inverse step)
  · apply Or.inl
    refine ⟨by omega, ?_⟩
    rw [eq]
    exact walk.reverse (fun {_ _} step => lower_raise_inverse step)

theorem crystalReflect_count {k : Nat} {T U : SemiTableau b} (reflect : CrystalReflect k T U) (s : Nat) :
    ((word U.val).count (s + 1) : Int) = ((word T.val).count (s + 1) : Int) -
      (endHeight T.val k + 1) * transfer k s := by
  rcases reflect with ⟨sign, walk⟩ | ⟨sign, walk⟩
  · simpa only [Int.toNat_of_nonneg sign] using raise_counts walk s
  · have cast : ((-(endHeight T.val k + 1)).toNat : Int) = -(endHeight T.val k + 1) :=
      Int.toNat_of_nonneg (by omega)
    rw [lower_counts walk s, cast, Int.neg_mul, Int.sub_eq_add_neg]

end GeneralLR
