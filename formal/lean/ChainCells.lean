import HorizontalChains

namespace GeneralLR

open HiveFlowTransport HiveLRCells HiveLRArrays PieriPartitions
open HiveLocal.Primitive (total total_congr total_sub)

variable {n : Nat} {b : PartitionBoundary n}

theorem weights_length {mu : Partition n} {order : List (Fin n)} {odd : Bool}
    (h : (order, odd) ∈ determinantOrders n) : (weights mu order).length = n := by
  have len := (order_perm h).length_eq
  simp [weights, len, rows]

theorem identity_weights (mu : Partition n) :
    weights mu (rows n) = List.ofFn (fun r : Fin n => (mu.part r : Int)) := by
  refine List.ext_getElem (by simp [weights, rows]) ?_
  intro i hi hj
  simp only [weights, List.getElem_zipWith, List.getElem_ofFn, weight]
  have eq : (rows n)[i]'(by simpa [rows] using hj) = (⟨i, by simpa using hj⟩ : Fin n) := by simp [rows]
  rw [eq]
  simp

/-- Positive semistandard fillings with letters in `1,…,n`. -/
structure Semistandard (T : Filling b) : Prop where
  contained : Contained b
  positive : ∀ x, 0 < T x
  weak : WeakRows T
  strict : StrictColumns T
  bounded : ∀ x, T x ≤ n

theorem lr_semistandard (T : Tableau b) : Semistandard T.val where
  contained := T.property.contained
  positive := T.property.positive
  weak := T.property.weakRows
  strict := T.property.strictColumns
  bounded x := Nat.le_trans (row_letter_bound T.property.weakRows T.property.ballot x) x.row.isLt

theorem mem_readRows {T : Filling b} {i a : Nat} (mem : a ∈ readRows T i) :
    ∃ x : Cell b, T x = a := by
  induction i with
  | zero => simp [readRows] at mem
  | succ i ih =>
    rcases List.mem_append.mp mem with left | right
    · exact ih left
    · by_cases hi : i < n
      · have rowMem : a ∈ rowLeft T ⟨i, hi⟩ := by simpa [rowWord, hi] using right
        obtain ⟨j, eq⟩ := List.mem_ofFn.mp rowMem
        exact ⟨_, eq⟩
      · simp [rowWord, hi] at right

theorem word_count_tail {T : Filling b} (semi : Semistandard T) {s : Nat} (out : n ≤ s) :
    (word T).count (s + 1) = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro mem
  obtain ⟨x, eq⟩ := mem_readRows mem
  have bound := semi.bounded x
  omega

theorem cutoff_bounds {T : Filling b} (pos : ∀ x, 0 < T x) (contained : Contained b)
    (r : Fin n) (s : Nat) :
    (b.lambda.part r : Int) ≤ rightBoundary T r s ∧ rightBoundary T r s ≤ b.nu.part r := by
  rw [rightBoundary, rowPrefix_count pos]
  have count := List.countP_le_length (p := fun a => decide (a < s + 1)) (l := rowLeft T r)
  rw [length_rowLeft, width] at count
  have le := contained r
  omega

theorem cutoff_step (T : Filling b) (r : Fin n) (s : Nat) :
    rightBoundary T r (s + 1) = rightBoundary T r s + rowCounts T r s := by
  simp only [rightBoundary, rowPrefix, total]
  omega

private theorem cutoff_mono (T : Filling b) (r : Fin n) (s : Nat) :
    rightBoundary T r s ≤ rightBoundary T r (s + 1) := by
  rw [cutoff_step]
  have nonneg : 0 ≤ rowCounts T r s := Int.ofNat_nonneg _
  omega

private theorem atIndex_eq (p : Partition n) (r : Fin n) : p.atIndex r = (p.part r : Int) := by
  simp [Partition.atIndex, r.isLt]

theorem cutoff_interlace {T : Filling b} (semi : Semistandard T)
    {i j : Fin n} (adj : i.val + 1 = j.val) (s : Nat) :
    rightBoundary T j (s + 1) ≤ rightBoundary T i s := by
  have jLt := j.isLt
  have h := (columns_iff_slacks semi.positive semi.weak semi.contained).mp semi.strict
    i.val s (by omega)
  unfold columnSlack at h
  rw [adj, atIndex_eq b.lambda i, atIndex_eq b.lambda j] at h
  simp only [rightBoundary]
  omega

private theorem cutoff_decreasing {T : Filling b} (semi : Semistandard T) (s : Nat)
    (i j : Fin n) (le : i ≤ j) : rightBoundary T j s ≤ rightBoundary T i s := by
  have aux (k : Nat) (hk : k < n) (lo : i.val ≤ k) :
      rightBoundary T ⟨k, hk⟩ s ≤ rightBoundary T i s := by
    induction k with
    | zero =>
      have eq : (⟨0, hk⟩ : Fin n) = i := Fin.ext (show 0 = i.val by omega)
      rw [eq]; exact Int.le_refl _
    | succ k ih =>
      by_cases eq : i.val = k + 1
      · rw [show (⟨k + 1, hk⟩ : Fin n) = i from Fin.ext eq.symm]; exact Int.le_refl _
      · have step := cutoff_interlace semi (i := ⟨k, by omega⟩) (j := ⟨k + 1, hk⟩) rfl s
        exact Int.le_trans (cutoff_mono _ _ _) (Int.le_trans step (ih (by omega) (by omega)))
  exact aux j.val j.isLt le

/-- Keep the inner partition and the cells with letters at most `s`. -/
def cutoff {T : Filling b} (semi : Semistandard T) (s : Nat) : Partition n where
  part r := (rightBoundary T r s).toNat
  decreasing i j le := Int.toNat_le_toNat (cutoff_decreasing semi s i j le)

private theorem cast_cutoff {T : Filling b} (semi : Semistandard T) (r : Fin n) (s : Nat) :
    ((cutoff semi s).part r : Int) = rightBoundary T r s :=
  Int.toNat_of_nonneg (Int.le_trans (Int.ofNat_nonneg _) (cutoff_bounds semi.positive semi.contained r s).1)

@[simp] theorem cutoff_zero {T : Filling b} (semi : Semistandard T) : cutoff semi 0 = b.lambda := by
  apply partition_ext
  intro r
  simp [cutoff, rightBoundary, rowPrefix, total]

theorem cutoff_full {T : Filling b} (semi : Semistandard T) : cutoff semi n = b.nu := by
  apply partition_ext
  intro r
  have full : (rowLeft T r).countP (fun a => decide (a < n + 1)) = width b r := by
    rw [← length_rowLeft T r, List.countP_eq_length]
    intro a mem
    obtain ⟨j, eq⟩ := List.mem_ofFn.mp mem
    have := semi.bounded (atOffset b r j)
    exact decide_eq_true (by omega)
  have inside := semi.contained r
  have cast := cast_cutoff semi r n
  rw [rightBoundary, rowPrefix_count semi.positive, full, width] at cast
  omega

theorem cutoff_horizontal {T : Filling b} (semi : Semistandard T) (s : Nat) :
    PieriCells.HorizontalStrip (cutoff semi s) (cutoff semi (s + 1)) := by
  exact ⟨fun r => Int.toNat_le_toNat (cutoff_mono T r s),
    fun _ _ adj => Int.toNat_le_toNat (cutoff_interlace semi adj s)⟩

theorem cutoff_size {T : Filling b} (semi : Semistandard T) (s : Nat) :
    (cutoff semi (s + 1)).size = (cutoff semi s).size + ((word T).count (s + 1) : Int) := by
  rw [word, readRows_count]
  have h : (cutoff semi (s + 1)).size - (cutoff semi s).size = letterPrefix (rowCounts T) n s := by
    unfold Partition.size letterPrefix
    rw [← total_sub]
    apply total_congr
    intro r hr
    rw [atIndex_eq _ ⟨r, hr⟩, atIndex_eq _ ⟨r, hr⟩, cast_cutoff, cast_cutoff, cutoff_step]
    change rightBoundary T ⟨r, hr⟩ s + rowCounts T r s - rightBoundary T ⟨r, hr⟩ s = rowCounts T r s
    omega
  omega

def cellPath {T : Filling b} (semi : Semistandard T) : Path n :=
  (List.range' 1 n).map (cutoff semi)

theorem cellPath_stage {T : Filling b} (semi : Semistandard T) {i : Nat} (hi : i ≤ n) :
    stage b.lambda (cellPath semi) i = cutoff semi i := by
  have h := stage_range (cutoff semi) n 0 i hi
  simpa only [Nat.zero_add, cellPath, cutoff_zero] using h

@[simp] theorem cellPath_length {T : Filling b} (semi : Semistandard T) :
    (cellPath semi).length = n := by simp [cellPath]

theorem cellPath_endpoint {T : Filling b} (semi : Semistandard T) :
    endpoint b.lambda (cellPath semi) = b.nu := by
  rw [endpoint, cellPath_length, cellPath_stage semi (Nat.le_refl _), cutoff_full]

theorem cellPath_chain {T : Filling b} (semi : Semistandard T) (ds : List Int)
    (len : ds.length = n) (content : ∀ s (hs : s < ds.length), ((word T).count (s + 1) : Int) = ds[s]) :
    IsChain b.lambda ds (cellPath semi) := by
  apply chain_of_stages (by simp [len])
  intro i hi
  rw [cellPath_stage semi (by omega), cellPath_stage semi (by omega)]
  rw [← content i hi]
  exact ⟨Int.ofNat_nonneg _, cutoff_horizontal semi i, cutoff_size semi i⟩

/-- The first strip whose outer shape contains the cell gives its letter. -/
def chainFill (b : PartitionBoundary n) (ps : Path n) : Filling b :=
  fun x => ps.findIdx (fun q => decide (x.col < q.part x.row)) + 1

theorem chainFill_le {p : Partition n} {ds : List Int} {ps : Path n}
    (h : IsChain p ds ps) (r : Fin n) (c : Nat) (left : p.part r ≤ c)
    (i : Nat) (hi : i ≤ ps.length) :
    ps.findIdx (fun q => decide (c < q.part r)) + 1 ≤ i ↔ c < (stage p ps i).part r := by
  induction ps generalizing p ds i with
  | nil =>
    have eq : i = 0 := by simpa using hi
    simp [eq, stage, Nat.not_lt_of_ge left]
  | cons q qs ih =>
    cases ds with
    | nil => exact False.elim h
    | cons d ds =>
      cases i with
      | zero => simp [stage, Nat.not_lt_of_ge left]
      | succ i =>
        rw [stage, List.findIdx_cons]
        by_cases hit : c < q.part r
        · have le := stage_mono h.2 (Nat.zero_le i) (by simpa using hi) r
          have hc : c < (stage q qs i).part r := Nat.lt_of_lt_of_le hit (by simpa [stage] using le)
          simp [hit, hc]
        · have below : q.part r ≤ c := Nat.le_of_not_gt hit
          simpa [hit] using ih h.2 below i (by simpa using hi)

theorem chainFill_semistandard {ds : List Int} {ps : Path n}
    (h : IsChain b.lambda ds ps) (finish : endpoint b.lambda ps = b.nu) (len : ps.length = n) :
    Semistandard (chainFill b ps) := by
  have bounded (x : Cell b) : chainFill b ps x ≤ ps.length := by
    apply (chainFill_le h x.row x.col x.left ps.length (Nat.le_refl _)).mpr
    change x.col < (endpoint b.lambda ps).part x.row
    rw [finish]
    exact x.right
  refine ⟨?_, fun _ => Nat.zero_lt_succ _, ?_, ?_, fun x => by simpa only [len] using bounded x⟩
  · intro r
    have le := stage_mono h (Nat.zero_le ps.length) (Nat.le_refl _) r
    rw [stage_zero] at le
    change b.lambda.part r ≤ (endpoint b.lambda ps).part r at le
    simpa only [finish] using le
  · intro x y row col
    apply (chainFill_le h x.row x.col x.left _ (bounded y)).mpr
    rw [row]
    exact Nat.lt_of_le_of_lt col ((chainFill_le h y.row y.col y.left _ (bounded y)).mp (Nat.le_refl _))
  · intro x y next col
    let i := chainFill b ps y - 1
    have p : 0 < chainFill b ps y := Nat.zero_lt_succ _
    have eq : i + 1 = chainFill b ps y := by omega
    have hi : i + 1 ≤ ps.length := eq ▸ bounded y
    have dLen := chain_length h
    have strip := (stage_step h i (by omega)).2.1.2 x.row y.row next
    have below : y.col < (stage b.lambda ps (i + 1)).part y.row := by
      rw [eq]
      exact (chainFill_le h y.row y.col y.left _ (bounded y)).mp (Nat.le_refl _)
    have above := (chainFill_le h x.row x.col x.left i (by omega)).mpr (by omega)
    change chainFill b ps x ≤ i at above
    omega

theorem cutoff_chainFill {ds : List Int} {ps : Path n}
    (h : IsChain b.lambda ds ps) (finish : endpoint b.lambda ps = b.nu) (len : ps.length = n)
    {s : Nat} (hs : s ≤ ps.length) :
    cutoff (chainFill_semistandard h finish len) s = stage b.lambda ps s := by
  let T := chainFill b ps
  have semi := chainFill_semistandard h finish len
  apply partition_ext
  intro r
  let a := (cutoff semi s).part r
  let q := (stage b.lambda ps s).part r
  have aEq : (a : Int) = rightBoundary T r s := cast_cutoff semi r s
  have aBounds : (b.lambda.part r : Int) ≤ rightBoundary T r s ∧ rightBoundary T r s ≤ b.nu.part r :=
    cutoff_bounds semi.positive semi.contained r s
  rw [← aEq] at aBounds
  obtain ⟨aLo, aHi⟩ := aBounds
  have qLo : b.lambda.part r ≤ q := by
    simpa [q, stage] using stage_mono h (Nat.zero_le s) hs r
  have qHi : q ≤ b.nu.part r := by
    have le := stage_mono h hs (Nat.le_refl _) r
    change q ≤ (endpoint b.lambda ps).part r at le
    simpa only [finish] using le
  change a = q
  have test (c : Nat) (lo : b.lambda.part r ≤ c) (hi : c < b.nu.part r) : c < a ↔ c < q := by
    let x : Cell b := ⟨r, c, lo, hi⟩
    have first := (letter_lt_iff_col_lt semi.positive semi.weak x s)
    have second := chainFill_le h r c lo s hs
    change T x ≤ s ↔ c < q at second
    change T x < s + 1 ↔ (c : Int) < rightBoundary T r s at first
    rw [← aEq] at first
    omega
  apply Decidable.byContradiction
  intro ne
  by_cases lt : a < q
  · have := (test a (by omega) (by omega)).mpr lt
    exact (Nat.lt_irrefl _ this)
  · have := (test q (by omega) (by omega)).mp (by omega)
    exact (Nat.lt_irrefl _ this)

theorem chainFill_counts {ds : List Int} {ps : Path n}
    (h : IsChain b.lambda ds ps) (finish : endpoint b.lambda ps = b.nu) (len : ps.length = n)
    (s : Nat) (hs : s < ds.length) : ((word (chainFill b ps)).count (s + 1) : Int) = ds[s] := by
  have dLen := chain_length h
  have size := cutoff_size (chainFill_semistandard h finish len) s
  rw [cutoff_chainFill h finish len (by omega), cutoff_chainFill h finish len (by omega)] at size
  have step := (stage_step h s hs).2.2
  omega

theorem cellPath_fill {T : Filling b} (semi : Semistandard T) : chainFill b (cellPath semi) = T := by
  funext x
  let ds := (List.range n).map (fun i => ((word T).count (i + 1) : Int))
  have len : ds.length = n := by simp [ds]
  have h := cellPath_chain semi ds len (by intro s hs; simp [ds])
  have test (i : Nat) (hi : i ≤ n) : chainFill b (cellPath semi) x ≤ i ↔ T x ≤ i := by
    have first := chainFill_le h x.row x.col x.left i (by simpa using hi)
    rw [cellPath_stage semi hi] at first
    have second := letter_lt_iff_col_lt semi.positive semi.weak x i
    rw [← cast_cutoff semi] at second
    change chainFill b (cellPath semi) x ≤ i ↔ _ at first
    omega
  have bound := (chainFill_semistandard h (cellPath_endpoint semi) (cellPath_length semi)).bounded x
  exact Nat.le_antisymm ((test _ (semi.bounded x)).mpr (Nat.le_refl _)) ((test _ bound).mp (Nat.le_refl _))

theorem chainFill_path {ds : List Int} {ps : Path n}
    (h : IsChain b.lambda ds ps) (finish : endpoint b.lambda ps = b.nu) (len : ps.length = n) :
    cellPath (chainFill_semistandard h finish len) = ps := by
  apply path_ext (by simp [len])
  intro i hi
  simp only [cellPath_length] at hi
  rw [cellPath_stage _ hi, cutoff_chainFill h finish len (by omega)]

/-- The fiber of the identity term selected by the ballot predicate. -/
abbrev BallotPath (b : PartitionBoundary n) :=
  { ps : Path n // IsChain b.lambda (weights b.mu (rows n)) ps ∧
    endpoint b.lambda ps = b.nu ∧ IntrinsicLR.Ballot (word (chainFill b ps)) }

def ballotPathOfTableau (T : Tableau b) : BallotPath b := by
  let semi := lr_semistandard T
  have len : (weights b.mu (rows n)).length = n := by simp [identity_weights]
  refine ⟨cellPath semi, cellPath_chain semi _ len ?_, cellPath_endpoint semi, ?_⟩
  · intro s hs
    have hr : s < n := by omega
    have eq := T.property.content s
    rw [atIndex_eq b.mu ⟨s, hr⟩] at eq
    simpa [identity_weights] using eq
  · rw [cellPath_fill]
    exact T.property.ballot

def tableauOfBallotPath (ps : BallotPath b) : Tableau b := by
  have h := ps.property.1
  have finish := ps.property.2.1
  have len : ps.val.length = n := (chain_length h).trans (by simp [identity_weights])
  have semi := chainFill_semistandard h finish len
  refine ⟨chainFill b ps.val, semi.contained, semi.positive, semi.weak, semi.strict, ?_, ps.property.2.2⟩
  intro s
  by_cases hs : s < n
  · have eq := chainFill_counts h finish len s (by simpa [identity_weights] using hs)
    simpa [identity_weights, Partition.atIndex, hs] using eq
  · rw [word_count_tail semi (Nat.le_of_not_gt hs)]
    simp [Partition.atIndex, hs]

theorem ballotPath_tableau_inverse (T : Tableau b) : tableauOfBallotPath (ballotPathOfTableau T) = T := by
  apply Subtype.ext
  exact cellPath_fill (lr_semistandard T)

theorem tableau_ballotPath_inverse (ps : BallotPath b) : ballotPathOfTableau (tableauOfBallotPath ps) = ps := by
  apply Subtype.ext
  have h := ps.property.1
  have finish := ps.property.2.1
  have len : ps.val.length = n := (chain_length h).trans (by simp [identity_weights])
  exact chainFill_path h finish len

theorem ballotPath_tableau_bijection (b : PartitionBoundary n) :
    (∀ ⦃x y : BallotPath b⦄, tableauOfBallotPath x = tableauOfBallotPath y → x = y) ∧
      (∀ T : Tableau b, ∃ ps : BallotPath b, tableauOfBallotPath ps = T) := by
  refine ⟨?_, fun T => ⟨ballotPathOfTableau T, ballotPath_tableau_inverse T⟩⟩
  intro x y eq
  simpa only [tableau_ballotPath_inverse] using congrArg ballotPathOfTableau eq

end GeneralLR
