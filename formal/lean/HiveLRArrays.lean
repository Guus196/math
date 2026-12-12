import LRAxes

/-! The integral hive fiber and triangular Littlewood–Richardson row counts. -/

namespace HiveLRArrays

open HiveLocal HiveRigidity HiveFlowTransport
open HiveLocal.Primitive (total total_congr total_sub telescope)

abbrev Grid := Nat → Nat → Int

def rowPrefix (a : Grid) (r j : Nat) : Int := total j (a r)
def letterPrefix (a : Grid) (i s : Nat) : Int := total i (fun r => a r s)

def ballotSlack (a : Grid) (r s : Nat) : Int :=
  letterPrefix a r s - letterPrefix a (r + 1) (s + 1)

def columnSlack {n : Nat} (b : PartitionBoundary n) (a : Grid) (r s : Nat) : Int :=
  b.lambda.atIndex r + rowPrefix a r s -
    (b.lambda.atIndex (r + 1) + rowPrefix a (r + 1) (s + 1))

/-- Indices are zero-based. The entries outside the triangular support are zero.
The ballot and column inequalities are listed on the ranges where they carry
information beyond the support condition and the outer partition. -/
structure RowArray {n : Nat} (b : PartitionBoundary n) where
  entry : Grid
  outside : ∀ r s, n ≤ r ∨ r < s → entry r s = 0
  nonnegative : ∀ r s, 0 ≤ entry r s
  rowSum : ∀ r, r < n → b.lambda.atIndex r + rowPrefix entry r n = b.nu.atIndex r
  contentSum : ∀ s, s < n → letterPrefix entry n s = b.mu.atIndex s
  ballot : ∀ r s, s < r → r < n → 0 ≤ ballotSlack entry r s
  columns : ∀ r s, s ≤ r → r + 1 < n → 0 ≤ columnSlack b entry r s

@[ext] theorem RowArray.ext {n : Nat} {b : PartitionBoundary n}
    {a c : RowArray b} (eq : a.entry = c.entry) : a = c := by
  cases a; cases c; cases eq; rfl

private theorem total_zero {f : Nat → Int} {n : Nat}
    (zeros : ∀ k, k < n → f k = 0) : total n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, ih (fun k hk => zeros k (by omega)), zeros n (by omega), Int.zero_add]

private theorem total_stable {f : Nat → Int} {a b : Nat} (le : a ≤ b)
    (zeros : ∀ k, a ≤ k → k < b → f k = 0) : total b f = total a f := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    rfl
  | succ b ih =>
    by_cases same : a = b + 1
    · subst a
      rfl
    · rw [total, ih (by omega) (fun k lo hi => zeros k lo (by omega)),
        zeros b (by omega) (by omega), Int.add_zero]

private theorem total_nonnegative {f : Nat → Int} {n : Nat}
    (nonnegative : ∀ k, k < n → 0 ≤ f k) : 0 ≤ total n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    exact Int.add_nonneg (ih (fun k hk => nonnegative k (by omega))) (nonnegative n (by omega))

private theorem total_entry_le {f : Nat → Int} {n k : Nat} (bound : k < n)
    (nonnegative : ∀ j, j < n → 0 ≤ f j) : f k ≤ total n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    have last := nonnegative n (by omega)
    rw [total]
    by_cases same : k = n
    · subst k
      have pre := total_nonnegative (n := n) (fun j hj => nonnegative j (by omega))
      omega
    · have pre := ih (by omega) (fun j hj => nonnegative j (by omega))
      omega

private theorem atIndex_decreasing {n : Nat} (p : Partition n) {r s : Nat}
    (order : r ≤ s) (bound : s < n) : p.atIndex s ≤ p.atIndex r := by
  have hr : r < n := by omega
  simpa [Partition.atIndex, hr, bound] using p.decreasing ⟨r, hr⟩ ⟨s, bound⟩ order

theorem RowArray.ballot_all {n : Nat} {b : PartitionBoundary n} (a : RowArray b)
    (r s : Nat) (bound : r < n) : 0 ≤ ballotSlack a.entry r s := by
  by_cases order : s < r
  · exact a.ballot r s order bound
  · have left : letterPrefix a.entry r s = 0 :=
      total_zero (fun k hk => a.outside k s (Or.inr (by omega)))
    have right : letterPrefix a.entry (r + 1) (s + 1) = 0 :=
      total_zero (fun k hk => a.outside k (s + 1) (Or.inr (by omega)))
    simp [ballotSlack, left, right]

theorem RowArray.columns_all {n : Nat} {b : PartitionBoundary n} (a : RowArray b)
    (r s : Nat) (bound : r + 1 < n) : 0 ≤ columnSlack b a.entry r s := by
  by_cases order : s ≤ r
  · exact a.columns r s order bound
  · have full (k j : Nat) (hk : k < n) (hj : k < j) :
        rowPrefix a.entry k j = rowPrefix a.entry k n := by
      have stable (len : Nat) (le : k + 1 ≤ len) :
          rowPrefix a.entry k len = rowPrefix a.entry k (k + 1) :=
        total_stable le (fun s hs _ => a.outside k s (Or.inr (by omega)))
      rw [stable j (by omega), stable n (by omega)]
    unfold columnSlack
    rw [full r s (by omega) (by omega), full (r + 1) (s + 1) bound (by omega),
      a.rowSum r (by omega), a.rowSum (r + 1) bound]
    have decreasing := atIndex_decreasing b.nu (show r ≤ r + 1 by omega) bound
    omega

theorem RowArray.emptyRow {n : Nat} {b : PartitionBoundary n} (a : RowArray b)
    {r : Nat} (bound : r < n) (empty : b.lambda.atIndex r = b.nu.atIndex r) :
    ∀ s, a.entry r s = 0 := by
  intro s
  by_cases hs : s < n
  · have sum := a.rowSum r bound
    have le := total_entry_le hs (fun j _ => a.nonnegative r j)
    have ge := a.nonnegative r s
    unfold rowPrefix at sum
    omega
  · exact a.outside r s (Or.inr (by omega))

/-- Rassart's vertex (x,y) is stored as (y,x). The coordinates (i,j)
here mean (x+y,x), so the LR triangle is 0 ≤ j ≤ i ≤ n. -/
def site (i j : Nat) : Pt := ((i : Int) - j, (j : Int))

theorem site_rassart (x y : Nat) : site (x + y) x = ((y : Int), (x : Int)) := by
  simp [site, Int.natCast_add, Int.add_comm] <;> omega

/-- Clamp beyond the diagonal so that the inverse is a mixed difference
even on diagonal entries. -/
def labels (y : Height) (i j : Nat) : Int := y (site i (min i j))

theorem labels_at (y : Height) {i j : Nat} (le : j ≤ i) :
    labels y i j = y (site i j) := by
  simp [labels, Nat.min_eq_right le]

private theorem labels_saturates (y : Height) {i j : Nat} (le : i ≤ j) :
    labels y i j = labels y i i := by
  simp [labels, Nat.min_eq_left le]

private theorem labels_site {n : Nat} (y : Height) {p : Pt} (inside : Inside n p) :
    labels y (p.1 + p.2).toNat p.2.toNat = y p := by
  obtain ⟨x, z⟩ := p
  simp only [Inside] at inside
  have hz : (Int.toNat z : Int) = z := Int.toNat_of_nonneg inside.2.1
  have hsum : (Int.toNat (x + z) : Int) = x + z := Int.toNat_of_nonneg (by omega)
  rw [labels_at y (by omega)]
  congr 1
  simp [site, hsum, hz]

def rowStep (g : Grid) (r s : Nat) : Int := g (r + 1) s - g r s
def letterStep (g : Grid) (r s : Nat) : Int := g r (s + 1) - g r s

def mixed (g : Grid) (r s : Nat) : Int := letterStep g (r + 1) s - letterStep g r s

private theorem mixed_rowStep (g : Grid) (r s : Nat) :
    mixed g r s = rowStep g r (s + 1) - rowStep g r s := by
  unfold mixed letterStep rowStep
  omega

private theorem mixed_above (y : Height) {r s : Nat} (lt : r < s) :
    mixed (labels y) r s = 0 := by
  simp only [mixed, letterStep, labels_saturates y (i := r + 1) (j := s + 1) (by omega),
    labels_saturates y (i := r + 1) (j := s) (by omega),
    labels_saturates y (i := r) (j := s + 1) (by omega),
    labels_saturates y (i := r) (j := s) (by omega), Int.sub_self]

private theorem mixed_diagonal (y : Height) (r : Nat) :
    mixed (labels y) r r = letterStep (labels y) (r + 1) r := by
  simp [mixed, letterStep, labels_saturates y (i := r) (j := r + 1) (by omega)]

def columnSegment (r s : Nat) : Segment := diagonal ((r : Int) - s) s
def ballotSegment (r s : Nat) : Segment := eastSide ((r : Int) - s - 1) (↑s + 1)
def entrySegment (r s : Nat) : Segment := northSide ((r : Int) - s) s

private theorem columnSegment_domain {n r s : Nat} (h : s ≤ r) (bound : r + 1 < n) :
    DomainRhombus (Inside n) (columnSegment r s) := by
  simp [columnSegment, diagonal, DomainRhombus, Inside, Segment.src, Segment.dst,
    Segment.tips, neighbor]
  omega

private theorem ballotSegment_domain {n r s : Nat} (h : s < r) (bound : r < n) :
    DomainRhombus (Inside n) (ballotSegment r s) := by
  simp [ballotSegment, eastSide, DomainRhombus, Inside, Segment.src, Segment.dst,
    Segment.tips, neighbor]
  omega

private theorem entrySegment_domain {n r s : Nat} (h : s < r) (bound : r < n) :
    DomainRhombus (Inside n) (entrySegment r s) := by
  simp [entrySegment, northSide, DomainRhombus, Inside, Segment.src, Segment.dst,
    Segment.tips, neighbor]
  omega

theorem column_rh (y : Height) {r s : Nat} (h : s ≤ r) :
    rh y (columnSegment r s) = rowStep (labels y) r s - rowStep (labels y) (r + 1) (s + 1) := by
  simp only [rowStep, labels_at y h, labels_at y (by omega : s ≤ r + 1),
    labels_at y (by omega : s + 1 ≤ r + 1), labels_at y (by omega : s + 1 ≤ r + 1 + 1),
    rh, slack, columnSegment, diagonal, Segment.src, Segment.dst, Segment.tips, neighbor,
    site, Int.natCast_add, Int.natCast_one]
  have same : (↑r + 1 + 1 - (↑s + 1) : Int) = ↑r - ↑s + 1 := by omega
  have src : (↑r + 1 - ↑s : Int) = ↑r - ↑s + 1 := by omega
  have dst : (↑r + 1 - (↑s + 1) : Int) = ↑r - ↑s := by omega
  rw [same, src, dst]
  omega

theorem ballot_rh (y : Height) {r s : Nat} (h : s < r) :
    rh y (ballotSegment r s) = letterStep (labels y) r s - letterStep (labels y) (r + 1) (s + 1) := by
  simp only [letterStep, labels_at y (by omega : s ≤ r),
    labels_at y (by omega : s + 1 ≤ r), labels_at y (by omega : s + 1 ≤ r + 1),
    labels_at y (by omega : s + 1 + 1 ≤ r + 1),
    rh, slack, ballotSegment, eastSide, Segment.src, Segment.dst, Segment.tips, neighbor,
    site, Int.natCast_add, Int.natCast_one]
  have first : (↑r - (↑s + 1) : Int) = ↑r - ↑s - 1 := by omega
  have second : (↑r + 1 - (↑s + 1) : Int) = ↑r - ↑s - 1 + 1 := by omega
  have third : (↑r + 1 - (↑s + 1 + 1) : Int) = ↑r - ↑s - 1 := by omega
  have fourth : (↑s + 1 - 1 : Int) = ↑s := by omega
  rw [first, second, third, fourth]
  have fifth : (↑r - ↑s - 1 + 1 : Int) = ↑r - ↑s := by omega
  rw [fifth]
  omega

theorem entry_rh (y : Height) {r s : Nat} (h : s < r) :
    rh y (entrySegment r s) = mixed (labels y) r s := by
  simp only [mixed, letterStep, labels_at y (by omega : s ≤ r),
    labels_at y (by omega : s + 1 ≤ r), labels_at y (by omega : s + 1 ≤ r + 1),
    labels_at y (by omega : s ≤ r + 1),
    rh, slack, entrySegment, northSide, Segment.src, Segment.dst, Segment.tips, neighbor,
    site, Int.natCast_add, Int.natCast_one]
  have first : (↑r + 1 - (↑s + 1) : Int) = ↑r - ↑s := by omega
  have second : (↑r + 1 - ↑s : Int) = ↑r - ↑s + 1 := by omega
  have third : (↑r - (↑s + 1) : Int) = ↑r - ↑s - 1 := by omega
  rw [first, second, third]
  omega

theorem feasible_iff {n : Nat} {y : Height} :
    Feasible n y ↔
      (∀ r s, s ≤ r → r + 1 < n →
        0 ≤ rowStep (labels y) r s - rowStep (labels y) (r + 1) (s + 1)) ∧
      (∀ r s, s < r → r < n →
        0 ≤ letterStep (labels y) r s - letterStep (labels y) (r + 1) (s + 1)) ∧
      (∀ r s, s < r → r < n → 0 ≤ mixed (labels y) r s) := by
  constructor
  · intro feasible
    exact ⟨fun _ _ h bound => column_rh y h ▸ feasible _ (columnSegment_domain h bound),
      fun _ _ h bound => ballot_rh y h ▸ feasible _ (ballotSegment_domain h bound),
      fun _ _ h bound => entry_rh y h ▸ feasible _ (entrySegment_domain h bound)⟩
  · rintro ⟨columns, ballot, entries⟩ ⟨⟨x, z⟩, axis⟩ domain
    cases axis
    · simp [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at domain
      let r := (x + z).toNat
      let s := (z - 1).toNat
      have hr : (r : Int) = x + z := Int.toNat_of_nonneg (by omega)
      have hs : (s : Int) = z - 1 := Int.toNat_of_nonneg (by omega)
      have h : s < r := by omega
      have bound : r < n := by omega
      have same : ballotSegment r s = ⟨(x, z), .east⟩ := by
        unfold ballotSegment eastSide
        congr 1
        exact Prod.ext (by dsimp; omega) (by dsimp; omega)
      rw [← same, ballot_rh y h]
      exact ballot r s h bound
    · simp [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at domain
      let r := (x + z).toNat
      let s := z.toNat
      have hr : (r : Int) = x + z := Int.toNat_of_nonneg (by omega)
      have hs : (s : Int) = z := Int.toNat_of_nonneg (by omega)
      have h : s < r := by omega
      have bound : r < n := by omega
      have same : entrySegment r s = ⟨(x, z), .north⟩ := by
        unfold entrySegment northSide
        congr 1
        exact Prod.ext (by dsimp; omega) hs
      rw [← same, entry_rh y h]
      exact entries r s h bound
    · simp [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at domain
      let r := (x + z).toNat
      let s := z.toNat
      have hr : (r : Int) = x + z := Int.toNat_of_nonneg (by omega)
      have hs : (s : Int) = z := Int.toNat_of_nonneg (by omega)
      have h : s ≤ r := by omega
      have bound : r + 1 < n := by omega
      have same : columnSegment r s = ⟨(x, z), .diag⟩ := by
        unfold columnSegment diagonal
        congr 1
        exact Prod.ext (by dsimp; omega) hs
      rw [← same, column_rh y h]
      exact columns r s h bound

/-- The three edges record the inner, content and outer partitions. -/
structure RimSteps {n : Nat} (b : PartitionBoundary n) (g : Grid) : Prop where
  inner : ∀ k, k < n → rowStep g k 0 = b.lambda.atIndex k
  content : ∀ k, k < n → letterStep g n k = b.mu.atIndex k
  outer : ∀ k, k < n → g (k + 1) (k + 1) - g k k = b.nu.atIndex k

private theorem right_diff (y : Height) {n : Nat} (k : Fin n) :
    diff y (rightRimSide k) = rowStep (labels y) k 0 := by
  simp [diff, rightRimSide, eastSide, Segment.src, Segment.dst, neighbor, rowStep,
    labels_at y (Nat.zero_le _), site, Int.natCast_succ]

private theorem bottom_diff (y : Height) {n : Nat} (k : Fin n) :
    diff y (bottomRimSide k) = letterStep (labels y) n k := by
  simp [diff, bottomRimSide, diagonal, Segment.src, Segment.dst, neighbor, letterStep,
    labels_at y (Nat.le_of_lt k.isLt), labels_at y k.isLt, site, Int.natCast_succ]
  have first : ((n : Int) - (↑(k : Nat) + 1)) = ↑n - ↑(k : Nat) - 1 := by omega
  rw [first]

private theorem left_diff (y : Height) {n : Nat} (k : Fin n) :
    diff y (leftRimSide k) = labels y (k + 1) (k + 1) - labels y k k := by
  simp [diff, leftRimSide, northSide, Segment.src, Segment.dst, neighbor,
    labels_at y (Nat.le_refl _), site, Int.natCast_succ]

theorem rimSteps_iff {n : Nat} {b : PartitionBoundary n} {y : Height} :
    RimSteps b (labels y) ↔ HasPartitionBoundary y b := by
  constructor
  · intro rim k
    simp only [right_diff, bottom_diff, left_diff]
    have index (p : Partition n) : p.atIndex k = p.part k := by
      simp [Partition.atIndex, k.isLt]
    exact ⟨(rim.inner k k.isLt).trans (index _), (rim.content k k.isLt).trans (index _),
      (rim.outer k k.isLt).trans (index _)⟩
  · intro rim
    have parts (k : Nat) (hk : k < n) := rim ⟨k, hk⟩
    simp only [right_diff, bottom_diff, left_diff] at parts
    exact ⟨fun k hk => by simpa [Partition.atIndex, hk] using (parts k hk).1,
      fun k hk => by simpa [Partition.atIndex, hk] using (parts k hk).2.1,
      fun k hk => by simpa [Partition.atIndex, hk] using (parts k hk).2.2⟩

/-- A reference height for any balanced partition boundary. Its interior
is arbitrary, since a fiber reads the reference only off the interior. -/
def boundaryHeight {n : Nat} (b : PartitionBoundary n) : Height :=
  fun p =>
    if p.2 = 0 then total p.1.toNat b.lambda.atIndex
    else if p.1 = 0 then total p.2.toNat b.nu.atIndex
    else b.lambda.size + total p.2.toNat b.mu.atIndex

theorem boundaryHeight_rim {n : Nat} (b : PartitionBoundary n) :
    HasPartitionBoundary (boundaryHeight b) b := by
  apply rimSteps_iff.mp
  have east (i : Nat) : labels (boundaryHeight b) i 0 = total i b.lambda.atIndex := by
    simp [boundaryHeight, labels_at _ (Nat.zero_le _), site]
  have north (i : Nat) : labels (boundaryHeight b) i i = total i b.nu.atIndex := by
    cases i <;> simp [boundaryHeight, labels_at _ (Nat.le_refl _), site, total] <;> omega
  have diagonal (j : Nat) (bound : j ≤ n) :
      labels (boundaryHeight b) n j = b.lambda.size + total j b.mu.atIndex := by
    by_cases start : j = 0
    · subst j
      simp [east, Partition.size, total]
    · by_cases finish : j = n
      · subst j
        exact (north n).trans b.balance
      · have positive : (j : Int) ≠ 0 := by omega
        have before : (n : Int) - j ≠ 0 := by omega
        simp [boundaryHeight, labels_at _ bound, site, positive, before]
  constructor
  · intro k _
    simp only [rowStep, east, total]
    omega
  · intro k bound
    rw [letterStep, diagonal _ (by omega), diagonal _ (by omega), total]
    omega
  · intro k _
    simp only [north, total]
    omega

private theorem rim_eq {n : Nat} {b : PartitionBoundary n} {y z : Height}
    (yr : RimSteps b (labels y)) (zr : RimSteps b (labels z))
    (start : labels y 0 0 = labels z 0 0) {p : Pt} (inside : Inside n p)
    (rim : ¬ Interior n p) : y p = z p := by
  have first (i : Nat) (bound : i ≤ n) : labels y i 0 = labels z i 0 := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have same := (yr.inner i (by omega)).trans (zr.inner i (by omega)).symm
      unfold rowStep at same
      have pre := ih (by omega)
      omega
  have last (i : Nat) (bound : i ≤ n) : labels y i i = labels z i i := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have same := (yr.outer i (by omega)).trans (zr.outer i (by omega)).symm
      have pre := ih (by omega)
      omega
  have across (j : Nat) (bound : j ≤ n) : labels y n j = labels z n j := by
    induction j with
    | zero => exact first n (Nat.le_refl _)
    | succ j ih =>
      have same := (yr.content j (by omega)).trans (zr.content j (by omega)).symm
      unfold letterStep at same
      have pre := ih (by omega)
      omega
  obtain ⟨x, j⟩ := p
  have left := labels_site y inside
  have right := labels_site z inside
  simp only [Inside, Interior] at inside rim
  simp only [Prod.fst, Prod.snd] at *
  rw [← left, ← right]
  have side : j = 0 ∨ x = 0 ∨ x + j = (n : Int) := by omega
  rcases side with rfl | rfl | side
  · simp only [Int.add_zero, Int.toNat_zero]
    exact first _ (by omega)
  · simp only [Int.zero_add]
    exact last _ (by omega)
  · rw [side, Int.toNat_ofNat]
    exact across _ (by omega)

private def extract (n : Nat) (y : Height) (r s : Nat) : Int :=
  if r < n then mixed (labels y) r s else 0

private theorem extract_outside {n : Nat} (y : Height) (r s : Nat) (out : n ≤ r ∨ r < s) :
    extract n y r s = 0 := by
  rcases out with out | out
  · simp [extract, show ¬ r < n by omega]
  · simp [extract, mixed_above y out]

private theorem extract_row {n : Nat} (y : Height) {r : Nat} (bound : r < n) (j : Nat) :
    rowPrefix (extract n y) r j = rowStep (labels y) r j - rowStep (labels y) r 0 := by
  unfold rowPrefix
  calc
    total j (extract n y r) = total j (fun s => rowStep (labels y) r (s + 1) - rowStep (labels y) r s) :=
      total_congr _ _ _ (fun s _ => (if_pos bound).trans (mixed_rowStep (labels y) r s))
    _ = _ := telescope j (rowStep (labels y) r)

private theorem extract_letter {n : Nat} (y : Height) {i : Nat} (bound : i ≤ n) (s : Nat) :
    letterPrefix (extract n y) i s = letterStep (labels y) i s := by
  unfold letterPrefix
  calc
    total i (fun r => extract n y r s) = total i (fun r => mixed (labels y) r s) :=
      total_congr _ _ _ (fun r hr => if_pos (by omega : r < n))
    _ = letterStep (labels y) i s - letterStep (labels y) 0 s :=
      telescope i (fun r => letterStep (labels y) r s)
    _ = letterStep (labels y) i s := by simp [letterStep, labels]

private theorem partition_nonnegative {n : Nat} (p : Partition n) (s : Nat) :
    0 ≤ p.atIndex s := by
  unfold Partition.atIndex
  split <;> omega

/-- On the diagonal, the ballot rhombus compares consecutive diagonal
counts. The last count is the last part of the content partition. -/
theorem diagonal_nonnegative {n : Nat} {b : PartitionBoundary n} {y : Height}
    (feasible : Feasible n y) (rim : RimSteps b (labels y)) {r : Nat} (bound : r < n) :
    0 ≤ mixed (labels y) r r := by
  have tail_nonnegative (d k : Nat) (atEnd : k + d + 1 = n) :
      0 ≤ mixed (labels y) k k := by
    induction d generalizing k with
    | zero =>
      rw [mixed_diagonal, show k + 1 = n by omega, rim.content k (by omega)]
      exact partition_nonnegative b.mu k
    | succ d ih =>
      have next := ih (k + 1) (by omega)
      have ballot := (feasible_iff.mp feasible).2.1 (k + 1) k (by omega) (by omega)
      rw [← mixed_diagonal y k, ← mixed_diagonal y (k + 1)] at ballot
      omega
  exact tail_nonnegative (n - (r + 1)) r (by omega)

theorem fiber_rim {n t : Nat} {b : PartitionBoundary n} {h : Height}
    (rim : HasPartitionBoundary h b) (y : Fiber n h t) : RimSteps (b.scale t) (labels y.val) := by
  have scaledRim := rim.scale t
  apply rimSteps_iff.mpr
  intro k
  obtain ⟨right, bottom, left⟩ := scaledRim k
  have agree (e : Segment) (hr : RimSegment n e) :
      diff y.val e = diff (scaled t h) e := by
    unfold diff
    have src : ¬ Interior n e.src := by
      have sides := hr.2.2
      unfold Interior
      omega
    have dst : ¬ Interior n e.dst := by
      have sides := hr.2.2
      unfold Interior
      omega
    rw [y.property.2 _ dst, y.property.2 _ src]
  rw [agree _ (rightRimSide_on_rim k), agree _ (bottomRimSide_on_rim k),
    agree _ (leftRimSide_on_rim k)]
  exact ⟨right, bottom, left⟩

/-- Read the row counts from mixed differences. -/
def fromHive {n t : Nat} {b : PartitionBoundary n} {h : Height}
    (boundary : HasPartitionBoundary h b) (y : Fiber n h t) : RowArray (b.scale t) := by
  have rim := fiber_rim boundary y
  have feasible := feasible_iff.mp y.property.1
  refine ⟨extract n y.val, extract_outside y.val, ?_, ?_, ?_, ?_, ?_⟩
  · intro r s
    by_cases hr : r < n
    · by_cases hs : s ≤ r
      · rw [extract, if_pos hr]
        rcases Nat.eq_or_lt_of_le hs with rfl | lt
        · exact diagonal_nonnegative y.property.1 rim hr
        · exact feasible.2.2 r s lt hr
      · simp [extract_outside y.val r s (Or.inr (by omega))]
    · simp [extract_outside (n := n) y.val r s (Or.inl (by omega))]
  · intro r hr
    rw [extract_row y.val hr, rim.inner r hr]
    unfold rowStep
    rw [labels_saturates y.val (by omega : r + 1 ≤ n),
      labels_saturates y.val (by omega : r ≤ n)]
    have outer := rim.outer r hr
    omega
  · intro s hs
    rw [extract_letter y.val (Nat.le_refl _), rim.content s hs]
  · intro r s order bound
    rw [ballotSlack, extract_letter y.val (by omega), extract_letter y.val (by omega)]
    exact feasible.2.1 r s order bound
  · intro r s order bound
    rw [columnSlack, extract_row y.val (by omega : r < n),
      extract_row y.val bound, ← rim.inner r (by omega), ← rim.inner (r + 1) bound]
    have good := feasible.1 r s order bound
    omega

/-- The sum of the first i inner parts and the counts in rows below i
and letters below j, translated by the prescribed origin label. -/
def cumulative {n : Nat} {b : PartitionBoundary n} (a : RowArray b) (origin : Int) : Grid :=
  fun i j => origin + total i b.lambda.atIndex + total i (fun r => rowPrefix a.entry r j)

private theorem cumulative_row {n : Nat} {b : PartitionBoundary n} (a : RowArray b)
    (origin : Int) (r j : Nat) :
    rowStep (cumulative a origin) r j = b.lambda.atIndex r + rowPrefix a.entry r j := by
  simp only [rowStep, cumulative, total]
  omega

private theorem cumulative_letter {n : Nat} {b : PartitionBoundary n} (a : RowArray b)
    (origin : Int) (i s : Nat) :
    letterStep (cumulative a origin) i s = letterPrefix a.entry i s := by
  unfold letterStep cumulative letterPrefix
  rw [show ∀ x y z : Int, x + y - (x + z) = y - z by intro x y z; omega, ← total_sub]
  apply total_congr
  intro r _
  simp [rowPrefix, total] <;> omega

private theorem cumulative_saturates {n : Nat} {b : PartitionBoundary n} (a : RowArray b)
    (origin : Int) {i j : Nat} (le : i ≤ j) :
    cumulative a origin i j = cumulative a origin i i := by
  unfold cumulative
  congr 1
  apply total_congr
  intro r hr
  exact total_stable le (fun k lo _ => a.outside r k (Or.inr (by omega)))

private theorem cumulative_rim {n : Nat} {b : PartitionBoundary n} (a : RowArray b)
    (origin : Int) : RimSteps b (cumulative a origin) := by
  constructor
  · intro k _
    simp [cumulative_row, rowPrefix, total]
  · intro k bound
    exact (cumulative_letter a origin n k).trans (a.contentSum k bound)
  · intro k bound
    have hence := cumulative_row a origin k n
    have row := a.rowSum k bound
    rw [row, rowStep, cumulative_saturates a origin (by omega : k + 1 ≤ n),
      cumulative_saturates a origin (by omega : k ≤ n)] at hence
    exact hence

private instance (n : Nat) (p : Pt) : Decidable (Inside n p) := by
  unfold Inside
  infer_instance

private def place {n t : Nat} {b : PartitionBoundary n} (h : Height)
    (a : RowArray (b.scale t)) : Height :=
  fun p => if Inside n p then
    cumulative a (scaled t h (0, 0)) (p.1 + p.2).toNat p.2.toNat
  else scaled t h p

private theorem place_labels {n t : Nat} {b : PartitionBoundary n} (h : Height)
    (a : RowArray (b.scale t)) {i : Nat} (hi : i ≤ n) (j : Nat) :
    labels (place h a) i j = cumulative a (scaled t h (0, 0)) i j := by
  have atSite : Inside n (site i (min i j)) := by
    have lower := Nat.min_le_left i j
    simp only [site, Inside]
    omega
  have first : (((site i (min i j)).1 + (site i (min i j)).2).toNat) = i := by
    simp [site]
  have second : ((site i (min i j)).2).toNat = min i j := by simp [site]
  unfold labels place
  rw [if_pos atSite, first, second]
  by_cases order : j ≤ i
  · rw [Nat.min_eq_right order]
  · rw [Nat.min_eq_left (by omega), cumulative_saturates a _ (by omega : i ≤ j)]

private theorem place_row {n t : Nat} {b : PartitionBoundary n} (h : Height)
    (a : RowArray (b.scale t)) {r : Nat} (bound : r < n) (s : Nat) :
    rowStep (labels (place h a)) r s = (b.scale t).lambda.atIndex r + rowPrefix a.entry r s := by
  unfold rowStep
  rw [place_labels h a (by omega : r + 1 ≤ n), place_labels h a (by omega : r ≤ n)]
  exact cumulative_row a _ r s

private theorem place_letter {n t : Nat} {b : PartitionBoundary n} (h : Height)
    (a : RowArray (b.scale t)) {i : Nat} (bound : i ≤ n) (s : Nat) :
    letterStep (labels (place h a)) i s = letterPrefix a.entry i s := by
  unfold letterStep
  rw [place_labels h a bound, place_labels h a bound]
  exact cumulative_letter a _ i s

private theorem place_mixed {n t : Nat} {b : PartitionBoundary n} (h : Height)
    (a : RowArray (b.scale t)) {r : Nat} (bound : r < n) (s : Nat) :
    mixed (labels (place h a)) r s = a.entry r s := by
  rw [mixed, place_letter h a (by omega : r + 1 ≤ n), place_letter h a (by omega : r ≤ n)]
  simp only [letterPrefix, total]
  omega

/-- Build the hive by prefix sums and keep the prescribed values outside the board. -/
def toHive {n t : Nat} {b : PartitionBoundary n} {h : Height}
    (boundary : HasPartitionBoundary h b) (a : RowArray (b.scale t)) : Fiber n h t := by
  let y := place h a
  let origin := scaled t h (0, 0)
  have onBoard (i : Nat) (hi : i ≤ n) (j : Nat) :
      labels y i j = cumulative a origin i j := place_labels h a hi j
  refine ⟨y, ?_, ?_⟩
  · apply feasible_iff.mpr
    refine ⟨?_, ?_, ?_⟩
    · intro r s le bound
      rw [place_row h a (by omega : r < n), place_row h a bound]
      exact a.columns r s le bound
    · intro r s lt bound
      rw [place_letter h a (by omega : r ≤ n), place_letter h a (by omega : r + 1 ≤ n)]
      exact a.ballot r s lt bound
    · intro r s _ bound
      rw [place_mixed h a bound]
      exact a.nonnegative r s
  · intro p outsideInterior
    by_cases inside : Inside n p
    · have cumRim := cumulative_rim a origin
      have yRim : RimSteps (b.scale t) (labels y) := by
        exact ⟨fun k hk => by rw [place_row h a hk]; simp [rowPrefix, total],
          fun k hk => (place_letter h a (Nat.le_refl n) k).trans (a.contentSum k hk),
          fun k hk => by
            rw [onBoard (k + 1) (by omega), onBoard k (by omega)]
            exact cumRim.outer k hk⟩
      have start : labels y 0 0 = labels (scaled t h) 0 0 := by
        rw [onBoard 0 (Nat.zero_le n)]
        simp [cumulative, labels, site, total, origin]
      exact rim_eq yRim (rimSteps_iff.mpr (boundary.scale t)) start inside outsideInterior
    · exact if_neg inside

theorem toHive_labels {n t : Nat} {b : PartitionBoundary n} {h : Height}
    (boundary : HasPartitionBoundary h b) (a : RowArray (b.scale t))
    {i j : Nat} (hi : i ≤ n) (hj : j ≤ i) :
    (toHive boundary a).val (site i j) = cumulative a (scaled t h (0, 0)) i j := by
  rw [← labels_at (toHive boundary a).val hj]
  exact place_labels h a hi j

theorem toHive_slacks {n t : Nat} {b : PartitionBoundary n} {h : Height}
    (boundary : HasPartitionBoundary h b) (a : RowArray (b.scale t)) :
    (∀ r s, s ≤ r → r + 1 < n →
      rh (toHive boundary a).val (columnSegment r s) = columnSlack (b.scale t) a.entry r s) ∧
    (∀ r s, s < r → r < n →
      rh (toHive boundary a).val (ballotSegment r s) = ballotSlack a.entry r s) ∧
    (∀ r s, s < r → r < n →
      rh (toHive boundary a).val (entrySegment r s) = a.entry r s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r s le bound
    change rh (place h a) _ = _
    rw [column_rh _ le, place_row h a (by omega : r < n), place_row h a bound]
    rfl
  · intro r s lt bound
    change rh (place h a) _ = _
    rw [ballot_rh _ lt, place_letter h a (by omega : r ≤ n),
      place_letter h a (by omega : r + 1 ≤ n)]
    rfl
  · intro r s lt bound
    change rh (place h a) _ = _
    rw [entry_rh _ lt, place_mixed h a bound]

theorem fromHive_entry {n t : Nat} {b : PartitionBoundary n} {h : Height}
    (boundary : HasPartitionBoundary h b) (y : Fiber n h t) {r s : Nat} (bound : r < n) :
    (fromHive boundary y).entry r s = mixed (labels y.val) r s := if_pos bound

theorem fromHive_toHive {n t : Nat} {b : PartitionBoundary n} {h : Height}
    (boundary : HasPartitionBoundary h b) (a : RowArray (b.scale t)) :
    fromHive boundary (toHive boundary a) = a := by
  apply RowArray.ext
  funext r s
  by_cases bound : r < n
  · rw [fromHive_entry boundary _ bound]
    exact place_mixed h a bound s
  · rw [(fromHive boundary (toHive boundary a)).outside r s (Or.inl (by omega)),
      a.outside r s (Or.inl (by omega))]

theorem toHive_fromHive {n t : Nat} {b : PartitionBoundary n} {h : Height}
    (boundary : HasPartitionBoundary h b) (y : Fiber n h t) :
    toHive boundary (fromHive boundary y) = y := by
  let a := fromHive boundary y
  let origin := scaled t h (0, 0)
  have origin_eq : y.val (0, 0) = origin := y.property.2 _ (by simp [Interior])
  have reconstruct (i : Nat) (hi : i ≤ n) (j : Nat) :
      cumulative a origin i j = labels y.val i j := by
    induction i with
    | zero => simpa [cumulative, labels, site, total] using origin_eq.symm
    | succ i ih =>
      have bound : i < n := by omega
      have prior := ih (by omega)
      have step := cumulative_row a origin i j
      have row := extract_row y.val bound j
      have inner := (fiber_rim boundary y).inner i bound
      change rowPrefix a.entry i j = _ at row
      unfold rowStep at step row inner
      omega
  apply Subtype.ext
  funext p
  by_cases inside : Inside n p
  · change place h a p = y.val p
    rw [place, if_pos inside, reconstruct _ (by unfold Inside at inside; omega), labels_site y.val inside]
  · have out : ¬ Interior n p := by unfold Inside at inside; unfold Interior; omega
    exact ((toHive boundary a).property.2 p out).trans (y.property.2 p out).symm

/-- The explicit bijection for all row counts and all natural scales,
in the form consumed by K73. -/
theorem latticeBijection {n : Nat} {b : PartitionBoundary n} {h : Height}
    (boundary : HasPartitionBoundary h b) (t : Nat) :
    ∃ f : RowArray (b.scale t) → Fiber n h t,
      (∀ ⦃x y⦄, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y) := by
  refine ⟨toHive boundary, ?_, fun y => ⟨fromHive boundary y, toHive_fromHive boundary y⟩⟩
  intro x y same
  simpa only [fromHive_toHive] using congrArg (fromHive boundary) same

private theorem scale_zero_part {n : Nat} (p : Partition n) (k : Nat) :
    (p.scale 0).atIndex k = 0 := by
  simp [Partition.atIndex_scale]

/-- At scale zero there are no cells, including in an empty board. -/
def zeroArray {n : Nat} (b : PartitionBoundary n) : RowArray (b.scale 0) := by
  have empty (k : Nat) :
      (b.scale 0).lambda.atIndex k = 0 ∧ (b.scale 0).mu.atIndex k = 0 ∧
        (b.scale 0).nu.atIndex k = 0 :=
    ⟨scale_zero_part b.lambda k, scale_zero_part b.mu k, scale_zero_part b.nu k⟩
  have zeros (k : Nat) : total k (fun _ => 0) = 0 := total_zero (fun _ _ => rfl)
  exact ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ => Int.le_refl 0,
    fun k _ => by simp [rowPrefix, zeros, (empty k).1, (empty k).2.2],
    fun k _ => by simp [letterPrefix, zeros, (empty k).2.1],
    fun _ _ _ _ => by simp [ballotSlack, letterPrefix, zeros],
    fun k _ _ _ => by simp [columnSlack, rowPrefix, zeros, (empty k).1, (empty (k + 1)).1]⟩

theorem scale_zero_unique {n : Nat} {b : PartitionBoundary n} (a : RowArray (b.scale 0)) :
    a = zeroArray b := by
  apply RowArray.ext
  funext r s
  change a.entry r s = 0
  by_cases bound : r < n
  · have eq : (b.scale 0).lambda.atIndex r = (b.scale 0).nu.atIndex r :=
      (scale_zero_part b.lambda r).trans (scale_zero_part b.nu r).symm
    exact a.emptyRow bound eq s
  · exact a.outside r s (Or.inl (by omega))

theorem scale_zero_toHive {n : Nat} {b : PartitionBoundary n} {h : Height}
    (boundary : HasPartitionBoundary h b) : (toHive boundary (zeroArray b)).val = fun _ => 0 := by
  funext p
  change place h (zeroArray b) p = 0
  have lambdaZero (i : Nat) : total i (b.scale 0).lambda.atIndex = 0 :=
    total_zero (fun k _ => scale_zero_part b.lambda k)
  have entriesZero (i j : Nat) : total i (fun r => rowPrefix (zeroArray b).entry r j) = 0 :=
    total_zero (fun _ _ => total_zero (fun _ _ => rfl))
  unfold place
  split <;> simp [cumulative, scaled, lambdaZero, entriesZero]

/-- K73 can use row arrays as its tableau model. The only remaining input
to this interface is the coefficient count for that model. -/
theorem correspondence_of_row_counts {n : Nat} {b : PartitionBoundary n} {h : Height}
    {lr : HiveDichotomy.LR.LRCoefficient} (boundary : HasPartitionBoundary h b)
    (counts : ∀ t : Nat, HiveEhrhart.HasCount (RowArray (b.scale t)) (HiveDichotomy.LR.stretch lr b t)) :
    HiveDichotomy.LR.HiveLRLatticeCorrespondence h b (fun {_} b => RowArray b) lr :=
  ⟨counts, latticeBijection boundary⟩

end HiveLRArrays

#print axioms HiveLRArrays.site_rassart
#print axioms HiveLRArrays.column_rh
#print axioms HiveLRArrays.ballot_rh
#print axioms HiveLRArrays.entry_rh
#print axioms HiveLRArrays.feasible_iff
#print axioms HiveLRArrays.rimSteps_iff
#print axioms HiveLRArrays.boundaryHeight_rim
#print axioms HiveLRArrays.fiber_rim
#print axioms HiveLRArrays.diagonal_nonnegative
#print axioms HiveLRArrays.RowArray.ballot_all
#print axioms HiveLRArrays.RowArray.columns_all
#print axioms HiveLRArrays.RowArray.emptyRow
#print axioms HiveLRArrays.toHive_labels
#print axioms HiveLRArrays.toHive_slacks
#print axioms HiveLRArrays.fromHive_entry
#print axioms HiveLRArrays.fromHive_toHive
#print axioms HiveLRArrays.toHive_fromHive
#print axioms HiveLRArrays.latticeBijection
#print axioms HiveLRArrays.scale_zero_unique
#print axioms HiveLRArrays.scale_zero_toHive
#print axioms HiveLRArrays.correspondence_of_row_counts
