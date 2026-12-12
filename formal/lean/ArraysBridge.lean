import UniformTwoRow
import ArraysWindow

/-!
# Window reduction of the actual stretched LR coefficient (day 12, `arrays`)

For a partition boundary `b` of rank `n` (`λ = b.lambda`, `μ = b.mu`, `ν = b.nu`):

* `depthEnd b i k` is the right end of the cells of row `i` of `ν/λ` that have fewer than
  `k` cells of `ν/λ` above them in their column;
* `depthProfile b l` is the number of cells of `ν/λ` with exactly `l` cells of `ν/λ` above
  them (the conjugate of the multiset of column heights of `ν/λ`);
* `ContentWindow b j` says `j + 2 ≤ n` and `μ_l = depthProfile b l` for every
  `l < n` outside `{j, j+1}`.

**Main result** (`window_reduction`). If `ContentWindow b j` and `c^ν_{λμ} ≥ 1`, then there
is a boundary `b'` of the same rank whose `μ'` has at most two nonzero parts
(`μ' = (μ_j, μ_{j+1})`, `λ' = depthEnd b · j`, `ν' = depthEnd b · (j+2)`) with
`signedStretch b t = signedStretch b' t` for **every** `t`.

Proof chain at each scale `t`: Schur bridge (`SchurBridge.stretched_count`) → arrays
(`AnyContent.vec_bijection`) → window bijection (`ArraysWindow.window_bijection`, applied at
scale `t` because both the shape and the window hypothesis scale) → arrays of `b'`
(`AnyContent.vec_bijection`) → Schur bridge for `b'`. The two counts agree by
`HiveEhrhart.count_unique`.
-/

namespace ArraysWindow

open GeneralLR (Skew dilate)
open TwoLetter (Good wd rsum)
open TwoLetterStretch (base scaled)
open AnyContent (Valid)
open HiveEhrhart (HasCount count_of_bijection count_unique)
open HiveFlowTransport (Partition PartitionBoundary)
open SchurBridge (partD Represents lamL muL nuL getD_ofFn partD_of_lt partD_of_ge)

/-! ## Counting through the window bijection -/

/-- Tableaux and arrays have the same count (any content). -/
theorem valid_count {S : Skew} (hS : Good S) {μ : List Nat} {k : Nat}
    (h : HasCount (GeneralLR.Tableau S μ) k) :
    HasCount {v : Nat × Nat → Int // Valid S μ v} k := by
  have bij := AnyContent.vec_bijection hS μ
  refine count_of_bijection (AnyContent.toVec hS) ?_
    (fun v => ⟨AnyContent.ofVec v, bij.2 v⟩) h
  intro x y e
  have e' := congrArg AnyContent.ofVec e
  rwa [bij.1, bij.1] at e'

/-- Arrays of a window instance and two-letter arrays of its band have the same count. -/
theorem window_count {S : Skew} (hS : Good S) {μ : List Nat} {j : Nat}
    (hK : S.rows ≤ μ.length) (hj : j + 2 ≤ μ.length) (hW : Window S μ j) {k : Nat}
    (h : HasCount {v : Nat × Nat → Int // Valid S μ v} k) :
    HasCount {w : Nat × Nat → Int // Valid (band S j) (pair μ j) w} k := by
  have bij := window_bijection hS hK hj hW
  refine count_of_bijection (fun v => ⟨restrict j v.val, (bij.1 v.val v.property).1⟩) ?_
    (fun w => ⟨⟨extend S μ.length j w.val, (bij.2 w.val w.property).1⟩,
      Subtype.ext (bij.2 w.val w.property).2⟩) h
  intro x y e
  apply Subtype.ext
  have e' := congrArg (fun w : {w : Nat × Nat → Int // Valid (band S j) (pair μ j) w} =>
    extend S μ.length j w.val) e
  dsimp only at e'
  rw [(bij.1 x.val x.property).2, (bij.1 y.val y.property).2] at e'
  exact e'

/-! ## Scaling -/

theorem min_mul (t a c : Nat) : min (t * a) (t * c) = t * min a c := by
  by_cases h : a ≤ c
  · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.mul_le_mul_left t h)]
  · have h' : c ≤ a := by omega
    rw [Nat.min_eq_right h', Nat.min_eq_right (Nat.mul_le_mul_left t h')]

theorem cap_scaled (lam nu : List Nat) (t i k : Nat) :
    cap (scaled lam nu t) i k = t * cap (base lam nu) i k := by
  by_cases h : k ≤ i
  · rw [cap_of_le h, cap_of_le h, TwoLetterStretch.out_scaled, TwoLetterStretch.inn_scaled,
      min_mul]
  · rw [cap_of_lt (show i < k by omega), cap_of_lt (show i < k by omega),
      TwoLetterStretch.out_scaled]

theorem rows_base' (lam nu : List Nat) : (base lam nu).rows = nu.length := rfl

theorem length_dilate (t : Nat) (l : List Nat) : (dilate t l).length = l.length :=
  List.length_map _

theorem depthCount_scaled (lam nu : List Nat) (t l : Nat) :
    depthCount (scaled lam nu t) l = (t : Int) * depthCount (base lam nu) l := by
  unfold depthCount
  rw [TwoLetterStretch.rows_scaled, rows_base', ← TwoLetter.rsum_mul]
  apply rs_congr
  intro i _
  rw [cap_scaled, cap_scaled, Int.natCast_mul, Int.natCast_mul, Int.mul_sub]

/-- The window hypothesis is invariant under stretching. -/
theorem window_scaled {lam nu μ : List Nat} {j : Nat} (h : Window (base lam nu) μ j) (t : Nat) :
    Window (scaled lam nu t) (dilate t μ) j := by
  intro l hl h1 h2
  rw [length_dilate] at hl
  rw [depthCount_scaled, SchurBridge.getD_dilate, Int.natCast_mul, h l hl h1 h2]

theorem list_ext_getD {l₁ l₂ : List Nat} (hl : l₁.length = l₂.length)
    (h : ∀ i, l₁.getD i 0 = l₂.getD i 0) : l₁ = l₂ := by
  apply List.ext_getElem hl
  intro i h₁ h₂
  have e := h i
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁,
    List.getElem?_eq_getElem h₂] at e
  simpa using e

theorem capList_scaled (lam nu : List Nat) (t k : Nat) :
    capList (scaled lam nu t) k = dilate t (capList (base lam nu) k) := by
  apply list_ext_getD
  · rw [length_capList, TwoLetterStretch.rows_scaled, length_dilate, length_capList, rows_base']
  · intro i
    rw [getD_capList, SchurBridge.getD_dilate, getD_capList, cap_scaled]

/-- The band of the stretched shape is the stretched band. -/
theorem band_scaled (lam nu : List Nat) (t j : Nat) :
    band (scaled lam nu t) j =
      scaled (capList (base lam nu) j) (capList (base lam nu) (j + 2)) t := by
  show Skew.mk (capList (scaled lam nu t) (j + 2)) (capList (scaled lam nu t) j) =
    Skew.mk (dilate t (capList (base lam nu) (j + 2))) (dilate t (capList (base lam nu) j))
  rw [capList_scaled, capList_scaled]

theorem pair_dilate (μ : List Nat) (t j : Nat) : pair (dilate t μ) j = dilate t (pair μ j) := by
  show [(dilate t μ).getD j 0, (dilate t μ).getD (j + 1) 0] =
    [t * μ.getD j 0, t * μ.getD (j + 1) 0]
  rw [SchurBridge.getD_dilate, SchurBridge.getD_dilate]

/-! ## The window hypothesis on a partition boundary -/

/-- Right end of the cells of row `i` of `ν/λ` with fewer than `k` cells of `ν/λ` above them
in their column. -/
def depthEnd {n : Nat} (b : PartitionBoundary n) (i k : Nat) : Nat :=
  if k ≤ i then min (partD b.nu i) (partD b.lambda (i - k)) else partD b.nu i

/-- Number of cells of `ν/λ` with exactly `l` cells of `ν/λ` above them in their column. -/
def depthProfile {n : Nat} (b : PartitionBoundary n) (l : Nat) : Int :=
  rsum (fun i => (depthEnd b i (l + 1) : Int) - depthEnd b i l) n

/-- **Window hypothesis.** Outside the two letter indices `j, j+1`, the content equals the
depth profile of `ν/λ`. -/
def ContentWindow {n : Nat} (b : PartitionBoundary n) (j : Nat) : Prop :=
  j + 2 ≤ n ∧ ∀ l, l < n → l ≠ j → l ≠ j + 1 → (partD b.mu l : Int) = depthProfile b l

theorem rows_base {n : Nat} (b : PartitionBoundary n) : (base (lamL b) (nuL b)).rows = n :=
  List.length_ofFn

theorem length_muL {n : Nat} (b : PartitionBoundary n) : (muL b).length = n :=
  List.length_ofFn

theorem length_nuL {n : Nat} (b : PartitionBoundary n) : (nuL b).length = n :=
  List.length_ofFn

theorem cap_base {n : Nat} (b : PartitionBoundary n) (i k : Nat) :
    cap (base (lamL b) (nuL b)) i k = depthEnd b i k := by
  unfold cap depthEnd
  rw [LeanUniform.out_base', LeanUniform.inn_base']

theorem depthCount_base {n : Nat} (b : PartitionBoundary n) (l : Nat) :
    depthCount (base (lamL b) (nuL b)) l = depthProfile b l := by
  unfold depthCount depthProfile
  rw [rows_base]
  exact rs_congr n (fun i _ => by rw [cap_base, cap_base])

theorem window_of_content {n : Nat} {b : PartitionBoundary n} {j : Nat}
    (h : ContentWindow b j) : Window (base (lamL b) (nuL b)) (muL b) j := by
  intro l hl h1 h2
  rw [length_muL] at hl
  rw [depthCount_base, show (muL b).getD l 0 = partD b.mu l from getD_ofFn b.mu l]
  exact h.2 l hl h1 h2

/-! ## The two-letter boundary of the window -/

theorem cap_anti {S : Skew} (hS : Good S) (k : Nat) {i i' : Nat} (h : i ≤ i') :
    cap S i' k ≤ cap S i k := by
  obtain ⟨d, rfl⟩ : ∃ d, i' = i + d := ⟨i' - i, by omega⟩
  clear h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    show cap S (i + d + 1) k ≤ cap S i k
    exact Nat.le_trans (cap_down hS (i + d) k) ih

/-- The depth cut `cap(·, k)` as a partition of rank `n`. -/
def cutPart {n : Nat} (b : PartitionBoundary n) (hG : Good (base (lamL b) (nuL b))) (k : Nat) :
    Partition n where
  part i := cap (base (lamL b) (nuL b)) i k
  decreasing i i' h := cap_anti hG k (show (i : Nat) ≤ i' from h)

/-- The two window letters `(μ_j, μ_{j+1})` as a partition of rank `n`. -/
def pairPart {n : Nat} (b : PartitionBoundary n) (j : Nat) : Partition n where
  part i := if (i : Nat) = 0 then partD b.mu j else if (i : Nat) = 1 then partD b.mu (j + 1) else 0
  decreasing i i' h := by
    have a := LeanUniform.partD_anti' b.mu j
    have h' : (i : Nat) ≤ i' := h
    repeat' split
    all_goals omega

theorem partD_cutPart {n : Nat} (b : PartitionBoundary n) (hG : Good (base (lamL b) (nuL b)))
    (k i : Nat) : partD (cutPart b hG k) i = cap (base (lamL b) (nuL b)) i k := by
  by_cases h : i < n
  · exact partD_of_lt _ h
  · rw [partD_of_ge _ h,
      cap_beyond (show (base (lamL b) (nuL b)).rows ≤ i by rw [rows_base]; omega)]

theorem pair_getD_high (μ : List Nat) (j : Nat) {i : Nat} (h : 2 ≤ i) :
    (pair μ j).getD i 0 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  simp [pair]

theorem partD_pairPart {n : Nat} (b : PartitionBoundary n) (j : Nat) (hn : 2 ≤ n) (i : Nat) :
    partD (pairPart b j) i = (pair (muL b) j).getD i 0 := by
  have e0 : (muL b).getD j 0 = partD b.mu j := getD_ofFn b.mu j
  have e1 : (muL b).getD (j + 1) 0 = partD b.mu (j + 1) := getD_ofFn b.mu (j + 1)
  rcases i with _ | _ | i
  · rw [partD_of_lt _ (show 0 < n by omega)]
    show (if (0 : Nat) = 0 then partD b.mu j else
      if (0 : Nat) = 1 then partD b.mu (j + 1) else 0) = (muL b).getD j 0
    rw [if_pos rfl, e0]
  · rw [partD_of_lt _ (show 1 < n by omega)]
    show (if (1 : Nat) = 0 then partD b.mu j else
      if (1 : Nat) = 1 then partD b.mu (j + 1) else 0) = (muL b).getD (j + 1) 0
    rw [if_neg (by omega), if_pos rfl, e1]
  · rw [pair_getD_high _ _ (show 2 ≤ i + 2 by omega)]
    by_cases h : i + 2 < n
    · rw [partD_of_lt _ h]
      show (if i + 2 = 0 then partD b.mu j else
        if i + 2 = 1 then partD b.mu (j + 1) else 0) = 0
      rw [if_neg (by omega), if_neg (by omega)]
    · exact partD_of_ge _ h

theorem total_eq_rsum (f : Nat → Int) : ∀ m, HiveLocal.Primitive.total m f = rsum f m
  | 0 => rfl
  | m + 1 => by
    show HiveLocal.Primitive.total m f + f m = rsum f m + f m
    rw [total_eq_rsum f m]

theorem size_eq_rsum {n : Nat} (p : Partition n) :
    p.size = rsum (fun i => (partD p i : Int)) n := by
  show HiveLocal.Primitive.total n p.atIndex = _
  rw [total_eq_rsum]
  exact rs_congr n (fun i _ => SchurBridge.atIndex_eq_partD p i)

theorem rsum_pair (μ : List Nat) (j : Nat) : ∀ m, 2 ≤ m →
    rsum (fun i => ((pair μ j).getD i 0 : Int)) m =
      ((pair μ j).getD 0 0 : Int) + (pair μ j).getD 1 0
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => rsum_two _
  | m + 3, _ => by
    have e := rsum_pair μ j (m + 2) (by omega)
    have z := pair_getD_high μ j (show 2 ≤ m + 2 by omega)
    show rsum (fun i => ((pair μ j).getD i 0 : Int)) (m + 2) + ((pair μ j).getD (m + 2) 0 : Int) = _
    rw [e, z]
    omega

/-- Size balance of the window boundary, from one valid array at scale one. -/
theorem window_balance {n : Nat} (b : PartitionBoundary n) (hG : Good (base (lamL b) (nuL b)))
    {j : Nat} (hn : j + 2 ≤ n) (hW : Window (base (lamL b) (nuL b)) (muL b) j)
    {v : Nat × Nat → Int} (hv : Valid (base (lamL b) (nuL b)) (muL b) v) :
    (cutPart b hG (j + 2)).size = (cutPart b hG j).size + (pairPart b j).size := by
  have hK : (base (lamL b) (nuL b)).rows ≤ (muL b).length :=
    Nat.le_of_eq (by rw [rows_base, length_muL])
  have hj : j + 2 ≤ (muL b).length := by rw [length_muL]; exact hn
  have hw := restrict_valid hG hK hj hW hv
  have tot := total_pre hw 2
  rw [band_rows, rows_base, rsum_two] at tot
  have row : ∀ i, pre (restrict j v) i 2 =
      (cap (base (lamL b) (nuL b)) i (j + 2) : Int) - cap (base (lamL b) (nuL b)) i j := by
    intro i
    rw [← band_wd hG j i]
    exact hw.rowsum i
  rw [rs_congr n (fun i _ => row i), rs_sub'] at tot
  have e2 : rsum (fun i => (partD (cutPart b hG (j + 2)) i : Int)) n =
      rsum (fun i => (cap (base (lamL b) (nuL b)) i (j + 2) : Int)) n :=
    rs_congr n (fun i _ => by rw [partD_cutPart])
  have e0 : rsum (fun i => (partD (cutPart b hG j) i : Int)) n =
      rsum (fun i => (cap (base (lamL b) (nuL b)) i j : Int)) n :=
    rs_congr n (fun i _ => by rw [partD_cutPart])
  have ep : rsum (fun i => (partD (pairPart b j) i : Int)) n =
      ((pair (muL b) j).getD 0 0 : Int) + (pair (muL b) j).getD 1 0 := by
    rw [rs_congr n (fun i _ => show (partD (pairPart b j) i : Int) =
      ((pair (muL b) j).getD i 0 : Int) by rw [partD_pairPart b j (by omega) i])]
    exact rsum_pair (muL b) j n (by omega)
  rw [size_eq_rsum, size_eq_rsum, size_eq_rsum, e2, e0, ep]
  omega

/-- The two-letter boundary of a window instance: `λ' = cap(·, j)`, `μ' = (μ_j, μ_{j+1})`,
`ν' = cap(·, j + 2)`. -/
def windowBoundary {n : Nat} (b : PartitionBoundary n) (hG : Good (base (lamL b) (nuL b)))
    (j : Nat) (bal : (cutPart b hG (j + 2)).size = (cutPart b hG j).size + (pairPart b j).size) :
    PartitionBoundary n where
  lambda := cutPart b hG j
  mu := pairPart b j
  nu := cutPart b hG (j + 2)
  balance := bal

theorem represents_window {n : Nat} (b : PartitionBoundary n) (hG : Good (base (lamL b) (nuL b)))
    {j : Nat} (hn : j + 2 ≤ n)
    (bal : (cutPart b hG (j + 2)).size = (cutPart b hG j).size + (pairPart b j).size) :
    Represents (windowBoundary b hG j bal) (capList (base (lamL b) (nuL b)) j) (pair (muL b) j)
      (capList (base (lamL b) (nuL b)) (j + 2)) where
  rows := by rw [length_capList, rows_base]
  lam_eq i := by
    rw [getD_capList]
    exact (partD_cutPart b hG j i).symm
  mu_eq i := (partD_pairPart b j (by omega) i).symm
  nu_eq i := by
    rw [getD_capList]
    exact (partD_cutPart b hG (j + 2) i).symm

theorem contained_window {n : Nat} (b : PartitionBoundary n) (hG : Good (base (lamL b) (nuL b)))
    {j : Nat} (bal : (cutPart b hG (j + 2)).size = (cutPart b hG j).size + (pairPart b j).size) :
    HiveLRCells.Contained (windowBoundary b hG j bal) :=
  fun r => cap_mono hG r.val (show j ≤ j + 2 by omega)

/-! ## Main reduction -/

/-- **Window reduction, all scales.** If the content of `b` equals the depth profile of `ν/λ`
outside two consecutive letter indices `j, j + 1`, and `c^ν_{λμ} ≥ 1`, then the whole
stretching function of `b` is the stretching function of a boundary `b'` of the same rank
with at most two nonzero content parts. -/
theorem window_reduction {n : Nat} (b : PartitionBoundary n) {j : Nat}
    (hW : ContentWindow b j) (hc : 1 ≤ EhrhartCells.signedStretch b 1) :
    ∃ b' : PartitionBoundary n, (∀ i, 2 ≤ i → partD b'.mu i = 0) ∧
      ∀ t, EhrhartCells.signedStretch b t = EhrhartCells.signedStretch b' t := by
  have hcont := LeanUniform.contained_of_pos hc
  have hG := LeanUniform.good_base hcont
  have hn := hW.1
  have hW1 := window_of_content hW
  have pos : 1 ≤ GeneralLR.signedMultiplicity b := by
    rw [← LeanUniform.signed_at_one']
    exact hc
  obtain ⟨pts, _, _, len⟩ := SchurBridge.pilot_count (SchurBridge.represents_canonical b) hcont
  obtain ⟨T, _⟩ : ∃ T, T ∈ pts := by
    cases pts with
    | nil =>
      rw [List.length_nil] at len
      omega
    | cons T _ => exact ⟨T, by simp⟩
  have hv := (AnyContent.toVec hG T).property
  have bal := window_balance b hG hn hW1 hv
  refine ⟨windowBoundary b hG j bal, fun i hi => ?_, fun t => ?_⟩
  · show partD (pairPart b j) i = 0
    rw [partD_pairPart b j (by omega) i]
    exact pair_getD_high _ _ hi
  · have hGt := TwoLetterStretch.good_scaled hG t
    have hKt : (scaled (lamL b) (nuL b) t).rows ≤ (dilate t (muL b)).length :=
      Nat.le_of_eq (by rw [TwoLetterStretch.rows_scaled, length_dilate, length_nuL, length_muL])
    have hjt : j + 2 ≤ (dilate t (muL b)).length := by
      rw [length_dilate, length_muL]
      exact hn
    have A := window_count hGt hKt hjt (window_scaled hW1 t)
      (valid_count hGt (SchurBridge.stretched_count (SchurBridge.represents_canonical b) hcont t))
    rw [band_scaled, pair_dilate] at A
    have hGb : Good (base (capList (base (lamL b) (nuL b)) j)
        (capList (base (lamL b) (nuL b)) (j + 2))) := band_good hG j
    have B := valid_count (TwoLetterStretch.good_scaled hGb t)
      (SchurBridge.stretched_count (represents_window b hG hn bal) (contained_window b hG bal) t)
    exact count_unique A B

end ArraysWindow

#print axioms ArraysWindow.valid_count
#print axioms ArraysWindow.window_count
#print axioms ArraysWindow.window_scaled
#print axioms ArraysWindow.band_scaled
#print axioms ArraysWindow.window_balance
#print axioms ArraysWindow.window_reduction
