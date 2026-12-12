import LRIntegration
import AnyContentStretch

/-!
# The Schur bridge for arbitrary rank

Two independent formalisations meet here.

* `ktt-review/lean/all-rank` (copied unchanged into `allrank/`): for a partition
  boundary `b : PartitionBoundary n` it defines the signed Schur coefficient
  `GeneralLR.signedMultiplicity b` (the signed Pieri/Jacobi–Trudi coefficient) and
  proves `GeneralLR.littlewood_richardson`: this number is the cardinality of its
  intrinsic LR tableaux `HiveLRCells.Tableau b`.
* `ktt-c3/pilot-opus55`: list-based skew shapes and LR tableaux `GeneralLR.Tableau`,
  with stretched tableaux `GeneralLR.StretchedTableau lam mu nu t` of shape
  `tν/tλ` and content `tμ`.

Nothing here redefines either object. `Represents b lam mu nu` only says that the
three lists have the same parts as the boundary (missing parts are zero, `nu` has
exactly `n` entries). Under it we build an explicit bijection of tableaux, cell by
cell, and transfer the count. The result, `stretched_count`, says that for every
`t` the pilot's stretched tableaux are counted by the all-rank signed Schur
coefficient `signedStretch b t = signedMultiplicity (b.scale t)`.
-/

namespace SchurBridge

open HiveFlowTransport (Partition PartitionBoundary)
open HiveEhrhart (HasCount count_of_bijection)

/-- The `i`-th part of a partition of rank `n`, zero beyond the rank. -/
def partD {n : Nat} (p : Partition n) (i : Nat) : Nat :=
  if h : i < n then p.part ⟨i, h⟩ else 0

theorem partD_of_lt {n : Nat} (p : Partition n) {i : Nat} (h : i < n) :
    partD p i = p.part ⟨i, h⟩ := by
  simp only [partD, dif_pos h]

theorem partD_of_ge {n : Nat} (p : Partition n) {i : Nat} (h : ¬ i < n) : partD p i = 0 := by
  simp only [partD, dif_neg h]

theorem atIndex_eq_partD {n : Nat} (p : Partition n) (i : Nat) :
    p.atIndex i = (partD p i : Int) := by
  unfold Partition.atIndex partD
  by_cases h : i < n
  · simp only [dif_pos h]
  · simp only [dif_neg h, Int.natCast_zero]

/-- Three lists of row lengths describe the boundary `b`: same parts, missing parts
zero, and the outer list has one entry per row of the rank-`n` triangle. -/
structure Represents {n : Nat} (b : PartitionBoundary n) (lam mu nu : List Nat) : Prop where
  rows : nu.length = n
  lam_eq : ∀ i, lam.getD i 0 = partD b.lambda i
  mu_eq : ∀ i, mu.getD i 0 = partD b.mu i
  nu_eq : ∀ i, nu.getD i 0 = partD b.nu i

/-- The canonical lists of a boundary. -/
def lamL {n : Nat} (b : PartitionBoundary n) : List Nat := List.ofFn b.lambda.part
def muL {n : Nat} (b : PartitionBoundary n) : List Nat := List.ofFn b.mu.part
def nuL {n : Nat} (b : PartitionBoundary n) : List Nat := List.ofFn b.nu.part

theorem getD_ofFn {n : Nat} (p : Partition n) (i : Nat) :
    (List.ofFn p.part).getD i 0 = partD p i := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < n
  · rw [List.getElem?_eq_getElem (by simpa using h), List.getElem_ofFn, partD_of_lt p h]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega), partD_of_ge p h]
    rfl

theorem represents_canonical {n : Nat} (b : PartitionBoundary n) :
    Represents b (lamL b) (muL b) (nuL b) :=
  ⟨List.length_ofFn, getD_ofFn b.lambda, getD_ofFn b.mu, getD_ofFn b.nu⟩

theorem getD_dilate (t : Nat) (l : List Nat) (i : Nat) :
    (GeneralLR.dilate t l).getD i 0 = t * l.getD i 0 := by
  simp only [GeneralLR.dilate, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp

theorem partD_scale {n : Nat} (t : Nat) (p : Partition n) (i : Nat) :
    partD (p.scale t) i = t * partD p i := by
  by_cases h : i < n
  · rw [partD_of_lt _ h, partD_of_lt _ h]
    rfl
  · rw [partD_of_ge _ h, partD_of_ge _ h, Nat.mul_zero]

/-- Dilating the lists represents the dilated boundary. -/
theorem Represents.scale {n : Nat} {b : PartitionBoundary n} {lam mu nu : List Nat}
    (hr : Represents b lam mu nu) (t : Nat) :
    Represents (b.scale t) (GeneralLR.dilate t lam) (GeneralLR.dilate t mu)
      (GeneralLR.dilate t nu) where
  rows := by simp [GeneralLR.dilate, hr.rows]
  lam_eq i := by
    rw [getD_dilate, hr.lam_eq]
    exact (partD_scale t b.lambda i).symm
  mu_eq i := by
    rw [getD_dilate, hr.mu_eq]
    exact (partD_scale t b.mu i).symm
  nu_eq i := by
    rw [getD_dilate, hr.nu_eq]
    exact (partD_scale t b.nu i).symm

theorem contained_scale {n : Nat} {b : PartitionBoundary n} (hc : HiveLRCells.Contained b)
    (t : Nat) : HiveLRCells.Contained (b.scale t) :=
  fun r => Nat.mul_le_mul_left t (hc r)

section Bijection

variable {n : Nat} {b : PartitionBoundary n} {lam mu nu : List Nat}

theorem row_lt (hr : Represents b lam mu nu) (y : GeneralLR.Cell ⟨nu, lam⟩) : y.row < n := by
  have h := y.row_lt
  simp only [GeneralLR.Skew.rows] at h
  rw [hr.rows] at h
  exact h

theorem inn_eq (hr : Represents b lam mu nu) {i : Nat} (h : i < n) :
    GeneralLR.Skew.inn ⟨nu, lam⟩ i = b.lambda.part ⟨i, h⟩ := by
  show lam.getD i 0 = _
  rw [hr.lam_eq, partD_of_lt _ h]

theorem out_eq (hr : Represents b lam mu nu) {i : Nat} (h : i < n) :
    GeneralLR.Skew.out ⟨nu, lam⟩ i = b.nu.part ⟨i, h⟩ := by
  show nu.getD i 0 = _
  rw [hr.nu_eq, partD_of_lt _ h]

theorem width_ge (hr : Represents b lam mu nu) {i : Nat} (h : ¬ i < n) :
    GeneralLR.Skew.width ⟨nu, lam⟩ i = 0 := by
  show nu.getD i 0 - lam.getD i 0 = 0
  rw [hr.nu_eq, hr.lam_eq, partD_of_ge _ h, partD_of_ge _ h]

/-- An all-rank cell is a pilot cell. -/
def toPilot (hr : Represents b lam mu nu) (x : HiveLRCells.Cell b) : GeneralLR.Cell ⟨nu, lam⟩ :=
  ⟨x.row.val, x.col, by rw [inn_eq hr x.row.isLt]; exact x.left,
    by rw [out_eq hr x.row.isLt]; exact x.right⟩

/-- A pilot cell is an all-rank cell. -/
def ofPilot (hr : Represents b lam mu nu) (y : GeneralLR.Cell ⟨nu, lam⟩) : HiveLRCells.Cell b :=
  ⟨⟨y.row, row_lt hr y⟩, y.col, by
    have h := y.left
    rw [inn_eq hr (row_lt hr y)] at h
    exact h, by
    have h := y.right
    rw [out_eq hr (row_lt hr y)] at h
    exact h⟩

@[simp] theorem ofPilot_toPilot (hr : Represents b lam mu nu) (x : HiveLRCells.Cell b) :
    ofPilot hr (toPilot hr x) = x :=
  HiveLRCells.Cell.ext rfl rfl

@[simp] theorem toPilot_ofPilot (hr : Represents b lam mu nu) (y : GeneralLR.Cell ⟨nu, lam⟩) :
    toPilot hr (ofPilot hr y) = y :=
  GeneralLR.Cell.ext rfl rfl

/-- Transport a filling to the pilot shape. -/
def pull (hr : Represents b lam mu nu) (T : HiveLRCells.Filling b) :
    GeneralLR.Filling ⟨nu, lam⟩ :=
  fun y => T (ofPilot hr y)

/-- Transport a filling back to the all-rank shape. -/
def push (hr : Represents b lam mu nu) (U : GeneralLR.Filling ⟨nu, lam⟩) :
    HiveLRCells.Filling b :=
  fun x => U (toPilot hr x)

theorem pull_push (hr : Represents b lam mu nu) (U : GeneralLR.Filling ⟨nu, lam⟩) :
    pull hr (push hr U) = U :=
  funext fun y => congrArg U (toPilot_ofPilot hr y)

theorem push_pull (hr : Represents b lam mu nu) (T : HiveLRCells.Filling b) :
    push hr (pull hr T) = T :=
  funext fun x => congrArg T (ofPilot_toPilot hr x)

/-- Both projects read a row from right to left: the row words agree. -/
theorem rowWord_pull (hr : Represents b lam mu nu) (T : HiveLRCells.Filling b) (i : Nat) :
    GeneralLR.rowWord (pull hr T) i = HiveLRCells.rowWord T i := by
  unfold HiveLRCells.rowWord
  split
  · rename_i hi
    have hw : GeneralLR.Skew.width ⟨nu, lam⟩ i = HiveLRCells.width b ⟨i, hi⟩ := by
      unfold GeneralLR.Skew.width HiveLRCells.width
      rw [inn_eq hr hi, out_eq hr hi]
    apply List.ext_getElem
    · simp only [GeneralLR.length_rowWord, List.length_reverse, HiveLRCells.length_rowLeft, hw]
    · intro j h1 h2
      simp only [GeneralLR.rowWord, List.getElem_ofFn, List.getElem_reverse,
        HiveLRCells.rowLeft, pull]
      apply congrArg T
      apply HiveLRCells.Cell.ext
      · rfl
      have hj : j < HiveLRCells.width b ⟨i, hi⟩ := by
        simpa [HiveLRCells.length_rowLeft] using h2
      have ho := out_eq hr hi
      have hl : b.lambda.part ⟨i, hi⟩ ≤ b.nu.part ⟨i, hi⟩ := by
        unfold HiveLRCells.width at hj
        omega
      simp only [ofPilot, GeneralLR.readCell, HiveLRCells.atOffset, List.length_ofFn, ho]
      unfold HiveLRCells.width at hj ⊢
      omega
  · rename_i hi
    rw [List.eq_nil_iff_length_eq_zero, GeneralLR.length_rowWord]
    exact width_ge hr hi

theorem wordUpTo_pull (hr : Represents b lam mu nu) (T : HiveLRCells.Filling b) :
    ∀ k, GeneralLR.wordUpTo (pull hr T) k = HiveLRCells.readRows T k
  | 0 => rfl
  | k + 1 => by
    simp only [GeneralLR.wordUpTo, HiveLRCells.readRows, wordUpTo_pull hr T k, rowWord_pull hr T k]

/-- The two reading words coincide. -/
theorem word_pull (hr : Represents b lam mu nu) (T : HiveLRCells.Filling b) :
    GeneralLR.word (pull hr T) = HiveLRCells.word T := by
  show GeneralLR.wordUpTo (pull hr T) nu.length = HiveLRCells.readRows T n
  rw [hr.rows]
  exact wordUpTo_pull hr T n

theorem word_push (hr : Represents b lam mu nu) (U : GeneralLR.Filling ⟨nu, lam⟩) :
    HiveLRCells.word (push hr U) = GeneralLR.word U := by
  rw [← word_pull hr, pull_push]

theorem content_iff (hr : Represents b lam mu nu) (w : List Nat) (k : Nat) :
    w.count (k + 1) = mu.getD k 0 ↔ (w.count (k + 1) : Int) = b.mu.atIndex k := by
  rw [hr.mu_eq, atIndex_eq_partD]
  omega

theorem isLR_pull (hr : Represents b lam mu nu) {T : HiveLRCells.Filling b}
    (h : HiveLRCells.IsLR T) : GeneralLR.IsLR (pull hr T) mu where
  positive y := h.positive _
  weakRows x y hrow hcol := h.weakRows _ _ (Fin.ext hrow) hcol
  strictColumns x y hrow hcol := h.strictColumns _ _ hrow hcol
  content k := by
    rw [content_iff hr, word_pull hr]
    exact h.content k
  ballot := by
    rw [word_pull hr]
    exact h.ballot

theorem isLR_push (hr : Represents b lam mu nu) (hc : HiveLRCells.Contained b)
    {U : GeneralLR.Filling ⟨nu, lam⟩} (h : GeneralLR.IsLR U mu) :
    HiveLRCells.IsLR (push hr U) where
  contained := hc
  positive x := h.positive _
  weakRows x y hrow hcol := h.weakRows _ _ (congrArg Fin.val hrow) hcol
  strictColumns x y hrow hcol := h.strictColumns _ _ hrow hcol
  content s := by
    rw [word_push hr, ← content_iff hr]
    exact h.content s
  ballot := by
    rw [word_push hr]
    exact h.ballot

/-- **The tableau bijection.** All-rank intrinsic LR tableaux of `b` map to pilot LR
tableaux of shape `nu / lam` and content `mu`. -/
def toPilotTab (hr : Represents b lam mu nu) (T : HiveLRCells.Tableau b) :
    GeneralLR.Tableau ⟨nu, lam⟩ mu :=
  ⟨pull hr T.val, isLR_pull hr T.property⟩

def ofPilotTab (hr : Represents b lam mu nu) (hc : HiveLRCells.Contained b)
    (U : GeneralLR.Tableau ⟨nu, lam⟩ mu) : HiveLRCells.Tableau b :=
  ⟨push hr U.val, isLR_push hr hc U.property⟩

theorem ofPilotTab_toPilotTab (hr : Represents b lam mu nu) (hc : HiveLRCells.Contained b)
    (T : HiveLRCells.Tableau b) : ofPilotTab hr hc (toPilotTab hr T) = T :=
  Subtype.ext (push_pull hr T.val)

theorem toPilotTab_ofPilotTab (hr : Represents b lam mu nu) (hc : HiveLRCells.Contained b)
    (U : GeneralLR.Tableau ⟨nu, lam⟩ mu) : toPilotTab hr (ofPilotTab hr hc U) = U :=
  Subtype.ext (pull_push hr U.val)

theorem toPilotTab_injective (hr : Represents b lam mu nu) :
    ∀ ⦃T T' : HiveLRCells.Tableau b⦄, toPilotTab hr T = toPilotTab hr T' → T = T' := by
  intro T T' e
  apply Subtype.ext
  have := congrArg (fun U : GeneralLR.Tableau ⟨nu, lam⟩ mu => push hr U.val) e
  simpa only [toPilotTab, push_pull] using this

/-- Every all-rank tableau carries containment, so a nonempty all-rank fiber forces it. -/
theorem contained_of_tableau (T : HiveLRCells.Tableau b) : HiveLRCells.Contained b :=
  T.property.contained

/-- **Schur bridge at one scale.** The pilot's LR tableaux of shape `nu/lam` and
content `mu` are counted by the all-rank signed Schur coefficient. -/
theorem pilot_count (hr : Represents b lam mu nu) (hc : HiveLRCells.Contained b) :
    HasCount (GeneralLR.Tableau ⟨nu, lam⟩ mu) (GeneralLR.signedMultiplicity b) :=
  count_of_bijection (toPilotTab hr) (toPilotTab_injective hr)
    (fun U => ⟨ofPilotTab hr hc U, toPilotTab_ofPilotTab hr hc U⟩)
    (GeneralLR.littlewood_richardson b).1

end Bijection

/-- **Schur bridge at all scales.** For every `t`, the pilot's stretched tableaux of
shape `tν/tλ` and content `tμ` are counted by the all-rank signed Schur coefficient
of the stretched boundary, `signedStretch b t = signedMultiplicity (b.scale t)`. -/
theorem stretched_count {n : Nat} {b : PartitionBoundary n} {lam mu nu : List Nat}
    (hr : Represents b lam mu nu) (hc : HiveLRCells.Contained b) (t : Nat) :
    HasCount (GeneralLR.StretchedTableau lam mu nu t) (EhrhartCells.signedStretch b t) :=
  pilot_count (hr.scale t) (contained_scale hc t)

/-- The same statement with the signed coefficient itself, as an integer. -/
theorem stretched_count_signed {n : Nat} {b : PartitionBoundary n} {lam mu nu : List Nat}
    (hr : Represents b lam mu nu) (hc : HiveLRCells.Contained b) (t : Nat) :
    ∃ k : Nat, HasCount (GeneralLR.StretchedTableau lam mu nu t) k ∧
      GeneralLR.signedCoefficient (b.scale t).lambda (b.scale t).mu (b.scale t).nu = (k : Int) :=
  ⟨_, stretched_count hr hc t, (GeneralLR.littlewood_richardson (b.scale t)).2⟩

end SchurBridge

#print axioms SchurBridge.pilot_count
#print axioms SchurBridge.stretched_count
#print axioms SchurBridge.stretched_count_signed
