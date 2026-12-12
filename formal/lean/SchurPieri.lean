import PieriPartitions

/-! The one-row Schur product in alternant form, with intrinsic tableau and hive counts. -/

namespace SchurPieri

open HiveFlowTransport PieriAlgebra PieriCells PieriPartitions
open HiveEhrhart (HasCount)

variable {n : Nat}

def empty (n : Nat) : Partition n :=
  ⟨fun _ => 0, fun _ _ _ => Nat.le_refl _⟩

def oneRow (n k : Nat) : Partition n where
  part i := if i.val = 0 then k else 0
  decreasing i j ij := by
    by_cases h : j.val = 0
    · have h' : i.val = 0 := by
        have le : i.val ≤ j.val := ij
        omega
      simp [h, h']
    · simp [h]

private theorem empty_size (n : Nat) : (empty n).size = 0 := by
  have zero (s : Nat) : (empty n).atIndex s = 0 := by
    unfold Partition.atIndex
    split <;> rfl
  rw [supported_size _ (fun s _ => zero s), zero]

private theorem oneRow_support (n k : Nat) (i : Nat) (hi : 0 < i) :
    (oneRow n k).atIndex i = 0 := by
  unfold Partition.atIndex
  split
  · simp [oneRow, Nat.ne_of_gt hi]
  · rfl

private theorem oneRow_size (n k : Nat) (fit : 0 < n ∨ k = 0) :
    (oneRow n k).size = (k : Int) := by
  rw [supported_size _ (oneRow_support n k)]
  rcases fit with pos | zero
  · simp [Partition.atIndex, pos, oneRow]
  · subst k
    unfold Partition.atIndex
    split <;> simp [oneRow]

private def emptyStrip (n k : Nat) (fit : 0 < n ∨ k = 0) : StripTerm (empty n) k := by
  refine ⟨oneRow n k, ⟨fun _ => Nat.zero_le _, ?_⟩, ?_⟩
  · intro i j next
    have nonzero : j.val ≠ 0 := by omega
    simp [oneRow, empty, nonzero]
  · rw [empty_size, oneRow_size n k fit, Int.zero_add]

private theorem emptyStrip_unique (q : StripTerm (empty n) k) :
    q.val = oneRow n k := by
  have tail (i : Fin n) (hi : 0 < i.val) : q.val.part i = 0 := by
    let j : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
    have next : j.val + 1 = i.val := by dsimp [j]; omega
    exact Nat.eq_zero_of_le_zero (q.property.1.2 j i next)
  have support (i : Nat) (hi : 0 < i) : q.val.atIndex i = 0 := by
    unfold Partition.atIndex
    split
    · rw [tail ⟨i, ‹i < n›⟩ hi]
      rfl
    · rfl
  have size : q.val.atIndex 0 = (k : Int) :=
    (supported_size _ support).symm.trans
      (q.property.2.trans ((congrArg (· + (k : Int)) (empty_size n)).trans (Int.zero_add _)))
  apply partition_ext
  intro i
  by_cases e : i.val = 0
  · have pos : 0 < n := by have := i.isLt; omega
    rw [Partition.atIndex, dif_pos pos] at size
    have same : (⟨0, pos⟩ : Fin n) = i := Fin.ext e.symm
    rw [same] at size
    simp [oneRow, e, Int.ofNat_inj.mp size]
  · simp [oneRow, e, tail i (by omega)]

private theorem strips_empty (n k : Nat) (fit : 0 < n ∨ k = 0) :
    strips (empty n) k = [emptyStrip n k fit] := by
  have only (q : StripTerm (empty n) k) : q = emptyStrip n k fit :=
    Subtype.ext (emptyStrip_unique q)
  have present := strips_complete (empty n) k (emptyStrip n k fit)
  have unique := strips_nodup (empty n) k
  cases he : strips (empty n) k with
  | nil => simp [he] at present
  | cons q qs =>
    cases qs with
    | nil => simp only [only q]
    | cons r rs =>
      have no : q ∉ r :: rs := (List.nodup_cons.mp (he ▸ unique)).1
      exact (no (List.mem_cons.mpr (Or.inl ((only q).trans (only r).symm)))).elim

theorem empty_times_complete {R : Type u} [Ring R] (x : Fin n → R) (k : Nat)
    (fit : 0 < n ∨ k = 0) :
    partitionAlternant x (empty n) * complete x (rows n) k =
      partitionAlternant x (oneRow n k) := by
  rw [horizontal_pieri_partition_sum, strips_empty n k fit]
  simp [emptyStrip]

/-- Multiply the ordinary one-row Schur product identity by the square of the base alternant. -/
theorem one_row_schur_product {R : Type u} [Ring R] (x : Fin n → R) (p : Partition n)
    (k : Nat) (fit : 0 < n ∨ k = 0) :
    partitionAlternant x p * partitionAlternant x (oneRow n k) =
      partitionAlternant x (empty n) *
        sum ((strips p k).map fun q => partitionAlternant x q.val) := by
  rw [← empty_times_complete x k fit, mul_left_comm, horizontal_pieri_partition_sum]

/-- The Schur polynomial in the alternant quotient presentation. -/
def schur {R : Type u} [Ring R] (x : Fin n → R) (inverse : R) (p : Partition n) : R :=
  inverse * partitionAlternant x p

theorem one_row_schur_quotient {R : Type u} [Ring R] (x : Fin n → R) (p : Partition n)
    (k : Nat) (fit : 0 < n ∨ k = 0) (inverse : R)
    (unit : inverse * partitionAlternant x (empty n) = 1) :
    schur x inverse p * schur x inverse (oneRow n k) =
      sum ((strips p k).map fun q => schur x inverse q.val) := by
  change (inverse * partitionAlternant x p) * (inverse * partitionAlternant x (oneRow n k)) = _
  rw [mul_assoc, mul_left_comm (partitionAlternant x p), ← mul_assoc inverse inverse,
    one_row_schur_product x p k fit, mul_assoc, ← mul_assoc inverse (partitionAlternant x (empty n)),
    unit, one_mul]
  exact (sum_mul_map _ _ _).symm

private def stripKeys (p : Partition n) (k : Nat) : List (List Nat) :=
  (strips p k).map fun q => exponents q.val

/-- The coefficient of the outer partition in the displayed one-row Schur expansion. -/
def multiplicity (p q : Partition n) (k : Nat) : Nat :=
  (stripKeys p k).count (exponents q)

private theorem count_nodup_eq_if [BEq α] [LawfulBEq α] [DecidableEq α]
    (l : List α) (a : α) (hd : l.Nodup) :
    l.count a = if a ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp hd
    by_cases same : a = b
    · subst b
      simp [List.count_eq_zero.mpr absent]
    · simp [List.count_cons, same, Ne.symm same, ih tail]

private theorem key_mem (p q : Partition n) (k : Nat) :
    exponents q ∈ stripKeys p k ↔ HorizontalStrip p q ∧ q.size = p.size + (k : Int) := by
  rw [stripKeys, List.mem_map]
  constructor
  · rintro ⟨r, _, eq⟩
    have same := exponents_injective eq
    exact same ▸ r.property
  · intro h
    let r : StripTerm p k := ⟨q, h⟩
    exact ⟨r, strips_complete p k r, rfl⟩

theorem multiplicity_eq (p q : Partition n) (k : Nat)
    [d : Decidable (HorizontalStrip p q ∧ q.size = p.size + (k : Int))] :
    multiplicity p q k = if HorizontalStrip p q ∧ q.size = p.size + (k : Int) then 1 else 0 := by
  have nd : (stripKeys p k).Nodup :=
    (strips_nodup p k).map _ (fun _ _ ne eq => ne (Subtype.ext (exponents_injective eq)))
  rw [multiplicity, count_nodup_eq_if _ _ nd]
  by_cases h : HorizontalStrip p q ∧ q.size = p.size + (k : Int)
  · simp [h, (key_mem p q k).mpr h]
  · have absent : exponents q ∉ stripKeys p k := fun m => h ((key_mem p q k).mp m)
    simp [h, absent]

def boundaryMultiplicity : HiveDichotomy.LR.LRCoefficient :=
  fun b => multiplicity b.lambda b.nu b.mu.size.toNat

private theorem supported_nonnegative (p : Partition n)
    (oneLetter : ∀ s : Nat, 0 < s → p.atIndex s = 0) : 0 ≤ p.size := by
  rw [supported_size p oneLetter]
  unfold Partition.atIndex
  split <;> omega

theorem content_is_one_row (p : Partition n)
    (oneLetter : ∀ s : Nat, 0 < s → p.atIndex s = 0) :
    p = oneRow n p.size.toNat := by
  apply partition_ext
  intro i
  by_cases e : i.val = 0
  · have size := supported_size p oneLetter
    rw [← e, Partition.atIndex, dif_pos i.isLt] at size
    change p.size = (p.part i : Int) at size
    change p.part i = if i.val = 0 then p.size.toNat else 0
    rw [if_pos e, size, Int.toNat_ofNat]
  · have zero := oneLetter i.val (by omega)
    rw [Partition.atIndex, dif_pos i.isLt] at zero
    simp [oneRow, e, Int.ofNat_inj.mp zero]

/-- For content supported on the first letter, the Schur expansion counts intrinsic tableaux. -/
theorem tableau_counts_pieri_multiplicity (b : PartitionBoundary n)
    (oneLetter : ∀ s : Nat, 0 < s → b.mu.atIndex s = 0) :
    HasCount (HiveLRCells.Tableau b) (boundaryMultiplicity b) := by
  classical
  have cast : (b.mu.size.toNat : Int) = b.mu.size :=
    Int.toNat_of_nonneg (supported_nonnegative b.mu oneLetter)
  rw [boundaryMultiplicity, multiplicity_eq]
  simpa only [cast, b.balance, eq_self_iff_true, and_true] using tableau_count b oneLetter

/-- The existing K84 correspondence then counts the integral hive fiber at all scales. -/
theorem one_letter_hive_correspondence {b : PartitionBoundary n} {h : HiveRigidity.Height}
    (boundary : HasPartitionBoundary h b)
    (oneLetter : ∀ s : Nat, 0 < s → b.mu.atIndex s = 0) :
    HiveDichotomy.LR.HiveLRLatticeCorrespondence h b
      (fun {_} b => HiveLRCells.Tableau b) boundaryMultiplicity := by
  apply HiveLRCells.correspondence_of_tableau_counts boundary
  intro t
  apply tableau_counts_pieri_multiplicity
  intro s hs
  change (b.mu.scale t).atIndex s = 0
  rw [Partition.atIndex_scale, oneLetter s hs, Int.mul_zero]

end SchurPieri

#print axioms SchurPieri.empty_times_complete
#print axioms SchurPieri.one_row_schur_product
#print axioms SchurPieri.one_row_schur_quotient
#print axioms SchurPieri.multiplicity_eq
#print axioms SchurPieri.content_is_one_row
#print axioms SchurPieri.tableau_counts_pieri_multiplicity
#print axioms SchurPieri.one_letter_hive_correspondence
