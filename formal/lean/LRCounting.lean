import ChainCells

namespace GeneralLR

open HiveFlowTransport HiveLRCells PieriAlgebra PieriPartitions HiveEhrhart

variable {n : Nat}

def termsAt (p mu q : Partition n) : List (Term n) :=
  (terms p mu).filter fun t => exponents (endpoint p t.path) == exponents q

theorem mem_termsAt {p mu q : Partition n} {t : Term n} :
    t ∈ termsAt p mu q ↔ t ∈ terms p mu ∧ endpoint p t.path = q := by
  rw [termsAt, List.mem_filter]
  simp only [beq_iff_eq]
  exact and_congr_right (fun _ => ⟨exponents_injective, congrArg exponents⟩)

theorem termsAt_nodup (p mu q : Partition n) : (termsAt p mu q).Nodup :=
  (terms_nodup p mu).filter _

/-- The integer coefficient of an endpoint in the signed expansion. -/
def signedCoefficient (p mu q : Partition n) : Int :=
  sum ((termsAt p mu q).map fun t => signed t.odd (1 : Int))

def ballotCheck (n : Nat) (w : List Nat) : Bool :=
  (List.range (w.length + 1)).all fun i => (List.range n).all fun s =>
    decide ((w.take i).count (s + 2) ≤ (w.take i).count (s + 1))

theorem ballotCheck_iff {n : Nat} {w : List Nat} (bound : ∀ a ∈ w, a ≤ n) :
    ballotCheck n w = true ↔ IntrinsicLR.Ballot w := by
  simp only [ballotCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro test i s
    by_cases hs : s < n
    · by_cases hi : i ≤ w.length
      · exact test i (by omega) s hs
      · rw [List.take_of_length_le (by omega)]
        simpa using test w.length (by omega) s hs
    · have zero : (w.take i).count (s + 2) = 0 := List.count_eq_zero_of_not_mem (fun mem => by
        have := bound (s + 2) (List.mem_of_mem_take mem)
        omega)
      simp [zero]
  · exact fun h i _ s _ => h i s

def goodCheck (b : PartitionBoundary n) (t : Term n) : Bool :=
  (t.order == rows n) && ballotCheck n (word (chainFill b t.path))

def goodTerms (b : PartitionBoundary n) : List (Term n) :=
  (termsAt b.lambda b.mu b.nu).filter (goodCheck b)

def badTerms (b : PartitionBoundary n) : List (Term n) :=
  (termsAt b.lambda b.mu b.nu).filter fun t => !goodCheck b t

theorem goodCheck_iff {b : PartitionBoundary n} {t : Term n}
    (mem : t ∈ termsAt b.lambda b.mu b.nu) :
    goodCheck b t = true ↔ t.order = rows n ∧ IntrinsicLR.Ballot (word (chainFill b t.path)) := by
  obtain ⟨entry, finish⟩ := mem_termsAt.mp mem
  obtain ⟨ord, h⟩ := mem_terms.mp entry
  have len := (chain_length h).trans (weights_length ord)
  have semi := chainFill_semistandard h finish len
  have bound : ∀ a ∈ word (chainFill b t.path), a ≤ n := by
    intro a ha
    obtain ⟨x, eq⟩ := mem_readRows ha
    rw [← eq]
    exact semi.bounded x
  simp [goodCheck, ballotCheck_iff bound]

theorem goodTerm_spec {b : PartitionBoundary n} {t : Term n} (mem : t ∈ goodTerms b) :
    t.odd = false ∧ ∃ ps : BallotPath b, t = ⟨rows n, false, ps.val⟩ := by
  obtain ⟨atEnd, good⟩ := List.mem_filter.mp mem
  obtain ⟨order, ballot⟩ := (goodCheck_iff atEnd).mp good
  obtain ⟨entry, finish⟩ := mem_termsAt.mp atEnd
  obtain ⟨ord, h⟩ := mem_terms.mp entry
  have parity : t.odd = false := by
    rw [order] at ord
    rw [determinant_inversion_sign ord, ← determinant_inversion_sign (determinant_identity n)]
  let path : BallotPath b := ⟨t.path, order ▸ h, finish, ballot⟩
  refine ⟨parity, path, ?_⟩
  change t = ⟨rows n, false, t.path⟩
  cases t with
  | mk o s p =>
    change o = rows n at order
    change s = false at parity
    cases order
    cases parity
    rfl

private theorem ballotPath_mem {b : PartitionBoundary n} (ps : BallotPath b) :
    (⟨rows n, false, ps.val⟩ : Term n) ∈ goodTerms b := by
  have atEnd : (⟨rows n, false, ps.val⟩ : Term n) ∈ termsAt b.lambda b.mu b.nu :=
    mem_termsAt.mpr ⟨mem_terms.mpr ⟨determinant_identity n, ps.property.1⟩, ps.property.2.1⟩
  exact List.mem_filter.mpr ⟨atEnd, (goodCheck_iff atEnd).mpr ⟨rfl, ps.property.2.2⟩⟩

def survivorMultiplicity : HiveDichotomy.LR.LRCoefficient := fun b => (goodTerms b).length

private theorem count_list_subtype {α : Type} (l : List α) (nd : l.Nodup) :
    HasCount {a // a ∈ l} l.length := by
  refine ⟨l.attach, ?_, List.mem_attach _, by simp⟩
  have mapped : (l.attach.map Subtype.val).Nodup := by simpa using nd
  exact mapped.of_map Subtype.val (fun _ _ h eq => h (congrArg Subtype.val eq))

theorem intrinsic_count (b : PartitionBoundary n) : HasCount (Tableau b) (survivorMultiplicity b) := by
  have bv := ballotPath_tableau_bijection b
  apply count_of_bijection tableauOfBallotPath bv.1 bv.2
  let f (t : {t // t ∈ goodTerms b}) : BallotPath b := by
    have atEnd := (List.mem_filter.mp t.property).1
    have ord := ((goodCheck_iff atEnd).mp (List.mem_filter.mp t.property).2).1
    have spec := mem_termsAt.mp atEnd
    refine ⟨t.val.path, ord ▸ (mem_terms.mp spec.1).2, spec.2, ?_⟩
    exact ((goodCheck_iff atEnd).mp (List.mem_filter.mp t.property).2).2
  apply count_of_bijection f
  · intro a c eq
    have paths := congrArg Subtype.val eq
    obtain ⟨_, ps, ha⟩ := goodTerm_spec a.property
    obtain ⟨_, qs, hc⟩ := goodTerm_spec c.property
    change a.val.path = c.val.path at paths
    apply Subtype.ext
    rw [ha, hc]
    exact congrArg (fun p => (⟨rows n, false, p⟩ : Term n)) (by simpa only [ha, hc] using paths)
  · intro ps
    exact ⟨⟨⟨rows n, false, ps.val⟩, ballotPath_mem ps⟩, Subtype.ext rfl⟩
  · exact count_list_subtype _ ((termsAt_nodup _ _ _).filter _)

abbrev BadTerm (b : PartitionBoundary n) := {t : Term n // t ∈ badTerms b}

/-- The only cancellation input: an involution of the enumerated nonsurvivors
in one endpoint fiber, with complementary Boolean signs. -/
def SignReversal (b : PartitionBoundary n) : Prop :=
  ∃ flip : BadTerm b → BadTerm b,
    (∀ t, flip (flip t) = t) ∧ (∀ t, (flip t).val.odd = !t.val.odd)

private theorem sum_split {R : Type u} [Ring R] (l : List α) (keep : α → Bool) (v : α → R) :
    sum (l.map v) = sum ((l.filter keep).map v) + sum ((l.filter fun t => !keep t).map v) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : keep a <;> simp only [List.map_cons, sum_cons, List.filter_cons, h,
      Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true, if_false, ih]
    · rw [← add_assoc, ← add_assoc, add_comm (v a)]
    · rw [add_assoc]

private theorem sum_cancel_pairs {R : Type u} [Ring R] (k : Nat) (l : List α) (nd : l.Nodup)
    (v : α → R) (flip : α → α) (mem : ∀ a ∈ l, flip a ∈ l)
    (twice : ∀ a ∈ l, flip (flip a) = a) (free : ∀ a ∈ l, flip a ≠ a)
    (neg : ∀ a ∈ l, v (flip a) = 0 - v a) (len : l.length ≤ k) : sum (l.map v) = 0 := by
  induction k generalizing l with
  | zero =>
    have eq : l = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
    simp [eq]
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons a l =>
      have ha : a ∈ a :: l := by simp
      have ne := free a ha
      have mate := (List.mem_cons.mp (mem a ha)).resolve_left ne
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem mate
      have distinct := List.nodup_cons.mp nd
      have parts := List.pairwise_append.mp distinct.2
      have postParts := List.nodup_cons.mp parts.2.1
      have sub (x : α) (hx : x ∈ pre ++ post) : x ∈ a :: (pre ++ flip a :: post) := by
        rcases List.mem_append.mp hx with before | after
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ before)
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ after))
      have hlen : (pre ++ post).length ≤ k := by simp at len ⊢; omega
      have smaller : (pre ++ post).Nodup :=
        List.pairwise_append.mpr ⟨parts.1, postParts.2, fun _ hx _ hy => parts.2.2 _ hx _ (by simp [hy])⟩
      have closed (x : α) (hx : x ∈ pre ++ post) : flip x ∈ pre ++ post := by
        have hx' := sub x hx
        have m := mem x hx'
        have noA : x ≠ a := by
          intro eq
          subst x
          apply distinct.1
          rcases List.mem_append.mp hx with left | right
          · exact List.mem_append_left _ left
          · exact List.mem_append_right _ (by simp [right])
        have noMate : x ≠ flip a := by
          intro eq
          subst x
          rcases List.mem_append.mp hx with left | right
          · exact parts.2.2 _ left _ (by simp) rfl
          · exact postParts.1 right
        have notFirst : flip x ≠ a := fun eq => noMate ((twice x hx').symm.trans (congrArg flip eq))
        have notMate : flip x ≠ flip a := fun eq => noA ((twice x hx').symm.trans
          ((congrArg flip eq).trans (twice a ha)))
        rcases List.mem_append.mp ((List.mem_cons.mp m).resolve_left notFirst) with left | right
        · exact List.mem_append_left _ left
        · exact List.mem_append_right _ ((List.mem_cons.mp right).resolve_left notMate)
      have zero := ih (pre ++ post) smaller (fun x hx => closed x hx)
        (fun x hx => twice x (sub x hx)) (fun x hx => free x (sub x hx))
        (fun x hx => neg x (sub x hx)) hlen
      simp only [List.map_cons, List.map_append, sum_cons, sum_append] at zero ⊢
      rw [neg a ha, ← add_assoc (sum (List.map v pre)),
        add_comm (sum (List.map v pre)) (0 - v a), add_assoc, zero, add_zero, add_zero_sub, sub_self]

private theorem cancel_bad {R : Type u} [Ring R] {b : PartitionBoundary n}
    (cancel : SignReversal b) (a : R) : sum ((badTerms b).map fun t => signed t.odd a) = 0 := by
  classical
  obtain ⟨f, twice, neg⟩ := cancel
  let flip (t : Term n) := if ht : t ∈ badTerms b then (f ⟨t, ht⟩).val else t
  have onBad (t : Term n) (ht : t ∈ badTerms b) : flip t = (f ⟨t, ht⟩).val := dif_pos ht
  have closed (t : Term n) (ht : t ∈ badTerms b) : flip t ∈ badTerms b := by
    rw [onBad t ht]
    exact (f ⟨t, ht⟩).property
  apply sum_cancel_pairs (badTerms b).length _ ((termsAt_nodup _ _ _).filter _) _ flip closed
  · intro t ht
    rw [onBad _ (closed t ht), show (⟨flip t, closed t ht⟩ : BadTerm b) = f ⟨t, ht⟩ from Subtype.ext (onBad t ht), twice]
  · intro t ht eq
    have same := congrArg Term.odd (onBad t ht)
    rw [eq, neg] at same
    change t.odd = !t.odd at same
    cases h : t.odd <;> simp [h] at same
  · intro t ht
    rw [onBad t ht]
    change signed (f ⟨t, ht⟩).val.odd a = 0 - signed t.odd a
    rw [neg, signed_toggle]
  · exact Nat.le_refl _

def addCopies {R : Type u} [Ring R] (a : R) : Nat → R
  | 0 => 0
  | k + 1 => a + addCopies a k

theorem signedFiber_sum {R : Type u} [Ring R] {b : PartitionBoundary n} (cancel : SignReversal b) (a : R) :
    sum ((termsAt b.lambda b.mu b.nu).map fun t => signed t.odd a) = addCopies a (survivorMultiplicity b) := by
  rw [sum_split _ (goodCheck b)]
  change sum ((goodTerms b).map fun t => signed t.odd a) + sum ((badTerms b).map fun t => signed t.odd a) = _
  rw [cancel_bad cancel, add_zero]
  have positive : (goodTerms b).map (fun t => signed t.odd a) = (goodTerms b).map (fun _ => a) := by
    apply List.map_congr_left
    intro t ht
    rw [(goodTerm_spec ht).1]
    rfl
  rw [positive, survivorMultiplicity]
  generalize goodTerms b = l
  induction l with
  | nil => rfl
  | cons t l ih => simp only [List.map_cons, sum_cons, ih, List.length_cons, addCopies]

theorem signedCoefficient_eq_survivors {b : PartitionBoundary n} (cancel : SignReversal b) :
    signedCoefficient b.lambda b.mu b.nu = (survivorMultiplicity b : Int) := by
  unfold signedCoefficient
  rw [signedFiber_sum cancel]
  generalize survivorMultiplicity b = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [addCopies, ih, Int.natCast_succ]
    exact Int.add_comm ..

/-- The signed Schur coefficient equals the number of intrinsic LR fillings,
given a sign reversal on the nonsurvivors of this fiber. -/
theorem signed_lr_rule {b : PartitionBoundary n} (cancel : SignReversal b) :
    ∃ k : Nat, HasCount (Tableau b) k ∧ signedCoefficient b.lambda b.mu b.nu = (k : Int) :=
  ⟨survivorMultiplicity b, intrinsic_count b, signedCoefficient_eq_survivors cancel⟩

def signedMultiplicity : HiveDichotomy.LR.LRCoefficient :=
  fun b => (signedCoefficient b.lambda b.mu b.nu).toNat

theorem tableau_counts_signed {b : PartitionBoundary n} (cancel : SignReversal b) :
    HasCount (Tableau b) (signedMultiplicity b) := by
  rw [signedMultiplicity, signedCoefficient_eq_survivors cancel, Int.toNat_ofNat]
  exact intrinsic_count b

theorem signed_hive_correspondence {b : PartitionBoundary n} {h : HiveRigidity.Height}
    (boundary : HasPartitionBoundary h b) (cancel : ∀ t : Nat, SignReversal (b.scale t)) :
    HiveDichotomy.LR.HiveLRLatticeCorrespondence h b (fun {_} b => Tableau b) signedMultiplicity :=
  correspondence_of_tableau_counts boundary (fun t => tableau_counts_signed (cancel t))

end GeneralLR
