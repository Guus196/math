import LRCounting
import CrystalAlgorithm
import ShiftedOrders

namespace GeneralLR

open HiveFlowTransport HiveLRCells PieriPartitions HiveEhrhart

variable {n : Nat} {b : PartitionBoundary n}

private theorem badAt (t : BadTerm b) : t.val ∈ termsAt b.lambda b.mu b.nu :=
  (List.mem_filter.mp t.property).1

private theorem badEndpoint (t : BadTerm b) : endpoint b.lambda t.val.path = b.nu :=
  (mem_termsAt.mp (badAt t)).2

private theorem badOrder (t : BadTerm b) : (t.val.order, t.val.odd) ∈ determinantOrders n :=
  (mem_terms.mp (mem_termsAt.mp (badAt t)).1).1

private theorem badChain (t : BadTerm b) : IsChain b.lambda (weights b.mu t.val.order) t.val.path :=
  (mem_terms.mp (mem_termsAt.mp (badAt t)).1).2

private theorem badLength (t : BadTerm b) : t.val.path.length = n :=
  (chain_length (badChain t)).trans (weights_length (badOrder t))

def badFill (t : BadTerm b) : SemiTableau b :=
  ⟨chainFill b t.val.path, chainFill_semistandard (badChain t) (badEndpoint t) (badLength t)⟩

private theorem badFill_path (t : BadTerm b) : cellPath (badFill t).property = t.val.path :=
  chainFill_path (badChain t) (badEndpoint t) (badLength t)

theorem badFill_not_ballot (t : BadTerm b) : ¬IntrinsicLR.Ballot (word (badFill t).val) := by
  intro ballot
  have identity := ballot_order_identity (badOrder t) (badChain t) (badEndpoint t) ballot
  have good := (goodCheck_iff (badAt t)).mpr ⟨identity, ballot⟩
  have bad := (List.mem_filter.mp t.property).2
  simp [good] at bad

/-- The reflected filling and adjacent transposition specify the mate of a bad term. -/
def ReflectsTerm (t u : BadTerm b) : Prop :=
  ∃ i k, FirstBad (word (badFill t).val) i k ∧ CrystalReflect k (badFill t) (badFill u) ∧
    u.val.order = swapAt k t.val.order ∧ u.val.odd = !t.val.odd

private def computeMate (t : BadTerm b) : {u : BadTerm b // ReflectsTerm t u} := by
  let w := word (badFill t).val
  let i := firstBadIndex n w
  let k := firstBadPair n w
  have bad : FirstBad w i k := firstBad_computed (badFill t) (badFill_not_ballot t)
  have fit : k + 1 < n := by have := bad.fit; omega
  let U := reflectFilling (badFill t) i k bad
  have reflect : CrystalReflect k (badFill t) U := reflectFilling_spec (badFill t) i k bad
  have newBad := (crystalReflect_preserves reflect bad).not_ballot
  let o := swapAt k t.val.order
  let ps := cellPath U.property
  let u : Term n := ⟨o, !t.val.odd, ps⟩
  have ord : (o, !t.val.odd) ∈ determinantOrders n := determinant_swapAt k fit (badOrder t)
  have oldLen : t.val.order.length = n := by simpa [rows] using (order_perm (badOrder t)).length_eq
  have oldWLen := length_weights_of_length b.mu oldLen
  have newWLen := weights_length (mu := b.mu) ord
  have oldCount (s : Nat) (hs : s < n) :
      ((word (badFill t).val).count (s + 1) : Int) = (weights b.mu t.val.order)[s]'(by omega) :=
    chainFill_counts (badChain t) (badEndpoint t) (badLength t) s (by omega)
  have endEq : endHeight (badFill t).val k =
      (weights b.mu t.val.order)[k]'(by omega) - (weights b.mu t.val.order)[k + 1]'(by omega) := by
    unfold endHeight ballotHeight
    rw [oldCount k (by omega)]
    exact congrArg (fun z : Int => (weights b.mu t.val.order)[k]'(by omega) - z) (oldCount (k + 1) fit)
  have chain : IsChain b.lambda (weights b.mu o) ps := by
    apply cellPath_chain U.property _ newWLen
    intro s hs
    rw [crystalReflect_count reflect, endEq, oldCount s (by omega)]
    exact (weights_swapAt b.mu oldLen k fit s (by omega)).symm
  have atEnd : u ∈ termsAt b.lambda b.mu b.nu :=
    mem_termsAt.mpr ⟨mem_terms.mpr ⟨ord, chain⟩, cellPath_endpoint U.property⟩
  have fillEq : chainFill b u.path = U.val := cellPath_fill U.property
  have mem : u ∈ badTerms b := by
    apply List.mem_filter.mpr
    refine ⟨atEnd, ?_⟩
    cases check : goodCheck b u with
    | false => rfl
    | true =>
      have ballot := ((goodCheck_iff atEnd).mp check).2
      rw [fillEq] at ballot
      exact False.elim (newBad ballot)
  let mate : BadTerm b := ⟨u, mem⟩
  have fillMate : badFill mate = U := Subtype.ext fillEq
  exact ⟨mate, ⟨i, k, bad, fillMate ▸ reflect, rfl, rfl⟩⟩

theorem reflectsTerm_functional {t u v : BadTerm b} (r : ReflectsTerm t u) (s : ReflectsTerm t v) : u = v := by
  obtain ⟨i, k, bad, r, o, odd⟩ := r
  obtain ⟨j, l, bad', s, o', odd'⟩ := s
  obtain ⟨rfl, rfl⟩ := bad.unique bad'
  have sameFill := crystalReflect_functional r s
  have samePath := congrArg (fun F : SemiTableau b => cellPath F.property) sameFill
  change cellPath (badFill u).property = cellPath (badFill v).property at samePath
  rw [badFill_path, badFill_path] at samePath
  apply Subtype.ext
  have sameOrder := o.trans o'.symm
  have sameOdd := odd.trans odd'.symm
  have ext {a c : Term n} (o : a.order = c.order) (s : a.odd = c.odd) (p : a.path = c.path) : a = c := by
    cases a
    cases c
    simp only [Term.mk.injEq]
    exact ⟨o, s, p⟩
  exact ext sameOrder sameOdd samePath

theorem reflectsTerm_symmetric {t u : BadTerm b} (h : ReflectsTerm t u) : ReflectsTerm u t := by
  obtain ⟨i, k, bad, reflect, order, odd⟩ := h
  refine ⟨i, k, crystalReflect_preserves reflect bad, crystalReflect_inverse reflect, ?_, ?_⟩
  · rw [order, swapAt_twice]
  · rw [odd, Bool.not_not]

/-- The unique mate obtained by the first-bad-prefix crystal reflection. -/
def badFlip (t : BadTerm b) : BadTerm b := (computeMate t).val

theorem badFlip_spec (t : BadTerm b) : ReflectsTerm t (badFlip t) := (computeMate t).property

theorem badFlip_involutive (t : BadTerm b) : badFlip (badFlip t) = t :=
  reflectsTerm_functional (badFlip_spec (badFlip t)) (reflectsTerm_symmetric (badFlip_spec t))

theorem badFlip_sign (t : BadTerm b) : (badFlip t).val.odd = !t.val.odd := by
  obtain ⟨_, _, _, _, _, sign⟩ := badFlip_spec t
  exact sign

theorem signReversal (b : PartitionBoundary n) : SignReversal b :=
  ⟨badFlip, badFlip_involutive, badFlip_sign⟩

/-- The coefficient of the outer partition is the cardinality of its intrinsic LR tableaux. -/
theorem littlewood_richardson (b : PartitionBoundary n) :
    HasCount (Tableau b) (signedMultiplicity b) ∧
      signedCoefficient b.lambda b.mu b.nu = (signedMultiplicity b : Int) := by
  have h := signReversal b
  exact ⟨tableau_counts_signed h, by rw [signedMultiplicity, signedCoefficient_eq_survivors h, Int.toNat_ofNat]⟩

/-- K73's correspondence now takes the signed Schur coefficient at every stretching factor. -/
theorem littlewood_richardson_hives {h : HiveRigidity.Height} (boundary : HasPartitionBoundary h b) :
    HiveDichotomy.LR.HiveLRLatticeCorrespondence h b (fun {_} b => Tableau b) signedMultiplicity :=
  signed_hive_correspondence boundary (fun t => signReversal (b.scale t))

end GeneralLR
