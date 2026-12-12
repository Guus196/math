import LRInvolution

namespace GeneralLR

open HiveFlowTransport PieriAlgebra PieriPartitions
open HiveLocal.Primitive (total)

variable {n : Nat}

theorem sum_perm {R : Type u} [Ring R] {l l' : List α} (perm : l.Perm l') (f : α → R) :
    sum (l.map f) = sum (l'.map f) := by
  induction perm with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons, sum_cons, ih]
  | swap a c l => simp only [List.map_cons, sum_cons, ← PieriAlgebra.add_assoc, PieriAlgebra.add_comm (f a) (f c)]
  | trans _ _ h g => exact h.trans g

private theorem sum_zip_add {R : Type u} [Ring R] (f : α → R) (g : β → R)
    (l : List α) (m : List β) (len : l.length = m.length) :
    sum (List.zipWith (fun a c => f a + g c) l m) = sum (l.map f) + sum (m.map g) := by
  induction l generalizing m with
  | nil => cases m <;> simp_all
  | cons a l ih =>
    cases m with
    | nil => simp at len
    | cons c m =>
      simp only [List.zipWith_cons_cons, sum_cons, List.map_cons, ih m (by simpa using len), sum_reorder]

private theorem sum_indexed (f : Nat → Int) (m : Nat) : sum ((List.range m).map f) = total m f := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.map_append, sum_append, ih, total]; simp

private theorem sum_identity_weights (mu : Partition n) : sum (weights mu (rows n)) = mu.size := by
  rw [identity_weights, Partition.size, ← sum_indexed]
  apply congrArg sum
  refine List.ext_getElem (by simp) ?_
  intro i hi _
  have bound : i < n := by simpa using hi
  simp [Partition.atIndex, bound]

theorem sum_weights (mu : Partition n) {order : List (Fin n)} {odd : Bool}
    (mem : (order, odd) ∈ determinantOrders n) : sum (weights mu order) = mu.size := by
  have perm := order_perm mem
  let g (c : Fin n) : Int := c.val
  have rewriteOrder := sum_zip_add (shifted mu) g order (rows n) perm.length_eq
  have rewriteIdentity := sum_zip_add (shifted mu) g (rows n) (rows n) rfl
  change sum (weights mu order) = _ at rewriteOrder
  change sum (weights mu (rows n)) = _ at rewriteIdentity
  rw [rewriteOrder, sum_perm perm, ← rewriteIdentity, sum_identity_weights]

theorem chain_size {p : Partition n} {ds : List Int} {ps : Path n} (chain : IsChain p ds ps) :
    (endpoint p ps).size = p.size + sum ds := by
  induction ds generalizing p ps with
  | nil =>
    have eq := List.eq_nil_iff_length_eq_zero.mpr (chain_length chain)
    simp [eq]
  | cons d ds ih =>
    cases ps with
    | nil => exact False.elim chain
    | cons q qs =>
      rw [endpoint_cons, ih chain.2, chain.1.2.2, sum_cons]
      exact Int.add_assoc ..

theorem term_endpoint_size {p mu : Partition n} {t : Term n} (mem : t ∈ terms p mu) :
    (endpoint p t.path).size = p.size + mu.size := by
  obtain ⟨perm, chain⟩ := mem_terms.mp mem
  rw [chain_size chain, sum_weights mu perm]

private def unique [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ as then unique as else a :: unique as

private theorem mem_unique [DecidableEq α] (l : List α) (x : α) : x ∈ unique l ↔ x ∈ l := by
  induction l with
  | nil => simp [unique]
  | cons a l ih =>
    by_cases mem : a ∈ l
    · simp only [unique, if_pos mem, ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun eq => eq ▸ mem) id⟩
    · simp [unique, mem, ih]

private theorem unique_nodup [DecidableEq α] (l : List α) : (unique l).Nodup := by
  induction l with
  | nil => simp [unique]
  | cons a l ih =>
    by_cases h : a ∈ l
    · simp [unique, h, ih]
    · simp [unique, h, ih, mem_unique]

private local instance partitionDecEq : DecidableEq (Partition n) := fun p q =>
  if h : exponents p = exponents q then isTrue (exponents_injective h)
  else isFalse (fun eq => h (congrArg exponents eq))

def endpointSupport (p mu : Partition n) : List (Partition n) :=
  unique ((terms p mu).map (fun t => endpoint p t.path))

theorem endpointSupport_nodup (p mu : Partition n) : (endpointSupport p mu).Nodup := unique_nodup _

theorem mem_endpointSupport {p mu q : Partition n} : q ∈ endpointSupport p mu ↔
    ∃ t ∈ terms p mu, endpoint p t.path = q := by
  rw [endpointSupport, mem_unique, List.mem_map]

def productBoundary (p mu : Partition n) (q : {q // q ∈ endpointSupport p mu}) : PartitionBoundary n where
  lambda := p
  mu := mu
  nu := q.val
  balance := by
    obtain ⟨t, mem, eq⟩ := mem_endpointSupport.mp q.property
    exact eq ▸ term_endpoint_size mem

theorem sum_single_key {R : Type u} [Ring R] [DecidableEq β] {l : List β} (nd : l.Nodup)
    (a : R) (key : β) : sum (l.map fun q => if key = q then a else 0) = if key ∈ l then a else 0 := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    by_cases eq : key = q
    · subst q; simp [ih tail, fresh]
    · simp [eq, ih tail]

private theorem sum_group {R : Type u} [Ring R] [DecidableEq β] {support : List β}
    (nd : support.Nodup) (l : List α) (key : α → β) (test : α → β → Bool)
    (correct : ∀ a q, test a q = true ↔ key a = q) (complete : ∀ a ∈ l, key a ∈ support) (v : α → R) :
    sum (l.map v) = sum (support.map fun q => sum ((l.filter (fun a => test a q)).map v)) := by
  induction l with
  | nil =>
    change 0 = sum (support.map fun _ => (0 : R))
    clear nd complete correct
    induction support with
    | nil => rfl
    | cons q qs ih => simp [← ih]
  | cons a l ih =>
    have h := ih (fun x mem => complete x (List.mem_cons_of_mem _ mem))
    have one : sum (support.map fun q => if key a = q then v a else 0) = v a := by
      rw [sum_single_key nd, if_pos (complete a (by simp))]
    have per (q : β) : sum (((a :: l).filter (fun a => test a q)).map v) =
        (if key a = q then v a else 0) + sum ((l.filter (fun a => test a q)).map v) := by
      by_cases good : test a q = true
      · simp [List.filter_cons, good, (correct a q).mp good]
      · have falseTest : test a q = false := by cases h : test a q <;> simp_all
        have diff : key a ≠ q := fun eq => good ((correct a q).mpr eq)
        simp [List.filter_cons, falseTest, diff]
    simp only [List.map_cons, sum_cons, per, sum_add_map, one, ← h]

theorem signed_sum_lr {R : Type u} [Ring R] (p mu : Partition n) (f : Partition n → R) :
    sum ((terms p mu).map fun t => signed t.odd (f (endpoint p t.path))) =
      sum ((endpointSupport p mu).attach.map fun q => addCopies (f q.val) (signedMultiplicity (productBoundary p mu q))) := by
  rw [sum_group (endpointSupport_nodup p mu) (terms p mu) (fun t => endpoint p t.path)
    (fun t q => exponents (endpoint p t.path) == exponents q)
    (fun t q => beq_iff_eq.trans ⟨exponents_injective, congrArg exponents⟩)
    (fun t ht => mem_endpointSupport.mpr ⟨t, ht, rfl⟩)]
  let per (q : Partition n) := sum ((termsAt p mu q).map fun t => signed t.odd (f (endpoint p t.path)))
  change sum ((endpointSupport p mu).map per) = _
  rw [← List.attach_map_val (f := per) (l := endpointSupport p mu)]
  apply congrArg sum
  apply List.map_congr_left
  intro q _
  have same : ((termsAt p mu q.val).map fun t => signed t.odd (f (endpoint p t.path))) =
      ((termsAt p mu q.val).map fun t => signed t.odd (f q.val)) := by
    apply List.map_congr_left
    intro t ht
    rw [(mem_termsAt.mp ht).2]
  have cancel := signReversal (productBoundary p mu q)
  have counts := signedCoefficient_eq_survivors cancel
  change per q.val = _
  dsimp only [per]
  rw [same]
  change sum ((termsAt (productBoundary p mu q).lambda (productBoundary p mu q).mu
    (productBoundary p mu q).nu).map fun t => signed t.odd (f q.val)) = _
  rw [signedFiber_sum cancel, signedMultiplicity, counts, Int.toNat_ofNat]

/-- Full Schur product on the distinct endpoint support, with intrinsic LR counts. -/
theorem schur_lr_product {R : Type u} [Ring R] (x : Fin n → R) (inverse : R)
    (unit : inverse * partitionAlternant x (SchurPieri.empty n) = 1) (p mu : Partition n) :
    SchurPieri.schur x inverse p * SchurPieri.schur x inverse mu =
      sum ((endpointSupport p mu).attach.map fun q =>
        addCopies (SchurPieri.schur x inverse q.val) (signedMultiplicity (productBoundary p mu q))) := by
  rw [schur_signed_chain_expansion x p mu inverse unit, signed_sum_lr]

/-- The same expansion after multiplying the Schur product by the base alternant. -/
theorem alternant_lr_product {R : Type u} [Ring R] (x : Fin n → R) (p mu : Partition n) :
    partitionAlternant x p * JacobiTrudi.jacobiDet x mu =
      sum ((endpointSupport p mu).attach.map fun q =>
        addCopies (partitionAlternant x q.val) (signedMultiplicity (productBoundary p mu q))) := by
  rw [signed_chain_expansion, signed_sum_lr]

theorem coefficient_zero_off_support {p mu q : Partition n} (absent : q ∉ endpointSupport p mu) :
    signedCoefficient p mu q = 0 := by
  have nil : termsAt p mu q = [] := by
    cases eq : termsAt p mu q with
    | nil => rfl
    | cons t ts =>
      have mem : t ∈ termsAt p mu q := by simp [eq]
      exact False.elim (absent (mem_endpointSupport.mpr ⟨t, mem_termsAt.mp mem⟩))
  simp [signedCoefficient, nil]

end GeneralLR
