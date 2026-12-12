import TypeAKostant
import LRProduct

namespace EhrhartCells.TypeA

open GeneralLR HiveFlowTransport Laurent PieriAlgebra PieriPartitions

variable {n : Nat}

abbrev variables (n : Nat) : Fin n → Polynomial n := fun i => monomial (basis i)

abbrev laurentAlternant (p : HiveFlowTransport.Partition n) : Polynomial n := partitionAlternant (variables n) p

/-- K103's integral Jacobi–Trudi Schur polynomial. -/
abbrev integralSchur (p : HiveFlowTransport.Partition n) : Polynomial n := JacobiTrudi.jacobiDet (variables n) p

/-- The dominant exponent p + ρ. -/
def dominantWeight (p : HiveFlowTransport.Partition n) : Weight n := fun i => (p.part i : Int) + staircase i

/-- The term of an alternant indexed by a K103 determinant order. -/
def orderedWeight (p : HiveFlowTransport.Partition n) (order : List (Fin n)) : Weight n :=
  fun i => dominantWeight p (order.getD i.val i)

@[simp] theorem exponent_cast (p : HiveFlowTransport.Partition n) (i : Fin n) :
    (exponent p i : Int) = dominantWeight p i := by
  have hi := i.isLt
  simp only [exponent, Int.natCast_add, dominantWeight, staircase]
  omega

theorem dominantWeight_strict_decreasing (p : HiveFlowTransport.Partition n) {i j : Fin n}
    (lt : i.val < j.val) : dominantWeight p j < dominantWeight p i := by
  have parts := p.decreasing i j (Nat.le_of_lt lt)
  simp only [dominantWeight, staircase]
  omega

private theorem getD_get {α : Type} (xs : List α) (j : Nat) (h : j < xs.length) (fallback : α) :
    xs.getD j fallback = xs[j] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

@[simp] theorem rows_getD (i : Fin n) : (rows n).getD i.val i = i := by
  have h : i.val < (rows n).length := by simp [rows]
  rw [getD_get _ _ h]
  simp [rows]

@[simp] theorem orderedWeight_rows (p : HiveFlowTransport.Partition n) : orderedWeight p (rows n) = dominantWeight p := by
  funext i
  simp only [orderedWeight, rows_getD]

private theorem exponents_map (p : HiveFlowTransport.Partition n) : exponents p = (rows n).map (exponent p) := by
  refine List.ext_getElem (by simp [rows]) ?_
  intro j _ _
  simp [rows]

private theorem monomial_product (rs : List (Fin n)) (nd : rs.Nodup) (k : Fin n → Nat) :
    product (rs.map fun i => power (variables n i) (k i)) =
      monomial (fun i => if i ∈ rs then (k i : Int) else 0) := by
  induction rs with
  | nil => exact monomial_zero.symm
  | cons i rs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, product_cons, ih tail, monomial_power, monomial_mul]
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simp [basis, fresh]
    · simp [basis, h]

private theorem ordered_product (p : HiveFlowTransport.Partition n) (order : List (Fin n)) (len : order.length = n) :
    product (List.zipWith (fun j i => power (variables n i) (exponent p j)) order (rows n)) =
      monomial (orderedWeight p order) := by
  have lenRows : (rows n).length = n := by simp [rows]
  have zip : List.zipWith (fun j i => power (variables n i) (exponent p j)) order (rows n) =
      (rows n).map (fun i => power (variables n i) (exponent p (order.getD i.val i))) := by
    apply List.ext_getElem
    · simp [len, lenRows]
    · intro k hk _
      have ko : k < order.length := List.lt_length_left_of_zipWith hk
      have kr : k < (rows n).length := List.lt_length_right_of_zipWith hk
      simp only [List.getElem_zipWith, List.getElem_map]
      have idx : ((rows n)[k]'kr).val = k := by simp [rows]
      rw [idx, getD_get _ _ ko]
  rw [zip, monomial_product _ (rows_nodup n)]
  congr 1
  funext i
  simp [mem_rows, orderedWeight]

/-- Expansion in the very same orders and parities that index K126's rays. -/
theorem laurentAlternant_orders (p : HiveFlowTransport.Partition n) :
    laurentAlternant p = sum ((determinantOrders n).map fun (order, odd) =>
      signed odd (monomial (orderedWeight p order))) := by
  unfold laurentAlternant partitionAlternant alternant
  rw [exponents_map, List.map_map]
  change det ((rows n).map fun j i => power (variables n i) (exponent p j)) (rows n) = _
  rw [JacobiDeterminant.det_transpose (fun i j => power (variables n i) (exponent p j)),
    det_signed_orders, show (rows n).length = n by simp [rows]]
  apply congrArg sum
  apply List.map_congr_left
  rintro ⟨order, odd⟩ mem
  have len : order.length = n := by
    simpa [rows] using (order_perm (show (order, odd) ∈ determinantOrders n from mem)).length_eq
  change signed odd (product (List.zipWith (fun j i => power (variables n i) (exponent p j))
    order (rows n))) = signed odd (monomial (orderedWeight p order))
  rw [ordered_product p order len]

private theorem exponent_injective (p : HiveFlowTransport.Partition n) {i j : Fin n}
    (h : exponent p i = exponent p j) : i = j := by
  apply Fin.ext
  have eqWeight : dominantWeight p i = dominantWeight p j := by rw [← exponent_cast, ← exponent_cast, h]
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · have := dominantWeight_strict_decreasing p lt
    omega
  · exact eq
  · have := dominantWeight_strict_decreasing p gt
    omega

private theorem orderedWeight_select {p q : HiveFlowTransport.Partition n} {order : List (Fin n)} {odd : Bool}
    (mem : (order, odd) ∈ determinantOrders n) (eq : orderedWeight p order = dominantWeight q) :
    p = q ∧ (order, odd) = (rows n, false) := by
  have perm := order_perm mem
  have len : order.length = n := by simpa [rows] using perm.length_eq
  have exps : order.map (exponent p) = exponents q := by
    apply List.ext_getElem
    · simp [len]
    · intro k hk₁ hk₂
      have ko : k < order.length := by simpa using hk₁
      let i : Fin n := ⟨k, by simpa using hk₂⟩
      have point := congrFun eq i
      simp only [orderedWeight, ← exponent_cast] at point
      rw [getD_get _ _ ko] at point
      simpa only [List.getElem_map, get_exponents] using (Int.ofNat_inj.mp point)
  have sorted : exponents p = exponents q := by
    have incidence := perm.map (exponent p)
    rw [← exponents_map p, exps] at incidence
    exact perm_eq_of_ordered (fun _ _ lt => Nat.not_lt_of_ge (Nat.le_of_lt lt))
      incidence.symm (exponents_descending p) (exponents_descending q)
  have partEq := exponents_injective sorted
  subst q
  have ordEq : order = rows n := by
    apply List.ext_getElem (by simp [len, rows])
    intro k hk₁ hk₂
    let i : Fin n := ⟨k, by simpa [rows] using hk₂⟩
    have point := congrFun eq i
    simp only [orderedWeight, ← exponent_cast] at point
    rw [getD_get _ _ hk₁] at point
    have hx : order[k] = i := exponent_injective p (Int.ofNat_inj.mp point)
    rw [hx]
    simp [i, rows]
  have sameParity : odd = false := by
    have mem' : (rows n, odd) ∈ determinantOrders n := by rw [← ordEq]; exact mem
    exact order_parity_unique (rows_nodup n) mem' (determinant_identity n)
  exact ⟨rfl, by rw [ordEq, sameParity]⟩

/-- A strictly decreasing target picks out the identity term of its own alternant. -/
theorem coefficient_dominant_alternant (p q : HiveFlowTransport.Partition n) :
    coefficient (laurentAlternant p) (dominantWeight q) = if exponents p = exponents q then 1 else 0 := by
  rw [laurentAlternant_orders, coefficient, apply_sum]
  have vals : ((determinantOrders n).map fun (order, odd) =>
      signed odd (monomial (orderedWeight p order)) delta (dominantWeight q)) =
      ((determinantOrders n).map fun s =>
        if (exponents p = exponents q ∧ (rows n, false) = s) then 1 else 0) := by
    apply List.map_congr_left
    rintro ⟨order, odd⟩ mem
    simp only [apply_signed]
    change signed odd (coefficient (monomial (orderedWeight p order)) (dominantWeight q)) = _
    rw [coefficient_monomial]
    by_cases eq : dominantWeight q = orderedWeight p order
    · obtain ⟨part, same⟩ := orderedWeight_select mem eq.symm
      have key : exponents p = exponents q ∧ (rows n, false) = (order, odd) :=
        ⟨congrArg exponents part, same.symm⟩
      have parity : odd = false := congrArg Prod.snd same
      rw [if_pos eq, if_pos key, parity]
      rfl
    · have off : ¬ (exponents p = exponents q ∧ (rows n, false) = (order, odd)) := by
        rintro ⟨h, same⟩
        have part := exponents_injective h
        subst q
        injection same with ord parity
        exact eq (by rw [← ord, orderedWeight_rows])
      simp only [if_neg eq, if_neg off]
      cases odd <;> simp [signed]
  rw [vals]
  by_cases eq : exponents p = exponents q
  · simp only [eq, true_and, if_true]
    rw [sum_single_key (determinantOrders_nodup n), if_pos (determinant_identity n)]
  · simp only [eq, false_and, if_false]
    induction determinantOrders n with
    | nil => rfl
    | cons s ss ih => simp only [List.map_cons, sum_cons, ih, zero_add]

private theorem sum_test (l : List α) (test : α → Bool) (f : α → Int) :
    sum (l.map fun a => if test a then f a else 0) = sum ((l.filter test).map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : test a <;> simp [List.filter_cons, h, ih]

/-- The Laurent coefficient of A₀ sλ sμ at ν+ρ is the integral K103 coefficient. -/
theorem coefficient_cleared_schur_product (b : PartitionBoundary n) :
    coefficient (laurentAlternant b.lambda * integralSchur b.mu) (dominantWeight b.nu) =
      (signedMultiplicity b : Int) := by
  unfold laurentAlternant integralSchur coefficient
  rw [signed_chain_expansion, apply_sum]
  have termsValues : ((terms b.lambda b.mu).map fun t =>
      signed t.odd (partitionAlternant (variables n) (endpoint b.lambda t.path)) delta (dominantWeight b.nu)) =
      ((terms b.lambda b.mu).map fun t =>
        if exponents (endpoint b.lambda t.path) == exponents b.nu then signed t.odd (1 : Int) else 0) := by
    apply List.map_congr_left
    intro t _
    rw [apply_signed]
    change signed t.odd (coefficient (laurentAlternant (endpoint b.lambda t.path)) (dominantWeight b.nu)) = _
    rw [coefficient_dominant_alternant]
    by_cases h : exponents (endpoint b.lambda t.path) = exponents b.nu
    · simp [h]
    · simp only [if_neg h, beq_iff_eq]
      cases t.odd <;> simp [signed]
  rw [termsValues, sum_test]
  exact (littlewood_richardson b).2

/-- Coefficient extraction in the product of the two K103 Schur polynomials. -/
theorem coefficient_schur_product (b : PartitionBoundary n) :
    coefficient (laurentAlternant (SchurPieri.empty n) * integralSchur b.lambda * integralSchur b.mu)
      (dominantWeight b.nu) = (signedMultiplicity b : Int) := by
  rw [← JacobiTrudi.jacobi_trudi]
  exact coefficient_cleared_schur_product b

end EhrhartCells.TypeA
