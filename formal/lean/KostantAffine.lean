import KostantForest
import TypeAChambers

namespace EhrhartCells.TypeA.Kostant

def constantForm (z : Int) : Hyperplane n := ⟨zero, z⟩

def addForm (a b : Hyperplane n) : Hyperplane n :=
  ⟨add a.normal b.normal, a.offset + b.offset⟩

def scaleForm (q : Int) (a : Hyperplane n) : Hyperplane n :=
  ⟨scale q a.normal, q * a.offset⟩

def sumForms : List (Hyperplane n) → Hyperplane n
  | [] => constantForm 0
  | a :: as => addForm a (sumForms as)

theorem form_value (a : Hyperplane n) (v : Lattice n) :
    a.value v = weightedSum a.normal v + a.offset := rfl

theorem weightedSum_comm (u v : Lattice n) : weightedSum u v = weightedSum v u := by
  unfold weightedSum
  congr 1
  apply List.map_congr_left
  exact fun i _ => Int.mul_comm _ _

theorem constantForm_value (z : Int) (v : Lattice n) : (constantForm z).value v = z := by
  rw [form_value]
  change weightedSum zero v + z = z
  rw [weightedSum_comm, weightedSum_zero, Int.zero_add]

theorem addForm_value (a b : Hyperplane n) (v : Lattice n) :
    (addForm a b).value v = a.value v + b.value v := by
  rw [form_value, form_value a, form_value b]
  change weightedSum (add a.normal b.normal) v + (a.offset + b.offset) =
    weightedSum a.normal v + a.offset + (weightedSum b.normal v + b.offset)
  rw [weightedSum_comm _ v, weightedSum_add, weightedSum_comm v a.normal,
    weightedSum_comm v b.normal]
  omega

theorem scaleForm_value (q : Int) (a : Hyperplane n) (v : Lattice n) :
    (scaleForm q a).value v = q * a.value v := by
  rw [form_value, form_value a]
  change weightedSum (scale q a.normal) v + q * a.offset = _
  rw [weightedSum_comm _ v, weightedSum_scale, weightedSum_comm v a.normal, Int.mul_add]

theorem sumForms_value (as : List (Hyperplane n)) (v : Lattice n) :
    (sumForms as).value v = (as.map (fun a => a.value v)).sum := by
  induction as with
  | nil => exact constantForm_value 0 v
  | cons a as ih => simp [sumForms, addForm_value, ih]

abbrev Coordinates (n : Nat) := Fin n → Hyperplane n

def coordinatesAt (coords : Coordinates n) (v : Lattice n) : Lattice n :=
  fun i => (coords i).value v

def shiftedCoordinates (shift : Lattice n) : Coordinates n :=
  fun i => ⟨coordinateNormal i, -shift i⟩

theorem shiftedCoordinates_at (shift v : Lattice n) :
    coordinatesAt (shiftedCoordinates shift) v = sub v shift := by
  funext i
  simp only [coordinatesAt, form_value, shiftedCoordinates, weightedSum_coordinate, sub]
  omega

def flowForm (b : CutBlock n) (coords : Coordinates n) : Hyperplane n :=
  sumForms ((List.finRange n).map (fun i => scaleForm (b.normal i) (coords i)))

def remainderForms (b : CutBlock n) (coords : Coordinates n) : Coordinates n :=
  fun i => addForm (coords i) (scaleForm (-b.edge.vector i) (flowForm b coords))

theorem flowForm_value (b : CutBlock n) (coords : Coordinates n) (v : Lattice n) :
    (flowForm b coords).value v = b.flow (coordinatesAt coords v) := by
  simp only [flowForm, sumForms_value, List.map_map, Function.comp_apply, scaleForm_value]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact scaleForm_value (b.normal i) (coords i) v

theorem remainderForms_at (b : CutBlock n) (coords : Coordinates n) (v : Lattice n) :
    coordinatesAt (remainderForms b coords) v = b.remainder (coordinatesAt coords v) := by
  funext i
  simp only [coordinatesAt, remainderForms, addForm_value, scaleForm_value, flowForm_value,
    CutBlock.remainder, sub, scale, Int.neg_mul]
  rw [Int.mul_comm (b.edge.vector i)]
  exact Int.sub_eq_add_neg.symm

structure WallTest (n : Nat) where
  wall : Hyperplane n
  requireZero : Bool

def WallTest.holds (t : WallTest n) (v : Lattice n) : Prop :=
  if t.requireZero then t.wall.value v = 0 else 0 ≤ t.wall.value v

theorem WallTest.holds_congr_sign (t : WallTest n) (u v : Lattice n)
    (h : (t.wall.value u).sign = (t.wall.value v).sign) : t.holds u ↔ t.holds v := by
  unfold WallTest.holds
  split
  · rw [← Int.sign_eq_zero_iff_zero, h, Int.sign_eq_zero_iff_zero]
  · rw [← Int.sign_nonneg_iff, h, Int.sign_nonneg_iff]

def forestTests : List (CutBlock n) → Coordinates n → List (WallTest n)
  | [], coords => (List.finRange n).map (fun i => ⟨coords i, true⟩)
  | b :: bs, coords => ⟨flowForm b coords, false⟩ :: forestTests bs (remainderForms b coords)

theorem forestTests_spec (blocks : List (CutBlock n)) (coords : Coordinates n) (v : Lattice n) :
    (∀ t ∈ forestTests blocks coords, t.holds v) ↔ forestAdmissible blocks (coordinatesAt coords v) := by
  induction blocks generalizing coords with
  | nil =>
    constructor
    · intro h i
      exact h ⟨coords i, true⟩ (List.mem_map_of_mem (mem_vertices i))
    · intro h t ht
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      exact h i
  | cons b bs ih =>
    change (∀ t ∈ (⟨flowForm b coords, false⟩ : WallTest n) :: forestTests bs (remainderForms b coords),
      t.holds v) ↔ 0 ≤ b.flow (coordinatesAt coords v) ∧ forestAdmissible bs (b.remainder (coordinatesAt coords v))
    simp only [List.forall_mem_cons, WallTest.holds, Bool.false_eq_true, if_false, flowForm_value]
    have h := ih (remainderForms b coords)
    rw [remainderForms_at] at h
    change (_ ∧ _) ↔ (_ ∧ _)
    exact and_congr Iff.rfl h

abbrev Polynomial (n : Nat) := List (Monomial n)

private def termValue (v : Lattice n) (t : Monomial n) : Int :=
  t.1 * PieriAlgebra.product (t.2.map v)

def polyConstant (q : Int) : Polynomial n := [(q, [])]

def polyScale (q : Int) (p : Polynomial n) : Polynomial n :=
  p.map (fun t => (q * t.1, t.2))

def multiplyMonomial (t : Monomial n) (p : Polynomial n) : Polynomial n :=
  p.map (fun u => (t.1 * u.1, t.2 ++ u.2))

def polyMultiply (p q : Polynomial n) : Polynomial n :=
  p.flatMap (fun t => multiplyMonomial t q)

theorem polyConstant_value (q : Int) (v : Lattice n) : polynomialValue (polyConstant q) v = q := by
  change q * 1 + 0 = q
  simp

theorem polyAppend_value (p q : Polynomial n) (v : Lattice n) :
    polynomialValue (p ++ q) v = polynomialValue p v + polynomialValue q v := by
  change ((p ++ q).map (termValue v)).sum = (p.map (termValue v)).sum + (q.map (termValue v)).sum
  rw [List.map_append, sum_append]

theorem polyScale_value (q : Int) (p : Polynomial n) (v : Lattice n) :
    polynomialValue (polyScale q p) v = q * polynomialValue p v := by
  change ((p.map _).map (termValue v)).sum = q * (p.map (termValue v)).sum
  rw [List.map_map, ← sum_map_mul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  exact Int.mul_assoc _ _ _

private theorem product_append (xs ys : List Int) :
    PieriAlgebra.product (xs ++ ys) = PieriAlgebra.product xs * PieriAlgebra.product ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [PieriAlgebra.product_cons, ih, Int.mul_assoc]

private theorem multiplyMonomial_value (t : Monomial n) (p : Polynomial n) (v : Lattice n) :
    polynomialValue (multiplyMonomial t p) v = termValue v t * polynomialValue p v := by
  change ((p.map _).map (termValue v)).sum = termValue v t * (p.map (termValue v)).sum
  rw [List.map_map, ← sum_map_mul]
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply, termValue, List.map_append, product_append]
  ac_rfl

theorem polyMultiply_value (p q : Polynomial n) (v : Lattice n) :
    polynomialValue (polyMultiply p q) v = polynomialValue p v * polynomialValue q v := by
  induction p with
  | nil => exact (Int.zero_mul _).symm
  | cons t ts ih =>
    change polynomialValue (multiplyMonomial t q ++ polyMultiply ts q) v =
      (termValue v t + polynomialValue ts v) * polynomialValue q v
    rw [polyAppend_value, multiplyMonomial_value, ih, Int.add_mul]

def formPolynomial (a : Hyperplane n) : Polynomial n :=
  (a.offset, []) :: (List.finRange n).map (fun i => (a.normal i, [i]))

theorem formPolynomial_value (a : Hyperplane n) (v : Lattice n) :
    polynomialValue (formPolynomial a) v = a.value v := by
  rw [form_value]
  change a.offset * 1 + (((List.finRange n).map (fun i => (a.normal i, [i]))).map (termValue v)).sum =
    weightedSum a.normal v + a.offset
  rw [Int.mul_one, Int.add_comm a.offset, List.map_map]
  apply congrArg (fun y : Int => y + a.offset)
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp [termValue, PieriAlgebra.product_cons]

def risingPolynomial : Nat → Hyperplane n → Polynomial n
  | 0, _ => polyConstant 1
  | k + 1, a => polyMultiply (formPolynomial (addForm a (constantForm (k + 1 : Nat))))
      (risingPolynomial k a)

theorem risingPolynomial_value (k : Nat) (a : Hyperplane n) (v : Lattice n) :
    polynomialValue (risingPolynomial k a) v = rising k (a.value v) := by
  induction k with
  | zero => exact polyConstant_value 1 v
  | succ k ih =>
    simp only [risingPolynomial, polyMultiply_value, formPolynomial_value, addForm_value,
      constantForm_value, ih, rising]

def forestPolynomial : List (CutBlock n) → Coordinates n → Polynomial n
  | [], _ => polyConstant 1
  | b :: bs, coords => polyMultiply (risingPolynomial b.degree (flowForm b coords))
      (forestPolynomial bs (remainderForms b coords))

theorem forestPolynomial_value (blocks : List (CutBlock n)) (coords : Coordinates n) (v : Lattice n) :
    polynomialValue (forestPolynomial blocks coords) v = forestNumerator blocks (coordinatesAt coords v) := by
  induction blocks generalizing coords with
  | nil => exact polyConstant_value 1 v
  | cons b bs ih =>
    simp only [forestPolynomial, polyMultiply_value, risingPolynomial_value, flowForm_value,
      ih, remainderForms_at, forestNumerator]

end EhrhartCells.TypeA.Kostant
