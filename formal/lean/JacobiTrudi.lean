import SchurPieri
import JacobiDeterminant
import JacobiSeries

namespace JacobiTrudi

open HiveFlowTransport PieriAlgebra PieriPartitions JacobiDeterminant JacobiSeries

variable {R : Type u} [Ring R]
variable {n : Nat}

private def degree (k : Fin n) : Nat := n - 1 - k.val

private theorem rows_ordered (n : Nat) :
    (rows n).Pairwise fun i j => i.val < j.val := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb lt
  simpa [rows] using lt

private theorem rows_distinct (n : Nat) : (rows n).Nodup :=
  (rows_ordered n).imp (fun lt eq => (Nat.ne_of_lt lt) (congrArg Fin.val eq))

private theorem rows_contains (i : Fin n) : i ∈ rows n :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

private theorem degrees_reverse (n : Nat) :
    (rows n).map degree = (List.range n).reverse := by
  refine List.ext_getElem (by simp [rows]) ?_
  intro i left right
  simp [rows, degree, List.getElem_reverse]

private theorem exponents_map (p : Partition n) : exponents p = (rows n).map (exponent p) := by
  refine List.ext_getElem (by simp [rows]) ?_
  intro i _ _
  simp [rows]

/-- Row (r), column (c) of the standard Jacobi–Trudi matrix. -/
def entry (x : Fin n → R) (p : Partition n) (r c : Fin n) : R :=
  completeInt x (rows n) ((p.part r : Int) - (r.val : Int) + (c.val : Int))

def jacobiDet (x : Fin n → R) (p : Partition n) : R :=
  det ((rows n).map fun c r => entry x p r c) (rows n)

/-- At row (i), coefficient of degree (n-1-k) of the product with factor (i) omitted. -/
def coefficientEntry (x : Fin n → R) (i k : Fin n) : R :=
  (omitted x (rows n) i).coeff (degree k)

def coefficientDet (x : Fin n → R) : R :=
  det ((rows n).map fun k i => coefficientEntry x i k) (rows n)

private theorem entry_exponent_diff (x : Fin n → R) (p : Partition n) (j k : Fin n) :
    entry x p j k = completeInt x (rows n) ((exponent p j : Int) - (degree k : Int)) := by
  unfold entry exponent degree
  congr 1
  have hj := j.isLt
  have hk := k.isLt
  omega

/-- The coefficient matrix times the transposed complete matrix is the alternant matrix. -/
theorem matrix_product_entry (x : Fin n → R) (p : Partition n) (i j : Fin n) :
    sum ((rows n).map fun k => coefficientEntry x i k * entry x p j k) =
      power (x i) (exponent p j) := by
  let f (k : Nat) := (omitted x (rows n) i).coeff k *
    completeInt x (rows n) ((exponent p j : Int) - k)
  simp only [entry_exponent_diff, coefficientEntry]
  change sum ((rows n).map (f ∘ degree)) = _
  rw [← List.map_map, degrees_reverse, List.map_reverse, sum_reverse]
  simpa only [rows, List.length_finRange] using
    omitted_convolution x (rows n) i (rows_contains i) (exponent p j)

theorem alternant_factorization (x : Fin n → R) (p : Partition n) :
    partitionAlternant x p = coefficientDet x * jacobiDet x p := by
  let cols := (rows n).map fun j k => entry x p j k
  have product := det_mul (fun k i => coefficientEntry x i k) cols (rows n) (rows n)
    (List.length_map ..) (rows_distinct n)
  have matrix : (cols.map fun b i =>
      sum ((rows n).map fun k => b k * coefficientEntry x i k)) =
      (exponents p).map (fun a i => power (x i) a) := by
    rw [exponents_map]
    simp only [cols, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro j _
    funext i
    simpa only [mul_comm (entry x p j _)] using matrix_product_entry x p i j
  rw [matrix] at product
  change partitionAlternant x p = coefficientDet x * jacobiDet x p
  have transpose : det cols (rows n) = jacobiDet x p :=
    det_transpose (fun k j => entry x p j k) (rows n) (rows n)
  rw [transpose] at product
  exact product

theorem empty_jacobiDet (x : Fin n → R) : jacobiDet x (SchurPieri.empty n) = 1 := by
  apply det_unit_upper
  · intro i _
    have eq : ((SchurPieri.empty n).part i : Int) - i.val + i.val = 0 := by
      simp only [SchurPieri.empty, Int.natCast_zero]
      omega
    rw [entry, eq, show (0 : Int) = ((0 : Nat) : Int) from rfl, completeInt_nat, complete_zero]
  · apply (rows_ordered n).imp
    intro i j lt
    apply completeInt_neg
    change ((SchurPieri.empty n).part j : Int) - j.val + i.val < 0
    simp only [SchurPieri.empty, Int.natCast_zero]
    omega

theorem coefficientDet_eq_base (x : Fin n → R) :
    coefficientDet x = partitionAlternant x (SchurPieri.empty n) := by
  rw [alternant_factorization, empty_jacobiDet, mul_one]

/-- Jacobi–Trudi over the K88 commutative ring, without imposing any unit hypothesis. -/
theorem jacobi_trudi (x : Fin n → R) (p : Partition n) :
    partitionAlternant x p = partitionAlternant x (SchurPieri.empty n) * jacobiDet x p := by
  rw [← coefficientDet_eq_base]
  exact alternant_factorization x p

/-- Jacobi–Trudi in the K88 normalization by an inverse of the base alternant. -/
theorem jacobi_trudi_schur (x : Fin n → R) (p : Partition n) (inverse : R)
    (unit : inverse * partitionAlternant x (SchurPieri.empty n) = 1) :
    SchurPieri.schur x inverse p = jacobiDet x p := by
  rw [SchurPieri.schur, jacobi_trudi, ← mul_assoc, unit, one_mul]

end JacobiTrudi

#print axioms JacobiTrudi.matrix_product_entry
#print axioms JacobiTrudi.alternant_factorization
#print axioms JacobiTrudi.empty_jacobiDet
#print axioms JacobiTrudi.coefficientDet_eq_base
#print axioms JacobiTrudi.jacobi_trudi
#print axioms JacobiTrudi.jacobi_trudi_schur
