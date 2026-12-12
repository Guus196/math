import KostantWeakCompositions

/-!
# Monomial coefficients of rising factorials

`risingCoeffs k` lists the monomial coefficients, lowest degree first, of the
rising factorial `(t + 1)(t + 2)⋯(t + k)`. They are natural numbers by
construction (multiplication by `t + j` with `j ≥ 0` never subtracts), so their
signs are part of the type. The list has length `k + 1` and top coefficient `1`,
so the degree is exactly `k`.

`Kostant.rising`, `Kostant.factorial` and `Kostant.weakCount` are the all-rank
definitions; `KostantWeakCompositions.factorial_weakCount` says
`k! · weakCount k q = rising k q`. This module only expands `rising` in the
monomial basis and restates that identity over the natural numbers.
-/

namespace LeanSigns

open EhrhartCells.TypeA.Kostant (rising factorial weakCount factorial_weakCount)

/-- `evalNat [c₀, c₁, …, c_d] t = c₀ + c₁ t + ⋯ + c_d t^d` (Horner form). -/
def evalNat : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, t => c + t * evalNat cs t

/-- Coefficientwise sum of two coefficient lists. -/
def addList : List Nat → List Nat → List Nat
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: addList p q

/-- Multiplication by `t + j`, coefficientwise: `t·Q + j·Q`. -/
def mulLin (j : Nat) (q : List Nat) : List Nat :=
  addList (0 :: q) (q.map (j * ·))

/-- Monomial coefficients of `(t + 1)(t + 2)⋯(t + k)`, lowest degree first. -/
def risingCoeffs : Nat → List Nat
  | 0 => [1]
  | k + 1 => mulLin (k + 1) (risingCoeffs k)

/-- The factorial, over the natural numbers. -/
def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

theorem evalNat_addList (t : Nat) : ∀ p q : List Nat,
    evalNat (addList p q) t = evalNat p t + evalNat q t
  | [], q => by simp [addList, evalNat]
  | a :: p, [] => by simp [addList, evalNat]
  | a :: p, b :: q => by
    simp only [addList, evalNat, evalNat_addList t p q, Nat.mul_add]
    omega

theorem evalNat_map_mul (t j : Nat) : ∀ q : List Nat,
    evalNat (q.map (j * ·)) t = j * evalNat q t
  | [] => by simp [evalNat]
  | c :: q => by
    simp only [List.map_cons, evalNat, evalNat_map_mul t j q]
    rw [Nat.mul_add, Nat.mul_left_comm t j]

theorem evalNat_mulLin (t j : Nat) (q : List Nat) :
    evalNat (mulLin j q) t = (t + j) * evalNat q t := by
  simp only [mulLin, evalNat_addList, evalNat, evalNat_map_mul, Nat.add_mul]
  omega

/-- The rising factorial over the natural numbers. -/
def risingNat : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, t => (t + (k + 1)) * risingNat k t

theorem evalNat_risingCoeffs (k t : Nat) : evalNat (risingCoeffs k) t = risingNat k t := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [risingCoeffs, evalNat_mulLin, ih, risingNat]

theorem risingNat_cast (k t : Nat) : ((risingNat k t : Nat) : Int) = rising k (t : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [risingNat, rising]
    rw [← ih]
    push_cast
    try rfl

theorem fact_cast (k : Nat) : ((fact k : Nat) : Int) = factorial k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [fact, factorial]
    rw [← ih]
    push_cast
    try rfl

/-- `k! · weakCount k t` is the rising factorial, written in the monomial basis
with natural-number coefficients. -/
theorem fact_mul_weakCount (k t : Nat) :
    fact k * weakCount k t = evalNat (risingCoeffs k) t := by
  have h : ((fact k * weakCount k t : Nat) : Int) = ((risingNat k t : Nat) : Int) := by
    rw [Int.natCast_mul, fact_cast, factorial_weakCount, risingNat_cast]
  rw [evalNat_risingCoeffs]
  exact Int.ofNat.inj h

/-! ## Length and top coefficient: the degree is exactly `k` -/

theorem length_addList : ∀ p q : List Nat, q.length ≤ p.length → (addList p q).length = p.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], _ => rfl
  | a :: p, b :: q, h => by
    simp only [addList, List.length_cons]
    rw [length_addList p q (by simp at h; omega)]

theorem getD_addList : ∀ (p q : List Nat) (i : Nat),
    (addList p q).getD i 0 = p.getD i 0 + q.getD i 0
  | [], q, i => by simp [addList]
  | a :: p, [], i => by simp [addList]
  | a :: p, b :: q, 0 => by simp [addList]
  | a :: p, b :: q, i + 1 => by
    simp only [addList, List.getD_cons_succ]
    exact getD_addList p q i

theorem getD_map_mul (j : Nat) : ∀ (q : List Nat) (i : Nat),
    (q.map (j * ·)).getD i 0 = j * q.getD i 0
  | [], i => by simp
  | c :: q, 0 => by simp
  | c :: q, i + 1 => by
    simp only [List.map_cons, List.getD_cons_succ]
    exact getD_map_mul j q i

theorem getD_of_length_le {q : List Nat} {i : Nat} (h : q.length ≤ i) : q.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

theorem length_risingCoeffs (k : Nat) : (risingCoeffs k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [risingCoeffs, mulLin, length_addList (0 :: risingCoeffs k)
      ((risingCoeffs k).map ((k + 1) * ·)) (by simp), List.length_cons, ih]

theorem top_risingCoeffs (k : Nat) : (risingCoeffs k).getD k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [risingCoeffs, mulLin, getD_addList, getD_map_mul, List.getD_cons_succ, ih,
      getD_of_length_le (Nat.le_of_eq (length_risingCoeffs k)), Nat.mul_zero, Nat.add_zero]

#print axioms evalNat_mulLin
#print axioms fact_mul_weakCount
#print axioms length_risingCoeffs
#print axioms top_risingCoeffs

end LeanSigns
