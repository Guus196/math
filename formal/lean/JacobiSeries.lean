import PieriAlternants

namespace JacobiSeries

open PieriAlgebra

variable {R : Type u} [Ring R]
variable {ι : Type v}

/-- Complete homogeneous coefficients extended by zero to all negative degrees. -/
def completeInt (x : ι → R) (xs : List ι) (d : Int) : R :=
  if 0 ≤ d then complete x xs d.toNat else 0

@[simp] theorem completeInt_nat (x : ι → R) (xs : List ι) (d : Nat) :
    completeInt x xs (d : Int) = complete x xs d := by
  simp [completeInt]

theorem completeInt_neg (x : ι → R) (xs : List ι) {d : Int} (neg : d < 0) :
    completeInt x xs d = 0 := if_neg (by omega)

theorem complete_zero (x : ι → R) (xs : List ι) : complete x xs 0 = 1 := by
  induction xs with
  | nil => simp [complete, Series.one_eq]
  | cons i xs ih =>
    change (Series.geom (x i) * product (xs.map fun j => Series.geom (x j))).coeff 0 = 1
    rw [Series.coeff_mul, Series.cauchy]
    change (1 : R) * complete x xs 0 = 1
    rw [one_mul, ih]

theorem completeInt_diff (x : ι → R) (xs : List ι) (a k : Nat) :
    completeInt x xs ((a : Int) - k) =
      if k ≤ a then complete x xs (a - k) else 0 := by
  by_cases le : k ≤ a
  · rw [if_pos le, ← Int.ofNat_sub le, completeInt_nat]
  · rw [if_neg le, completeInt_neg]
    omega

private theorem cauchy_range (a b : Nat → R) (d : Nat) :
    Series.cauchy a b d = sum ((List.range (d + 1)).map fun k => a k * b (d - k)) := by
  induction d generalizing a with
  | zero => simp [Series.cauchy, List.range_succ]
  | succ d ih =>
    rw [List.range_succ_eq_map, List.map_cons, sum_cons, List.map_map, Series.cauchy]
    rw [ih]
    simp only [Nat.sub_zero, Function.comp_def, Nat.succ_sub_succ_eq_sub]
    rfl

private theorem sum_range_trunc (f : Nat → R) (m n : Nat) (bound : m ≤ n)
    (zero : ∀ i, m ≤ i → i < n → f i = 0) :
    sum ((List.range n).map f) = sum ((List.range m).map f) := by
  induction n with
  | zero =>
    have eq : m = 0 := by omega
    rw [eq]
  | succ n ih =>
    by_cases eq : m = n + 1
    · rw [eq]
    · rw [List.range_succ, List.map_append, sum_append, List.map_cons, List.map_nil,
        sum_cons, sum_nil, zero n (by omega) (by omega), zero_add, add_zero]
      exact ih (by omega) (fun i l h => zero i l (by omega))

theorem sum_reverse (l : List R) : sum l.reverse = sum l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.reverse_cons, sum_append, ih, add_comm]

/-- The factor indexed by `i` is removed once from the ordered list. -/
def omitted [BEq ι] (x : ι → R) (xs : List ι) (i : ι) : Series R :=
  product ((xs.erase i).map fun j => Series.linear (x j))

private theorem product_erase_factor [BEq ι] [LawfulBEq ι] (f : ι → R) (xs : List ι)
    (i : ι) (mem : i ∈ xs) :
    product (xs.map f) = f i * product ((xs.erase i).map f) := by
  induction xs with
  | nil => simp at mem
  | cons j js ih =>
    by_cases eq : j = i
    · subst j
      simp
    · have htail : i ∈ js := by simpa [Ne.symm eq] using mem
      rw [List.erase_cons_tail (by simpa using eq)]
      simp only [List.map_cons, product_cons, ih htail, mul_left_comm (f j) (f i)]

private theorem cancel_factors (x : ι → R) (xs : List ι) :
    product (xs.map fun j => Series.linear (x j)) *
      product (xs.map fun j => Series.geom (x j)) = 1 := by
  induction xs with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, product_cons, mul_assoc]
    rw [mul_left_comm _ (Series.geom (x j)), ← mul_assoc, Series.linear_geom, one_mul, ih]

/-- Cancels every geometric series except the factor indexed by `i`. -/
theorem omitted_mul_complete [BEq ι] [LawfulBEq ι]
    (x : ι → R) (xs : List ι) (i : ι) (mem : i ∈ xs) :
    omitted x xs i * product (xs.map fun j => Series.geom (x j)) = Series.geom (x i) := by
  rw [product_erase_factor _ _ i mem, mul_left_comm]
  change Series.geom (x i) *
    (product ((xs.erase i).map fun j => Series.linear (x j)) *
      product ((xs.erase i).map fun j => Series.geom (x j))) = _
  rw [cancel_factors, mul_one]

private theorem linear_support (x : ι → R) (xs : List ι) (d : Nat) (bound : xs.length < d) :
    (product (xs.map fun j => Series.linear (x j))).coeff d = 0 := by
  induction xs generalizing d with
  | nil =>
    have ne : d ≠ 0 := by simp at bound; omega
    simp [Series.one_eq, ne]
  | cons i xs ih =>
    change ((1 - Series.mono 1 (x i)) *
      product (xs.map fun j => Series.linear (x j))).coeff d = 0
    rw [sub_mul, one_mul, Series.coeff_sub, Series.mono_mul_coeff]
    simp only [List.length_cons] at bound
    rw [if_pos (show 1 ≤ d by omega), ih d (by omega), ih (d - 1) (by omega),
      mul_zero, sub_self]

theorem omitted_support [BEq ι] [LawfulBEq ι]
    (x : ι → R) (xs : List ι) (i : ι) (mem : i ∈ xs) (d : Nat) (bound : xs.length ≤ d) :
    (omitted x xs i).coeff d = 0 := by
  apply linear_support
  rw [List.length_erase_of_mem mem]
  have positive : 0 < xs.length := List.length_pos_of_mem mem
  omega

/-- Only degrees below the number of variables are needed in the coefficient product. -/
theorem omitted_convolution [BEq ι] [LawfulBEq ι]
    (x : ι → R) (xs : List ι) (i : ι) (mem : i ∈ xs) (a : Nat) :
    sum ((List.range xs.length).map fun k =>
      (omitted x xs i).coeff k * completeInt x xs ((a : Int) - k)) = power (x i) a := by
  let f (k : Nat) := (omitted x xs i).coeff k * completeInt x xs ((a : Int) - k)
  have hc : (omitted x xs i * product (xs.map fun j => Series.geom (x j))).coeff a =
      power (x i) a := by rw [omitted_mul_complete x xs i mem]; rfl
  rw [Series.coeff_mul, cauchy_range] at hc
  change sum ((List.range (a + 1)).map fun k =>
    (omitted x xs i).coeff k * complete x xs (a - k)) = _ at hc
  change sum ((List.range xs.length).map f) = _
  rw [← hc]
  have eq : sum ((List.range (a + 1)).map f) =
      sum ((List.range (a + 1)).map fun k =>
        (omitted x xs i).coeff k * complete x xs (a - k)) := by
    apply congrArg sum
    apply List.map_congr_left
    intro k hk
    have lt := List.mem_range.mp hk
    have le : k ≤ a := by omega
    simp only [f, completeInt_diff, if_pos le]
  rw [← eq]
  by_cases bound : xs.length ≤ a + 1
  · symm
    exact sum_range_trunc f _ _ bound
      (fun k lower _ => by simp only [f, omitted_support x xs i mem k lower, zero_mul])
  · apply sum_range_trunc f _ _ (by omega)
    intro k lower _
    simp only [f, completeInt_diff, if_neg (show ¬ k ≤ a by omega), mul_zero]

end JacobiSeries

#print axioms JacobiSeries.complete_zero
#print axioms JacobiSeries.omitted_mul_complete
#print axioms JacobiSeries.omitted_support
#print axioms JacobiSeries.omitted_convolution
