import Std

/-! Laplace expansion over an ordered list of rows, with columns as functions.
Only the elementary commutative-ring laws used by Pieri are needed here. -/

namespace PieriAlgebra

class Ring (R : Type u) extends Add R, Sub R, Mul R where
  zero : R
  one : R
  add_assoc (a b c : R) : (a + b) + c = a + (b + c)
  add_comm (a b : R) : a + b = b + a
  zero_add (a : R) : zero + a = a
  sub_zero (a : R) : a - zero = a
  sub_self (a : R) : a - a = zero
  sub_sub_cancel (a b : R) : a - (a - b) = b
  add_sub_add (a b c d : R) : (a + b) - (c + d) = (a - c) + (b - d)
  sub_sub_swap (a b c d : R) : (a - b) - (c - d) = (a - c) - (b - d)
  mul_assoc (a b c : R) : (a * b) * c = a * (b * c)
  mul_comm (a b : R) : a * b = b * a
  zero_mul (a : R) : zero * a = zero
  one_mul (a : R) : one * a = a
  mul_add (a b c : R) : a * (b + c) = a * b + a * c
  mul_sub (a b c : R) : a * (b - c) = a * b - a * c

export Ring (add_assoc add_comm sub_sub_cancel add_sub_add sub_sub_swap
  mul_assoc mul_comm mul_add mul_sub)

variable {R : Type u} [Ring R]

instance : OfNat R 0 := ⟨Ring.zero⟩
instance : OfNat R 1 := ⟨Ring.one⟩

@[simp] theorem zero_add (a : R) : 0 + a = a := Ring.zero_add a
@[simp] theorem sub_zero (a : R) : a - 0 = a := Ring.sub_zero a
@[simp] theorem sub_self (a : R) : a - a = 0 := Ring.sub_self a
@[simp] theorem zero_mul (a : R) : 0 * a = 0 := Ring.zero_mul a
@[simp] theorem one_mul (a : R) : 1 * a = a := Ring.one_mul a
@[simp] theorem add_zero (a : R) : a + 0 = a := (add_comm a 0).trans (zero_add a)
@[simp] theorem mul_zero (a : R) : a * 0 = 0 := (mul_comm a 0).trans (zero_mul a)
@[simp] theorem mul_one (a : R) : a * 1 = a := (mul_comm a 1).trans (one_mul a)

theorem add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm (a + b), mul_add, mul_comm c a, mul_comm c b]

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [mul_comm (a - b), mul_sub, mul_comm c a, mul_comm c b]

theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem sum_reorder (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc, ← add_assoc b, add_comm b c, add_assoc c, ← add_assoc]

def sum : List R → R
  | [] => 0
  | a :: as => a + sum as

@[simp] theorem sum_nil : sum ([] : List R) = 0 := rfl
@[simp] theorem sum_cons (a : R) (as : List R) : sum (a :: as) = a + sum as := rfl

theorem sum_append (a b : List R) : sum (a ++ b) = sum a + sum b := by
  induction a with
  | nil => simp
  | cons a as ih => simp only [List.cons_append, sum_cons, ih, add_assoc]

theorem sum_add_map (l : List α) (a b : α → R) :
    sum (l.map fun i => a i + b i) = sum (l.map a) + sum (l.map b) := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, sum_cons, ih, sum_reorder]

theorem sum_sub_map (l : List α) (a b : α → R) :
    sum (l.map fun i => a i - b i) = sum (l.map a) - sum (l.map b) := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, sum_cons, ih, add_sub_add]

theorem sum_mul_map (l : List α) (a : α → R) (c : R) :
    sum (l.map fun i => c * a i) = c * sum (l.map a) := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, sum_cons, ih, mul_add]

theorem sum_flatMap (l : List α) (f : α → List β) (g : β → R) :
    sum ((l.flatMap f).map g) = sum (l.map fun i => sum ((f i).map g)) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons, List.map_append, sum_append, ih,
      List.map_cons, sum_cons]

def product : List R → R
  | [] => 1
  | a :: as => a * product as

@[simp] theorem product_nil : product ([] : List R) = 1 := rfl
@[simp] theorem product_cons (a : R) (as : List R) :
    product (a :: as) = a * product as := rfl

abbrev Column (ι : Type v) (R : Type u) := ι → R

/-- In the first-column Laplace expansion each term deletes one row.
The second summand traverses the tail with the first row restored, changing the sign. -/
def laplace (u : Column ι R) (F : List ι → R) : List ι → R
  | [] => 0
  | i :: is => u i * F is - laplace u (fun js => F (i :: js)) is

def det : List (Column ι R) → List ι → R
  | [], [] => 1
  | [], _ :: _ => 0
  | u :: us, rows => laplace u (det us) rows

private theorem laplace_zero_left (F : List ι → R) (rows : List ι) :
    laplace (fun _ => 0) F rows = 0 := by
  induction rows generalizing F with
  | nil => rfl
  | cons i is ih => simp [laplace, ih]

private theorem laplace_zero_right (u : Column ι R) (rows : List ι) :
    laplace u (fun _ => 0) rows = 0 := by
  induction rows with
  | nil => rfl
  | cons i is ih => simp [laplace, ih]

private theorem laplace_add_left (u v : Column ι R) (F : List ι → R) (rows : List ι) :
    laplace (fun i => u i + v i) F rows = laplace u F rows + laplace v F rows := by
  induction rows generalizing F with
  | nil => simp [laplace]
  | cons i is ih => simp only [laplace, ih, add_mul, add_sub_add]

private theorem laplace_add_right (u : Column ι R) (F G : List ι → R) (rows : List ι) :
    laplace u (fun is => F is + G is) rows = laplace u F rows + laplace u G rows := by
  induction rows generalizing F G with
  | nil => simp [laplace]
  | cons i is ih => simp only [laplace, ih, mul_add, add_sub_add]

private theorem laplace_scale_left (c : R) (u : Column ι R) (F : List ι → R) (rows : List ι) :
    laplace (fun i => c * u i) F rows = c * laplace u F rows := by
  induction rows generalizing F with
  | nil => simp [laplace]
  | cons i is ih => simp only [laplace, ih, mul_assoc, mul_sub]

private theorem laplace_scale_right (c : R) (u : Column ι R) (F : List ι → R) (rows : List ι) :
    laplace u (fun is => c * F is) rows = c * laplace u F rows := by
  induction rows generalizing F with
  | nil => simp [laplace]
  | cons i is ih => simp only [laplace, ih, mul_left_comm (u i) c, mul_sub]

private theorem laplace_sub_left (u v : Column ι R) (F : List ι → R) (rows : List ι) :
    laplace (fun i => u i - v i) F rows = laplace u F rows - laplace v F rows := by
  induction rows generalizing F with
  | nil => simp [laplace]
  | cons i is ih => simp only [laplace, ih, sub_mul, sub_sub_swap]

private theorem laplace_sub_right (u : Column ι R) (F G : List ι → R) (rows : List ι) :
    laplace u (fun is => F is - G is) rows = laplace u F rows - laplace u G rows := by
  induction rows generalizing F G with
  | nil => simp [laplace]
  | cons i is ih => simp only [laplace, ih, mul_sub, sub_sub_swap]

/-- Two equal adjacent columns cancel, by pairing the two orders of the deleted rows. -/
theorem laplace_repeat (u : Column ι R) (F : List ι → R) (rows : List ι) :
    laplace u (laplace u F) rows = 0 := by
  induction rows generalizing F with
  | nil => rfl
  | cons i is ih =>
    change u i * laplace u F is -
      laplace u (fun js => u i * F js - laplace u (fun ks => F (i :: ks)) js) is = 0
    rw [laplace_sub_right, laplace_scale_right, ih, sub_zero, sub_self]

def bidiagonal (prior : Column ι R) : List (R × Column ι R) → List (Column ι R)
  | [] => []
  | (c, u) :: us => (fun i => u i - c * prior i) :: bidiagonal u us

/-- Each column after the first receives a multiple of the preceding original column. -/
theorem det_bidiagonal (u : Column ι R) (us : List (R × Column ι R)) (rows : List ι) :
    det (u :: bidiagonal u us) rows = det (u :: us.map Prod.snd) rows := by
  induction us generalizing u rows with
  | nil => rfl
  | cons cv vs ih =>
    obtain ⟨c, v⟩ := cv
    simp only [bidiagonal, List.map_cons, det]
    conv =>
      lhs
      arg 2
      ext js
      rw [laplace_sub_left, laplace_scale_left]
    rw [laplace_sub_right, laplace_scale_right, laplace_repeat, mul_zero, sub_zero]
    have tail : laplace v (det (bidiagonal v vs)) = laplace v (det (vs.map Prod.snd)) := by
      funext js
      exact ih v js
    rw [tail]

private theorem laplace_scale_rows (r u : Column ι R) (F : List ι → R) (rows : List ι) :
    laplace (fun i => r i * u i) (fun is => product (is.map r) * F is) rows =
      product (rows.map r) * laplace u F rows := by
  induction rows generalizing F with
  | nil => simp [laplace]
  | cons i is ih =>
    simp only [laplace, List.map_cons, product_cons, mul_sub]
    conv =>
      lhs
      arg 2
      arg 2
      ext js
      rw [mul_assoc]
    rw [laplace_scale_right, ih]
    simp only [mul_assoc, mul_left_comm (u i)]

theorem det_scale_rows (r : Column ι R) (cols : List (Column ι R)) (rows : List ι) :
    det (cols.map fun u i => r i * u i) rows = product (rows.map r) * det cols rows := by
  induction cols generalizing rows with
  | nil => cases rows <;> simp [det]
  | cons u us ih =>
    simp only [List.map_cons, det]
    have tail : det (us.map fun v i => r i * v i) =
        fun is => product (is.map r) * det us is := funext ih
    rw [tail, laplace_scale_rows]

private theorem laplace_sum_left (l : List α) (u : α → Column ι R) (F : List ι → R)
    (rows : List ι) :
    laplace (fun i => sum (l.map fun a => u a i)) F rows =
      sum (l.map fun a => laplace (u a) F rows) := by
  induction l with
  | nil => exact laplace_zero_left F rows
  | cons a l ih => simp only [List.map_cons, sum_cons, laplace_add_left, ih]

private theorem laplace_sum_right (u : Column ι R) (l : List α) (F : α → List ι → R)
    (rows : List ι) :
    laplace u (fun js => sum (l.map fun a => F a js)) rows =
      sum (l.map fun a => laplace u (F a) rows) := by
  induction l with
  | nil => exact laplace_zero_right u rows
  | cons a l ih => simp only [List.map_cons, sum_cons, laplace_add_right, ih]

/-- Choose independently one entry from each list of allowed column indices. -/
def choices : List (List α) → List (List α)
  | [] => [[]]
  | a :: as => a.flatMap fun x => (choices as).map (x :: ·)

theorem det_sum_columns (u : α → Column ι R) (allowed : List (List α)) (rows : List ι) :
    det (allowed.map fun l i => sum (l.map fun a => u a i)) rows =
      sum ((choices allowed).map fun a => det (a.map u) rows) := by
  induction allowed generalizing rows with
  | nil => simp [choices]
  | cons l ls ih =>
    simp only [List.map_cons, det, choices, sum_flatMap, List.map_map]
    rw [laplace_sum_left]
    apply congrArg sum
    apply List.map_congr_left
    intro a _
    have tail : det (ls.map fun l i => sum (l.map fun a => u a i)) =
        fun js => sum ((choices ls).map fun b => det (b.map u) js) := funext ih
    rw [tail, laplace_sum_right]
    rfl

theorem det_scale_columns (u : α → Column ι R) (c : α → R) (as : List α) (rows : List ι) :
    det (as.map fun a i => c a * u a i) rows = product (as.map c) * det (as.map u) rows := by
  induction as generalizing rows with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, det, product_cons]
    have tail : det (as.map fun a i => c a * u a i) =
        fun js => product (as.map c) * det (as.map u) js := funext ih
    rw [tail, laplace_scale_left, laplace_scale_right, mul_assoc]

end PieriAlgebra

#print axioms PieriAlgebra.laplace_repeat
#print axioms PieriAlgebra.det_bidiagonal
#print axioms PieriAlgebra.det_scale_rows
#print axioms PieriAlgebra.det_sum_columns
#print axioms PieriAlgebra.det_scale_columns
