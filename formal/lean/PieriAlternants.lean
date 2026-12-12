import PieriSeries

/-! The generating series for horizontal Pieri and its coefficientwise form. -/

namespace PieriAlgebra

open Series (coeff constant geom geomPrefix linear mono)

variable {R : Type u} [Ring R]

/-- The ordinary alternant. For n rows take n exponents and n row variables in order. -/
def alternant (x : ι → R) (exponents : List Nat) (rows : List ι) : R :=
  det (exponents.map fun a i => power (x i) a) rows

/-- A pair stores a base exponent and its increment. -/
abbrev Increment := Nat × Nat

def raised (a : Increment) : Nat := a.1 + a.2
def degree (as : List Increment) : Nat := (as.map Prod.snd).sum

def interval (a count : Nat) : List Increment := (List.range count).map (fun d => (a, d))

/-- After the first column, column j admits increments 0 ≤ d < a_(j-1) - a_j. -/
def bounded : Nat → List Nat → List (List Increment)
  | _, [] => []
  | p, a :: as => interval a (p - a) :: bounded a as

/-- An increment of the first column can be at most k when extracting degree k. -/
def allowed (k : Nat) : List Nat → List (List Increment)
  | [] => []
  | a :: as => interval a (k + 1) :: bounded a as

def piece (x : ι → R) (a : Increment) : Column ι (Series R) :=
  fun i => mono a.2 (power (x i) (raised a))

def sumColumn (x : ι → R) (l : List Increment) : Column ι (Series R) :=
  fun i => sum (l.map fun a => piece x a i)

def baseColumn (x : ι → R) (a : Nat) : Column ι (Series R) :=
  fun i => constant (power (x i) a)

def firstColumn (x : ι → R) (a : Nat) : Column ι (Series R) :=
  fun i => baseColumn x a i * geom (x i)

def generatingColumns (x : ι → R) : List Nat → List (Column ι (Series R))
  | [] => []
  | a :: as => firstColumn x a :: (bounded a as).map (sumColumn x)

private theorem interval_sum (x : ι → R) (a count : Nat) (i : ι) :
    sumColumn x (interval a count) i = baseColumn x a i * geomPrefix (x i) count := by
  simp only [sumColumn, interval, List.map_map, geomPrefix]
  rw [← sum_mul_map]
  apply congrArg sum
  apply List.map_congr_left
  intro d _
  simp [Function.comp_def, piece, raised, baseColumn, Series.mono_mul_mono, power_add]

private theorem linear_first (x : ι → R) (a : Nat) (i : ι) :
    linear (x i) * firstColumn x a i = baseColumn x a i := by
  rw [firstColumn, mul_left_comm, Series.linear_geom, mul_one]

private theorem linear_interval (x : ι → R) {p a : Nat} (h : a ≤ p) (i : ι) :
    linear (x i) * sumColumn x (interval a (p - a)) i =
      baseColumn x a i - mono (p - a) 1 * baseColumn x p i := by
  rw [interval_sum, mul_left_comm, Series.linear_geomPrefix, mul_sub, mul_one]
  simp only [baseColumn, Series.mono_mul_mono, Nat.zero_add, Nat.add_zero, one_mul]
  rw [← power_add, Nat.add_sub_of_le h]

def columnGaps (x : ι → R) : Nat → List Nat → List (Series R × Column ι (Series R))
  | _, [] => []
  | p, a :: as => (mono (p - a) 1, baseColumn x a) :: columnGaps x a as

private theorem columnGaps_columns (x : ι → R) (p : Nat) (as : List Nat) :
    (columnGaps x p as).map Prod.snd = as.map (baseColumn x) := by
  induction as generalizing p with
  | nil => rfl
  | cons a as ih => simp only [columnGaps, List.map_cons, ih]

private theorem linear_bounded (x : ι → R) (p : Nat) (as : List Nat)
    (desc : (p :: as).Pairwise (· > ·)) :
    ((bounded p as).map (sumColumn x)).map (fun u i => linear (x i) * u i) =
      bidiagonal (baseColumn x p) (columnGaps x p as) := by
  induction as generalizing p with
  | nil => rfl
  | cons a as ih =>
    have order : a < p := (List.pairwise_cons.mp desc).1 a (by simp)
    have tail := (List.pairwise_cons.mp desc).2
    simp only [bounded, columnGaps, List.map_cons, bidiagonal, ih a tail]
    exact congrArg (· :: bidiagonal (baseColumn x a) (columnGaps x a as))
      (funext (linear_interval x (Nat.le_of_lt order)))

private theorem determinant_after_row_scale (x : ι → R) (exps : List Nat) (rows : List ι)
    (desc : exps.Pairwise (· > ·)) :
    det ((generatingColumns x exps).map fun u i => linear (x i) * u i) rows =
      constant (alternant x exps rows) := by
  have constDet : det (exps.map (baseColumn x)) rows = constant (alternant x exps rows) := by
    simpa only [alternant, List.map_map] using
      Series.det_constants (exps.map fun a i => power (x i) a) rows
  rw [← constDet]
  cases exps with
  | nil => rfl
  | cons a as =>
    simp only [generatingColumns, List.map_cons, funext (linear_first x a),
      linear_bounded x a as desc, det_bidiagonal, columnGaps_columns]

private theorem undo_row_scale (x : ι → R) (cols : List (Column ι (Series R))) :
    ((cols.map fun u i => linear (x i) * u i).map fun u i => geom (x i) * u i) = cols := by
  rw [List.map_map]
  have same : (fun (u : Column ι (Series R)) i => geom (x i) * (linear (x i) * u i)) = id := by
    funext u i
    rw [← mul_assoc, mul_comm (geom (x i)), Series.linear_geom, one_mul, id_eq]
  simp only [Function.comp_def, same, List.map_id_fun, id_eq]

/-- A_lambda times the product of geometric series is one determinant of independent
interlacing column sums. The first column is a full geometric series. -/
theorem horizontal_generating (x : ι → R) (exps : List Nat) (rows : List ι)
    (desc : exps.Pairwise (· > ·)) :
    constant (alternant x exps rows) * product (rows.map fun i => geom (x i)) =
      det (generatingColumns x exps) rows := by
  let cols := generatingColumns x exps
  let scaled := cols.map fun u i => linear (x i) * u i
  change _ = det cols rows
  rw [← undo_row_scale x cols, det_scale_rows]
  change _ = _ * det scaled rows
  rw [determinant_after_row_scale x exps rows desc, mul_comm]

/-- The complete homogeneous polynomial evaluated at the row variables. -/
def complete (x : ι → R) (rows : List ι) (k : Nat) : R :=
  (product (rows.map fun i => geom (x i))).coeff k

private theorem first_agrees (x : ι → R) (a k : Nat) (i : ι) (d : Nat) (h : d ≤ k) :
    (firstColumn x a i).coeff d = (sumColumn x (interval a (k + 1)) i).coeff d := by
  have lt : d < k + 1 := by omega
  rw [firstColumn, interval_sum]
  simp only [baseColumn, Series.mono_mul_coeff, Nat.zero_le, if_true, Nat.sub_zero]
  rw [Series.geomPrefix_coeff, if_pos lt]
  rfl

private theorem determinant_truncated (x : ι → R) (exps : List Nat) (rows : List ι) (k : Nat) :
    (det (generatingColumns x exps) rows).coeff k =
      (det ((allowed k exps).map (sumColumn x)) rows).coeff k := by
  cases exps with
  | nil => rfl
  | cons a as =>
    exact Series.det_first_agree _ _ _ rows k (first_agrees x a k)

private theorem product_mono (as : List Increment) :
    product (as.map fun a => mono a.2 (1 : R)) = mono (degree as) 1 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons, product_cons, ih, Series.mono_mul_mono, one_mul]
    rfl

private theorem pieces_det (x : ι → R) (as : List Increment) (rows : List ι) :
    det (as.map (piece x)) rows =
      mono (degree as) (alternant x (as.map raised) rows) := by
  have pc : piece x = fun a i => mono a.2 1 * baseColumn x (raised a) i := by
    funext a i
    simp [piece, baseColumn, Series.mono_mul_mono]
  simp only [pc, det_scale_columns, product_mono]
  have dc : det (as.map fun a => baseColumn x (raised a)) rows =
      constant (alternant x (as.map raised) rows) := by
    simpa only [alternant, List.map_map, Function.comp_def] using
      Series.det_constants (as.map fun a i => power (x i) (raised a)) rows
  rw [dc, Series.mono_mul_mono, Nat.add_zero, one_mul]

/-- Horizontal Pieri per homogeneous degree, with a finite sum of ordinary alternants. -/
theorem horizontal_pieri (x : ι → R) (exps : List Nat) (rows : List ι) (k : Nat)
    (desc : exps.Pairwise (· > ·)) :
    alternant x exps rows * complete x rows k =
      sum ((choices (allowed k exps)).map fun a =>
        if k = degree a then alternant x (a.map raised) rows else 0) := by
  have gen := congrArg (fun s : Series R => s.coeff k) (horizontal_generating x exps rows desc)
  simp only [Series.mono_mul_coeff, Nat.zero_le, if_true, Nat.sub_zero] at gen
  rw [complete, gen, determinant_truncated]
  change (det ((allowed k exps).map fun (l : List Increment) i =>
    sum (l.map fun a => piece x a i)) rows).coeff k = _
  rw [det_sum_columns, Series.coeff_sum]
  simp only [pieces_det, Series.mono_coeff]

end PieriAlgebra

#print axioms PieriAlgebra.horizontal_generating
#print axioms PieriAlgebra.horizontal_pieri
