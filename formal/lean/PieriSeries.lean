import PieriDeterminant

/-! Formal power series with coefficients in the bundled Lean algebra used by Pieri. -/

namespace PieriAlgebra

instance : Ring Int where
  zero := 0
  one := 1
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  sub_zero := Int.sub_zero
  sub_self := Int.sub_self
  sub_sub_cancel := by intros; omega
  add_sub_add := by intros; omega
  sub_sub_swap := by intros; omega
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  zero_mul := Int.zero_mul
  one_mul := Int.one_mul
  mul_add := Int.mul_add
  mul_sub := Int.mul_sub

def power {R : Type u} [Ring R] (x : R) : Nat → R
  | 0 => 1
  | k + 1 => x * power x k

@[simp] theorem power_zero {R : Type u} [Ring R] (x : R) : power x 0 = 1 := rfl
@[simp] theorem power_succ {R : Type u} [Ring R] (x : R) (k : Nat) :
    power x (k + 1) = x * power x k := rfl

theorem power_add {R : Type u} [Ring R] (x : R) (a b : Nat) :
    power x (a + b) = power x a * power x b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, power_succ, ih, power_succ, mul_assoc]

structure Series (R : Type u) where
  coeff : Nat → R

namespace Series

variable {R : Type u}

theorem ext {a b : Series R} (h : ∀ i, a.coeff i = b.coeff i) : a = b := by
  cases a
  cases b
  congr
  exact funext h

variable [Ring R]

private def shift (a : Nat → R) : Nat → R := fun i => a (i + 1)

/-- In degree d this is the finite Cauchy sum of coefficients in degrees i and d-i. -/
def cauchy (a b : Nat → R) : Nat → R
  | 0 => a 0 * b 0
  | d + 1 => a 0 * b (d + 1) + cauchy (shift a) b d

private theorem cauchy_add (a b c : Nat → R) (d : Nat) :
    cauchy (fun i => a i + b i) c d = cauchy a c d + cauchy b c d := by
  induction d generalizing a b with
  | zero => exact add_mul _ _ _
  | succ d ih =>
    simp only [cauchy, add_mul]
    change (a 0 * c (d + 1) + b 0 * c (d + 1)) +
      cauchy (fun i => shift a i + shift b i) c d = _
    rw [ih, sum_reorder]

private theorem cauchy_sub (a b c : Nat → R) (d : Nat) :
    cauchy (fun i => a i - b i) c d = cauchy a c d - cauchy b c d := by
  induction d generalizing a b with
  | zero => exact sub_mul _ _ _
  | succ d ih =>
    simp only [cauchy, sub_mul]
    change (a 0 * c (d + 1) - b 0 * c (d + 1)) +
      cauchy (fun i => shift a i - shift b i) c d = _
    rw [ih, add_sub_add]

private theorem cauchy_scale (s : R) (a b : Nat → R) (d : Nat) :
    cauchy (fun i => s * a i) b d = s * cauchy a b d := by
  induction d generalizing a with
  | zero => exact mul_assoc _ _ _
  | succ d ih =>
    simp only [cauchy, mul_assoc, mul_add]
    change s * (a 0 * b (d + 1)) + cauchy (fun i => s * shift a i) b d = _
    rw [ih]

private theorem cauchy_zero (b : Nat → R) (d : Nat) :
    cauchy (fun _ => 0) b d = 0 := by
  induction d with
  | zero => exact zero_mul _
  | succ d ih =>
    change 0 * b (d + 1) + cauchy (fun _ => 0) b d = 0
    rw [zero_mul, ih, zero_add]

private theorem cauchy_succ_right (a b : Nat → R) (d : Nat) :
    cauchy a b (d + 1) = a (d + 1) * b 0 + cauchy a (shift b) d := by
  induction d generalizing a with
  | zero => simp only [cauchy, shift, add_comm]
  | succ d ih =>
    rw [cauchy, ih (shift a), cauchy]
    simp only [shift]
    rw [← add_assoc, add_comm (a 0 * b (d + 1 + 1)), add_assoc]

theorem cauchy_comm (a b : Nat → R) (d : Nat) : cauchy a b d = cauchy b a d := by
  induction d generalizing a b with
  | zero => exact mul_comm _ _
  | succ d ih =>
    rw [cauchy, cauchy_succ_right b a d, mul_comm, ih (shift a) b]

theorem cauchy_assoc (a b c : Nat → R) (d : Nat) :
    cauchy (cauchy a b) c d = cauchy a (cauchy b c) d := by
  induction d generalizing a b c with
  | zero => exact mul_assoc _ _ _
  | succ d ih =>
    have next : shift (cauchy a b) =
        fun i => a 0 * shift b i + cauchy (shift a) b i := rfl
    change (a 0 * b 0) * c (d + 1) + cauchy (shift (cauchy a b)) c d =
      a 0 * (b 0 * c (d + 1) + cauchy (shift b) c d) + cauchy (shift a) (cauchy b c) d
    rw [next, cauchy_add, cauchy_scale, ih (shift a)]
    rw [mul_assoc, ← add_assoc, ← mul_add]

private def spike (d : Nat) (a : R) : Nat → R :=
  fun i => if i = d then a else 0

private theorem shift_spike_zero (a : R) : shift (spike 0 a) = fun _ => 0 := by
  funext i
  simp [shift, spike]

private theorem shift_spike_succ (d : Nat) (a : R) : shift (spike (d + 1) a) = spike d a := by
  funext i
  simp [shift, spike]

private theorem cauchy_spike (k : Nat) (a : R) (b : Nat → R) (d : Nat) :
    cauchy (spike k a) b d = if k ≤ d then a * b (d - k) else 0 := by
  induction d generalizing k with
  | zero => cases k <;> simp [cauchy, spike]
  | succ d ih =>
    cases k with
    | zero => simp [cauchy, spike, shift_spike_zero, cauchy_zero]
    | succ k => simp [cauchy, spike, shift_spike_succ, ih]

instance : Ring (Series R) where
  add a b := ⟨fun i => a.coeff i + b.coeff i⟩
  sub a b := ⟨fun i => a.coeff i - b.coeff i⟩
  mul a b := ⟨cauchy a.coeff b.coeff⟩
  zero := ⟨fun _ => 0⟩
  one := ⟨spike 0 1⟩
  add_assoc a b c := ext fun i => add_assoc (a.coeff i) (b.coeff i) (c.coeff i)
  add_comm a b := ext fun i => add_comm (a.coeff i) (b.coeff i)
  zero_add a := ext fun i => zero_add (a.coeff i)
  sub_zero a := ext fun i => sub_zero (a.coeff i)
  sub_self a := ext fun i => sub_self (a.coeff i)
  sub_sub_cancel a b := ext fun i => sub_sub_cancel (a.coeff i) (b.coeff i)
  add_sub_add a b c d := ext fun i => add_sub_add (a.coeff i) (b.coeff i) (c.coeff i) (d.coeff i)
  sub_sub_swap a b c d := ext fun i => sub_sub_swap (a.coeff i) (b.coeff i) (c.coeff i) (d.coeff i)
  mul_assoc a b c := ext fun i => cauchy_assoc a.coeff b.coeff c.coeff i
  mul_comm a b := ext fun i => cauchy_comm a.coeff b.coeff i
  zero_mul a := ext fun i => cauchy_zero a.coeff i
  one_mul a := ext fun i => by
    change cauchy (spike 0 1) a.coeff i = _
    rw [cauchy_spike]
    simp
  mul_add a b c := ext fun i => by
    change cauchy a.coeff (fun i => b.coeff i + c.coeff i) i =
      cauchy a.coeff b.coeff i + cauchy a.coeff c.coeff i
    rw [cauchy_comm a.coeff, cauchy_add, cauchy_comm b.coeff, cauchy_comm c.coeff]
  mul_sub a b c := ext fun i => by
    change cauchy a.coeff (fun i => b.coeff i - c.coeff i) i =
      cauchy a.coeff b.coeff i - cauchy a.coeff c.coeff i
    rw [cauchy_comm a.coeff, cauchy_sub, cauchy_comm b.coeff, cauchy_comm c.coeff]

@[simp] theorem coeff_zero (i : Nat) : (0 : Series R).coeff i = 0 := rfl
@[simp] theorem coeff_add (a b : Series R) (i : Nat) : (a + b).coeff i = a.coeff i + b.coeff i := rfl
@[simp] theorem coeff_sub (a b : Series R) (i : Nat) : (a - b).coeff i = a.coeff i - b.coeff i := rfl
theorem coeff_mul (a b : Series R) (i : Nat) : (a * b).coeff i = cauchy a.coeff b.coeff i := rfl

def mono (k : Nat) (a : R) : Series R := ⟨spike k a⟩
abbrev constant (a : R) : Series R := mono 0 a
def z : Series R := mono 1 1

@[simp] theorem mono_coeff (k : Nat) (a : R) (i : Nat) :
    (mono k a).coeff i = if i = k then a else 0 := rfl
@[simp] theorem mono_zero (k : Nat) : mono k (0 : R) = 0 := ext fun i => by simp
theorem one_eq : (1 : Series R) = constant 1 := rfl

theorem mono_mul_coeff (k : Nat) (a : R) (b : Series R) (i : Nat) :
    (mono k a * b).coeff i = if k ≤ i then a * b.coeff (i - k) else 0 :=
  cauchy_spike k a b.coeff i

theorem mono_mul_mono (j k : Nat) (a b : R) :
    mono j a * mono k b = mono (j + k) (a * b) := by
  apply ext
  intro i
  rw [mono_mul_coeff, mono_coeff, mono_coeff]
  by_cases h : j ≤ i
  · rw [if_pos h]
    by_cases e : i - j = k
    · rw [if_pos e, if_pos (show i = j + k by omega)]
    · rw [if_neg e, if_neg (show i ≠ j + k by omega), mul_zero]
  · rw [if_neg h, if_neg (show i ≠ j + k by omega)]

theorem constant_sub (a b : R) : constant (a - b) = constant a - constant b := by
  apply ext
  intro i
  by_cases hi : i = 0 <;> simp [hi]

theorem coeff_sum (l : List α) (f : α → Series R) (i : Nat) :
    (sum (l.map f)).coeff i = sum (l.map fun a => (f a).coeff i) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, sum_cons, coeff_add, ih]

def geom (x : R) : Series R := ⟨power x⟩
def linear (x : R) : Series R := 1 - mono 1 x

theorem geom_eq (x : R) : geom x = ⟨power x⟩ := rfl

@[simp] theorem linear_mul_zero (x : R) (a : Series R) :
    (linear x * a).coeff 0 = a.coeff 0 := by
  rw [linear, sub_mul, one_mul, coeff_sub, mono_mul_coeff]
  simp

@[simp] theorem linear_mul_succ (x : R) (a : Series R) (i : Nat) :
    (linear x * a).coeff (i + 1) = a.coeff (i + 1) - x * a.coeff i := by
  rw [linear, sub_mul, one_mul, coeff_sub, mono_mul_coeff]
  have h : 1 ≤ i + 1 := by omega
  simp [h]

theorem linear_geom (x : R) : linear x * geom x = 1 := by
  apply ext
  intro i
  cases i with
  | zero => rw [linear_mul_zero, one_eq]; rfl
  | succ i => rw [linear_mul_succ, geom_eq, one_eq]; simp

theorem linear_eq_one_sub (x : R) : linear x = 1 - z * constant x := by
  rw [linear, z, mono_mul_mono, Nat.add_zero, one_mul]

/-- Degrees 0 through count-1 of the geometric series. -/
def geomPrefix (x : R) (count : Nat) : Series R :=
  sum ((List.range count).map fun d => mono d (power x d))

theorem geomPrefix_coeff (x : R) (count d : Nat) :
    (geomPrefix x count).coeff d = if d < count then power x d else 0 := by
  induction count with
  | zero => simp [geomPrefix]
  | succ count ih =>
    rw [geomPrefix, List.range_succ, List.map_append, sum_append, coeff_add]
    change (geomPrefix x count).coeff d + (sum [mono count (power x count)]).coeff d = _
    rw [ih]
    simp only [sum_cons, sum_nil, add_zero, mono_coeff]
    by_cases h : d < count
    · simp [h, show d ≠ count by omega, show d < count + 1 by omega]
    · by_cases eq : d = count
      · simp [eq]
      · simp [h, eq, show ¬ d < count + 1 by omega]

theorem linear_geomPrefix (x : R) (count : Nat) :
    linear x * geomPrefix x count = 1 - mono count (power x count) := by
  apply ext
  intro d
  cases d with
  | zero =>
    rw [linear_mul_zero, geomPrefix_coeff, coeff_sub, one_eq, mono_coeff, mono_coeff]
    cases count <;> simp
  | succ d =>
    rw [linear_mul_succ, geomPrefix_coeff, geomPrefix_coeff, coeff_sub, one_eq, mono_coeff, mono_coeff]
    by_cases h : d + 1 < count
    · simp [h, show d < count by omega, show d + 1 ≠ count by omega]
    · by_cases eq : d + 1 = count
      · subst count
        simp
      · simp [h, eq, show ¬ d < count by omega]

/-- Changing only coefficients beyond d leaves the convolution coefficient in degree d unchanged. -/
theorem cauchy_congr (a a' b b' : Nat → R) (d : Nat)
    (ha : ∀ i, i ≤ d → a i = a' i) (hb : ∀ i, i ≤ d → b i = b' i) :
    cauchy a b d = cauchy a' b' d := by
  induction d generalizing a a' with
  | zero => simp only [cauchy, ha 0 (Nat.le_refl 0), hb 0 (Nat.le_refl 0)]
  | succ d ih =>
    simp only [cauchy, ha 0 (Nat.zero_le _), hb (d + 1) (Nat.le_refl _)]
    rw [ih (shift a) (shift a') (fun i hi => ha (i + 1) (by omega))
      (fun i hi => hb i (by omega))]

private theorem laplace_agree (u v : Column ι (Series R)) (F G : List ι → Series R) (rows : List ι)
    (degree : Nat) (hu : ∀ i k, k ≤ degree → (u i).coeff k = (v i).coeff k)
    (hF : ∀ js k, k ≤ degree → (F js).coeff k = (G js).coeff k) :
    (laplace u F rows).coeff degree = (laplace v G rows).coeff degree := by
  induction rows generalizing F G with
  | nil => rfl
  | cons i is ih =>
    simp only [laplace, coeff_sub, coeff_mul]
    rw [cauchy_congr _ _ _ _ degree (hu i) (hF is), ih _ _ (fun js => hF (i :: js))]

theorem det_first_agree (u v : Column ι (Series R)) (us : List (Column ι (Series R)))
    (rows : List ι) (degree : Nat)
    (h : ∀ i k, k ≤ degree → (u i).coeff k = (v i).coeff k) :
    (det (u :: us) rows).coeff degree = (det (v :: us) rows).coeff degree :=
  laplace_agree u v _ _ rows degree h (fun _ _ _ => rfl)

private theorem constant_laplace (u : Column ι R) (F : List ι → R) (rows : List ι) :
    constant (laplace u F rows) =
      laplace (fun i => constant (u i)) (fun js => constant (F js)) rows := by
  induction rows generalizing F with
  | nil => exact mono_zero _
  | cons i is ih =>
    simp only [laplace, constant_sub, ih, mono_mul_mono, Nat.add_zero]

theorem det_constants (cols : List (Column ι R)) (rows : List ι) :
    det (cols.map fun u i => constant (u i)) rows = constant (det cols rows) := by
  induction cols generalizing rows with
  | nil => cases rows <;> simp [det, one_eq]
  | cons u us ih =>
    simp only [List.map_cons, det, constant_laplace]
    rw [show det (us.map fun v i => constant (v i)) = fun js => constant (det us js)
      from funext ih]

end Series
end PieriAlgebra

#print axioms PieriAlgebra.Series.cauchy_assoc
#print axioms PieriAlgebra.Series.linear_geom
#print axioms PieriAlgebra.Series.linear_geomPrefix
#print axioms PieriAlgebra.Series.det_first_agree
