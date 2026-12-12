import TypeALaurent

namespace EhrhartCells.TypeA

open PieriAlgebra

variable {R : Type u} [Ring R]

/-- Ordered pairs of positions, in the order in which the first position occurs. -/
def forwardPairs : List ι → List (ι × ι)
  | [] => []
  | i :: is => is.map (i, ·) ++ forwardPairs is

private theorem forwardPairs_snoc (rs : List ι) (a : ι) :
    (forwardPairs (rs ++ [a])).Perm (forwardPairs rs ++ rs.map (·, a)) := by
  induction rs with
  | nil => rfl
  | cons i rs ih =>
    simp only [List.cons_append, forwardPairs, List.map_append, List.map_singleton, List.map_cons]
    simp only [List.map_nil, List.nil_append, List.append_assoc]
    exact List.Perm.append_left _ ((List.Perm.cons _ ih).trans List.perm_middle.symm)

private theorem product_append (xs ys : List R) : product (xs ++ ys) = product xs * product ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, product_cons, ih, mul_assoc]

private theorem product_perm {xs ys : List α} (perm : xs.Perm ys) (f : α → R) :
    product (xs.map f) = product (ys.map f) := by
  induction perm with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, product_cons, ih]
  | swap x y xs => simp only [List.map_cons, product_cons, mul_left_comm (f x) (f y)]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem laplace_sub_left (u v : Column ι R) (F : List ι → R) (rs : List ι) :
    laplace (fun i => u i - v i) F rs = laplace u F rs - laplace v F rs := by
  induction rs generalizing F with
  | nil => simp [laplace]
  | cons i rs ih => simp only [laplace, ih, sub_mul, sub_sub_swap]

private theorem laplace_scale_left (c : R) (u : Column ι R) (F : List ι → R) (rs : List ι) :
    laplace (fun i => c * u i) F rs = c * laplace u F rs := by
  induction rs generalizing F with
  | nil => simp [laplace]
  | cons i rs ih => simp only [laplace, ih, mul_assoc, mul_sub]

private theorem det_sub_next (u v : Column ι R) (c : R) (vs : List (Column ι R)) (rs : List ι) :
    det ((fun i => u i - c * v i) :: v :: vs) rs = det (u :: v :: vs) rs := by
  simp only [det, laplace_sub_left, laplace_scale_left, laplace_repeat, mul_zero, sub_zero]

private theorem laplace_snoc (a : ι) (u : Column ι R) (F : List ι → R)
    (rs : List ι) (h : u a = 0) :
    laplace u F (rs ++ [a]) = laplace u (fun js => F (js ++ [a])) rs := by
  induction rs generalizing F with
  | nil => simp [laplace, h]
  | cons i rs ih => simp only [List.cons_append, laplace, ih]

private theorem laplace_congr_length (u : Column ι R) (F G : List ι → R) (rs : List ι)
    (h : ∀ js, js.length + 1 = rs.length → F js = G js) :
    laplace u F rs = laplace u G rs := by
  induction rs generalizing F G with
  | nil => rfl
  | cons i rs ih =>
    simp only [laplace, h rs rfl]
    congr 1
    apply ih
    intro js len
    apply h
    simp only [List.length_cons] at len ⊢
    omega

private theorem det_corner (a : ι) (us : List (Column ι R)) (rs : List ι)
    (h : ∀ u ∈ us, u a = 0) (size : us.length = rs.length) :
    det (us ++ [fun _ => 1]) (rs ++ [a]) = det us rs := by
  induction us generalizing rs with
  | nil =>
    have e : rs = [] := List.eq_nil_of_length_eq_zero (by simpa using size.symm)
    subst rs
    simp [det, laplace]
  | cons u us ih =>
    simp only [List.cons_append, det]
    rw [laplace_snoc a u _ rs (h u (by simp))]
    apply laplace_congr_length
    intro js len
    exact ih js (fun v mem => h v (by simp [mem])) (by simp only [List.length_cons] at size; omega)

private def descending : Nat → List Nat
  | 0 => []
  | k + 1 => k :: descending k

private theorem descending_length (n : Nat) : (descending n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [descending, List.length_cons, ih]

private theorem descending_get (n k : Nat) (h : k < (descending n).length) :
    (descending n)[k] = n - 1 - k := by
  induction n generalizing k with
  | zero => simp [descending] at h
  | succ n ih =>
    cases k with
    | zero => simp [descending]
    | succ k =>
      have hk : k < (descending n).length := by simp only [descending, List.length_cons] at h; omega
      simp only [descending, List.getElem_cons_succ, ih _ hk]
      omega

private def powers (x : ι → R) (k : Nat) : List (Column ι R) :=
  (descending k).map fun d i => power (x i) d

private theorem powers_succ (x : ι → R) (k : Nat) :
    powers x (k + 1) = (fun i => power (x i) k) :: powers x k := rfl

private theorem eliminate (x : ι → R) (c : R) (k : Nat) (rs : List ι) :
    det ((powers x k).map (fun u i => (x i - c) * u i) ++ [fun _ => 1]) rs =
      det (powers x (k + 1)) rs := by
  induction k generalizing rs with
  | zero => rfl
  | succ k ih =>
    simp only [powers_succ, List.map_cons, List.cons_append]
    change laplace (fun i => (x i - c) * power (x i) k)
      (det ((powers x k).map (fun u i => (x i - c) * u i) ++ [fun _ => 1])) rs = _
    rw [funext ih]
    change det ((fun i => (x i - c) * power (x i) k) :: (fun i => power (x i) k) :: powers x k) rs = _
    simp only [sub_mul, ← power_succ]
    exact det_sub_next _ _ _ _ _

/-- The descending Vandermonde alternant over any ring admitted by K103. -/
private theorem descending_vandermonde (x : ι → R) (rs : List ι) :
    det (powers x rs.length) rs =
      product ((forwardPairs rs).map fun (i, j) => x i - x j) := by
  have step (rs : List ι) (a : ι) (ih : det (powers x rs.length) rs =
      product ((forwardPairs rs).map fun (i, j) => x i - x j)) :
      det (powers x (rs ++ [a]).length) (rs ++ [a]) =
        product ((forwardPairs (rs ++ [a])).map fun (i, j) => x i - x j) := by
    rw [List.length_append, List.length_singleton, ← eliminate x (x a)]
    rw [det_corner a _ rs]
    · rw [det_scale_rows, ih, product_perm (forwardPairs_snoc rs a), List.map_append, product_append,
        List.map_map, mul_comm]
      rfl
    · intro u mem
      obtain ⟨col, _, rfl⟩ := List.mem_map.mp mem
      simp
    · simp [powers, descending_length]
  have build (ys : List ι) : det (powers x ys.reverse.length) ys.reverse =
      product ((forwardPairs ys.reverse).map fun (i, j) => x i - x j) := by
    induction ys with
    | nil => rfl
    | cons a ys ih => simpa only [List.reverse_cons] using step ys.reverse a ih
  simpa only [List.reverse_reverse] using build rs.reverse

open HiveFlowTransport PieriPartitions Laurent

/-- The Weyl denominator, as a polynomial product of differences. -/
theorem weyl_denominator_differences {n : Nat} (x : Fin n → R) :
    partitionAlternant x (SchurPieri.empty n) =
      product ((forwardPairs (rows n)).map fun (i, j) => x i - x j) := by
  have exp : exponents (SchurPieri.empty n) = descending n := by
    apply List.ext_getElem
    · simp [exponents, descending_length]
    · intro i _ h
      rw [descending_get _ _ h]
      simp [exponents, exponent, SchurPieri.empty]
  unfold partitionAlternant alternant
  rw [exp]
  simpa only [powers, rows, List.length_finRange] using descending_vandermonde x (rows n)

variable {n : Nat}

abbrev Edge (n : Nat) := Fin n × Fin n

def positiveRoots (n : Nat) : List (Edge n) := forwardPairs (rows n)

/-- The concrete directed incidence column used by K126. -/
def root (e : Edge n) : Weight n := incidenceColumn e

@[simp] theorem root_eq_basis (e : Edge n) : root e = sub (basis e.1) (basis e.2) := rfl

private theorem forwardPairs_lt {rs : List (Fin n)} (sorted : rs.Pairwise (fun i j => i.val < j.val))
    {e : Edge n} (mem : e ∈ forwardPairs rs) : e.1.val < e.2.val := by
  induction rs with
  | nil => simp [forwardPairs] at mem
  | cons i rs ih =>
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp left
      exact (List.pairwise_cons.mp sorted).1 j hj
    · exact ih (List.pairwise_cons.mp sorted).2 right

private theorem forwardPairs_of_lt {rs : List (Fin n)} (sorted : rs.Pairwise (fun i j => i.val < j.val))
    {i j : Fin n} (hi : i ∈ rs) (hj : j ∈ rs) (lt : i.val < j.val) : (i, j) ∈ forwardPairs rs := by
  induction rs with
  | nil => simp at hi
  | cons a rs ih =>
    have st := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp hi with rfl | hi
    · have htail : j ∈ rs := (List.mem_cons.mp hj).resolve_left (fun h => by subst j; omega)
      exact List.mem_append_left _ (List.mem_map_of_mem htail)
    · have htail : j ∈ rs := (List.mem_cons.mp hj).resolve_left (fun h => by
        subst j
        have := st.1 i hi
        omega)
      exact List.mem_append_right _ (ih st.2 hi htail)

@[simp] theorem mem_rows (i : Fin n) : i ∈ rows n := by
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

@[simp] theorem mem_positiveRoots (e : Edge n) : e ∈ positiveRoots n ↔ e.1.val < e.2.val := by
  exact ⟨forwardPairs_lt (GeneralLR.rows_increasing n),
    forwardPairs_of_lt (GeneralLR.rows_increasing n) (mem_rows e.1) (mem_rows e.2)⟩

private theorem forwardPairs_left_mem {α : Type} {rs : List α} {e : α × α}
    (mem : e ∈ forwardPairs rs) : e.1 ∈ rs := by
  induction rs with
  | nil => simp [forwardPairs] at mem
  | cons i rs ih =>
    rcases List.mem_append.mp mem with hl | hr
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hr)

private theorem nodup_append_of {α : Type} {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (h : ∀ a ∈ xs, a ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
    rw [List.cons_append, List.nodup_cons]
    exact ⟨fun hm => (List.mem_append.mp hm).elim (List.nodup_cons.mp hx).1 (h a (by simp)),
      ih (List.nodup_cons.mp hx).2 (fun b hb => h b (by simp [hb]))⟩

private theorem forwardPairs_nodup {α : Type} {rs : List α} (h : rs.Nodup) : (forwardPairs rs).Nodup := by
  induction rs with
  | nil => exact List.nodup_nil
  | cons i rs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp h
    apply nodup_append_of (List.pairwise_map.mpr (tail.imp (fun ne eq => ne (congrArg Prod.snd eq)))) (ih tail)
    intro e mem rest
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp mem
    exact fresh (forwardPairs_left_mem rest)

theorem rows_nodup (n : Nat) : (rows n).Nodup :=
  (GeneralLR.rows_increasing n).imp fun lt eq => (Nat.ne_of_lt lt) (congrArg Fin.val eq)

theorem positiveRoots_nodup (n : Nat) : (positiveRoots n).Nodup := forwardPairs_nodup (rows_nodup n)

private def staircaseOn : List (Fin n) → Weight n
  | [] => zero
  | i :: is => add (nsmul is.length (basis i)) (staircaseOn is)

private theorem staircaseOn_not_mem (rs : List (Fin n)) (i : Fin n) (h : i ∉ rs) : staircaseOn rs i = 0 := by
  induction rs with
  | nil => rfl
  | cons j rs ih =>
    have ne : i ≠ j := fun eq => h (by simp [eq])
    have nm : i ∉ rs := fun mem => h (by simp [mem])
    simp [staircaseOn, basis, ne, ih nm]

private theorem staircaseOn_get {rs : List (Fin n)} (nd : rs.Nodup) (k : Nat) (hk : k < rs.length) :
    staircaseOn rs rs[k] = (rs.length : Int) - 1 - (k : Int) := by
  induction rs generalizing k with
  | nil => simp at hk
  | cons i rs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    cases k with
    | zero => simp [staircaseOn, basis, staircaseOn_not_mem _ _ fresh]
    | succ k =>
      have h : k < rs.length := by simpa using hk
      have ne : rs[k] ≠ i := fun eq => fresh (eq ▸ List.getElem_mem h)
      simp only [staircaseOn, List.getElem_cons_succ, add, nsmul, basis, if_neg ne, Int.mul_zero,
        Int.zero_add, ih tail k h, List.length_cons, Int.natCast_succ]
      omega

private theorem staircaseOn_rows (n : Nat) : staircaseOn (rows n) = staircase := by
  funext i
  have h : i.val < (rows n).length := by simp [rows]
  simpa [rows, staircase] using staircaseOn_get (rows_nodup n) i.val h

private theorem repeat_monomial {α : Type} (rs : List α) (a : Weight n) :
    product (rs.map fun _ => monomial a) = monomial (nsmul rs.length a) := by
  induction rs with
  | nil => simp [show nsmul 0 a = zero by funext i; simp]
  | cons i rs ih =>
    rw [List.map_cons, product_cons, ih, monomial_mul]
    congr 1
    funext j
    simp only [add, nsmul, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

private theorem first_variables (rs : List (Fin n)) :
    product ((forwardPairs rs).map fun e => monomial (basis e.1)) = monomial (staircaseOn rs) := by
  induction rs with
  | nil => simp [forwardPairs, staircaseOn]
  | cons i rs ih =>
    simp only [forwardPairs, List.map_append, product_append, ih, staircaseOn, List.map_map]
    change product (rs.map fun _ => monomial (basis i)) * _ = _
    rw [repeat_monomial, monomial_mul]

private theorem product_pointwise_mul (xs : List α) (f g : α → R) :
    product (xs.map fun a => f a * g a) = product (xs.map f) * product (xs.map g) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, product_cons, ih]
    rw [mul_assoc, ← mul_assoc (g a), mul_comm (g a), mul_assoc, ← mul_assoc (f a)]

/-- The normalized Weyl denominator, in the integral Laurent model. -/
def denominator (es : List (Edge n)) : Polynomial n :=
  product (es.map fun e => 1 - monomial (neg (root e)))

/-- The K103 base alternant is x^ρ times ∏_{i<j}(1 - x_j/x_i). -/
theorem weyl_denominator_laurent (n : Nat) :
    partitionAlternant (fun i => monomial (basis i)) (SchurPieri.empty n) =
      monomial (staircase : Weight n) * denominator (positiveRoots n) := by
  rw [weyl_denominator_differences]
  unfold denominator positiveRoots
  have factor (e : Edge n) :
      monomial (basis e.1) - monomial (basis e.2) =
        monomial (basis e.1) * (1 - monomial (neg (root e))) := by
    rw [mul_sub, mul_one, monomial_mul]
    have h : add (basis e.1) (neg (root e)) = basis e.2 := by
      funext i
      simp only [root_eq_basis, add, neg, sub]
      omega
    rw [h]
  simp only [factor, product_pointwise_mul, first_variables, staircaseOn_rows]

end EhrhartCells.TypeA
