import PieriDeterminant

namespace JacobiDeterminant

open PieriAlgebra

variable {R : Type u} [Ring R]
variable {ι : Type v} {κ : Type w}

private theorem sub_distribute_neg (a b : R) : 0 - (a - b) = b - a := by
  calc
    0 - (a - b) = (b - b) - (a - b) := by rw [sub_self]
    _ = (b - a) - (b - b) := sub_sub_swap ..
    _ = b - a := by rw [sub_self, sub_zero]

private theorem swap_two_terms (a b c : R) :
    a - (b - (0 - c)) = 0 - (b - (a - c)) := by
  have sub_add (x y : R) : x - (0 - y) = x + y := by
    calc
      x - (0 - y) = (x + 0) - (0 + (0 - y)) := by simp
      _ = (x - 0) + (0 - (0 - y)) := add_sub_add ..
      _ = x + y := by rw [sub_zero, sub_sub_cancel]
  calc
    a - (b - (0 - c)) = (a + 0) - (c + b) := by rw [sub_add, add_zero, add_comm b c]
    _ = (a - c) + (0 - b) := add_sub_add ..
    _ = ((a - c) + 0) - (0 + b) := by rw [add_sub_add, sub_zero]
    _ = 0 - (b - (a - c)) := by rw [add_zero, zero_add, sub_distribute_neg]

private theorem laplace_zero_right (u : Column ι R) (rows : List ι) :
    laplace u (fun _ => 0) rows = 0 := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [laplace, ih]

private theorem laplace_neg_right (u : Column ι R) (F : List ι → R) (rows : List ι) :
    laplace u (fun rs => 0 - F rs) rows = 0 - laplace u F rows := by
  induction rows generalizing F with
  | nil => simp [laplace]
  | cons r rs ih =>
    rw [laplace, laplace, ih, mul_sub, mul_zero, sub_sub_swap, sub_self]

private theorem laplace_sub_right (u : Column ι R) (F G : List ι → R)
    (rows : List ι) :
    laplace u (fun rs => F rs - G rs) rows = laplace u F rows - laplace u G rows := by
  induction rows generalizing F G with
  | nil => simp [laplace]
  | cons r rs ih => simp only [laplace, ih, mul_sub, sub_sub_swap]

private theorem laplace_scale_right (a : R) (u : Column ι R) (F : List ι → R)
    (rows : List ι) :
    laplace u (fun rs => a * F rs) rows = a * laplace u F rows := by
  induction rows generalizing F with
  | nil => simp [laplace]
  | cons r rs ih => simp only [laplace, ih, mul_left_comm (u r) a, mul_sub]

private theorem laplace_swap_columns (u v : Column ι R) (F : List ι → R) (rows : List ι) :
    laplace u (laplace v F) rows = 0 - laplace v (laplace u F) rows := by
  induction rows generalizing F with
  | nil => simp [laplace]
  | cons r rs ih =>
    let G := fun js => F (r :: js)
    have h₁ : (fun js => laplace v F (r :: js)) =
        fun js => v r * F js - laplace v G js := rfl
    have h₂ : (fun js => laplace u F (r :: js)) =
        fun js => u r * F js - laplace u G js := rfl
    change (u r * laplace v F rs - laplace u (fun js => laplace v F (r :: js)) rs) =
      0 - (v r * laplace u F rs - laplace v (fun js => laplace u F (r :: js)) rs)
    rw [h₁, h₂, laplace_sub_right, laplace_sub_right,
      laplace_scale_right, laplace_scale_right, ih G]
    exact swap_two_terms _ _ _

private theorem det_swap_columns (pre : List (Column ι R)) (u v : Column ι R)
    (tail : List (Column ι R)) (rows : List ι) :
    det (pre ++ u :: v :: tail) rows = 0 - det (pre ++ v :: u :: tail) rows := by
  induction pre generalizing rows with
  | nil => exact laplace_swap_columns u v (det tail) rows
  | cons a pre ih =>
    simp only [List.cons_append, det]
    rw [show det (pre ++ u :: v :: tail) =
      fun rs => 0 - det (pre ++ v :: u :: tail) rs from funext ih, laplace_neg_right]

private theorem det_repeat_head (u : Column ι R)
    (pre tail : List (Column ι R)) (rows : List ι) :
    det (u :: (pre ++ u :: tail)) rows = 0 := by
  induction pre generalizing rows with
  | nil => exact laplace_repeat u (det tail) rows
  | cons v pre ih =>
    rw [List.cons_append, ← List.nil_append (u :: _), det_swap_columns [] u v]
    change 0 - laplace v (det (u :: (pre ++ u :: tail))) rows = 0
    rw [show det (u :: (pre ++ u :: tail)) = fun _ => 0 from funext ih,
      laplace_zero_right, sub_self]

theorem det_repeat (cols : List (Column ι R)) (rows : List ι) (h : ¬ cols.Nodup) :
    det cols rows = 0 := by
  classical
  induction cols generalizing rows with
  | nil => simp at h
  | cons u us ih =>
    by_cases mem : u ∈ us
    · obtain ⟨pre, tail, rfl⟩ := List.append_of_mem mem
      exact det_repeat_head u pre tail rows
    · have htail : ¬ us.Nodup := fun h' => h (List.nodup_cons.mpr ⟨mem, h'⟩)
      change laplace u (det us) rows = 0
      rw [show det us = (fun _ => 0) from funext (fun rs => ih rs htail),
        laplace_zero_right]

private theorem laplace_swap_rows (u : Column ι R) (F : List ι → R)
    (a b : ι) (h : ∀ pre tail, F (pre ++ a :: b :: tail) =
      0 - F (pre ++ b :: a :: tail)) (pre tail : List ι) :
    laplace u F (pre ++ a :: b :: tail) = 0 - laplace u F (pre ++ b :: a :: tail) := by
  induction pre generalizing F with
  | nil =>
    change (u a * F (b :: tail) -
        (u b * F (a :: tail) - laplace u (fun rs => F (a :: b :: rs)) tail)) =
      0 - (u b * F (a :: tail) -
        (u a * F (b :: tail) - laplace u (fun rs => F (b :: a :: rs)) tail))
    rw [show (fun rs => F (a :: b :: rs)) =
        (fun rs => 0 - F (b :: a :: rs)) from funext (h []), laplace_neg_right]
    exact swap_two_terms _ _ _
  | cons r pre ih =>
    simp only [List.cons_append, laplace]
    rw [h pre tail, ih (fun rs => F (r :: rs)) (fun p t => h (r :: p) t),
      mul_sub, mul_zero, ← sub_sub_swap, sub_self]

private theorem det_swap_rows (cols : List (Column ι R)) (pre : List ι)
    (a b : ι) (tail : List ι) :
    det cols (pre ++ a :: b :: tail) = 0 - det cols (pre ++ b :: a :: tail) := by
  induction cols generalizing pre tail with
  | nil => cases pre <;> simp [det]
  | cons u us ih => exact laplace_swap_rows u (det us) a b ih pre tail

private def pairedDet (preCols : List (Column ι R)) (u : κ → Column ι R) (bs : List (Column κ R))
    (rows : List ι) (basis : List κ) : R :=
  det (preCols ++ basis.map u) rows * det bs basis

private theorem paired_swap (preCols : List (Column ι R)) (u : κ → Column ι R) (bs : List (Column κ R))
    (rows : List ι) (pre : List κ) (a b : κ) (tail : List κ) :
    pairedDet preCols u bs rows (pre ++ a :: b :: tail) =
      pairedDet preCols u bs rows (pre ++ b :: a :: tail) := by
  simp only [pairedDet, List.map_append, List.map_cons, ← List.append_assoc]
  rw [det_swap_columns, det_swap_rows, sub_mul, zero_mul, mul_sub, mul_zero, sub_sub_cancel]

private theorem paired_move (preCols : List (Column ι R)) (u : κ → Column ι R) (bs : List (Column κ R))
    (rows : List ι) (start pre : List κ) (a : κ) (tail : List κ) :
    pairedDet preCols u bs rows (start ++ (pre ++ a :: tail)) =
      pairedDet preCols u bs rows (start ++ a :: (pre ++ tail)) := by
  induction pre generalizing start with
  | nil => rfl
  | cons r pre ih =>
    have moved := ih (start ++ [r])
    simp only [List.append_assoc, List.singleton_append] at moved
    exact moved.trans (paired_swap preCols u bs rows start r a (pre ++ tail))

private def unitColumn [DecidableEq κ] (k : κ) : Column κ R :=
  fun j => if j = k then 1 else 0

private theorem laplace_zero_on (u : Column ι R) (F : List ι → R) (rows : List ι)
    (zero : ∀ i ∈ rows, u i = 0) : laplace u F rows = 0 := by
  induction rows generalizing F with
  | nil => rfl
  | cons r rs ih =>
    rw [laplace, zero r List.mem_cons_self, zero_mul,
      ih _ (fun i hi => zero i (List.mem_cons_of_mem _ hi)), sub_self]

private theorem laplace_unit_head (u : Column ι R) (F : List ι → R) (a : ι)
    (tail : List ι) (head : u a = 1) (zero : ∀ i ∈ tail, u i = 0) :
    laplace u F (a :: tail) = F tail := by
  rw [laplace, head, one_mul, laplace_zero_on _ _ _ zero, sub_zero]

private theorem nodup_of_map (f : κ → ι) {ks : List κ} (h : (ks.map f).Nodup) :
    ks.Nodup :=
  List.Pairwise.of_map f (fun _ _ ne eq => ne (congrArg f eq)) h

/-- Selecting distinct basis columns changes the two determinants by the same sign.
The already selected columns stay in `preCols` while the index basis shrinks. -/
private theorem det_units [DecidableEq κ] (u : κ → Column ι R) (rows : List ι)
    (preCols : List (Column ι R)) (ks basis : List κ) (length : ks.length = basis.length)
    (included : ∀ k ∈ ks, k ∈ basis) (distinct : basis.Nodup) :
    det (preCols ++ ks.map u) rows = pairedDet preCols u (ks.map unitColumn) rows basis := by
  induction ks generalizing preCols basis with
  | nil =>
    have eb : basis = [] := List.eq_nil_of_length_eq_zero (by simpa using length.symm)
    subst basis
    simp [pairedDet, det]
  | cons k ks ih =>
    by_cases uniq : (k :: ks).Nodup
    · have hkb := included k List.mem_cons_self
      obtain ⟨pre, tail, rfl⟩ := List.append_of_mem hkb
      have drop : (k :: (pre ++ tail)).Nodup := by
        have perm : (k :: (pre ++ tail)).Perm (pre ++ k :: tail) :=
          List.perm_middle.symm
        exact perm.nodup_iff.mpr distinct
      obtain ⟨notmem, smaller⟩ := List.nodup_cons.mp drop
      have moved := paired_move preCols u ((k :: ks).map unitColumn) rows [] pre k tail
      simp only [List.nil_append] at moved
      rw [moved]
      have len : ks.length = (pre ++ tail).length := by
        simp only [List.length_append, List.length_cons] at length ⊢
        omega
      have incl : ∀ j ∈ ks, j ∈ pre ++ tail := by
        intro j hj
        have hne : j ≠ k := fun eq => (List.nodup_cons.mp uniq).1 (eq ▸ hj)
        simpa [List.mem_append, hne] using included j (List.mem_cons_of_mem _ hj)
      simp only [pairedDet, List.map_cons]
      change det (preCols ++ u k :: ks.map u) rows =
        det (preCols ++ u k :: (pre ++ tail).map u) rows *
          laplace (unitColumn k) (det (ks.map unitColumn)) (k :: (pre ++ tail))
      have one : unitColumn k k = (1 : R) := if_pos rfl
      have zero : ∀ j ∈ pre ++ tail, unitColumn k j = (0 : R) :=
        fun j hj => if_neg (fun (eq : j = k) => notmem (eq ▸ hj))
      rw [laplace_unit_head _ _ _ _ one zero]
      simpa only [pairedDet, List.append_assoc, List.singleton_append] using
        ih (preCols ++ [u k]) _ len incl smaller
    · rw [det_repeat _ _ (fun h => uniq (nodup_of_map _ (List.pairwise_append.mp h).2.1)), pairedDet,
        det_repeat (List.map unitColumn (k :: ks)) _ (fun h => uniq (nodup_of_map _ h)),
        mul_zero]

omit [Ring R] in
private theorem choice_properties (basis : List κ) (bs : List (Column κ R))
    (cs : List (κ × R)) (h : cs ∈ choices (bs.map fun b => basis.map fun k => (k, b k))) :
    cs.length = bs.length ∧ ∀ c ∈ cs, c.1 ∈ basis := by
  induction bs generalizing cs with
  | nil => simp [choices] at h; subst cs; simp
  | cons b bs ih =>
    simp only [List.map_cons, choices, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, ⟨k, hk, rfl⟩, tail, ht, rfl⟩ := h
    obtain ⟨len, all⟩ := ih tail ht
    exact ⟨congrArg Nat.succ len, by simpa using And.intro hk all⟩

private theorem sum_units [DecidableEq κ] (basis : List κ) (b : Column κ R) (i : κ)
    (distinct : basis.Nodup) (hi : i ∈ basis) :
    sum (basis.map fun k => b k * unitColumn k i) = b i := by
  induction basis with
  | nil => simp at hi
  | cons k ks ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    by_cases eq : i = k
    · subst k
      have tail : (ks.map fun k => b k * unitColumn k i) = ks.map (fun _ => 0) :=
        List.map_congr_left (fun k hk => by
          rw [unitColumn, if_neg (fun (eq : i = k) => fresh (eq.symm ▸ hk)), mul_zero])
      have sumZero : ∀ l : List κ, sum (l.map fun _ => (0 : R)) = 0 := by
        intro l
        induction l with
        | nil => rfl
        | cons a l ih => simp [ih]
      rw [List.map_cons, sum_cons, tail, sumZero, add_zero,
        show unitColumn i i = (1 : R) from if_pos rfl, mul_one]
    · have htail : i ∈ ks := by simpa [eq] using hi
      rw [List.map_cons, sum_cons, show unitColumn k i = (0 : R) from if_neg eq, mul_zero,
        zero_add, ih rest htail]

private theorem det_congr_on_rows (as bs : List (Column ι R)) (rows : List ι)
    (same : ∀ i ∈ rows, as.map (fun c => c i) = bs.map (fun c => c i))
    (length : as.length = bs.length) : det as rows = det bs rows := by
  induction as generalizing bs rows with
  | nil =>
    have : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using length.symm)
    subst bs
    rfl
  | cons a as ih =>
    cases bs with
    | nil => simp at length
    | cons b bs =>
      have tailLength := Nat.succ.inj length
      have columns i (hi : i ∈ rows) : a i = b i ∧
          as.map (fun c => c i) = bs.map (fun c => c i) :=
        List.cons.inj (same i hi)
      -- A skipped row is restored in the minors of the recursive term.
      have laplaceCongr (F G : List ι → R) (rs : List ι)
          (sub : ∀ i ∈ rs, i ∈ rows)
          (hs : ∀ ts, (∀ i ∈ ts, i ∈ rows) → F ts = G ts) :
          laplace a F rs = laplace b G rs := by
        induction rs generalizing F G with
        | nil => rfl
        | cons s ss l =>
          have hs' := sub s List.mem_cons_self
          have sub' i (hi : i ∈ ss) := sub i (List.mem_cons_of_mem _ hi)
          rw [laplace, laplace, (columns s hs').1, hs ss sub', l _ _ sub']
          intro ts ht
          exact hs (s :: ts) (by simpa using And.intro hs' ht)
      exact laplaceCongr _ _ rows (fun _ h => h)
        (fun ts ht => ih _ _ (fun i hi => (columns i (ht i hi)).2) tailLength)

/-- Multiplicativity for the ordered column and row model of K88. -/
theorem det_mul (u : κ → Column ι R) (bs : List (Column κ R)) (rows : List ι)
    (basis : List κ) (length : bs.length = basis.length) (distinct : basis.Nodup) :
    det (bs.map fun b i => sum (basis.map fun k => b k * u k i)) rows =
      det (basis.map u) rows * det bs basis := by
  classical
  let allowed := bs.map fun b => basis.map fun k => (k, b k)
  let left (c : κ × R) (i : ι) := c.2 * u c.1 i
  let right (c : κ × R) (i : κ) := c.2 * unitColumn c.1 i
  have expand : (bs.map fun b i => sum (basis.map fun k => b k * u k i)) =
      allowed.map (fun l i => sum (l.map fun c => left c i)) := by
    simp only [allowed, List.map_map, Function.comp_def, left]
  rw [expand]
  rw [det_sum_columns]
  have recover :
      det (allowed.map fun l i => sum (l.map fun c => right c i)) basis = det bs basis := by
    apply det_congr_on_rows
    · intro i hi
      simp only [allowed, List.map_map, Function.comp_def, right]
      exact List.map_congr_left (fun b _ => sum_units basis b i distinct hi)
    · simp [allowed]
  rw [← recover, det_sum_columns, ← sum_mul_map]
  apply congrArg sum
  apply List.map_congr_left
  intro cs hc
  obtain ⟨len, incl⟩ := choice_properties basis bs cs hc
  simp only [left, right]
  rw [det_scale_columns (fun c : κ × R => u c.1) Prod.snd,
    det_scale_columns (fun c : κ × R => unitColumn c.1) Prod.snd]
  have transfer := det_units u rows [] (cs.map Prod.fst) basis
    (by simpa using len.trans length)
    (fun k hk => by obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hk; exact incl c hc') distinct
  simp only [pairedDet, List.nil_append, List.map_map, Function.comp_def] at transfer
  rw [transfer]
  exact mul_left_comm _ _ _

private def rowLaplace (r : ι) (F : List (Column ι R) → R) :
    List (Column ι R) → R
  | [] => 0
  | u :: us => u r * F us - rowLaplace r (fun vs => F (u :: vs)) us

private theorem laplace_rowLaplace (u : Column ι R) (r : ι)
    (F : List (Column ι R) → List ι → R) (us : List (Column ι R)) (rows : List ι) :
    laplace u (fun rs => rowLaplace r (fun vs => F vs rs) us) rows =
      rowLaplace r (fun vs => laplace u (F vs) rows) us := by
  induction us generalizing F with
  | nil => exact laplace_zero_right u rows
  | cons v vs ih =>
    simp only [rowLaplace, laplace_sub_right, laplace_scale_right]
    rw [ih (fun cs => F (v :: cs))]

private theorem det_expand_row (r : ι) (rows : List ι) (cols : List (Column ι R)) :
    det cols (r :: rows) = rowLaplace r (fun vs => det vs rows) cols := by
  induction cols generalizing rows with
  | nil => rfl
  | cons u us ih =>
    change (u r * det us rows - laplace u (fun js => det us (r :: js)) rows) =
      u r * det us rows - rowLaplace r (fun cs => laplace u (det cs) rows) us
    rw [show (fun js => det us (r :: js)) =
      (fun js => rowLaplace r (fun cs => det cs js) us) from funext ih, laplace_rowLaplace]

private theorem rowLaplace_map (a : ι → κ → R) (r : ι)
    (F : List (Column ι R) → R) (cols : List κ) :
    rowLaplace r F (cols.map fun c i => a i c) =
      laplace (a r) (fun cs => F (cs.map fun c i => a i c)) cols := by
  induction cols generalizing F with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, rowLaplace, laplace, ih]

theorem det_transpose (a : ι → κ → R) (rows : List ι) (cols : List κ) :
    det (cols.map fun c r => a r c) rows = det (rows.map a) cols := by
  induction rows generalizing cols with
  | nil => cases cols <;> rfl
  | cons r rs ih =>
    rw [det_expand_row, rowLaplace_map]
    change laplace (a r) (fun cs => det (cs.map fun c i => a i c) rs) cols =
      laplace (a r) (det (rs.map a)) cols
    rw [show (fun cs => det (cs.map fun c i => a i c) rs) = det (rs.map a) from funext ih]

theorem det_unit_upper (a : ι → ι → R) (indices : List ι)
    (diag : ∀ i ∈ indices, a i i = 1)
    (below : indices.Pairwise fun i j => a j i = 0) :
    det (indices.map fun c r => a r c) indices = 1 := by
  induction indices with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, det]
    rw [laplace_unit_head (fun r => a r i) _ i is
      (diag i List.mem_cons_self) (List.pairwise_cons.mp below).1]
    exact ih (fun j hj => diag j (List.mem_cons_of_mem _ hj)) (List.pairwise_cons.mp below).2

end JacobiDeterminant

#print axioms JacobiDeterminant.det_repeat
#print axioms JacobiDeterminant.det_mul
#print axioms JacobiDeterminant.det_transpose
#print axioms JacobiDeterminant.det_unit_upper
