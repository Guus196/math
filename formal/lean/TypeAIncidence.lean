import JacobiDeterminant
import PieriSeries

namespace EhrhartCells.TypeA

open PieriAlgebra

/-- A directed incidence column. A loop gives the zero column. -/
def incidenceColumn {ι : Type} [DecidableEq ι] (edge : ι × ι) (i : ι) : Int :=
  (if i = edge.1 then 1 else 0) - (if i = edge.2 then 1 else 0)

def UnitMinor (a : Int) : Prop := a = 0 ∨ a = 1 ∨ a = -1

private theorem UnitMinor.neg {a : Int} (h : UnitMinor a) : UnitMinor (-a) := by
  unfold UnitMinor
  rcases h with rfl | rfl | rfl <;> decide

private theorem UnitMinor.mul {a b : Int} (ha : UnitMinor a) (hb : UnitMinor b) :
    UnitMinor (a * b) := by
  unfold UnitMinor
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

private theorem incidence_entry {ι : Type} [DecidableEq ι] (e : ι × ι) (i : ι) :
    UnitMinor (incidenceColumn e i) := by
  unfold incidenceColumn UnitMinor
  by_cases a : i = e.1
  · by_cases b : i = e.2
    · rw [if_pos a, if_pos b] <;> decide
    · rw [if_pos a, if_neg b] <;> decide
  · by_cases b : i = e.2
    · rw [if_neg a, if_pos b] <;> decide
    · rw [if_neg a, if_neg b] <;> decide

private theorem incidence_support {ι : Type} [DecidableEq ι] {e : ι × ι} {i : ι}
    (nonzero : incidenceColumn e i ≠ 0) : i = e.1 ∨ i = e.2 := by
  by_cases a : i = e.1
  · exact Or.inl a
  · by_cases b : i = e.2
    · exact Or.inr b
    · simp [incidenceColumn, a, b] at nonzero

private theorem laplace_zero_on {ι : Type} (u : Column ι Int) (F : List ι → Int)
    (rows : List ι) (h : ∀ i ∈ rows, u i = 0) : laplace u F rows = 0 := by
  induction rows generalizing F with
  | nil => rfl
  | cons i rows ih =>
    rw [laplace, h i (by simp), Int.zero_mul, ih _ (fun j mem => h j (List.mem_cons_of_mem _ mem)),
      Int.sub_self]

private theorem laplace_right_sub {ι : Type} (u : Column ι Int) (F G : List ι → Int)
    (rows : List ι) : laplace u (fun rs => F rs - G rs) rows = laplace u F rows - laplace u G rows := by
  induction rows generalizing F G with
  | nil => rfl
  | cons i rows ih => simp only [laplace, ih, Int.mul_sub]; omega

private theorem laplace_right_scale {ι : Type} (u : Column ι Int) (F : List ι → Int)
    (c : Int) (rows : List ι) :
    laplace u (fun rs => c * F rs) rows = c * laplace u F rows := by
  induction rows generalizing F with
  | nil => simp [laplace]
  | cons i rows ih =>
    simp only [laplace, ih, Int.mul_sub, Int.mul_left_comm (u i) c]

private theorem laplace_left_add {ι : Type} (u v : Column ι Int) (F : List ι → Int)
    (rows : List ι) : laplace (fun i => u i + v i) F rows = laplace u F rows + laplace v F rows := by
  induction rows generalizing F with
  | nil => rfl
  | cons i rows ih => simp only [laplace, ih, Int.add_mul]; omega

private theorem laplace_left_neg {ι : Type} (u : Column ι Int) (F : List ι → Int)
    (rows : List ι) : laplace (fun i => -u i) F rows = -laplace u F rows := by
  induction rows generalizing F with
  | nil => rfl
  | cons i rows ih =>
    simp only [laplace, Int.neg_mul, ih (fun js => F (i :: js))]
    omega

private theorem laplace_swap {ι : Type} (u v : Column ι Int) (F : List ι → Int) (rows : List ι) :
    laplace u (laplace v F) rows = -laplace v (laplace u F) rows := by
  induction rows generalizing F with
  | nil => rfl
  | cons i rows ih =>
    let G := fun js => F (i :: js)
    change u i * laplace v F rows - laplace u (fun js => v i * F js - laplace v G js) rows =
      -(v i * laplace u F rows - laplace v (fun js => u i * F js - laplace u G js) rows)
    rw [laplace_right_sub, laplace_right_sub, laplace_right_scale, laplace_right_scale, ih G]
    omega

private theorem det_move_first {ι : Type} (u : Column ι Int) (pre post : List (Column ι Int))
    (rows : List ι) :
    (det (pre ++ u :: post) rows).natAbs = (det (u :: (pre ++ post)) rows).natAbs := by
  have move : ∃ odd : Bool, ∀ rs,
      det (pre ++ u :: post) rs = if odd then -det (u :: (pre ++ post)) rs
        else det (u :: (pre ++ post)) rs := by
    induction pre with
    | nil => exact ⟨false, fun _ => rfl⟩
    | cons v pre ih =>
      obtain ⟨odd, eq⟩ := ih
      cases odd
      · refine ⟨true, fun rs => ?_⟩
        simp only [List.cons_append, det]
        rw [show det (pre ++ u :: post) = laplace u (det (pre ++ post)) from funext eq]
        exact laplace_swap v u (det (pre ++ post)) rs
      · refine ⟨false, fun rs => ?_⟩
        simp only [List.cons_append, det]
        rw [show det (pre ++ u :: post) = fun js => -laplace u (det (pre ++ post)) js from funext eq]
        calc
          _ = (-1 : Int) * laplace v (laplace u (det (pre ++ post))) rs := by
            rw [← laplace_right_scale]
            simp only [Int.neg_one_mul]
          _ = _ := by rw [laplace_swap v u, Int.neg_one_mul, Int.neg_neg]; rfl
  obtain ⟨odd, eq⟩ := move
  rw [eq]
  cases odd <;> simp

private theorem laplace_sparse {ι : Type} (u : Column ι Int) (F : List ι → Int)
    (rows : List ι) (distinct : rows.Nodup)
    (entry : ∀ i ∈ rows, UnitMinor (u i))
    (unique : ∀ i ∈ rows, ∀ j ∈ rows, u i ≠ 0 → u j ≠ 0 → i = j)
    (minor : ∀ rs : List ι, rs.Sublist rows → rs.length + 1 = rows.length → UnitMinor (F rs)) :
    UnitMinor (laplace u F rows) := by
  induction rows generalizing F with
  | nil => exact Or.inl rfl
  | cons i rows ih =>
    rw [laplace]
    by_cases hz : u i = 0
    · rw [hz, Int.zero_mul, Int.zero_sub]
      apply UnitMinor.neg
      refine ih _ (List.nodup_cons.mp distinct).2
        (fun j hj => entry j (List.mem_cons_of_mem _ hj))
        (fun j hj k hk => unique j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk)) ?_
      intro rs sub len
      exact minor (i :: rs) (List.Sublist.cons₂ _ sub) (by simp only [List.length_cons]; omega)
    · have vanish : ∀ j ∈ rows, u j = 0 := by
        intro j hj
        apply Classical.byContradiction
        intro hj'
        have eq := unique i (by simp) j (List.mem_cons_of_mem _ hj) hz hj'
        exact (List.nodup_cons.mp distinct).1 (eq ▸ hj)
      rw [laplace_zero_on u _ rows vanish, Int.sub_zero]
      exact (entry i (by simp)).mul (minor rows (List.Sublist.cons _ (List.Sublist.refl _)) rfl)

private theorem indicator_sum {ι : Type} [DecidableEq ι] (i : ι) (rows : List ι)
    (distinct : rows.Nodup) :
    sum (rows.map (fun j => if j = i then (1 : Int) else 0)) = if i ∈ rows then 1 else 0 := by
  induction rows with
  | nil => simp
  | cons j rows ih =>
    have nodup := List.nodup_cons.mp distinct
    by_cases eq : j = i
    · subst j
      simp [ih nodup.2, nodup.1]
    · simp only [List.map_cons, sum_cons, eq, if_false, ih nodup.2, zero_add]
      simp only [List.mem_cons, Ne.symm eq, false_or]

private theorem column_sum_zero {ι : Type} [DecidableEq ι] (e : ι × ι) (rows : List ι)
    (distinct : rows.Nodup) (a : e.1 ∈ rows) (b : e.2 ∈ rows) :
    sum (rows.map (incidenceColumn e)) = 0 := by
  unfold incidenceColumn
  rw [sum_sub_map, indicator_sum e.1 rows distinct, indicator_sum e.2 rows distinct,
    if_pos a, if_pos b]
  rfl

private theorem sum_map_zero {ι : Type} (is : List ι) :
    sum (is.map (fun _ => (0 : Int))) = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons, sum_cons, ih, Int.add_zero]

private theorem laplace_sum_left_int {ι α : Type} (xs : List α) (u : α → Column ι Int)
    (F : List ι → Int) (xs' : List ι) :
    laplace (fun i => sum (xs.map (fun a => u a i))) F xs' =
      sum (xs.map (fun a => laplace (u a) F xs')) := by
  induction xs with
  | nil => exact laplace_zero_on _ _ _ (fun _ _ => rfl)
  | cons a xs ih => simp only [List.map_cons, sum_cons, laplace_left_add, ih]

private theorem det_all_endpoints {ι : Type} [DecidableEq ι] (r : ι) (rows : List ι)
    (distinct : (r :: rows).Nodup) (edges : List (ι × ι))
    (both : ∀ e ∈ edges, e.1 ∈ r :: rows ∧ e.2 ∈ r :: rows) :
    det (edges.map incidenceColumn) (r :: rows) = 0 := by
  let row (i : ι) (e : ι × ι) := if e ∈ edges then incidenceColumn e i else 0
  have columns : edges.map incidenceColumn = edges.map (fun e i => row i e) := by
    apply List.map_congr_left
    intro e mem
    funext i
    simp [row, mem]
  have dependent : row r = fun e => sum (rows.map (fun i => -row i e)) := by
    funext e
    have negSum (is : List ι) : sum (is.map (fun i => -row i e)) = -sum (is.map (fun i => row i e)) := by
      induction is with
      | nil => rfl
      | cons i is ih => simp only [List.map_cons, sum_cons, ih]; omega
    rw [negSum]
    by_cases mem : e ∈ edges
    · obtain ⟨a, b⟩ := both e mem
      have zero := column_sum_zero e (r :: rows) distinct a b
      simp only [List.map_cons, sum_cons] at zero
      simpa only [row, if_pos mem] using (show incidenceColumn e r =
          -sum (rows.map (incidenceColumn e)) by omega)
    · simp [row, mem, sum_map_zero]
  rw [columns, JacobiDeterminant.det_transpose]
  change laplace (row r) (det (rows.map row)) edges = 0
  rw [dependent, laplace_sum_left_int]
  have vanish (i : ι) (mem : i ∈ rows) :
      laplace (fun e => -row i e) (det (rows.map row)) edges = 0 := by
    have repeated : det (row i :: rows.map row) edges = 0 :=
      JacobiDeterminant.det_repeat _ _ (fun nd =>
        (List.nodup_cons.mp nd).1 (List.mem_map_of_mem mem))
    rw [laplace_left_neg, show laplace (row i) (det (rows.map row)) edges =
        det (row i :: rows.map row) edges from rfl, repeated, Int.neg_zero]
  have allZero : rows.map (fun i => laplace (fun e => -row i e) (det (rows.map row)) edges) =
      rows.map (fun _ => 0) := List.map_congr_left vanish
  rw [allZero, sum_map_zero]

/-- Every square minor of a directed incidence matrix on distinct rows
    has determinant 0, 1 or -1. In particular this applies to the
    positive Type A root columns and to a reduced incidence matrix. -/
theorem incidence_totally_unimodular {ι : Type} [DecidableEq ι]
    (rows : List ι) (edges : List (ι × ι))
    (distinct : rows.Nodup) (square : rows.length = edges.length) :
    UnitMinor (det (edges.map incidenceColumn) rows) := by
  classical
  have go (k : Nat) : ∀ (rows : List ι) (edges : List (ι × ι)),
      rows.length = k → edges.length = k → rows.Nodup → UnitMinor (det (edges.map incidenceColumn) rows) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro rows edges nr ne distinct
      by_cases all : ∀ e ∈ edges, e.1 ∈ rows ∧ e.2 ∈ rows
      · cases rows with
        | nil =>
          have empty : edges = [] := List.eq_nil_of_length_eq_zero (ne.trans nr.symm)
          subst edges
          exact Or.inr (Or.inl rfl)
        | cons r rs => exact Or.inl (det_all_endpoints r rs distinct edges all)
      · have someSparse : ∃ e ∈ edges, ¬ (e.1 ∈ rows ∧ e.2 ∈ rows) := by
          apply Classical.byContradiction
          intro none
          exact all (fun e mem => Classical.byContradiction (fun h => none ⟨e, mem, h⟩))
        obtain ⟨edge, member, absent⟩ := someSparse
        have unique (i : ι) (hi : i ∈ rows) (j : ι) (hj : j ∈ rows)
            (ni : incidenceColumn edge i ≠ 0) (nj : incidenceColumn edge j ≠ 0) : i = j := by
          rcases incidence_support ni with a | b <;> rcases incidence_support nj with c | d
          · exact a.trans c.symm
          · exact False.elim (absent ⟨a ▸ hi, d ▸ hj⟩)
          · exact False.elim (absent ⟨c ▸ hj, b ▸ hi⟩)
          · exact b.trans d.symm
        obtain ⟨pre, post, rfl⟩ := List.append_of_mem member
        have minor (rs : List ι) (sub : rs.Sublist rows) (len : rs.length + 1 = rows.length) :
            UnitMinor (det ((pre ++ post).map incidenceColumn) rs) := by
          simp only [List.length_append, List.length_cons] at ne
          apply ih rs.length (by omega) rs (pre ++ post) rfl _ (sub.nodup distinct)
          simp only [List.length_append]
          omega
        have sparse := laplace_sparse (incidenceColumn edge) (det ((pre ++ post).map incidenceColumn))
          rows distinct (fun i _ => incidence_entry edge i) unique minor
        have moved := det_move_first (incidenceColumn edge)
          (pre.map incidenceColumn) (post.map incidenceColumn) rows
        simp only [← List.map_append, ← List.map_cons, det] at moved
        have abs : (det ((pre ++ edge :: post).map incidenceColumn) rows).natAbs ≤ 1 := by
          rw [moved]
          rcases sparse with h | h | h <;> rw [h] <;> decide
        unfold UnitMinor
        rcases Int.natAbs_eq (det ((pre ++ edge :: post).map incidenceColumn) rows) with h | h <;> omega
  exact go rows.length rows edges rfl square.symm distinct

end EhrhartCells.TypeA

#print axioms EhrhartCells.TypeA.incidence_totally_unimodular

