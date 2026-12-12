import TermLinAlg

/-!
# Terminal case, part 3: the Albanese rank bound `r ≤ m - 2` (effective §1.1)

Effective §1.1 proves `r ≤ m - 2` for the dimension `r` of the Albanese image as follows. The
spaces `U_i = im D_i^*` (pulled-back global one-forms on sheet `i`, `1 ≤ i ≤ m`) all have
dimension `r`. The trace identities `Σ_i det(I + B D_i^*) = m` (for every `B`) make it
**impossible to select independent vectors, one in each `U_i`** (choose `B` sending the selected
vectors `D_i^* y_i` to `-y_i`; then every determinant vanishes, while `m ≠ 0`). Then:

* if `r ≥ m`, independent vectors can be chosen successively, a contradiction; so `r ≤ m - 1`;
* if `r = m - 1 ≥ 1` and two of the spaces differ, the paper chooses the first vector outside the
  last space, extends successively and finally picks a vector of the last space outside the span
  of the others (the span has dimension `m - 1` and differs from the last space);
* if all `U_i` coincide and `r > 0`, (2) is contradicted.

This module proves the linear algebra of that argument for an arbitrary field: from the two
geometric inputs (no independent transversal; not all `U_i` equal when `r ≥ 1`) it derives
`r ≤ m - 2` (`rank_bound`). The selection is made in the fixed order `0, …, m-1`; the step at the
distinguished index uses that a subspace contained in the union of two subspaces lies in one of
them (`sub_union`), valid over every field.
-/

namespace TermLin

section Rank

variable {K : Type} [LField K] {V : Type} [LVec K V]

/-- The `i`-th member of a list (`0` past the end). -/
def nth (K : Type) {V : Type} [LField K] [LVec K V] : List V → Nat → V
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, n + 1 => nth K l n

theorem nth_append_lt : ∀ (l l' : List V) (i : Nat), i < l.length → nth K (l ++ l') i = nth K l i
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | _ :: l, l', i + 1, h => by
    show nth K (l ++ l') i = nth K l i
    exact nth_append_lt l l' i (by rw [List.length_cons] at h; omega)

theorem nth_append_length : ∀ (l : List V) (x : V), nth K (l ++ [x]) l.length = x
  | [], _ => rfl
  | _ :: l, x => by
    show nth K (l ++ [x]) l.length = x
    exact nth_append_length l x

/-- Independent vectors `l[0] ∈ U 0, …, l[m-1] ∈ U (m-1)`: a selection of independent
    vectors, one in each `U_i`. -/
def Transversal (U : Nat → Sub K V) (m : Nat) : Prop :=
  ∃ l : List V, l.length = m ∧ Indep K l ∧ ∀ i, i < m → (U i).mem (nth K l i)

/-- A subspace contained in the union of two subspaces lies in one of them (any field). -/
theorem sub_union (W X Y : Sub K V) (h : ∀ x, W.mem x → X.mem x ∨ Y.mem x) :
    (∀ x, W.mem x → X.mem x) ∨ (∀ x, W.mem x → Y.mem x) := by
  apply Classical.byContradiction
  intro hno
  have hX : ∃ x, W.mem x ∧ ¬ X.mem x := by
    apply Classical.byContradiction
    intro hc
    exact hno (Or.inl (fun x hx => Classical.byContradiction (fun hn => hc ⟨x, hx, hn⟩)))
  have hY : ∃ y, W.mem y ∧ ¬ Y.mem y := by
    apply Classical.byContradiction
    intro hc
    exact hno (Or.inr (fun x hx => Classical.byContradiction (fun hn => hc ⟨x, hx, hn⟩)))
  obtain ⟨x, hxW, hxX⟩ := hX
  obtain ⟨y, hyW, hyY⟩ := hY
  have hxY : Y.mem x := (h x hxW).resolve_left hxX
  have hyX : X.mem y := (h y hyW).resolve_right hyY
  rcases h (x + y) (W.add_mem _ _ hxW hyW) with hs | hs
  · apply hxX
    have := X.add_mem _ _ hs (X.neg_mem hyX)
    rwa [LVec.add_assoc (K := K), v_add_neg (K := K), v_add_zero (K := K)] at this
  · apply hyY
    have := Y.add_mem _ _ hs (Y.neg_mem hxY)
    rwa [LVec.add_comm (K := K) x y, LVec.add_assoc (K := K), v_add_neg (K := K),
      v_add_zero (K := K)] at this

/-- One step of successive selection. -/
theorem select_step [FinDim K V] (U : Nat → Sub K V) (l : List V) (hi : Indep K l)
    (hU : ∀ i, i < l.length → (U i).mem (nth K l i)) (x : V) (hx : (U l.length).mem x)
    (hns : ¬ InSpan K l x) :
    Indep K (l ++ [x]) ∧ ∀ i, i < (l ++ [x]).length → (U i).mem (nth K (l ++ [x]) i) := by
  refine ⟨indep_snoc hi hns, ?_⟩
  intro i hil
  rw [List.length_append, List.length_cons, List.length_nil] at hil
  by_cases h : i < l.length
  · rw [nth_append_lt l [x] i h]; exact hU i h
  · have : i = l.length := by omega
    rw [this, nth_append_length]; exact hx

/-- If every `U i` (`i < m`) has dimension at least `m`, an independent transversal exists. -/
theorem transversal_of_large [FinDim K V] (U : Nat → Sub K V) (m : Nat)
    (h : ∀ i, i < m → m ≤ dim (U i)) : Transversal U m := by
  have key : ∀ j, j ≤ m → ∃ l : List V, l.length = j ∧ Indep K l ∧
      ∀ i, i < j → (U i).mem (nth K l i) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨[], rfl, indep_nil, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ j ih =>
      intro hj
      obtain ⟨l, hl, hi, hU⟩ := ih (by omega)
      obtain ⟨x, hx, hns⟩ := exists_not_mem_span (U j) l (by have := h j (by omega); omega)
      rw [← hl] at hx hU
      obtain ⟨hi', hU'⟩ := select_step U l hi hU x hx hns
      refine ⟨l ++ [x], by rw [List.length_append, hl]; rfl, hi', fun i hij => hU' i ?_⟩
      rw [List.length_append, hl]; exact hij
  obtain ⟨l, hl, hi, hU⟩ := key m (Nat.le_refl m)
  exact ⟨l, hl, hi, hU⟩

/-- The refined selection of effective §1.1: if every `U i` has dimension `m - 1 ≥ 1` and some
    `U i0` with `i0 < m - 1` is not contained in `U (m-1)`, an independent transversal exists. -/
theorem transversal_of_distinct [FinDim K V] (U : Nat → Sub K V) (m : Nat) (hm : 2 ≤ m)
    (hdim : ∀ i, i < m → dim (U i) = m - 1) (i0 : Nat) (hi0 : i0 < m - 1)
    (hns0 : ¬ ∀ x, (U i0).mem x → (U (m - 1)).mem x) : Transversal U m := by
  have key : ∀ j, j ≤ m - 1 → ∃ l : List V, l.length = j ∧ Indep K l ∧
      (∀ i, i < j → (U i).mem (nth K l i)) ∧
      (i0 < j → ∃ z, InSpan K l z ∧ ¬ (U (m - 1)).mem z) := by
    intro j
    induction j with
    | zero =>
      exact fun _ => ⟨[], rfl, indep_nil, fun i hi => absurd hi (Nat.not_lt_zero i),
        fun h => absurd h (Nat.not_lt_zero i0)⟩
    | succ j ih =>
      intro hj
      have hj' : j ≤ m - 1 := Nat.le_of_succ_le hj
      have hjm1 : j < m - 1 := Nat.lt_of_succ_le hj
      have hjm : j < m := Nat.lt_of_lt_of_le hjm1 (Nat.sub_le m 1)
      have ih' := ih hj'
      obtain ⟨l, hl, hi, hU, hz⟩ := ih'
      have hdj : l.length < dim (U j) := by rw [hl, hdim j hjm]; exact hjm1
      -- choose the new vector; at the distinguished index also outside `U (m-1)`
      have hx : ∃ x, (U j).mem x ∧ ¬ InSpan K l x ∧ (j = i0 → ¬ (U (m - 1)).mem x) := by
        by_cases hj0 : j = i0
        · have hu := sub_union (U j) (Sub.span K l) (U (m - 1))
          apply Classical.byContradiction
          intro hno
          have hcover : ∀ x, (U j).mem x → (Sub.span K l).mem x ∨ (U (m - 1)).mem x := by
            intro x hx
            apply Classical.byContradiction
            intro hn
            exact hno ⟨x, hx, fun hs => hn (Or.inl hs), fun _ hm' => hn (Or.inr hm')⟩
          rcases hu hcover with h1 | h1
          · have := dim_le_of_span (W := U j) (l := l) h1
            exact absurd (Nat.lt_of_lt_of_le hdj this) (Nat.lt_irrefl _)
          · rw [hj0] at h1; exact hns0 h1
        · obtain ⟨x, hxU, hxs⟩ := exists_not_mem_span (U j) l hdj
          exact ⟨x, hxU, hxs, fun h => absurd h hj0⟩
      obtain ⟨x, hxU, hxs, hx0⟩ := hx
      rw [← hl] at hxU hU
      obtain ⟨hi', hU'⟩ := select_step U l hi hU x hxU hxs
      refine ⟨l ++ [x], by rw [List.length_append, hl]; rfl, hi',
        fun i hij => hU' i (by rw [List.length_append, hl]; exact hij), ?_⟩
      intro hlt
      by_cases hj0 : j = i0
      · exact ⟨x, span_mem (List.mem_append_right l (List.mem_singleton_self x)), hx0 hj0⟩
      · obtain ⟨z, hzs, hzU⟩ := hz (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) (fun e => hj0 e.symm))
        exact ⟨z, span_append_left [x] hzs, hzU⟩
  obtain ⟨l, hl, hi, hU, hz⟩ := key (m - 1) (Nat.le_refl _)
  obtain ⟨z, hzs, hzU⟩ := hz hi0
  -- the last space is not contained in the span of the others
  have hlast : ∃ x, (U (m - 1)).mem x ∧ ¬ InSpan K l x := by
    apply Classical.byContradiction
    intro hno
    have hsub : ∀ x, (U (m - 1)).mem x → (Sub.span K l).mem x := by
      intro x hx
      apply Classical.byContradiction
      intro hn
      exact hno ⟨x, hx, hn⟩
    have hd : dim (Sub.span K l) ≤ dim (U (m - 1)) := by
      have h1 : dim (Sub.span K l) ≤ l.length := dim_le_of_span (fun x hx => hx)
      rw [hdim (m - 1) (by omega)]
      omega
    exact hzU (sub_of_le_dim hsub hd z hzs)
  obtain ⟨x, hxU, hxs⟩ := hlast
  rw [← hl] at hxU hU
  obtain ⟨hi', hU'⟩ := select_step U l hi hU x hxU hxs
  refine ⟨l ++ [x], by rw [List.length_append, hl]; simp; omega, hi', fun i him => hU' i ?_⟩
  rw [List.length_append, hl]; simp; omega

/-- **The Albanese rank bound of effective §1.1.** Let `U 0, …, U (m-1)` be subspaces of a
    finitely generated space, all of dimension `r`. If no independent transversal exists, and the
    `U i` are not all equal when `r ≥ 1`, then `r ≤ m - 2`. -/
theorem rank_bound [FinDim K V] (U : Nat → Sub K V) (m r : Nat)
    (hdim : ∀ i, i < m → dim (U i) = r) (hno : ¬ Transversal U m)
    (hne : 1 ≤ r → ∃ i, i < m ∧ ∃ j, j < m ∧ ¬ ∀ x, (U i).mem x → (U j).mem x) :
    r ≤ m - 2 := by
  have hlt : r < m := by
    apply Classical.byContradiction
    intro hge
    exact hno (transversal_of_large U m (fun i hi => by rw [hdim i hi]; omega))
  apply Classical.byContradiction
  intro hgt
  have hr : r = m - 1 := by omega
  have hr1 : 1 ≤ r := by omega
  have hm : 2 ≤ m := by omega
  have hdim' : ∀ i, i < m → dim (U i) = m - 1 := fun i hi => by rw [hdim i hi, hr]
  obtain ⟨i, hi, j, hj, hij⟩ := hne hr1
  -- find an index below `m - 1` whose space is not inside the last one
  have heq : ∀ a, a < m → (∀ x, (U a).mem x → (U (m - 1)).mem x) →
      ∀ x, (U (m - 1)).mem x → (U a).mem x := by
    intro a ha hsub
    exact sub_of_le_dim hsub (by rw [hdim' a ha, hdim' (m - 1) (by omega)]; exact Nat.le_refl _)
  have hfind : ∃ i0, i0 < m - 1 ∧ ¬ ∀ x, (U i0).mem x → (U (m - 1)).mem x := by
    by_cases hi_last : ∀ x, (U i).mem x → (U (m - 1)).mem x
    · -- then `U j` is not inside `U (m-1)`, else `U (m-1) ⊆ U j` and `U i ⊆ U j`
      have hj_not : ¬ ∀ x, (U j).mem x → (U (m - 1)).mem x := by
        intro hj_last
        exact hij (fun x hx => heq j hj hj_last x (hi_last x hx))
      have hjm : j ≠ m - 1 := by
        intro e; rw [e] at hj_not; exact hj_not (fun x hx => hx)
      exact ⟨j, by omega, hj_not⟩
    · have him : i ≠ m - 1 := by
        intro e; rw [e] at hi_last; exact hi_last (fun x hx => hx)
      exact ⟨i, by omega, hi_last⟩
  obtain ⟨i0, hi0, hns0⟩ := hfind
  exact hno (transversal_of_distinct U m hm hdim' i0 hi0 hns0)

end Rank

end TermLin
