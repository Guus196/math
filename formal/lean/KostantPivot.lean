import KostantRootCount
import KostantReduction

namespace EhrhartCells.TypeA.Kostant

structure ShiftedStep (n : Nat) where
  step : OrientedStep n
  shift : Lattice n

def walkTerms (p : Lattice n) : List (OrientedStep n) → List (ShiftedStep n)
  | [] => []
  | s :: rest => ⟨s, s.shift p⟩ :: walkTerms (add p s.weight) rest

theorem walkTerms_member {p : Lattice n} {steps : List (OrientedStep n)} {t : ShiftedStep n}
    (h : t ∈ walkTerms p steps) : t.step ∈ steps := by
  induction steps generalizing p with
  | nil => simp [walkTerms] at h
  | cons s rest ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih tail)

theorem walkDifferences_as_sum (p : Lattice n) (f : Coeff n) (v : Lattice n)
    (steps : List (OrientedStep n)) :
    walkDifferences p f v steps =
      ((walkTerms p steps).map (fun t => t.step.sign * T t.shift (D t.step.root.vector f) v)).sum := by
  induction steps generalizing p with
  | nil => rfl
  | cons s rest ih => simp only [walkDifferences, walkTerms, List.map_cons, List.sum_cons, ih]

structure PivotCycle (n : Nat) where
  pivot : OrientedStep n
  trail : List (OrientedStep n)
  pivot_fresh : pivot.root ∉ trail.map OrientedStep.root
  closed : walkEnd zero (pivot :: trail) = zero

def PivotCycle.present (c : PivotCycle n) (roots : List (Root n)) : Prop :=
  c.pivot.root ∈ roots ∧ ∀ s ∈ c.trail, s.root ∈ roots

def PivotCycle.pivotShift (c : PivotCycle n) : Lattice n := c.pivot.shift zero

def PivotCycle.otherTerms (c : PivotCycle n) : List (ShiftedStep n) :=
  walkTerms (add zero c.pivot.weight) c.trail

def PivotCycle.branch (c : PivotCycle n) (roots : List (Root n)) (t : ShiftedStep n) :
    Fraction n :=
  ⟨-c.pivot.sign * t.step.sign, sub t.shift c.pivotShift,
    c.pivot.root :: roots.erase t.step.root⟩

def PivotCycle.branches (c : PivotCycle n) (roots : List (Root n)) : List (Fraction n) :=
  c.otherTerms.map (c.branch roots)

theorem difference_erase (roots : List (Root n)) (a : Root n) (ha : a ∈ roots) :
    D a.vector (coefficient roots) = coefficient (roots.erase a) := by
  rw [coefficient_perm (List.perm_cons_erase ha)]
  exact D_S (root_positive a) (coefficient_below _)

private theorem D_map_sum (a : Lattice n) (xs : List α) (f : α → Coeff n) (v : Lattice n) :
    D a (fun w => (xs.map (fun x => f x w)).sum) v =
      (xs.map (fun x => D a (f x) v)).sum :=
  (sum_map_sub xs (fun x => f x v) (fun x => f x (sub v a))).symm

private theorem D_signed_translate (a b : Lattice n) (z : Int) (f : Coeff n) (v : Lattice n) :
    D a (fun w => z * T b f w) v = z * T b (D a f) v := by
  change z * T b f v - z * T b f (sub v a) = _
  rw [← Int.mul_sub]
  exact congrArg (z * ·) (congrFun (D_T a b f) v)

private theorem translate_at_add (a b : Lattice n) (f : Coeff n) (v : Lattice n) :
    T b f (add a v) = T (sub b a) f v := by
  unfold T
  congr 1
  funext i
  simp only [add, sub]
  omega

private theorem fractionSum_below (terms : List (Fraction n)) :
    ∃ B, VanishesBelow (grading n) B (fractionSum terms) := by
  induction terms with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons t ts ih =>
    obtain ⟨B, hb⟩ := ih
    let h := (grading n).height t.shift
    refine ⟨min h B, fun v hv => ?_⟩
    have ht := T_below (a := t.shift) (coefficient_below t.roots) v
    rw [Int.zero_add] at ht
    have p : T t.shift (coefficient t.roots) v = 0 := ht (Int.lt_of_lt_of_le hv (Int.min_le_left _ _))
    have q := hb v (Int.lt_of_lt_of_le hv (Int.min_le_right _ _))
    change t.sign * T t.shift (coefficient t.roots) v + fractionSum ts v = 0
    simp [p, q]

/-- One partial-fraction step for a fixed signed cycle and pivot.
    Each branch adds a pivot occurrence and removes one occurrence of
    the corresponding non-pivot edge. -/
theorem pivot_fraction_step (c : PivotCycle n) (roots : List (Root n)) (present : c.present roots) :
    coefficient roots = fractionSum (c.branches roots) := by
  obtain ⟨B, hB⟩ := fractionSum_below (c.branches roots)
  apply D_injective_below (B := min 0 B) (root_positive c.pivot.root)
    (fun v hv => coefficient_below roots v (Int.lt_of_lt_of_le hv (Int.min_le_left _ _)))
    (fun v hv => hB v (Int.lt_of_lt_of_le hv (Int.min_le_right _ _)))
  funext v
  let f := coefficient roots
  let a := c.pivot.root.vector
  let p := c.pivotShift
  have rel := closed_walk_relation (c.pivot :: c.trail) zero c.closed f (add p v)
  change c.pivot.sign * T p (D a f) (add p v) +
    walkDifferences (add zero c.pivot.weight) f (add p v) c.trail = 0 at rel
  have cancel : T p (D a f) (add p v) = D a f v := congrArg (D a f) (add_sub_cancel p v)
  rw [cancel, walkDifferences_as_sum] at rel
  change c.pivot.sign * D a f v +
    (c.otherTerms.map (fun t => t.step.sign * T t.shift (D t.step.root.vector f) (add p v))).sum = 0 at rel
  change D a f v = D a (fun w => ((c.branches roots).map (fun t => t.value w)).sum) v
  rw [D_map_sum]
  unfold PivotCycle.branches
  rw [List.map_map]
  have evaluation (t : ShiftedStep n) (ht : t ∈ c.otherTerms) :
      D a (c.branch roots t).value v =
        -c.pivot.sign * (t.step.sign * T t.shift (D t.step.root.vector f) (add p v)) := by
    have hmem := present.2 t.step (walkTerms_member ht)
    change D a (fun w => (-c.pivot.sign * t.step.sign) *
      T (sub t.shift p) (coefficient (c.pivot.root :: roots.erase t.step.root)) w) v = _
    rw [D_signed_translate, show D a (coefficient (c.pivot.root :: roots.erase t.step.root)) =
      coefficient (roots.erase t.step.root) from D_S (root_positive c.pivot.root) (coefficient_below _)]
    rw [translate_at_add, difference_erase roots t.step.root hmem, Int.mul_assoc]
  change D a f v = (c.otherTerms.map (fun t => D a (c.branch roots t).value v)).sum
  rw [List.map_congr_left (fun t ht => evaluation t ht), sum_map_mul]
  cases h : c.pivot.forward <;> simp [OrientedStep.sign, h] at rel ⊢ <;> omega

def Fraction.compose (outer inner : Fraction n) : Fraction n :=
  ⟨outer.sign * inner.sign, add outer.shift inner.shift, inner.roots⟩

theorem Fraction.compose_value (outer inner : Fraction n) (v : Lattice n) :
    (outer.compose inner).value v = outer.sign * inner.value (sub v outer.shift) := by
  simp [Fraction.value, Fraction.compose, sub_sub, Int.mul_assoc]

private theorem fractionSum_compose (outer : Fraction n) (xs : List (Fraction n)) (v : Lattice n) :
    fractionSum (xs.map (Fraction.compose outer)) v = outer.sign * fractionSum xs (sub v outer.shift) := by
  unfold fractionSum
  rw [List.map_map, ← sum_map_mul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  exact Fraction.compose_value outer t v

theorem substitute_fractions (terms : List (Fraction n)) (P : List (Root n) → Prop)
    (expandTerm : ∀ t ∈ terms, ∃ ts : List (Fraction n), (∀ u ∈ ts, P u.roots) ∧
      ∀ v, coefficient t.roots v = fractionSum ts v) :
    ∃ ts : List (Fraction n), (∀ u ∈ ts, P u.roots) ∧ ∀ v, fractionSum terms v = fractionSum ts v := by
  induction terms with
  | nil => exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), fun _ => rfl⟩
  | cons t ts ih =>
    obtain ⟨xs, px, ex⟩ := expandTerm t (by simp)
    obtain ⟨ys, py, ey⟩ := ih (fun q hq => expandTerm q (List.mem_cons_of_mem _ hq))
    refine ⟨xs.map (Fraction.compose t) ++ ys, ?_, ?_⟩
    · intro u hu
      rcases List.mem_append.mp hu with left | right
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp left
        exact px x hx
      · exact py u right
    · intro v
      rw [fractionSum_append, fractionSum_compose]
      change t.sign * coefficient t.roots (sub v t.shift) + fractionSum ts v = _
      rw [ex, ey]

theorem fractionSum_identity (roots : List (Root n)) (v : Lattice n) :
    fractionSum [⟨1, zero, roots⟩] v = coefficient roots v := by
  have subZero : sub v zero = v := by funext i; simp [sub, zero]
  simp [fractionSum, Fraction.value, subZero]

def PivotCycle.occurrences (c : PivotCycle n) (roots : List (Root n)) : Nat :=
  roots.countP (fun a => decide (a ∈ c.trail.map OrientedStep.root))

theorem PivotCycle.branch_decreases (c : PivotCycle n) (roots : List (Root n))
    (present : c.present roots) (t : ShiftedStep n) (ht : t ∈ c.otherTerms) :
    c.occurrences (c.branch roots t).roots < c.occurrences roots := by
  have hroot := present.2 _ (walkTerms_member ht)
  have perm := List.perm_cons_erase hroot
  let p := fun a => decide (a ∈ c.trail.map OrientedStep.root)
  have move := perm.countP_eq p
  have trail : t.step.root ∈ c.trail.map OrientedStep.root := List.mem_map_of_mem (walkTerms_member ht)
  have yes : p t.step.root := decide_eq_true trail
  have no : ¬ p c.pivot.root := fun h => c.pivot_fresh (of_decide_eq_true h)
  change (c.pivot.root :: roots.erase t.step.root).countP p < roots.countP p
  rw [List.countP_cons_of_neg no, move, List.countP_cons_of_pos yes]
  omega

theorem PivotCycle.branch_subsets (c : PivotCycle n) (roots : List (Root n))
    (present : c.present roots) (t : ShiftedStep n) (ht : t ∈ c.otherTerms) :
    (c.branch roots t).roots ⊆ roots ∧ (c.branch roots t).roots.length = roots.length := by
  constructor
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | tail
    · exact present.1
    · exact List.erase_subset tail
  · exact (List.perm_cons_erase (present.2 _ (walkTerms_member ht))).length_eq.symm

/-- Keep the same pivot until some cycle edge has no remaining occurrences. -/
theorem PivotCycle.exhaust (c : PivotCycle n) (roots : List (Root n)) :
    ∃ terms : List (Fraction n),
      (∀ t ∈ terms, t.roots ⊆ roots ∧ t.roots.length = roots.length ∧ ¬ c.present t.roots) ∧
      ∀ v, coefficient roots v = fractionSum terms v := by
  classical
  have go (k : Nat) : ∀ roots : List (Root n), c.occurrences roots = k →
      ∃ terms : List (Fraction n),
        (∀ t ∈ terms, t.roots ⊆ roots ∧ t.roots.length = roots.length ∧ ¬ c.present t.roots) ∧
        ∀ v, coefficient roots v = fractionSum terms v := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro roots hk
      by_cases hp : c.present roots
      · obtain ⟨ts, p, e⟩ := substitute_fractions (c.branches roots)
          (fun support => support ⊆ roots ∧ support.length = roots.length ∧ ¬ c.present support)
          (fun t ht => by
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
            have smaller := c.branch_decreases roots hp s hs
            rw [hk] at smaller
            obtain ⟨pieces, p, e⟩ := ih _ smaller (c.branch roots s).roots rfl
            have ⟨sub, len⟩ := c.branch_subsets roots hp s hs
            exact ⟨pieces, fun q hq => ⟨fun _ h => sub ((p q hq).1 h),
              (p q hq).2.1.trans len, (p q hq).2.2⟩, e⟩)
        exact ⟨ts, p, fun v => (congrFun (pivot_fraction_step c roots hp) v).trans (e v)⟩
      · refine ⟨[⟨1, zero, roots⟩], ?_, fun v => (fractionSum_identity roots v).symm⟩
        intro t ht
        obtain rfl := List.mem_singleton.mp ht
        exact ⟨fun _ h => h, rfl, hp⟩
  exact go (c.occurrences roots) roots rfl

def distinctRoots (roots : List (Root n)) : Nat :=
  (allRoots n).countP (fun a => decide (a ∈ roots))

theorem distinctRoots_strict {as bs : List (Root n)} (sub : as ⊆ bs)
    (removed : ∃ a ∈ bs, a ∉ as) : distinctRoots as < distinctRoots bs := by
  obtain ⟨a, present, absent⟩ := removed
  let p := fun a => decide (a ∈ as)
  let q := fun a => decide (a ∈ bs)
  let all := allRoots n
  have perm := List.perm_cons_erase (allRoots_complete a)
  have hp := perm.countP_eq p
  have hq := perm.countP_eq q
  have le : (all.erase a).countP p ≤ (all.erase a).countP q :=
    List.countP_mono_left (fun x _ hx => decide_eq_true (sub (of_decide_eq_true hx)))
  have ap : ¬ p a := fun h => absent (of_decide_eq_true h)
  have aq : q a := decide_eq_true present
  rw [List.countP_cons_of_neg ap] at hp
  rw [List.countP_cons_of_pos aq] at hq
  change all.countP p < all.countP q
  change all.countP p = (all.erase a).countP p at hp
  change all.countP q = (all.erase a).countP q + 1 at hq
  omega

theorem PivotCycle.exhaust_strict (c : PivotCycle n) (roots : List (Root n))
    (present : c.present roots) :
    ∃ terms : List (Fraction n),
      (∀ t ∈ terms, t.roots.length = roots.length ∧ distinctRoots t.roots < distinctRoots roots) ∧
      ∀ v, coefficient roots v = fractionSum terms v := by
  classical
  obtain ⟨ts, h, eq⟩ := c.exhaust roots
  refine ⟨ts, fun t ht => ?_, eq⟩
  obtain ⟨sub, len, absent⟩ := h t ht
  refine ⟨len, distinctRoots_strict sub ?_⟩
  apply Classical.byContradiction
  intro notRemoved
  have keep : roots ⊆ t.roots :=
    fun a ha => Classical.byContradiction fun ha' => notRemoved ⟨a, ha, ha'⟩
  exact absent ⟨keep present.1, fun s hs => keep (present.2 s hs)⟩

end EhrhartCells.TypeA.Kostant
