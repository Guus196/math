import PolyCone

/-!
# A signed pulling decomposition of the hive cone

No triangulation is used. For an occupied face `I` (a list of rhombus constraints
that are tight) choose the apex `v = apex occ` at the common grade `D`. Let `T` be
the rhombus constraints that are strict at `v`. A point `y` of the face at a
positive grade `t` either lies on the open ray through `v`, or it can be pushed
away from `v` until it first meets the facets in `T` of minimal ratio
`rh y e / rh v e`. Inclusion-exclusion over the nonempty subsets of `T` gives

  `1 = [y on the ray] + Σ_{∅ ≠ J ⊆ T} (-1)^(|J|+1) [y in the pyramid over I ∪ J]`,

and each pyramid recurses into the smaller face `I ∪ J`. Every piece is a library
`HiveSimplex` with explicit integral coordinate forms. `chains_identity` states
the resulting identity pointwise, for every grade and every height function.
-/

namespace EhrhartCells.Poly

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR EhrhartCells.Simplicial

/-! ## Indicators, signs and list sums -/

open Classical in
noncomputable def hit (p : Prop) : Int := if p then 1 else 0

theorem hit_pos {p : Prop} (hp : p) : hit p = 1 := by
  unfold hit
  rw [if_pos hp]

theorem hit_neg {p : Prop} (hp : ¬ p) : hit p = 0 := by
  unfold hit
  rw [if_neg hp]

theorem hit_congr {p q : Prop} (same : p ↔ q) : hit p = hit q := by
  rw [propext same]

theorem hit_and (p q : Prop) : hit (p ∧ q) = hit p * hit q := by
  by_cases hp : p
  · by_cases hq : q
    · rw [hit_pos ⟨hp, hq⟩, hit_pos hp, hit_pos hq, Int.mul_one]
    · rw [hit_neg (fun both : p ∧ q => hq both.2), hit_pos hp, hit_neg hq, Int.mul_zero]
  · rw [hit_neg (fun both : p ∧ q => hp both.1), hit_neg hp, Int.zero_mul]

theorem hit_not (p : Prop) : hit (¬ p) = 1 - hit p := by
  by_cases hp : p
  · rw [hit_neg (fun np : ¬ p => np hp), hit_pos hp]
    omega
  · rw [hit_pos hp, hit_neg hp]
    omega

def altSign : Nat → Int
  | 0 => 1
  | k + 1 => -altSign k

theorem sum_map_mul {α : Type} (c : Int) (xs : List α) (f : α → Int) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem sum_map_add {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum_map_zero {α : Type} (xs : List α) : (xs.map (fun _ => (0 : Int))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.add_zero]

theorem sum_map_one {α : Type} (xs : List α) :
    (xs.map (fun _ => (1 : Int))).sum = (xs.length : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
    omega

theorem sum_map_congr {α : Type} (xs : List α) {f g : α → Int} (same : ∀ x, f x = g x) :
    (xs.map f).sum = (xs.map g).sum := by
  rw [show f = g from funext same]

theorem sum_map_congr_mem {α : Type} : ∀ (xs : List α) {f g : α → Int},
    (∀ x ∈ xs, f x = g x) → (xs.map f).sum = (xs.map g).sum
  | [], _, _, _ => rfl
  | x :: xs, f, g, same => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, same x List.mem_cons_self,
      sum_map_congr_mem xs (fun y mem => same y (List.mem_cons_of_mem _ mem))]

theorem sum_flatMap {α β : Type} (xs : List α) (g : α → List β) (φ : β → Int) :
    ((xs.flatMap g).map φ).sum = (xs.map (fun x => ((g x).map φ).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, sum_append_int, ih, List.map_cons, List.sum_cons]

theorem sum_comm {α β : Type} (xs : List α) (ys : List β) (g : α → β → Int) :
    (xs.map (fun x => (ys.map (fun y => g x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => g x y)).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (sum_map_zero ys).symm
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, sum_map_add]

/-! ## Inclusion-exclusion over sublists -/

theorem sum_subsetsOf_cons {α : Type} (a : α) (l : List α) (F : List α → Int) :
    ((subsetsOf (a :: l)).map F).sum =
      ((subsetsOf l).map F).sum + ((subsetsOf l).map (fun J => F (a :: J))).sum := by
  rw [subsetsOf, List.map_append, sum_append_int, List.map_map]
  rfl

theorem subsets_sum {α : Type} (P : α → Prop) : ∀ l : List α,
    ((subsetsOf l).map (fun J => altSign J.length * hit (∀ b ∈ J, P b))).sum =
      hit (∀ b ∈ l, ¬ P b)
  | [] => by
    have e1 : hit (∀ b ∈ ([] : List α), P b) = 1 := hit_pos (fun _ mem => nomatch mem)
    have e2 : hit (∀ b ∈ ([] : List α), ¬ P b) = 1 := hit_pos (fun _ mem => nomatch mem)
    simp only [subsetsOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_nil, altSign, e1, e2]
    omega
  | a :: l => by
    rw [sum_subsetsOf_cons, subsets_sum P l]
    have shifted : ∀ J : List α, altSign (a :: J).length * hit (∀ b ∈ a :: J, P b) =
        -hit (P a) * (altSign J.length * hit (∀ b ∈ J, P b)) := by
      intro J
      rw [List.length_cons, hit_congr List.forall_mem_cons, hit_and]
      show -altSign J.length * (hit (P a) * hit (∀ b ∈ J, P b)) = _
      rw [Int.neg_mul, Int.neg_mul, Int.mul_left_comm]
    rw [sum_map_congr _ shifted, sum_map_mul, subsets_sum P l, hit_congr List.forall_mem_cons,
      hit_and, hit_not, Int.sub_mul, Int.one_mul, Int.neg_mul]
    omega

def nonemptySubsets {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: l => (subsetsOf l).map (fun rest => (a, rest)) ++ nonemptySubsets l

/-- Inclusion-exclusion: the signed number of nonempty sublists all of whose
    entries satisfy `P` is one exactly when some entry satisfies `P`. -/
theorem incl_excl {α : Type} (P : α → Prop) : ∀ l : List α,
    ((nonemptySubsets l).map (fun J => altSign J.2.length * hit (P J.1 ∧ ∀ b ∈ J.2, P b))).sum =
      1 - hit (∀ b ∈ l, ¬ P b)
  | [] => by
    have e : hit (∀ b ∈ ([] : List α), ¬ P b) = 1 := hit_pos (fun _ mem => nomatch mem)
    rw [e]
    rfl
  | a :: l => by
    have first : (((subsetsOf l).map (fun rest => (a, rest))).map
          (fun J => altSign J.2.length * hit (P J.1 ∧ ∀ b ∈ J.2, P b))).sum =
        hit (P a) * hit (∀ b ∈ l, ¬ P b) := by
      rw [List.map_map, ← subsets_sum P l, ← sum_map_mul]
      apply sum_map_congr
      intro rest
      show altSign rest.length * hit (P a ∧ ∀ b ∈ rest, P b) = _
      rw [hit_and, Int.mul_left_comm]
    rw [nonemptySubsets, List.map_append, sum_append_int, first, incl_excl P l,
      hit_congr List.forall_mem_cons, hit_and, hit_not, Int.sub_mul, Int.one_mul]
    omega

/-! ## Finite lists and a minimizer of a ratio -/

theorem filter_length_le {α : Type} (p q : α → Bool) (sub : ∀ x, q x = true → p x = true) :
    ∀ l : List α, (l.filter q).length ≤ (l.filter p).length
  | [] => Nat.le_refl _
  | x :: l => by
    have ih := filter_length_le p q sub l
    simp only [List.filter_cons]
    by_cases hq : q x = true
    · rw [if_pos hq, if_pos (sub x hq)]
      simp only [List.length_cons]
      omega
    · rw [if_neg hq]
      by_cases hp : p x = true
      · rw [if_pos hp]
        simp only [List.length_cons]
        omega
      · rw [if_neg hp]
        exact ih

theorem filter_length_lt {α : Type} (p q : α → Bool) (sub : ∀ x, q x = true → p x = true) :
    ∀ (l : List α) (a : α), a ∈ l → p a = true → q a = false →
      (l.filter q).length < (l.filter p).length
  | [], _, mem, _, _ => nomatch mem
  | x :: l, a, mem, pa, qa => by
    simp only [List.filter_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [if_pos pa, if_neg (by simp [qa])]
      have := filter_length_le p q sub l
      simp only [List.length_cons]
      omega
    · have ih := filter_length_lt p q sub l a tail pa qa
      by_cases hq : q x = true
      · rw [if_pos hq, if_pos (sub x hq)]
        simp only [List.length_cons]
        omega
      · rw [if_neg hq]
        by_cases hp : p x = true
        · rw [if_pos hp]
          simp only [List.length_cons]
          omega
        · rw [if_neg hp]
          exact ih

theorem exists_min (ℓ A : Segment → Int) : ∀ T : List Segment, T ≠ [] → (∀ e ∈ T, 0 < A e) →
    ∃ a ∈ T, ∀ e ∈ T, ℓ a * A e ≤ A a * ℓ e
  | [], ne, _ => absurd rfl ne
  | x :: l, _, pos => by
    by_cases empty : l = []
    · subst empty
      refine ⟨x, List.mem_cons_self, fun e mem => ?_⟩
      rw [List.mem_singleton.mp mem]
      have := Int.mul_comm (ℓ x) (A x)
      omega
    · obtain ⟨m, mm, hm⟩ :=
        exists_min ℓ A l empty (fun e mem => pos e (List.mem_cons_of_mem _ mem))
      have Ax := pos x List.mem_cons_self
      have Am := pos m (List.mem_cons_of_mem _ mm)
      by_cases cmp : ℓ x * A m ≤ A x * ℓ m
      · refine ⟨x, List.mem_cons_self, fun e mem => ?_⟩
        rcases List.mem_cons.mp mem with same | tail
        · rw [same]
          have := Int.mul_comm (ℓ x) (A x)
          omega
        · have He := hm e tail
          have Ae := pos e (List.mem_cons_of_mem _ tail)
          apply Int.le_of_mul_le_mul_left _ Am
          have c1 := Int.mul_le_mul_of_nonneg_right cmp (Int.le_of_lt Ae)
          have c2 := Int.mul_le_mul_of_nonneg_left He (Int.le_of_lt Ax)
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at c1 c2 ⊢
          omega
      · refine ⟨m, List.mem_cons_of_mem _ mm, fun e mem => ?_⟩
        rcases List.mem_cons.mp mem with same | tail
        · rw [same, Int.mul_comm (ℓ m), Int.mul_comm (A m)]
          omega
        · exact hm e tail

theorem sumFin_pos : ∀ {k : Nat} (u : Fin (k + 1) → Int), (∀ i, 0 ≤ u i) →
    ∀ i, 0 < u i → 0 < sumFin u
  | 0, u, _, i, pos => by
    have zero : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst zero
    rw [sumFin_succ, sumFin_zero]
    omega
  | k + 1, u, nonneg, i, pos => by
    rw [sumFin_succ]
    have rest : 0 ≤ sumFin (fun m : Fin (k + 1) => u m.succ) :=
      sumFin_int_nonneg (fun m => nonneg m.succ)
    have head := nonneg 0
    revert pos
    refine Fin.cases ?_ (fun j => ?_) i
    · intro pos
      omega
    · intro pos
      have tail := sumFin_pos (fun m : Fin (k + 1) => u m.succ) (fun m => nonneg m.succ) j pos
      omega

theorem rh_proj (A l : Int) (x y : Height) (e : Segment) :
    rh (fun p => A * x p - l * y p) e = A * rh x e - l * rh y e := by
  simp only [rh, slack, Int.mul_add, Int.mul_sub] <;> omega

/-! ## Chains of coned simplices -/

section Pulling

variable {n : Nat} {h : Height}

/-- The rhombus constraints that are strict at the apex of an occupied face. -/
noncomputable def tList {I : List Segment} (occ : Occupied n h I) : List Segment :=
  (rhombi n).filter (fun e => decide (0 < rh (apex occ).val e))

theorem mem_tList {I : List Segment} {occ : Occupied n h I} {e : Segment} :
    e ∈ tList occ ↔ e ∈ rhombi n ∧ 0 < rh (apex occ).val e := by
  simp only [tList, List.mem_filter, decide_eq_true_eq]

theorem tList_pos {I : List Segment} {occ : Occupied n h I} (a : {e // e ∈ tList occ}) :
    0 < rh (apex occ).val a.val :=
  (mem_tList.mp a.property).2

theorem tList_rhombus {I : List Segment} {occ : Occupied n h I} (a : {e // e ∈ tList occ}) :
    a.val ∈ rhombi n :=
  (mem_tList.mp a.property).1

theorem tList_not_mem {I : List Segment} {occ : Occupied n h I} (a : {e // e ∈ tList occ}) :
    a.val ∉ I := by
  intro inI
  have zero := apex_face occ a.val (tList_rhombus a) inI
  have := tList_pos a
  omega

end Pulling

/-- A simplex at the common grade whose vertices lie in the face `I`, with a
    strictness pattern that has at least one strict coordinate. -/
structure Chain (n : Nat) (h : Height) (I : List Segment) where
  k : Nat
  simplex : HiveSimplex n h k (commonScale n h)
  strict : Fin (k + 1) → Bool
  someStrict : ∃ i, strict i = true
  inFace : ∀ m, Face n I (simplex.vertex m).val

section Pulling

variable {n : Nat} {h : Height}

/-- The open ray through the apex. -/
noncomputable def Chain.single {I : List Segment} (occ : Occupied n h I) : Chain n h I where
  k := 0
  simplex := Poly.single (apex occ) (commonScale_pos n h)
  strict := fun _ => true
  someStrict := ⟨0, rfl⟩
  inFace := fun _ => apex_face occ

theorem chain_tight {I : List Segment} {occ : Occupied n h I} (a : {e // e ∈ tList occ})
    (rest : List {e // e ∈ tList occ}) (c : Chain n h (I ++ a.val :: rest.map Subtype.val))
    (m : Fin (c.k + 1)) : rh (c.simplex.vertex m).val a.val = 0 :=
  c.inFace m a.val (tList_rhombus a) (List.mem_append_right _ List.mem_cons_self)

/-- The pyramid with apex `apex occ` over a chain of the smaller face. -/
noncomputable def Chain.cons {I : List Segment} (occ : Occupied n h I) (a : {e // e ∈ tList occ})
    (rest : List {e // e ∈ tList occ}) (c : Chain n h (I ++ a.val :: rest.map Subtype.val)) :
    Chain n h I where
  k := c.k + 1
  simplex := Poly.cons (apex occ) a.val c.simplex (tList_pos a) (chain_tight a rest c)
  strict := Fin.cases (motive := fun _ => Bool) false c.strict
  someStrict := by
    obtain ⟨i, hi⟩ := c.someStrict
    exact ⟨i.succ, hi⟩
  inFace := by
    intro m
    refine Fin.cases ?_ (fun j => ?_) m
    · exact apex_face occ
    · exact face_of_append (c.inFace j)

open Classical in
/-- The signed list of chains for the face `I`, with recursion fuel `f`. -/
noncomputable def chains (n : Nat) (h : Height) :
    Nat → (I : List Segment) → List (Int × Chain n h I)
  | 0, I => if occ : Occupied n h I then [(1, Chain.single occ)] else []
  | f + 1, I =>
    if occ : Occupied n h I then
      (1, Chain.single occ) :: (nonemptySubsets (tList occ).attach).flatMap (fun J =>
        (chains n h f (I ++ J.1.val :: J.2.map Subtype.val)).map
          (fun c => (altSign J.2.length * c.1, Chain.cons occ J.1 J.2 c.2)))
    else []

/-- The signed number of chains in a list that contain the point `(t, y)`. -/
noncomputable def signedHits {I : List Segment} (cs : List (Int × Chain n h I)) (t : Int)
    (y : Height) : Int :=
  (cs.map (fun c => c.1 * hit (c.2.simplex.Contains c.2.strict t y))).sum

theorem signedHits_nil {I : List Segment} (t : Int) (y : Height) :
    signedHits ([] : List (Int × Chain n h I)) t y = 0 := rfl

theorem signedHits_cons {I : List Segment} (s : Int) (c : Chain n h I)
    (cs : List (Int × Chain n h I)) (t : Int) (y : Height) :
    signedHits ((s, c) :: cs) t y = s * hit (c.simplex.Contains c.strict t y) + signedHits cs t y :=
  rfl

theorem signedHits_flatMap {I : List Segment} {β : Type} (xs : List β)
    (g : β → List (Int × Chain n h I)) (t : Int) (y : Height) :
    signedHits (xs.flatMap g) t y = (xs.map (fun x => signedHits (g x) t y)).sum := by
  unfold signedHits
  exact sum_flatMap xs g _

theorem Chain.single_contains_iff {I : List Segment} (occ : Occupied n h I) (t : Int) (y : Height) :
    (Chain.single occ).simplex.Contains (Chain.single occ).strict t y ↔
      (∀ p, (commonScale n h : Int) * y p = t * (apex occ).val p) ∧ 0 < t := by
  show (Poly.single (apex occ) (commonScale_pos n h)).Contains (fun _ => true) t y ↔ _
  rw [Poly.single_contains_iff]
  simp only [if_true]

theorem Chain.grade_pos {I : List Segment} (c : Chain n h I) {t : Int} {y : Height}
    (mem : c.simplex.Contains c.strict t y) : 0 < t := by
  obtain ⟨a, u, apos, grade, _, signs⟩ :=
    (c.simplex.contains_iff_representation c.strict t y).mp mem
  obtain ⟨i, hi⟩ := c.someStrict
  have nonneg (j : Fin (c.k + 1)) : 0 ≤ u j := by
    have s := signs j
    cases flag : c.strict j
    · simpa only [flag, Bool.false_eq_true, if_false] using s
    · simp only [flag, if_true] at s
      exact Int.le_of_lt s
  have posI : 0 < u i := by
    have s := signs i
    simp only [hi, if_true] at s
    exact s
  have total := sumFin_pos u nonneg i posI
  have Dpos : (0 : Int) < (commonScale n h : Int) := by
    have := commonScale_pos n h
    omega
  have prod : 0 < (commonScale n h : Int) * sumFin u := Int.mul_pos Dpos total
  rw [← grade] at prod
  refine Classical.byContradiction fun tpos => ?_
  have tle : t ≤ 0 := by omega
  have bound := Int.mul_le_mul_of_nonneg_left tle (Int.le_of_lt apos)
  rw [Int.mul_zero] at bound
  omega

/-- A list of chains of the face `I` misses every point outside the face. -/
theorem signedHits_outside {I : List Segment} (cs : List (Int × Chain n h I)) {t : Int}
    {y : Height} (outside : ¬ (0 < t ∧ InCone n h t y ∧ Face n I y)) : signedHits cs t y = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨s, c⟩ := c
    rw [signedHits_cons, ih]
    have miss : ¬ c.simplex.Contains c.strict t y := fun mem =>
      outside ⟨c.grade_pos mem, contains_inCone_face c.simplex c.inFace mem⟩
    rw [hit_neg miss, Int.mul_zero, Int.add_zero]

theorem occupied_of_point {I : List Segment} {t : Int} {y : Height} (tpos : 0 < t)
    (cone : InCone n h t y) (face : Face n I y) : Occupied n h I :=
  ⟨t.toNat, by omega, y, by rw [Int.toNat_of_nonneg (Int.le_of_lt tpos)]; exact cone, face⟩

/-- If every slack of `y` dominates the corresponding slack of the apex, then `y`
    lies on the ray through the apex. -/
theorem ray_of_dominated {I : List Segment} (occ : Occupied n h I) {t : Int} {y : Height}
    (cone : InCone n h t y)
    (dominated : ∀ e ∈ rhombi n, t * rh (apex occ).val e ≤ (commonScale n h : Int) * rh y e) :
    ∀ p, (commonScale n h : Int) * y p = t * (apex occ).val p := by
  have zc : InCone n h 0 (fun p => (commonScale n h : Int) * y p - t * (apex occ).val p) := by
    refine ⟨fun e mem => ?_, fun p out => ?_⟩
    · rw [rh_proj]
      have := dominated e mem
      omega
    · show (commonScale n h : Int) * y p - t * (apex occ).val p = 0 * h p
      have vb : (apex occ).val p = (commonScale n h : Int) * h p := (apex occ).property.2 p out
      rw [cone.2 p out, vb]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.zero_mul]
      omega
  intro p
  have := congrFun (inCone_zero zc) p
  simp only at this
  omega

/-! ## The number of constraints still free -/

def notIn (n : Nat) (I : List Segment) : Nat :=
  ((rhombi n).filter (fun e => !decide (e ∈ I))).length

theorem notIn_lt {I K : List Segment} {a : Segment} (ha : a ∈ rhombi n) (aI : a ∉ I)
    (aK : a ∈ K) : notIn n (I ++ K) < notIn n I := by
  unfold notIn
  refine filter_length_lt (fun e => !decide (e ∈ I)) (fun e => !decide (e ∈ I ++ K))
    (fun x hx => ?_) (rhombi n) a ha ?_ ?_
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hx ⊢
    exact fun xI => hx (List.mem_append_left _ xI)
  · simp [aI]
  · simp [aK]

theorem all_mem_of_notIn_zero {I : List Segment} (zero : notIn n I = 0) {e : Segment}
    (he : e ∈ rhombi n) : e ∈ I := by
  refine Classical.byContradiction fun eI => ?_
  have mem : e ∈ (rhombi n).filter (fun e => !decide (e ∈ I)) :=
    List.mem_filter.mpr ⟨he, by simp [eI]⟩
  have := List.length_pos_of_mem mem
  unfold notIn at zero
  omega

/-! ## Pushing a point away from the apex -/

noncomputable def pullGrade {I : List Segment} (occ : Occupied n h I) (t : Int) (y : Height)
    (a : Segment) : Int :=
  rh (apex occ).val a * t - rh y a * (commonScale n h : Int)

noncomputable def pullPoint {I : List Segment} (occ : Occupied n h I) (y : Height)
    (a : Segment) : Height :=
  fun p => rh (apex occ).val a * y p - rh y a * (apex occ).val p

theorem Chain.cons_contains_iff {I : List Segment} (occ : Occupied n h I)
    (a : {e // e ∈ tList occ}) (rest : List {e // e ∈ tList occ})
    (c : Chain n h (I ++ a.val :: rest.map Subtype.val)) (t : Int) (y : Height) :
    (Chain.cons occ a rest c).simplex.Contains (Chain.cons occ a rest c).strict t y ↔
      0 ≤ rh y a.val ∧
        c.simplex.Contains c.strict (pullGrade occ t y a.val) (pullPoint occ y a.val) :=
  Poly.cons_contains_iff (apex occ) a.val c.simplex (tList_pos a) (chain_tight a rest c) c.strict t y

theorem cons_hits {I : List Segment} (occ : Occupied n h I) (a : {e // e ∈ tList occ})
    (rest : List {e // e ∈ tList occ})
    (cs : List (Int × Chain n h (I ++ a.val :: rest.map Subtype.val))) (s t : Int) (y : Height)
    (ell : 0 ≤ rh y a.val) :
    signedHits (cs.map (fun c => (s * c.1, Chain.cons occ a rest c.2))) t y =
      s * signedHits cs (pullGrade occ t y a.val) (pullPoint occ y a.val) := by
  unfold signedHits
  rw [List.map_map, ← sum_map_mul]
  apply sum_map_congr
  intro c
  show s * c.1 * hit ((Chain.cons occ a rest c.2).simplex.Contains
      (Chain.cons occ a rest c.2).strict t y) =
    s * (c.1 * hit (c.2.simplex.Contains c.2.strict (pullGrade occ t y a.val)
      (pullPoint occ y a.val)))
  rw [hit_congr (Chain.cons_contains_iff occ a rest c.2 t y), hit_and, hit_pos ell, Int.one_mul,
    Int.mul_assoc]

theorem rh_pullPoint {I : List Segment} (occ : Occupied n h I) (y : Height) (a e : Segment) :
    rh (pullPoint occ y a) e = rh (apex occ).val a * rh y e - rh y a * rh (apex occ).val e :=
  rh_proj (rh (apex occ).val a) (rh y a) y (apex occ).val e

theorem pull_boundary {I : List Segment} (occ : Occupied n h I) {t : Int} {y : Height}
    (cone : InCone n h t y) (a : Segment) (p : Pt) (out : ¬ Interior n p) :
    pullPoint occ y a p = pullGrade occ t y a * h p := by
  have vb : (apex occ).val p = (commonScale n h : Int) * h p := (apex occ).property.2 p out
  show rh (apex occ).val a * y p - rh y a * (apex occ).val p =
    (rh (apex occ).val a * t - rh y a * (commonScale n h : Int)) * h p
  rw [cone.2 p out, vb]
  simp only [Int.sub_mul, Int.mul_assoc]

/-- The facets that a point reaches first are the minimizers of `rh y e / rh v e`. -/
def IsMinA {I : List Segment} (occ : Occupied n h I) (y : Height)
    (b : {e // e ∈ tList occ}) : Prop :=
  ∀ e ∈ tList occ, rh y b.val * rh (apex occ).val e ≤ rh (apex occ).val b.val * rh y e

theorem pull_inCone_iff {I : List Segment} (occ : Occupied n h I) {t : Int} {y : Height}
    (cone : InCone n h t y) (a : {e // e ∈ tList occ}) :
    InCone n h (pullGrade occ t y a.val) (pullPoint occ y a.val) ↔ IsMinA occ y a := by
  constructor
  · intro inC e he
    have := inC.1 e (mem_tList.mp he).1
    rw [rh_pullPoint] at this
    omega
  · intro isMin
    refine ⟨fun e mem => ?_, fun p out => pull_boundary occ cone a.val p out⟩
    rw [rh_pullPoint]
    by_cases pos : 0 < rh (apex occ).val e
    · have := isMin e (mem_tList.mpr ⟨mem, pos⟩)
      omega
    · have zero : rh (apex occ).val e = 0 := by
        have := (apex occ).property.1 e (mem_rhombi.mp mem)
        omega
      rw [zero, Int.mul_zero, Int.sub_zero]
      exact Int.mul_nonneg (Int.le_of_lt (tList_pos a)) (cone.1 e mem)

theorem pull_face_iff {I : List Segment} (occ : Occupied n h I) {y : Height}
    (face : Face n I y) (a : {e // e ∈ tList occ}) (rest : List {e // e ∈ tList occ}) :
    Face n (I ++ a.val :: rest.map Subtype.val) (pullPoint occ y a.val) ↔
      ∀ b ∈ rest, rh (pullPoint occ y a.val) b.val = 0 := by
  constructor
  · intro f b hb
    exact f b.val (tList_rhombus b)
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, hb, rfl⟩)))
  · intro f e mem inJ
    rcases List.mem_append.mp inJ with inI | inRest
    · simp only [rh_pullPoint, face e mem inI, apex_face occ e mem inI, Int.mul_zero,
        Int.sub_zero]
    · rcases List.mem_cons.mp inRest with same | inMap
      · rw [same, rh_pullPoint, Int.mul_comm, Int.sub_self]
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp inMap
        exact f b hb

theorem tie_iff {I : List Segment} (occ : Occupied n h I) (y : Height)
    (a b : {e // e ∈ tList occ}) (minA : IsMinA occ y a) :
    rh (pullPoint occ y a.val) b.val = 0 ↔ IsMinA occ y b := by
  rw [rh_pullPoint]
  have Aa := tList_pos a
  have Ab := tList_pos b
  constructor
  · intro tie e he
    have tie' : rh (apex occ).val a.val * rh y b.val = rh y a.val * rh (apex occ).val b.val := by
      omega
    apply Int.le_of_mul_le_mul_left _ Aa
    have step := Int.mul_le_mul_of_nonneg_left (minA e he) (Int.le_of_lt Ab)
    calc rh (apex occ).val a.val * (rh y b.val * rh (apex occ).val e)
        = (rh (apex occ).val a.val * rh y b.val) * rh (apex occ).val e :=
          (Int.mul_assoc _ _ _).symm
      _ = (rh y a.val * rh (apex occ).val b.val) * rh (apex occ).val e := by rw [tie']
      _ = rh (apex occ).val b.val * (rh y a.val * rh (apex occ).val e) := by ac_rfl
      _ ≤ rh (apex occ).val b.val * (rh (apex occ).val a.val * rh y e) := step
      _ = rh (apex occ).val a.val * (rh (apex occ).val b.val * rh y e) :=
          Int.mul_left_comm _ _ _
  · intro minB
    have m1 := minA b.val b.property
    have m2 := minB a.val a.property
    simp only [Int.mul_comm] at m1 m2 ⊢
    omega

theorem pull_grade_pos {I : List Segment} (occ : Occupied n h I) {t : Int} {y : Height}
    (cone : InCone n h t y)
    (notRay : ¬ ∀ p, (commonScale n h : Int) * y p = t * (apex occ).val p)
    (a : {e // e ∈ tList occ}) (minA : IsMinA occ y a) : 0 < pullGrade occ t y a.val := by
  refine Classical.byContradiction fun nonpos => notRay (ray_of_dominated occ cone fun e mem => ?_)
  have Aa := tList_pos a
  have Dnn : (0 : Int) ≤ (commonScale n h : Int) := Int.ofNat_nonneg _
  have le : rh (apex occ).val a.val * t ≤ rh y a.val * (commonScale n h : Int) := by
    unfold pullGrade at nonpos
    omega
  by_cases pos : 0 < rh (apex occ).val e
  · have minE := minA e (mem_tList.mpr ⟨mem, pos⟩)
    apply Int.le_of_mul_le_mul_left _ Aa
    have m1 := Int.mul_le_mul_of_nonneg_right le (Int.le_of_lt pos)
    have m2 := Int.mul_le_mul_of_nonneg_right minE Dnn
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at m1 m2 ⊢
    omega
  · have zero : rh (apex occ).val e = 0 := by
      have := (apex occ).property.1 e (mem_rhombi.mp mem)
      omega
    rw [zero, Int.mul_zero]
    exact Int.mul_nonneg Dnn (cone.1 e mem)

theorem pull_grade_ray {I : List Segment} (occ : Occupied n h I) {t : Int} {y : Height}
    (ray : ∀ p, (commonScale n h : Int) * y p = t * (apex occ).val p) (a : Segment) :
    ¬ 0 < pullGrade occ t y a := by
  intro pos
  have both := congrArg (fun z : Height => rh z a) (funext ray)
  simp only [rh_smul] at both
  have Dpos : (0 : Int) < (commonScale n h : Int) := by
    have := commonScale_pos n h
    omega
  have prod := Int.mul_pos Dpos pos
  unfold pullGrade at prod
  have m := congrArg (· * (commonScale n h : Int)) both
  simp only [Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at prod m
  omega

/-- The condition under which a pyramid over the face `I ∪ J` contains the point. -/
def PullQ {I : List Segment} (occ : Occupied n h I) (t : Int) (y : Height)
    (J : {e // e ∈ tList occ} × List {e // e ∈ tList occ}) : Prop :=
  0 < pullGrade occ t y J.1.val ∧
    InCone n h (pullGrade occ t y J.1.val) (pullPoint occ y J.1.val) ∧
    Face n (I ++ J.1.val :: J.2.map Subtype.val) (pullPoint occ y J.1.val)

theorem pullQ_iff {I : List Segment} (occ : Occupied n h I) {t : Int} {y : Height}
    (cone : InCone n h t y) (face : Face n I y)
    (notRay : ¬ ∀ p, (commonScale n h : Int) * y p = t * (apex occ).val p)
    (J : {e // e ∈ tList occ} × List {e // e ∈ tList occ}) :
    PullQ occ t y J ↔ IsMinA occ y J.1 ∧ ∀ b ∈ J.2, IsMinA occ y b := by
  unfold PullQ
  rw [pull_inCone_iff occ cone J.1, pull_face_iff occ face J.1 J.2]
  constructor
  · rintro ⟨_, minA, ties⟩
    exact ⟨minA, fun b hb => (tie_iff occ y J.1 b minA).mp (ties b hb)⟩
  · rintro ⟨minA, minRest⟩
    exact ⟨pull_grade_pos occ cone notRay J.1 minA, minA,
      fun b hb => (tie_iff occ y J.1 b minA).mpr (minRest b hb)⟩

theorem exists_minA {I : List Segment} (occ : Occupied n h I) {t : Int} {y : Height}
    (cone : InCone n h t y)
    (notRay : ¬ ∀ p, (commonScale n h : Int) * y p = t * (apex occ).val p) :
    ∃ b ∈ (tList occ).attach, IsMinA occ y b := by
  have nonempty : tList occ ≠ [] := by
    intro empty
    apply notRay
    refine ray_of_dominated occ cone fun e mem => ?_
    have zero : rh (apex occ).val e = 0 := by
      have nonneg := (apex occ).property.1 e (mem_rhombi.mp mem)
      refine Classical.byContradiction fun ne => ?_
      have inT : e ∈ tList occ := mem_tList.mpr ⟨mem, by omega⟩
      rw [empty] at inT
      exact nomatch inT
    rw [zero, Int.mul_zero]
    exact Int.mul_nonneg (Int.ofNat_nonneg _) (cone.1 e mem)
  obtain ⟨a, mem, least⟩ := exists_min (fun e => rh y e) (fun e => rh (apex occ).val e)
    (tList occ) nonempty (fun e he => (mem_tList.mp he).2)
  exact ⟨⟨a, mem⟩, List.mem_attach _ _, least⟩

/-! ## The pointwise identity -/

/-- For every fuel bound, face, grade and height function, the signed number of
    chains containing `(t, y)` is one if `y` is a point of the face at a positive
    grade, and zero otherwise. -/
theorem chains_identity : ∀ (f : Nat) (I : List Segment), notIn n I ≤ f →
    ∀ (t : Int) (y : Height),
      signedHits (chains n h f I) t y = hit (0 < t ∧ InCone n h t y ∧ Face n I y) := by
  intro f
  induction f with
  | zero =>
    intro I fuel t y
    by_cases inside : 0 < t ∧ InCone n h t y ∧ Face n I y
    · rw [hit_pos inside]
      obtain ⟨tpos, cone, face⟩ := inside
      have occ := occupied_of_point tpos cone face
      have ray : ∀ p, (commonScale n h : Int) * y p = t * (apex occ).val p := by
        refine ray_of_dominated occ cone fun e mem => ?_
        have inI := all_mem_of_notIn_zero (Nat.le_zero.mp fuel) mem
        rw [face e mem inI, apex_face occ e mem inI, Int.mul_zero, Int.mul_zero]
        exact Int.le_refl 0
      rw [chains, dif_pos occ, signedHits_cons, signedHits_nil,
        hit_pos ((Chain.single_contains_iff occ t y).mpr ⟨ray, tpos⟩)]
      omega
    · rw [hit_neg inside]
      exact signedHits_outside _ inside
  | succ f ih =>
    intro I fuel t y
    by_cases inside : 0 < t ∧ InCone n h t y ∧ Face n I y
    · rw [hit_pos inside]
      obtain ⟨tpos, cone, face⟩ := inside
      have occ := occupied_of_point tpos cone face
      have step : ∀ J : {e // e ∈ tList occ} × List {e // e ∈ tList occ},
          signedHits ((chains n h f (I ++ J.1.val :: J.2.map Subtype.val)).map
            (fun c => (altSign J.2.length * c.1, Chain.cons occ J.1 J.2 c.2))) t y =
          altSign J.2.length * hit (PullQ occ t y J) := by
        intro J
        have fuelJ : notIn n (I ++ J.1.val :: J.2.map Subtype.val) ≤ f := by
          have := notIn_lt (n := n) (I := I) (K := J.1.val :: J.2.map Subtype.val)
            (tList_rhombus J.1) (tList_not_mem J.1) List.mem_cons_self
          omega
        unfold PullQ
        rw [cons_hits occ J.1 J.2 _ _ t y (cone.1 _ (tList_rhombus J.1)), ih _ fuelJ]
      rw [chains, dif_pos occ, signedHits_cons, signedHits_flatMap, sum_map_congr _ step]
      by_cases ray : ∀ p, (commonScale n h : Int) * y p = t * (apex occ).val p
      · have zeroQ : ∀ J : {e // e ∈ tList occ} × List {e // e ∈ tList occ},
            altSign J.2.length * hit (PullQ occ t y J) = 0 := fun J => by
          rw [hit_neg (p := PullQ occ t y J) (fun q => pull_grade_ray occ ray J.1.val q.1),
            Int.mul_zero]
        rw [sum_map_congr _ zeroQ, sum_map_zero,
          hit_pos ((Chain.single_contains_iff occ t y).mpr ⟨ray, tpos⟩)]
        omega
      · have sameQ : ∀ J : {e // e ∈ tList occ} × List {e // e ∈ tList occ},
            altSign J.2.length * hit (PullQ occ t y J) =
              altSign J.2.length * hit (IsMinA occ y J.1 ∧ ∀ b ∈ J.2, IsMinA occ y b) :=
          fun J => by rw [hit_congr (pullQ_iff occ cone face ray J)]
        obtain ⟨b, mem, isMin⟩ := exists_minA occ cone ray
        rw [sum_map_congr _ sameQ, incl_excl (IsMinA occ y),
          hit_neg (p := ∀ b ∈ (tList occ).attach, ¬ IsMinA occ y b)
            (fun all => all b mem isMin),
          hit_neg (p := (Chain.single occ).simplex.Contains (Chain.single occ).strict t y)
            (fun inRay => ray ((Chain.single_contains_iff occ t y).mp inRay).1)]
        omega
    · rw [hit_neg inside]
      exact signedHits_outside _ inside

/-- The top level list starts with the open apex ray, and every later chain is a
    pyramid whose apex coordinate is closed. -/
theorem chains_head {I : List Segment} (f : Nat) (occ : Occupied n h I) :
    ∃ rest, chains n h f I = (1, Chain.single occ) :: rest ∧
      ∀ c ∈ rest, c.2.strict 0 = false := by
  cases f with
  | zero =>
    rw [chains, dif_pos occ]
    exact ⟨[], rfl, fun _ mem => nomatch mem⟩
  | succ f =>
    rw [chains, dif_pos occ]
    refine ⟨_, rfl, fun c mem => ?_⟩
    obtain ⟨J, _, memJ⟩ := List.mem_flatMap.mp mem
    obtain ⟨c', _, rfl⟩ := List.mem_map.mp memJ
    rfl

end Pulling

end EhrhartCells.Poly

#print axioms EhrhartCells.Poly.incl_excl
#print axioms EhrhartCells.Poly.exists_min
#print axioms EhrhartCells.Poly.pullQ_iff
#print axioms EhrhartCells.Poly.chains_identity
#print axioms EhrhartCells.Poly.chains_head
