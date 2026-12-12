import HiveSimplicialExact
import PolyShift

/-!
# The homogenized hive cone, its faces, and simplices built by coning

* `rhombi n` lists exactly the rhombus constraints of `Feasible n`.
* `InCone n h t y`: `y` satisfies every rhombus inequality and has rim `t * h`,
  for an integral grade `t`. At natural grades this is `Fiber n h t`.
* `Face n I y`: every listed constraint in `I` is tight at `y`.
* `commonScale n h`: one positive grade at which every occupied face has a point.
* `cons v L S`: the library `HiveSimplex` obtained by adding an apex `v` to `S`,
  when the constraint `L` is strict at `v` and tight at every vertex of `S`.
  Its barycentric forms are explicit integral combinations, so no linear
  algebra is needed. `cons_contains_iff` reduces membership to the base simplex.
-/

namespace EhrhartCells.Poly

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR EhrhartCells.Simplicial

/-! ## Rhombus constraints -/

def insideB (n : Nat) (p : Pt) : Bool :=
  decide (0 ≤ p.1) && decide (0 ≤ p.2) && decide (p.1 + p.2 ≤ (n : Int))

theorem insideB_iff {n : Nat} {p : Pt} : insideB n p = true ↔ Inside n p := by
  simp only [insideB, Bool.and_eq_true, decide_eq_true_eq, Inside, and_assoc]

def domainB (n : Nat) (e : Segment) : Bool :=
  insideB n e.src && insideB n e.dst && insideB n e.tips.1 && insideB n e.tips.2

theorem domainB_iff {n : Nat} {e : Segment} :
    domainB n e = true ↔ DomainRhombus (Inside n) e := by
  simp only [domainB, Bool.and_eq_true, insideB_iff, DomainRhombus, and_assoc]

def rhombi (n : Nat) : List Segment :=
  ((hiveSites n).flatMap (fun p => [⟨p, .east⟩, ⟨p, .north⟩, ⟨p, .diag⟩])).filter (domainB n)

theorem mem_rhombi {n : Nat} {e : Segment} : e ∈ rhombi n ↔ DomainRhombus (Inside n) e := by
  constructor
  · intro mem
    exact domainB_iff.mp (List.mem_filter.mp mem).2
  · intro dom
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ?_, domainB_iff.mpr dom⟩
    obtain ⟨⟨i, j⟩, axis⟩ := e
    cases axis
    · exact ⟨(i, j), mem_hiveSites dom.1, by simp⟩
    · exact ⟨(i, j), mem_hiveSites dom.1, by simp⟩
    · exact ⟨(i, j), mem_hiveSites dom.2.2.1, by simp⟩

/-! ## Linearity of rhombus slacks -/

theorem rh_combo (a b : Int) (x y : Height) (e : Segment) :
    rh (fun p => a * x p + b * y p) e = a * rh x e + b * rh y e := by
  simp only [rh, slack, Int.mul_add, Int.mul_sub] <;> omega

theorem rh_smul (a : Int) (x : Height) (e : Segment) :
    rh (fun p => a * x p) e = a * rh x e := by
  simp only [rh, slack, Int.mul_add, Int.mul_sub]

theorem rh_add (x y : Height) (e : Segment) :
    rh (fun p => x p + y p) e = rh x e + rh y e := by
  simp only [rh, slack] <;> omega

theorem sum_append_int (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.cons_append, List.sum_cons, List.sum_cons, ih, Int.add_assoc]

/-! ## The homogenized cone -/

def InCone (n : Nat) (h : Height) (t : Int) (y : Height) : Prop :=
  (∀ e ∈ rhombi n, 0 ≤ rh y e) ∧ ∀ p, ¬ Interior n p → y p = t * h p

theorem fiber_inCone {n : Nat} {h : Height} {t : Nat} (y : Fiber n h t) :
    InCone n h t y.val :=
  ⟨fun e mem => y.property.1 e (mem_rhombi.mp mem), fun p out => y.property.2 p out⟩

def fiberOf {n : Nat} {h : Height} {t : Nat} {y : Height} (hy : InCone n h t y) :
    Fiber n h t :=
  ⟨y, fun e dom => hy.1 e (mem_rhombi.mpr dom), fun p out => hy.2 p out⟩

theorem inCone_zero {n : Nat} {h : Height} {y : Height} (hy : InCone n h 0 y) :
    y = fun _ => 0 :=
  zero_scale_unique (fiberOf (t := 0) hy)

/-! ## Faces -/

def Face (n : Nat) (I : List Segment) (y : Height) : Prop :=
  ∀ e ∈ rhombi n, e ∈ I → rh y e = 0

theorem face_nil (n : Nat) (y : Height) : Face n [] y := fun _ _ absurd => nomatch absurd

theorem face_of_append {n : Nat} {I J : List Segment} {y : Height} (face : Face n (I ++ J) y) :
    Face n I y :=
  fun e mem inI => face e mem (List.mem_append_left _ inI)

def Occupied (n : Nat) (h : Height) (I : List Segment) : Prop :=
  ∃ s : Nat, 0 < s ∧ ∃ y : Height, InCone n h s y ∧ Face n I y

/-! ## One common grade for all occupied faces -/

def subsetsOf {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => subsetsOf l ++ (subsetsOf l).map (a :: ·)

theorem filter_mem_subsetsOf {α : Type} (p : α → Bool) :
    ∀ l : List α, l.filter p ∈ subsetsOf l
  | [] => by simp [subsetsOf]
  | a :: l => by
    rw [List.filter_cons]
    by_cases pa : p a = true
    · rw [if_pos pa, subsetsOf]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, filter_mem_subsetsOf p l, rfl⟩)
    · rw [if_neg pa, subsetsOf]
      exact List.mem_append_left _ (filter_mem_subsetsOf p l)

theorem mem_of_mem_subsetsOf {α : Type} : ∀ {l J : List α}, J ∈ subsetsOf l → ∀ b ∈ J, b ∈ l
  | [], J, mem, b, hb => by
    simp only [subsetsOf, List.mem_singleton] at mem
    subst mem
    exact nomatch hb
  | a :: l, J, mem, b, hb => by
    rw [subsetsOf] at mem
    rcases List.mem_append.mp mem with left | right
    · exact List.mem_cons_of_mem _ (mem_of_mem_subsetsOf left b hb)
    · obtain ⟨J', hJ', rfl⟩ := List.mem_map.mp right
      rcases List.mem_cons.mp hb with rfl | tail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_subsetsOf hJ' b tail)

def prodNat : List Nat → Nat
  | [] => 1
  | a :: l => a * prodNat l

theorem prodNat_pos : ∀ {l : List Nat}, (∀ a ∈ l, 0 < a) → 0 < prodNat l
  | [], _ => Nat.one_pos
  | a :: _, pos => Nat.mul_pos (pos a List.mem_cons_self)
      (prodNat_pos fun b mem => pos b (List.mem_cons_of_mem _ mem))

theorem dvd_prodNat : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ∣ prodNat l
  | [], _, mem => nomatch mem
  | b :: l, a, mem => by
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.dvd_mul_right a _
    · exact Nat.dvd_trans (dvd_prodNat tail) (Nat.dvd_mul_left _ b)

open Classical in
noncomputable def witnessScale (n : Nat) (h : Height) (I : List Segment) : Nat :=
  if occ : Occupied n h I then Classical.choose occ else 1

theorem witnessScale_pos (n : Nat) (h : Height) (I : List Segment) :
    0 < witnessScale n h I := by
  unfold witnessScale
  split
  · next occ => exact (Classical.choose_spec occ).1
  · exact Nat.one_pos

theorem witnessScale_spec {n : Nat} {h : Height} {I : List Segment} (occ : Occupied n h I) :
    ∃ y, InCone n h (witnessScale n h I) y ∧ Face n I y := by
  unfold witnessScale
  rw [dif_pos occ]
  exact (Classical.choose_spec occ).2

def canon (n : Nat) (I : List Segment) : List Segment :=
  (rhombi n).filter (fun e => decide (e ∈ I))

theorem face_canon_iff {n : Nat} {I : List Segment} {y : Height} :
    Face n (canon n I) y ↔ Face n I y := by
  constructor
  · intro face e mem inI
    exact face e mem (List.mem_filter.mpr ⟨mem, decide_eq_true inI⟩)
  · intro face e mem inC
    exact face e mem (of_decide_eq_true (List.mem_filter.mp inC).2)

theorem occupied_canon_iff {n : Nat} {h : Height} {I : List Segment} :
    Occupied n h (canon n I) ↔ Occupied n h I := by
  constructor
  · rintro ⟨s, hs, y, hy, face⟩
    exact ⟨s, hs, y, hy, face_canon_iff.mp face⟩
  · rintro ⟨s, hs, y, hy, face⟩
    exact ⟨s, hs, y, hy, face_canon_iff.mpr face⟩

noncomputable def commonScale (n : Nat) (h : Height) : Nat :=
  prodNat ((subsetsOf (rhombi n)).map (witnessScale n h))

theorem commonScale_pos (n : Nat) (h : Height) : 0 < commonScale n h := by
  apply prodNat_pos
  intro a mem
  obtain ⟨I, _, rfl⟩ := List.mem_map.mp mem
  exact witnessScale_pos n h I

theorem apex_exists {n : Nat} {h : Height} {I : List Segment} (occ : Occupied n h I) :
    ∃ v : Height, InCone n h (commonScale n h) v ∧ Face n I v := by
  obtain ⟨y, hy, face⟩ := witnessScale_spec (occupied_canon_iff.mpr occ)
  obtain ⟨q, hq⟩ : witnessScale n h (canon n I) ∣ commonScale n h :=
    dvd_prodNat (List.mem_map.mpr ⟨canon n I, filter_mem_subsetsOf _ _, rfl⟩)
  refine ⟨fun p => (q : Int) * y p, ⟨fun e mem => ?_, fun p out => ?_⟩, fun e mem inI => ?_⟩
  · rw [rh_smul]
    exact Int.mul_nonneg (Int.ofNat_nonneg q) (hy.1 e mem)
  · show (q : Int) * y p = _
    rw [hy.2 p out, hq, Int.natCast_mul]
    ac_rfl
  · rw [rh_smul, face_canon_iff.mp face e mem inI, Int.mul_zero]

noncomputable def apex {n : Nat} {h : Height} {I : List Segment} (occ : Occupied n h I) :
    Fiber n h (commonScale n h) :=
  fiberOf (Classical.choose_spec (apex_exists occ)).1

theorem apex_face {n : Nat} {h : Height} {I : List Segment} (occ : Occupied n h I) :
    Face n I (apex occ).val :=
  (Classical.choose_spec (apex_exists occ)).2

/-! ## Explicit coordinate forms -/

def gradeForm : CoordinateForm := ⟨1, []⟩

theorem gradeForm_value (t : Int) (y : Height) : gradeForm.value t y = t := by
  simp [gradeForm, CoordinateForm.value]

def slackForm (e : Segment) : CoordinateForm :=
  ⟨0, [(e.src, 1), (e.dst, 1), (e.tips.1, -1), (e.tips.2, -1)]⟩

theorem slackForm_value (e : Segment) (t : Int) (y : Height) :
    (slackForm e).value t y = rh y e := by
  simp only [slackForm, CoordinateForm.value, rh, slack, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil] <;> omega

def scaleLabels (a : Int) (labels : List (Pt × Int)) : List (Pt × Int) :=
  labels.map (fun entry => (entry.1, a * entry.2))

theorem scaleLabels_sum (a : Int) (labels : List (Pt × Int)) (y : Height) :
    ((scaleLabels a labels).map (fun entry => entry.2 * y entry.1)).sum =
      a * (labels.map (fun entry => entry.2 * y entry.1)).sum := by
  induction labels with
  | nil => simp [scaleLabels]
  | cons x xs ih =>
    simp only [scaleLabels] at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [ih, Int.mul_add, Int.mul_assoc]

def combineForm (a : Int) (F : CoordinateForm) (b : Int) (G : CoordinateForm) : CoordinateForm :=
  ⟨a * F.gradeCoefficient + b * G.gradeCoefficient, scaleLabels a F.labels ++ scaleLabels b G.labels⟩

theorem combineForm_value (a : Int) (F : CoordinateForm) (b : Int) (G : CoordinateForm)
    (t : Int) (y : Height) :
    (combineForm a F b G).value t y = a * F.value t y + b * G.value t y := by
  simp only [combineForm, CoordinateForm.value, List.map_append, sum_append_int, scaleLabels_sum,
    Int.mul_add, Int.add_mul, Int.mul_assoc]
  omega

theorem sumFin_zeros (r : Nat) : sumFin (fun _ : Fin r => (0 : Int)) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [sumFin_succ, ih, Int.add_zero]

/-! ## A single ray -/

def single {n : Nat} {h : Height} {d : Nat} (v : Fiber n h d) (hd : 0 < d) :
    HiveSimplex n h 0 d where
  vertex _ := v
  modulus := d
  modulus_pos := hd
  form _ := gradeForm
  inverse_on_vertices i j := by
    have same : j = i := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    rw [gradeForm_value, if_pos same]

theorem single_vertex {n : Nat} {h : Height} {d : Nat} (v : Fiber n h d) (hd : 0 < d)
    (i : Fin 1) : (single v hd).vertex i = v := rfl

theorem single_inPlane_iff {n : Nat} {h : Height} {d : Nat} (v : Fiber n h d) (hd : 0 < d)
    (t : Int) (y : Height) :
    (single v hd).InPlane t y ↔ ∀ p, (d : Int) * y p = t * v.val p := by
  have one (x : Int) : sumFin (fun _ : Fin 1 => x) = x := by
    rw [sumFin_succ, sumFin_zero, Int.add_zero]
  show ((d : Int) * t = (d : Int) * sumFin (fun _ : Fin 1 => gradeForm.value t y) ∧
      ∀ p, (d : Int) * y p = sumFin (fun _ : Fin 1 => gradeForm.value t y * v.val p)) ↔ _
  simp only [gradeForm_value, one, true_and]

theorem single_contains_iff {n : Nat} {h : Height} {d : Nat} (v : Fiber n h d) (hd : 0 < d)
    (strict : Fin 1 → Bool) (t : Int) (y : Height) :
    (single v hd).Contains strict t y ↔
      (∀ p, (d : Int) * y p = t * v.val p) ∧ (if strict 0 then 0 < t else 0 ≤ t) := by
  unfold HiveSimplex.Contains
  rw [single_inPlane_iff]
  have coord (i : Fin 1) : (single v hd).coordinates t y i = t := gradeForm_value t y
  simp only [coord]
  constructor
  · rintro ⟨plane, sign⟩
    exact ⟨plane, sign 0⟩
  · rintro ⟨plane, sign⟩
    refine ⟨plane, fun i => ?_⟩
    have zero : i = 0 := Fin.ext (by have := i.isLt; omega)
    rw [zero]
    exact sign

/-! ## Adding an apex -/

section Cons

variable {n k d : Nat} {h : Height} (v : Fiber n h d) (L : Segment) (S : HiveSimplex n h k d)
  (apexPos : 0 < rh v.val L) (tight : ∀ m, rh (S.vertex m).val L = 0)

def cons : HiveSimplex n h (k + 1) d where
  vertex := Fin.cases (motive := fun _ => Fiber n h d) v S.vertex
  modulus := S.modulus * (rh v.val L).toNat
  modulus_pos := Nat.mul_pos S.modulus_pos (by omega)
  form := Fin.cases (motive := fun _ => CoordinateForm)
    (combineForm (S.modulus : Int) (slackForm L) 0 gradeForm)
    (fun m => combineForm (rh v.val L) (S.form m) (-((S.form m).value d v.val)) (slackForm L))
  inverse_on_vertices := by
    intro i j
    have modCast : ((S.modulus * (rh v.val L).toNat : Nat) : Int) =
        (S.modulus : Int) * rh v.val L := by
      rw [Int.natCast_mul, Int.toNat_of_nonneg (Int.le_of_lt apexPos)]
    rw [modCast]
    refine Fin.cases ?_ (fun m => ?_) i <;> refine Fin.cases ?_ (fun m' => ?_) j
    · simp only [Fin.cases_zero, combineForm_value, slackForm_value, gradeForm_value, if_pos]
      omega
    · simp only [Fin.cases_zero, Fin.cases_succ, combineForm_value, slackForm_value,
        gradeForm_value, tight m', Fin.succ_ne_zero, if_false]
      omega
    · simp only [Fin.cases_zero, Fin.cases_succ, combineForm_value, slackForm_value,
        (Fin.succ_ne_zero m).symm, if_false]
      rw [Int.neg_mul, Int.mul_comm (rh v.val L)]
      omega
    · simp only [Fin.cases_succ, combineForm_value, slackForm_value, tight m', Int.mul_zero,
        Int.add_zero, S.inverse_on_vertices, Fin.succ_inj]
      by_cases same : m' = m
      · rw [if_pos same, if_pos same, Int.mul_comm]
      · rw [if_neg same, if_neg same, Int.mul_zero]

theorem cons_vertex_zero : (cons v L S apexPos tight).vertex 0 = v := rfl

theorem cons_vertex_succ (m : Fin (k + 1)) :
    (cons v L S apexPos tight).vertex m.succ = S.vertex m := rfl

theorem cons_blend (u : Fin (k + 2) → Int) (p : Pt) :
    (cons v L S apexPos tight).blend u p = u 0 * v.val p + S.blend (fun m => u m.succ) p := by
  unfold HiveSimplex.blend
  rw [sumFin_succ]
  rfl

theorem cons_blend_cases (x : Int) (u : Fin (k + 1) → Int) (p : Pt) :
    (cons v L S apexPos tight).blend (Fin.cases (motive := fun _ => Int) x u) p =
      x * v.val p + S.blend u p := by
  rw [cons_blend]
  rfl

end Cons

theorem sumFin_cases {k : Nat} (x : Int) (u : Fin (k + 1) → Int) :
    sumFin (Fin.cases (motive := fun _ => Int) x u) = x + sumFin u := by
  rw [sumFin_succ]
  rfl

theorem blend_rh_tight {n k d : Nat} {h : Height} (S : HiveSimplex n h k d) (L : Segment)
    (tight : ∀ m, rh (S.vertex m).val L = 0) (u : Fin (k + 1) → Int) : rh (S.blend u) L = 0 := by
  rw [S.blend_slack]
  simp only [tight, Int.mul_zero]
  exact sumFin_zeros _

section ConsContains

variable {n k d : Nat} {h : Height} (v : Fiber n h d) (L : Segment) (S : HiveSimplex n h k d)
  (apexPos : 0 < rh v.val L) (tight : ∀ m, rh (S.vertex m).val L = 0)

/-- Membership in the coned simplex: nonnegative slack at the new facet, and
    membership of the projection along the apex in the base simplex. -/
theorem cons_contains_iff (strict : Fin (k + 1) → Bool) (t : Int) (y : Height) :
    (cons v L S apexPos tight).Contains (Fin.cases (motive := fun _ => Bool) false strict) t y ↔
      0 ≤ rh y L ∧ S.Contains strict (rh v.val L * t - rh y L * d)
        (fun p => rh v.val L * y p - rh y L * v.val p) := by
  rw [HiveSimplex.contains_iff_representation, HiveSimplex.contains_iff_representation]
  constructor
  · rintro ⟨a, u, apos, grade, value, signs⟩
    have u0 : 0 ≤ u 0 := by
      have := signs 0
      simpa only [Fin.cases_zero, Bool.false_eq_true, if_false] using this
    have slackEq : a * rh y L = u 0 * rh v.val L := by
      have both := congrArg (fun z : Height => rh z L) (funext fun p => (value p).trans
        (cons_blend v L S apexPos tight u p))
      simp only [rh_smul, rh_add, blend_rh_tight S L tight, Int.add_zero] at both
      exact both
    refine ⟨?_, a, fun m => rh v.val L * u m.succ, apos, ?_, ?_, ?_⟩
    · apply Int.nonneg_of_mul_nonneg_right _ apos
      rw [slackEq]
      exact Int.mul_nonneg u0 (Int.le_of_lt apexPos)
    · rw [sumFin_succ] at grade
      rw [sumFin_int_mul]
      have g2 := congrArg (· * rh v.val L) grade
      have s2 := congrArg (· * (d : Int)) slackEq
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
        Int.mul_left_comm] at g2 s2 ⊢
      omega
    · intro p
      have atP := (value p).trans (cons_blend v L S apexPos tight u p)
      rw [S.blend_smul]
      have a2 := congrArg (· * rh v.val L) atP
      have s2 := congrArg (· * v.val p) slackEq
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
        Int.mul_left_comm] at a2 s2 ⊢
      omega
    · intro m
      have sign := signs m.succ
      simp only [Fin.cases_succ] at sign
      cases flag : strict m
      · simp only [flag, Bool.false_eq_true, if_false] at sign ⊢
        exact Int.mul_nonneg (Int.le_of_lt apexPos) sign
      · simp only [flag, if_true] at sign ⊢
        exact Int.mul_pos apexPos sign
  · rintro ⟨ell, a, u, apos, grade, value, signs⟩
    refine ⟨a * rh v.val L, Fin.cases (motive := fun _ => Int) (a * rh y L) u,
      Int.mul_pos apos apexPos, ?_, ?_, ?_⟩
    · rw [sumFin_cases]
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
        Int.mul_left_comm] at grade ⊢
      omega
    · intro p
      rw [cons_blend_cases]
      have atP := value p
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
        Int.mul_left_comm] at atP ⊢
      omega
    · intro i
      refine Fin.cases ?_ (fun m => ?_) i
      · simp only [Fin.cases_zero, Bool.false_eq_true, if_false]
        exact Int.mul_nonneg (Int.le_of_lt apos) ell
      · simp only [Fin.cases_succ]
        exact signs m

end ConsContains

/-! ## Simplices whose vertices lie in a face stay inside that face -/

theorem contains_inCone_face {n k d : Nat} {h : Height} {I : List Segment}
    (S : HiveSimplex n h k d) (inFace : ∀ m, Face n I (S.vertex m).val)
    {strict : Fin (k + 1) → Bool} {t : Int} {y : Height} (mem : S.Contains strict t y) :
    InCone n h t y ∧ Face n I y := by
  obtain ⟨a, u, apos, grade, value, signs⟩ :=
    (S.contains_iff_representation strict t y).mp mem
  have nonneg (i : Fin (k + 1)) : 0 ≤ u i := by
    have sign := signs i
    cases flag : strict i
    · simpa only [flag, Bool.false_eq_true, if_false] using sign
    · simp only [flag, if_true] at sign
      exact Int.le_of_lt sign
  have slackScaled (e : Segment) : a * rh y e = sumFin (fun i => u i * rh (S.vertex i).val e) := by
    rw [← rh_smul, ← S.blend_slack]
    exact congrArg (fun z : Height => rh z e) (funext value)
  refine ⟨⟨fun e mem => ?_, fun p out => ?_⟩, fun e mem inI => ?_⟩
  · apply Int.nonneg_of_mul_nonneg_right _ apos
    rw [slackScaled]
    exact sumFin_int_nonneg fun i =>
      Int.mul_nonneg (nonneg i) ((S.vertex i).property.1 e (mem_rhombi.mp mem))
  · apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt apos)
    rw [value p, S.blend_boundary _ _ out, ← grade, Int.mul_assoc]
  · have zero := slackScaled e
    simp only [inFace _ e mem inI, Int.mul_zero] at zero
    rw [sumFin_zeros] at zero
    exact (Int.mul_eq_zero.mp zero).resolve_left (Int.ne_of_gt apos)

end EhrhartCells.Poly

#print axioms EhrhartCells.Poly.mem_rhombi
#print axioms EhrhartCells.Poly.apex_exists
#print axioms EhrhartCells.Poly.cons_contains_iff
#print axioms EhrhartCells.Poly.single_contains_iff
#print axioms EhrhartCells.Poly.contains_inCone_face
