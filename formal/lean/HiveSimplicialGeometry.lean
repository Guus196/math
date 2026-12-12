import SimplicialResidues
import HivePlanarExistence

namespace EhrhartCells.Simplicial

open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR

private theorem sumFin_int_zero (r : Nat) :
    sumFin (fun _ : Fin r => (0 : Int)) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [sumFin_succ, ih, Int.zero_add]

private theorem sumFin_int_spike {r : Nat} (j : Fin r) (z : Int) :
    sumFin (fun i => if i = j then z else 0) = z := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [sumFin_succ, if_pos rfl, Fin.succ_ne_zero, if_false, sumFin_int_zero, Int.add_zero, if_true]
    · simp only [sumFin_succ, Ne.symm (Fin.succ_ne_zero k), if_false, Fin.succ_inj, Int.zero_add]
      exact ih k

private theorem sumFin_int_sub {r : Nat} (u v : Fin r → Int) :
    sumFin (fun i => u i - v i) = sumFin u - sumFin v := by
  induction r with
  | zero => simp
  | succ r ih => simp only [sumFin_succ, ih]; omega

/-- An integral linear form on a homogenized hive. -/
structure CoordinateForm where
  gradeCoefficient : Int
  labels : List (Pt × Int)

namespace CoordinateForm

def value (L : CoordinateForm) (t : Int) (y : Height) : Int :=
  L.gradeCoefficient * t + (L.labels.map (fun entry => entry.2 * y entry.1)).sum

theorem value_add (L : CoordinateForm) (s t : Int) (x y : Height) :
    L.value (s + t) (fun p => x p + y p) = L.value s x + L.value t y := by
  have sum (xs : List (Pt × Int)) :
      (xs.map (fun entry => entry.2 * (x entry.1 + y entry.1))).sum =
        (xs.map (fun entry => entry.2 * x entry.1)).sum +
        (xs.map (fun entry => entry.2 * y entry.1)).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, Int.mul_add]
      ac_rfl
  simp only [value]
  rw [sum, Int.mul_add]
  ac_rfl

theorem value_smul (L : CoordinateForm) (c t : Int) (y : Height) :
    L.value (c * t) (fun p => c * y p) = c * L.value t y := by
  have sum (xs : List (Pt × Int)) :
      (xs.map (fun entry => entry.2 * (c * y entry.1))).sum =
        c * (xs.map (fun entry => entry.2 * y entry.1)).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]
      rw [Int.mul_left_comm a.2 c]
  simp only [value, sum, Int.mul_add]
  rw [Int.mul_left_comm L.gradeCoefficient c]

theorem value_sum (L : CoordinateForm) {r : Nat} (t : Fin r → Int) (y : Fin r → Height) :
    L.value (sumFin t) (fun p => sumFin (fun j => y j p)) =
      sumFin (fun j => L.value (t j) (y j)) := by
  induction r with
  | zero =>
    simp only [sumFin_zero, value, Int.mul_zero, Int.zero_add]
    induction L.labels with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons, List.sum_cons, Int.mul_zero, Int.zero_add, ih]
  | succ r ih =>
    simp only [sumFin_succ, value_add, ih]

end CoordinateForm

/-- Rays at one common positive integral grade, together with a cleared left
    inverse for their homogenized columns. Inverse identities are finite. -/
structure HiveSimplex (n : Nat) (h : Height) (k d : Nat) where
  vertex : Fin (k + 1) → Fiber n h d
  modulus : Nat
  modulus_pos : 0 < modulus
  form : Fin (k + 1) → CoordinateForm
  inverse_on_vertices : ∀ i j, (form i).value (d : Int) (vertex j).val =
    if j = i then (modulus : Int) else 0

namespace HiveSimplex

variable {n k d : Nat} {h : Height} (S : HiveSimplex n h k d)

def blend (u : Fin (k + 1) → Int) : Height :=
  fun p => sumFin (fun i => u i * (S.vertex i).val p)

def coordinates (t : Int) (y : Height) : Fin (k + 1) → Int :=
  fun i => (S.form i).value t y

def InPlane (t : Int) (y : Height) : Prop :=
  (S.modulus : Int) * t = (d : Int) * sumFin (S.coordinates t y) ∧
    ∀ p, (S.modulus : Int) * y p = S.blend (S.coordinates t y) p

def Contains (strict : Fin (k + 1) → Bool) (t : Int) (y : Height) : Prop :=
  S.InPlane t y ∧
    ∀ i, if strict i then 0 < S.coordinates t y i else 0 ≤ S.coordinates t y i

theorem coordinates_blend (u : Fin (k + 1) → Int) (i : Fin (k + 1)) :
    S.coordinates ((d : Int) * sumFin u) (S.blend u) i = (S.modulus : Int) * u i := by
  unfold coordinates blend
  rw [← sumFin_int_mul]
  have grade : (fun j => (d : Int) * u j) = fun j => u j * (d : Int) := funext fun _ => Int.mul_comm _ _
  rw [grade, CoordinateForm.value_sum]
  simp only [CoordinateForm.value_smul, S.inverse_on_vertices]
  have spike (j : Fin (k + 1)) : u j * (if j = i then (S.modulus : Int) else 0) =
      if j = i then (S.modulus : Int) * u i else 0 := by
    by_cases atI : j = i
    · subst j; simp [Int.mul_comm]
    · simp [atI]
  simp only [spike, sumFin_int_spike]

theorem coordinates_smul (a t : Int) (y : Height) (i : Fin (k + 1)) :
    S.coordinates (a * t) (fun p => a * y p) i = a * S.coordinates t y i :=
  (S.form i).value_smul a t y

theorem coordinates_add (s t : Int) (x y : Height) (i : Fin (k + 1)) :
    S.coordinates (s + t) (fun p => x p + y p) i =
      S.coordinates s x i + S.coordinates t y i :=
  (S.form i).value_add s t x y

theorem blend_smul (a : Int) (u : Fin (k + 1) → Int) (p : Pt) :
    S.blend (fun i => a * u i) p = a * S.blend u p := by
  simp only [blend, Int.mul_assoc, sumFin_int_mul]

theorem blend_add (u v : Fin (k + 1) → Int) (p : Pt) :
    S.blend (fun i => u i + v i) p = S.blend u p + S.blend v p := by
  simp only [blend, Int.add_mul, sumFin_int_add]

theorem inPlane_of_representation {a t : Int} {y : Height} {u : Fin (k + 1) → Int}
    (ha : a ≠ 0) (grade : a * t = (d : Int) * sumFin u)
    (value : ∀ p, a * y p = S.blend u p) :
    S.InPlane t y ∧ ∀ i, a * S.coordinates t y i = (S.modulus : Int) * u i := by
  have coords (i : Fin (k + 1)) : a * S.coordinates t y i = (S.modulus : Int) * u i := by
    rw [← S.coordinates_smul, grade, funext value, S.coordinates_blend]
  have allCoords : (fun i => a * S.coordinates t y i) =
      fun i => (S.modulus : Int) * u i := funext coords
  have sums := congrArg sumFin allCoords
  simp only [sumFin_int_mul] at sums
  refine ⟨⟨?_, ?_⟩, coords⟩
  · apply Int.eq_of_mul_eq_mul_left ha
    rw [Int.mul_left_comm a (S.modulus : Int), grade, Int.mul_left_comm a (d : Int), sums]
    ac_rfl
  · intro p
    have combined := congrFun (congrArg (fun w => S.blend w) allCoords) p
    simp only [S.blend_smul] at combined
    apply Int.eq_of_mul_eq_mul_left ha
    rw [Int.mul_left_comm a (S.modulus : Int), value p, combined]

theorem inPlane_smul_iff {a t : Int} {y : Height} (ha : a ≠ 0) :
    S.InPlane (a * t) (fun p => a * y p) ↔ S.InPlane t y := by
  have allCoords : S.coordinates (a * t) (fun p => a * y p) =
      fun i => a * S.coordinates t y i := funext (S.coordinates_smul a t y)
  unfold InPlane
  rw [allCoords, sumFin_int_mul]
  simp only [S.blend_smul]
  rw [Int.mul_left_comm (S.modulus : Int) a, Int.mul_left_comm (d : Int) a]
  constructor
  · rintro ⟨grade, value⟩
    refine ⟨Int.eq_of_mul_eq_mul_left ha grade, fun p => Int.eq_of_mul_eq_mul_left ha ?_⟩
    rw [Int.mul_left_comm a (S.modulus : Int)]
    exact value p
  · rintro ⟨grade, value⟩
    refine ⟨congrArg (fun z : Int => a * z) grade, fun p => ?_⟩
    rw [Int.mul_left_comm (S.modulus : Int) a, value]
theorem contains_smul_iff {strict : Fin (k + 1) → Bool} {a t : Int} {y : Height} (ha : 0 < a) :
    S.Contains strict (a * t) (fun p => a * y p) ↔ S.Contains strict t y := by
  rw [Contains, Contains, S.inPlane_smul_iff (Int.ne_of_gt ha)]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  rw [S.coordinates_smul]
  by_cases openFacet : strict i = true
  · simp only [openFacet, if_true]
    refine ⟨fun pos => ?_, Int.mul_pos ha⟩
    have nonneg := Int.nonneg_of_mul_nonneg_right (Int.le_of_lt pos) ha
    apply Classical.byContradiction
    intro h
    have zero : S.coordinates t y i = 0 := by omega
    rw [zero, Int.mul_zero] at pos
    exact (Int.lt_irrefl 0) pos
  · simp only [Bool.eq_false_iff.mpr openFacet, Bool.false_eq_true, if_false]
    exact ⟨fun h => Int.nonneg_of_mul_nonneg_right h ha, Int.mul_nonneg (Int.le_of_lt ha)⟩

/-- Membership on the rational section at grade one, independent of the
    integral representative used to present the rational labels. -/
def RationalMember (strict : Fin (k + 1) → Bool) (x : RationalHeight) : Prop :=
  ∃ (s : Nat) (positive : 0 < s) (y : Height),
    x = divideHeight y s positive ∧ S.Contains strict s y

theorem rationalMember_divide_iff {strict : Fin (k + 1) → Bool} {t : Nat} {y : Height}
    (ht : 0 < t) :
    S.RationalMember strict (divideHeight y t ht) ↔ S.Contains strict t y := by
  constructor
  · rintro ⟨s, hs, z, same, mem⟩
    have cross : (fun p => (s : Int) * y p) = fun p => (t : Int) * z p := by
      funext p
      exact fraction_eq_iff.mp (congrFun same p)
    apply (S.contains_smul_iff (a := (s : Int)) (by omega)).mp
    rw [cross, Int.mul_comm (s : Int) (t : Int)]
    exact (S.contains_smul_iff (a := (t : Int)) (by omega)).mpr mem
  · exact fun mem => ⟨t, ht, y, rfl, mem⟩

theorem coordinates_zero (i : Fin (k + 1)) :
    S.coordinates 0 (fun _ => 0) i = 0 := by
  have zero := S.coordinates_smul 0 0 (fun _ => 0) i
  simpa only [Int.zero_mul] using zero

theorem contains_origin_iff (strict : Fin (k + 1) → Bool) :
    S.Contains strict 0 (fun _ => 0) ↔ ∀ i, strict i = false := by
  constructor
  · intro mem i
    have atI := mem.2 i
    cases flag : strict i
    · rfl
    · simp [flag, S.coordinates_zero] at atI
  · intro closed
    have coord : S.coordinates 0 (fun _ => 0) = fun _ => 0 := funext S.coordinates_zero
    simp only [Contains, InPlane, closed, Bool.false_eq_true, if_false, coord, sumFin_int_zero,
      Int.mul_zero, blend, Int.zero_mul, Int.le_refl, implies_true, and_self]

theorem blend_slack (u : Fin (k + 1) → Int) (e : Segment) :
    rh (S.blend u) e = sumFin (fun i => u i * rh (S.vertex i).val e) := by
  simp only [rh, slack, blend, Int.mul_sub, Int.mul_add, sumFin_int_sub, sumFin_int_add]

theorem blend_boundary (u : Fin (k + 1) → Int) (p : Pt) (outside : ¬ Interior n p) :
    S.blend u p = ((d : Int) * sumFin u) * h p := by
  simp only [blend, (S.vertex _).property.2 p outside, scaled]
  have commute (i : Fin (k + 1)) : u i * ((d : Int) * h p) = (d : Int) * h p * u i :=
    Int.mul_comm _ _
  simp only [commute, sumFin_int_mul]
  ac_rfl

/-- Rational barycentric membership may be verified with any common
    positive denominator. The stored inverse recovers the coordinates. -/
theorem contains_iff_representation (strict : Fin (k + 1) → Bool) (t : Int) (y : Height) :
    S.Contains strict t y ↔
      ∃ (a : Int) (u : Fin (k + 1) → Int), 0 < a ∧ a * t = (d : Int) * sumFin u ∧
        (∀ p, a * y p = S.blend u p) ∧ (∀ i, if strict i then 0 < u i else 0 ≤ u i) := by
  constructor
  · intro mem
    exact ⟨S.modulus, S.coordinates t y, by have := S.modulus_pos; omega, mem.1.1, mem.1.2, mem.2⟩
  · rintro ⟨a, u, positive, grade, value, signs⟩
    obtain ⟨plane, coords⟩ := S.inPlane_of_representation (Int.ne_of_gt positive) grade value
    refine ⟨plane, fun i => ?_⟩
    have modulusPos : 0 < (S.modulus : Int) := by have := S.modulus_pos; omega
    have atI := coords i
    have sign := signs i
    cases flag : strict i
    · simp only [flag, Bool.false_eq_true, if_false] at sign ⊢
      apply Int.nonneg_of_mul_nonneg_right _ positive
      rw [atI]
      exact Int.mul_nonneg (Int.le_of_lt modulusPos) sign
    · simp only [flag, if_true] at sign ⊢
      have prod : 0 < a * S.coordinates t y i := atI.symm ▸ Int.mul_pos modulusPos sign
      have nonneg := Int.nonneg_of_mul_nonneg_right (Int.le_of_lt prod) positive
      apply Classical.byContradiction
      intro contra
      have zero : S.coordinates t y i = 0 := by omega
      rw [zero, Int.mul_zero] at prod
      exact (Int.lt_irrefl 0) prod

end HiveSimplex
end EhrhartCells.Simplicial

#print axioms EhrhartCells.Simplicial.HiveSimplex.inPlane_of_representation
#print axioms EhrhartCells.Simplicial.HiveSimplex.rationalMember_divide_iff
