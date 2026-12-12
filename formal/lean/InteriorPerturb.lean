import InteriorGeneric

/-!
Perturbing toward the generic reference counts the whole fibre.
Perturbing away counts its relative interior. We use the pointwise
signed pulling identity, with no supplied triangulation certificate.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays
open HiveTriangle (combination)
open GrowthBary (RelInterior)

def signOf (back : Bool) : Int := if back then -1 else 1

theorem sign_ne (back : Bool) : signOf back ≠ 0 := by cases back <;> decide

def flag (back : Bool) (x : Int) : Bool :=
  if back then !(decide (x < 0)) else decide (x < 0)

theorem scalar_step (back old : Bool) (x z : Int) {m : Nat}
    (big : z.natAbs < m) (nz : z ≠ 0) :
    (if old then 0 < (m : Int) * x + signOf back * z
      else 0 ≤ (m : Int) * x + signOf back * z) ↔
      (if flag back z then 0 < x else 0 ≤ x) := by
  rcases Int.lt_trichotomy x 0 with neg | rfl | pos
  · have prod : (m : Int) * x ≤ -(m : Int) := by
      simpa only [Int.mul_neg, Int.mul_one] using
        (Int.mul_le_mul_of_nonneg_left (show x ≤ -1 by omega) (Int.ofNat_nonneg m))
    cases back <;> cases old <;> simp [signOf, flag] <;> split <;> omega
  · cases back <;> cases old <;> simp [signOf, flag] <;> omega
  · have prod : (m : Int) ≤ (m : Int) * x := by
      simpa only [Int.mul_one] using
        (Int.mul_le_mul_of_nonneg_left (show 1 ≤ x by omega) (Int.ofNat_nonneg m))
    cases back <;> cases old <;> simp [signOf, flag] <;> split <;> omega

variable {n : Nat} {b : PartitionBoundary n} {cs : Pieces n (boundaryHeight b)}

abbrev Part (b : PartitionBoundary n) := Chain n (boundaryHeight b) []

namespace Reference
variable (R : Reference b cs)

def facets (back : Bool) (c : Part b) (i : Fin (c.k + 1)) : Bool :=
  flag back (c.simplex.coordinates R.s R.z.val i)

theorem hasClosed (c : Part b) (wide : Wide c.simplex) :
    ∃ i, R.facets false c i = false := by
  apply Classical.byContradiction
  intro none
  let v := c.simplex.coordinates R.s R.z.val
  have neg (i) : v i < 0 := by
    have := fun h => none ⟨i, h⟩
    simpa [facets, flag, v] using this
  have nonpos (r : Nat) (u : Fin r → Int) (hu : ∀ i, u i ≤ 0) : sumFin u ≤ 0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sumFin_succ]
      exact Int.add_nonpos (hu 0) (ih _ (fun j => hu j.succ))
  have lhs : 0 < (c.simplex.modulus : Int) * R.s :=
    Int.mul_pos (by have := c.simplex.modulus_pos; omega) (by have := R.pos; omega)
  rw [(wide R.s R.z).1] at lhs
  have rhs := Int.mul_nonpos_of_nonneg_of_nonpos
    (Int.ofNat_nonneg (commonScale n (boundaryHeight b)))
    (nonpos _ v (fun i => Int.le_of_lt (neg i)))
  have : 0 < (commonScale n (boundaryHeight b) : Int) * sumFin v := lhs
  omega

def Meets (back : Bool) (c : Part b) (t : Nat) (y : Height) : Prop :=
  Wide c.simplex ∧ c.simplex.Contains (R.facets back c) t y

def grade (back : Bool) (m t : Nat) : Int := (m : Int) * t + signOf back * R.s

def move (back : Bool) (m : Nat) (x : Height) : Height :=
  combination x R.z.val (m : Int) (signOf back)

theorem cell_eventual (back : Bool) {t : Nat} (y : Fiber n (boundaryHeight b) t)
    (a : Int × Part b) (mem : a ∈ cs) :
    ∃ B : Nat, ∀ m : Nat, B < m →
      (a.2.simplex.Contains a.2.strict (R.grade back m t) (R.move back m y.val) ↔
        R.Meets back a.2 t y.val) := by
  by_cases wide : Wide a.2.simplex
  · obtain ⟨B, _, large⟩ := exists_uniform_bound (List.ofFn (fun i : Fin (a.2.k + 1) => i))
      (fun i => (a.2.simplex.coordinates R.s R.z.val i).natAbs) 0
    refine ⟨B, fun m big => ?_⟩
    have off := (a.2.simplex.inPlane_smul_iff (sign_ne back)).mpr (wide R.s R.z)
    have main := (a.2.simplex.inPlane_smul_iff
      (a := (m : Int)) (by omega)).mpr (wide t y)
    have plane : a.2.simplex.InPlane (R.grade back m t) (R.move back m y.val) :=
      (a.2.simplex.inPlane_add_iff off).mpr main
    simp only [Meets, HiveSimplex.Contains, plane, wide, wide t y, true_and]
    apply forall_congr'
    intro i
    have bound : (a.2.simplex.coordinates R.s R.z.val i).natAbs < m :=
      Nat.lt_trans (large i (List.mem_ofFn.mpr ⟨i, rfl⟩)) big
    change (if a.2.strict i then 0 < a.2.simplex.coordinates
      ((m : Int) * t + signOf back * R.s)
      (fun p => (m : Int) * y.val p + signOf back * R.z.val p) i else
        0 ≤ a.2.simplex.coordinates ((m : Int) * t + signOf back * R.s)
          (fun p => (m : Int) * y.val p + signOf back * R.z.val p) i) ↔ _
    rw [a.2.simplex.coordinates_add, a.2.simplex.coordinates_smul,
      a.2.simplex.coordinates_smul]
    exact scalar_step back _ _ _ bound (R.regular a mem i)
  · have off : ¬ a.2.simplex.InPlane (signOf back * R.s)
        (fun p => signOf back * R.z.val p) := fun plane =>
      wide (R.wide a mem ((a.2.simplex.inPlane_smul_iff (sign_ne back)).mp plane))
    obtain ⟨B, past⟩ := (Test.plane a.2.simplex).eventual
      (t := (t : Int)) (x := y.val) (s := signOf back * R.s)
      (z := fun p => signOf back * R.z.val p) (fun both => off both.2)
    exact ⟨B, fun m big => ⟨fun hit => absurd hit.1 (past m big),
      fun hit => absurd hit.1 wide⟩⟩

theorem moved_boundary (back : Bool) {t : Nat} (y : Fiber n (boundaryHeight b) t) (m : Nat)
    (p : Pt) (out : ¬ Interior n p) :
    R.move back m y.val p = R.grade back m t * boundaryHeight b p := by
  simp only [move, combination, grade, y.property.2 p out, R.z.property.2 p out,
    scaled, Int.add_mul, Int.mul_assoc]

theorem moved_cone (back : Bool) {t : Nat} (y : Fiber n (boundaryHeight b) t) {m : Nat}
    (large : ∀ e ∈ rhombi n, (rh R.z.val e).natAbs < m) :
    InCone n (boundaryHeight b) (R.grade back m t) (R.move back m y.val) ↔
      (back = true → RelInterior b y) := by
  constructor
  · intro inC rev e dom flat s z
    subst back
    have moved := inC.1 e (mem_rhombi.mpr dom)
    rw [move, slack_combination, flat, Int.mul_zero] at moved
    have nonneg := R.z.property.1 e dom
    simp only [signOf, if_true, Int.zero_add, Int.neg_mul, Int.one_mul] at moved
    exact R.inside e dom (by omega) s z
  · intro yes
    refine ⟨fun e mem => ?_, R.moved_boundary back y m⟩
    have dom := mem_rhombi.mp mem
    have nn := y.property.1 e dom
    have nz := R.z.property.1 e dom
    have prod := Int.mul_nonneg (Int.ofNat_nonneg m) nn
    rw [move, slack_combination]
    cases back with
    | false => simp only [signOf, Bool.false_eq_true, if_false, Int.one_mul]; omega
    | true =>
      simp only [signOf, if_true, Int.neg_mul, Int.one_mul]
      by_cases flat : rh y.val e = 0
      · rw [yes rfl e dom flat R.s R.z]; omega
      · have lb := Int.mul_le_mul_of_nonneg_left (show 1 ≤ rh y.val e by omega)
          (Int.ofNat_nonneg m)
        rw [Int.mul_one] at lb
        have := large e mem
        omega

theorem moved_grade (back : Bool) {t m : Nat} (pos : 0 < t) (large : R.s < m) :
    0 < R.grade back m t := by
  have le : m ≤ m * t := Nat.le_mul_of_pos_right _ pos
  cases back <;> simp [grade, signOf] <;> omega

theorem perturb_identity (back : Bool) {t : Nat} (pos : 0 < t)
    (y : Fiber n (boundaryHeight b) t)
    (pull : chains n (boundaryHeight b) (notIn n []) [] = cs) :
    (cs.map (fun a => a.1 * hit (R.Meets back a.2 t y.val))).sum =
      hit (back = true → RelInterior b y) := by
  obtain ⟨B, past⟩ := finite_eventual cs (fun a m =>
      (a.2.simplex.Contains a.2.strict (R.grade back m t) (R.move back m y.val) ↔
        R.Meets back a.2 t y.val)) (R.cell_eventual back y)
  obtain ⟨m, big, bound⟩ := exists_uniform_bound (rhombi n)
    (fun e => (rh R.z.val e).natAbs) (B + R.s)
  have ident := chains_identity (n := n) (h := boundaryHeight b) (notIn n []) []
    (Nat.le_refl _) (R.grade back m t) (R.move back m y.val)
  rw [pull, signedHits, hit_congr (show
    (0 < R.grade back m t ∧ InCone n (boundaryHeight b) (R.grade back m t)
        (R.move back m y.val) ∧ Face n [] (R.move back m y.val)) ↔
        (back = true → RelInterior b y) from by
          rw [R.moved_cone back y bound]
          exact ⟨fun z => z.2.1, fun z => ⟨R.moved_grade back pos (by omega), z, face_nil _ _⟩⟩)] at ident
  rw [← ident]
  apply sum_map_congr_mem
  intro a mem
  rw [hit_congr (past m (by omega) a mem)]

end Reference
end InteriorLR

#print axioms InteriorLR.Reference.cell_eventual
#print axioms InteriorLR.Reference.perturb_identity
