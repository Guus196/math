import HiveRigidity
import LatticeTriangle

/-! The closed triangle case for the integral hive fiber. -/
namespace HiveTriangle

open HiveLocal HiveRigidity

def difference (b a : Height) : Height := fun p => b p - a p

def vertexSum (a b c : Height) (i j k : Int) : Height :=
  fun p => i * a p + j * b p + k * c p

/-- Barycentric membership after clearing a positive denominator.
The coefficient sum represents scale `t`. -/
def RationalCombination (t : Nat) (a b c y : Height) : Prop :=
  ∃ q i j k : Int, 0 < q ∧ 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧
    i + j + k = q * (t : Int) ∧ (fun p => q * y p) = vertexSum a b c i j k

/-- The containment of the rational hive fiber in the closed triangle,
using integral numerators and positive denominators as representatives. -/
def RationalFiberInTriangle {n h} (a b c : Fiber n h 1) : Prop :=
  ∀ (t : Nat), 0 < t → ∀ y : Fiber n h t, RationalCombination t a.val b.val c.val y.val

/-- Moving the origin to the first vertex removes its coefficient
and leaves the two independent edge coordinates. -/
theorem barycentric_recenter_iff {a b c y : Height} {q t i j k : Int}
    (sum : i + j + k = q * t) :
    (fun p => q * y p) = vertexSum a b c i j k ↔
      (fun p => q * (y p - t * a p)) = combination (difference b a) (difference c a) j k := by
  have sumAt (p : Pt) : i * a p + j * a p + k * a p = q * (t * a p) := by
    rw [← Int.add_mul, ← Int.add_mul, sum, Int.mul_assoc]
  constructor
  · intro eq
    funext p
    have atP := congrFun eq p
    change q * y p = i * a p + j * b p + k * c p at atP
    simp only [combination, difference, Int.mul_sub]
    have := sumAt p
    omega
  · intro eq
    funext p
    have atP := congrFun eq p
    simp only [combination, difference, Int.mul_sub] at atP
    change q * y p = i * a p + j * b p + k * c p
    have := sumAt p
    omega

/-- Convex combinations of the three base hives obey the hive slacks
and rim equalities, including after clearing the denominator. -/
theorem rational_combination_mem {n h t y} (a b c : Fiber n h 1)
    (triangle : RationalCombination t a.val b.val c.val y) :
    Feasible n y ∧ ∀ p, ¬ Interior n p → y p = scaled t h p := by
  obtain ⟨q, i, j, k, positive, hi, hj, hk, sum, eq⟩ := triangle
  constructor
  · intro e dom
    have slackAt : q * rh y e = i * rh a.val e + j * rh b.val e + k * rh c.val e := by
      have src := congrFun eq e.src
      have dst := congrFun eq e.dst
      have tip1 := congrFun eq e.tips.1
      have tip2 := congrFun eq e.tips.2
      simp only [vertexSum] at src dst tip1 tip2
      simp only [rh, slack, Int.mul_sub, Int.mul_add]
      omega
    have nonnegative : 0 ≤ q * rh y e := by
      rw [slackAt]
      exact Int.add_nonneg
        (Int.add_nonneg (Int.mul_nonneg hi (a.property.1 e dom)) (Int.mul_nonneg hj (b.property.1 e dom)))
        (Int.mul_nonneg hk (c.property.1 e dom))
    exact Int.nonneg_of_mul_nonneg_left (by simpa only [Int.mul_comm] using nonnegative) positive
  · intro p rim
    apply Int.eq_of_mul_eq_mul_left (by omega : q ≠ 0)
    have atP := congrFun eq p
    simp only [vertexSum, a.property.2 p rim, b.property.2 p rim, c.property.2 p rim,
      scaled, Int.ofNat_one, Int.one_mul] at atP
    rw [← Int.add_mul, ← Int.add_mul, sum, Int.mul_assoc] at atP
    exact atP

/-- The three integral hives force the translated triangle to be empty
apart from its vertices. This uses only convexity and exhaustiveness. -/
theorem empty_unit_triangle_of_three {n h} {a b c : Fiber n h 1}
    (three : ∀ x : Fiber n h 1, x = a ∨ x = b ∨ x = c) :
    EmptyUnitTriangle (difference b.val a.val) (difference c.val a.val) := by
  intro z q j k positive hj hk sum eq
  let y : Height := fun p => a.val p + z p
  have total : q - j - k + j + k = q * (1 : Int) := by omega
  have repr : RationalCombination 1 a.val b.val c.val y := by
    refine ⟨q, q - j - k, j, k, positive, by omega, hj, hk, total, ?_⟩
    apply (barycentric_recenter_iff total).mpr
    calc
      (fun p => q * (y p - 1 * a.val p)) = fun p => q * z p := by
        funext p
        have localEq : y p - 1 * a.val p = z p := by simp [y, Int.add_comm (a.val p)]
        rw [localEq]
      _ = _ := eq
  let x : Fiber n h 1 := ⟨y, rational_combination_mem a b c repr⟩
  rcases three x with eq | eq | eq
  · left
    funext p
    have localEq : a.val p + z p = a.val p := congrArg (fun w : Fiber n h 1 => w.val p) eq
    omega
  · right
    left
    funext p
    have localEq : a.val p + z p = b.val p := congrArg (fun w : Fiber n h 1 => w.val p) eq
    simp only [difference]
    omega
  · right
    right
    funext p
    have localEq : a.val p + z p = c.val p := congrArg (fun w : Fiber n h 1 => w.val p) eq
    simp only [difference]
    omega

/-- The edges of any affinely independent triple exhausting the
scale-one integral hive fiber generate the saturated plane lattice.
This statement alone needs no hypothesis on the full fiber. -/
theorem hive_triangle_saturated_basis {n h} {a b c : Fiber n h 1}
    (three : ∀ x : Fiber n h 1, x = a ∨ x = b ∨ x = c)
    {p q : Pt} (nonzero : determinant (difference b.val a.val) (difference c.val a.val) p q ≠ 0)
    (z : Height) :
    InSaturatedSpan (difference b.val a.val) (difference c.val a.val) z ↔
      ∃ i j : Int, z = combination (difference b.val a.val) (difference c.val a.val) i j ∧
        ∀ k l : Int, z = combination (difference b.val a.val) (difference c.val a.val) k l →
          k = i ∧ l = j :=
  saturated_span_basis (independent_of_minor nonzero) (empty_unit_triangle_of_three three)

/-- Every integral point of a scaled empty lattice triangle has
nonnegative integral barycentric weights adding to the scale. -/
theorem triangle_integral_weights {n h t y} {a b c : Fiber n h 1}
    (three : ∀ x : Fiber n h 1, x = a ∨ x = b ∨ x = c)
    {p q : Pt} (nonzero : determinant (difference b.val a.val) (difference c.val a.val) p q ≠ 0)
    (triangular : RationalCombination t a.val b.val c.val y) :
    ∃ i j k : Nat, i + j + k = t ∧ y = vertexSum a.val b.val c.val i j k := by
  obtain ⟨d, i, j, k, positive, hi, hj, hk, total, eq⟩ := triangular
  have centered := (barycentric_recenter_iff total).mp eq
  obtain ⟨dj, dk⟩ := parallelogram_integral_coordinates (independent_of_minor nonzero)
    (empty_unit_triangle_of_three three) positive centered
  let j' := j / d
  let k' := k / d
  let i' := (t : Int) - j' - k'
  change d * j' = j at dj
  change d * k' = k at dk
  have di : d * i' = i := by
    change d * ((t : Int) - j / d - k / d) = i
    rw [Int.mul_sub, Int.mul_sub, dj, dk]
    omega
  have ni : 0 ≤ i' := Int.nonneg_of_mul_nonneg_left (by rw [Int.mul_comm, di]; exact hi) positive
  have nj : 0 ≤ j' := Int.nonneg_of_mul_nonneg_left (by rw [Int.mul_comm, dj]; exact hj) positive
  have nk : 0 ≤ k' := Int.nonneg_of_mul_nonneg_left (by rw [Int.mul_comm, dk]; exact hk) positive
  refine ⟨i'.toNat, j'.toNat, k'.toNat, ?_, ?_⟩
  · have total' : i' + j' + k' = (t : Int) := by dsimp [i']; omega
    omega
  · funext x
    apply Int.eq_of_mul_eq_mul_left (by omega : d ≠ 0)
    have atX := congrFun eq x
    simpa only [vertexSum, Int.toNat_of_nonneg ni, Int.toNat_of_nonneg nj, Int.toNat_of_nonneg nk,
      Int.mul_add, ← Int.mul_assoc, di, dj, dk] using atX

abbrev Triple (t : Nat) :=
  { ijk : Nat × Nat × Nat // ijk.1 + ijk.2.1 + ijk.2.2 = t }

def trianglePoint {n h t} (a b c : Fiber n h 1) (s : Triple t) : Fiber n h t := by
  let y := vertexSum a.val b.val c.val s.val.1 s.val.2.1 s.val.2.2
  refine ⟨y, rational_combination_mem a b c ?_⟩
  refine ⟨1, s.val.1, s.val.2.1, s.val.2.2, by decide, by omega, by omega, by omega, ?_, ?_⟩
  · have sum := s.property
    omega
  · simp only [Int.one_mul, y]

/-- If the rational hive fiber is contained in the closed triangle,
the vertex-sum map is a bijection for every positive scale. The
opposite containment follows from `rational_combination_mem`. -/
theorem positive_scales_triangle {n h} {a b c : Fiber n h 1}
    (three : ∀ x : Fiber n h 1, x = a ∨ x = b ∨ x = c)
    {p q : Pt} (nonzero : determinant (difference b.val a.val) (difference c.val a.val) p q ≠ 0)
    (triangle : RationalFiberInTriangle a b c) (t : Nat) (positive : 0 < t) :
    (∀ i j : Triple t, trianglePoint a b c i = trianglePoint a b c j → i = j) ∧
      ∀ y : Fiber n h t, ∃ i : Triple t, trianglePoint a b c i = y := by
  constructor
  · intro i j eq
    have coords (s : Triple t) :
        (fun p => (trianglePoint a b c s).val p - (t : Int) * a.val p) =
          combination (difference b.val a.val) (difference c.val a.val) s.val.2.1 s.val.2.2 := by
      have sum : (s.val.1 : Int) + s.val.2.1 + s.val.2.2 = 1 * (t : Int) := by
        have := s.property
        omega
      have direct : (fun p => 1 * (trianglePoint a b c s).val p) =
          vertexSum a.val b.val c.val s.val.1 s.val.2.1 s.val.2.2 := by
        simp only [Int.one_mul]
        rfl
      simpa only [Int.one_mul] using (barycentric_recenter_iff sum).mp direct
    have same := (coords i).symm.trans (eq.symm ▸ coords j)
    obtain ⟨second, third⟩ := independent_of_minor nonzero same
    apply Subtype.ext
    apply Prod.ext
    · have := i.property
      have := j.property
      omega
    · apply Prod.ext <;> omega
  · intro y
    obtain ⟨i, j, k, sum, eq⟩ := triangle_integral_weights three nonzero (triangle t positive y)
    exact ⟨⟨(i, j, k), sum⟩, Subtype.ext eq.symm⟩

end HiveTriangle

#print axioms HiveTriangle.barycentric_recenter_iff
#print axioms HiveTriangle.rational_combination_mem
#print axioms HiveTriangle.empty_unit_triangle_of_three
#print axioms HiveTriangle.hive_triangle_saturated_basis
#print axioms HiveTriangle.triangle_integral_weights
#print axioms HiveTriangle.positive_scales_triangle
