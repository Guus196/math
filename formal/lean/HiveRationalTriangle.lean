import HiveEhrhart

namespace HiveEhrhart

open HiveLocal HiveRigidity HiveTriangle HiveFlowTransport

/-- Rational labels represented by integral fractions. Lean 4.19's
internal decision-procedure rationals are not needed. -/
structure LabelFraction where
  num : Int
  den : Nat
  positive : 0 < den

private def LabelFraction.Same (a b : LabelFraction) : Prop :=
  (b.den : Int) * a.num = (a.den : Int) * b.num

private theorem LabelFraction.same_trans {a b c : LabelFraction}
    (ab : Same a b) (bc : Same b c) : Same a c := by
  have positive := b.positive
  apply Int.eq_of_mul_eq_mul_left (show (b.den : Int) ≠ 0 from by omega)
  calc
    (b.den : Int) * ((c.den : Int) * a.num) =
        (c.den : Int) * ((b.den : Int) * a.num) := Int.mul_left_comm ..
    _ = (c.den : Int) * ((a.den : Int) * b.num) := congrArg _ ab
    _ = (a.den : Int) * ((c.den : Int) * b.num) := Int.mul_left_comm ..
    _ = (a.den : Int) * ((b.den : Int) * c.num) := congrArg _ bc
    _ = (b.den : Int) * ((a.den : Int) * c.num) := Int.mul_left_comm ..

private instance : Setoid LabelFraction where
  r := LabelFraction.Same
  iseqv := ⟨fun _ => rfl, Eq.symm, LabelFraction.same_trans⟩

def RationalLabel := Quotient (inferInstance : Setoid LabelFraction)
abbrev RationalHeight := Pt → RationalLabel

def fraction (a : Int) (d : Nat) (positive : 0 < d) : RationalLabel :=
  Quotient.mk _ ⟨a, d, positive⟩

theorem fraction_eq_iff {a b : Int} {d e : Nat} {dp : 0 < d} {ep : 0 < e} :
    fraction a d dp = fraction b e ep ↔ (e : Int) * a = (d : Int) * b := by
  change Quotient.mk _ (⟨a, d, dp⟩ : LabelFraction) = Quotient.mk _ ⟨b, e, ep⟩ ↔
    (⟨a, d, dp⟩ : LabelFraction) ≈ ⟨b, e, ep⟩
  exact ⟨Quotient.exact, Quotient.sound⟩

def integralLabel (a : Int) : RationalLabel := fraction a 1 (by decide)

private theorem fraction_scaled (a : Int) {d e : Nat} (dp : 0 < d) (ep : 0 < e) :
    fraction ((e : Int) * a) (d * e) (Nat.mul_pos dp ep) = fraction a d dp := by
  apply fraction_eq_iff.mpr
  rw [Int.natCast_mul, Int.mul_assoc]

theorem fraction_representation (x : RationalLabel) :
    ∃ (d : Nat) (positive : 0 < d) (a : Int), x = fraction a d positive := by
  refine Quotient.inductionOn x ?_
  intro r
  exact ⟨r.den, r.positive, r.num, rfl⟩

def divideHeight (y : Height) (d : Nat) (positive : 0 < d) : RationalHeight :=
  fun p => fraction (y p) d positive

/-- A common denominator works on any prescribed finite list of labels. -/
theorem clear_label_denominators (x : RationalHeight) (points : List Pt) :
    ∃ (d : Nat) (positive : 0 < d) (y : Height),
      ∀ p ∈ points, x p = divideHeight y d positive p := by
  induction points with
  | nil => exact ⟨1, by decide, fun _ => 0, by simp⟩
  | cons p points ih =>
    classical
    obtain ⟨d, dp, y, previous⟩ := ih
    obtain ⟨q, qp, a, head⟩ := fraction_representation (x p)
    let z : Height := fun v => if v = p then (d : Int) * a else (q : Int) * y v
    refine ⟨d * q, Nat.mul_pos dp qp, z, ?_⟩
    intro v member
    by_cases same : v = p
    · subst v
      simpa only [divideHeight, z, if_pos rfl, Nat.mul_comm d q, fraction_scaled a qp dp]
        using head
    · have tail : v ∈ points := (List.mem_cons.mp member).resolve_left same
      simpa only [divideHeight, z, if_neg same, fraction_scaled (y v) dp qp]
        using previous v tail

private def rhombusPoints (e : Segment) := [e.src, e.dst, e.tips.1, e.tips.2]

/-- A rhombus slack is nonnegative if its integral numerator is
nonnegative on a common positive denominator for the four labels. -/
def RationalSlackNonneg (x : RationalHeight) (e : Segment) : Prop :=
  ∃ (d : Nat) (positive : 0 < d) (y : Height), 0 ≤ rh y e ∧
    ∀ p ∈ rhombusPoints e, x p = divideHeight y d positive p

private theorem cross_rhombus_slack {y z : Height} {d q : Nat} {dp : 0 < d} {qp : 0 < q}
    {e : Segment} (labels : ∀ p ∈ rhombusPoints e,
      divideHeight y d dp p = divideHeight z q qp p) :
    (q : Int) * rh y e = (d : Int) * rh z e := by
  have same p (member : p ∈ rhombusPoints e) :
      (q : Int) * y p = (d : Int) * z p := fraction_eq_iff.mp (labels p member)
  have src := same e.src (by simp [rhombusPoints])
  have dst := same e.dst (by simp [rhombusPoints])
  have tip₁ := same e.tips.1 (by simp [rhombusPoints])
  have tip₂ := same e.tips.2 (by simp [rhombusPoints])
  simp only [rh, slack, Int.mul_sub, Int.mul_add]
  omega

theorem rational_slack_iff {y : Height} {d : Nat} (dp : 0 < d) (e : Segment) :
    RationalSlackNonneg (divideHeight y d dp) e ↔ 0 ≤ rh y e := by
  constructor
  · rintro ⟨q, qp, z, slackZ, labels⟩
    have nonneg : 0 ≤ (q : Int) * rh y e := by
      rw [cross_rhombus_slack labels]
      exact Int.mul_nonneg (by omega) slackZ
    exact Int.nonneg_of_mul_nonneg_left (Int.mul_comm _ _ ▸ nonneg) (by omega)
  · intro nonnegative
    exact ⟨d, dp, y, nonnegative, fun _ _ => rfl⟩

def RationalSlackZero (x : RationalHeight) (e : Segment) : Prop :=
  ∃ (d : Nat) (positive : 0 < d) (y : Height), rh y e = 0 ∧
    ∀ p ∈ rhombusPoints e, x p = divideHeight y d positive p

theorem rational_slack_zero_iff {y : Height} {d : Nat} (dp : 0 < d) (e : Segment) :
    RationalSlackZero (divideHeight y d dp) e ↔ rh y e = 0 := by
  constructor
  · rintro ⟨q, qp, z, zero, labels⟩
    have cross := cross_rhombus_slack labels
    rw [zero, Int.mul_zero] at cross
    exact (Int.mul_eq_zero.mp cross).resolve_left (by omega)
  · intro zero
    exact ⟨d, dp, y, zero, fun _ _ => rfl⟩

/-- Coordinatewise rational hive inequalities with the same fixed
rim and exterior as the integral representation. -/
def RationalHiveFiber (n : Nat) (h : Height) (x : RationalHeight) : Prop :=
  (∀ e, DomainRhombus (Inside n) e → RationalSlackNonneg x e) ∧
    ∀ p, ¬ Interior n p → x p = integralLabel (h p)

theorem rational_fiber_divide_iff {n h y d} (positive : 0 < d) :
    RationalHiveFiber n h (divideHeight y d positive) ↔
      Feasible n y ∧ ∀ p, ¬ Interior n p → y p = scaled d h p := by
  unfold RationalHiveFiber Feasible
  apply and_congr
  · exact ⟨fun pres e dom => (rational_slack_iff positive e).mp (pres e dom),
      fun pres e dom => (rational_slack_iff positive e).mpr (pres e dom)⟩
  · constructor <;> intro rim p outside
    · have := fraction_eq_iff.mp (rim p outside)
      simpa only [scaled, Int.natCast_one, Int.one_mul] using this
    · apply fraction_eq_iff.mpr
      simpa only [scaled, Int.natCast_one, Int.one_mul] using rim p outside

private def boardPoints (n : Nat) : List Pt :=
  (List.range (n + 1)).flatMap fun (i : Nat) =>
    (List.range (n + 1)).map fun (j : Nat) => ((i : Int), (j : Int))

private theorem interior_mem_board {n p} (interior : Interior n p) :
    p ∈ boardPoints n := by
  obtain ⟨x, y⟩ := p
  obtain ⟨hx, hy, sum⟩ : 0 < x ∧ 0 < y ∧ x + y < (n : Int) := interior
  apply List.mem_flatMap.mpr
  refine ⟨x.toNat, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
  exact ⟨y.toNat, List.mem_range.mpr (by omega), by simp [Int.toNat_of_nonneg (by omega : 0 ≤ x),
    Int.toNat_of_nonneg (by omega : 0 ≤ y)]⟩

/-- Every pointwise rational hive has one common positive denominator,
including the fixed integral values away from the finite interior. -/
theorem rational_fiber_clear {n h x} :
    RationalHiveFiber n h x ↔
      ∃ (d : Nat) (positive : 0 < d) (y : Fiber n h d), x = divideHeight y.val d positive := by
  constructor
  · intro fiber
    obtain ⟨d, positive, y, represents⟩ := clear_label_denominators x (boardPoints n)
    classical
    let numerator : Height := fun p => if Interior n p then y p else scaled d h p
    have repr : x = divideHeight numerator d positive := by
      funext p
      by_cases inside : Interior n p
      · simpa only [divideHeight, numerator, if_pos inside] using represents p (interior_mem_board inside)
      · rw [fiber.2 p inside]
        apply fraction_eq_iff.mpr
        simp [divideHeight, numerator, inside, scaled]
    exact ⟨d, positive, ⟨numerator, (rational_fiber_divide_iff positive).mp (repr ▸ fiber)⟩, repr⟩
  · rintro ⟨d, positive, y, rfl⟩
    exact (rational_fiber_divide_iff positive).mpr y.property

theorem interior_slack_iff_rational_flat {n h} (f : Fiber n h 1) :
    InteriorSlack f ↔ ∀ e, DomainRhombus (Inside n) e → rh f.val e = 0 →
      ∀ x : RationalHeight, RationalHiveFiber n h x → RationalSlackZero x e := by
  constructor
  · intro inside e dom flat x fiber
    obtain ⟨d, positive, y, rfl⟩ := rational_fiber_clear.mp fiber
    exact (rational_slack_zero_iff positive e).mpr (inside e dom flat d positive y)
  · intro inside e dom flat d positive y
    have fiber : RationalHiveFiber n h (divideHeight y.val d positive) :=
      rational_fiber_clear.mpr ⟨d, positive, y, rfl⟩
    exact (rational_slack_zero_iff positive e).mp (inside e dom flat _ fiber)

/-- Nonnegative rational barycentric coordinates, displayed on a
common denominator with numerators summing to that denominator. -/
def RationalClosedTriangle (a b c : Height) (x : RationalHeight) : Prop :=
  ∃ (d : Nat) (positive : 0 < d) (s : Triple d),
    x = divideHeight (vertexSum a b c s.val.1 s.val.2.1 s.val.2.2) d positive

theorem rational_triangle_in_fiber {n h} {a b c : Fiber n h 1} {x : RationalHeight}
    (triangle : RationalClosedTriangle a.val b.val c.val x) :
    RationalHiveFiber n h x := by
  obtain ⟨d, positive, s, repr⟩ := triangle
  exact rational_fiber_clear.mpr ⟨d, positive, trianglePoint a b c s, repr⟩

/-- Any all-scale vertex-sum surjection determines the full rational
fiber by clearing the denominators of an arbitrary rational height. -/
theorem rational_fiber_eq_triangle_of_surjection {n h} {a b c : Fiber n h 1}
    (onto : ∀ t : Nat, 0 < t → ∀ y : Fiber n h t, ∃ s : Triple t, trianglePoint a b c s = y)
    (x : RationalHeight) : RationalHiveFiber n h x ↔ RationalClosedTriangle a.val b.val c.val x := by
  refine ⟨fun fiber => ?_, rational_triangle_in_fiber⟩
  obtain ⟨d, positive, y, repr⟩ := rational_fiber_clear.mp fiber
  obtain ⟨s, rfl⟩ := onto d positive y
  exact ⟨d, positive, s, repr⟩

theorem rational_fiber_eq_triangle {n h P} {boundary : PartitionBoundary n}
    (base : HasPartitionBoundary h boundary) {a b c : Fiber n h 1} {p q : Pt}
    (three : ∀ x : Fiber n h 1, x = a ∨ x = b ∨ x = c)
    (minor : determinant (difference b.val a.val) (difference c.val a.val) p q ≠ 0)
    (law : PolynomialCounts n h P) (reciprocity : ReciprocityAtOne n h P)
    (x : RationalHeight) : RationalHiveFiber n h x ↔ RationalClosedTriangle a.val b.val c.val x :=
  rational_fiber_eq_triangle_of_surjection
    (fun t positive => (positive_scales_of_reciprocity base three minor law reciprocity t positive).2) x

theorem rational_fiber_eq_triangle_of_degree_two {n h P} {boundary : PartitionBoundary n}
    (base : HasPartitionBoundary h boundary) {a b c : Fiber n h 1}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (three : ∀ x : Fiber n h 1, x = a ∨ x = b ∨ x = c)
    (law : PolynomialCounts n h P) (degreeTwo : P.quadratic ≠ 0)
    (reciprocity : ReciprocityAtOne n h P) (x : RationalHeight) :
    RationalHiveFiber n h x ↔ RationalClosedTriangle a.val b.val c.val x :=
  rational_fiber_eq_triangle_of_surjection
    (fun t positive => (positive_scales_of_degree_two base ab ac bc three law degreeTwo reciprocity t positive).2) x

end HiveEhrhart

#print axioms HiveEhrhart.fraction_eq_iff
#print axioms HiveEhrhart.clear_label_denominators
#print axioms HiveEhrhart.rational_slack_iff
#print axioms HiveEhrhart.rational_slack_zero_iff
#print axioms HiveEhrhart.rational_fiber_divide_iff
#print axioms HiveEhrhart.rational_fiber_clear
#print axioms HiveEhrhart.interior_slack_iff_rational_flat
#print axioms HiveEhrhart.rational_triangle_in_fiber
#print axioms HiveEhrhart.rational_fiber_eq_triangle_of_surjection
#print axioms HiveEhrhart.rational_fiber_eq_triangle
#print axioms HiveEhrhart.rational_fiber_eq_triangle_of_degree_two

