import HiveRationalTriangle

namespace HiveDichotomy

open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart

def lineCount (t : Nat) : Nat := 2 * t + 1

theorem line_lt_triangle {t : Nat} (two : 2 ≤ t) : lineCount t < triangleCount t := by
  have square := Nat.mul_le_mul_right t two
  have doubled := twice_triangle_count t
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at doubled
  unfold lineCount
  omega

theorem formulas_agree_iff (t : Nat) :
    lineCount t = triangleCount t ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro equal
    by_cases small : t ≤ 1
    · omega
    · exact False.elim (Nat.ne_of_lt (line_lt_triangle (by omega)) equal)
  · rintro (rfl | rfl) <;> decide

def CountsAs (n : Nat) (h : Height) (f : Nat → Nat) : Prop :=
  ∀ t : Nat, 0 < t → HasCount (Fiber n h t) (f t)

structure ThreeBaseHives (n : Nat) (h : Height) where
  a : Fiber n h 1
  b : Fiber n h 1
  c : Fiber n h 1
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  exhaustive : ∀ x : Fiber n h 1, x = a ∨ x = b ∨ x = c

theorem ThreeBaseHives.count {n h} (v : ThreeBaseHives n h) :
    HasCount (Fiber n h 1) 3 := by
  refine ⟨[v.a, v.b, v.c], ?_, ?_, rfl⟩
  · simp [v.ab, v.ac, v.bc]
  · intro x
    simpa using v.exhaustive x

theorem three_base_hives_of_count {n h} (count : HasCount (Fiber n h 1) 3) :
    Nonempty (ThreeBaseHives n h) := by
  obtain ⟨xs, nodup, cover, length⟩ := count
  match xs with
  | [a, b, c] =>
    have distinct : (a ≠ b ∧ a ≠ c) ∧ b ≠ c := by simpa using nodup
    exact ⟨⟨a, b, c, distinct.1.1, distinct.1.2, distinct.2,
      fun x => by simpa using cover x⟩⟩
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    simp at length

def ThreePointMinor {n h} (v : ThreeBaseHives n h) : Prop :=
  ∃ p q : Pt, determinant (difference v.b.val v.a.val) (difference v.c.val v.a.val) p q ≠ 0

def hasMinor {n h} (v : ThreeBaseHives n h) : Bool :=
  let u := difference v.b.val v.a.val
  let w := difference v.c.val v.a.val
  (hiveSites n).any (fun p => (hiveSites n).any (fun q => decide (determinant u w p q ≠ 0)))

theorem hasMinor_iff {n h} (v : ThreeBaseHives n h) : hasMinor v = true ↔ ThreePointMinor v := by
  have onRim (p : Pt) (outside : ¬ Interior n p) :
      difference v.b.val v.a.val p = 0 ∧ difference v.c.val v.a.val p = 0 := by
    simp [difference, v.a.property.2 p outside, v.b.property.2 p outside, v.c.property.2 p outside]
  have onBoard (p : Pt) (inside : Interior n p) : p ∈ hiveSites n := by
    apply mem_hiveSites
    rcases p with ⟨i, j⟩
    simp only [Interior, Inside] at inside ⊢
    omega
  simp only [hasMinor, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨p, _, q, _, nonzero⟩
    exact ⟨p, q, nonzero⟩
  · rintro ⟨p, q, nonzero⟩
    have hp : Interior n p := Classical.byContradiction fun outside => by
      obtain ⟨u, w⟩ := onRim p outside
      exact nonzero (by simp [determinant, u, w])
    have hq : Interior n q := Classical.byContradiction fun outside => by
      obtain ⟨u, w⟩ := onRim q outside
      exact nonzero (by simp [determinant, u, w])
    exact ⟨p, onBoard p hp, q, onBoard q hq, nonzero⟩

theorem no_minor_iff_collinear {n h} (v : ThreeBaseHives n h) :
    ¬ ThreePointMinor v ↔ HiveThree.Collinear v.a.val v.b.val v.c.val := by
  constructor
  · intro absent p q
    apply Int.sub_eq_zero.mp
    exact Classical.byContradiction (fun nonzero => absent ⟨p, q, nonzero⟩)
  · rintro line ⟨p, q, nonzero⟩
    exact nonzero (Int.sub_eq_zero.mpr (line p q))

/-- In the noncollinear case, relative interior is counted with the even
reciprocity sign. The collinear case requires no reciprocity input. -/
def ReciprocityForMinor {n h} (v : ThreeBaseHives n h) (P : Quadratic) : Prop :=
  ThreePointMinor v → ReciprocityAtOne n h P

/-- Horizontal differences in a zero-rim hive interlace those one row
below. Since the bottom row is zero, every horizontal difference is zero. -/
theorem zero_scale_unique {n h} (f : Fiber n h 0) : f.val = fun _ => 0 := by
  have onRim (p : Pt) (outside : ¬ Interior n p) : f.val p = 0 := by
    simpa [scaled] using f.property.2 p outside
  have horizontal (j : Nat) (i : Int) (lower : 0 ≤ i)
      (upper : i + (j : Int) + 1 ≤ (n : Int)) :
      f.val (i + 1, j) = f.val (i, j) := by
    induction j generalizing i with
    | zero =>
      rw [onRim _ (by simp [Interior]), onRim _ (by simp [Interior])]
    | succ j ih =>
      let up : Segment := ⟨(i, j), .diag⟩
      let down : Segment := ⟨(i + 1, j), .north⟩
      have upInside : DomainRhombus (Inside n) up := by
        simp only [up, DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor]
        omega
      have downInside : DomainRhombus (Inside n) down := by
        simp only [down, DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor]
        omega
      have upSlack := f.property.1 up upInside
      have downSlack := f.property.1 down downInside
      simp only [up, down, rh, slack, Segment.src, Segment.dst, Segment.tips, neighbor] at upSlack downSlack
      rw [show i + 1 - 1 = i by omega] at downSlack
      rw [ih i lower (by omega)] at upSlack
      rw [← ih (i + 1) (by omega) (by omega)] at downSlack
      change f.val (i + 1, (j : Int) + 1) = f.val (i, (j : Int) + 1)
      omega
  have rowZero (j i : Nat) (upper : (i : Int) + (j : Int) ≤ (n : Int)) :
      f.val (i, j) = 0 := by
    induction i with
    | zero => exact onRim _ (by simp [Interior])
    | succ i ih =>
      exact (horizontal j i (by omega) (by omega)).trans (ih (by omega))
  funext p
  by_cases inside : Interior n p
  · obtain ⟨i, j⟩ := p
    change 0 < i ∧ 0 < j ∧ i + j < (n : Int) at inside
    have hi : (i.toNat : Int) = i := Int.toNat_of_nonneg (by omega)
    have hj : (j.toNat : Int) = j := Int.toNat_of_nonneg (by omega)
    simpa only [hi, hj] using rowZero j.toNat i.toNat (by omega)
  · exact onRim p inside

theorem zero_scale_count (n : Nat) (h : Height) : HasCount (Fiber n h 0) 1 := by
  let zero : Fiber n h 0 :=
    ⟨fun _ => 0, fun e _ => by simp [rh, slack], fun p _ => by simp [scaled]⟩
  exact ⟨[zero], by simp, fun f => List.mem_singleton.mpr (Subtype.ext (zero_scale_unique f)), rfl⟩

theorem fin_count (n : Nat) : HasCount (Fin n) n := by
  have distinct : (List.finRange n).Nodup := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.finRange_succ, List.nodup_cons]
      refine ⟨?_, List.pairwise_map.mpr (ih.imp (fun ne eq => ne (Fin.succ_inj.mp eq)))⟩
      intro member
      obtain ⟨i, _, eq⟩ := List.mem_map.mp member
      have value := congrArg Fin.val eq
      change i.val + 1 = 0 at value
      omega
  exact ⟨List.finRange n, distinct, fun i => List.mem_ofFn.mpr ⟨i, rfl⟩, List.length_finRange⟩

theorem collinear_counts {n h} {boundary : PartitionBoundary n}
    (base : HasPartitionBoundary h boundary) (v : ThreeBaseHives n h)
    (line : HiveThree.Collinear v.a.val v.b.val v.c.val) : CountsAs n h lineCount := by
  obtain ⟨_, _, indexed⟩ := HiveThree.positive_scales_collinear_three base v.ab v.ac v.bc
    v.exhaustive line
  intro t positive
  obtain ⟨point, _, injective, onto⟩ := indexed t positive
  exact count_of_bijection point (fun {i j} => injective i j) onto (fin_count (lineCount t))

theorem polynomial_count_value {n h P t k} (law : PolynomialCounts n h P)
    (positive : 0 < t) (count : HasCount (Fiber n h t) k) :
    P.numerator t = P.denominator * k := by
  obtain ⟨size, enumeration, value⟩ := law.atPositive t positive
  rwa [count_unique enumeration count] at value

theorem constant_degree_excluded {n h P} (v : ThreeBaseHives n h)
    (law : PolynomialCounts n h P) : ¬ (P.quadratic = 0 ∧ P.linear = 0) := by
  rintro ⟨quadratic, linear⟩
  have atZero := law.atZero
  have atOne := polynomial_count_value law (by decide : 0 < 1) v.count
  simp [Quadratic.numerator, quadratic, linear] at atZero atOne
  have := P.positive
  omega

def LinearBranch {n h} (v : ThreeBaseHives n h) (P : Quadratic) : Prop :=
  ¬ ThreePointMinor v ∧ P.quadratic = 0 ∧ CountsAs n h lineCount

def TriangleBranch {n h} (v : ThreeBaseHives n h) (P : Quadratic) : Prop :=
  ThreePointMinor v ∧ P.quadratic ≠ 0 ∧ CountsAs n h triangleCount ∧
    ∀ x : RationalHeight, RationalHiveFiber n h x ↔ RationalClosedTriangle v.a.val v.b.val v.c.val x

structure Dichotomy {n h} (v : ThreeBaseHives n h) (P : Quadratic) : Prop where
  atZero : HasCount (Fiber n h 0) 1
  degreeNotZero : ¬ (P.quadratic = 0 ∧ P.linear = 0)
  positive : LinearBranch v P ∨ TriangleBranch v P

/-- K60 supplies the line count. In the noncollinear case, K66 uses the
independently specified count polynomial and reciprocity at -1. -/
theorem hive_dichotomy {n h P} {boundary : PartitionBoundary n}
    (base : HasPartitionBoundary h boundary) (v : ThreeBaseHives n h)
    (law : PolynomialCounts n h P) (reciprocity : ReciprocityForMinor v P) :
    Dichotomy v P := by
  refine ⟨zero_scale_count n h, constant_degree_excluded v law, ?_⟩
  by_cases tested : hasMinor v = true
  · obtain ⟨p, q, nonzero⟩ := (hasMinor_iff v).mp tested
    have value := polynomial_at_neg_one (reciprocity ⟨p, q, nonzero⟩)
      (no_interior_lattice base v.exhaustive nonzero)
    have atOne := polynomial_count_value law (by decide : 0 < 1) v.count
    rw [Int.mul_comm] at atOne
    have leading := (forced_quadratic P law.atZero atOne value).1.1
    have degreeTwo : P.quadratic ≠ 0 := by
      have := P.positive
      omega
    exact Or.inr ⟨⟨p, q, nonzero⟩, degreeTwo,
      lattice_count_of_polynomial v.exhaustive nonzero law value,
      rational_fiber_eq_triangle_of_surjection
        (fun t positive => (positive_scales_ehrhart v.exhaustive nonzero law value t positive).2)⟩
  · have hm : ¬ ThreePointMinor v := fun minor => tested ((hasMinor_iff v).mpr minor)
    have degreeOne : P.quadratic = 0 := Classical.byContradiction fun degreeTwo =>
      hm (independence_of_quadratic_degree base v.ab v.ac v.bc v.exhaustive law degreeTwo)
    exact Or.inl ⟨hm, degreeOne, collinear_counts base v ((no_minor_iff_collinear v).mp hm)⟩

theorem counts_disjoint {n h} : ¬ (CountsAs n h lineCount ∧ CountsAs n h triangleCount) := by
  rintro ⟨line, triangle⟩
  have impossible := count_unique (line 2 (by decide)) (triangle 2 (by decide))
  contradiction

theorem Dichotomy.linear_iff {n h P} {v : ThreeBaseHives n h} (result : Dichotomy v P) :
    (¬ ThreePointMinor v ↔ CountsAs n h lineCount) ∧
    (CountsAs n h lineCount ↔ HasCount (Fiber n h 2) 5) := by
  have tests : CountsAs n h lineCount → HasCount (Fiber n h 2) 5 := fun law => law 2 (by decide)
  rcases result.positive with ⟨absent, _, counts⟩ | ⟨minor, _, counts, _⟩
  · exact ⟨⟨fun _ => counts, fun _ => absent⟩, ⟨tests, fun _ => counts⟩⟩
  · have notFive : ¬ HasCount (Fiber n h 2) 5 := by
      intro five
      have impossible := count_unique five (counts 2 (by decide))
      contradiction
    exact ⟨⟨fun absent => False.elim (absent minor), fun law => False.elim (notFive (tests law))⟩,
      ⟨tests, fun five => False.elim (notFive five)⟩⟩

theorem Dichotomy.triangle_iff {n h P} {v : ThreeBaseHives n h} (result : Dichotomy v P) :
    (ThreePointMinor v ↔ CountsAs n h triangleCount) ∧
    (CountsAs n h triangleCount ↔ HasCount (Fiber n h 2) 6) := by
  have tests : CountsAs n h triangleCount → HasCount (Fiber n h 2) 6 :=
    fun law => law 2 (by decide)
  rcases result.positive with ⟨absent, _, counts⟩ | ⟨minor, _, counts, _⟩
  · have notSix : ¬ HasCount (Fiber n h 2) 6 := by
      intro six
      have impossible := count_unique six (counts 2 (by decide))
      contradiction
    exact ⟨⟨fun minor => False.elim (absent minor), fun law => False.elim (notSix (tests law))⟩,
      ⟨tests, fun six => False.elim (notSix six)⟩⟩
  · exact ⟨⟨fun _ => counts, fun _ => minor⟩, ⟨tests, fun _ => counts⟩⟩

theorem Dichotomy.exclusive_counts {n h P} {v : ThreeBaseHives n h} (result : Dichotomy v P) :
    (CountsAs n h lineCount ∨ CountsAs n h triangleCount) ∧
      ¬ (CountsAs n h lineCount ∧ CountsAs n h triangleCount) :=
  ⟨result.positive.imp (fun line => line.2.2) (fun triangle => triangle.2.2.1), counts_disjoint⟩

theorem Dichotomy.count_at_two_of_minor_test {n h P} {v : ThreeBaseHives n h}
    (result : Dichotomy v P) : HasCount (Fiber n h 2) (if hasMinor v then 6 else 5) := by
  by_cases tested : hasMinor v = true
  · simpa only [tested, if_true] using
      result.triangle_iff.2.mp (result.triangle_iff.1.mp ((hasMinor_iff v).mp tested))
  · simpa only [if_neg tested] using
      result.linear_iff.2.mp (result.linear_iff.1.mp (fun minor => tested ((hasMinor_iff v).mpr minor)))

end HiveDichotomy

#print axioms HiveDichotomy.line_lt_triangle
#print axioms HiveDichotomy.formulas_agree_iff
#print axioms HiveDichotomy.ThreeBaseHives.count
#print axioms HiveDichotomy.three_base_hives_of_count
#print axioms HiveDichotomy.hasMinor_iff
#print axioms HiveDichotomy.no_minor_iff_collinear
#print axioms HiveDichotomy.zero_scale_unique
#print axioms HiveDichotomy.zero_scale_count
#print axioms HiveDichotomy.fin_count
#print axioms HiveDichotomy.collinear_counts
#print axioms HiveDichotomy.polynomial_count_value
#print axioms HiveDichotomy.constant_degree_excluded
#print axioms HiveDichotomy.hive_dichotomy
#print axioms HiveDichotomy.counts_disjoint
#print axioms HiveDichotomy.Dichotomy.linear_iff
#print axioms HiveDichotomy.Dichotomy.triangle_iff
#print axioms HiveDichotomy.Dichotomy.exclusive_counts
#print axioms HiveDichotomy.Dichotomy.count_at_two_of_minor_test

