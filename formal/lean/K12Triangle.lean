import HiveRationalTriangle

namespace HiveEhrhart.K12

open HiveLocal HiveRigidity HiveTriangle HiveFlowTransport

/-- K12 uses Rassart's labels aᵢⱼ. The internal point here is (j,i)
so that λ follows the east rim and ν the north rim. -/
def rimHeight : Height
  | (1, 0) => 3
  | (2, 0) => 5
  | (3, 0) => 6
  | (4, 0) => 6
  | (3, 1) => 9
  | (2, 2) => 10
  | (1, 3) => 10
  | (0, 4) => 10
  | (0, 1) => 4
  | (0, 2) => 7
  | (0, 3) => 9
  | _ => 0

def partition (a b c d : Nat) (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) :
    Partition 4 where
  part k := [a, b, c, d][k.val]'k.isLt
  decreasing := by
    intro i j order
    have iCases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    have jCases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
    change i.val ≤ j.val at order
    rcases iCases with hi | hi | hi | hi <;>
      rcases jCases with hj | hj | hj | hj <;>
      simp only [hi, hj, List.getElem_cons_zero, List.getElem_cons_succ] <;> omega

def boundary : PartitionBoundary 4 where
  lambda := partition 3 2 1 0 (by decide) (by decide) (by decide)
  mu := partition 3 1 0 0 (by decide) (by decide) (by decide)
  nu := partition 4 3 2 1 (by decide) (by decide) (by decide)
  balance := by decide

theorem has_partition_boundary : HasPartitionBoundary rimHeight boundary := by
  unfold HasPartitionBoundary
  decide

def height (t : Nat) (x y z : Int) (p : Pt) : Int :=
  if p = (1, 1) then x else
    if p = (2, 1) then y else
      if p = (1, 2) then z else scaled t rimHeight p

private theorem interior_iff (p : Pt) :
    Interior 4 p ↔ p = (1, 1) ∨ p = (2, 1) ∨ p = (1, 2) := by
  rcases p with ⟨i, j⟩
  simp only [Interior, Prod.mk.injEq]
  omega

private theorem height_on_rim (t : Nat) (x y z : Int) (p : Pt) (outside : ¬ Interior 4 p) :
    height t x y z p = scaled t rimHeight p := by
  have excluded := mt (interior_iff p).mpr outside
  simp only [not_or] at excluded
  simp [height, excluded.1, excluded.2.1, excluded.2.2]

/-- Every board rhombus is one of the eighteen closed instances below.
Lean checks its slack on each of the three base heights. -/
theorem vertex_slacks (e : Segment) (dom : DomainRhombus (Inside 4) e) :
    0 ≤ rh (height 1 6 8 9) e ∧ 0 ≤ rh (height 1 7 8 9) e ∧ 0 ≤ rh (height 1 7 9 9) e := by
  obtain ⟨⟨i, j⟩, axis⟩ := e
  cases axis with
  | east =>
    simp only [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at dom
    have shapes : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
        (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by omega
    rcases shapes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  | north =>
    simp only [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at dom
    have shapes : (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 0) ∨
        (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by omega
    rcases shapes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  | diag =>
    simp only [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at dom
    have shapes : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) ∨
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 0 ∧ j = 2) := by omega
    rcases shapes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

def a : Fiber 4 rimHeight 1 :=
  ⟨height 1 6 8 9, fun e dom => (vertex_slacks e dom).1, height_on_rim 1 6 8 9⟩

def b : Fiber 4 rimHeight 1 :=
  ⟨height 1 7 8 9, fun e dom => (vertex_slacks e dom).2.1, height_on_rim 1 7 8 9⟩

def c : Fiber 4 rimHeight 1 :=
  ⟨height 1 7 9 9, fun e dom => (vertex_slacks e dom).2.2, height_on_rim 1 7 9 9⟩

theorem nonzero_minor :
    determinant (difference b.val a.val) (difference c.val a.val) (1, 1) (2, 1) ≠ 0 := by decide

private theorem coordinates_height {t : Nat} (f : Fiber 4 rimHeight t) :
    f.val = height t (f.val (1, 1)) (f.val (2, 1)) (f.val (1, 2)) := by
  funext p
  by_cases inside : Interior 4 p
  · rcases (interior_iff p).mp inside with rfl | rfl | rfl <;> simp [height]
  · rw [height_on_rim _ _ _ _ _ inside]
    exact f.property.2 p inside

private theorem five_slacks (t : Nat) (x y z : Int) :
    rh (height t x y z) ⟨(0, 3), .east⟩ = 9 * (t : Int) - z ∧
    rh (height t x y z) ⟨(1, 2), .north⟩ = z - 9 * (t : Int) ∧
    rh (height t x y z) ⟨(2, 0), .diag⟩ = y - 8 * (t : Int) ∧
    rh (height t x y z) ⟨(1, 0), .diag⟩ = x + 2 * (t : Int) - y ∧
    rh (height t x y z) ⟨(0, 0), .diag⟩ = 7 * (t : Int) - x := by
  change (t : Int) * 9 + (t : Int) * 10 - (t : Int) * 10 - z = _ ∧
    z + (t : Int) * 10 - (t : Int) * 9 - (t : Int) * 10 = _ ∧
    (t : Int) * 6 + y - (t : Int) * 5 - (t : Int) * 9 = _ ∧
    (t : Int) * 5 + x - (t : Int) * 3 - y = _ ∧
    (t : Int) * 3 + (t : Int) * 4 - (t : Int) * 0 - x = _
  omega

theorem coordinate_bounds {t : Nat} (f : Fiber 4 rimHeight t) :
    f.val (1, 2) = 9 * (t : Int) ∧
      0 ≤ f.val (2, 1) - 8 * (t : Int) ∧
      f.val (2, 1) - 8 * (t : Int) ≤ f.val (1, 1) - 6 * (t : Int) ∧
      f.val (1, 1) - 6 * (t : Int) ≤ (t : Int) := by
  let x := f.val (1, 1)
  let y := f.val (2, 1)
  let z := f.val (1, 2)
  have feasible : Feasible 4 (height t x y z) := coordinates_height f ▸ f.property.1
  obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := five_slacks t x y z
  have b₁ := s₁ ▸ feasible ⟨(0, 3), .east⟩ (by unfold DomainRhombus Inside; decide)
  have b₂ := s₂ ▸ feasible ⟨(1, 2), .north⟩ (by unfold DomainRhombus Inside; decide)
  have b₃ := s₃ ▸ feasible ⟨(2, 0), .diag⟩ (by unfold DomainRhombus Inside; decide)
  have b₄ := s₄ ▸ feasible ⟨(1, 0), .diag⟩ (by unfold DomainRhombus Inside; decide)
  have b₅ := s₅ ▸ feasible ⟨(0, 0), .diag⟩ (by unfold DomainRhombus Inside; decide)
  change z = _ ∧ 0 ≤ y - _ ∧ y - _ ≤ x - _ ∧ x - _ ≤ _
  omega

/-- Direct certificate for this boundary, independently of any
polynomial or reciprocity hypothesis. -/
theorem direct_surjection (t : Nat) (f : Fiber 4 rimHeight t) :
    ∃ s : Triple t, trianglePoint a b c s = f := by
  obtain ⟨z, lower, middle, upper⟩ := coordinate_bounds f
  let i := (7 * (t : Int) - f.val (1, 1)).toNat
  let j := (f.val (1, 1) + 2 * (t : Int) - f.val (2, 1)).toNat
  let k := (f.val (2, 1) - 8 * (t : Int)).toNat
  have hi : (i : Int) = 7 * (t : Int) - f.val (1, 1) :=
    Int.toNat_of_nonneg (by omega)
  have hj : (j : Int) = f.val (1, 1) + 2 * (t : Int) - f.val (2, 1) :=
    Int.toNat_of_nonneg (by omega)
  have hk : (k : Int) = f.val (2, 1) - 8 * (t : Int) :=
    Int.toNat_of_nonneg lower
  have sum : i + j + k = t := by omega
  let s : Triple t := ⟨(i, j, k), sum⟩
  refine ⟨s, Subtype.ext (funext fun p => ?_)⟩
  by_cases inside : Interior 4 p
  · rcases (interior_iff p).mp inside with rfl | rfl | rfl
    · change (i : Int) * 6 + (j : Int) * 7 + (k : Int) * 7 = f.val (1, 1)
      omega
    · change (i : Int) * 8 + (j : Int) * 8 + (k : Int) * 9 = f.val (2, 1)
      omega
    · change (i : Int) * 9 + (j : Int) * 9 + (k : Int) * 9 = f.val (1, 2)
      omega
  · exact ((trianglePoint a b c s).property.2 p inside).trans (f.property.2 p inside).symm

theorem scale_one_exhaustive (f : Fiber 4 rimHeight 1) : f = a ∨ f = b ∨ f = c := by
  obtain ⟨⟨⟨i, j, k⟩, sum⟩, rfl⟩ := direct_surjection 1 f
  change i + j + k = 1 at sum
  have cases : (i = 1 ∧ j = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 1 ∧ k = 0) ∨
      (i = 0 ∧ j = 0 ∧ k = 1) := by omega
  rcases cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl (Subtype.ext (funext fun p => by simp [trianglePoint, vertexSum]))
  · exact Or.inr (Or.inl (Subtype.ext (funext fun p => by simp [trianglePoint, vertexSum])))
  · exact Or.inr (Or.inr (Subtype.ext (funext fun p => by simp [trianglePoint, vertexSum])))

def polynomial : Quadratic := ⟨2, by decide, 1, 3, 2⟩

theorem direct_polynomial_counts : PolynomialCounts 4 rimHeight polynomial := by
  refine ⟨by decide, fun t _ => ⟨triangleCount t, ?_, ?_⟩⟩
  · exact count_of_bijection (trianglePoint a b c) (fun {_ _} => trianglePoint_injective nonzero_minor)
      (direct_surjection t) (triple_count t)
  · have doubled : 2 * (triangleCount t : Int) = ((t : Int) + 1) * ((t : Int) + 2) := by
      exact_mod_cast twice_triangle_count t
    change 1 * ((t : Int) * (t : Int)) + 3 * (t : Int) + 2 = 2 * (triangleCount t : Int)
    rw [doubled]
    simp only [Int.one_mul, Int.mul_add, Int.add_mul, Int.mul_one]
    omega

theorem direct_no_interior : ¬ Nonempty (InteriorLattice 4 rimHeight) := by
  rintro ⟨⟨f, inside⟩⟩
  let e : Segment := ⟨(1, 0), .diag⟩
  let e' : Segment := ⟨(0, 0), .diag⟩
  have dom : DomainRhombus (Inside 4) e := by unfold e DomainRhombus Inside; decide
  have dom' : DomainRhombus (Inside 4) e' := by unfold e' DomainRhombus Inside; decide
  have bPositive : rh b.val e ≠ 0 := by decide
  have aPositive : rh a.val e' ≠ 0 := by decide
  rcases scale_one_exhaustive f with rfl | rfl | rfl
  · exact bPositive (inside e dom (by decide) 1 (by decide) b)
  · exact aPositive (inside e' dom' (by decide) 1 (by decide) a)
  · exact aPositive (inside e' dom' (by decide) 1 (by decide) a)

theorem direct_reciprocity_at_one : ReciprocityAtOne 4 rimHeight polynomial := by
  exact ⟨0, ⟨[], by simp, fun f => False.elim (direct_no_interior ⟨f⟩), rfl⟩, by decide⟩

theorem ehrhart_bijection (t : Nat) (positive : 0 < t) :
    (∀ i j : Triple t, trianglePoint a b c i = trianglePoint a b c j → i = j) ∧
      ∀ y : Fiber 4 rimHeight t, ∃ i : Triple t, trianglePoint a b c i = y := by
  obtain ⟨ab, ac, bc⟩ := vertices_distinct nonzero_minor
  exact positive_scales_of_degree_two has_partition_boundary ab ac bc scale_one_exhaustive
    direct_polynomial_counts (by decide) direct_reciprocity_at_one t positive

theorem rational_triangle (x : RationalHeight) :
    RationalHiveFiber 4 rimHeight x ↔ RationalClosedTriangle a.val b.val c.val x := by
  obtain ⟨ab, ac, bc⟩ := vertices_distinct nonzero_minor
  exact rational_fiber_eq_triangle_of_degree_two has_partition_boundary ab ac bc scale_one_exhaustive
    direct_polynomial_counts (by decide) direct_reciprocity_at_one x

def edgeMidpoint : RationalHeight :=
  divideHeight (trianglePoint a b c (⟨(0, 1, 1), by decide⟩ : Triple 2)).val 2 (by decide)

theorem rational_midpoint : RationalHiveFiber 4 rimHeight edgeMidpoint ∧
    edgeMidpoint (2, 1) = fraction 17 2 (by decide) ∧
    ¬ ∃ z : Int, edgeMidpoint (2, 1) = integralLabel z := by
  refine ⟨(rational_triangle edgeMidpoint).mpr ⟨2, by decide, ⟨(0, 1, 1), by decide⟩, rfl⟩,
    rfl, ?_⟩
  rintro ⟨z, hz⟩
  have cross := fraction_eq_iff.mp hz
  change (1 : Int) * 17 = 2 * z at cross
  omega

end HiveEhrhart.K12

#print axioms HiveEhrhart.K12.has_partition_boundary
#print axioms HiveEhrhart.K12.vertex_slacks
#print axioms HiveEhrhart.K12.nonzero_minor
#print axioms HiveEhrhart.K12.coordinate_bounds
#print axioms HiveEhrhart.K12.direct_surjection
#print axioms HiveEhrhart.K12.scale_one_exhaustive
#print axioms HiveEhrhart.K12.direct_polynomial_counts
#print axioms HiveEhrhart.K12.direct_no_interior
#print axioms HiveEhrhart.K12.direct_reciprocity_at_one
#print axioms HiveEhrhart.K12.ehrhart_bijection
#print axioms HiveEhrhart.K12.rational_triangle
#print axioms HiveEhrhart.K12.rational_midpoint

