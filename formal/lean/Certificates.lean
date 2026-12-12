import HiveDichotomy
import K12Triangle

namespace HiveDichotomy

open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart

namespace CollinearCertificate

def rimHeight : Height
  | (1, 0) => 5
  | (2, 0) => 8
  | (3, 0) => 9
  | (2, 1) => 14
  | (1, 2) => 17
  | (0, 3) => 18
  | (0, 1) => 8
  | (0, 2) => 14
  | _ => 0

private def partition (a b c : Nat) (ab : b ≤ a) (bc : c ≤ b) : Partition 3 where
  part k := [a, b, c][k.val]'k.isLt
  decreasing := by
    intro i j order
    have iCases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    have jCases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    change i.val ≤ j.val at order
    rcases iCases with hi | hi | hi <;>
      rcases jCases with hj | hj | hj <;>
      simp only [hi, hj, List.getElem_cons_zero, List.getElem_cons_succ] <;> omega

def boundary : PartitionBoundary 3 where
  lambda := partition 5 3 1 (by decide) (by decide)
  mu := partition 5 3 1 (by decide) (by decide)
  nu := partition 8 6 4 (by decide) (by decide)
  balance := by decide

theorem has_partition_boundary : HasPartitionBoundary rimHeight boundary := by
  unfold HasPartitionBoundary
  decide

def height (t : Nat) (x : Int) (p : Pt) : Int :=
  if p = (1, 1) then x else scaled t rimHeight p

private theorem interior_iff (p : Pt) : Interior 3 p ↔ p = (1, 1) := by
  rcases p with ⟨i, j⟩
  simp only [Interior, Prod.mk.injEq]
  omega

private theorem height_on_rim (t : Nat) (x : Int) (p : Pt) (outside : ¬ Interior 3 p) :
    height t x p = scaled t rimHeight p :=
  if_neg (mt (interior_iff p).mpr outside)

/-- Every original rhombus imposes one of the two interval inequalities. -/
theorem slack_formula (t : Nat) (x : Int) (e : Segment) (dom : DomainRhombus (Inside 3) e) :
    rh (height t x) e = x - 11 * (t : Int) ∨ rh (height t x) e = 13 * (t : Int) - x := by
  obtain ⟨⟨i, j⟩, axis⟩ := e
  cases axis with
  | east =>
    simp only [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at dom
    have shapes : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) := by omega
    rcases shapes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      change (t : Int) * 8 + x - (t : Int) * 14 - (t : Int) * 5 = _
      omega
    · right
      change (t : Int) * 14 + (t : Int) * 17 - (t : Int) * 18 - x = _
      omega
    · left
      change x + (t : Int) * 14 - (t : Int) * 17 - (t : Int) * 8 = _
      omega
  | north =>
    simp only [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at dom
    have shapes : (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 1) := by omega
    rcases shapes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      change (t : Int) * 5 + x - (t : Int) * 8 - (t : Int) * 8 = _
      omega
    · right
      change (t : Int) * 8 + (t : Int) * 14 - x - (t : Int) * 9 = _
      omega
    · left
      change x + (t : Int) * 17 - (t : Int) * 14 - (t : Int) * 14 = _
      omega
  | diag =>
    simp only [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at dom
    have shapes : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
    rcases shapes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right
      change (t : Int) * 5 + (t : Int) * 8 - (t : Int) * 0 - x = _
      omega
    · left
      change (t : Int) * 8 + x - (t : Int) * 5 - (t : Int) * 14 = _
      omega
    · left
      change x + (t : Int) * 14 - (t : Int) * 8 - (t : Int) * 17 = _
      omega

private theorem height_of_fiber {t : Nat} (f : Fiber 3 rimHeight t) :
    f.val = height t (f.val (1, 1)) := by
  funext p
  by_cases inside : Interior 3 p
  · rw [(interior_iff p).mp inside]
    rfl
  · rw [height_on_rim _ _ _ inside]
    exact f.property.2 p inside

theorem coordinate_bounds {t : Nat} (f : Fiber 3 rimHeight t) :
    11 * (t : Int) ≤ f.val (1, 1) ∧ f.val (1, 1) ≤ 13 * (t : Int) := by
  let x := f.val (1, 1)
  have feasible : Feasible 3 (height t x) := height_of_fiber f ▸ f.property.1
  have lower := feasible ⟨(1, 0), .diag⟩ (by unfold DomainRhombus Inside; decide)
  have upper := feasible ⟨(0, 0), .diag⟩ (by unfold DomainRhombus Inside; decide)
  change 0 ≤ (t : Int) * 8 + x - (t : Int) * 5 - (t : Int) * 14 at lower
  change 0 ≤ (t : Int) * 5 + (t : Int) * 8 - (t : Int) * 0 - x at upper
  change _ ≤ x ∧ x ≤ _
  omega

def point (t : Nat) (i : Fin (lineCount t)) : Fiber 3 rimHeight t := by
  let x := 11 * (t : Int) + (i.val : Int)
  refine ⟨height t x, fun e dom => ?_, height_on_rim t x⟩
  have bound := i.isLt
  unfold lineCount at bound
  rcases slack_formula t x e dom with lower | upper
  · rw [lower]
    dsimp [x]
    omega
  · rw [upper]
    dsimp [x]
    omega

private theorem point_injective (t : Nat) {i j : Fin (lineCount t)}
    (same : point t i = point t j) : i = j := by
  have coordinate := congrArg (fun f : Fiber 3 rimHeight t => f.val (1, 1)) same
  change 11 * (t : Int) + (i.val : Int) = 11 * (t : Int) + (j.val : Int) at coordinate
  exact Fin.ext (by omega)

theorem direct_surjection {t : Nat} (f : Fiber 3 rimHeight t) :
    ∃ i : Fin (lineCount t), point t i = f := by
  obtain ⟨lower, upper⟩ := coordinate_bounds f
  let i := (f.val (1, 1) - 11 * (t : Int)).toNat
  have intIndex : (i : Int) = f.val (1, 1) - 11 * (t : Int) :=
    Int.toNat_of_nonneg (by omega)
  refine ⟨⟨i, by unfold lineCount; omega⟩, Subtype.ext ?_⟩
  change height t (11 * (t : Int) + (i : Int)) = f.val
  rw [show 11 * (t : Int) + (i : Int) = f.val (1, 1) by omega]
  exact (height_of_fiber f).symm

theorem direct_count (t : Nat) : HasCount (Fiber 3 rimHeight t) (lineCount t) :=
  count_of_bijection (point t) (fun {_ _} => point_injective t) direct_surjection (fin_count (lineCount t))

def vertices : ThreeBaseHives 3 rimHeight where
  a := point 1 ⟨0, by decide⟩
  b := point 1 ⟨1, by decide⟩
  c := point 1 ⟨2, by decide⟩
  ab := fun same => (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val (point_injective 1 same))
  ac := fun same => (by decide : (0 : Nat) ≠ 2) (congrArg Fin.val (point_injective 1 same))
  bc := fun same => (by decide : (1 : Nat) ≠ 2) (congrArg Fin.val (point_injective 1 same))
  exhaustive := by
    intro f
    obtain ⟨⟨i, upper⟩, rfl⟩ := direct_surjection f
    change i < 3 at upper
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem collinear : HiveThree.Collinear vertices.a.val vertices.b.val vertices.c.val := by
  intro p q
  change (height 1 12 p - height 1 11 p) * (height 1 13 q - height 1 11 q) =
    (height 1 12 q - height 1 11 q) * (height 1 13 p - height 1 11 p)
  by_cases hp : p = (1, 1) <;> by_cases hq : q = (1, 1) <;> simp [height, hp, hq]

def polynomial : Quadratic := ⟨1, by decide, 0, 2, 1⟩

theorem direct_polynomial_counts : PolynomialCounts 3 rimHeight polynomial := by
  refine ⟨by decide, fun t _ => ⟨lineCount t, direct_count t, ?_⟩⟩
  simp [Quadratic.numerator, polynomial, lineCount, Int.natCast_add, Int.natCast_mul]

theorem minor_test : hasMinor vertices = false := by decide

theorem certifies_linear_branch :
    CountsAs 3 rimHeight lineCount ∧ HasCount (Fiber 3 rimHeight 2) 5 := by
  have absent := (no_minor_iff_collinear vertices).mpr collinear
  have result := hive_dichotomy has_partition_boundary vertices direct_polynomial_counts
    (fun minor => False.elim (absent minor))
  have atTwo : HasCount (Fiber 3 rimHeight 2) 5 := by
    simpa only [minor_test, Bool.false_eq_true, if_false] using result.count_at_two_of_minor_test
  exact ⟨result.linear_iff.2.mpr atTwo, atTwo⟩

theorem odd_sign_direct_reciprocity :
    ∃ k : Nat, HasCount (InteriorLattice 3 rimHeight) k ∧
      polynomial.numerator (-1) = -(polynomial.denominator * (k : Int)) := by
  have middleInside : InteriorSlack vertices.b := by
    intro e dom flat
    change rh (height 1 12) e = 0 at flat
    rcases slack_formula 1 12 e dom with value | value <;> omega
  have leftOutside : ¬ InteriorSlack vertices.a := by
    intro inside
    let e : Segment := ⟨(1, 0), .diag⟩
    have dom : DomainRhombus (Inside 3) e := by unfold e DomainRhombus Inside; decide
    exact (by decide : rh vertices.b.val e ≠ 0) (inside e dom (by decide) 1 (by decide) vertices.b)
  have rightOutside : ¬ InteriorSlack vertices.c := by
    intro inside
    let e : Segment := ⟨(0, 0), .diag⟩
    have dom : DomainRhombus (Inside 3) e := by unfold e DomainRhombus Inside; decide
    exact (by decide : rh vertices.b.val e ≠ 0) (inside e dom (by decide) 1 (by decide) vertices.b)
  refine ⟨1, ⟨[⟨vertices.b, middleInside⟩], by simp, ?_, rfl⟩, by decide⟩
  rintro ⟨f, inside⟩
  rcases vertices.exhaustive f with rfl | rfl | rfl
  · exact False.elim (leftOutside inside)
  · exact List.mem_singleton.mpr rfl
  · exact False.elim (rightOutside inside)

/-- The even sign would demand a negative cardinality for the line. -/
theorem even_sign_rejected : ¬ ReciprocityAtOne 3 rimHeight polynomial := by
  rintro ⟨k, _, value⟩
  change -1 = 1 * (k : Int) at value
  omega

end CollinearCertificate

namespace TriangleCertificate

def vertices : ThreeBaseHives 4 K12.rimHeight where
  a := K12.a
  b := K12.b
  c := K12.c
  ab := (vertices_distinct K12.nonzero_minor).1
  ac := (vertices_distinct K12.nonzero_minor).2.1
  bc := (vertices_distinct K12.nonzero_minor).2.2
  exhaustive := K12.scale_one_exhaustive

theorem minor_test : hasMinor vertices = true := by decide

theorem certifies_triangle_branch :
    CountsAs 4 K12.rimHeight triangleCount ∧
      HasCount (Fiber 4 K12.rimHeight 2) 6 ∧
      ∀ x : RationalHeight,
        RationalHiveFiber 4 K12.rimHeight x ↔ RationalClosedTriangle K12.a.val K12.b.val K12.c.val x := by
  have result := hive_dichotomy K12.has_partition_boundary vertices K12.direct_polynomial_counts
    (fun _ => K12.direct_reciprocity_at_one)
  have atTwo : HasCount (Fiber 4 K12.rimHeight 2) 6 := by
    simpa only [minor_test, if_true] using result.count_at_two_of_minor_test
  have selected := result.triangle_iff.2.mpr atTwo
  refine ⟨selected, atTwo, ?_⟩
  rcases result.positive with line | triangle
  · exact False.elim (counts_disjoint ⟨line.2.2, selected⟩)
  · exact triangle.2.2.2

end TriangleCertificate
end HiveDichotomy

#print axioms HiveDichotomy.CollinearCertificate.has_partition_boundary
#print axioms HiveDichotomy.CollinearCertificate.slack_formula
#print axioms HiveDichotomy.CollinearCertificate.coordinate_bounds
#print axioms HiveDichotomy.CollinearCertificate.direct_surjection
#print axioms HiveDichotomy.CollinearCertificate.direct_count
#print axioms HiveDichotomy.CollinearCertificate.collinear
#print axioms HiveDichotomy.CollinearCertificate.direct_polynomial_counts
#print axioms HiveDichotomy.CollinearCertificate.minor_test
#print axioms HiveDichotomy.CollinearCertificate.certifies_linear_branch
#print axioms HiveDichotomy.CollinearCertificate.odd_sign_direct_reciprocity
#print axioms HiveDichotomy.CollinearCertificate.even_sign_rejected
#print axioms HiveDichotomy.TriangleCertificate.minor_test
#print axioms HiveDichotomy.TriangleCertificate.certifies_triangle_branch

