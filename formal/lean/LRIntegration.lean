import TypeASteinberg
import KostantChamberConstruction
import HivePlanarExistence
import Certificates

namespace EhrhartCells

open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR

/-- K103's signed stretch agrees with a rational polynomial on a tail for every
    partition boundary. The two Kostant implementations count the same flows. -/
theorem signed_lr_eventual (b : PartitionBoundary n) :
    EventualRationalPolynomialLaw (signedStretch b) := by
  obtain ⟨chambers⟩ := TypeA.Kostant.kostantChamberData_exists n
  exact TypeA.eventual_signed_stretch b chambers
    (TypeA.steinbergExpansion_of_counts b chambers.counts)

/-- All scales of a two-dimensional signed LR hive, including scale zero. -/
theorem signed_lr_planar_polynomiality {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (A : HiveTriangleLift n h 1)
    (plane : ∀ t : Nat, 0 < t → ∀ y : Fiber n h t, A.InPlane (t : Int) y.val) :
    ∃ P : Quadratic, PolynomialLaw (signedStretch b) P ∧ P.numerator 0 = P.denominator :=
  signed_lr_polynomiality_of_eventual rim A plane (signed_lr_eventual b)

/-- A noncollinear base triple and a quadratic bound also suffice to identify
    the two-dimensional fiber for the exact LR law. -/
theorem signed_lr_planar_polynomiality_of_growth {h : Height} {b : PartitionBoundary n}
    {v : ThreeBaseHives n h} (rim : HasPartitionBoundary h b) (minor : ThreePointMinor v)
    (growth : GrowthAtMostTwo (signedStretch b)) :
    ∃ P : Quadratic, PolynomialLaw (signedStretch b) P ∧ P.numerator 0 = P.denominator :=
  signed_lr_polynomiality_of_eventual_and_growth rim minor growth (signed_lr_eventual b)

private theorem signed_lr_at_one (b : PartitionBoundary n) :
    signedStretch b 1 = signedMultiplicity b := by
  have oneScale : b.scale 1 = b := by
    cases b
    congr 1 <;> (cases ‹HiveFlowTransport.Partition n›; simp [PartitionBoundary.scale, HiveFlowTransport.Partition.scale])
  exact congrArg signedMultiplicity oneScale

/-- The full hive classification at multiplicity three, with the exact
    normalized polynomial and the geometry of the triangle branch. -/
theorem signed_lr_axis_three_hive_dichotomy {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (atOne : signedMultiplicity b = 3)
    (growth : GrowthAtMostTwo (signedStretch b)) :
    ∃ (v : ThreeBaseHives n h) (P : Quadratic), PolynomialLaw (signedStretch b) P ∧
      P.numerator 0 = P.denominator ∧ Dichotomy v P := by
  let model := littlewood_richardson_hives rim
  have count : HasCount (Fiber n h 1) 3 := by
    have counted : HasCount (Fiber n h 1) (signedStretch b 1) := model.hiveCount 1
    rwa [signed_lr_at_one, atOne] at counted
  obtain ⟨v⟩ := three_base_hives_of_count count
  have normalized : ∃ P : Quadratic,
      PolynomialLaw (signedStretch b) P ∧ P.numerator 0 = P.denominator := by
    by_cases minor : ThreePointMinor v
    · exact signed_lr_planar_polynomiality_of_growth rim minor growth
    · let P : Quadratic := ⟨1, by decide, 0, 2, 1⟩
      have line t : signedStretch b t = lineCount t := by
        cases t with
        | zero => exact signed_lr_stretch_zero rim
        | succ t =>
          exact count_unique (model.hiveCount (t + 1))
            (collinear_counts rim v ((no_minor_iff_collinear v).mp minor) (t + 1) (by omega))
      refine ⟨P, fun t => ?_, by decide⟩
      rw [line t]
      simp [P, Quadratic.numerator, lineCount]
  obtain ⟨P, law, zero⟩ := normalized
  have counts : PolynomialCounts n h P :=
    ⟨zero, fun t _ => ⟨signedStretch b t, model.hiveCount t, law t⟩⟩
  exact ⟨v, P, law, zero, hive_dichotomy rim v counts (hive_reciprocity_input v P counts)⟩

theorem signed_lr_axis_three_of_rim {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (atOne : signedMultiplicity b = 3)
    (growth : GrowthAtMostTwo (signedStretch b)) :
    (∀ t : Nat, signedStretch b t = lineCount t) ∨
      (∀ t : Nat, signedStretch b t = triangleCount t) := by
  let model := littlewood_richardson_hives rim
  obtain ⟨_, _, _, _, classification⟩ := signed_lr_axis_three_hive_dichotomy rim atOne growth
  rcases classification.positive with line | triangle
  · left
    intro t
    cases t with
    | zero => exact signed_lr_stretch_zero rim
    | succ t => exact count_unique (model.hiveCount (t + 1)) (line.2.2 (t + 1) (by omega))
  · right
    intro t
    cases t with
    | zero => exact signed_lr_stretch_zero rim
    | succ t => exact count_unique (model.hiveCount (t + 1)) (triangle.2.2.1 (t + 1) (by omega))
/-- For every K103 partition boundary, multiplicity three and the explicit
    eventual quadratic bound suffice for the complete single-axis law. -/
theorem signed_lr_axis_three (b : PartitionBoundary n) (atOne : signedMultiplicity b = 3)
    (growth : GrowthAtMostTwo (signedStretch b)) :
    (∀ t : Nat, signedStretch b t = lineCount t) ∨
      (∀ t : Nat, signedStretch b t = triangleCount t) :=
  signed_lr_axis_three_of_rim (HiveLRArrays.boundaryHeight_rim b) atOne growth

/-- At scale two the values 5 and 6 distinguish the two laws. -/
theorem signed_lr_axis_three_at_two (b : PartitionBoundary n) (atOne : signedMultiplicity b = 3)
    (growth : GrowthAtMostTwo (signedStretch b)) :
    (signedStretch b 2 = 5 ∧ ∀ t : Nat, signedStretch b t = lineCount t) ∨
      (signedStretch b 2 = 6 ∧ ∀ t : Nat, signedStretch b t = triangleCount t) := by
  rcases signed_lr_axis_three b atOne growth with linear | quadratic
  · exact Or.inl ⟨linear 2, linear⟩
  · exact Or.inr ⟨quadratic 2, quadratic⟩

namespace IntegrationFixtures

/-- The noncollinear rank-four fixture uses the reconstructed polynomial and
    reciprocity to force its numerator and denominator ratio. -/
theorem rank_four_polynomial : PolynomialLaw (signedStretch K12.boundary) K12.polynomial := by
  let v := TriangleCertificate.vertices
  have minor : ThreePointMinor v := (hasMinor_iff v).mp TriangleCertificate.minor_test
  obtain ⟨A, ha, hb, hc⟩ := orient_base v minor
  have plane (t : Nat) (_ : 0 < t) (y : Fiber 4 K12.rimHeight t) : A.InPlane t y.val := by
    obtain ⟨⟨⟨i, j, k⟩, total⟩, rfl⟩ := K12.direct_surjection t y
    apply A.plane_of_representation (m := 1) (r := (i, j, k)) (by decide)
    · simp only [Int.natCast_one, Int.one_mul, HiveTriangleLift.rowTotal]
      exact_mod_cast total
    · intro p
      simp only [HiveTriangleLift.sumVertices, ha, hb, hc, Int.one_mul]
      rfl
  obtain ⟨P, law, zero⟩ := signed_lr_planar_polynomiality K12.has_partition_boundary A plane
  let model := littlewood_richardson_hives K12.has_partition_boundary
  have counts : PolynomialCounts 4 K12.rimHeight P :=
    ⟨zero, fun t _ => ⟨signedStretch K12.boundary t, model.hiveCount t, law t⟩⟩
  have atOne := polynomial_count_value counts (by decide : 0 < 1) v.count
  rw [Int.mul_comm] at atOne
  obtain ⟨p, q, nz⟩ := minor
  have atNegOne := polynomial_at_neg_one
    (hive_reciprocity_at_neg_one counts (v := v) ⟨p, q, nz⟩)
    (no_interior_lattice K12.has_partition_boundary v.exhaustive nz)
  intro t
  have forced := (forced_quadratic P zero atOne atNegOne).2 (t : Int)
  rw [law t, Int.mul_left_comm 2 P.denominator] at forced
  have normalized := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt P.positive) forced
  change (1 : Int) * ((t : Int) * t) + 3 * t + 2 = 2 * (signedStretch K12.boundary t : Int)
  rw [normalized]
  simp only [Int.one_mul, Int.add_mul, Int.mul_add]
  omega

theorem rank_four_count (t : Nat) :
    signedStretch K12.boundary t = triangleCount t := by
  have count := rank_four_polynomial t
  have twice : 2 * (triangleCount t : Int) = ((t : Int) + 1) * ((t : Int) + 2) := by
    exact_mod_cast twice_triangle_count t
  change (1 : Int) * ((t : Int) * t) + 3 * t + 2 =
    2 * (signedStretch K12.boundary t : Int) at count
  simp only [Int.one_mul, Int.add_mul, Int.mul_add] at twice
  omega

theorem rank_four_zero : signedStretch K12.boundary 0 = 1 :=
  signed_lr_stretch_zero K12.has_partition_boundary

theorem rank_four_low_scales :
    ([0, 1, 2, 3] : List Nat).map (signedStretch K12.boundary) = [1, 3, 6, 10] := by
  simp only [List.map_cons, List.map_nil, rank_four_count]
  decide

private def twoParts (a b : Nat) (decreasing : b ≤ a) : HiveFlowTransport.Partition 2 where
  part i := if i.val = 0 then a else b
  decreasing := by
    intro i j order
    change i.val ≤ j.val at order
    by_cases start : i.val = 0 <;> by_cases finish : j.val = 0 <;>
      simp [start, finish] <;> omega

/-- This balanced boundary has empty positive fibers but its apex is a
    singleton. The exact all-scale assertion therefore needs geometric scope. -/
def infeasibleBoundary : PartitionBoundary 2 :=
  ⟨twoParts 2 0 (by decide), twoParts 0 0 (by decide), twoParts 1 1 (by decide), by decide⟩

private abbrev infeasibleRim : Height := HiveLRArrays.boundaryHeight infeasibleBoundary

theorem infeasible_positive (t : Nat) (ht : 0 < t) : signedStretch infeasibleBoundary t = 0 := by
  let edge : Segment := ⟨(0, 1), .east⟩
  have dom : DomainRhombus (Inside 2) edge := by unfold DomainRhombus Inside; decide
  have hBad : rh infeasibleRim edge = -1 := by decide
  have empty (y : Fiber 2 infeasibleRim t) : False := by
    have feas := y.property.1 edge dom
    have exterior (p : Pt) (hp : Inside 2 p) : ¬ Interior 2 p := by
      intro q
      obtain ⟨x, y⟩ := p
      simp only [Interior] at q
      omega
    unfold DomainRhombus at dom
    unfold rh at feas hBad
    rw [y.property.2 _ (exterior _ dom.1), y.property.2 _ (exterior _ dom.2.1),
      y.property.2 _ (exterior _ dom.2.2.1), y.property.2 _ (exterior _ dom.2.2.2)] at feas
    simp only [scaled, slack] at feas hBad
    have expanded := congrArg (fun z : Int => (t : Int) * z) hBad
    simp only [Int.mul_sub, Int.mul_add, Int.mul_neg, Int.mul_one] at expanded
    omega
  let model := littlewood_richardson_hives (HiveLRArrays.boundaryHeight_rim infeasibleBoundary)
  exact count_unique (model.hiveCount t) ⟨[], by simp, fun y => False.elim (empty y), rfl⟩

theorem infeasible_no_exact : ¬ RationalPolynomialLaw (signedStretch infeasibleBoundary) := by
  rintro ⟨D, Dpos, cs, law⟩
  have tail (t : Nat) (ht : 1 ≤ t) :
      1 * PolynomialGrowth.evaluate cs t = D * PolynomialGrowth.evaluate [] t := by
    rw [law t, infeasible_positive t (by omega)]
    simp [PolynomialGrowth.evaluate]
  have atZero := PolynomialGrowth.cross_mul_eq_of_eventual tail 0
  have countZero := law 0
  simp only [Int.natCast_zero, signed_lr_stretch_zero (HiveLRArrays.boundaryHeight_rim infeasibleBoundary),
    Int.natCast_one, Int.mul_one] at countZero
  simp only [Int.one_mul, PolynomialGrowth.evaluate, Int.mul_zero] at atZero
  omega
end IntegrationFixtures
end EhrhartCells

#print axioms EhrhartCells.signed_lr_eventual
#print axioms EhrhartCells.signed_lr_planar_polynomiality
#print axioms EhrhartCells.signed_lr_planar_polynomiality_of_growth

#print axioms EhrhartCells.signed_lr_axis_three_hive_dichotomy
#print axioms EhrhartCells.signed_lr_axis_three_of_rim
#print axioms EhrhartCells.signed_lr_axis_three
#print axioms EhrhartCells.signed_lr_axis_three_at_two
#print axioms EhrhartCells.IntegrationFixtures.rank_four_polynomial
#print axioms EhrhartCells.IntegrationFixtures.rank_four_zero
#print axioms EhrhartCells.IntegrationFixtures.rank_four_count

#print axioms EhrhartCells.IntegrationFixtures.rank_four_low_scales
#print axioms EhrhartCells.IntegrationFixtures.infeasible_positive
#print axioms EhrhartCells.IntegrationFixtures.infeasible_no_exact
