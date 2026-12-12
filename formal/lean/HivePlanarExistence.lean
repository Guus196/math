import HalfPlaneMesh
import PlanarNormalization
import LRReciprocity
import TypeAChambers

namespace EhrhartCells.Homogeneous

private theorem halfPlaneSystem_iff {rows : List Row} {q : Nat} {u v : Int} :
    HiveTriangleLift.HalfPlaneSystem rows q u v ↔ Feasible rows ((q : Int), u, v) := Iff.rfl

theorem unit_anchor {rows : List Row} (unit : ContainsUnitTriangle rows) :
    StrictSystem rows (3, 1, 1) := by
  intro r hr
  have a := (halfPlaneSystem_iff.mp (unit 1 0 0 (by decide) (by decide) (by decide))) r hr
  have b := (halfPlaneSystem_iff.mp (unit 1 1 0 (by decide) (by decide) (by decide))) r hr
  have c := (halfPlaneSystem_iff.mp (unit 1 0 1 (by decide) (by decide) (by decide))) r hr
  simp only [slack, Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add] at a b c
  by_cases positive : 0 < slack r (3, 1, 1)
  · exact Or.inr positive
  · left
    simp only [slack, Int.one_mul] at positive
    apply Prod.ext
    · change r.1 = 0
      omega
    · apply Prod.ext
      · change r.2.1 = 0
        omega
      · change r.2.2 = 0
        omega

private theorem bounded_in_square {rows : List Row} (B : Nat)
    (bound : ∀ (q : Nat) (u v : Int), HiveTriangleLift.HalfPlaneSystem rows q u v →
      u.natAbs ≤ q * B ∧ v.natAbs ≤ q * B)
    (p : Row) (hp : 0 < p.1) (feasible : Feasible rows p) : InSquare ((B : Int) + 1) p := by
  have height : (p.1.toNat : Int) = p.1 := Int.toNat_of_nonneg (Int.le_of_lt hp)
  have region : Feasible rows ((p.1.toNat : Int), p.2.1, p.2.2) := by
    rw [height]
    exact feasible
  obtain ⟨x, y⟩ := bound p.1.toNat p.2.1 p.2.2 (halfPlaneSystem_iff.mpr region)
  have int_bound (z : Int) (hz : z.natAbs ≤ p.1.toNat * B) :
      (z.natAbs : Int) ≤ ((B : Int) + 1) * p.1 := by
    have cast : (z.natAbs : Int) ≤ ((p.1.toNat * B : Nat) : Int) := by omega
    rw [Int.natCast_mul, height, Int.mul_comm p.1 (B : Int)] at cast
    exact Int.le_trans cast (Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hp))
  have xb := int_bound p.2.1 x
  have yb := int_bound p.2.2 y
  have xu := Int.le_natAbs (a := p.2.1)
  have yu := Int.le_natAbs (a := p.2.2)
  have xl := Int.le_natAbs (a := -p.2.1)
  have yl := Int.le_natAbs (a := -p.2.2)
  rw [Int.natAbs_neg] at xl yl
  unfold InSquare
  omega

/-- Recover closed coverage even when an intermediate cut only touches the
    edge or vertex of a discarded triangle. -/
theorem Mesh.exact_coverage {b : Int} {rows : List Row} (M : Mesh b rows)
    (fits : ∀ p : Row, 0 < p.1 → Feasible rows p → InSquare b p)
    (anchor : Row) (ha : 0 < anchor.1) (strict : StrictSystem rows anchor)
    (p : Row) (hp : 0 < p.1) : Covered M.cells p ↔ Feasible rows p := by
  constructor
  · rintro ⟨T, mem, inside⟩ r hr
    exact T.slack_nonneg r p (M.valid T mem r hr) inside
  · intro feasible
    apply covered_of_perturbations M.cells p anchor
    intro k
    let x := add (scale (k : Int) p) anchor
    have x_pos : 0 < x.1 := Int.add_pos_of_nonneg_of_pos
      (Int.mul_nonneg (by omega) (Int.le_of_lt hp)) ha
    have x_strict : StrictSystem rows x := by
      intro r hr
      by_cases zero : r = (0, 0, 0)
      · exact Or.inl zero
      · right
        change 0 < slack r (add (scale (k : Int) p) anchor)
        rw [slack_add, slack_scale]
        exact Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by omega) (feasible r hr))
          ((strict r hr).resolve_left zero)
    exact M.covered x (fits x x_pos (feasible_of_strict x_strict)) x_strict

/-- Compute a K115 triangulation from an explicit bounding box and a strictly
    feasible rational point, allowing zero rows anywhere in the system. -/
def triangulationOfBoundAndAnchor {rows : List Row} (B : Nat)
    (bound : ∀ (q : Nat) (u v : Int), HiveTriangleLift.HalfPlaneSystem rows q u v →
      u.natAbs ≤ q * B ∧ v.natAbs ≤ q * B)
    (anchor : Row) (ha : 0 < anchor.1) (strict : StrictSystem rows anchor) :
    RationalPlanarTriangulation rows :=
  let M := Mesh.build (b := (B : Int) + 1) (by omega) rows
  toPlanarTriangulation M.cells M.valid
    (fun q hq u v ok =>
      (M.exact_coverage (bounded_in_square B bound) anchor ha strict ((q : Int), u, v)
        (by omega)).mpr (halfPlaneSystem_iff.mp ok))
    M.separated

end EhrhartCells.Homogeneous

namespace EhrhartCells

open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR

/-- The geometric existence hypothesis in K115 follows from its stated
    boundedness and unit-triangle assumptions. -/
theorem bounded_planar_triangulation : BoundedPlanarTriangulation := by
  intro rows bounded unit
  obtain ⟨B, bound⟩ := bounded
  exact ⟨Homogeneous.triangulationOfBoundAndAnchor B bound (3, 1, 1) (by decide)
    (Homogeneous.unit_anchor unit)⟩

/-- The planar half-plane model of each concrete dimension-two hive admits the
    K115 certificate without a supplied triangulation. -/
theorem hive_planar_triangulation {n : Nat} {h : Height} (A : HiveTriangleLift n h 1) :
    Nonempty (RationalPlanarTriangulation A.halfPlanes) :=
  bounded_planar_triangulation A.halfPlanes A.parameter_region_bounded A.contains_unit_triangle

private theorem liftPlanar_in_plane {n : Nat} {h : Height} {d t : Nat}
    (A : HiveTriangleLift n h 1) (hd : 0 < d) (S : PlanarTriangle A.halfPlanes d)
    (y : Fiber n h t) (plane : A.InPlane (t : Int) y.val) :
    (A.liftPlanar hd S).InPlane (t : Int) y.val := by
  obtain ⟨u, v, _, value⟩ := A.parameter_of_hive_in_plane y plane
  let a : Row := (d, S.a.1, S.a.2)
  let b : Row := (d, S.b.1, S.b.2)
  let c : Row := (d, S.c.1, S.c.2)
  let point : Row := (((A.modulus * t : Nat) : Int), u, v)
  let m := Homogeneous.det a b c
  let r := Homogeneous.cramer a b c point
  have hm : 0 < m := by
    dsimp only [m, a, b, c]
    rw [Homogeneous.det_equal_height]
    exact Int.mul_pos (by omega) S.oriented
  have blend : Homogeneous.blend a b c r = Homogeneous.scale m point :=
    Homogeneous.blend_cramer a b c point
  have grade : (d : Int) * HiveTriangleLift.rowTotal r = m * ((A.modulus * t : Nat) : Int) := by
    have eq := congrArg Prod.fst blend
    simpa only [a, b, c, point, Homogeneous.blend, Homogeneous.add, Homogeneous.scale,
      HiveTriangleLift.rowTotal, Int.mul_add, Int.add_mul, Int.mul_comm (d : Int)] using eq
  have x : S.weightedX r = m * u := congrArg (fun w : Row => w.2.1) blend
  have z : S.weightedY r = m * v := congrArg (fun w : Row => w.2.2) blend
  have modulusPositive := A.modulus_pos
  apply (A.liftPlanar hd S).plane_of_representation (m := m * (A.modulus : Int)) (r := r)
    (Int.ne_of_gt (Int.mul_pos hm (by omega)))
  · rw [grade, Int.natCast_mul, Int.mul_assoc]
  · intro p
    have scaledValue := congrFun value p
    rw [A.sum_lifted hd S, grade, x, z]
    simp only [Int.mul_assoc, ← Int.mul_add]
    rw [← A.parameterHeight_affine, scaledValue]
    rfl

/-- An independent anchor and containment in its rational affine plane
    suffice for the half-open partition used by K115. -/
theorem hive_planar_half_open_triangulation {n : Nat} {h : Height}
    (A : HiveTriangleLift n h 1)
    (plane : ∀ t : Nat, 0 < t → ∀ y : Fiber n h t, A.InPlane (t : Int) y.val) :
    Nonempty (HiveTriangulation n h) := by
  obtain ⟨certificate⟩ := hive_planar_triangulation A
  let tr := A.closed_triangulation_of_plane plane certificate
  apply tr.with_reference_of_plane _ (by decide : 0 < 1) A.a
  intro T mem t ht y
  obtain ⟨S, _, rfl⟩ := List.mem_map.mp mem
  exact liftPlanar_in_plane A certificate.degree_pos S y (plane t ht y)

theorem HiveTriangulation.closedTotal_zero {n : Nat} {h : Height} (tr : HiveTriangulation n h) :
    closedTotal 0 tr.partition.pieces = 1 :=
  count_unique ((tr.closedCoverAll 0).count (count_closed_pieces 0 tr.partition.pieces))
    (zero_scale_count n h)

theorem HiveTriangulation.polynomiality_of_eventual {n : Nat} {h : Height}
    (tr : HiveTriangulation n h) {f : Nat → Nat}
    (counts : ∀ t, HasCount (Fiber n h t) (f t))
    (eventual : EventualRationalPolynomialLaw f) : HasPolynomialAtMostTwo f := by
  have agrees (t : Nat) : f t = closedTotal t tr.partition.pieces :=
    count_unique (counts t) ((tr.closedCoverAll t).count (count_closed_pieces t tr.partition.pieces))
  obtain ⟨D, Dpos, coeffs, N, tail⟩ := eventual
  have exactLaw := closedTotal_exact_of_eventual tr.partition.degree tr.partition.degree_pos
    tr.partition.pieces tr.partition.sameDegree
    (fun t ht => by rw [← agrees]; exact tail t ht)
  have rationalLaw : RationalPolynomialLaw f :=
    ⟨D, Dpos, coeffs, fun t => by rw [agrees]; exact exactLaw t⟩
  have growth : GrowthAtMostTwo f := by
    obtain ⟨C, start, bound⟩ := closedTotal_growth tr.partition.pieces
    exact ⟨C, start, fun t ht => by rw [agrees]; exact bound t ht⟩
  exact lrPolynomialDegreeBridge_of_polynomiality rationalLaw growth

theorem signed_lr_stretch_zero {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) : signedStretch b 0 = 1 :=
  lr_zero (littlewood_richardson_hives rim)

/-- A polynomial on a tail gives the unique rational quadratic law for
    the modeled LR stretch, at every natural scale. -/
theorem signed_lr_polynomiality_of_eventual {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (A : HiveTriangleLift n h 1)
    (plane : ∀ t : Nat, 0 < t → ∀ y : Fiber n h t, A.InPlane (t : Int) y.val)
    (eventual : EventualRationalPolynomialLaw (signedStretch b)) :
    ∃ P : Quadratic, PolynomialLaw (signedStretch b) P ∧ P.numerator 0 = P.denominator := by
  obtain ⟨tr⟩ := hive_planar_half_open_triangulation A plane
  obtain ⟨P, law⟩ := tr.polynomiality_of_eventual (littlewood_richardson_hives rim).hiveCount eventual
  exact ⟨P, law, by simpa only [signed_lr_stretch_zero rim, Int.natCast_one, Int.mul_one] using law 0⟩

theorem signed_lr_polynomiality_of_eventual_and_growth
    {n : Nat} {h : Height} {b : PartitionBoundary n} {v : ThreeBaseHives n h}
    (rim : HasPartitionBoundary h b) (minor : ThreePointMinor v)
    (growth : GrowthAtMostTwo (signedStretch b))
    (eventual : EventualRationalPolynomialLaw (signedStretch b)) :
    ∃ P : Quadratic, PolynomialLaw (signedStretch b) P ∧ P.numerator 0 = P.denominator := by
  obtain ⟨A, _, _, _⟩ := orient_base v minor
  exact signed_lr_polynomiality_of_eventual rim A
    (affine_dimension_two_of_eventual_quadratic_bound A
      (littlewood_richardson_hives rim).hiveCount growth) eventual

/-- The two-dimensional LR law from the Type A chamber data and the
    Steinberg expansion for the coefficient computed by K103. -/
theorem signed_lr_polynomiality_of_typeA {n : Nat} {h : Height}
    {b : PartitionBoundary n} {K : TypeA.Weight n → Nat}
    (rim : HasPartitionBoundary h b) (A : HiveTriangleLift n h 1)
    (plane : ∀ t : Nat, 0 < t → ∀ y : Fiber n h t, A.InPlane (t : Int) y.val)
    (data : TypeA.KostantChamberData K) (steinberg : TypeA.SteinbergExpansion b K) :
    ∃ P : Quadratic, PolynomialLaw (signedStretch b) P ∧ P.numerator 0 = P.denominator :=
  signed_lr_polynomiality_of_eventual rim A plane (TypeA.eventual_signed_stretch b data steinberg)

theorem hive_reciprocity_input {n : Nat} {h : Height} : HiveDichotomy.LR.HiveReciprocityInput n h :=
  hive_input_of_bounded_planar_triangulation bounded_planar_triangulation

theorem hive_reciprocity_at_neg_one {n : Nat} {h : Height} {v : ThreeBaseHives n h} {P : Quadratic}
    (law : PolynomialCounts n h P) (minor : ThreePointMinor v) : ReciprocityAtOne n h P :=
  hive_reciprocity_input v P law minor

theorem signed_lr_axis_dichotomy_via_clipping {n : Nat} {h : Height}
    {b : PartitionBoundary n} {P : Quadratic}
    (rim : HasPartitionBoundary h b) (atOne : signedMultiplicity b = 3)
    (law : PolynomialLaw (stretch (fun {_} boundary => signedMultiplicity boundary) b) P) :
    (P.quadratic = 0 ∧ PositiveLaw (stretch (fun {_} boundary => signedMultiplicity boundary) b)
      lineCount) ∨
    (P.quadratic ≠ 0 ∧ PositiveLaw (stretch (fun {_} boundary => signedMultiplicity boundary) b)
      triangleCount) :=
  signed_lr_axis_dichotomy rim atOne law bounded_planar_triangulation

end EhrhartCells

#print axioms EhrhartCells.Homogeneous.Mesh.exact_coverage
#print axioms EhrhartCells.Homogeneous.triangulationOfBoundAndAnchor
#print axioms EhrhartCells.bounded_planar_triangulation
#print axioms EhrhartCells.hive_planar_triangulation
#print axioms EhrhartCells.hive_planar_half_open_triangulation
#print axioms EhrhartCells.HiveTriangulation.closedTotal_zero
#print axioms EhrhartCells.HiveTriangulation.polynomiality_of_eventual
#print axioms EhrhartCells.signed_lr_stretch_zero
#print axioms EhrhartCells.signed_lr_polynomiality_of_eventual
#print axioms EhrhartCells.signed_lr_polynomiality_of_eventual_and_growth
#print axioms EhrhartCells.signed_lr_polynomiality_of_typeA
#print axioms EhrhartCells.hive_reciprocity_input
#print axioms EhrhartCells.hive_reciprocity_at_neg_one
#print axioms EhrhartCells.signed_lr_axis_dichotomy_via_clipping

