import PlanarTriangulation
import LRInvolution

namespace EhrhartCells

open HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy HiveDichotomy.LR GeneralLR

/-- K103 supplies the correspondence in K73's single-axis theorem. The
    planar existence statement supplies its reciprocity input. -/
theorem signed_lr_axis_dichotomy {n : Nat} {h : Height} {b : PartitionBoundary n} {P : Quadratic}
    (rim : HasPartitionBoundary h b) (atOne : signedMultiplicity b = 3)
    (law : PolynomialLaw (stretch (fun {_} boundary => signedMultiplicity boundary) b) P)
    (triangulate : BoundedPlanarTriangulation) :
    (P.quadratic = 0 ∧ PositiveLaw (stretch (fun {_} boundary => signedMultiplicity boundary) b)
      lineCount) ∨
    (P.quadratic ≠ 0 ∧ PositiveLaw (stretch (fun {_} boundary => signedMultiplicity boundary) b)
      triangleCount) :=
  lr_axis_dichotomy rim (littlewood_richardson_hives rim) atOne law
    (hive_input_of_bounded_planar_triangulation triangulate)

end EhrhartCells

#print axioms EhrhartCells.signed_lr_axis_dichotomy

