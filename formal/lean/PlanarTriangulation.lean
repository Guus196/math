import HivePlanarGeometry

namespace EhrhartCells

open HiveLocal HiveRigidity HiveTriangle HiveEhrhart HiveDichotomy

def turn (a b c : Pt) : Int :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The three plane vertices are `a/d,b/d,c/d` and lie in the region. -/
structure PlanarTriangle (rows : List Row) (d : Nat) where
  a : Pt
  b : Pt
  c : Pt
  oriented : 0 < turn a b c
  aInside : HiveTriangleLift.HalfPlaneSystem rows d a.1 a.2
  bInside : HiveTriangleLift.HalfPlaneSystem rows d b.1 b.2
  cInside : HiveTriangleLift.HalfPlaneSystem rows d c.1 c.2

namespace PlanarTriangle

variable {rows : List Row} {d : Nat} (S : PlanarTriangle rows d)

def weightedX (r : Row) : Int := r.1 * S.a.1 + r.2.1 * S.b.1 + r.2.2 * S.c.1

def weightedY (r : Row) : Int := r.1 * S.a.2 + r.2.1 * S.b.2 + r.2.2 * S.c.2

/-- Rational barycentric membership of the plane point `(u/q,v/q)`. -/
def InCell (F : Facets) (q : Nat) (u v : Int) : Prop :=
  ∃ (m : Int) (r : Row), 0 < m ∧ HiveTriangleLift.signedLower F r ∧
    (d : Int) * HiveTriangleLift.rowTotal r = m * (q : Int) ∧ m * u = S.weightedX r ∧
      m * v = S.weightedY r

end PlanarTriangle

/-- The classical planar geometry certificate for a bounded rational
    half-plane system with nonempty interior. It involves only triangle
    vertices, coverage and disjoint relative interiors. -/
structure RationalPlanarTriangulation (rows : List Row) where
  degree : Nat
  degree_pos : 0 < degree
  triangles : List (PlanarTriangle rows degree)
  covered : ∀ (q : Nat), 0 < q → ∀ u v : Int, HiveTriangleLift.HalfPlaneSystem rows q u v →
    ∃ S ∈ triangles, S.InCell allClosed q u v
  disjoint : triangles.Pairwise (fun S U => ∀ (q : Nat), 0 < q → ∀ u v : Int,
    S.InCell allOpen q u v → U.InCell allOpen q u v → False)

def BoundedHalfPlaneSystem (rows : List Row) : Prop :=
  ∃ B : Nat, ∀ (q : Nat) (u v : Int), HiveTriangleLift.HalfPlaneSystem rows q u v →
    u.natAbs ≤ q * B ∧ v.natAbs ≤ q * B

def ContainsUnitTriangle (rows : List Row) : Prop :=
  ∀ (q : Nat) (u v : Int), 0 ≤ u → 0 ≤ v → u + v ≤ (q : Int) →
    HiveTriangleLift.HalfPlaneSystem rows q u v

def BoundedPlanarTriangulation : Prop :=
  ∀ rows : List Row, BoundedHalfPlaneSystem rows → ContainsUnitTriangle rows →
    Nonempty (RationalPlanarTriangulation rows)

private theorem determinant_coordinates (u v : Height) (p q : Pt) (a b c d : Int) :
    determinant (combination u v a b) (combination u v c d) p q =
      (a * d - b * c) * determinant u v p q := by
  let w := combination u v a b
  have linear : determinant w (combination u v c d) p q =
      c * determinant w u p q + d * determinant w v p q := by
    simp only [determinant, combination, Int.mul_add, Int.mul_sub]
    rw [Int.mul_left_comm (w p) c, Int.mul_left_comm (w p) d,
      Int.mul_left_comm (w q) c, Int.mul_left_comm (w q) d]
    omega
  have anti : determinant w u p q = -determinant u w p q := by
    simp only [determinant]
    rw [Int.mul_comm (w p) (u q), Int.mul_comm (w q) (u p)]
    omega
  rw [linear, anti, show determinant u w p q = b * determinant u v p q from
    HiveTriangleLift.combination_minor_right u v p q a b,
    show determinant w v p q = a * determinant u v p q from
    HiveTriangleLift.combination_minor_left u v p q a b]
  simp only [Int.mul_neg, Int.sub_mul]
  have first : c * (b * determinant u v p q) = b * c * determinant u v p q := by ac_rfl
  have second : d * (a * determinant u v p q) = a * d * determinant u v p q := by ac_rfl
  rw [first, second]
  omega

namespace HiveTriangleLift

variable {n : Nat} {h : Height} {d : Nat} (A : HiveTriangleLift n h 1)

private theorem parameter_difference (q : Nat) (a b : Pt) :
    difference (A.parameterHeight q b.1 b.2) (A.parameterHeight q a.1 a.2) =
      combination (difference A.b.val A.a.val) (difference A.c.val A.a.val)
        (b.1 - a.1) (b.2 - a.2) := by
  funext p
  simp only [difference, parameterHeight_affine, combination, Int.sub_mul]
  omega

def liftPlanar (positive : 0 < d) (S : PlanarTriangle A.halfPlanes d) : HiveTriangleLift n h d where
  degree_pos := positive
  a := A.parameterHive S.aInside
  b := A.parameterHive S.bInside
  c := A.parameterHive S.cInside
  p := A.p
  q := A.q
  independent := by
    change 0 < determinant
      (difference (A.parameterHeight d S.b.1 S.b.2) (A.parameterHeight d S.a.1 S.a.2))
      (difference (A.parameterHeight d S.c.1 S.c.2) (A.parameterHeight d S.a.1 S.a.2)) A.p A.q
    rw [A.parameter_difference, A.parameter_difference, determinant_coordinates]
    exact Int.mul_pos S.oriented A.delta_pos

theorem sum_lifted (positive : 0 < d) (S : PlanarTriangle A.halfPlanes d) (r : Row) (p : Pt) :
    (A.liftPlanar positive S).sumVertices r p =
      ((d : Int) * rowTotal r) * A.a.val p +
      S.weightedX r * difference A.b.val A.a.val p +
      S.weightedY r * difference A.c.val A.a.val p := by
  simp only [liftPlanar, parameterHive, sumVertices, vertexSum, parameterHeight_affine, rowTotal,
    PlanarTriangle.weightedX, PlanarTriangle.weightedY, Int.mul_add, Int.add_mul, Int.mul_assoc]
  ac_rfl

theorem lift_cell_iff (positive : 0 < d) (S : PlanarTriangle A.halfPlanes d)
    {F : Facets} {q : Nat} {u v : Int} :
    (A.liftPlanar positive S).InCell F (q : Int) (A.parameterHeight q u v) ↔ S.InCell F q u v := by
  rw [mem_of_rational_weights]
  constructor
  · rintro ⟨m, r, hm, signs, grade, values⟩
    have dirs : combination (difference A.b.val A.a.val) (difference A.c.val A.a.val) (m * u) (m * v) =
        combination (difference A.b.val A.a.val) (difference A.c.val A.a.val)
          (S.weightedX r) (S.weightedY r) := by
      funext p
      have eq := values p
      rw [A.sum_lifted, grade, A.parameterHeight_affine] at eq
      simp only [Int.mul_add, ← Int.mul_assoc] at eq
      simp only [combination]
      omega
    obtain ⟨a, b⟩ := independent_of_minor (Int.ne_of_gt A.independent) dirs
    exact ⟨m, r, hm, signs, grade, a, b⟩
  · rintro ⟨m, r, hm, signs, grade, a, b⟩
    refine ⟨m, r, hm, signs, grade, fun p => ?_⟩
    rw [A.sum_lifted, grade, A.parameterHeight_affine, ← a, ← b]
    simp only [Int.mul_add, Int.mul_assoc]

/-- Every planar certificate induces the exact closed hive triangulation.
    Ambient lattice saturation is handled by the divisibility rows of each
    lifted triangle. -/
def closed_triangulation_of_plane
    (plane : ∀ t : Nat, 0 < t → ∀ y : Fiber n h t, A.InPlane (t : Int) y.val)
    (tr : RationalPlanarTriangulation A.halfPlanes) : ClosedHiveTriangulation n h where
  degree := tr.degree
  triangles := tr.triangles.map (A.liftPlanar tr.degree_pos)
  covered := by
    intro t ht y
    obtain ⟨u, v, ok, eq⟩ := A.parameter_of_hive_in_plane y (plane t ht y)
    have denom := A.modulus_pos
    have scale := Nat.mul_pos denom ht
    obtain ⟨S, mem, inside⟩ := tr.covered _ scale u v ok
    refine ⟨A.liftPlanar tr.degree_pos S, List.mem_map.mpr ⟨S, mem, rfl⟩, ?_⟩
    have lifted := (A.lift_cell_iff tr.degree_pos S).mpr inside
    rw [eq, Int.natCast_mul] at lifted
    exact ((A.liftPlanar tr.degree_pos S).inCell_scale_iff (by omega)).mp lifted
  disjoint := by
    apply List.pairwise_map.mpr
    apply tr.disjoint.imp
    intro S U separated t ht y hs hu
    obtain ⟨u, v, _, eq⟩ := A.parameter_of_hive_in_plane y (plane t ht y)
    have denom := A.modulus_pos
    have hpos : (0 : Int) < A.modulus := by omega
    have left := ((A.liftPlanar tr.degree_pos S).inCell_scale_iff hpos).mpr hs
    have right := ((A.liftPlanar tr.degree_pos U).inCell_scale_iff hpos).mpr hu
    change (A.liftPlanar tr.degree_pos S).InCell allOpen
      ((A.modulus : Int) * (t : Int)) (scaled A.modulus y.val) at left
    change (A.liftPlanar tr.degree_pos U).InCell allOpen
      ((A.modulus : Int) * (t : Int)) (scaled A.modulus y.val) at right
    rw [← eq, ← Int.natCast_mul] at left right
    exact separated _ (Nat.mul_pos denom ht) u v
      ((A.lift_cell_iff tr.degree_pos S).mp left) ((A.lift_cell_iff tr.degree_pos U).mp right)

def closed_triangulation_of_planar {P : Quadratic} (law : PolynomialCounts n h P)
    (tr : RationalPlanarTriangulation A.halfPlanes) : ClosedHiveTriangulation n h :=
  A.closed_triangulation_of_plane (affine_dimension_two_of_polynomial A law) tr

end HiveTriangleLift

/-- K73's reciprocity input now follows from the pure geometric
    triangulation statement for its explicit rational half-plane system. -/
theorem hive_input_of_planar_triangulations {n : Nat} {h : Height}
    (geometric : ∀ A : HiveTriangleLift n h 1,
      Nonempty (RationalPlanarTriangulation A.halfPlanes)) :
    HiveDichotomy.LR.HiveReciprocityInput n h := by
  apply hive_input_of_closed_triangulations
  intro v P law minor
  obtain ⟨A, _, _, _⟩ := orient_base v minor
  obtain ⟨tr⟩ := geometric A
  exact ⟨A.closed_triangulation_of_planar law tr⟩

theorem hive_input_of_bounded_planar_triangulation {n : Nat} {h : Height}
    (triangulate : BoundedPlanarTriangulation) : HiveDichotomy.LR.HiveReciprocityInput n h :=
  hive_input_of_planar_triangulations (fun A =>
    triangulate A.halfPlanes A.parameter_region_bounded A.contains_unit_triangle)

end EhrhartCells

#print axioms EhrhartCells.HiveTriangleLift.liftPlanar
#print axioms EhrhartCells.HiveTriangleLift.lift_cell_iff
#print axioms EhrhartCells.HiveTriangleLift.sum_lifted
#print axioms EhrhartCells.HiveTriangleLift.closed_triangulation_of_plane
#print axioms EhrhartCells.HiveTriangleLift.closed_triangulation_of_planar
#print axioms EhrhartCells.hive_input_of_planar_triangulations
#print axioms EhrhartCells.hive_input_of_bounded_planar_triangulation

