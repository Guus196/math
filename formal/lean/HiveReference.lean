import HiveDimension

namespace EhrhartCells

open HiveLocal HiveRigidity HiveTriangle HiveEhrhart HiveDichotomy

namespace HiveTriangleLift

variable {n : Nat} {h : Height} {d : Nat} (T A : HiveTriangleLift n h d)

private theorem coordinates_vertex_a :
    T.coordinates (d : Int) T.a.val = ((T.modulus : Int), 0, 0) := by
  obtain ⟨i, j, k⟩ := T.coordinates_of_representation (y := T.a.val) (t := (d : Int))
    (m := 1) (r := (1, 0, 0))
    (by simp [rowTotal]) (fun p => by simp [sumVertices, vertexSum])
  exact Prod.ext (by simpa using i) (Prod.ext (by simpa using j) (by simpa using k))

private theorem coordinates_vertex_b :
    T.coordinates (d : Int) T.b.val = (0, (T.modulus : Int), 0) := by
  obtain ⟨i, j, k⟩ := T.coordinates_of_representation (y := T.b.val) (t := (d : Int))
    (m := 1) (r := (0, 1, 0))
    (by simp [rowTotal]) (fun p => by simp [sumVertices, vertexSum])
  exact Prod.ext (by simpa using i) (Prod.ext (by simpa using j) (by simpa using k))

private theorem coordinates_vertex_c :
    T.coordinates (d : Int) T.c.val = (0, 0, (T.modulus : Int)) := by
  obtain ⟨i, j, k⟩ := T.coordinates_of_representation (y := T.c.val) (t := (d : Int))
    (m := 1) (r := (0, 0, 1))
    (by simp [rowTotal]) (fun p => by simp [sumVertices, vertexSum])
  exact Prod.ext (by simpa using i) (Prod.ext (by simpa using j) (by simpa using k))

/-- The barycentric linear forms of one triangle, evaluated on the
    affine plane of another triangle of the same degree. -/
private theorem coordinates_transport {t : Int} {y : Height} (plane : A.InPlane t y) :
    let r := A.coordinates t y
    combineRows (T.coordinates t y) (T.coordinates t y) (A.modulus : Int) 0 =
      combineRows
        (combineRows (T.coordinates (d : Int) A.a.val) (T.coordinates (d : Int) A.b.val) r.1 r.2.1)
        (T.coordinates (d : Int) A.c.val) 1 r.2.2 := by
  let r := A.coordinates t y
  let m : Int := A.modulus
  have actual :
      combination y y m 0 = combination (combination A.a.val A.b.val r.1 r.2.1) A.c.val 1 r.2.2 := by
    funext p
    have eq := plane p
    simpa [r, m, InPlane, sumVertices, vertexSum, combination] using eq
  have grade : m * t + 0 * t = 1 * (r.1 * (d : Int) + r.2.1 * (d : Int)) + r.2.2 * (d : Int) := by
    have sum := A.coordinates_total t y
    change rowTotal r = A.delta * t at sum
    simp only [Int.zero_mul, Int.add_zero, Int.one_mul, m, A.modulus_cast]
    rw [Int.mul_assoc, ← sum]
    simp only [rowTotal, Int.mul_add, Int.add_mul, Int.mul_comm (d : Int)]
  change combineRows (T.coordinates t y) (T.coordinates t y) m 0 =
    combineRows
      (combineRows (T.coordinates (d : Int) A.a.val) (T.coordinates (d : Int) A.b.val) r.1 r.2.1)
      (T.coordinates (d : Int) A.c.val) 1 r.2.2
  rw [← T.coordinates_linear, actual, grade, T.coordinates_linear, T.coordinates_linear]

private theorem coordinate_support
    (view : Row → Int) (linear : ∀ u v a b, view (combineRows u v a b) = a * view u + b * view v)
    {w : Fiber n h d} (plane : A.InPlane (d : Int) w.val)
    (nonzero : view (T.coordinates (d : Int) w.val) ≠ 0) :
    view (T.coordinates (d : Int) A.a.val) ≠ 0 ∨ view (T.coordinates (d : Int) A.b.val) ≠ 0 ∨
      view (T.coordinates (d : Int) A.c.val) ≠ 0 := by
  apply Classical.byContradiction
  intro failure
  have noA : view (T.coordinates (d : Int) A.a.val) = 0 := by
    apply Classical.byContradiction
    exact fun nz => failure (Or.inl nz)
  have noB : view (T.coordinates (d : Int) A.b.val) = 0 := by
    apply Classical.byContradiction
    exact fun nz => failure (Or.inr (Or.inl nz))
  have noC : view (T.coordinates (d : Int) A.c.val) = 0 := by
    apply Classical.byContradiction
    exact fun nz => failure (Or.inr (Or.inr nz))
  have eq := congrArg view (T.coordinates_transport A plane)
  simp only [linear, noA, noB, noC, Int.mul_zero, Int.zero_mul, Int.add_zero] at eq
  have modulus_nonzero : (A.modulus : Int) ≠ 0 := by have := A.modulus_pos; omega
  exact (Int.mul_ne_zero modulus_nonzero nonzero) eq

private theorem absBound_from_projection (r : Row) :
    r.1.natAbs ≤ absBound r ∧ r.2.1.natAbs ≤ absBound r ∧ r.2.2.natAbs ≤ absBound r := by
  unfold absBound
  omega

private theorem scalar_eventually_nonzero (a b c : Int) {k : Nat}
    (big : a.natAbs + b.natAbs < k) (support : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (k : Int) * k * c + ((k : Int) * b + a) ≠ 0 := by
  intro eq
  have k_pos : (k : Int) ≠ 0 := by omega
  have aDvd : (k : Int) ∣ a := by
    refine ⟨-((k : Int) * c + b), ?_⟩
    simp only [Int.mul_neg, Int.mul_add, ← Int.mul_assoc]
    omega
  have za : a = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs aDvd (by simp; omega)
  rw [za, Int.add_zero, Int.mul_assoc, ← Int.mul_add] at eq
  have remain := (Int.mul_eq_zero.mp eq).resolve_left k_pos
  have bDvd : (k : Int) ∣ b := ⟨-c, by rw [Int.mul_neg]; omega⟩
  have zb : b = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs bDvd (by simp; omega)
  have zc : c = 0 := (Int.mul_eq_zero.mp (by simpa [zb] using remain)).resolve_left k_pos
  exact support.elim (fun h => h za) (fun h => h.elim (fun hb => hb zb) (fun hc => hc zc))

def referenceScale (d k : Nat) := k * k * d + (k * d + d)

def referencePoint (k : Nat) : Fiber n h (referenceScale d k) :=
  towardHive A.c (towardHive A.b A.a k) (k * k)

theorem referenceScale_pos (A : HiveTriangleLift n h d) (k : Nat) : 0 < referenceScale d k := by
  have := A.degree_pos
  unfold referenceScale
  omega

private theorem reference_point_generic (plane : ∀ w : Fiber n h d, A.InPlane (d : Int) w.val)
    (k : Nat) (big : absBound (T.coordinates (d : Int) A.a.val) +
      absBound (T.coordinates (d : Int) A.b.val) < k) :
    nonzeroCoords (T.coordinates (referenceScale d k : Int) (A.referencePoint k).val) := by
  let a := T.coordinates (d : Int) A.a.val
  let b := T.coordinates (d : Int) A.b.val
  let c := T.coordinates (d : Int) A.c.val
  have eq : T.coordinates (referenceScale d k : Int) (A.referencePoint k).val =
      combineRows c (combineRows b a (k : Int) 1) ((k : Int) * k) 1 := by
    simp only [referencePoint, towardHive, referenceScale, Int.natCast_add, Int.natCast_mul]
    rw [← Int.one_mul ((k : Int) * d + d), T.coordinates_linear]
    rw [← Int.one_mul (d : Int), T.coordinates_linear]
    simp only [Int.one_mul, a, b, c]
  have ab := absBound_from_projection a
  have bb := absBound_from_projection b
  have avail₁ := T.coordinate_support A Prod.fst (fun _ _ _ _ => rfl)
    (plane T.a) (by rw [T.coordinates_vertex_a]; have := T.modulus_pos; simp; omega)
  have avail₂ := T.coordinate_support A (fun r => r.2.1) (fun _ _ _ _ => rfl)
    (plane T.b) (by rw [T.coordinates_vertex_b]; have := T.modulus_pos; simp; omega)
  have avail₃ := T.coordinate_support A (fun r => r.2.2) (fun _ _ _ _ => rfl)
    (plane T.c) (by rw [T.coordinates_vertex_c]; have := T.modulus_pos; simp; omega)
  change absBound a + absBound b < k at big
  have width₁ : a.1.natAbs + b.1.natAbs < k := by have := ab.1; have := bb.1; omega
  have width₂ : a.2.1.natAbs + b.2.1.natAbs < k := by have := ab.2.1; have := bb.2.1; omega
  have width₃ : a.2.2.natAbs + b.2.2.natAbs < k := by have := ab.2.2; have := bb.2.2; omega
  simp only [eq, nonzeroCoords, combineRows, Int.one_mul]
  exact ⟨scalar_eventually_nonzero a.1 b.1 c.1 width₁ avail₁,
    scalar_eventually_nonzero a.2.1 b.2.1 c.2.1 width₂ avail₂,
    scalar_eventually_nonzero a.2.2 b.2.2 c.2.2 width₃ avail₃⟩

private theorem reference_point_inside
    (plane : ∀ t : Nat, 0 < t → ∀ y : Fiber n h t, A.InPlane (t : Int) y.val)
    {k : Nat} (hk : 0 < k) : RelativeSlack (A.referencePoint k) := by
  intro e dom flat t ht y
  have ha := A.a.property.1 e dom
  have hb := A.b.property.1 e dom
  have hc := A.c.property.1 e dom
  have kCast : (0 : Int) < k := by omega
  simp only [referencePoint, towardHive, slack_combination, Int.natCast_mul, Int.one_mul] at flat
  have bk := Int.mul_nonneg (Int.le_of_lt kCast) hb
  have ck := Int.mul_nonneg (Int.le_of_lt (Int.mul_pos kCast kCast)) hc
  have slack_a : rh A.a.val e = 0 := by omega
  have slack_b : rh A.b.val e = 0 := by
    apply Classical.byContradiction
    intro nz
    have := Int.mul_pos kCast (show 0 < rh A.b.val e by omega)
    omega
  have slack_c : rh A.c.val e = 0 := by
    apply Classical.byContradiction
    intro nz
    have := Int.mul_pos (Int.mul_pos kCast kCast) (show 0 < rh A.c.val e by omega)
    omega
  have eq := A.slack_of_representation (plane t ht y) e
  simp only [slack_a, slack_b, slack_c, Int.mul_zero, Int.add_zero] at eq
  have pos : (A.modulus : Int) ≠ 0 := by have := A.modulus_pos; omega
  exact (Int.mul_eq_zero.mp eq).resolve_left pos

end HiveTriangleLift

/-- A nonempty closed triangulation with a common affine span supplies the
    reference automatically. The three barycentric linear forms of each
    triangle are nonzero on at least one of the anchor vertices. The
    combination `a+k*b+k^2*c` therefore avoids all facet lines for large `k`. -/
theorem ClosedHiveTriangulation.with_reference_of_plane {n h s}
    (tr : ClosedHiveTriangulation n h)
    (plane : ∀ T ∈ tr.triangles, ∀ t : Nat, 0 < t → ∀ y : Fiber n h t, T.InPlane (t : Int) y.val)
    (hs : 0 < s) (x : Fiber n h s) : Nonempty (HiveTriangulation n h) := by
  obtain ⟨A, member, _⟩ := tr.covered s hs x
  obtain ⟨k, kpos, large⟩ := exists_uniform_bound tr.triangles (fun T =>
    absBound (T.coordinates (tr.degree : Int) A.a.val) +
    absBound (T.coordinates (tr.degree : Int) A.b.val)) 0
  refine ⟨{ toClosedHiveTriangulation := tr
            refScale := HiveTriangleLift.referenceScale tr.degree k
            refScale_pos := A.referenceScale_pos k
            reference := A.referencePoint k
            referenceInterior := A.reference_point_inside (plane A member) kpos
            referenceGeneric := ?_ }⟩
  intro T mem
  exact ⟨plane T mem _ (A.referenceScale_pos k) (A.referencePoint k),
    T.reference_point_generic A (plane A member tr.degree A.degree_pos) k (large T mem)⟩

theorem ClosedHiveTriangulation.with_reference {n h P s}
    (tr : ClosedHiveTriangulation n h) (law : PolynomialCounts n h P)
    (hs : 0 < s) (x : Fiber n h s) : Nonempty (HiveTriangulation n h) :=
  tr.with_reference_of_plane (fun T _ => affine_dimension_two_of_polynomial T law) hs x

/-- This adapter requires a closed rational triangulation only. It
    constructs the strict boundary rules and proves the even sign. -/
theorem hive_input_of_closed_triangulations {n : Nat} {h : Height}
    (geometric : ∀ (v : ThreeBaseHives n h) (P : Quadratic),
      PolynomialCounts n h P → ThreePointMinor v → Nonempty (ClosedHiveTriangulation n h)) :
    HiveDichotomy.LR.HiveReciprocityInput n h := by
  intro v P law minor
  obtain ⟨tr⟩ := geometric v P law minor
  obtain ⟨withRef⟩ := tr.with_reference law (by decide : 0 < 1) v.a
  exact withRef.reciprocity_at_one law

end EhrhartCells

#print axioms EhrhartCells.ClosedHiveTriangulation.with_reference
#print axioms EhrhartCells.ClosedHiveTriangulation.with_reference_of_plane
#print axioms EhrhartCells.hive_input_of_closed_triangulations

