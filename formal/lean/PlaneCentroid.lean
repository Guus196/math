import LRIntegration

/-!
# Multiplicity three: the plane hypothesis reduced to a single hive

Let `b` be a partition boundary of arbitrary rank and write `f t = signedStretch b t`,
the Littlewood–Richardson coefficient of the `t`-fold stretched triple. Suppose
`f 1 = 3`, and let `x y z` be the three integral hives at scale one.

* A rhombus that is tight at the centroid hive `x + y + z` (scale three) is tight at
  every hive of every scale that lies in the rational affine plane of `x y z`
  (`tight_of_plane`). Hence a secure step from a hive in that plane is a cycle that is
  preserving at the centroid.
* `CentroidTangent`: every proper cycle preserving at `x + y + z` is parallel to the
  plane. Under this single-hive condition no secure step leaves the plane, so the
  connectedness of the secure-cycle graph (all-rank `biConnected`) puts every integral
  hive of every dilate into the plane (`all_scales_in_plane`). The all-rank planar
  polynomiality theorem and the all-rank multiplicity-three axis theorem then give the
  two laws (`c3_two_laws_of_tangent`).
* Conversely a preserving cycle `c` at `x + y + z` that is not parallel gives, by the
  half-step criterion, the integral hive `2 (x + y + z) + c` at scale six off the plane.
  With the 28 lattice points of the sixfold triangle this forces `f 6 > 28`
  (`obstruction_six`).

Unconditionally, for every boundary with `f 1 = 3` (`c3_trichotomy`):
`f t = 2t+1` for all `t`, or `f t = (t+1)(t+2)/2` for all `t`, or the centroid
obstruction holds; the third case occurs exactly when `f 6 > 28`
(`c3_two_laws_iff_six`). No growth, polynomiality, planarity or normality hypothesis
is used.

Further unconditional statements:
* the two laws are equivalent to `¬ CentroidObstruction`, to `f 6 ≤ 28`, to
  `f t ≤ (t+1)(t+2)/2` at any single `t ≥ 6`, to the library's growth input
  `GrowthAtMostTwo f`, and to the absence of one LR-graph edge at scale six from
  `2 (x + y + z)` to a hive off the plane (`c3_two_laws_iff_*`, `obstruction_iff_edge`);
* `f t ≥ (t+1)(t+2)/2` for every `t` when the base triple is noncollinear
  (`triangle_lower`), and the obstruction forces `f t > (t+1)(t+2)/2` for every
  `t ≥ 6` (`obstruction_beyond_six`);
* "every preserving step at every integral hive of the plane is parallel" is equivalent
  to centroid tangency (`planeTangent_iff_centroid`); at a hive of the plane of scale
  `s`, tangency follows from `f (2s) ≤ (2s+1)(2s+2)/2` (`parallel_of_value`);
* the antipodal (step-rigidity) hypothesis used in the collinear case always fails at
  the centroid of a noncollinear triple (`centroid_antipodal_fails`).

The only conditional statement is the last section (`c3_two_laws_of_span`), which assumes
`PreservingSpan` at the scale-one hives. That hypothesis is not proved, and it fails
whenever the scale-one LR graph of a noncollinear triple is a path (`PlaneLeaf`), so this
route does not cover all boundaries.
-/

namespace LeanPlane

open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR EhrhartCells

/-! ## The rational plane of three heights -/

/-- `w` lies in the rational affine plane of `x y z`, with total weight `t`. -/
def RatPlane (x y z : Height) (t : Nat) (w : Height) : Prop :=
  ∃ m i j k : Int, m ≠ 0 ∧ i + j + k = m * t ∧
    ∀ p, m * w p = i * x p + j * y p + k * z p

/-- `d` is parallel to the plane of `x y z`: a rational combination of `y - x`
and `z - x`. -/
def RatParallel (x y z d : Height) : Prop :=
  ∃ m j k : Int, m ≠ 0 ∧ ∀ p, m * d p = j * (y p - x p) + k * (z p - x p)

/-- The centroid hive `x + y + z`, at three times the scale of its summands. -/
def centroidHeight (x y z : Height) : Height := fun p => x p + y p + z p

theorem plane_add_parallel {x y z w d : Height} {t : Nat}
    (hw : RatPlane x y z t w) (hd : RatParallel x y z d) :
    RatPlane x y z t (fun p => w p + d p) := by
  obtain ⟨m, i, j, k, hm, sum, eq⟩ := hw
  obtain ⟨m', j', k', hm', eq'⟩ := hd
  refine ⟨m * m', m' * i - m * j' - m * k', m' * j + m * j', m' * k + m * k',
    Int.mul_ne_zero hm hm', ?_, ?_⟩
  · have s := congrArg (m' * ·) sum
    simp only [Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at s ⊢
    omega
  · intro p
    have e1 := congrArg (m' * ·) (eq p)
    have e2 := congrArg (m * ·) (eq' p)
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
      Int.mul_comm, Int.mul_left_comm] at e1 e2 ⊢
    omega

/-- Rhombus slacks obey every pointwise integral relation. -/
theorem rh_relation {w x y z : Height} {m i j k : Int}
    (eq : ∀ p, m * w p = i * x p + j * y p + k * z p) (e : Segment) :
    m * rh w e = i * rh x e + j * rh y e + k * rh z e := by
  have src := eq e.src
  have dst := eq e.dst
  have t1 := eq e.tips.1
  have t2 := eq e.tips.2
  simp only [rh, slack, Int.mul_sub, Int.mul_add]
  omega

theorem rh_centroid (x y z : Height) (e : Segment) :
    rh (centroidHeight x y z) e = rh x e + rh y e + rh z e := by
  simp only [rh, slack, centroidHeight]
  omega

/-- A rhombus tight at the centroid is tight on the whole rational plane. -/
theorem tight_of_plane {n : Nat} {x y z w : Height} {t : Nat}
    (fx : Feasible n x) (fy : Feasible n y) (fz : Feasible n z)
    (hw : RatPlane x y z t w) {e : Segment} (dom : DomainRhombus (Inside n) e)
    (flat : rh (centroidHeight x y z) e = 0) : rh w e = 0 := by
  obtain ⟨m, i, j, k, hm, _, eq⟩ := hw
  have sx := fx e dom
  have sy := fy e dom
  have sz := fz e dom
  rw [rh_centroid] at flat
  have zx : rh x e = 0 := by omega
  have zy : rh y e = 0 := by omega
  have zz : rh z e = 0 := by omega
  have rel := rh_relation eq e
  rw [zx, zy, zz] at rel
  simp only [Int.mul_zero, Int.add_zero] at rel
  rcases Int.mul_eq_zero.mp rel with bad | good
  · exact absurd bad hm
  · exact good

/-! ## Propagation through the secure-cycle graph -/

/-- Every proper cycle preserving at the centroid of a noncollinear triple of
scale-one integral hives is parallel to their plane. -/
def CentroidTangent (n : Nat) (h : Height) : Prop :=
  ∀ (x y z : Fiber n h 1) (p q : Pt),
    determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0 →
    ∀ c : Cycle n, Preserving (centroidHeight x.val y.val z.val) c →
      RatParallel x.val y.val z.val c.increment

/-- The negation of `CentroidTangent`, written positively. -/
def CentroidObstruction (n : Nat) (h : Height) : Prop :=
  ∃ (x y z : Fiber n h 1) (p q : Pt) (c : Cycle n),
    determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0 ∧
    Preserving (centroidHeight x.val y.val z.val) c ∧
    ¬ RatParallel x.val y.val z.val c.increment

theorem tangent_of_no_obstruction {n : Nat} {h : Height}
    (none : ¬ CentroidObstruction n h) : CentroidTangent n h := by
  intro x y z p q nz c pres
  apply Classical.byContradiction
  intro bad
  exact none ⟨x, y, z, p, q, c, nz, pres, bad⟩

theorem no_obstruction_of_tangent {n : Nat} {h : Height}
    (tangent : CentroidTangent n h) : ¬ CentroidObstruction n h := by
  rintro ⟨x, y, z, p, q, c, nz, pres, bad⟩
  exact bad (tangent x y z p q nz c pres)

/-- A secure step from a hive in the plane is preserving at the centroid. -/
theorem preserving_centroid_of_step {n h t} {x y z : Fiber n h 1} {w w' : Fiber n h t}
    (hw : RatPlane x.val y.val z.val t w.val) {c : Cycle n}
    (eq : w'.val = fun p => w.val p + c.increment p) :
    Preserving (centroidHeight x.val y.val z.val) c := by
  have sec : Secure w.val c := (secure_iff_fiber_neighbor w c).mpr ⟨w', eq⟩
  intro e dom flat
  exact secure_preserving sec e dom
    (tight_of_plane x.property.1 y.property.1 z.property.1 hw dom flat)

theorem step_in_plane {n h t} {x y z : Fiber n h 1}
    (parallel : ∀ c : Cycle n, Preserving (centroidHeight x.val y.val z.val) c →
      RatParallel x.val y.val z.val c.increment)
    {w w' : Fiber n h t} (hw : RatPlane x.val y.val z.val t w.val) (step : SecureStep w w') :
    RatPlane x.val y.val z.val t w'.val := by
  obtain ⟨c, eq⟩ := step
  rw [eq]
  exact plane_add_parallel hw (parallel c (preserving_centroid_of_step hw eq))

theorem walk_closed {V : Type} {R : V → V → Prop} {u v : V} (walk : Walk R u v)
    {P : V → Prop} (closed : ∀ {a b}, R a b → P a → P b) (start : P u) : P v := by
  induction walk with
  | nil => exact start
  | cons edge _ ih => exact ih (closed edge start)

/-- The vertex `t x` of the scaled triangle. -/
def vertexAt {n h} (x y z : Fiber n h 1) (t : Nat) : Fiber n h t :=
  trianglePoint x y z ⟨(t, 0, 0), by simp⟩

theorem vertexAt_plane {n h} (x y z : Fiber n h 1) (t : Nat) :
    RatPlane x.val y.val z.val t (vertexAt x y z t).val := by
  refine ⟨1, t, 0, 0, by decide, by simp, fun p => ?_⟩
  simp [vertexAt, trianglePoint, vertexSum]

/-- **Plane propagation.** If the preserving cycles at the centroid are parallel to
the plane, every integral hive of every dilate lies in the plane. -/
theorem all_scales_in_plane {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (x y z : Fiber n h 1)
    (parallel : ∀ c : Cycle n, Preserving (centroidHeight x.val y.val z.val) c →
      RatParallel x.val y.val z.val c.increment)
    (t : Nat) (w : Fiber n h t) : RatPlane x.val y.val z.val t w.val := by
  have conn := fullConnected_all_scales_of_BI HiveAlgorithm3.biConnected rim t
  obtain ⟨walk⟩ := conn (vertexAt x y z t) w
  exact walk_closed walk (fun step hp => step_in_plane parallel hp step) (vertexAt_plane x y z t)

theorem inPlane_of_ratPlane {n h} (A : HiveTriangleLift n h 1) {t : Nat} {w : Height}
    (hw : RatPlane A.a.val A.b.val A.c.val t w) : A.InPlane (t : Int) w := by
  obtain ⟨m, i, j, k, hm, sum, eq⟩ := hw
  apply A.plane_of_representation (m := m) (r := (i, j, k)) hm
  · simp only [HiveTriangleLift.rowTotal, Int.natCast_one, Int.one_mul]
    exact sum
  · intro p
    simp only [HiveTriangleLift.sumVertices, vertexSum]
    exact eq p

/-! ## From the plane to the two laws -/

theorem partition_scale_one {n : Nat} (p : Partition n) : p.scale 1 = p := by
  cases p
  simp only [HiveFlowTransport.Partition.scale, HiveFlowTransport.Partition.mk.injEq]
  funext k
  exact Nat.one_mul _

theorem boundary_scale_one {n : Nat} (b : PartitionBoundary n) : b.scale 1 = b := by
  cases b
  simp only [PartitionBoundary.scale, PartitionBoundary.mk.injEq, partition_scale_one,
    and_self]

theorem stretch_one {n : Nat} (b : PartitionBoundary n) :
    signedStretch b 1 = signedMultiplicity b :=
  congrArg signedMultiplicity (boundary_scale_one b)

/-- A polynomial law of degree at most two bounds the growth (as in `SchurPlane`). -/
theorem growth_of_polynomial {f : Nat → Nat} {P : Quadratic} (law : PolynomialLaw f P) :
    GrowthAtMostTwo f := by
  refine ⟨P.quadratic.natAbs + P.linear.natAbs + P.constant.natAbs, 1, fun t ht => ?_⟩
  have value := law t
  unfold Quadratic.numerator at value
  have pos := P.positive
  have fnn : (0 : Int) ≤ f t := Int.ofNat_nonneg _
  have T1 : (1 : Int) ≤ (t : Int) := by omega
  have tt : (t : Int) ≤ (t : Int) * t := by
    have := Int.mul_nonneg (show (0 : Int) ≤ t by omega) (show (0 : Int) ≤ (t : Int) - 1 by omega)
    simp only [Int.mul_sub, Int.mul_one] at this
    omega
  have den : (f t : Int) ≤ P.denominator * f t := by
    have := Int.mul_nonneg (show (0 : Int) ≤ P.denominator - 1 by omega) fnn
    simp only [Int.sub_mul, Int.one_mul] at this
    omega
  have q := Int.mul_le_mul_of_nonneg_right (Int.le_natAbs (a := P.quadratic))
    (show (0 : Int) ≤ (t : Int) * t by omega)
  have l1 := Int.mul_le_mul_of_nonneg_right (Int.le_natAbs (a := P.linear))
    (show (0 : Int) ≤ (t : Int) by omega)
  have l2 := Int.mul_le_mul_of_nonneg_left tt (Int.ofNat_nonneg P.linear.natAbs)
  have c1 : P.constant ≤ (P.constant.natAbs : Int) := Int.le_natAbs
  have c2 := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ (t : Int) * t by omega)
    (Int.ofNat_nonneg P.constant.natAbs)
  rw [Int.mul_one] at c2
  apply Int.ofNat_le.mp
  simp only [Int.natCast_mul, Int.natCast_add]
  rw [Int.mul_assoc, Int.add_mul, Int.add_mul]
  omega

theorem base_count {n : Nat} (b : PartitionBoundary n) (three : signedMultiplicity b = 3) :
    HasCount (Fiber n (HiveLRArrays.boundaryHeight b) 1) 3 := by
  have counted : HasCount (Fiber n (HiveLRArrays.boundaryHeight b) 1) (signedStretch b 1) :=
    (littlewood_richardson_hives (HiveLRArrays.boundaryHeight_rim b)).hiveCount 1
  rwa [stretch_one, three] at counted

/-- **Two laws from centroid tangency.** Arbitrary rank, every scale. -/
theorem c3_two_laws_of_tangent {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3)
    (tangent : CentroidTangent n (HiveLRArrays.boundaryHeight b)) :
    (∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t) := by
  have rim := HiveLRArrays.boundaryHeight_rim b
  have model := littlewood_richardson_hives rim
  obtain ⟨v⟩ := three_base_hives_of_count (base_count b three)
  by_cases minor : ThreePointMinor v
  · obtain ⟨A, _, _, _⟩ := orient_base v minor
    have nz : determinant (difference A.b.val A.a.val) (difference A.c.val A.a.val) A.p A.q ≠ 0 := by
      have := A.independent
      omega
    have plane (t : Nat) (_ : 0 < t) (y : Fiber n (HiveLRArrays.boundaryHeight b) t) :
        A.InPlane (t : Int) y.val :=
      inPlane_of_ratPlane A (all_scales_in_plane rim A.a A.b A.c
        (tangent A.a A.b A.c A.p A.q nz) t y)
    obtain ⟨P, law, _⟩ := signed_lr_planar_polynomiality rim A plane
    exact signed_lr_axis_three b three (growth_of_polynomial law)
  · left
    have line := collinear_counts rim v ((no_minor_iff_collinear v).mp minor)
    intro t
    cases t with
    | zero => exact signed_lr_stretch_zero rim
    | succ t => exact count_unique (model.hiveCount (t + 1)) (line (t + 1) (by omega))

/-! ## The obstruction is visible at scale six -/

theorem option_count {α : Type} {k : Nat} (count : HasCount α k) :
    HasCount (Option α) (k + 1) := by
  obtain ⟨xs, nodup, all, len⟩ := count
  refine ⟨none :: xs.map some, ?_, ?_, ?_⟩
  · refine List.nodup_cons.mpr ⟨by simp, ?_⟩
    exact List.pairwise_map.mpr (nodup.imp (fun ne eq => ne (Option.some.inj eq)))
  · intro o
    cases o with
    | none => simp
    | some x => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, all x, rfl⟩)
  · simp [len]

theorem length_le_of_nodup_subset {α : Type} [DecidableEq α]
    {xs ys : List α} (distinct : xs.Nodup) (subset : ∀ x, x ∈ xs → x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    have present : x ∈ ys := subset x (by simp)
    have rest : ∀ y ∈ xs, y ∈ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (subset y (List.mem_cons_of_mem _ hy))
    have less := ih tail rest
    have shorter := List.length_erase_of_mem present
    have positive : 0 < ys.length := List.length_pos_of_mem present
    simp only [List.length_cons]
    omega

theorem count_le_of_injection {α β : Type} {a b : Nat} (f : α → β)
    (injective : ∀ ⦃x y⦄, f x = f y → x = y)
    (left : HasCount α a) (right : HasCount β b) : a ≤ b := by
  classical
  obtain ⟨xs, xd, _, rfl⟩ := left
  obtain ⟨ys, _, yc, rfl⟩ := right
  have nodup : (xs.map f).Nodup :=
    List.pairwise_map.mpr (xd.imp (fun ne eq => ne (injective eq)))
  have le := length_le_of_nodup_subset nodup (fun y _ => yc y)
  simpa only [List.length_map] using le

/-- Coordinates of a lattice point of the scaled triangle. -/
theorem trianglePoint_centered {n h t} (x y z : Fiber n h 1) (s : Triple t) :
    (fun p => (1 : Int) * ((trianglePoint x y z s).val p - (t : Int) * x.val p)) =
      combination (difference y.val x.val) (difference z.val x.val) s.val.2.1 s.val.2.2 := by
  have sum : (s.val.1 : Int) + s.val.2.1 + s.val.2.2 = 1 * (t : Int) := by
    have := s.property
    omega
  have direct : (fun p => 1 * (trianglePoint x y z s).val p) =
      vertexSum x.val y.val z.val s.val.1 s.val.2.1 s.val.2.2 := by
    simp only [Int.one_mul]
    rfl
  exact (barycentric_recenter_iff sum).mp direct

theorem trianglePoint_injective {n h t} {x y z : Fiber n h 1} {p q : Pt}
    (nonzero : determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0)
    {s s' : Triple t} (eq : trianglePoint x y z s = trianglePoint x y z s') : s = s' := by
  have same := (trianglePoint_centered x y z s).symm.trans
    (eq.symm ▸ trianglePoint_centered x y z s')
  obtain ⟨second, third⟩ := independent_of_minor nonzero same
  apply Subtype.ext
  apply Prod.ext
  · have := s.property
    have := s'.property
    omega
  · apply Prod.ext <;> omega

theorem trianglePoint_plane {n h t} (x y z : Fiber n h 1) (s : Triple t) :
    RatPlane x.val y.val z.val t (trianglePoint x y z s).val := by
  refine ⟨1, s.val.1, s.val.2.1, s.val.2.2, by decide, ?_, fun p => ?_⟩
  · have := s.property
    omega
  · simp only [Int.one_mul]
    rfl

/-- Unconditional lower bound: a noncollinear base triangle contributes
`(t+1)(t+2)/2` distinct integral hives at scale `t`. -/
theorem triangle_lower {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (x y z : Fiber n h 1) {p q : Pt}
    (nonzero : determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0)
    (t : Nat) : triangleCount t ≤ signedStretch b t :=
  count_le_of_injection (trianglePoint x y z (t := t))
    (fun {_ _} eq => trianglePoint_injective nonzero eq) (triple_count t)
    ((littlewood_richardson_hives rim).hiveCount t)

/-- An integral hive off the plane is one more lattice point. -/
theorem off_plane_count {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (x y z : Fiber n h 1) {p q : Pt}
    (nonzero : determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0)
    {t : Nat} (w : Fiber n h t) (off : ¬ RatPlane x.val y.val z.val t w.val) :
    triangleCount t < signedStretch b t := by
  let f : Option (Triple t) → Fiber n h t := fun o =>
    match o with
    | none => w
    | some s => trianglePoint x y z s
  have inj : ∀ ⦃o o' : Option (Triple t)⦄, f o = f o' → o = o' := by
    intro o o' eq
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some s' =>
        exfalso
        have same : w = trianglePoint x y z s' := eq
        exact off (same ▸ trianglePoint_plane x y z s')
    | some s =>
      cases o' with
      | none =>
        exfalso
        have same : trianglePoint x y z s = w := eq
        exact off (same ▸ trianglePoint_plane x y z s)
      | some s' =>
        have same : trianglePoint x y z s = trianglePoint x y z s' := eq
        rw [trianglePoint_injective nonzero same]
  exact count_le_of_injection f inj (option_count (triple_count t))
    ((littlewood_richardson_hives rim).hiveCount t)

/-- The half-step hive `2 (x + y + z) + c` of a preserving cycle at the centroid. -/
theorem centroid_feasible {n h} (x y z : Fiber n h 1) :
    Feasible n (centroidHeight x.val y.val z.val) := by
  intro e dom
  rw [rh_centroid]
  have := x.property.1 e dom
  have := y.property.1 e dom
  have := z.property.1 e dom
  omega

noncomputable def halfStep {n h} (x y z : Fiber n h 1) {c : Cycle n}
    (pres : Preserving (centroidHeight x.val y.val z.val) c) : Fiber n h 6 :=
  ⟨fun p => 2 * centroidHeight x.val y.val z.val p + c.increment p,
    (preserving_iff_half_step c (centroid_feasible x y z)).mp pres,
    fun p rim => by
      have ex := x.property.2 p rim
      have ey := y.property.2 p rim
      have ez := z.property.2 p rim
      simp only [scaled, Int.natCast_one, Int.one_mul] at ex ey ez
      simp only [centroidHeight, ex, ey, ez, c.increment_boundary rim, scaled, Int.add_zero]
      omega⟩

theorem halfStep_off_plane {n h} {x y z : Fiber n h 1} {c : Cycle n}
    (pres : Preserving (centroidHeight x.val y.val z.val) c)
    (bad : ¬ RatParallel x.val y.val z.val c.increment) :
    ¬ RatPlane x.val y.val z.val 6 (halfStep x y z pres).val := by
  rintro ⟨m, i, j, k, hm, sum, eq⟩
  apply bad
  refine ⟨m, j - 2 * m, k - 2 * m, hm, fun p => ?_⟩
  have atP := eq p
  change m * (2 * centroidHeight x.val y.val z.val p + c.increment p) =
    i * x.val p + j * y.val p + k * z.val p at atP
  have total : i = 6 * m - j - k := by
    change i + j + k = m * 6 at sum
    omega
  subst total
  have two : ∀ u : Int, m * (2 * u) = 2 * (m * u) := fun u => Int.mul_left_comm m 2 u
  simp only [centroidHeight, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, two] at atP ⊢
  omega

/-- **Scale six detects the obstruction.** -/
theorem obstruction_six {n : Nat} (b : PartitionBoundary n)
    (obstruction : CentroidObstruction n (HiveLRArrays.boundaryHeight b)) :
    28 < signedStretch b 6 := by
  obtain ⟨x, y, z, p, q, c, nz, pres, bad⟩ := obstruction
  have := off_plane_count (HiveLRArrays.boundaryHeight_rim b) x y z nz
    (halfStep x y z pres) (halfStep_off_plane pres bad)
  exact this

/-! ## The unconditional statements at multiplicity three -/

/-- **Trichotomy.** For every boundary of every rank with LR coefficient three. -/
theorem c3_trichotomy {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3) :
    (∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t) ∨
      CentroidObstruction n (HiveLRArrays.boundaryHeight b) := by
  by_cases obstruction : CentroidObstruction n (HiveLRArrays.boundaryHeight b)
  · exact Or.inr (Or.inr obstruction)
  · rcases c3_two_laws_of_tangent b three (tangent_of_no_obstruction obstruction) with l | r
    · exact Or.inl l
    · exact Or.inr (Or.inl r)

/-- **Single-scale certificate.** The value at scale six decides the two laws. -/
theorem c3_two_laws_of_six {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3) (six : signedStretch b 6 ≤ 28) :
    (∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t) := by
  rcases c3_trichotomy b three with l | r | obstruction
  · exact Or.inl l
  · exact Or.inr r
  · have := obstruction_six b obstruction
    omega

/-- The two laws, centroid tangency and the scale-six bound are equivalent. -/
theorem c3_two_laws_iff_six {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3) :
    ((∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t)) ↔
      signedStretch b 6 ≤ 28 := by
  constructor
  · rintro (l | r)
    · rw [l 6]
      decide
    · rw [r 6]
      decide
  · exact c3_two_laws_of_six b three

theorem c3_tangent_iff_six {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3) :
    CentroidTangent n (HiveLRArrays.boundaryHeight b) ↔ signedStretch b 6 ≤ 28 := by
  constructor
  · intro tangent
    exact (c3_two_laws_iff_six b three).mp (c3_two_laws_of_tangent b three tangent)
  · intro six
    apply tangent_of_no_obstruction
    intro obstruction
    have := obstruction_six b obstruction
    omega

/-- The obstruction excludes both laws. -/
theorem obstruction_excludes_laws {n : Nat} (b : PartitionBoundary n)
    (obstruction : CentroidObstruction n (HiveLRArrays.boundaryHeight b)) :
    ¬ (∀ t, signedStretch b t = lineCount t) ∧ ¬ (∀ t, signedStretch b t = triangleCount t) := by
  have := obstruction_six b obstruction
  constructor
  · intro l
    rw [l 6] at this
    revert this
    decide
  · intro r
    rw [r 6] at this
    revert this
    decide

/-! ## Sums of hives and propagation to all larger scales -/

theorem rh_sum (g k : Height) (e : Segment) :
    rh (fun p => g p + k p) e = rh g e + rh k e := by
  simp only [rh, slack]
  omega

/-- The sum of integral hives at scales `s` and `t` is an integral hive at scale `s + t`. -/
def fiberAdd {n h s t} (u : Fiber n h s) (v : Fiber n h t) : Fiber n h (s + t) :=
  ⟨fun p => u.val p + v.val p,
    fun e dom => by
      rw [rh_sum]
      have := u.property.1 e dom
      have := v.property.1 e dom
      omega,
    fun p rim => by
      have eu := u.property.2 p rim
      have ev := v.property.2 p rim
      simp only [scaled] at eu ev ⊢
      rw [eu, ev, Int.natCast_add, Int.add_mul]⟩

theorem ratPlane_sub {x y z u v : Height} {s t : Nat}
    (huv : RatPlane x y z (s + t) (fun p => u p + v p)) (hv : RatPlane x y z t v) :
    RatPlane x y z s u := by
  obtain ⟨m, i, j, k, hm, sum, eq⟩ := huv
  obtain ⟨m', i', j', k', hm', sum', eq'⟩ := hv
  refine ⟨m * m', m' * i - m * i', m' * j - m * j', m' * k - m * k',
    Int.mul_ne_zero hm hm', ?_, ?_⟩
  · have s1 := congrArg (m' * ·) sum
    have s2 := congrArg (m * ·) sum'
    simp only [Int.natCast_add, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm,
      Int.mul_left_comm] at s1 s2 ⊢
    omega
  · intro p
    have e1 := congrArg (m' * ·) (eq p)
    have e2 := congrArg (m * ·) (eq' p)
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
      Int.mul_comm, Int.mul_left_comm] at e1 e2 ⊢
    omega

/-- One integral hive off the plane at scale `s` gives one at every scale `t ≥ s`. -/
theorem off_plane_beyond {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (x y z : Fiber n h 1) {p q : Pt}
    (nonzero : determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0)
    {s : Nat} (w : Fiber n h s) (off : ¬ RatPlane x.val y.val z.val s w.val)
    {t : Nat} (le : s ≤ t) : triangleCount t < signedStretch b t := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le le
  apply off_plane_count rim x y z nonzero (fiberAdd w (vertexAt x y z r))
  intro inPlane
  exact off (ratPlane_sub inPlane (vertexAt_plane x y z r))

/-! ## Half steps at an arbitrary integral hive of the plane -/

noncomputable def halfStepAt {n h s} (u : Fiber n h s) {c : Cycle n}
    (pres : Preserving u.val c) : Fiber n h (2 * s) :=
  ⟨fun p => 2 * u.val p + c.increment p,
    (preserving_iff_half_step c u.property.1).mp pres,
    fun p rim => by
      have eu := u.property.2 p rim
      simp only [scaled] at eu ⊢
      rw [eu, c.increment_boundary rim, Int.add_zero, Int.natCast_mul, Int.mul_assoc] <;> omega⟩

theorem halfStepAt_off_plane {n h s} {x y z : Height} {u : Fiber n h s} {c : Cycle n}
    (pres : Preserving u.val c) (hu : RatPlane x y z s u.val)
    (bad : ¬ RatParallel x y z c.increment) :
    ¬ RatPlane x y z (2 * s) (halfStepAt u pres).val := by
  rintro ⟨m, i, j, k, hm, sum, eq⟩
  obtain ⟨m', i', j', k', hm', sum', eq'⟩ := hu
  apply bad
  refine ⟨m * m', m' * j - (m * j' + m * j'), m' * k - (m * k' + m * k'),
    Int.mul_ne_zero hm hm', fun p => ?_⟩
  have e1 := eq p
  have e2 := eq' p
  change m * (2 * u.val p + c.increment p) = i * x p + j * y p + k * z p at e1
  have total : i = m * (s : Int) + m * (s : Int) - j - k := by
    have cast : ((2 * s : Nat) : Int) = (s : Int) + (s : Int) := by omega
    rw [cast, Int.mul_add] at sum
    omega
  have total' : i' = m' * (s : Int) - j' - k' := by omega
  subst total total'
  have double : ∀ a : Int, 2 * a = a + a := fun a => by omega
  rw [double] at e1
  have f1 := congrArg (m' * ·) e1
  have f2 := congrArg (m * ·) e2
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm] at f1 f2 ⊢
  omega

/-- **Local tangency from one value.** A cycle preserving at an integral hive of the
plane at scale `s` is parallel to the plane as soon as `f (2s)` is at most the number
of lattice points of the `2s`-fold triangle. -/
theorem preserving_off_plane {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (x y z : Fiber n h 1) {p q : Pt}
    (nonzero : determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0)
    {s : Nat} (u : Fiber n h s) (hu : RatPlane x.val y.val z.val s u.val)
    {c : Cycle n} (pres : Preserving u.val c)
    (bad : ¬ RatParallel x.val y.val z.val c.increment)
    {t : Nat} (le : 2 * s ≤ t) : triangleCount t < signedStretch b t :=
  off_plane_beyond rim x y z nonzero (halfStepAt u pres) (halfStepAt_off_plane pres hu bad) le

theorem parallel_of_value {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (x y z : Fiber n h 1) {p q : Pt}
    (nonzero : determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0)
    {s : Nat} (u : Fiber n h s) (hu : RatPlane x.val y.val z.val s u.val)
    (value : signedStretch b (2 * s) ≤ triangleCount (2 * s))
    (c : Cycle n) (pres : Preserving u.val c) : RatParallel x.val y.val z.val c.increment := by
  apply Classical.byContradiction
  intro bad
  have := preserving_off_plane rim x y z nonzero u hu pres bad (Nat.le_refl _)
  omega

theorem base_plane {n h} (x y z : Fiber n h 1) : RatPlane x.val y.val z.val 1 x.val :=
  ⟨1, 1, 0, 0, by decide, by decide, fun p => by simp⟩

/-- At a base vertex: `f 2 ≤ 6` makes every preserving cycle parallel to the plane. -/
theorem vertex_parallel_of_two {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (x y z : Fiber n h 1) {p q : Pt}
    (nonzero : determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0)
    (two : signedStretch b 2 ≤ 6) (c : Cycle n) (pres : Preserving x.val c) :
    RatParallel x.val y.val z.val c.increment :=
  parallel_of_value rim x y z nonzero x (base_plane x y z) two c pres

/-- Tight rhombi only shrink from the centroid to any point of the plane, so a cycle
preserving anywhere on the plane is preserving at the centroid. -/
theorem preserving_centroid_of_plane {n h} {x y z : Fiber n h 1} {t : Nat} {w : Height}
    (hw : RatPlane x.val y.val z.val t w) {c : Cycle n} (pres : Preserving w c) :
    Preserving (centroidHeight x.val y.val z.val) c := by
  intro e dom flat
  exact pres e dom (tight_of_plane x.property.1 y.property.1 z.property.1 hw dom flat)

/-- The formulation "every preserving step at every integral hive of the plane is
parallel" is equivalent to centroid tangency: the centroid is such a hive. -/
def PlaneTangent (n : Nat) (h : Height) : Prop :=
  ∀ (x y z : Fiber n h 1) (p q : Pt),
    determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0 →
    ∀ (t : Nat) (w : Fiber n h t), RatPlane x.val y.val z.val t w.val →
      ∀ c : Cycle n, Preserving w.val c → RatParallel x.val y.val z.val c.increment

theorem centroid_plane {n h} (x y z : Fiber n h 1) :
    RatPlane x.val y.val z.val 3 (fiberAdd (fiberAdd x y) z).val :=
  ⟨1, 1, 1, 1, by decide, by decide, fun p => by
    simp only [fiberAdd, Int.one_mul]⟩

theorem planeTangent_iff_centroid (n : Nat) (h : Height) :
    PlaneTangent n h ↔ CentroidTangent n h := by
  constructor
  · intro all x y z p q nz c pres
    exact all x y z p q nz 3 (fiberAdd (fiberAdd x y) z) (centroid_plane x y z) c pres
  · intro centroid x y z p q nz t w hw c pres
    exact centroid x y z p q nz c (preserving_centroid_of_plane hw pres)

/-! ## Secure steps at a base hive -/

/-- With exactly three integral hives at scale one, a secure step at one of them goes
to one of the other two. -/
theorem secure_at_base {n h} {x y z : Fiber n h 1}
    (cover : ∀ w : Fiber n h 1, w = x ∨ w = y ∨ w = z) {c : Cycle n} (sec : Secure x.val c) :
    c.increment = (fun p => y.val p - x.val p) ∨ c.increment = (fun p => z.val p - x.val p) := by
  obtain ⟨w, eq⟩ := (secure_iff_fiber_neighbor x c).mp sec
  rcases cover w with same | same | same <;> subst same
  · exfalso
    obtain ⟨e, _, _, jump⟩ := c.increment_primitive
    have src : w.val e.src = w.val e.src + c.increment e.src := congrFun eq e.src
    have dst : w.val e.dst = w.val e.dst + c.increment e.dst := congrFun eq e.dst
    omega
  · left
    funext p
    have at_p : w.val p = x.val p + c.increment p := congrFun eq p
    omega
  · right
    funext p
    have at_p : w.val p = x.val p + c.increment p := congrFun eq p
    omega

/-! ## Equivalent forms of the multiplicity-three theorem -/

theorem obstruction_beyond_six {n : Nat} (b : PartitionBoundary n)
    (obstruction : CentroidObstruction n (HiveLRArrays.boundaryHeight b))
    {t : Nat} (le : 6 ≤ t) : triangleCount t < signedStretch b t := by
  obtain ⟨x, y, z, p, q, c, nz, pres, bad⟩ := obstruction
  exact off_plane_beyond (HiveLRArrays.boundaryHeight_rim b) x y z nz
    (halfStep x y z pres) (halfStep_off_plane pres bad) le

theorem c3_two_laws_iff_no_obstruction {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3) :
    ((∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t)) ↔
      ¬ CentroidObstruction n (HiveLRArrays.boundaryHeight b) := by
  constructor
  · intro laws obstruction
    have := obstruction_excludes_laws b obstruction
    rcases laws with l | r
    · exact this.1 l
    · exact this.2 r
  · intro none
    exact c3_two_laws_of_tangent b three (tangent_of_no_obstruction none)

/-- Any single scale `t ≥ 6` with `f t ≤ (t+1)(t+2)/2` certifies the two laws. -/
theorem c3_two_laws_iff_some_scale {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3) :
    ((∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t)) ↔
      ∃ t, 6 ≤ t ∧ signedStretch b t ≤ triangleCount t := by
  constructor
  · intro laws
    refine ⟨6, Nat.le_refl 6, ?_⟩
    exact (c3_two_laws_iff_six b three).mp laws
  · rintro ⟨t, le, value⟩
    rcases c3_trichotomy b three with l | r | obstruction
    · exact Or.inl l
    · exact Or.inr r
    · have := obstruction_beyond_six b obstruction le
      omega

theorem growth_of_two_laws {f : Nat → Nat}
    (laws : (∀ t, f t = lineCount t) ∨ (∀ t, f t = triangleCount t)) : GrowthAtMostTwo f := by
  refine ⟨6, 1, fun t ht => ?_⟩
  have sq : t ≤ t * t := by
    have := Nat.mul_le_mul (Nat.le_refl t) ht
    rwa [Nat.mul_one] at this
  have expand : (t + 1) * (t + 2) = t * t + 3 * t + 2 := by
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  have half : (t + 1) * (t + 2) / 2 ≤ (t + 1) * (t + 2) := Nat.div_le_self _ _
  rw [Nat.mul_assoc]
  rcases laws with l | r
  · rw [l t]
    unfold lineCount
    omega
  · rw [r t]
    unfold triangleCount
    omega

/-- The two laws are equivalent to the library's quiver-input growth bound. -/
theorem c3_two_laws_iff_growth {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3) :
    ((∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t)) ↔
      GrowthAtMostTwo (signedStretch b) :=
  ⟨growth_of_two_laws, signed_lr_axis_three b three⟩

/-! ## The missing lemma as a single LR-graph edge at scale six -/

/-- The scale-six hive `2 (x + y + z)`. -/
def doubleCentroid {n h} (x y z : Fiber n h 1) : Fiber n h 6 :=
  ⟨fun p => 2 * centroidHeight x.val y.val z.val p,
    fun e dom => by
      have := centroid_feasible x y z e dom
      have key : rh (fun p => 2 * centroidHeight x.val y.val z.val p) e =
          2 * rh (centroidHeight x.val y.val z.val) e := by
        simp only [rh, slack]
        omega
      omega,
    fun p rim => by
      have ex := x.property.2 p rim
      have ey := y.property.2 p rim
      have ez := z.property.2 p rim
      simp only [scaled, Int.natCast_one, Int.one_mul] at ex ey ez
      simp only [centroidHeight, ex, ey, ez, scaled]
      omega⟩

theorem doubleCentroid_plane {n h} (x y z : Fiber n h 1) :
    RatPlane x.val y.val z.val 6 (doubleCentroid x y z).val :=
  ⟨1, 2, 2, 2, by decide, by decide, fun p => by
    simp only [doubleCentroid, centroidHeight]
    omega⟩

/-- An LR-graph edge at scale six from `2 (x + y + z)` to a hive off the plane. -/
def CentroidEdgeOff (n : Nat) (h : Height) : Prop :=
  ∃ (x y z : Fiber n h 1) (p q : Pt) (w : Fiber n h 6),
    determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0 ∧
    SecureStep (doubleCentroid x y z) w ∧ ¬ RatPlane x.val y.val z.val 6 w.val

theorem obstruction_iff_edge (n : Nat) (h : Height) :
    CentroidObstruction n h ↔ CentroidEdgeOff n h := by
  constructor
  · rintro ⟨x, y, z, p, q, c, nz, pres, bad⟩
    exact ⟨x, y, z, p, q, halfStep x y z pres, nz, ⟨c, rfl⟩, halfStep_off_plane pres bad⟩
  · rintro ⟨x, y, z, p, q, w, nz, ⟨c, eq⟩, off⟩
    refine ⟨x, y, z, p, q, c, nz, ?_, ?_⟩
    · have sec : Secure (doubleCentroid x y z).val c :=
        (secure_iff_fiber_neighbor (doubleCentroid x y z) c).mpr ⟨w, eq⟩
      intro e dom flat
      have := sec e dom
      have key : rh (doubleCentroid x y z).val e =
          2 * rh (centroidHeight x.val y.val z.val) e := by
        simp only [doubleCentroid, rh, slack]
        omega
      omega
    · intro par
      apply off
      rw [eq]
      exact plane_add_parallel (doubleCentroid_plane x y z) par

theorem c3_two_laws_iff_no_edge {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3) :
    ((∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t)) ↔
      ¬ CentroidEdgeOff n (HiveLRArrays.boundaryHeight b) := by
  rw [c3_two_laws_iff_no_obstruction b three, obstruction_iff_edge]

/-! ## Step rigidity is unavailable at the centroid

The line case uses the antipodal lemma `preserving_secure`, whose hypothesis is that
the secure cycles at the hive are pairwise equal or reverse. At the centroid of a
noncollinear triple this hypothesis always fails, because the scale-one LR graph on
the three base hives is connected and so has two edges. -/

theorem no_relation {x y z : Height} {p q : Pt}
    (nonzero : determinant (difference y x) (difference z x) p q ≠ 0) {j k : Int}
    (rel : ∀ r, j * (y r - x r) + k * (z r - x r) = 0) : j = 0 ∧ k = 0 := by
  apply independent_of_minor nonzero
  funext r
  simp only [combination, difference, Int.zero_mul, Int.add_zero]
  exact rel r

theorem first_step {V : Type} {R : V → V → Prop} {u w : V} (walk : Walk R u w)
    (ne : u ≠ w) : ∃ u', R u u' := by
  cases walk with
  | nil => exact absurd rfl ne
  | cons edge _ => exact ⟨_, edge⟩

theorem secureStep_ne {n h t} {u u' : Fiber n h t} (step : SecureStep u u') : u ≠ u' := by
  rintro rfl
  obtain ⟨c, eq⟩ := step
  obtain ⟨e, _, _, jump⟩ := c.increment_primitive
  have src : u.val e.src = u.val e.src + c.increment e.src := congrFun eq e.src
  have dst : u.val e.dst = u.val e.dst + c.increment e.dst := congrFun eq e.dst
  omega

theorem secure_of_sum {n h} {H : Height} {c : Cycle n} (a b d : Fiber n h 1)
    (eq : ∀ p, H p + c.increment p = a.val p + b.val p + d.val p) : Secure H c := by
  intro e dom
  have ha := a.property.1 e dom
  have hb := b.property.1 e dom
  have hd := d.property.1 e dom
  have key : rh H e + rh c.increment e = rh a.val e + rh b.val e + rh d.val e := by
    have s1 := eq e.src
    have s2 := eq e.dst
    have s3 := eq e.tips.1
    have s4 := eq e.tips.2
    simp only [rh, slack]
    omega
  omega

/-- Two secure cycles at the centroid that are neither equal nor reverse. -/
theorem centroid_not_rigid {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) {x y z : Fiber n h 1}
    (cover : ∀ w : Fiber n h 1, w = x ∨ w = y ∨ w = z) {p q : Pt}
    (nonzero : determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0) :
    ∃ a c : Cycle n, Secure (centroidHeight x.val y.val z.val) a ∧
      Secure (centroidHeight x.val y.val z.val) c ∧ a ≠ c ∧ a ≠ c.rev := by
  have conn := fullConnected_all_scales_of_BI HiveAlgorithm3.biConnected rim 1
  have xy : x ≠ y := by
    rintro rfl
    apply nonzero
    simp [determinant, difference]
  have zx : z ≠ x := by
    rintro rfl
    apply nonzero
    simp [determinant, difference]
  have none : ∀ j k : Int, (j ≠ 0 ∨ k ≠ 0) →
      ¬ ∀ r, j * (y.val r - x.val r) + k * (z.val r - x.val r) = 0 := by
    intro j k nz rel
    have := no_relation nonzero rel
    omega
  obtain ⟨walkZ⟩ := conn z x
  obtain ⟨w1, s1⟩ := first_step walkZ zx
  have n1 := secureStep_ne s1
  obtain ⟨c1, e1⟩ := s1
  rcases cover w1 with h1 | h1 | h1
  · rw [h1] at e1
    obtain ⟨walkY⟩ := conn y x
    obtain ⟨w2, s2⟩ := first_step walkY (Ne.symm xy)
    have n2 := secureStep_ne s2
    obtain ⟨c2, e2⟩ := s2
    rcases cover w2 with h2 | h2 | h2
    · rw [h2] at e2
      refine ⟨c1, c2, secure_of_sum x y x (fun r => ?_), secure_of_sum x z x (fun r => ?_),
        fun eq => ?_, fun eq => ?_⟩
      · have a1 : x.val r = z.val r + c1.increment r := congrFun e1 r
        simp only [centroidHeight]
        omega
      · have a2 : x.val r = y.val r + c2.increment r := congrFun e2 r
        simp only [centroidHeight]
        omega
      · have inc := congrArg Cycle.increment eq
        exact none 1 (-1) (Or.inl (by decide)) (fun r => by
          have a1 : x.val r = z.val r + c1.increment r := congrFun e1 r
          have a2 : x.val r = y.val r + c2.increment r := congrFun e2 r
          have a3 : c1.increment r = c2.increment r := congrFun inc r
          omega)
      · have inc := congrArg Cycle.increment eq
        rw [Cycle.increment_rev] at inc
        exact none 1 1 (Or.inl (by decide)) (fun r => by
          have a1 : x.val r = z.val r + c1.increment r := congrFun e1 r
          have a2 : x.val r = y.val r + c2.increment r := congrFun e2 r
          have a3 : c1.increment r = - c2.increment r := congrFun inc r
          omega)
    · exact absurd h2.symm n2
    · rw [h2] at e2
      refine ⟨c1, c2, secure_of_sum x y x (fun r => ?_), secure_of_sum x z z (fun r => ?_),
        fun eq => ?_, fun eq => ?_⟩
      · have a1 : x.val r = z.val r + c1.increment r := congrFun e1 r
        simp only [centroidHeight]
        omega
      · have a2 : z.val r = y.val r + c2.increment r := congrFun e2 r
        simp only [centroidHeight]
        omega
      · have inc := congrArg Cycle.increment eq
        exact none 1 (-2) (Or.inl (by decide)) (fun r => by
          have a1 : x.val r = z.val r + c1.increment r := congrFun e1 r
          have a2 : z.val r = y.val r + c2.increment r := congrFun e2 r
          have a3 : c1.increment r = c2.increment r := congrFun inc r
          omega)
      · have inc := congrArg Cycle.increment eq
        rw [Cycle.increment_rev] at inc
        exact none 1 0 (Or.inl (by decide)) (fun r => by
          have a1 : x.val r = z.val r + c1.increment r := congrFun e1 r
          have a2 : z.val r = y.val r + c2.increment r := congrFun e2 r
          have a3 : c1.increment r = - c2.increment r := congrFun inc r
          omega)
  · rw [h1] at e1
    obtain ⟨walkX⟩ := conn x y
    obtain ⟨w2, s2⟩ := first_step walkX xy
    have n2 := secureStep_ne s2
    obtain ⟨c2, e2⟩ := s2
    rcases cover w2 with h2 | h2 | h2
    · exact absurd h2.symm n2
    · rw [h2] at e2
      refine ⟨c1, c2, secure_of_sum x y y (fun r => ?_), secure_of_sum y y z (fun r => ?_),
        fun eq => ?_, fun eq => ?_⟩
      · have a1 : y.val r = z.val r + c1.increment r := congrFun e1 r
        simp only [centroidHeight]
        omega
      · have a2 : y.val r = x.val r + c2.increment r := congrFun e2 r
        simp only [centroidHeight]
        omega
      · have inc := congrArg Cycle.increment eq
        exact none 0 1 (Or.inr (by decide)) (fun r => by
          have a1 : y.val r = z.val r + c1.increment r := congrFun e1 r
          have a2 : y.val r = x.val r + c2.increment r := congrFun e2 r
          have a3 : c1.increment r = c2.increment r := congrFun inc r
          omega)
      · have inc := congrArg Cycle.increment eq
        rw [Cycle.increment_rev] at inc
        exact none 2 (-1) (Or.inl (by decide)) (fun r => by
          have a1 : y.val r = z.val r + c1.increment r := congrFun e1 r
          have a2 : y.val r = x.val r + c2.increment r := congrFun e2 r
          have a3 : c1.increment r = - c2.increment r := congrFun inc r
          omega)
    · rw [h2] at e2
      refine ⟨c1, c2, secure_of_sum x y y (fun r => ?_), secure_of_sum y z z (fun r => ?_),
        fun eq => ?_, fun eq => ?_⟩
      · have a1 : y.val r = z.val r + c1.increment r := congrFun e1 r
        simp only [centroidHeight]
        omega
      · have a2 : z.val r = x.val r + c2.increment r := congrFun e2 r
        simp only [centroidHeight]
        omega
      · have inc := congrArg Cycle.increment eq
        exact none 1 (-2) (Or.inl (by decide)) (fun r => by
          have a1 : y.val r = z.val r + c1.increment r := congrFun e1 r
          have a2 : z.val r = x.val r + c2.increment r := congrFun e2 r
          have a3 : c1.increment r = c2.increment r := congrFun inc r
          omega)
      · have inc := congrArg Cycle.increment eq
        rw [Cycle.increment_rev] at inc
        exact none 1 0 (Or.inl (by decide)) (fun r => by
          have a1 : y.val r = z.val r + c1.increment r := congrFun e1 r
          have a2 : z.val r = x.val r + c2.increment r := congrFun e2 r
          have a3 : c1.increment r = - c2.increment r := congrFun inc r
          omega)
  · exact absurd h1.symm n1

/-- In particular the hypothesis of the antipodal lemma fails at every centroid. -/
theorem centroid_antipodal_fails {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) {x y z : Fiber n h 1}
    (cover : ∀ w : Fiber n h 1, w = x ∨ w = y ∨ w = z) {p q : Pt}
    (nonzero : determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0) :
    ¬ ∀ a c : Cycle n, Secure (centroidHeight x.val y.val z.val) a →
      Secure (centroidHeight x.val y.val z.val) c → a = c ∨ a = c.rev := by
  intro pairs
  obtain ⟨a, c, sa, sc, ne, nr⟩ := centroid_not_rigid rim cover nonzero
  rcases pairs a c sa sc with eq | eq
  · exact ne eq
  · exact nr eq

/-! ## A conditional route through one base vertex

`PreservingSpan n h x` says that every integral hive `w` of every scale `t` satisfies
`m (w - t x) = Σ kᵢ · cᵢ.increment` for some `m ≠ 0`, integers `kᵢ`, and cycles `cᵢ`
that are preserving at `x`. It does not mention multiplicity three. It is NOT proved
here. Under it, the two laws are decided at scale two. It is false at a leaf of a
path-shaped scale-one LR graph (`span_fails_at_leaf`, module `PlaneLeaf`): there the only
preserving cycle is the step to the middle hive, while `z - y` is a feasible direction.
So it is not a general property of hive polytopes. -/

def PreservingSpan (n : Nat) (h : Height) (x : Fiber n h 1) : Prop :=
  ∀ (t : Nat) (w : Fiber n h t), ∃ (m : Int) (cs : List (Int × Cycle n)), m ≠ 0 ∧
    (∀ kc ∈ cs, Preserving x.val kc.2) ∧
    ∀ p, m * (w.val p - (t : Int) * x.val p) = (cs.map fun kc => kc.1 * kc.2.increment p).sum

theorem parallel_sum {n : Nat} {x y z : Height} (cs : List (Int × Cycle n))
    (all : ∀ kc ∈ cs, RatParallel x y z kc.2.increment) :
    RatParallel x y z (fun p => (cs.map fun kc => kc.1 * kc.2.increment p).sum) := by
  induction cs with
  | nil => exact ⟨1, 0, 0, by decide, fun p => by simp⟩
  | cons kc cs ih =>
    obtain ⟨m0, j0, k0, hm0, e0⟩ := all kc (List.mem_cons_self ..)
    obtain ⟨m1, j1, k1, hm1, e1⟩ := ih (fun kc' mem => all kc' (List.mem_cons_of_mem _ mem))
    refine ⟨m0 * m1, kc.1 * m1 * j0 + m0 * j1, kc.1 * m1 * k0 + m0 * k1,
      Int.mul_ne_zero hm0 hm1, fun p => ?_⟩
    have f0 : m0 * kc.2.increment p = j0 * (y p - x p) + k0 * (z p - x p) := e0 p
    have f1 : m1 * (cs.map fun kc => kc.1 * kc.2.increment p).sum =
        j1 * (y p - x p) + k1 * (z p - x p) := e1 p
    show m0 * m1 * ((kc :: cs).map fun kc => kc.1 * kc.2.increment p).sum = _
    simp only [List.map_cons, List.sum_cons]
    have a := congrArg (kc.1 * m1 * ·) f0
    have b := congrArg (m0 * ·) f1
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
      Int.mul_comm, Int.mul_left_comm] at a b ⊢
    omega

theorem plane_of_span {n h} {x y z : Fiber n h 1} (span : PreservingSpan n h x)
    (vertex : ∀ c : Cycle n, Preserving x.val c → RatParallel x.val y.val z.val c.increment)
    (t : Nat) (w : Fiber n h t) : RatPlane x.val y.val z.val t w.val := by
  obtain ⟨m, cs, hm, pres, eq⟩ := span t w
  obtain ⟨m', j, k, hm', par⟩ := parallel_sum cs (fun kc mem => vertex kc.2 (pres kc mem))
  refine ⟨m' * m, m' * m * t - j - k, j, k, Int.mul_ne_zero hm' hm, by omega, fun p => ?_⟩
  have e1 : m * (w.val p - (t : Int) * x.val p) =
      (cs.map fun kc => kc.1 * kc.2.increment p).sum := eq p
  have e2 : m' * (cs.map fun kc => kc.1 * kc.2.increment p).sum =
      j * (y.val p - x.val p) + k * (z.val p - x.val p) := par p
  have f := congrArg (m' * ·) e1
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm] at f e2 ⊢
  omega

/-- Two laws from planarity of every dilate, for every noncollinear base triple. -/
theorem c3_two_laws_of_planes {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3)
    (planes : ∀ (x y z : Fiber n (HiveLRArrays.boundaryHeight b) 1) (p q : Pt),
      determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0 →
      ∀ (t : Nat) (w : Fiber n (HiveLRArrays.boundaryHeight b) t),
        RatPlane x.val y.val z.val t w.val) :
    (∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t) := by
  have rim := HiveLRArrays.boundaryHeight_rim b
  have model := littlewood_richardson_hives rim
  obtain ⟨v⟩ := three_base_hives_of_count (base_count b three)
  by_cases minor : ThreePointMinor v
  · obtain ⟨A, _, _, _⟩ := orient_base v minor
    have nz : determinant (difference A.b.val A.a.val) (difference A.c.val A.a.val) A.p A.q ≠ 0 := by
      have := A.independent
      omega
    have plane (t : Nat) (_ : 0 < t) (y : Fiber n (HiveLRArrays.boundaryHeight b) t) :
        A.InPlane (t : Int) y.val :=
      inPlane_of_ratPlane A (planes A.a A.b A.c A.p A.q nz t y)
    obtain ⟨P, law, _⟩ := signed_lr_planar_polynomiality rim A plane
    exact signed_lr_axis_three b three (growth_of_polynomial law)
  · left
    have line := collinear_counts rim v ((no_minor_iff_collinear v).mp minor)
    intro t
    cases t with
    | zero => exact signed_lr_stretch_zero rim
    | succ t => exact count_unique (model.hiveCount (t + 1)) (line (t + 1) (by omega))

/-- **Conditional route.** Preserving spans at the scale-one hives and `f 2 ≤ 6` give the
two laws. -/
theorem c3_two_laws_of_span {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3)
    (span : ∀ x : Fiber n (HiveLRArrays.boundaryHeight b) 1,
      PreservingSpan n (HiveLRArrays.boundaryHeight b) x)
    (two : signedStretch b 2 ≤ 6) :
    (∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t) :=
  c3_two_laws_of_planes b three (fun x y z _ _ nz t w =>
    plane_of_span (span x)
      (vertex_parallel_of_two (HiveLRArrays.boundaryHeight_rim b) x y z nz two) t w)

theorem c3_two_laws_iff_two_of_span {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3)
    (span : ∀ x : Fiber n (HiveLRArrays.boundaryHeight b) 1,
      PreservingSpan n (HiveLRArrays.boundaryHeight b) x) :
    ((∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t)) ↔
      signedStretch b 2 ≤ 6 := by
  constructor
  · rintro (l | r)
    · rw [l 2]
      decide
    · rw [r 2]
      decide
  · exact c3_two_laws_of_span b three span

end LeanPlane

#print axioms LeanPlane.plane_add_parallel
#print axioms LeanPlane.tight_of_plane
#print axioms LeanPlane.step_in_plane
#print axioms LeanPlane.all_scales_in_plane
#print axioms LeanPlane.inPlane_of_ratPlane
#print axioms LeanPlane.growth_of_polynomial
#print axioms LeanPlane.c3_two_laws_of_tangent
#print axioms LeanPlane.triangle_lower
#print axioms LeanPlane.off_plane_count
#print axioms LeanPlane.halfStep_off_plane
#print axioms LeanPlane.obstruction_six
#print axioms LeanPlane.c3_trichotomy
#print axioms LeanPlane.c3_two_laws_of_six
#print axioms LeanPlane.c3_two_laws_iff_six
#print axioms LeanPlane.c3_tangent_iff_six
#print axioms LeanPlane.obstruction_excludes_laws
#print axioms LeanPlane.off_plane_beyond
#print axioms LeanPlane.halfStepAt_off_plane
#print axioms LeanPlane.preserving_off_plane
#print axioms LeanPlane.parallel_of_value
#print axioms LeanPlane.vertex_parallel_of_two
#print axioms LeanPlane.planeTangent_iff_centroid
#print axioms LeanPlane.secure_at_base
#print axioms LeanPlane.obstruction_beyond_six
#print axioms LeanPlane.c3_two_laws_iff_no_obstruction
#print axioms LeanPlane.c3_two_laws_iff_some_scale
#print axioms LeanPlane.growth_of_two_laws
#print axioms LeanPlane.c3_two_laws_iff_growth
#print axioms LeanPlane.obstruction_iff_edge
#print axioms LeanPlane.c3_two_laws_iff_no_edge
#print axioms LeanPlane.centroid_not_rigid
#print axioms LeanPlane.centroid_antipodal_fails
#print axioms LeanPlane.parallel_sum
#print axioms LeanPlane.plane_of_span
#print axioms LeanPlane.c3_two_laws_of_planes
#print axioms LeanPlane.c3_two_laws_of_span
#print axioms LeanPlane.c3_two_laws_iff_two_of_span

/-! Endpoint types and exact statements, echoed into the build audit. -/
#print GeneralLR.signedMultiplicity
#print EhrhartCells.signedStretch
#print LeanPlane.RatPlane
#print LeanPlane.RatParallel
#print LeanPlane.CentroidTangent
#print LeanPlane.CentroidObstruction
#print LeanPlane.CentroidEdgeOff
#print LeanPlane.PreservingSpan
#check @LeanPlane.c3_trichotomy
#check @LeanPlane.c3_two_laws_of_tangent
#check @LeanPlane.c3_two_laws_iff_six
#check @LeanPlane.c3_two_laws_iff_some_scale
#check @LeanPlane.c3_two_laws_iff_growth
#check @LeanPlane.c3_two_laws_iff_no_obstruction
#check @LeanPlane.c3_two_laws_iff_no_edge
#check @LeanPlane.c3_tangent_iff_six
#check @LeanPlane.triangle_lower
#check @LeanPlane.obstruction_beyond_six
#check @LeanPlane.planeTangent_iff_centroid
#check @LeanPlane.parallel_of_value
#check @LeanPlane.secure_at_base
#check @LeanPlane.centroid_antipodal_fails
#check @LeanPlane.c3_two_laws_of_span
#check @LeanPlane.c3_two_laws_iff_two_of_span
