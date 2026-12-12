import ThreeStack

/-!
# Multiplicity three: a shortest centroid obstruction is invisible from the triangle

Let `x y z` be noncollinear integral hives at scale one and `H = x + y + z`. A
*shortest obstruction* is a cycle `c` preserving at `H`, not parallel to the plane of
`x y z`, such that every shorter cycle preserving at `H` is parallel.

* `shortest_secure_of_preserving`: at every integral hive `u` (any scale) whose flat
  rhombi include those of `H`, a shortest obstruction that is preserving at `u` is secure
  at `u`. The proof is the one-sided split (`split_preserving_left`): the preserving part
  is shorter, hence parallel, hence fixes the flats of `H`, so the other part is
  preserving at `H` as well; both parts parallel would make `c` parallel.
* `shortest_preserving_count`: if a shortest obstruction is preserving at an integral
  hive of the plane at scale `s`, then `f s > T s`.
* `c3_shortest_obstruction`: if the two laws fail, a shortest obstruction exists for the
  three base hives; it is secure at `H` (so `H + c` is an integral hive off the plane at
  scale three), it is not preserving at any of `x, y, z`, and it is preserving at a plane
  hive of scale `s` only when `f s > T s` (for instance, at an edge point `x + y` only
  when `f 2 ≥ 7`).
* `c3_two_laws_of_interior_hive` and its scale-one and scale-two forms: an integral hive
  whose flat rhombi are flat at all three base hives, at a scale `s` with `f s ≤ T s`,
  forces the two laws. Read contrapositively: in a failure every base hive (and, when
  `f 2 ≤ 6`, every edge point) has a flat rhombus that is not flat at the centroid. In the
  informal census (`explore/flats_census.py`) these hypotheses never hold for noncollinear
  bases, so they are restrictions on a counterexample, not new classes.
* `c3_line_of_interior_base` (unconditional): a scale-one integral hive that is flat only
  where all scale-one integral hives are flat forces the line law. Together with the
  library's `no_interior_lattice` this needs flatness at scale one only.
-/

namespace ThreeStack

open LeanPlane HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR EhrhartCells

/-- A shortest cycle among the cycles preserving at the centroid that are not parallel. -/
def ShortestObstruction {n : Nat} (x y z : Height) (c : Cycle n) : Prop :=
  Preserving (centroidHeight x y z) c ∧ ¬ RatParallel x y z c.increment ∧
    ∀ d : Cycle n, d.length < c.length → Preserving (centroidHeight x y z) d →
      RatParallel x y z d.increment

theorem shortest_of_obstruction {n : Nat} {x y z : Height} (c : Cycle n)
    (pres : Preserving (centroidHeight x y z) c) (bad : ¬ RatParallel x y z c.increment) :
    ∃ d : Cycle n, ShortestObstruction x y z d := by
  by_cases shorter : ∃ d : Cycle n, d.length < c.length ∧
      Preserving (centroidHeight x y z) d ∧ ¬ RatParallel x y z d.increment
  · obtain ⟨d, lt, pd, bd⟩ := shorter
    exact shortest_of_obstruction d pd bd
  · refine ⟨c, pres, bad, fun d lt pd => ?_⟩
    apply Classical.byContradiction
    intro bd
    exact shorter ⟨d, lt, pd, bd⟩
termination_by c.length

theorem parallel_add {x y z d d' : Height} (h1 : RatParallel x y z d)
    (h2 : RatParallel x y z d') : RatParallel x y z (fun p => d p + d' p) := by
  obtain ⟨m, j, k, hm, e⟩ := h1
  obtain ⟨m', j', k', hm', e'⟩ := h2
  refine ⟨m * m', m' * j + m * j', m' * k + m * k', Int.mul_ne_zero hm hm', fun p => ?_⟩
  have f1 := congrArg (m' * ·) (e p)
  have f2 := congrArg (m * ·) (e' p)
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm] at f1 f2 ⊢
  omega

/-- A parallel increment does not change the slack of a rhombus flat at the centroid. -/
theorem parallel_fixes_flats {n : Nat} {x y z d : Height}
    (fx : Feasible n x) (fy : Feasible n y) (fz : Feasible n z)
    (par : RatParallel x y z d) {e : Segment} (dom : DomainRhombus (Inside n) e)
    (flat : rh (centroidHeight x y z) e = 0) : rh d e = 0 := by
  obtain ⟨m, j, k, hm, eq⟩ := par
  have sx := fx e dom
  have sy := fy e dom
  have sz := fz e dom
  rw [rh_centroid] at flat
  have zx : rh x e = 0 := by omega
  have zy : rh y e = 0 := by omega
  have zz : rh z e = 0 := by omega
  have eq' : ∀ p, m * d p = (-j - k) * x p + j * y p + k * z p := by
    intro p
    have ep := eq p
    simp only [Int.mul_sub, Int.sub_mul, Int.neg_mul] at ep ⊢
    omega
  have rel := rh_relation eq' e
  rw [zx, zy, zz] at rel
  simp only [Int.mul_zero, Int.add_zero] at rel
  rcases Int.mul_eq_zero.mp rel with bad | good
  · exact absurd bad hm
  · exact good

/-- **One-sided split at a coarser hive.** A shortest obstruction that is preserving
at an integral hive whose flats include those of the centroid is secure there. -/
theorem shortest_secure_of_preserving {n : Nat} {h : Height} {s : Nat} {x y z : Height}
    {c : Cycle n} (fx : Feasible n x) (fy : Feasible n y) (fz : Feasible n z)
    (short : ShortestObstruction x y z c) (u : Fiber n h s)
    (flats : ∀ e, DomainRhombus (Inside n) e → rh (centroidHeight x y z) e = 0 → rh u.val e = 0)
    (pres : Preserving u.val c) : Secure u.val c := by
  apply Classical.byContradiction
  intro insecure
  obtain ⟨left, right, shorterL, shorterR, presL, total⟩ :=
    split_preserving_left u.property.1 c pres insecure
  have presLH : Preserving (centroidHeight x y z) left := by
    intro e dom flat
    exact presL e dom (flats e dom flat)
  have parL := short.2.2 left shorterL presLH
  have presRH : Preserving (centroidHeight x y z) right := by
    intro e dom flat
    have fixL := parallel_fixes_flats fx fy fz parL dom flat
    have pc := short.1 e dom flat
    have lin : rh c.increment e = rh left.increment e + rh right.increment e := by
      simp only [rh, slack, total]
      omega
    omega
  have parR := short.2.2 right shorterR presRH
  apply short.2.1
  have same : c.increment = fun p => left.increment p + right.increment p := funext total
  rw [same]
  exact parallel_add parL parR

/-- A shortest obstruction is secure at the centroid. -/
theorem shortest_secure_centroid {n : Nat} {h : Height} {x y z : Fiber n h 1} {c : Cycle n}
    (short : ShortestObstruction x.val y.val z.val c) :
    Secure (centroidHeight x.val y.val z.val) c :=
  shortest_secure_of_preserving x.property.1 y.property.1 z.property.1 short
    (centroidFiber x y z) (fun _ _ flat => flat) short.1

/-- **Where a shortest obstruction can be preserving.** At an integral hive of the
plane at scale `s` only if `f s > T s`. -/
theorem shortest_preserving_count {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (x y z : Fiber n h 1) {p q : Pt}
    (nz : determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0)
    {c : Cycle n} (short : ShortestObstruction x.val y.val z.val c)
    {s : Nat} (u : Fiber n h s) (hu : RatPlane x.val y.val z.val s u.val)
    (pres : Preserving u.val c) : triangleCount s < signedStretch b s := by
  have sec := shortest_secure_of_preserving x.property.1 y.property.1 z.property.1 short u
    (fun e dom flat => tight_of_plane x.property.1 y.property.1 z.property.1 hu dom flat) pres
  obtain ⟨w, eq⟩ := (secure_iff_fiber_neighbor u c).mp sec
  apply off_plane_count rim x y z nz w
  intro plane
  exact short.2.1 (parallel_of_plane_step hu plane (fun r => congrFun eq r))

theorem plane_second {n h} (x y z : Fiber n h 1) : RatPlane x.val y.val z.val 1 y.val :=
  ⟨1, 0, 1, 0, by decide, by decide, fun p => by simp⟩

theorem plane_third {n h} (x y z : Fiber n h 1) : RatPlane x.val y.val z.val 1 z.val :=
  ⟨1, 0, 0, 1, by decide, by decide, fun p => by simp⟩

/-- With the triangle law at scale one (`f 1 ≤ 3`), a shortest obstruction is not
preserving at any of the three base hives. -/
theorem shortest_not_base {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (x y z : Fiber n h 1) {p q : Pt}
    (nz : determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0)
    (one : signedStretch b 1 ≤ 3)
    {c : Cycle n} (short : ShortestObstruction x.val y.val z.val c) :
    ¬ Preserving x.val c ∧ ¬ Preserving y.val c ∧ ¬ Preserving z.val c := by
  have three : triangleCount 1 = 3 := by decide
  refine ⟨fun pres => ?_, fun pres => ?_, fun pres => ?_⟩
  · have := shortest_preserving_count rim x y z nz short x (base_plane x y z) pres
    omega
  · have := shortest_preserving_count rim x y z nz short y (plane_second x y z) pres
    omega
  · have := shortest_preserving_count rim x y z nz short z (plane_third x y z) pres
    omega

/-- Centroid tangency for one oriented base triple suffices for the two laws. -/
theorem two_laws_of_base_tangent {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3) (v : ThreeBaseHives n (HiveLRArrays.boundaryHeight b))
    (minor : ThreePointMinor v)
    (par : ∀ c : Cycle n, Preserving (centroidHeight v.a.val v.b.val v.c.val) c →
      RatParallel v.a.val v.b.val v.c.val c.increment) :
    (∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t) := by
  have rim := HiveLRArrays.boundaryHeight_rim b
  obtain ⟨A, ha, hb, hc⟩ := orient_base v minor
  have parA : ∀ c : Cycle n, Preserving (centroidHeight A.a.val A.b.val A.c.val) c →
      RatParallel A.a.val A.b.val A.c.val c.increment := by
    rw [ha, hb, hc]
    exact par
  have plane (t : Nat) (_ : 0 < t) (y : Fiber n (HiveLRArrays.boundaryHeight b) t) :
      A.InPlane (t : Int) y.val :=
    inPlane_of_ratPlane A (all_scales_in_plane rim A.a A.b A.c parA t y)
  obtain ⟨P, law, _⟩ := signed_lr_planar_polynomiality rim A plane
  exact signed_lr_axis_three b three (growth_of_polynomial law)

/-- **Shortest obstruction of a failure.** If the two laws fail, the three base hives
are noncollinear and carry a shortest obstruction `c`. It is secure at the centroid, it
is not preserving at any base hive, and at a plane hive of scale `s` it is preserving
only if `f s > T s`. -/
theorem c3_shortest_obstruction {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3)
    (fails : ¬ ((∀ t, signedStretch b t = lineCount t) ∨
      (∀ t, signedStretch b t = triangleCount t))) :
    ∃ (x y z : Fiber n (HiveLRArrays.boundaryHeight b) 1) (p q : Pt) (c : Cycle n),
      (∀ w, w = x ∨ w = y ∨ w = z) ∧
      determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0 ∧
      ShortestObstruction x.val y.val z.val c ∧
      Secure (centroidHeight x.val y.val z.val) c ∧
      ¬ Preserving x.val c ∧ ¬ Preserving y.val c ∧ ¬ Preserving z.val c ∧
      ∀ (s : Nat) (u : Fiber n (HiveLRArrays.boundaryHeight b) s),
        RatPlane x.val y.val z.val s u.val → Preserving u.val c →
          triangleCount s < signedStretch b s := by
  have rim := HiveLRArrays.boundaryHeight_rim b
  have model := littlewood_richardson_hives rim
  obtain ⟨v⟩ := three_base_hives_of_count (base_count b three)
  by_cases minor : ThreePointMinor v
  · have notPar : ¬ ∀ c : Cycle n, Preserving (centroidHeight v.a.val v.b.val v.c.val) c →
        RatParallel v.a.val v.b.val v.c.val c.increment :=
      fun par => fails (two_laws_of_base_tangent b three v minor par)
    have exists_bad : ∃ c : Cycle n, Preserving (centroidHeight v.a.val v.b.val v.c.val) c ∧
        ¬ RatParallel v.a.val v.b.val v.c.val c.increment := by
      apply Classical.byContradiction
      intro none
      apply notPar
      intro c pres
      apply Classical.byContradiction
      intro bad
      exact none ⟨c, pres, bad⟩
    obtain ⟨c0, pres0, bad0⟩ := exists_bad
    obtain ⟨c, short⟩ := shortest_of_obstruction c0 pres0 bad0
    obtain ⟨p, q, nz⟩ := minor
    have one : signedStretch b 1 ≤ 3 := by
      have := stretch_one b
      omega
    obtain ⟨nx, ny, nzz⟩ := shortest_not_base rim v.a v.b v.c nz one short
    exact ⟨v.a, v.b, v.c, p, q, c, v.exhaustive, nz, short, shortest_secure_centroid short,
      nx, ny, nzz, fun s u hu pres => shortest_preserving_count rim v.a v.b v.c nz short u hu pres⟩
  · exfalso
    apply fails
    left
    have line := collinear_counts rim v ((no_minor_iff_collinear v).mp minor)
    intro t
    cases t with
    | zero => exact signed_lr_stretch_zero rim
    | succ t => exact count_unique (model.hiveCount (t + 1)) (line (t + 1) (by omega))

/-! ## Interior-hive criteria -/

/-- **Interior-hive criterion.** If at some scale `s` with `f s ≤ T s` some integral hive
`u` has every flat rhombus flat at all integral hives of scale one, the two laws hold. -/
theorem c3_two_laws_of_interior_hive {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3) {s : Nat}
    (value : signedStretch b s ≤ triangleCount s)
    (u : Fiber n (HiveLRArrays.boundaryHeight b) s)
    (interior : ∀ (w : Fiber n (HiveLRArrays.boundaryHeight b) 1) (e : Segment),
      DomainRhombus (Inside n) e → rh u.val e = 0 → rh w.val e = 0) :
    (∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t) := by
  apply Classical.byContradiction
  intro fails
  obtain ⟨x, y, z, p, q, c, _, nz, short, _, _, _, _, count⟩ :=
    c3_shortest_obstruction b three fails
  have rim := HiveLRArrays.boundaryHeight_rim b
  have plane : RatPlane x.val y.val z.val s u.val := by
    apply Classical.byContradiction
    intro off
    have := off_plane_count rim x y z nz u off
    omega
  have pres : Preserving u.val c := by
    intro e dom flat
    have hx := interior x e dom flat
    have hy := interior y e dom flat
    have hz := interior z e dom flat
    have hH : rh (centroidHeight x.val y.val z.val) e = 0 := by
      rw [rh_centroid]
      omega
    exact short.1 e dom hH
  have := count s u plane pres
  omega

/-- Scale one: if some integral hive of scale one is flat only where all three are flat
(it lies in the relative interior of the smallest face containing them), the two laws
hold. -/
theorem c3_two_laws_of_interior_base {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3) (u : Fiber n (HiveLRArrays.boundaryHeight b) 1)
    (interior : ∀ (w : Fiber n (HiveLRArrays.boundaryHeight b) 1) (e : Segment),
      DomainRhombus (Inside n) e → rh u.val e = 0 → rh w.val e = 0) :
    (∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t) := by
  have value : signedStretch b 1 ≤ triangleCount 1 := by
    have one := stretch_one b
    have tri : triangleCount 1 = 3 := by decide
    omega
  exact c3_two_laws_of_interior_hive b three value u interior

/-- Scale two: if `f 2 ≤ 6` and every rhombus flat at two integral hives `x`, `y` of scale
one is flat at all of them, the two laws hold. -/
theorem c3_two_laws_of_interior_edge {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3) (two : signedStretch b 2 ≤ 6)
    (x y : Fiber n (HiveLRArrays.boundaryHeight b) 1)
    (interior : ∀ (w : Fiber n (HiveLRArrays.boundaryHeight b) 1) (e : Segment),
      DomainRhombus (Inside n) e → rh x.val e = 0 → rh y.val e = 0 → rh w.val e = 0) :
    (∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t) := by
  have value : signedStretch b 2 ≤ triangleCount 2 := by
    have tri : triangleCount 2 = 6 := by decide
    omega
  apply c3_two_laws_of_interior_hive b three value (fiberAdd x y)
  intro w e dom flat
  have sx := x.property.1 e dom
  have sy := y.property.1 e dom
  have flat' : rh x.val e + rh y.val e = 0 := by
    rw [← rh_sum x.val y.val e]
    exact flat
  exact interior w e dom (by omega) (by omega)

/-- **Scale-one interior hives force the line law.** If some integral hive of scale one
is flat only where every integral hive of scale one is flat, the coefficients follow
`2t+1`. With noncollinear base hives the triangle law would put every integral hive of
every scale in their plane, making the hive an interior lattice point, which the
library's `no_interior_lattice` excludes. This strengthens the hypothesis of
`no_interior_lattice` (flat at all scales) to flatness at scale one. -/
theorem c3_line_of_interior_base {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3) (u : Fiber n (HiveLRArrays.boundaryHeight b) 1)
    (interior : ∀ (w : Fiber n (HiveLRArrays.boundaryHeight b) 1) (e : Segment),
      DomainRhombus (Inside n) e → rh u.val e = 0 → rh w.val e = 0) :
    ∀ t, signedStretch b t = lineCount t := by
  have rim := HiveLRArrays.boundaryHeight_rim b
  have model := littlewood_richardson_hives rim
  obtain ⟨v⟩ := three_base_hives_of_count (base_count b three)
  by_cases minor : ThreePointMinor v
  · exfalso
    obtain ⟨p, q, nz⟩ := minor
    have lower := triangle_lower rim v.a v.b v.c nz
    rcases c3_two_laws_of_interior_base b three u interior with line | triangle
    · have two := lower 2
      rw [line 2] at two
      exact absurd two (by decide)
    · have inside : HiveEhrhart.InteriorSlack u := by
        intro e dom flat t _ w
        have plane : RatPlane v.a.val v.b.val v.c.val t w.val := by
          apply Classical.byContradiction
          intro off
          have more := off_plane_count rim v.a v.b v.c nz w off
          rw [triangle t] at more
          exact Nat.lt_irrefl _ more
        have ha := interior v.a e dom flat
        have hb := interior v.b e dom flat
        have hc := interior v.c e dom flat
        have hH : rh (centroidHeight v.a.val v.b.val v.c.val) e = 0 := by
          rw [rh_centroid]
          omega
        exact tight_of_plane v.a.property.1 v.b.property.1 v.c.property.1 plane dom hH
      exact HiveEhrhart.no_interior_lattice rim v.exhaustive nz ⟨⟨u, inside⟩⟩
  · have line := collinear_counts rim v ((no_minor_iff_collinear v).mp minor)
    intro t
    cases t with
    | zero => exact signed_lr_stretch_zero rim
    | succ t => exact count_unique (model.hiveCount (t + 1)) (line (t + 1) (by omega))

end ThreeStack

#print axioms ThreeStack.shortest_of_obstruction
#print axioms ThreeStack.parallel_fixes_flats
#print axioms ThreeStack.shortest_secure_of_preserving
#print axioms ThreeStack.shortest_secure_centroid
#print axioms ThreeStack.shortest_preserving_count
#print axioms ThreeStack.shortest_not_base
#print axioms ThreeStack.two_laws_of_base_tangent
#print axioms ThreeStack.c3_shortest_obstruction
#print axioms ThreeStack.c3_two_laws_of_interior_hive
#print axioms ThreeStack.c3_two_laws_of_interior_base
#print axioms ThreeStack.c3_two_laws_of_interior_edge
#print axioms ThreeStack.c3_line_of_interior_base
#print ThreeStack.ShortestObstruction
#print HiveEhrhart.InteriorSlack
#check @ThreeStack.c3_line_of_interior_base
#check @ThreeStack.c3_two_laws_of_interior_hive
#check @ThreeStack.c3_two_laws_of_interior_base
#check @ThreeStack.c3_two_laws_of_interior_edge
#check @ThreeStack.shortest_secure_of_preserving
#check @ThreeStack.shortest_preserving_count
#check @ThreeStack.c3_shortest_obstruction
