import HiveReference

namespace EhrhartCells

open HiveLocal HiveRigidity HiveTriangle HiveEhrhart

private def horizontal (y : Height) (i j : Nat) : Int :=
  y ((i : Int) + 1, (j : Int)) - y ((i : Int), (j : Int))

private theorem horizontal_interlaces {n : Nat} {y : Height} (feasible : Feasible n y)
    {i j : Nat} (board : i + j + 2 ≤ n) :
    horizontal y (i + 1) j ≤ horizontal y i (j + 1) ∧
      horizontal y i (j + 1) ≤ horizontal y i j := by
  let up : Segment := ⟨((i : Int), (j : Int)), .diag⟩
  let down : Segment := ⟨((i : Int) + 1, (j : Int)), .north⟩
  have upDom : DomainRhombus (Inside n) up := by
    simp only [up, DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor]
    omega
  have downDom : DomainRhombus (Inside n) down := by
    simp only [down, DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor]
    omega
  have us := feasible up upDom
  have ds := feasible down downDom
  simp only [up, down, rh, slack, Segment.src, Segment.dst, Segment.tips, neighbor] at us ds
  rw [show (i : Int) + 1 - 1 = i by omega] at ds
  simp only [horizontal, Int.natCast_succ]
  exact ⟨by omega, by omega⟩

private theorem abs_le_of_between {z : Int} {m : Nat} (lo : -(m : Int) ≤ z)
    (hi : z ≤ (m : Int)) : z.natAbs ≤ m := by
  obtain h | h := Int.natAbs_eq z
  · omega
  · omega

/-- K73's horizontal interlacing gives a uniform bound at every scale,
    controlled by the absolute bottom differences and left rim labels. -/
theorem hive_board_bound (n : Nat) (h : Height) :
    ∃ B : Nat, ∀ (t : Nat) (y : Fiber n h t) (p : Pt),
      Inside n p → (y.val p).natAbs ≤ t * B := by
  obtain ⟨M, _, range⟩ := exists_uniform_bound (List.range (n + 1))
    (fun i => (horizontal h i 0).natAbs + (h (0, (i : Int))).natAbs) 0
  refine ⟨(n + 1) * M, ?_⟩
  intro t y p board
  let b := (t * M : Nat)
  have interval (z : Int) (bound : z.natAbs ≤ M) :
      -(b : Int) ≤ (t : Int) * z ∧ (t : Int) * z ≤ (b : Int) := by
    have low : -(M : Int) ≤ z := by
      have := Int.le_natAbs (a := -z)
      rw [Int.natAbs_neg] at this
      omega
    have high : z ≤ (M : Int) := by have := Int.le_natAbs (a := z); omega
    have nonneg : 0 ≤ (t : Int) := by omega
    have lo := Int.mul_le_mul_of_nonneg_left low nonneg
    have hi := Int.mul_le_mul_of_nonneg_left high nonneg
    simpa only [b, Int.natCast_mul, Int.mul_neg] using And.intro lo hi
  have hdiff (j i : Nat) (inBoard : i + j + 1 ≤ n) :
      -(b : Int) ≤ horizontal y.val i j ∧ horizontal y.val i j ≤ (b : Int) := by
    induction j generalizing i with
    | zero =>
      have mem : i ∈ List.range (n + 1) := List.mem_range.mpr (by omega)
      have bound := range i mem
      have d' : horizontal y.val i 0 = (t : Int) * horizontal h i 0 := by
        simp only [horizontal, Int.natCast_zero,
          y.property.2 (((i : Int) + 1), 0) (by simp [Interior]),
          y.property.2 ((i : Int), 0) (by simp [Interior]), scaled, Int.mul_sub]
      rw [d']
      exact interval _ (by omega)
    | succ j ih =>
      have one := horizontal_interlaces y.property.1 (show i + j + 2 ≤ n by omega)
      exact ⟨Int.le_trans (ih (i + 1) (by omega)).1 one.1,
        Int.le_trans one.2 (ih i (by omega)).2⟩
  have rowBound (i j : Nat) (onBoard : i + j ≤ n) :
      -((i : Int) * b) ≤ y.val ((i : Int), (j : Int)) - y.val (0, (j : Int)) ∧
      y.val ((i : Int), (j : Int)) - y.val (0, (j : Int)) ≤ (i : Int) * b := by
    induction i with
    | zero => simp
    | succ i ih =>
      have prev := ih (by omega)
      have slope := hdiff j i (by omega)
      simp only [horizontal] at slope
      simp only [Int.natCast_succ, Int.add_mul, Int.one_mul]
      exact ⟨by omega, by omega⟩
  obtain ⟨x, z⟩ := p
  have xpos := board.1
  have zpos := board.2.1
  have xEq : (x.toNat : Int) = x := Int.toNat_of_nonneg xpos
  have zEq : (z.toNat : Int) = z := Int.toNat_of_nonneg zpos
  have grid : x.toNat + z.toNat ≤ n := by
    have := board.2.2
    change x + z ≤ (n : Int) at this
    omega
  have left := range z.toNat (List.mem_range.mpr (by omega))
  have side := interval (h (0, (z.toNat : Int))) (by omega)
  rw [zEq] at side
  have atLeft : y.val (0, z) = (t : Int) * h (0, z) :=
    y.property.2 (0, z) (by simp [Interior])
  rw [← atLeft] at side
  have row := rowBound x.toNat z.toNat grid
  rw [xEq, zEq] at row
  have horizon : x * (b : Int) ≤ (n : Int) * b :=
    Int.mul_le_mul_of_nonneg_right (by have := board.2.2; change x + z ≤ (n : Int) at this; omega)
      (by omega)
  have bound : ((t * ((n + 1) * M) : Nat) : Int) = (n : Int) * b + (b : Int) := by
    simp only [b, Int.natCast_mul, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.mul_add]
    rw [Int.mul_left_comm (t : Int) (n : Int)]
  apply abs_le_of_between
  · rw [bound]
    omega
  · rw [bound]
    omega

namespace HiveTriangleLift

variable {n : Nat} {h : Height} (T : HiveTriangleLift n h 1)

def parameterHeight (q : Nat) (u v : Int) : Height :=
  vertexSum T.a.val T.b.val T.c.val ((q : Int) - u - v) u v

theorem parameterHeight_affine (q : Nat) (u v : Int) (p : Pt) :
    T.parameterHeight q u v p = (q : Int) * T.a.val p +
      u * difference T.b.val T.a.val p + v * difference T.c.val T.a.val p := by
  simp only [parameterHeight, vertexSum, difference, Int.mul_sub, Int.sub_mul]
  omega

private theorem parameter_rim (q : Nat) (u v : Int) (p : Pt) (outside : ¬ Interior n p) :
    T.parameterHeight q u v p = scaled q h p := by
  simp only [parameterHeight, vertexSum, T.a.property.2 p outside, T.b.property.2 p outside,
    T.c.property.2 p outside, scaled, Int.natCast_one, Int.one_mul, Int.sub_mul]
  omega

private def halfPlane (e : Segment) : Row :=
  (rh T.a.val e, rh T.b.val e - rh T.a.val e, rh T.c.val e - rh T.a.val e)

private def insideDecidable (n : Nat) (p : Pt) : Decidable (Inside n p) :=
  inferInstanceAs (Decidable (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ (n : Int)))

private def rhombusDecidable (n : Nat) (e : Segment) : Decidable (DomainRhombus (Inside n) e) := by
  letI (p : Pt) : Decidable (Inside n p) := insideDecidable n p
  exact inferInstanceAs (Decidable
    (Inside n e.src ∧ Inside n e.dst ∧ Inside n e.tips.1 ∧ Inside n e.tips.2))

def halfPlanes : List Row :=
  (boardSegments n).filterMap (fun e => @ite (Option Row) (DomainRhombus (Inside n) e)
    (rhombusDecidable n e) (some (T.halfPlane e)) none)

def HalfPlaneSystem (rows : List Row) (q : Nat) (u v : Int) : Prop :=
  ∀ r ∈ rows, 0 ≤ (q : Int) * r.1 + u * r.2.1 + v * r.2.2

abbrev SatisfiesHalfPlanes (q : Nat) (u v : Int) : Prop := HalfPlaneSystem T.halfPlanes q u v

private theorem parameter_slack (q : Nat) (u v : Int) (e : Segment) :
    rh (T.parameterHeight q u v) e =
      (q : Int) * (T.halfPlane e).1 + u * (T.halfPlane e).2.1 + v * (T.halfPlane e).2.2 := by
  simp only [parameterHeight, vertexSum, halfPlane, rh, slack, Int.mul_add, Int.mul_sub, Int.sub_mul]
  omega

theorem satisfies_iff (q : Nat) (u v : Int) :
    T.SatisfiesHalfPlanes q u v ↔ Feasible n (T.parameterHeight q u v) := by
  classical
  constructor
  · intro satisfied e dom
    rw [T.parameter_slack]
    apply satisfied
    apply List.mem_filterMap.mpr
    exact ⟨e, mem_boardSegments dom, by simp [dom]⟩
  · intro feasible r mem
    obtain ⟨e, _, image⟩ := List.mem_filterMap.mp mem
    by_cases dom : DomainRhombus (Inside n) e
    · simp [dom] at image
      rw [← image, ← T.parameter_slack]
      exact feasible e dom
    · simp [dom] at image

def parameterHive {q : Nat} {u v : Int} (ok : T.SatisfiesHalfPlanes q u v) : Fiber n h q :=
  ⟨T.parameterHeight q u v, (T.satisfies_iff q u v).mp ok, fun p => T.parameter_rim q u v p⟩

theorem contains_unit_triangle (q : Nat) (u v : Int)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (total : u + v ≤ (q : Int)) :
    T.SatisfiesHalfPlanes q u v := by
  have combination : RationalCombination q T.a.val T.b.val T.c.val (T.parameterHeight q u v) := by
    refine ⟨1, (q : Int) - u - v, u, v, by decide, by omega, hu, hv, by omega, ?_⟩
    funext p
    exact Int.one_mul _
  exact (T.satisfies_iff q u v).mpr (rational_combination_mem T.a T.b T.c combination).1

theorem parameter_of_hive_in_plane {t : Nat} (y : Fiber n h t)
    (plane : T.InPlane (t : Int) y.val) :
    ∃ (u v : Int), T.SatisfiesHalfPlanes (T.modulus * t) u v ∧
      T.parameterHeight (T.modulus * t) u v = scaled T.modulus y.val := by
  let r := T.coordinates (t : Int) y.val
  have rsum : ((T.modulus * t : Nat) : Int) = rowTotal r := by
    simp only [Int.natCast_mul, modulus_cast, Int.natCast_one, Int.one_mul, r, coordinates_total]
  have eq : T.parameterHeight (T.modulus * t) r.2.1 r.2.2 = scaled T.modulus y.val := by
    funext p
    rw [scaled, plane p]
    simp only [parameterHeight, sumVertices, vertexSum, rsum, rowTotal]
    have key : r.1 + r.2.1 + r.2.2 - r.2.1 - r.2.2 = r.1 := by omega
    rw [key]
  refine ⟨r.2.1, r.2.2, (T.satisfies_iff _ _ _).mpr ?_, eq⟩
  rw [eq]
  intro e dom
  have slack_eq : rh (scaled T.modulus y.val) e = (T.modulus : Int) * rh y.val e := by
    simp only [rh, slack, scaled, Int.mul_sub, Int.mul_add]
  rw [slack_eq]
  exact Int.mul_nonneg (by omega) (y.property.1 e dom)

theorem parameter_of_hive {P : Quadratic} (law : PolynomialCounts n h P)
    {t : Nat} (positive : 0 < t) (y : Fiber n h t) :
    ∃ (u v : Int), T.SatisfiesHalfPlanes (T.modulus * t) u v ∧
      T.parameterHeight (T.modulus * t) u v = scaled T.modulus y.val :=
  T.parameter_of_hive_in_plane y (affine_dimension_two_of_polynomial T law t positive y)

theorem rational_fiber_as_halfplanes {P : Quadratic} (law : PolynomialCounts n h P)
    (x : RationalHeight) :
    RationalHiveFiber n h x ↔ ∃ (q : Nat) (positive : 0 < q) (u v : Int),
      T.SatisfiesHalfPlanes q u v ∧ x = divideHeight (T.parameterHeight q u v) q positive := by
  constructor
  · intro hx
    obtain ⟨s, positive, y, rfl⟩ := rational_fiber_clear.mp hx
    let q := T.modulus * s
    have hq : 0 < q := Nat.mul_pos T.modulus_pos positive
    obtain ⟨u, v, mem, eq⟩ := T.parameter_of_hive law positive y
    refine ⟨q, hq, u, v, mem, ?_⟩
    funext p
    apply fraction_eq_iff.mpr
    change (q : Int) * y.val p = (s : Int) * T.parameterHeight q u v p
    rw [eq]
    simp only [q, Int.natCast_mul, scaled]
    ac_rfl
  · rintro ⟨q, positive, u, v, ok, rfl⟩
    exact (rational_fiber_divide_iff positive).mpr (T.parameterHive ok).property

private theorem projection_inside : Inside n T.p ∧ Inside n T.q := by
  have inside_of_edge (p : Pt) (outside : ¬ Interior n p) :
      difference T.b.val T.a.val p = 0 ∧ difference T.c.val T.a.val p = 0 := by
    simp [difference, T.a.property.2 p outside, T.b.property.2 p outside, T.c.property.2 p outside]
  have pInt : Interior n T.p := by
    apply Classical.byContradiction
    intro outside
    have zeros := inside_of_edge T.p outside
    have d := T.delta_pos
    simp only [delta, determinant, zeros.1, zeros.2, Int.zero_mul, Int.mul_zero, Int.sub_zero] at d
    omega
  have qInt : Interior n T.q := by
    apply Classical.byContradiction
    intro outside
    have zeros := inside_of_edge T.q outside
    have d := T.delta_pos
    simp only [delta, determinant, zeros.1, zeros.2, Int.zero_mul, Int.mul_zero, Int.sub_zero] at d
    omega
  exact ⟨⟨by have := pInt.1; omega, by have := pInt.2.1; omega,
    by have := pInt.2.2; omega⟩,
    ⟨by have := qInt.1; omega, by have := qInt.2.1; omega,
      by have := qInt.2.2; omega⟩⟩

/-- The two projected labels of the rational polytope lie in a fixed
    box after normalization. The same nonzero minor makes this projection
    injective on the affine plane. -/
theorem bounded_in_projection :
    ∃ B : Nat, ∀ (q : Nat) (u v : Int), T.SatisfiesHalfPlanes q u v →
      (T.parameterHeight q u v T.p).natAbs ≤ q * B ∧
        (T.parameterHeight q u v T.q).natAbs ≤ q * B := by
  obtain ⟨B, bound⟩ := hive_board_bound n h
  exact ⟨B, fun q _ _ ok => ⟨bound q (T.parameterHive ok) T.p T.projection_inside.1,
    bound q (T.parameterHive ok) T.q T.projection_inside.2⟩⟩

private theorem det_abs_bound (x z : Height) (p q : Pt) {d a b : Nat}
    (xp : (x p).natAbs ≤ d * a) (xq : (x q).natAbs ≤ d * b) :
    (determinant x z p q).natAbs ≤ d * (a * (z q).natAbs + b * (z p).natAbs) := by
  have h := Int.natAbs_sub_le (x p * z q) (x q * z p)
  simp only [Int.natAbs_mul] at h
  apply Nat.le_trans h
  simp only [Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ xp) (Nat.mul_le_mul_right _ xq)

theorem parameter_region_bounded :
    ∃ B : Nat, ∀ (q : Nat) (u v : Int), T.SatisfiesHalfPlanes q u v →
      u.natAbs ≤ q * B ∧ v.natAbs ≤ q * B := by
  obtain ⟨B, bound⟩ := T.bounded_in_projection
  let U := difference T.b.val T.a.val
  let W := difference T.c.val T.a.val
  let Bp := B + (T.a.val T.p).natAbs
  let Bq := B + (T.a.val T.q).natAbs
  let b₁ := Bp * (W T.q).natAbs + Bq * (W T.p).natAbs
  let b₂ := Bp * (U T.q).natAbs + Bq * (U T.p).natAbs
  refine ⟨b₁ + b₂, ?_⟩
  intro q u v ok
  let x : Height := difference (T.parameterHeight q u v) (scaled q T.a.val)
  have xEq : x = combination U W u v := by
    funext p
    simp only [x, difference, scaled, T.parameterHeight_affine, U, W, combination]
    omega
  have absShift (p : Pt) (hp : (T.parameterHeight q u v p).natAbs ≤ q * B) :
      (x p).natAbs ≤ q * (B + (T.a.val p).natAbs) := by
    have tri := Int.natAbs_sub_le (T.parameterHeight q u v p) ((q : Int) * T.a.val p)
    simp only [Int.natAbs_mul, Int.natAbs_ofNat] at tri
    rw [Nat.mul_add]
    exact Nat.le_trans tri (Nat.add_le_add_right hp _)
  obtain ⟨bp, bq⟩ := bound q u v ok
  have left := det_abs_bound x W T.p T.q (absShift T.p bp) (absShift T.q bq)
  have right := det_abs_bound x U T.p T.q (absShift T.p bp) (absShift T.q bq)
  have anti : determinant x U T.p T.q = -determinant U x T.p T.q := by
    simp only [determinant]
    rw [Int.mul_comm (x T.p) (U T.q), Int.mul_comm (x T.q) (U T.p)]
    omega
  rw [anti, Int.natAbs_neg, xEq, combination_minor_right] at right
  rw [xEq, combination_minor_left] at left
  have deltaAbs : 0 < (determinant U W T.p T.q).natAbs :=
    Int.natAbs_pos.mpr (Int.ne_of_gt T.delta_pos)
  simp only [Int.natAbs_mul] at left right
  exact ⟨Nat.le_trans (Nat.le_mul_of_pos_right _ deltaAbs) (Nat.le_trans left
      (Nat.mul_le_mul_left q (Nat.le_add_right ..))),
    Nat.le_trans (Nat.le_mul_of_pos_right _ deltaAbs) (Nat.le_trans right
      (Nat.mul_le_mul_left q (Nat.le_add_left ..)))⟩

end HiveTriangleLift

end EhrhartCells

#print axioms EhrhartCells.hive_board_bound
#print axioms EhrhartCells.HiveTriangleLift.satisfies_iff
#print axioms EhrhartCells.HiveTriangleLift.rational_fiber_as_halfplanes
#print axioms EhrhartCells.HiveTriangleLift.bounded_in_projection
#print axioms EhrhartCells.HiveTriangleLift.contains_unit_triangle
#print axioms EhrhartCells.HiveTriangleLift.parameter_of_hive
#print axioms EhrhartCells.HiveTriangleLift.parameter_of_hive_in_plane
#print axioms EhrhartCells.HiveTriangleLift.parameter_region_bounded

