import HiveTriangulation

namespace EhrhartCells

open HiveLocal HiveRigidity HiveTriangle HiveEhrhart HiveDichotomy

private theorem list_length_le {α : Type} [DecidableEq α] {xs ys : List α}
    (nodup : xs.Nodup) (member : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    have present : x ∈ ys := member x (by simp)
    have keep (y : α) (mem : y ∈ xs) : y ∈ ys.erase x := by
      have ne : y ≠ x := fun eq => fresh (eq ▸ mem)
      exact (List.mem_erase_of_ne ne).mpr (member y (List.mem_cons_of_mem _ mem))
    have shorter := ih tail keep
    have sl := List.length_erase_of_mem present
    have positive := List.length_pos_of_mem present
    simp only [List.length_cons]
    omega

private theorem count_le_of_injection {α β : Type} {a b : Nat} (f : α → β)
    (injective : ∀ ⦃x y⦄, f x = f y → x = y)
    (left : HasCount α a) (right : HasCount β b) : a ≤ b := by
  classical
  obtain ⟨xs, xd, _, xl⟩ := left
  obtain ⟨ys, _, yc, yl⟩ := right
  have nodup : (xs.map f).Nodup := List.pairwise_map.mpr (xd.imp (fun ne eq => ne (injective eq)))
  have le := list_length_le nodup (fun y _ => yc y)
  simpa only [List.length_map, xl, yl] using le

private theorem count_prod {α β : Type} {a b : Nat}
    (left : HasCount α a) (right : HasCount β b) : HasCount (α × β) (a * b) := by
  obtain ⟨xs, xd, xc, xl⟩ := left
  obtain ⟨ys, yd, yc, yl⟩ := right
  let ps := xs.flatMap (fun x => ys.map (Prod.mk x))
  refine ⟨ps, ?_, ?_, ?_⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => List.pairwise_map.mpr (yd.imp (fun ne eq => ne (congrArg Prod.snd eq))), ?_⟩
    apply xd.imp
    intro x x' ne p hp q hq same
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨y', _, rfl⟩ := List.mem_map.mp hq
    exact ne (congrArg Prod.fst same)
  · intro p
    exact List.mem_flatMap.mpr ⟨p.1, xc p.1, List.mem_map.mpr ⟨p.2, yc p.2, rfl⟩⟩
  · simp [ps, List.length_flatMap, List.map_const', xl, yl]

private def dilation {n h t} (x : Fiber n h t) (u : Nat) : Fiber n h (u * t) := by
  refine ⟨scaled u x.val, ?_, ?_⟩
  · intro e dom
    have linear : rh (scaled u x.val) e = (u : Int) * rh x.val e := by
      simp only [rh, slack, scaled, Int.mul_sub, Int.mul_add]
    rw [linear]
    exact Int.mul_nonneg (by omega) (x.property.1 e dom)
  · intro p outside
    rw [scaled, x.property.2 p outside, scaled, scaled, Int.natCast_mul, Int.mul_assoc]

private def crossDilation {n h s} (x : Fiber n h s) (u : Nat) : Fiber n h (s * u) :=
  ⟨scaled u x.val, by simpa only [Nat.mul_comm u s] using (dilation x u).property⟩

private abbrev Cube (m : Nat) := Fin m × Fin m × Fin m

private def remaining {m : Nat} (x : Cube m) : Nat := 3 * m - (x.1 + x.2.1 + x.2.2)

private theorem cube_total {m : Nat} (x : Cube m) :
    (remaining x : Int) + (x.1.val : Int) + x.2.1.val + x.2.2.val = 3 * (m : Int) := by
  have h₁ := x.1.isLt
  have h₂ := x.2.1.isLt
  have h₃ := x.2.2.isLt
  change ((3 * m - (x.1.val + x.2.1.val + x.2.2.val) : Nat) : Int) +
    (x.1.val : Int) + x.2.1.val + x.2.2.val = 3 * (m : Int)
  omega

private def cubePoint {n h s m} (a b c d : Fiber n h s) (x : Cube m) :
    Fiber n h (3 * s * m) := by
  let y (p : Pt) := (remaining x : Int) * a.val p + (x.1.val : Int) * b.val p +
    (x.2.1.val : Int) * c.val p + (x.2.2.val : Int) * d.val p
  refine ⟨y, ?_, ?_⟩
  · intro e dom
    have slack_eq : rh y e = (remaining x : Int) * rh a.val e + (x.1.val : Int) * rh b.val e +
        (x.2.1.val : Int) * rh c.val e + (x.2.2.val : Int) * rh d.val e := by
      simp only [rh, slack, y, Int.mul_add, Int.mul_sub]
      omega
    rw [slack_eq]
    exact Int.add_nonneg
      (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by omega) (a.property.1 e dom))
        (Int.mul_nonneg (by omega) (b.property.1 e dom)))
        (Int.mul_nonneg (by omega) (c.property.1 e dom)))
      (Int.mul_nonneg (by omega) (d.property.1 e dom))
  · intro p outside
    simp only [y, a.property.2 p outside, b.property.2 p outside, c.property.2 p outside,
      d.property.2 p outside, scaled, Int.natCast_mul]
    rw [← Int.add_mul, ← Int.add_mul, ← Int.add_mul, cube_total]
    ac_rfl

private theorem outside_independent {n h s d} (T : HiveTriangleLift n h d)
    (hs : 0 < s) {y : Fiber n h s} (outside : ¬ T.InPlane (s : Int) y.val)
    {i j k : Int}
    (zero : ∀ p,
      i * difference (dilation T.b s).val (dilation T.a s).val p +
      j * difference (dilation T.c s).val (dilation T.a s).val p +
      k * difference (crossDilation y d).val (dilation T.a s).val p = 0) :
    i = 0 ∧ j = 0 ∧ k = 0 := by
  let u := i * (s : Int)
  let v := j * (s : Int)
  have simple (p : Pt) :
      u * difference T.b.val T.a.val p + v * difference T.c.val T.a.val p +
        k * ((d : Int) * y.val p - (s : Int) * T.a.val p) = 0 := by
    have eq := zero p
    simp only [dilation, crossDilation, difference, scaled, ← Int.mul_sub, ← Int.mul_assoc] at eq
    exact eq
  have kz : k = 0 := by
    apply Classical.byContradiction
    intro nz
    apply outside
    let r : Row := (k * (s : Int) + u + v, -u, -v)
    have grade : (d : Int) * HiveTriangleLift.rowTotal r = ((d : Int) * k) * (s : Int) := by
      simp only [HiveTriangleLift.rowTotal, r, Int.mul_add, Int.mul_neg, Int.mul_assoc]
      omega
    have dCast : (d : Int) ≠ 0 := by have := T.degree_pos; omega
    apply T.plane_of_representation (show (d : Int) * k ≠ 0 from fun eq =>
      (Int.mul_eq_zero.mp eq).elim dCast nz) grade
    intro p
    have eq := simple p
    simp only [difference, Int.mul_sub] at eq
    simp only [HiveTriangleLift.sumVertices, vertexSum, r, Int.add_mul, Int.neg_mul, Int.mul_assoc]
    rw [Int.mul_left_comm (d : Int) k]
    omega
  have eq : combination (difference T.b.val T.a.val) (difference T.c.val T.a.val) u v =
      combination (difference T.b.val T.a.val) (difference T.c.val T.a.val) 0 0 := by
    funext p
    simpa [kz, combination] using simple p
  have independent := independent_of_minor (Int.ne_of_gt T.independent) eq
  have sCast : (s : Int) ≠ 0 := by omega
  exact ⟨Int.eq_of_mul_eq_mul_right sCast (by simpa [u] using independent.1),
    Int.eq_of_mul_eq_mul_right sCast (by simpa [v] using independent.2), kz⟩

private theorem cube_injective {n h s d m} (T : HiveTriangleLift n h d)
    (hs : 0 < s) {z : Fiber n h s} (outside : ¬ T.InPlane (s : Int) z.val)
    {x y : Cube m}
    (eq : cubePoint (dilation T.a s) (dilation T.b s) (dilation T.c s) (crossDilation z d) x =
      cubePoint (dilation T.a s) (dilation T.b s) (dilation T.c s) (crossDilation z d) y) :
    x = y := by
  have line (p : Pt) :
      ((x.1.val : Int) - y.1.val) * difference (dilation T.b s).val (dilation T.a s).val p +
      ((x.2.1.val : Int) - y.2.1.val) * difference (dilation T.c s).val (dilation T.a s).val p +
      ((x.2.2.val : Int) - y.2.2.val) *
        difference (crossDilation z d).val (dilation T.a s).val p = 0 := by
    let a := (dilation T.a s).val
    let b := (dilation T.b s).val
    let c := (dilation T.c s).val
    let e := (crossDilation z d).val
    have atP := congrArg (fun w : Fiber n h (3 * (s * d) * m) => w.val p) eq
    have total := congrArg (fun z : Int => z * a p)
      ((cube_total x).trans (cube_total y).symm)
    simp only [Int.add_mul] at total
    change ((x.1.val : Int) - y.1.val) * (b p - a p) +
      ((x.2.1.val : Int) - y.2.1.val) * (c p - a p) +
      ((x.2.2.val : Int) - y.2.2.val) * (e p - a p) = 0
    simp only [Int.mul_sub, Int.sub_mul]
    change (remaining x : Int) * a p + (x.1.val : Int) * b p +
      (x.2.1.val : Int) * c p + (x.2.2.val : Int) * e p =
      (remaining y : Int) * a p + (y.1.val : Int) * b p +
      (y.2.1.val : Int) * c p + (y.2.2.val : Int) * e p at atP
    omega
  obtain ⟨a, b, c⟩ := outside_independent T hs outside line
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private def quadraticBound (P : Quadratic) (g : Nat) : Nat :=
  (P.quadratic * ((g : Int) * g)).natAbs + (P.linear * (g : Int)).natAbs + P.constant.natAbs

private theorem quadratic_bound (P : Quadratic) {g m k : Nat} (hm : 0 < m)
    (eval : P.numerator ((g * m : Nat) : Int) = P.denominator * k) :
    k ≤ quadraticBound P g * (m * m) := by
  let A := P.quadratic * ((g : Int) * g)
  let B := P.linear * (g : Int)
  have expand : P.numerator ((g * m : Nat) : Int) = A * ((m : Int) * m) + B * (m : Int) + P.constant := by
    simp only [Quadratic.numerator, Int.natCast_mul, A, B]
    ac_rfl
  have den := P.positive
  have leCount : (k : Int) ≤ P.denominator * (k : Int) := by
    simpa only [Int.one_mul] using
      (Int.mul_le_mul_of_nonneg_right (show 1 ≤ P.denominator by omega) (show 0 ≤ (k : Int) by omega))
  have square : (m : Int) ≤ (m : Int) * m := by
    simpa only [Int.one_mul] using
      (Int.mul_le_mul_of_nonneg_right (show 1 ≤ (m : Int) by omega) (show 0 ≤ (m : Int) by omega))
  have squarePos : (0 : Int) ≤ (m : Int) * m := by omega
  have maxA := Int.mul_le_mul_of_nonneg_right (Int.le_natAbs (a := A)) squarePos
  have maxB := Int.mul_le_mul_of_nonneg_right (Int.le_natAbs (a := B)) (show (0 : Int) ≤ m by omega)
  have maxB' := Int.mul_le_mul_of_nonneg_left square (show (0 : Int) ≤ B.natAbs by omega)
  have maxC := Int.le_natAbs (a := P.constant)
  have maxC' : (P.constant.natAbs : Int) ≤ (P.constant.natAbs : Int) * ((m : Int) * m) := by
    simpa only [Int.mul_one] using (Int.mul_le_mul_of_nonneg_left
      (show 1 ≤ (m : Int) * m by omega) (show (0 : Int) ≤ P.constant.natAbs by omega))
  have bound : (k : Int) ≤ ((quadraticBound P g * (m * m) : Nat) : Int) := by
    simp only [quadraticBound, ← show A = P.quadratic * ((g : Int) * g) from rfl,
      ← show B = P.linear * (g : Int) from rfl, Int.natCast_add, Int.natCast_mul, Int.add_mul]
    omega
  exact_mod_cast bound

/-- A fourth rational direction forces a cubic grid of lattice points.
    A quadratic counting law therefore puts every positive-scale hive in
    the rational affine plane spanned by the three independent hives. -/
theorem affine_dimension_two_of_polynomial {n h d P}
    (T : HiveTriangleLift n h d) (law : PolynomialCounts n h P)
    (s : Nat) (hs : 0 < s) (y : Fiber n h s) : T.InPlane (s : Int) y.val := by
  apply Classical.byContradiction
  intro outside
  let g := 3 * (s * d)
  let m := quadraticBound P g + 1
  have hm : 0 < m := Nat.zero_lt_succ _
  have gPos : 0 < g := Nat.mul_pos (by decide) (Nat.mul_pos hs T.degree_pos)
  obtain ⟨k, counted, eval⟩ := law.atPositive (g * m) (Nat.mul_pos gPos hm)
  have cubed : HasCount (Cube m) (m * (m * m)) :=
    count_prod (fin_count m) (count_prod (fin_count m) (fin_count m))
  have lowerBound := count_le_of_injection (cubePoint (dilation T.a s) (dilation T.b s)
    (dilation T.c s) (crossDilation y d)) (fun {_ _} => cube_injective T hs outside) cubed counted
  have upperBound := quadratic_bound P hm eval
  have lt : quadraticBound P g * (m * m) < m * (m * m) :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hm hm)
  omega

/-- A two-direction anchor and an eventual quadratic counting bound
    already rule out a fourth independent rational direction. -/
theorem affine_dimension_two_of_eventual_quadratic_bound {n h d} {f : Nat → Nat}
    (T : HiveTriangleLift n h d) (counts : ∀ t, HasCount (Fiber n h t) (f t))
    (growth : HiveDichotomy.LR.GrowthAtMostTwo f)
    (s : Nat) (hs : 0 < s) (y : Fiber n h s) : T.InPlane (s : Int) y.val := by
  apply Classical.byContradiction
  intro outside
  obtain ⟨C, N, bound⟩ := growth
  let g := 3 * (s * d)
  let m := C * g * g + N + 1
  have hm : 0 < m := by omega
  have hg : 0 < g := Nat.mul_pos (by decide) (Nat.mul_pos hs T.degree_pos)
  have hN : N ≤ g * m := by
    have := Nat.le_mul_of_pos_left m hg
    omega
  have cubed : HasCount (Cube m) (m * (m * m)) :=
    count_prod (fin_count m) (count_prod (fin_count m) (fin_count m))
  have lowerBound := count_le_of_injection (cubePoint (dilation T.a s) (dilation T.b s)
    (dilation T.c s) (crossDilation y d)) (fun {_ _} => cube_injective T hs outside)
    cubed (counts (g * m))
  have upperBound := bound (g * m) hN
  have expand : C * (g * m) * (g * m) = (C * g * g) * (m * m) := by ac_rfl
  rw [expand] at upperBound
  have lt : (C * g * g) * (m * m) < m * (m * m) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos hm hm)
  omega

theorem orient_base {n h} (v : ThreeBaseHives n h) (minor : ThreePointMinor v) :
    ∃ T : HiveTriangleLift n h 1, T.a = v.a ∧ T.b = v.b ∧ T.c = v.c := by
  obtain ⟨p, q, nz⟩ := minor
  by_cases pos : 0 < determinant (difference v.b.val v.a.val) (difference v.c.val v.a.val) p q
  · exact ⟨⟨by decide, v.a, v.b, v.c, p, q, pos⟩, rfl, rfl, rfl⟩
  · refine ⟨⟨by decide, v.a, v.b, v.c, q, p, ?_⟩, rfl, rfl, rfl⟩
    simp only [determinant] at nz pos ⊢
    omega

end EhrhartCells

#print axioms EhrhartCells.affine_dimension_two_of_polynomial
#print axioms EhrhartCells.affine_dimension_two_of_eventual_quadratic_bound
#print axioms EhrhartCells.orient_base

