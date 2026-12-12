import HiveSimplicialExact

namespace EhrhartCells.Simplicial

open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR

namespace HiveSimplex

variable {n k d : Nat} {h : Height} (S : HiveSimplex n h k d)

theorem inPlane_add_iff {s t : Int} {x y : Height} (right : S.InPlane t y) :
    S.InPlane (s + t) (fun p => x p + y p) ↔ S.InPlane s x := by
  have allCoords : S.coordinates (s + t) (fun p => x p + y p) =
      fun i => S.coordinates s x i + S.coordinates t y i :=
    funext (S.coordinates_add s t x y)
  unfold InPlane
  rw [allCoords, sumFin_int_add]
  simp only [Int.mul_add, S.blend_add]
  rw [← right.1]
  apply and_congr
  · omega
  · apply forall_congr'
    intro p
    rw [← right.2 p]
    omega

end HiveSimplex

private theorem scale_add_nonzero {m x y : Int} (mPos : 0 < m)
    (bound : (y.natAbs : Int) < m) (xNonzero : x ≠ 0) : m * x + y ≠ 0 := by
  intro zero
  have div : m ∣ y := ⟨-x, by rw [Int.mul_neg]; omega⟩
  have absEq := Int.natAbs_of_nonneg (Int.le_of_lt mPos)
  have yZero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div (by omega)
  rw [yZero, Int.add_zero] at zero
  exact xNonzero ((Int.mul_eq_zero.mp zero).resolve_left (Int.ne_of_gt mPos))

private theorem scalar_step {m x y : Int} (bound : (y.natAbs : Int) < m) (nz : y ≠ 0) :
    (if decide (y < 0) then 0 < x else 0 ≤ x) ↔ 0 < m * x + y := by
  have yLe : y ≤ y.natAbs := Int.le_natAbs
  have negYLe : -y ≤ y.natAbs := by simpa using (Int.le_natAbs (a := -y))
  rcases Int.lt_trichotomy x 0 with negative | rfl | positive
  · have prod : m * x ≤ -m := by
      simpa only [Int.mul_neg, Int.mul_one] using
        (Int.mul_le_mul_of_nonneg_left (show x ≤ -1 by omega) (show 0 ≤ m by omega))
    by_cases sign : y < 0 <;> simp [sign, show ¬ 0 < x by omega, show ¬ 0 ≤ x by omega,
      show ¬ 0 < m * x + y by omega]
  · by_cases sign : y < 0 <;> simp [sign, show (0 < y) ↔ ¬ (y < 0) by omega]
  · have prod : m ≤ m * x := by
      simpa only [Int.mul_one] using
        (Int.mul_le_mul_of_nonneg_left (show 1 ≤ x by omega) (show 0 ≤ m by omega))
    by_cases sign : y < 0 <;> simp [sign, positive, Int.le_of_lt positive,
      show 0 < m * x + y by omega]

/-- A closed rational triangulation certificate. The finite span check puts
    every vertex in each cell's homogenized span. Closed cells cover the
    rational section and their relative interiors are pairwise disjoint. -/
structure ClosedHiveDecomposition (n : Nat) (h : Height) (k d : Nat) where
  degree_pos : 0 < d
  size : Nat
  size_pos : 0 < size
  simplex : Fin size → HiveSimplex n h k d
  common_span : ∀ i j a, (simplex i).InPlane d ((simplex j).vertex a).val
  rational_cover : ∀ x : RationalHeight, RationalHiveFiber n h x →
    ∃ i, (simplex i).RationalMember (fun _ => false) x
  interiors_disjoint : ∀ x : RationalHeight, RationalHiveFiber n h x →
    ∀ i j, (simplex i).RationalMember (fun _ => true) x →
      (simplex j).RationalMember (fun _ => true) x → i = j

namespace ClosedHiveDecomposition

variable {n k d : Nat} {h : Height} (T : ClosedHiveDecomposition n h k d)

private def forms : List CoordinateForm :=
  (List.ofFn T.simplex).flatMap (fun S => List.ofFn S.form)

private theorem mem_forms (i : Fin T.size) (j : Fin (k + 1)) :
    (T.simplex i).form j ∈ T.forms :=
  List.mem_flatMap.mpr ⟨T.simplex i, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨j, rfl⟩⟩

private theorem plane_toward {s t : Nat} {y : Fiber n h t} {z : Fiber n h s} {m : Nat}
    (mPos : 0 < m) (right : ∀ i, (T.simplex i).InPlane s z.val) (i : Fin T.size) :
    (T.simplex i).InPlane (m * t + s : Nat) (towardHive y z m).val ↔
      (T.simplex i).InPlane t y.val := by
  change (T.simplex i).InPlane (↑(m * t + s : Nat))
    (combination y.val z.val (m : Int) 1) ↔ _
  rw [show combination y.val z.val (m : Int) 1 = fun p => (m : Int) * y.val p + z.val p by
    funext p; simp [combination]]
  simpa only [Int.natCast_add, Int.natCast_mul] using
    ((T.simplex i).inPlane_add_iff (s := (m : Int) * t) (x := fun p => (m : Int) * y.val p)
      (right i)).trans ((T.simplex i).inPlane_smul_iff (by omega))

private theorem form_toward {s t : Nat} (y : Fiber n h t) (z : Fiber n h s)
    (m : Nat) (L : CoordinateForm) :
    L.value (↑(m * t + s : Nat)) (towardHive y z m).val =
      (m : Int) * L.value t y.val + L.value s z.val := by
  change L.value (↑(m * t + s : Nat)) (combination y.val z.val (m : Int) 1) = _
  rw [show combination y.val z.val (m : Int) 1 = fun p => (m : Int) * y.val p + z.val p by
    funext p; simp [combination]]
  simp only [Int.natCast_add, Int.natCast_mul, CoordinateForm.value_add, CoordinateForm.value_smul]

private theorem avoid_forms (ls : List CoordinateForm) (subset : ∀ L ∈ ls, L ∈ T.forms) :
    ∃ (s : Nat) (z : Fiber n h s), 0 < s ∧
      (∀ i, (T.simplex i).InPlane s z.val) ∧ (∀ L ∈ ls, L.value s z.val ≠ 0) := by
  induction ls with
  | nil =>
    let i : Fin T.size := ⟨0, T.size_pos⟩
    exact ⟨d, (T.simplex i).vertex 0, T.degree_pos, fun j => T.common_span j i 0, by simp⟩
  | cons L rest ih =>
    obtain ⟨s, z, sPos, span, avoids⟩ := ih (fun L mem => subset L (List.mem_cons_of_mem _ mem))
    by_cases current : L.value s z.val = 0
    · obtain ⟨S, member, belongs⟩ := List.mem_flatMap.mp (subset L (by simp))
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp belongs
      let v := (T.simplex i).vertex j
      have vValue : ((T.simplex i).form j).value d v.val = (T.simplex i).modulus := by
        simpa only [v, if_pos rfl] using (T.simplex i).inverse_on_vertices j j
      obtain ⟨m, mPos, big⟩ :=
        exists_uniform_bound rest (fun F => (F.value d v.val).natAbs) 0
      let moved := towardHive z v m
      refine ⟨m * s + d, moved, by have := T.degree_pos; omega,
        fun r => (T.plane_toward mPos (fun q => T.common_span q i j) r).mpr (span r), ?_⟩
      intro F hF
      change F.value (↑(m * s + d : Nat)) (towardHive z v m).val ≠ 0
      rw [form_toward]
      rcases List.mem_cons.mp hF with rfl | tail
      · rw [current, Int.mul_zero, Int.zero_add, vValue]
        have pos := (T.simplex i).modulus_pos
        omega
      · exact scale_add_nonzero (by omega) (by exact_mod_cast big F tail) (avoids F tail)
    · exact ⟨s, z, sPos, span, fun F mem => (List.mem_cons.mp mem).elim
        (fun eq => eq ▸ current) (avoids F)⟩

structure Reference where
  degree : Nat
  positive : 0 < degree
  point : Fiber n h degree
  plane : ∀ i, (T.simplex i).InPlane degree point.val
  generic : ∀ i j, (T.simplex i).coordinates degree point.val j ≠ 0

theorem reference_exists : Nonempty T.Reference := by
  obtain ⟨s, z, positive, plane, generic⟩ := T.avoid_forms T.forms (fun _ mem => mem)
  exact ⟨⟨s, positive, z, plane, fun i j => generic ((T.simplex i).form j) (T.mem_forms i j)⟩⟩

variable (R : T.Reference)

def strict (i : Fin T.size) (j : Fin (k + 1)) : Bool :=
  decide ((T.simplex i).coordinates R.degree R.point.val j < 0)

private theorem some_closed (i : Fin T.size) : ∃ j, T.strict R i j = false := by
  apply Classical.byContradiction
  intro none
  let c := (T.simplex i).coordinates R.degree R.point.val
  have neg (j) : c j < 0 := by
    have := fun h => none ⟨j, h⟩
    simpa [strict, c] using this
  have nonpos : sumFin c ≤ 0 := by
    have negSum (r : Nat) (u : Fin r → Int) (hu : ∀ j, u j ≤ 0) : sumFin u ≤ 0 := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [sumFin_succ]
        exact Int.add_nonpos (hu 0) (ih _ (fun j => hu j.succ))
    exact negSum _ _ (fun j => Int.le_of_lt (neg j))
  have lhs : 0 < ((T.simplex i).modulus : Int) * (R.degree : Int) :=
    Int.mul_pos (by have := (T.simplex i).modulus_pos; omega) (by have := R.positive; omega)
  have rhs : (d : Int) * sumFin c ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos (Int.ofNat_nonneg d) nonpos
  have grade := (R.plane i).1
  change ((T.simplex i).modulus : Int) * (R.degree : Int) = (d : Int) * sumFin c at grade
  omega

private theorem coordinate_toward {t : Nat} (y : Fiber n h t) (m : Nat) (i : Fin T.size)
    (j : Fin (k + 1)) :
    (T.simplex i).coordinates (↑(m * t + R.degree : Nat)) (towardHive y R.point m).val j =
      (m : Int) * (T.simplex i).coordinates t y.val j +
        (T.simplex i).coordinates R.degree R.point.val j :=
  form_toward y R.point m ((T.simplex i).form j)

private theorem strict_after_move {t : Nat} (y : Fiber n h t) {m : Nat} (mPos : 0 < m)
    (i : Fin T.size) (bound : ∀ j, ((T.simplex i).coordinates R.degree R.point.val j).natAbs < m) :
    (T.simplex i).Contains (T.strict R i) t y.val ↔
      (T.simplex i).Contains (fun _ => true) (↑(m * t + R.degree : Nat))
        (towardHive y R.point m).val := by
  unfold HiveSimplex.Contains
  apply and_congr (T.plane_toward mPos R.plane i).symm
  apply forall_congr'
  intro j
  rw [T.coordinate_toward R y m i j]
  simpa only [strict, if_true] using scalar_step (by exact_mod_cast bound j) (R.generic i j)

private theorem point_partition {t : Nat} (y : Fiber n h t) :
    ∃ i, (T.simplex i).Contains (T.strict R i) t y.val ∧
      ∀ j, (T.simplex j).Contains (T.strict R j) t y.val → j = i := by
  obtain ⟨m, mPos, big⟩ :=
    exists_uniform_bound T.forms (fun F => (F.value R.degree R.point.val).natAbs) 0
  let moved := towardHive y R.point m
  have positive : 0 < m * t + R.degree := by have := R.positive; omega
  let x := divideHeight moved.val (m * t + R.degree) positive
  have inHive : RationalHiveFiber n h x := (rational_fiber_divide_iff positive).mpr moved.property
  obtain ⟨i, cover⟩ := T.rational_cover x inHive
  have covered := ((T.simplex i).rationalMember_divide_iff positive).mp cover
  have bound (i : Fin T.size) (j : Fin (k + 1)) :
      ((T.simplex i).coordinates R.degree R.point.val j).natAbs < m :=
    big ((T.simplex i).form j) (T.mem_forms i j)
  have interior : (T.simplex i).Contains (fun _ => true) (↑(m * t + R.degree : Nat)) moved.val := by
    refine ⟨covered.1, fun j => ?_⟩
    have nonneg := covered.2 j
    simp only [Bool.false_eq_true, if_false] at nonneg
    simp only [if_true]
    change 0 ≤ (T.simplex i).coordinates (↑(m * t + R.degree : Nat)) (towardHive y R.point m).val j at nonneg
    change 0 < (T.simplex i).coordinates (↑(m * t + R.degree : Nat)) (towardHive y R.point m).val j
    rw [T.coordinate_toward R y m i j] at nonneg ⊢
    let a := (T.simplex i).coordinates t y.val j
    let b := (T.simplex i).coordinates R.degree R.point.val j
    have bnz : b ≠ 0 := R.generic i j
    have babs := bound i j
    by_cases zero : a = 0
    · change 0 ≤ (m : Int) * a + b at nonneg
      change 0 < (m : Int) * a + b
      rw [zero, Int.mul_zero, Int.zero_add] at nonneg ⊢
      omega
    · have ne := scale_add_nonzero (m := (m : Int)) (x := a) (y := b) (by exact_mod_cast mPos)
        (by exact_mod_cast babs) zero
      change (m : Int) * a + b ≠ 0 at ne
      change 0 ≤ (m : Int) * a + b at nonneg
      change 0 < (m : Int) * a + b
      omega
  refine ⟨i, (T.strict_after_move R y mPos i (bound i)).mpr interior, fun j mem => ?_⟩
  have atJ := (T.strict_after_move R y mPos j (bound j)).mp mem
  exact T.interiors_disjoint x inHive j i
    (((T.simplex j).rationalMember_divide_iff positive).mpr atJ)
    (((T.simplex i).rationalMember_divide_iff positive).mpr interior)

/-- Perturbing toward a feasible point off every facet assigns shared
    faces and the origin to unique half-open cells. -/
def withReference : HalfOpenHiveDecomposition n h k d where
  degree_pos := T.degree_pos
  size := T.size
  simplex := T.simplex
  strict := T.strict R
  hasClosed := T.some_closed R
  rational_partition := by
    intro x hx
    obtain ⟨s, positive, y, rfl⟩ := rational_fiber_clear.mp hx
    obtain ⟨i, mem, unique⟩ := T.point_partition R y
    exact ⟨i, ((T.simplex i).rationalMember_divide_iff positive).mpr mem,
      fun j atJ => unique j (((T.simplex j).rationalMember_divide_iff positive).mp atJ)⟩
  origin_partition := by
    let y : Fiber n h 0 := ⟨fun _ => 0, by intro e _; simp [rh, slack],
      by intro p _; simp [scaled]⟩
    obtain ⟨i, mem, unique⟩ := T.point_partition R y
    exact ⟨i, ((T.simplex i).contains_origin_iff (T.strict R i)).mp mem,
      fun j atJ => unique j (((T.simplex j).contains_origin_iff (T.strict R j)).mpr atJ)⟩

include T in
theorem halfOpen_exists : Nonempty (HalfOpenHiveDecomposition n h k d) := by
  obtain ⟨R⟩ := T.reference_exists
  exact ⟨T.withReference R⟩

end ClosedHiveDecomposition

/-- An exact all-scale LR law from a closed rational triangulation in any
    relative dimension. Both half-open ownership and counting are proved. -/
theorem signed_lr_polynomiality_of_rational_triangulation {n k d : Nat}
    {h : Height} {b : PartitionBoundary n} (rim : HasPartitionBoundary h b)
    (certificate : ClosedHiveDecomposition n h k d) :
    RationalPolynomialLaw (signedStretch b) := by
  obtain ⟨halfOpen⟩ := certificate.halfOpen_exists
  exact signed_lr_polynomiality_of_rational_dissection rim halfOpen

/-- A closed rational triangulation also certifies the degree bound and
    the normalization of the exact law, including the apex. -/
theorem signed_lr_normalized_polynomiality_of_rational_triangulation {n k d : Nat}
    {h : Height} {b : PartitionBoundary n} (rim : HasPartitionBoundary h b)
    (certificate : ClosedHiveDecomposition n h k d) :
    ∃ (D : Int) (cs : List Int), 0 < D ∧ cs.length ≤ k + 1 ∧
      PolynomialGrowth.evaluate cs 0 = D ∧
      ∀ t : Nat, PolynomialGrowth.evaluate cs t = D * (signedStretch b t : Int) := by
  obtain ⟨halfOpen⟩ := certificate.halfOpen_exists
  obtain ⟨D, cs, positive, degree, law⟩ := exact_degree_of_eventual
    halfOpen.degree_pos halfOpen.cone halfOpen.lattice_partition
    (littlewood_richardson_hives rim).hiveCount (signed_lr_eventual b)
  refine ⟨D, cs, positive, degree, ?_, law⟩
  simpa only [signed_lr_stretch_zero rim, Int.natCast_zero, Int.natCast_one, Int.mul_one] using law 0
end EhrhartCells.Simplicial

#print axioms EhrhartCells.Simplicial.ClosedHiveDecomposition.reference_exists
#print axioms EhrhartCells.Simplicial.ClosedHiveDecomposition.halfOpen_exists
#print axioms EhrhartCells.Simplicial.signed_lr_polynomiality_of_rational_triangulation

#print axioms EhrhartCells.Simplicial.signed_lr_normalized_polynomiality_of_rational_triangulation
