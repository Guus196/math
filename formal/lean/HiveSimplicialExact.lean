import HiveSimplicialGeometry
import LRIntegration

namespace EhrhartCells.Simplicial

open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR

namespace HiveSimplex

variable {n k d : Nat} {h : Height} (S : HiveSimplex n h k d)

def cone (strict : Fin (k + 1) → Bool) (closed : ∃ i, strict i = false) : Cone k :=
  ⟨S.modulus, S.modulus_pos, (hiveSites n).map (fun p i => (S.vertex i).val p), strict, closed⟩

private theorem cast_sign (b : Bool) (a : Nat) :
    (if b then 0 < (a : Int) else 0 ≤ (a : Int)) ↔ offset b ≤ a := by
  cases b <;> simp [offset] <;> omega

variable {strict : Fin (k + 1) → Bool} {closed : ∃ i, strict i = false}

private theorem integral_grade {t : Nat} (u : (S.cone strict closed).Cell d t) :
    (S.modulus : Int) * t = (d : Int) * sumFin (fun i => (u.val i : Int)) := by
  rw [← sumFin_cast]
  exact_mod_cast u.property.2.2

private theorem integral_blend {t : Nat} (u : (S.cone strict closed).Cell d t) (p : Pt) :
    (S.modulus : Int) ∣ S.blend (fun i => (u.val i : Int)) p := by
  by_cases inside : Interior n p
  · obtain ⟨a, b, sum⟩ := inside
    have board : Inside n p := ⟨by omega, by omega, by omega⟩
    exact u.property.2.1 _ (List.mem_map.mpr ⟨p, mem_hiveSites board, rfl⟩)
  · rw [S.blend_boundary _ _ inside, ← S.integral_grade u]
    exact ⟨(t : Int) * h p, by ac_rfl⟩

private def rounded {t : Nat} (u : (S.cone strict closed).Cell d t) : Height :=
  fun p => S.blend (fun i => (u.val i : Int)) p / (S.modulus : Int)

private theorem round_eq {t : Nat} (u : (S.cone strict closed).Cell d t) (p : Pt) :
    (S.modulus : Int) * S.rounded u p = S.blend (fun i => (u.val i : Int)) p :=
  Int.mul_ediv_cancel_of_dvd (S.integral_blend u p)

private def asFiber {t : Nat} (u : (S.cone strict closed).Cell d t) : Fiber n h t := by
  have pos : 0 < (S.modulus : Int) := by have := S.modulus_pos; omega
  refine ⟨S.rounded u, ?_, ?_⟩
  · intro e dom
    apply Int.nonneg_of_mul_nonneg_right _ pos
    have eq : (S.modulus : Int) * rh (S.rounded u) e =
        rh (S.blend (fun i => (u.val i : Int))) e := by
      simp only [rh, slack, Int.mul_sub, Int.mul_add, S.round_eq]
    rw [eq, S.blend_slack]
    exact sumFin_int_nonneg fun i => Int.mul_nonneg (Int.ofNat_nonneg _) ((S.vertex i).property.1 e dom)
  · intro p outside
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt pos)
    rw [S.round_eq, S.blend_boundary _ _ outside, ← S.integral_grade u, scaled, Int.mul_assoc]

theorem asFiber_coordinates {t : Nat} (u : (S.cone strict closed).Cell d t) :
    S.coordinates t (S.asFiber u).val = fun i => (u.val i : Int) := by
  funext i
  have pos : 0 < (S.modulus : Int) := by have := S.modulus_pos; omega
  have proof := S.inPlane_of_representation (Int.ne_of_gt pos) (S.integral_grade u) (S.round_eq u)
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt pos) (proof.2 i)

private theorem asFiber_member {t : Nat} (u : (S.cone strict closed).Cell d t) :
    S.Contains strict t (S.asFiber u).val := by
  have pos : 0 < (S.modulus : Int) := by have := S.modulus_pos; omega
  refine ⟨(S.inPlane_of_representation (Int.ne_of_gt pos) (S.integral_grade u) (S.round_eq u)).1, ?_⟩
  rw [S.asFiber_coordinates u]
  exact fun i => (cast_sign (strict i) (u.val i)).mpr (u.property.1 i)

def toLatticePoint {t : Nat} (u : (S.cone strict closed).Cell d t) :
    {y : Fiber n h t // S.Contains strict t y.val} :=
  ⟨S.asFiber u, S.asFiber_member u⟩

private theorem toLatticePoint_injective {t : Nat} {u v : (S.cone strict closed).Cell d t}
    (eq : S.toLatticePoint u = S.toLatticePoint v) : u = v := by
  have heights := congrArg (fun z : {y : Fiber n h t // S.Contains strict t y.val} => z.val.val) eq
  have same := congrArg (S.coordinates (t : Int)) heights
  change S.coordinates t (S.asFiber u).val = S.coordinates t (S.asFiber v).val at same
  rw [S.asFiber_coordinates u, S.asFiber_coordinates v] at same
  exact Subtype.ext (funext fun i => Int.ofNat_inj.mp (congrFun same i))

private theorem toLatticePoint_surjective {t : Nat} (y : {y : Fiber n h t // S.Contains strict t y.val}) :
    ∃ u : (S.cone strict closed).Cell d t, S.toLatticePoint u = y := by
  let values := S.coordinates (t : Int) y.val.val
  have nonneg (i) : 0 ≤ values i := by
    have sign := y.property.2 i
    cases flag : strict i <;> simp only [flag, Bool.false_eq_true, if_false, if_true] at sign <;>
      first | exact Int.le_of_lt sign | exact sign
  let w (i) := (values i).toNat
  have cast : (fun i => (w i : Int)) = values := funext fun i => Int.toNat_of_nonneg (nonneg i)
  have lower : (S.cone strict closed).lower w := by
    intro i
    apply (cast_sign (strict i) (w i)).mp
    rw [congrFun cast i]
    exact y.property.2 i
  have grade : S.modulus * t = d * sumFin w := by
    have atGrade := y.property.1.1
    change (S.modulus : Int) * t = (d : Int) * sumFin values at atGrade
    rw [← cast, ← sumFin_cast] at atGrade
    exact_mod_cast atGrade
  have valuesEq (p : Pt) : S.blend (fun i => (w i : Int)) p = (S.modulus : Int) * y.val.val p := by
    rw [cast]
    exact (y.property.1.2 p).symm
  have integral : (S.cone strict closed).integral w := by
    intro row present
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp present
    change (S.modulus : Int) ∣ S.blend (fun i => (w i : Int)) p
    rw [valuesEq]
    exact ⟨_, rfl⟩
  let u : (S.cone strict closed).Cell d t := ⟨w, lower, integral, grade⟩
  refine ⟨u, Subtype.ext (Subtype.ext (funext fun p => ?_))⟩
  have pos : 0 < (S.modulus : Int) := by have := S.modulus_pos; omega
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt pos)
  rw [show (S.toLatticePoint u).val.val p = S.rounded u p from rfl, S.round_eq u]
  exact valuesEq p

def lattice_bijection (t : Nat) :
    Bijection ((S.cone strict closed).Cell d t)
      {y : Fiber n h t // S.Contains strict t y.val} :=
  ⟨S.toLatticePoint, fun {_ _} eq => S.toLatticePoint_injective eq,
    fun y => S.toLatticePoint_surjective y⟩

end HiveSimplex

/-- A finite continuous certificate on the rational hive section. Every
    nonnegative scale is accounted for, with the origin assigned uniquely. -/
structure HalfOpenHiveDecomposition (n : Nat) (h : Height) (k d : Nat) where
  degree_pos : 0 < d
  size : Nat
  simplex : Fin size → HiveSimplex n h k d
  strict : Fin size → Fin (k + 1) → Bool
  hasClosed : ∀ i, ∃ j, strict i j = false
  rational_partition : ∀ x : RationalHeight, RationalHiveFiber n h x →
    ∃ i, (simplex i).RationalMember (strict i) x ∧
      ∀ j, (simplex j).RationalMember (strict j) x → j = i
  origin_partition : ∃ i, (∀ a, strict i a = false) ∧
    ∀ j, (∀ a, strict j a = false) → j = i

namespace HalfOpenHiveDecomposition

variable {n k d : Nat} {h : Height} (T : HalfOpenHiveDecomposition n h k d)

def cone (i : Fin T.size) : Cone k := (T.simplex i).cone (T.strict i) (T.hasClosed i)

private theorem unique_point_cell {t : Nat} (y : Fiber n h t) :
    ∃ i, (T.simplex i).Contains (T.strict i) t y.val ∧
      ∀ j, (T.simplex j).Contains (T.strict j) t y.val → j = i := by
  by_cases ht : 0 < t
  · let x := divideHeight y.val t ht
    have fx : RationalHiveFiber n h x := (rational_fiber_divide_iff ht).mpr y.property
    obtain ⟨i, mem, unique⟩ := T.rational_partition x fx
    exact ⟨i, ((T.simplex i).rationalMember_divide_iff ht).mp mem,
      fun j atJ => unique j (((T.simplex j).rationalMember_divide_iff ht).mpr atJ)⟩
  · have zero : t = 0 := by omega
    subst t
    have val := zero_scale_unique y
    obtain ⟨i, closed, unique⟩ := T.origin_partition
    refine ⟨i, ?_, fun j mem => ?_⟩
    · rw [val]
      exact ((T.simplex i).contains_origin_iff (T.strict i)).mpr closed
    · rw [val] at mem
      exact unique j (((T.simplex j).contains_origin_iff (T.strict j)).mp mem)

def lattice_partition (t : Nat) :
    Bijection (Σ i : Fin T.size, (T.cone i).Cell d t) (Fiber n h t) := by
  let into (p : Σ i : Fin T.size, (T.cone i).Cell d t) : Fiber n h t :=
    ((T.simplex p.1).toLatticePoint (strict := T.strict p.1) p.2).val
  refine ⟨into, ?_, ?_⟩
  · rintro ⟨i, p⟩ ⟨j, q⟩ eq
    let y := into ⟨i, p⟩
    obtain ⟨u, _, unique⟩ := T.unique_point_cell y
    have atI : (T.simplex i).Contains (T.strict i) t y.val :=
      ((T.simplex i).toLatticePoint p).property
    have atJ : (T.simplex j).Contains (T.strict j) t y.val := by
      rw [show y = into ⟨j, q⟩ from eq]
      exact ((T.simplex j).toLatticePoint q).property
    have ij : i = j := (unique i atI).trans (unique j atJ).symm
    subst j
    let bijection := (T.simplex i).lattice_bijection (strict := T.strict i) (closed := T.hasClosed i) t
    have same := bijection.injective (Subtype.ext eq)
    cases same
    rfl
  · intro y
    obtain ⟨i, mem, _⟩ := T.unique_point_cell y
    let bijection := (T.simplex i).lattice_bijection (strict := T.strict i) (closed := T.hasClosed i) t
    obtain ⟨p, eq⟩ := bijection.surjective ⟨y, mem⟩
    exact ⟨⟨i, p⟩, congrArg Subtype.val eq⟩

end HalfOpenHiveDecomposition

/-- Arbitrary relative dimension. Only rational geometric coverage is
    supplied by the certificate. The exact K103 counting law is derived. -/
theorem signed_lr_polynomiality_of_rational_dissection {n k d : Nat}
    {h : Height} {b : PartitionBoundary n} (rim : HasPartitionBoundary h b)
    (certificate : HalfOpenHiveDecomposition n h k d) :
    RationalPolynomialLaw (signedStretch b) :=
  exact_of_eventual certificate.degree_pos certificate.cone certificate.lattice_partition
    (littlewood_richardson_hives rim).hiveCount (signed_lr_eventual b)

end EhrhartCells.Simplicial

#print axioms EhrhartCells.Simplicial.HiveSimplex.lattice_bijection
#print axioms EhrhartCells.Simplicial.HalfOpenHiveDecomposition.lattice_partition
#print axioms EhrhartCells.Simplicial.signed_lr_polynomiality_of_rational_dissection
