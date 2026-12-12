import InteriorCodim
import InteriorReduce

/-!
For any shift preserving the degree, the smaller boundary has a weakly
later codegree. In fact every one of its interior counts is no larger.
Mixed corner shifts have a sharper dichotomy.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Shift
variable {b' : PartitionBoundary n} {s t : Nat} {A : Height}

theorem rerim_injective {h h' : Height} (old : HasPartitionBoundary h b)
    (new : HasPartitionBoundary h' b) {X Y : Fiber n h s}
    (eq : rerim old new X = rerim old new Y) : X = Y := by
  apply Subtype.ext
  funext p
  by_cases inside : Interior n p
  · have dom : Inside n p := by unfold Interior at inside; unfold Inside; omega
    have same := congrArg (fun Z : Fiber n h' s => Z.val p) eq
    dsimp only at same
    rw [rerim_label old new X dom, rerim_label old new Y dom] at same
    omega
  · rw [X.property.2 p inside, Y.property.2 p inside]

theorem lift_injective (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    {X Y : Fiber n (boundaryHeight b') s} (eq : liftHive ok rim X = liftHive ok rim Y) :
    X = Y := by
  apply rerim_injective (boundaryHeight_rim b') rim
  exact (sectionEquiv ok s).injective (Subtype.ext eq)

/-- Test whether a row is constant relative to a fixed witness, allowing
    the test point to lie at an arbitrary other scale. -/
theorem row_fixed (X : Fiber n (boundaryHeight b) s) (Y : Fiber n (boundaryHeight b) t)
    {e : Segment} (fixed : ∀ v, Displacement b v → rh v e = 0) :
    (s : Int)*rh Y.val e = (t : Int)*rh X.val e := by
  have motion : Displacement b (fun p => (s : Int) * Y.val p - (t : Int) * X.val p) := by
    let Z : Fiber n (boundaryHeight b) (s*t) := ⟨(dilate t X).val,
      (dilate t X).property.1, fun p out => by rw [(dilate t X).property.2 p out, Nat.mul_comm]⟩
    exact ⟨s*t, dilate s Y, Z, fun _ => rfl⟩
  have zero := fixed _ motion
  rw [GrowthBary.rh_sub, GrowthBary.rh_smul, GrowthBary.rh_smul] at zero
  omega

theorem lift_interior (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    (sub : ∀ v, Displacement b v → Displacement b' v)
    (hs : 1 ≤ s) {W : Fiber n (boundaryHeight b') s} (inner : RelInterior b' W) :
    RelInterior b (liftHive ok rim W) := by
  intro e dom zero t Y
  have flat : rh W.val e = 0 := by
    rw [lift_rh ok rim W dom] at zero
    have := Int.mul_nonneg (Int.ofNat_nonneg s) (ok e dom)
    have := W.property.1 e dom
    omega
  have eq := row_fixed (liftHive ok rim W) Y (e := e)
    (fun v hv => (sub v hv).flat inner e dom flat)
  rw [zero, Int.mul_zero] at eq
  exact (Int.mul_eq_zero.mp eq).resolve_left (by omega)

/-- Monotonicity of the interior counts under a degree-preserving cut. -/
theorem interior_le (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    (pos' : 1 ≤ signedStretch b' 1) (degree : ExactDegree b d) (degree' : ExactDegree b' d)
    (hs : 1 ≤ s) : interiorCount b' s ≤ interiorCount b s := by
  have same := (equal_degree_iff ok rim pos' degree degree').mp rfl
  let f (W : Inner b' s) : Inner b s :=
    ⟨liftHive ok rim W.val, lift_interior ok rim (fun v => (same v).mp) hs W.property⟩
  apply AllCPositivity.count_le_of_injection f _ (count_inner b' s) (count_inner b s)
  intro X Y eq
  have sameLift : (f X).val = (f Y).val := congrArg (fun z : Inner b s => z.val) eq
  exact Subtype.ext (lift_injective ok rim (X := X.val) (Y := Y.val) sameLift)

theorem codegree_mono (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    (pos' : 1 ≤ signedStretch b' 1) (degree : ExactDegree b d) (degree' : ExactDegree b' d)
    (late : Late b t) (hs : 1 ≤ s) (fix : FlatFixing b' s) : t ≤ s :=
  late s hs ((interior_pos_iff (Nat.le_trans pos' (subcount ok rim 1)) s).mp
    (Nat.le_trans ((interior_pos_iff pos' s).mpr fix) (interior_le ok rim pos' degree degree' hs)))

end Shift

namespace Corner
variable {b' : PartitionBoundary n}

/-- At a corner seen both flat and open at scale one, the unit cut
    loses degree precisely when the maximum normalized slack is one. -/
theorem loss_iff (hn : 2 ≤ n) (rim : HasPartitionBoundary (Shift.rimMinus b pattern) b')
    (X Z : Fiber n (boundaryHeight b) 1) (opened : 1 ≤ rh X.val edge) (flat : rh Z.val edge = 0)
    (degree : ExactDegree b d) (degree' : ExactDegree b' j) :
    j < d ↔ ∀ (s : Nat) (Y : Fiber n (boundaryHeight b) s), rh Y.val edge ≤ (s : Int) := by
  have ok := feasible n
  have pos' : 1 ≤ signedStretch b' 1 :=
    (count_pos_iff (Shift.section_count ok rim 1)).mpr ⟨⟨X, (holds_iff hn X 1).mpr opened⟩⟩
  constructor
  · intro less s Y
    apply Int.le_of_not_gt
    intro large
    have growth := (Shift.degree_iff ok rim Y ((holds_iff hn Y _).mpr (by omega)) j).mpr degree'.1
    exact Nat.not_le_of_lt less (degree.2 _ growth)
  · intro width
    have le : j ≤ d := by
      obtain ⟨C, M, growth⟩ := degree.1
      exact degree'.2 d ⟨C, M, fun t ht => Nat.le_trans (Shift.subcount ok rim t) (growth t ht)⟩
    apply Nat.lt_of_le_of_ne le
    intro eq
    have same := (Shift.equal_degree_iff ok rim pos' degree degree').mp eq.symm
    have difference : Displacement b (fun p => X.val p - Z.val p) := ⟨1, X, Z, fun _ => rfl⟩
    obtain ⟨t, U, V, h⟩ := (same _).mp difference
    have zero (W : Fiber n (boundaryHeight b') t) : rh W.val edge = 0 := by
      have bound := width t (Shift.liftHive ok rim W)
      rw [Shift.lift_rh ok rim W (domain n hn), show rh pattern edge = 1 by decide,
        Int.mul_one] at bound
      have := W.property.1 edge (domain n hn)
      omega
    have measure := congrArg (fun v => rh v edge) (funext h)
    dsimp only at measure
    rw [GrowthBary.rh_sub, GrowthBary.rh_sub, zero U, zero V] at measure
    omega

end Corner
end InteriorLR

#print axioms InteriorLR.Shift.lift_interior
#print axioms InteriorLR.Shift.interior_le
#print axioms InteriorLR.Shift.codegree_mono
#print axioms InteriorLR.Corner.loss_iff
