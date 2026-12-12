import InteriorRound
import InteriorRadix

/-!
For each attained residue class one coefficient approximation provides
a common affine rescaling into a smaller fibre. The map is injective on
that whole class and preserves every flat shared with the base point.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Approx

variable {s t D : Nat}

def liftDiff (D : Nat) (W Y : Height) : Height :=
  fun p => W p / (D : Int) - Y p / (D : Int)

theorem restore {W Y : Height} (same : residue D W = residue D Y) (p : Pt) :
    (D : Int) * liftDiff D W Y p = W p - Y p := by
  have eq : W p % (D : Int) = Y p % (D : Int) := congrFun same p
  have := Int.ediv_add_emod (W p) (D : Int)
  have := Int.ediv_add_emod (Y p) (D : Int)
  rw [liftDiff, Int.mul_sub]
  omega

theorem integral_slack {D k m y x z f : Int}
    (hd : 0 < D) (hk : 0 ≤ k) (hm : 0 ≤ m) (hy : 0 ≤ y) (hx : 0 ≤ x)
    (small : -D < f ∧ f < D) (eq : f = k*y + m*x - D*z) :
    0 ≤ z ∧ (x = 0 → y = 0 → z = 0) := by
  have h1 := Int.mul_nonneg hk hy
  have h2 := Int.mul_nonneg hm hx
  have pos : 0 ≤ z := by
    apply Int.le_of_mul_le_mul_left _ hd
    by_cases h : D*z < 0
    · have neg : z ≤ -1 := by
        by_cases zz : 0 ≤ z
        · have := Int.mul_nonneg (Int.le_of_lt hd) zz
          omega
        · omega
      have low := Int.mul_le_mul_of_nonneg_left neg (Int.le_of_lt hd)
      rw [Int.mul_neg, Int.mul_one] at low
      omega
    · rw [Int.mul_zero]; omega
  refine ⟨pos, fun ex ey => ?_⟩
  rw [ex, ey, Int.mul_zero, Int.mul_zero] at eq
  by_cases ez : z = 0
  · exact ez
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (Int.le_of_lt hd)
  rw [Int.mul_one] at this
  omega

def cosetHeight (s D k : Nat) (X Y v W : Height) : Height :=
  fun p => (s : Int) * X p + v p + (k : Int) * liftDiff D W Y p

theorem coset_eq {W Y : Height} (X v : Height) (s k t : Nat)
    (same : residue D W = residue D Y) :
    err k D (fun p => Y p - (t : Int)*X p) v = fun p =>
      (k : Int)*W p + ((D : Int)*s - (k : Int)*t)*X p -
        (D : Int) * cosetHeight s D k X Y v W p := by
  funext p
  dsimp only [err, cosetHeight]
  rw [Int.mul_sub, Int.sub_mul, Int.mul_add (D : Int), Int.mul_add (D : Int),
    Int.mul_left_comm (D : Int) (k : Int), restore same, Int.mul_sub]
  simp only [Int.mul_assoc]
  omega

abbrev Block (u : Classes b D t) :=
  {W : Fiber n (boundaryHeight b) t // residue D W.val = u.val}

/-- Every such block maps to scale s via a single affine map of slope
    k/D, respecting any wall containing both the hive and the anchor X. -/
theorem coset_map (X : Fiber n (boundaryHeight b) 1) (u : Classes b D t)
    (hd : 0 < D) (hk : 0 < k) (scale : k*t ≤ D*s)
    {v : Height} (rim : ∀ p, ¬ Interior n p → v p = 0)
    (small : ∀ e, (rh (err k D (fun p => (rep u).val p - (t : Int)*X.val p) v) e).natAbs < D) :
    ∃ f : Block u → Fiber n (boundaryHeight b) s,
      (∀ W Z, f W = f Z → W = Z) ∧
      (∀ W Z p, (D : Int) * ((f W).val p - (f Z).val p) =
        (k : Int) * (W.val.val p - Z.val.val p)) ∧
      ∀ W e, DomainRhombus (Inside n) e → rh X.val e = 0 → rh W.val.val e = 0 →
        rh (f W).val e = 0 := by
  let E := err k D (fun p => (rep u).val p - (t : Int)*X.val p) v
  let g (W : Block u) := cosetHeight s D k X.val (rep u).val v W.val.val
  have eq (W : Block u) : E = fun p =>
      (k : Int) * W.val.val p + ((D : Int)*s - (k : Int)*t)*X.val p - (D : Int) * g W p :=
    coset_eq _ _ _ _ _ (W.property.trans (rep_residue u).symm)
  have checked (W : Block u) (e : Segment) (dom : DomainRhombus (Inside n) e) :
      0 ≤ rh (g W) e ∧ (rh X.val e = 0 → rh W.val.val e = 0 → rh (g W) e = 0) := by
    have low : (k : Int)*t ≤ (D : Int)*s := by
      rw [← Int.natCast_mul, ← Int.natCast_mul]
      omega
    have close : (rh E e).natAbs < D := small e
    apply integral_slack (D := (D : Int)) (f := rh E e)
      (k := (k : Int)) (m := (D : Int)*s - (k : Int)*t)
      (by omega) (by omega) (by omega) (W.val.property.1 e dom) (X.property.1 e dom) (by omega)
    rw [eq W, GrowthBary.rh_sub, GrowthBary.rh_add, GrowthBary.rh_smul, GrowthBary.rh_smul,
      GrowthBary.rh_smul]
  let f (W : Block u) : Fiber n (boundaryHeight b) s := ⟨g W, fun e dom => (checked W e dom).1,
    fun p out => by
      dsimp only [g, cosetHeight, liftDiff]
      rw [W.val.property.2 p out, (rep u).property.2 p out, X.property.2 p out, rim p out]
      simp only [scaled, Int.natCast_one, Int.one_mul, Int.sub_self, Int.mul_zero, Int.add_zero]⟩
  have linear (W Z : Block u) (p : Pt) :
      (D : Int) * ((f W).val p - (f Z).val p) = (k : Int)*(W.val.val p - Z.val.val p) := by
    change (D : Int) * (g W p - g Z p) = _
    have a := congrFun (eq W) p
    have c := congrFun (eq Z) p
    rw [Int.mul_sub, Int.mul_sub]
    omega
  refine ⟨f, fun W Z same => ?_, linear, fun W e dom => (checked W e dom).2⟩
  apply Subtype.ext
  apply Subtype.ext
  funext p
  have h := linear W Z p
  rw [same, Int.sub_self, Int.mul_zero, Int.mul_sub] at h
  exact Int.eq_of_mul_eq_mul_left (by omega : (k : Int) ≠ 0) (by omega)

end Approx
end InteriorLR

#print axioms InteriorLR.Approx.coset_map
