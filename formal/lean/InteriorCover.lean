import InteriorCoset
import InteriorStrict

/-!
For positive multiplicity and any growth exponent d, there is a uniform
linear bound in c at every scale. The exponent in t is d. Neither the
ambient rank nor the boundary weights occur in the bound.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Approx

variable {s t D T : Nat}

theorem split_count (growth : GrowthDegree (signedStretch b) d) (pos : 1 ≤ signedStretch b 1)
    (hd : 2 ≤ D) (maps : ∀ u : Classes b D t, ∃ f : Block u → Fiber n (boundaryHeight b) s,
      ∀ W Z, f W = f Z → W = Z) :
    signedStretch b t ≤ D^d * signedStretch b s := by
  obtain ⟨a, count⟩ := count_classes b D t
  have bound := classes_le pos growth count hd
  let cl (Y : Fiber n (boundaryHeight b) t) : Classes b D t := ⟨residue D Y.val, Y, rfl⟩
  let F (u : Classes b D t) := Classical.choose (maps u)
  have inj (u : Classes b D t) : ∀ W Z, F u W = F u Z → W = Z :=
    Classical.choose_spec (maps u)
  let code (Y : Fiber n (boundaryHeight b) t) := (cl Y, F (cl Y) ⟨Y, rfl⟩)
  refine Nat.le_trans (AllCPositivity.count_le_of_injection code ?_ (count_fiber b t)
    (count_product count (count_fiber b s))) (Nat.mul_le_mul_right _ bound)
  intro Y Z eq
  have same := Prod.mk.inj eq
  have h (u u' : Classes b D t) (W : Block u) (V : Block u') (ident : u = u')
      (equal : F u W = F u' V) : W.val = V.val := by
    subst u'
    exact congrArg Subtype.val (inj u W V equal)
  exact h _ _ ⟨Y, rfl⟩ ⟨Z, rfl⟩ same.1 same.2

/-- Scale comparison, allowing the target to be another small scale s.
    D is a multiple of 2d+1 and Ds ≥ (2d+1)^d t. -/
theorem ratio (pos : 1 ≤ signedStretch b 1) (growth : GrowthDegree (signedStretch b) d)
    (hd : 2 ≤ D) (factor : D = (2*d+1)*T) (large : (2*d+1)^d*t ≤ D*s) :
    signedStretch b t ≤ D^d * signedStretch b s := by
  obtain ⟨X⟩ := LeanCycles.base_hive (count_fiber b 1) pos
  obtain ⟨vs, len, steps, span⟩ := small_basis pos growth X
  apply split_count growth pos hd
  intro u
  have ht : 0 < T := by
    by_cases zero : T = 0
    · rw [zero, Nat.mul_zero] at factor
      omega
    · omega
  obtain ⟨k, hk, upper, v, rim, _, small⟩ :=
    round (M := 2*d+1) (by omega) ht len steps (span t (rep u))
  have scale := Nat.le_trans (Nat.mul_le_mul_right t upper) large
  have strict : d*T*2 < D := by
    rw [factor, Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2]
    omega
  rw [← factor] at small
  obtain ⟨f, inj, _⟩ := coset_map X u (by omega) hk scale rim
    (fun e => Nat.lt_of_le_of_lt (small e) strict)
  exact ⟨f, inj⟩

end Approx

/-- Explicit dilational bound for the actual LR law. Every rank, every
    positive multiplicity and every positive integer scale. -/
theorem linear_cover (pos : 1 ≤ signedStretch b 1)
    (growth : GrowthDegree (signedStretch b) d) {t : Nat} (ht : 1 ≤ t) :
    signedStretch b t ≤ ((2*d+1)^d*t)^d * signedStretch b 1 := by
  by_cases one : t = 1
  · subst t
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)))
  have large := Nat.le_mul_of_pos_left t (Nat.pow_pos (n := d) (show 0 < 2*d+1 by omega))
  apply Approx.ratio (T := (2*d+1)^(d-1)*t) pos growth (by omega) _ (by simp)
  cases d with
  | zero => simp
  | succ d =>
    rw [Nat.pow_succ, Nat.mul_comm ((2*d.succ+1)^d), Nat.mul_assoc, Nat.succ_sub_one]

/-- At the least relatively interior scale the large-scale and degree
    parameters both disappear once an upper growth exponent is supplied. -/
theorem canonical_cover (pos : 1 ≤ signedStretch b 1)
    (growth : GrowthDegree (signedStretch b) d) {r : Nat} (hr : 1 ≤ r)
    (minimal : ∀ t, 1 ≤ t → FlatFixing b t → r ≤ t) :
    signedStretch b r ≤ ((2*d+1)^d*(d+1))^d * signedStretch b 1 :=
  Nat.le_trans (linear_cover pos growth hr)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
      (codegree_le pos growth minimal)) _))

theorem strict_two_cover (pos : 1 ≤ signedStretch b 1)
    (S : Fiber n (boundaryHeight b) 2) (strict : Half.Strict n S.val)
    {r : Nat} (hr : 1 ≤ r) (minimal : ∀ t, 1 ≤ t → FlatFixing b t → r ≤ t) :
    let D := 60 * (signedStretch b 1 - 1) + 6
    signedStretch b r ≤ ((2*D+1)^D*2)^D * signedStretch b 1 := by
  obtain ⟨X⟩ := LeanCycles.base_hive (count_fiber b 1) pos
  have fix : FlatFixing b 2 := GrowthBary.flatFixing_of_relInterior
    (S := S) (fun e dom h => absurd h (Int.ne_of_gt (strict e dom))) X
  exact Nat.le_trans (linear_cover pos (Half.strict_growth (u := 1) S strict pos) hr)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
      (minimal _ (by decide) fix)) _))

end InteriorLR

#print axioms InteriorLR.Approx.ratio
#print axioms InteriorLR.linear_cover
#print axioms InteriorLR.canonical_cover
#print axioms InteriorLR.strict_two_cover
