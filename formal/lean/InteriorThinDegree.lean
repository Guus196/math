import InteriorThin
import InteriorThree

/-! A single thin witness at d−2 implies d < 2c in arbitrary rank.
    Late codegree and control of the number of interior points follow
    from that same witness. No external numerator sign bound is used. -/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}


theorem diff_first (g : Nat → Int) : ∀ (k t : Nat),
    (∀ s, t+1 < s → s < t+(k+2) → g s = 0) →
    diffIter (k+2) g t = g (t+(k+2)) + (-1 : Int)^(k+1) *
      (((k+2 : Nat) : Int)*g (t+1) - g t)
  | 0, t, _ => by
    rw [diff_succ, diff_succ, diff_succ]
    change g (t+1+1) - g (t+1) - (g (t+1) - g t) =
      g (t+2) + (-1) * (2*g (t+1) - g t)
    rw [show t+1+1 = t+2 by omega]
    omega
  | k+1, t, gap => by
    rw [diff_succ, diff_edges g (k+1) (t+1) (fun s a b => gap s a (by omega)),
      diff_first g k t (fun s a b => gap s a (by omega)), gap (t+(k+2)) (by omega) (by omega),
      show t+1+(k+1+1) = t+(k+1+2) by omega,
      show ((k+1+2 : Nat) : Int) = ((k+2 : Nat) : Int)+1 by omega,
      Int.pow_succ _ (k+1), Int.mul_neg, Int.mul_one,
      Int.add_mul, Int.one_mul, Int.neg_mul, Int.neg_mul,
      Int.mul_sub, Int.mul_sub, Int.mul_add]
    omega

/-- Two possibly nonzero negative samples before the run of roots. -/
theorem short_volume (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b (k+3))
    (late : Late b (k+1)) :
    volume b (k+3) = (signedStretch b 1 : Int) - ((k+3 : Nat) : Int) +
      (interiorCount b (k+2) : Int) - ((k+3 : Nat) : Int) * (interiorCount b (k+1) : Int) := by
  let g := offset b (k+3) (-((k+2 : Nat) : Int))
  have gap (s : Nat) (lo : 1 < s) (hi : s < k+2) : g s = 0 := by
    let j := k+2-s
    have hj : 0 < j := by dsimp [j]; omega
    dsimp only [g, offset]
    rw [show (s : Int) + -((k+2 : Nat) : Int) = -(j : Int) by dsimp [j]; omega,
      extension_neg b (k+3) hj, late.empty pos hj (by dsimp [j]; omega),
      Int.natCast_zero, Int.mul_zero]
  have first : g 0 = (-1 : Int)^(k+3) * (interiorCount b (k+2) : Int) := by
    dsimp only [g, offset]
    rw [Int.natCast_zero, Int.zero_add, extension_neg b _ (by omega : 0 < k+2)]
  have second : g 1 = (-1 : Int)^(k+3) * (interiorCount b (k+1) : Int) := by
    dsimp only [g, offset]
    rw [show ((1 : Nat) : Int) + -((k+2 : Nat) : Int) = -((k+1 : Nat) : Int) by omega,
      extension_neg b _ (by omega : 0 < k+1)]
  have middle : g (k+2) = 1 := by
    dsimp only [g, offset]
    rw [show ((k+2 : Nat) : Int) + -((k+2 : Nat) : Int) = 0 by omega, extension_zero]
  have last : g (k+3) = (signedStretch b 1 : Int) := by
    dsimp only [g, offset]
    rw [show ((k+3 : Nat) : Int) + -((k+2 : Nat) : Int) = ((1 : Nat) : Int) by omega, extension_nat]
  have sign : (-1 : Int)^(k+3) = (-1 : Int)^(k+1) := by
    rw [Int.pow_succ, Int.pow_succ _ (k+1), Int.mul_neg, Int.mul_one, Int.mul_neg, Int.mul_one, Int.neg_neg]
  rw [← volume_shift pos degree (k+2)]
  change diffIter (k+3) g 0 = _
  rw [diff_succ, diff_three g k (0+1) (fun s a u => gap s a (by omega)),
    diff_first g k 0 (fun s a u => gap s a (by omega)),
    show 0+1+(k+2) = k+3 by omega, show 0+1+(k+1) = k+2 by omega, Nat.zero_add (k+2),
    first, second, middle, last, sign, Int.mul_one, Int.pow_succ _ (k+1),
    Int.mul_neg, Int.mul_one, Int.neg_mul, sign_cancel, Int.mul_sub,
    Int.mul_left_comm ((-1 : Int)^(k+1)) ((k+2 : Nat) : Int), sign_cancel, sign_cancel,
    show ((k+3 : Nat) : Int) = ((k+2 : Nat) : Int)+1 by omega, Int.add_mul, Int.one_mul]
  omega

theorem multi_of_degree (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d) (hd : 1 ≤ d) :
    2 ≤ signedStretch b 1 := by
  by_cases one : signedStretch b 1 = 1
  · have eq := GrowthBary.fulton_all_ranks b (by rw [← stretch_one]; exact one)
    have := degree.2 0 ⟨1, 0, fun t _ => by rw [eq]; simp⟩
    omega
  · omega

namespace Shift
/-- Fixed-c bound with one geometric witness and no supplied late-scale
    or counting hypotheses. The stronger inequality records the effect
    of a possible interior point already at d−2. -/
theorem Thin.degree (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b (k+3))
    {X : Fiber n (boundaryHeight b) (k+1)} (thin : Thin b X) :
    k+3 + (k+3)*interiorCount b (k+1) < 2*signedStretch b 1 := by
  have late := thin.late (by omega) (multi_of_degree pos degree (by omega))
  have h := volume_pos pos degree
  rw [short_volume pos degree late] at h
  have upper := thin.upper (by omega) 1
  change interiorCount b (k+2) ≤ signedStretch b 1 at upper
  rw [← Int.natCast_mul] at h
  omega

theorem Thin.explicit (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d)
    (existsThin : 3 ≤ d → ∃ X : Fiber n (boundaryHeight b) (d-2), Thin b X) :
    d < 2*signedStretch b 1 := by
  by_cases high : 3 ≤ d
  · obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d-3, by omega⟩
    obtain ⟨X, thin⟩ := existsThin high
    have h := Thin.degree pos degree (X := X) thin
    omega
  · have h := degree_small_strict pos degree (by omega)
    omega

theorem thin_laws (c : Nat) (hc : 1 ≤ c) (base : signedStretch b 1 = c)
    (degree : ExactDegree b d)
    (existsThin : 3 ≤ d → ∃ X : Fiber n (boundaryHeight b) (d-2), Thin b X) :
    ∃ F ∈ Samples.candidates c (2*c-1) 1, ∀ t, signedStretch b t = F t := by
  have pos : 1 ≤ signedStretch b 1 := by omega
  have h := Thin.explicit pos degree existsThin
  exact Samples.candidates_cover base hc (LeanCycles.growth_mono (by omega) degree.1)
    (Nat.le_refl _) (fun _ h _ => h)

end Shift
end InteriorLR

#print axioms InteriorLR.short_volume
#print axioms InteriorLR.Shift.Thin.degree
#print axioms InteriorLR.Shift.Thin.explicit
#print axioms InteriorLR.Shift.thin_laws
