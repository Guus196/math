import InteriorVolume

/-!
Sharp degree bounds when the first relative interior hive occurs at or
after d−1. No bounds on the rank, the parts or the number of cycles.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}


/-- No relatively interior integral hive at positive scales below r. -/
def Late (b : PartitionBoundary n) (r : Nat) : Prop :=
  ∀ t, 1 ≤ t → FlatFixing b t → r ≤ t

theorem Late.mono {r s : Nat} (h : Late b r) (le : s ≤ r) : Late b s :=
  fun t ht fix => Nat.le_trans le (h t ht fix)

theorem Late.empty (pos : 1 ≤ signedStretch b 1) {r : Nat} (h : Late b r)
    {t : Nat} (ht : 0 < t) (lt : t < r) : interiorCount b t = 0 := by
  apply Nat.eq_zero_of_not_pos
  exact fun hp => Nat.not_le_of_lt lt (h t ht ((interior_pos_iff pos t).mp hp))

theorem diff_edges (g : Nat → Int) : ∀ (k t : Nat),
    (∀ s, t < s → s < t + (k + 1) → g s = 0) →
    diffIter (k + 1) g t = g (t + (k + 1)) + (-1 : Int) ^ (k + 1) * g t
  | 0, t, _ => by
    rw [diff_succ]
    simp [diffIter, Int.sub_eq_add_neg]
  | k + 1, t, gap => by
    rw [diff_succ, diff_edges g k (t + 1) (fun s a b => gap s (by omega) (by omega)),
        diff_edges g k t (fun s a b => gap s a (by omega)),
        gap (t + 1) (by omega) (by omega), gap (t + (k + 1)) (by omega) (by omega),
        Int.pow_succ _ (k + 1), Int.mul_neg, Int.mul_one, Int.neg_mul, Int.mul_zero,
        show t + 1 + (k + 1) = t + (k + 1 + 1) by omega]
    omega

theorem diff_three (g : Nat → Int) : ∀ (k t : Nat),
    (∀ s, t < s → s < t + (k + 1) → g s = 0) →
    diffIter (k + 2) g t = g (t + (k + 2)) - ((k + 2 : Nat) : Int) * g (t + (k + 1)) +
      (-1 : Int) ^ (k + 2) * g t
  | 0, t, _ => by
    rw [diff_succ, diff_succ, diff_succ]
    change g (t + 1 + 1) - g (t + 1) - (g (t + 1) - g t) =
      g (t + 1 + 1) - 2 * g (t + 1) + 1 * g t
    omega
  | k + 1, t, gap => by
    rw [diff_succ, diff_three g k (t + 1) (fun s a b => gap s (by omega) (by omega)),
        diff_edges g (k + 1) t gap, gap (t + 1) (by omega) (by omega),
        Int.mul_zero, show t + 1 + (k + 2) = t + (k + 1 + 2) by omega,
        show t + 1 + (k + 1) = t + (k + 2) by omega,
        Int.pow_succ _ (k + 2), Int.mul_neg, Int.mul_one, Int.neg_mul,
        show ((k + 1 + 2 : Nat) : Int) = ((k + 2 : Nat) : Int) + 1 by omega,
        Int.add_mul, Int.one_mul, show k + 1 + 1 = k + 2 by omega]
    omega

theorem diff_at_origin (pos : 1 ≤ signedStretch b 1) (d k : Nat) (h : Late b (k + 1)) :
    diffIter (k + 2) (offset b d (-((k + 1 : Nat) : Int))) 0 =
      (signedStretch b 1 : Int) - ((k + 2 : Nat) : Int) +
      (-1 : Int) ^ (k + 2) * ((-1 : Int) ^ d * (interiorCount b (k + 1) : Int)) := by
  let g := offset b d (-((k + 1 : Nat) : Int))
  have gap : ∀ s, 0 < s → s < 0 + (k + 1) → g s = 0 := by
    intro s lower upper
    let j := k + 1 - s
    have hj : 0 < j := by omega
    have e : (s : Int) + -((k + 1 : Nat) : Int) = -(j : Int) := by dsimp only [j]; omega
    dsimp only [g, offset]
    rw [e, extension_neg b d hj, h.empty pos hj (by omega), Int.natCast_zero, Int.mul_zero]
  have first : g 0 = (-1 : Int) ^ d * (interiorCount b (k + 1) : Int) := by
    dsimp only [g, offset]
    rw [Int.natCast_zero, Int.zero_add, extension_neg b d (Nat.succ_pos k)]
  have middle : g (0 + (k + 1)) = 1 := by
    dsimp only [g, offset]
    rw [show ((0 + (k + 1) : Nat) : Int) + -((k + 1 : Nat) : Int) = 0 by omega, extension_zero]
  have last : g (0 + (k + 2)) = (signedStretch b 1 : Int) := by
    dsimp only [g, offset]
    rw [show ((0 + (k + 2) : Nat) : Int) + -((k + 1 : Nat) : Int) = ((1 : Nat) : Int) by omega,
      extension_nat]
  rw [diff_three g k 0 gap, last, middle, first, Int.mul_one]

theorem sign_cancel (d : Nat) (a : Int) : (-1 : Int) ^ d * ((-1 : Int) ^ d * a) = a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Int.pow_succ, Int.mul_neg, Int.mul_one, Int.neg_mul, Int.neg_mul, Int.mul_neg,
      Int.neg_neg, ih]

/-- At codegree at least d, with d positive, c = d+1 + I(d). -/
theorem late_identity (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d)
    (hd : 0 < d) (late : Late b d) :
    signedStretch b 1 = d + 1 + interiorCount b d := by
  cases d with
  | zero => omega
  | succ k =>
    have val := diff_at_origin pos (k + 1) k late
    rw [offset_diff_zero pos degree, Int.pow_succ _ (k + 1), Int.mul_neg, Int.mul_one,
      Int.neg_mul, sign_cancel] at val
    omega

/-- At codegree at least d−1, normalized volume = c−d + I(d−1). -/
theorem late_volume (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d)
    (hd : 2 ≤ d) (late : Late b (d - 1)) :
    volume b d = (signedStretch b 1 : Int) - d + (interiorCount b (d - 1) : Int) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have val := diff_at_origin pos (k + 2) k late
  rw [volume_shift pos degree, sign_cancel] at val
  exact val

theorem late_degree (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d)
    (late : Late b (d - 1)) (hd : 2 ≤ d) :
    d + 1 ≤ signedStretch b 1 + interiorCount b (d - 1) := by
  have h := volume_pos pos degree
  rw [late_volume pos degree hd late] at h
  omega

theorem late_degree_strict (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d)
    (late : Late b d) : d < signedStretch b 1 := by
  by_cases hd : d = 0
  · omega
  · have := late_identity pos degree (by omega) late
    omega

/-- Fixed-c KTT finiteness in every rank if no positive scale below d−1
    has a relatively interior hive and the number at d−1 is bounded by A.
    This includes late first scales with a unique interior hive, with A=1. -/
theorem late_laws (c A : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c → ∀ d, ExactDegree b d → Late b (d - 1) →
      (2 ≤ d → interiorCount b (d - 1) ≤ A) →
      ∃ F ∈ laws, ∀ t : Nat, signedStretch b t = F t := by
  obtain ⟨laws, cover⟩ := LeanCycles.lr_finite_laws_bounded_degree (c + A - 1) c hc
  refine ⟨laws, fun n b mult d degree late count => cover n b mult (LeanCycles.growth_mono ?_ degree.1)⟩
  have pos : 1 ≤ signedStretch b 1 := by omega
  by_cases hd : 2 ≤ d
  · have := late_degree pos degree late hd
    have := count hd
    omega
  · have low : Late b d := fun _ h _ => by omega
    have := late_degree_strict pos degree low
    omega

end InteriorLR

#print axioms InteriorLR.late_identity
#print axioms InteriorLR.late_volume
#print axioms InteriorLR.late_degree
#print axioms InteriorLR.late_laws
