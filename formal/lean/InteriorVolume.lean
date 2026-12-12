import InteriorDegree

/-! Integer extension of LR stretching and positivity of its highest difference. -/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}


noncomputable def extension (b : PartitionBoundary n) (d : Nat) (x : Int) : Int :=
  if x < 0 then (-1 : Int) ^ d * (interiorCount b (-x).toNat : Int)
  else (signedStretch b x.toNat : Int)

theorem extension_nat (b : PartitionBoundary n) (d t : Nat) :
    extension b d t = (signedStretch b t : Int) := by
  rw [extension, if_neg (by omega), show (t : Int).toNat = t by omega]

theorem extension_zero (b : PartitionBoundary n) (d : Nat) :
    extension b d 0 = 1 := by
  have z := extension_nat b d 0
  rw [signed_lr_stretch_zero (boundaryHeight_rim b)] at z
  exact z

theorem extension_neg (b : PartitionBoundary n) (d : Nat) {t : Nat} (ht : 0 < t) :
    extension b d (-(t : Int)) = (-1 : Int) ^ d * (interiorCount b t : Int) := by
  rw [extension, if_pos (by omega), Int.neg_neg, show (t : Int).toNat = t by omega]

theorem extension_law (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d)
    {D : Int} {coeffs : List Int}
    (law : ∀ t : Nat, evaluate coeffs t = D * (signedStretch b t : Int))
    (x : Int) : evaluate coeffs x = D * extension b d x := by
  by_cases neg : x < 0
  · have h : 0 < (-x).toNat := by omega
    let t := (-x).toNat
    have e : x = -(t : Int) := by dsimp only [t]; omega
    rw [e, signed_reciprocity pos degree law (t := t) h, extension_neg b d (t := t) h,
      Int.mul_left_comm]
  · have e : x = (x.toNat : Int) := by omega
    rw [e, law x.toNat, extension_nat]

noncomputable def offset (b : PartitionBoundary n) (d : Nat) (x : Int) (t : Nat) : Int :=
  extension b d ((t : Int) + x)

theorem offset_diff_zero (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d)
    (x : Int) (t : Nat) : diffIter (d + 1) (offset b d x) t = 0 := by
  have base : 0 < signedMultiplicity b := by rw [← stretch_one]; exact pos
  obtain ⟨D, hD, cs, len, law, _⟩ := (growthDegree_iff b base d).mp degree.1
  have poly : PolyLe (fun s => D * offset b d x s) (0 + (d + 1)) :=
    polyLe_congr (fun _ => extension_law pos degree law _)
      (polyLe_mono (shifted_evaluate x cs) (by omega))
  have z := zero_of_polyLe 0 (polyLe_diffIter (d + 1) 0 poly)
    (fun s hs => absurd hs (Nat.not_lt_zero s)) t
  rw [diffIter_scale] at z
  exact (Int.mul_eq_zero.mp z).resolve_left (Int.ne_of_gt hD)

theorem diff_succ (k : Nat) (g : Nat → Int) (t : Nat) :
    diffIter (k + 1) g t = diffIter k g (t + 1) - diffIter k g t := by
  rw [Nat.add_comm k 1, diffIter_add]
  rfl

theorem diff_offset (g : Nat → Int) (a k t : Nat) :
    diffIter k (fun s => g (s + a)) t = diffIter k g (t + a) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [diff_succ, diff_succ k g, ih, ih, show t + 1 + a = t + a + 1 by omega]

theorem diff_constant {g : Nat → Int} (z : ∀ t, diffIter (k + 1) g t = 0) :
    ∀ t, diffIter k g t = diffIter k g 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have step := z t
    rw [diff_succ] at step
    omega

theorem increase_bound (g : Nat → Int) {N : Nat} (inc : ∀ t, 1 ≤ t → t ≤ N → diff g t ≤ (k : Int))
    (t : Nat) (lo : 1 ≤ t) (hi : t ≤ N) : g t ≤ g 1 + (t : Int) * (k : Int) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 0
    · subst t
      simp
      omega
    · have h1 := ih (by omega) (by omega)
      have h2 := inc t (by omega) (by omega)
      rw [Poly.diff] at h2
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega

theorem diff_upper : ∀ (k : Nat) (g : Nat → Int),
    (∀ t, diffIter (k + 1) g t ≤ 0) →
    ∃ C : Nat, ∀ t : Nat, 1 ≤ t → g t ≤ ((C * t ^ k : Nat) : Int)
  | 0, g, bound => by
    refine ⟨(g 1).toNat, fun t ht => ?_⟩
    have le := increase_bound g (k := 0) (N := t) (fun s _ _ => bound s) t ht (by omega)
    rw [Nat.pow_zero, Nat.mul_one]
    rw [Int.natCast_zero, Int.mul_zero] at le
    omega
  | k + 1, g, bound => by
    obtain ⟨C, hC⟩ := diff_upper k (diff g) bound
    refine ⟨(g 1).toNat + C, fun t ht => ?_⟩
    have inc : ∀ s, 1 ≤ s → s ≤ t → diff g s ≤ ((C * t ^ k : Nat) : Int) := by
      intro s hs le
      exact Int.le_trans (hC s hs)
        (Int.ofNat_le.mpr (Nat.mul_le_mul_left C (Nat.pow_le_pow_left le k)))
    have le := increase_bound g inc t ht (by omega)
    have one := Nat.le_mul_of_pos_right (g 1).toNat (Nat.pow_pos (n := k+1) ht)
    rw [Nat.add_mul, show C * t ^ (k + 1) = t * (C * t ^ k) by
      rw [Nat.pow_succ]; ac_rfl, Int.natCast_add, Int.natCast_mul t]
    omega

/-- The normalized leading coefficient in the binomial basis. -/
noncomputable def volume (b : PartitionBoundary n) (d : Nat) : Int :=
  diffIter d (fun s => (signedStretch b s : Int)) 0

theorem volume_pos (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d) :
    0 < volume b d := by
  cases d with
  | zero =>
    show 0 < (signedStretch b 0 : Int)
    rw [signed_lr_stretch_zero (boundaryHeight_rim b)]
    decide
  | succ k =>
    have base : 0 < signedMultiplicity b := by rw [← stretch_one]; exact pos
    have constant := diff_constant (stretch_difference_zero b base degree.1)
    apply Classical.byContradiction
    intro no
    have bound : ∀ t, diffIter (k + 1) (fun s => (signedStretch b s : Int)) t ≤ 0 := by
      intro t
      rw [constant t]
      exact Int.not_lt.mp no
    obtain ⟨C, hC⟩ := diff_upper k _ bound
    have smaller := degree.2 k ⟨C, 1, fun t ht => Int.ofNat_le.mp (hC t ht)⟩
    omega

theorem volume_shift (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d) (a : Nat) :
    diffIter d (offset b d (-(a : Int))) 0 = volume b d := by
  have eq : (fun s => offset b d (-(a : Int)) (s + a)) =
      (fun s => (signedStretch b s : Int)) := by
    funext s
    rw [offset, show ((s + a : Nat) : Int) + -(a : Int) = (s : Int) by omega, extension_nat]
  rw [volume, ← eq, diff_offset, diff_constant (offset_diff_zero pos degree _) (0 + a)]

end InteriorLR

#print axioms InteriorLR.extension_law
#print axioms InteriorLR.offset_diff_zero
#print axioms InteriorLR.volume_pos
#print axioms InteriorLR.volume_shift
