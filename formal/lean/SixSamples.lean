import PolyDiff

namespace SixSamples
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open GeneralLR EhrhartCells EhrhartCells.Poly PolynomialGrowth

def coefficients (sample : Nat → Int) : List Int :=
  [1 * sample 0 - 6 * sample 1 + 15 * sample 2 - 20 * sample 3 + 15 * sample 4 - 6 * sample 5 + 1 * sample 6,
   - 21 * sample 0 + 120 * sample 1 - 285 * sample 2 + 360 * sample 3 - 255 * sample 4 + 96 * sample 5 - 15 * sample 6,
   175 * sample 0 - 930 * sample 1 + 2055 * sample 2 - 2420 * sample 3 + 1605 * sample 4 - 570 * sample 5 + 85 * sample 6,
   - 735 * sample 0 + 3480 * sample 1 - 6915 * sample 2 + 7440 * sample 3 - 4605 * sample 4 + 1560 * sample 5 - 225 * sample 6,
   1624 * sample 0 - 6264 * sample 1 + 10530 * sample 2 - 10160 * sample 3 + 5940 * sample 4 - 1944 * sample 5 + 274 * sample 6,
   - 1764 * sample 0 + 4320 * sample 1 - 5400 * sample 2 + 4800 * sample 3 - 2700 * sample 4 + 864 * sample 5 - 120 * sample 6,
   720 * sample 0]

theorem interpolates (sample : Nat → Int) (scale : Nat) (small : scale ≤ 6) :
    evaluate (coefficients sample) scale = 720 * sample scale := by
  have cases : scale = 0 ∨ scale = 1 ∨ scale = 2 ∨ scale = 3 ∨ scale = 4 ∨ scale = 5 ∨ scale = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [evaluate, coefficients, Int.add_mul, Int.sub_mul, Int.mul_assoc] <;> omega

theorem six_law {rank : Nat} (boundary : PartitionBoundary rank)
    (positive : 0 < signedMultiplicity boundary)
    (growth : LeanCycles.GrowthDegree (signedStretch boundary) 6) (scale : Nat) :
    evaluate (coefficients (fun index => (signedStretch boundary index : Int))) scale =
      720 * (signedStretch boundary scale : Int) := by
  let sample := fun index => (signedStretch boundary index : Int)
  obtain ⟨denom, pos, coeffs, len, law, _⟩ :=
    (signed_lr_degree_iff boundary positive 6).mp growth
  have left : PolyLe (fun index => evaluate (coefficients sample) index) 7 :=
    ⟨coefficients sample, Nat.le_refl _, fun _ => rfl⟩
  have right : PolyLe (fun index => denom * sample index) 7 :=
    ⟨coeffs, len, fun index => (law index).symm⟩
  have combined := polyLe_add (polyLe_scale denom left) (polyLe_scale (-720) right)
  have cancel (index : Nat) : denom * evaluate (coefficients sample) index +
      -720 * (denom * sample index) = denom * (evaluate (coefficients sample) index - 720 * sample index) := by
    rw [Int.mul_sub, ← Int.mul_assoc denom 720, Int.mul_comm denom 720,
      Int.mul_assoc, Int.neg_mul]
    omega
  have vanish := zero_of_polyLe 7 combined (fun index small => by
    rw [cancel, interpolates sample index (by omega), Int.sub_self, Int.mul_zero])
  have atScale := vanish scale
  rw [cancel] at atScale
  exact Int.sub_eq_zero.mp (Int.eq_of_mul_eq_mul_left (by omega : denom ≠ 0)
    (atScale.trans (Int.mul_zero denom).symm))

theorem five_rows {rank : Nat} (boundary : PartitionBoundary rank)
    (short : ∀ index, 5 ≤ index → boundary.nu.atIndex index = 0)
    (positive : 0 < signedMultiplicity boundary) (scale : Nat) :
    evaluate (coefficients (fun index => (signedStretch boundary index : Int))) scale =
      720 * (signedStretch boundary scale : Int) :=
  six_law boundary positive (growth_degree_of_length boundary short) scale

theorem rank_five (boundary : PartitionBoundary 5)
    (positive : 0 < signedMultiplicity boundary) (scale : Nat) :
    evaluate (coefficients (fun index => (signedStretch boundary index : Int))) scale =
      720 * (signedStretch boundary scale : Int) :=
  six_law boundary positive (lr_growth_degree_le boundary) scale

end SixSamples

#check @SixSamples.six_law
#print axioms SixSamples.six_law
#print axioms SixSamples.interpolates
#check @SixSamples.five_rows
#print axioms SixSamples.five_rows
#check @SixSamples.rank_five
#print axioms SixSamples.rank_five
