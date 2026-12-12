import FourTwo
import BaryCore
import BaseLine

namespace PairLaw
open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR EhrhartCells HiveLRArrays AllCPositivity

def PairSplit {rank : Nat} (boundary : PartitionBoundary rank) : Prop :=
  ∀ target : Fiber rank (boundaryHeight boundary) 2,
    ∃ first second : Fiber rank (boundaryHeight boundary) 1,
      ∀ site, target.val site = first.val site + second.val site

theorem base_pair {rank : Nat} (boundary : PartitionBoundary rank)
    (two : signedMultiplicity boundary = 2) :
    ∃ left right : Fiber rank (boundaryHeight boundary) 1,
      left ≠ right ∧ ∀ base, base = left ∨ base = right := by
  have count : HasCount (Fiber rank (boundaryHeight boundary) 1)
      (signedStretch boundary 1) :=
    (littlewood_richardson_hives (boundaryHeight_rim boundary)).hiveCount 1
  rw [stretch_at_one, two] at count
  obtain ⟨points, distinct, cover, len⟩ := count
  obtain ⟨left, right, rfl⟩ : ∃ left right, points = [left, right] := by
    match points, len with
    | [left, right], _ => exact ⟨left, right, rfl⟩
  exact ⟨left, right, by simpa using distinct, fun base => by simpa using cover base⟩

theorem sums_distinct {rank : Nat} {rim : Height} {left right : Fiber rank rim 1}
    (ne : left ≠ right) :
    [sumHive left left, sumHive left right, sumHive right right].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, not_false_eq_true, and_true, not_or]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro eq <;> apply ne <;> apply Subtype.ext <;> funext site <;>
    have same := congrFun (congrArg Subtype.val eq) site <;>
    simp only [sumHive] at same <;> omega

theorem split_of_small {rank : Nat} (boundary : PartitionBoundary rank)
    (two : signedMultiplicity boundary = 2) (small : signedStretch boundary 2 ≤ 3) :
    PairSplit boundary := by
  classical
  obtain ⟨left, right, ne, _⟩ := base_pair boundary two
  let low := sumHive left left
  let mid := sumHive left right
  let high := sumHive right right
  have distinct : [low,mid,high].Nodup := sums_distinct ne
  intro target
  have mem : target ∈ [low,mid,high] := by
    apply Classical.byContradiction
    intro fresh
    obtain ⟨points, _, cover, len⟩ :=
      (littlewood_richardson_hives (boundaryHeight_rim boundary)).hiveCount 2
    change points.length = signedStretch boundary 2 at len
    have le := nodup_length_le_cover (target :: [low,mid,high]) points
      (List.nodup_cons.mpr ⟨fresh, distinct⟩) (fun base _ => cover base)
    simp only [List.length_cons, List.length_nil] at le
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨left, left, fun _ => rfl⟩
  · exact ⟨left, right, fun _ => rfl⟩
  · exact ⟨right, right, fun _ => rfl⟩

theorem line_of_split {rank : Nat} (boundary : PartitionBoundary rank)
    (two : signedMultiplicity boundary = 2) (pieces : PairSplit boundary) :
    ∀ scale, signedStretch boundary scale = scale + 1 := by
  obtain ⟨left, right, ne, cover⟩ := base_pair boundary two
  have coords (target : Fiber rank (scaled 2 (boundaryHeight boundary)) 1) :
      ∃ weight : Int, ∀ site, target.val site =
        2 * left.val site + weight * (right.val site - left.val site) := by
    obtain ⟨first, second, sum⟩ := pieces (fromDilated target)
    change ∀ site, target.val site = first.val site + second.val site at sum
    rcases cover first with firstEq | firstEq <;>
      rcases cover second with secondEq | secondEq <;>
      rw [firstEq, secondEq] at sum
    · exact ⟨0, fun site => by rw [sum]; omega⟩
    · exact ⟨1, fun site => by rw [sum]; omega⟩
    · exact ⟨1, fun site => by rw [sum]; omega⟩
    · exact ⟨2, fun site => by rw [sum]; omega⟩
  have flat : ¬ SpreadAt rank (scaled 2 (boundaryHeight boundary)) 1 := by
    rintro ⟨first, second, third, src, dst, nonzero⟩
    obtain ⟨aa, eqA⟩ := coords first
    obtain ⟨bb, eqB⟩ := coords second
    obtain ⟨cc, eqC⟩ := coords third
    have diffB : difference second.val first.val =
        fun site => (bb - aa) * (right.val site - left.val site) := by
      funext site
      simp only [difference, eqA, eqB, Int.sub_mul]
      omega
    have diffC : difference third.val first.val =
        fun site => (cc - aa) * (right.val site - left.val site) := by
      funext site
      simp only [difference, eqA, eqC, Int.sub_mul]
      omega
    apply nonzero
    rw [diffB, diffC]
    unfold determinant
    apply Int.sub_eq_zero.mpr
    dsimp only
    ac_rfl
  have rim := (boundaryHeight_rim boundary).scale 2
  have count : HasCount (Fiber rank (scaled 2 (boundaryHeight boundary)) 1)
      (signedStretch (boundary.scale 2) 1) :=
    (littlewood_richardson_hives rim).hiveCount 1
  have many : 3 ≤ signedStretch (boundary.scale 2) 1 := by
    rw [stretch_of_scale, Nat.one_mul]
    obtain ⟨points, _, allPts, len⟩ :=
      (littlewood_richardson_hives (boundaryHeight_rim boundary)).hiveCount 2
    have distinct := sums_distinct ne
    classical
    have le := nodup_length_le_cover _ points distinct (fun base _ => allPts base)
    simpa only [List.length_cons, List.length_nil, len] using le
  have allFlat := flat_all_of_flat_one rim count many flat
  have original (scale : Nat) (_ : 0 < scale) :
      ¬ SpreadAt rank (boundaryHeight boundary) scale := by
    rintro ⟨first, second, third, src, dst, nonzero⟩
    apply allFlat scale
    refine ⟨dilateHive 2 first, dilateHive 2 second, dilateHive 2 third, src, dst, ?_⟩
    have expand (target : Fiber rank (boundaryHeight boundary) scale) :
        difference (dilateHive 2 target).val (dilateHive 2 first).val =
        fun site => 2 * difference target.val first.val site := by
      funext site
      simp only [difference, dilateHive]
      omega
    rw [expand, expand]
    intro zero
    have times : 4 * determinant (difference second.val first.val)
        (difference third.val first.val) src dst = 0 := by
      unfold determinant at zero ⊢
      rw [Int.mul_sub, show (4 : Int) = 2 * 2 by decide]
      simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using zero
    omega
  intro scale
  simpa [two] using signed_collinear_law boundary (by omega) original scale

theorem pair_criterion {rank : Nat} (boundary : PartitionBoundary rank)
    (two : signedMultiplicity boundary = 2) :
    (∀ scale, signedStretch boundary scale = scale + 1) ↔ signedStretch boundary 2 ≤ 3 :=
  ⟨fun law => by rw [law]; decide, fun small =>
    line_of_split boundary two (split_of_small boundary two small)⟩

theorem rank_four_pair (boundary : PartitionBoundary 4) (two : signedMultiplicity boundary = 2) :
    ∀ scale, signedStretch boundary scale = scale + 1 :=
  line_of_split boundary two FourSplit.split_two

theorem rank_four_small (boundary : PartitionBoundary 4)
    (positive : 1 ≤ signedMultiplicity boundary) (small : signedMultiplicity boundary ≤ 3) :
    (∀ scale, signedStretch boundary scale = 1) ∨
    (∀ scale, signedStretch boundary scale = scale + 1) ∨
    (∀ scale, signedStretch boundary scale = lineCount scale) ∨
    (∀ scale, signedStretch boundary scale = triangleCount scale) := by
  have cases : signedMultiplicity boundary = 1 ∨ signedMultiplicity boundary = 2 ∨
      signedMultiplicity boundary = 3 := by omega
  rcases cases with one | two | three
  · exact Or.inl (GrowthBary.fulton_all_ranks boundary one)
  · exact Or.inr (Or.inl (rank_four_pair boundary two))
  · exact Or.inr (Or.inr (FourSplit.rank_four_three boundary three))

end PairLaw

#check @PairLaw.pair_criterion
#print axioms PairLaw.pair_criterion
#check @PairLaw.rank_four_pair
#print axioms PairLaw.rank_four_pair
#check @PairLaw.rank_four_small
#print axioms PairLaw.rank_four_small
