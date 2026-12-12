import InteriorDilation
import InteriorLate

/-!
Cubic stretching has multiplicity at least four. Consequently multiplicity
three has exactly the two usual laws in degree at most three. This includes
all boundaries in rank four, and arbitrary ranks with output length ≤4.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

open HiveDichotomy (lineCount)

/-- For a cubic law, B(2) + 6 = 4 B(1), with B the boundary count.
    This follows from full signed reciprocity and the fourth difference. -/
theorem cubic_boundary (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b 3) :
    signedStretch b 2 + 4 * interiorCount b 1 + 6 =
      4 * signedStretch b 1 + interiorCount b 2 := by
  let g := offset b 3 (-2)
  have z : diffIter 4 g 0 = 0 := offset_diff_zero pos degree _ _
  have g0 : g 0 = -(interiorCount b 2 : Int) := by
    change extension b 3 (-((2 : Nat) : Int)) = _
    rw [extension_neg b 3 (by decide : 0 < 2), show (-1 : Int) ^ 3 = -1 by decide,
      Int.neg_mul, Int.one_mul]
  have g1 : g 1 = -(interiorCount b 1 : Int) := by
    change extension b 3 (-((1 : Nat) : Int)) = _
    rw [extension_neg b 3 (by decide : 0 < 1), show (-1 : Int) ^ 3 = -1 by decide,
      Int.neg_mul, Int.one_mul]
  have g2 : g 2 = 1 := extension_zero b 3
  have g3 : g 3 = (signedStretch b 1 : Int) := extension_nat b 3 1
  have g4 : g 4 = (signedStretch b 2 : Int) := extension_nat b 3 2
  simp only [diffIter, Poly.diff, Nat.reduceAdd, g0, g1, g2, g3, g4] at z
  omega

/-- A cubic stretch has at least four scale-one hives. -/
theorem cubic_four (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b 3) :
    4 ≤ signedStretch b 1 := by
  by_cases fix : FlatFixing b 2
  · have double := boundary_growth (q := 2) (u := 1) degree (by decide) fix
    have eq := cubic_boundary pos degree
    change 2 * 3 + interiorCount b 2 + signedStretch b 1 ≤
      signedStretch b 2 + interiorCount b 1 + 2 at double
    omega
  · have late : Late b 3 := by
      intro t _ h
      by_cases small : t ≤ 2
      · exact absurd (flat_of_le h small) fix
      · omega
    exact late_degree_strict pos degree late

theorem degree_small_strict (pos : 1 ≤ signedStretch b 1)
    (degree : ExactDegree b d) (small : d ≤ 3) : d < signedStretch b 1 := by
  by_cases eq : d = 3
  · subst d
    exact cubic_four pos degree
  by_cases fix : FlatFixing b 1
  · have lower := boundary_ge_twice_degree degree fix
    have nonempty := (interior_pos_iff pos 1).mpr fix
    omega
  · apply late_degree_strict pos degree
    intro t ht h
    by_cases small : t = 1
    · subst t
      contradiction
    · omega

theorem quadratic_second (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b 2) :
    signedStretch b 2 + 3 = 3 * signedStretch b 1 + interiorCount b 1 := by
  let g := offset b 2 (-1)
  have z : diffIter 3 g 0 = 0 := offset_diff_zero pos degree _ _
  have g0 : g 0 = (interiorCount b 1 : Int) := by
    change extension b 2 (-((1 : Nat) : Int)) = _
    rw [extension_neg b 2 (by decide : 0 < 1), show (-1 : Int) ^ 2 = 1 by decide,
      Int.one_mul]
  have g1 : g 1 = 1 := extension_zero b 2
  have g2 : g 2 = (signedStretch b 1 : Int) := extension_nat b 2 1
  have g3 : g 3 = (signedStretch b 2 : Int) := extension_nat b 2 2
  simp only [diffIter, Poly.diff, Nat.reduceAdd, g0, g1, g2, g3] at z
  omega

theorem three_degree_le_three (b : PartitionBoundary n) (three : signedMultiplicity b = 3)
    (growth : GrowthDegree (signedStretch b) 3) :
    (∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t) := by
  have base : signedStretch b 1 = 3 := by rw [stretch_one, three]
  have pos : 1 ≤ signedStretch b 1 := by omega
  obtain ⟨d, degree⟩ := exact_degree_exists pos
  have small := degree_small_strict pos degree (degree.2 3 growth)
  apply (LeanPlane.c3_two_laws_iff_three b three).mpr
  by_cases hd : d = 2
  · subst d
    have h1 : interiorCount b 1 = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro p
      have := boundary_ge_twice_degree degree ((interior_pos_iff pos 1).mp p)
      omega
    have h2 := quadratic_second pos degree
    have z := stretch_difference_zero b (by omega) degree.1 0
    simp only [diffIter, Poly.diff, Nat.reduceAdd,
      signed_lr_stretch_zero (boundaryHeight_rim b)] at z
    omega
  · have linear := LeanCycles.growth_mono (show d ≤ 1 by omega) degree.1
    rw [line_of_linear_growth b (by omega) linear 3, three]
    decide

theorem three_rank_four (b : PartitionBoundary n) (small : n ≤ 4)
    (three : signedMultiplicity b = 3) :
    (∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t) := by
  apply three_degree_le_three b three
  exact LeanCycles.growth_mono (tri_mono (show n - 1 ≤ 3 by omega)) (lr_growth_degree_le b)

theorem three_length_four (b : PartitionBoundary n) (length : ∀ i, 4 ≤ i → b.nu.atIndex i = 0)
    (three : signedMultiplicity b = 3) :
    (∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t) :=
  three_degree_le_three b three (growth_degree_of_length b length)

end InteriorLR

#print axioms InteriorLR.cubic_boundary
#print axioms InteriorLR.cubic_four
#print axioms InteriorLR.degree_small_strict
#print axioms InteriorLR.three_degree_le_three
#print axioms InteriorLR.three_rank_four
#print axioms InteriorLR.three_length_four
