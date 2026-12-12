import InteriorComplement

/-!
A quantitative obstruction to an all-rank degree estimate. Descend on
positive multiplicity first and on total slack second. The surviving
test on each nonzero raw subhive involves only counts at scale one
and at a single relatively interior scale of the original boundary.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Shift
variable {A B : Height} {t : Nat}

theorem count_same_rows (b : PartitionBoundary n) (eq : ∀ e, rh B e = rh A e)
    (t : Nat) (m : Nat) (count : HasCount (Section b A t) m) :
    HasCount (Section b B t) m := by
  have same : (fun x : Fiber n (boundaryHeight b) t => Holds (n := n) A t x.val) =
      fun x => Holds (n := n) B t x.val := by
    funext x
    unfold Holds
    simp only [eq]
  unfold Section
  rw [← same]
  exact count

/-- Finite-scale obstruction for an arbitrary proposed degree ceiling g−1.
    The quantified counts are actual cardinalities of sections of b.
    There is no degree or other boundary in this predicate. -/
def Obstruction (b : PartitionBoundary n) (g : Nat → Nat) (t : Nat) : Prop :=
  ∀ (A : Height), Feasible n A → Nontrivial n A → ∀ m M : Nat,
    HasCount (Section b A 1) m → HasCount (Section b A t) M → 1 ≤ m →
      M + 2*g (signedStretch b 1) + 2 ≤ signedStretch b t + 2*g m

theorem obstruction_of_minimal (g : Nat → Nat)
    (degree : ExactDegree b d) (term : Terminal b d) (large : g (signedStretch b 1) ≤ d)
    (minimal : ∀ (a : PartitionBoundary n) (j : Nat), ExactDegree a j →
      1 ≤ signedStretch a 1 → (∀ t, signedStretch a t ≤ signedStretch b t) →
      signedStretch a 1 < signedStretch b 1 → j < g (signedStretch a 1))
    (fix : FlatFixing b t) : Obstruction b g t := by
  intro A ok nz m M one many hm
  obtain ⟨⟨X, above⟩⟩ := (count_pos_iff one).mp hm
  obtain ⟨B, a, j, eq, rim, good, le, deg, lt⟩ := term.raw_loss degree ok nz X above
  have feas : Feasible n B := fun e dom => by rw [eq]; exact ok e dom
  have bound := gap feas rim good degree deg.1 fix
  have first := count_unique (count_same_rows b eq 1 m one) (section_count feas rim 1)
  have last := count_unique (count_same_rows b eq t M many) (section_count feas rim t)
  rw [first, last]
  by_cases same : signedStretch a 1 = signedStretch b 1
  · rw [same]
    omega
  · have := minimal a j deg good le (Nat.lt_of_le_of_ne (le 1) same)
    omega

/-- Every failure has a terminal failure in the same rank, with no
    increase in any positive-scale value, and a count obstruction at
    every scale admitting a relative interior hive. -/
theorem descend (g : Nat → Nat) (mono : ∀ a z, a ≤ z → g a ≤ g z) (pos : 1 ≤ signedStretch b 1)
    (degree : ExactDegree b d) (large : g (signedStretch b 1) ≤ d) :
    ∃ (a : PartitionBoundary n) (j : Nat), 1 ≤ signedStretch a 1 ∧
      (∀ s, signedStretch a s ≤ signedStretch b s) ∧ ExactDegree a j ∧
      g (signedStretch a 1) ≤ j ∧ Terminal a j ∧
      ∀ t, FlatFixing a t → Obstruction a g t := by
  let Q (m : Nat) := ∃ (z : PartitionBoundary n) (k : Nat), signedStretch z 1 = m ∧
    1 ≤ signedStretch z 1 ∧ (∀ s, signedStretch z s ≤ signedStretch b s) ∧
    ExactDegree z k ∧ g (signedStretch z 1) ≤ k
  obtain ⟨m, ⟨z, k, eq, good, counts, deg, bad⟩, least⟩ := GrowthBary.exists_least (P := Q)
    ⟨_, b, d, rfl, pos, fun _ => Nat.le_refl _, degree, large⟩
  obtain ⟨a, term, exactA, positive, smaller, _⟩ := terminal_exists good deg
  have le (s : Nat) := Nat.le_trans (smaller s) (counts s)
  have low := Nat.le_trans (mono _ _ (smaller 1)) bad
  refine ⟨a, k, positive, le, exactA, low, term, fun t fix =>
    obstruction_of_minimal g exactA term low ?_ fix⟩
  intro w j exactW posW lower strict
  apply Nat.lt_of_not_ge
  intro h
  have := least (signedStretch w 1) ⟨w, j, rfl, posW,
    fun s => Nat.le_trans (lower s) (le s), exactW, h⟩
  have := smaller 1
  omega

theorem twice_obstruction (pos : 1 ≤ signedStretch b 1)
    (degree : ExactDegree b d) (large : 2*signedStretch b 1 ≤ d) :
    ∃ (a : PartitionBoundary n) (j r : Nat), 2 ≤ signedStretch a 1 ∧
      (∀ s, signedStretch a s ≤ signedStretch b s) ∧ ExactDegree a j ∧
      2*signedStretch a 1 ≤ j ∧ 4 ≤ j ∧ Terminal a j ∧
      2 ≤ r ∧ r < j ∧ Late a r ∧ FlatFixing a r ∧
      (∀ X : Fiber n (boundaryHeight a) (j-2), ¬Thin a X) ∧
      Obstruction a (fun c => 2*c) r := by
  obtain ⟨a,j,good,le,deg,big,term,critical⟩ :=
    descend (fun c => 2*c) (fun _ _ h => Nat.mul_le_mul_left 2 h) pos degree large
  change 2*signedStretch a 1 ≤ j at big
  have multi := multi_of_degree good deg (by omega)
  obtain ⟨r, hr, fix, late, _⟩ := GrowthBary.codegree_exists a good
  refine ⟨a,j,r,multi,le,deg,big,by omega,term,?_,?_,late,fix,?_,critical r fix⟩
  · by_cases eq : r = 1
    · have h := boundary_ge_twice_degree deg fix
      rw [eq] at h
      omega
    · omega
  · apply Nat.lt_of_not_ge
    intro ge
    have := late_degree_strict good deg (fun s hs f => Nat.le_trans ge (late s hs f))
    omega
  · intro X thin
    have := Thin.explicit good deg (fun _ => ⟨X, thin⟩)
    omega

end Shift
end InteriorLR

#print axioms InteriorLR.Shift.obstruction_of_minimal
#print axioms InteriorLR.Shift.descend
#print axioms InteriorLR.Shift.twice_obstruction
