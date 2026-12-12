import InteriorLossTest

/-! Any violation of a nondecreasing degree estimate descends to a
    terminal violation with simultaneous rank and count obstructions.
    Both tests can be read on just the base and first interior fibres. -/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Shift

def RankObstruction (b : PartitionBoundary n) (g : Nat → Nat) (t : Nat) : Prop :=
  ∀ (A : Height), Feasible n A → Nontrivial n A → ∀ m : Nat,
    HasCount (Section b A 1) m → 1 ≤ m → ∀ ws, SpansTight b A t ws →
      g (signedStretch b 1) < g m + ws.length

theorem rank_obstruction_of_minimal (g : Nat → Nat)
    (degree : ExactDegree b d) (term : Terminal b d) (large : g (signedStretch b 1) ≤ d)
    (minimal : ∀ (a : PartitionBoundary n) (j : Nat), ExactDegree a j →
      1 ≤ signedStretch a 1 → (∀ t, signedStretch a t ≤ signedStretch b t) →
      signedStretch a 1 < signedStretch b 1 → j < g (signedStretch a 1))
    {t : Nat} (fix : FlatFixing b t) : RankObstruction b g t := by
  intro A ok nz m one hm ws span
  obtain ⟨⟨X, above⟩⟩ := (count_pos_iff one).mp hm
  obtain ⟨B, a, j, eq, rim, good, le, deg, lt⟩ := term.raw_loss degree ok nz X above
  have feas : Feasible n B := fun e dom => by rw [eq]; exact ok e dom
  have same : Tight b B t = Tight b A t := by
    funext e
    unfold Tight Holds
    simp only [eq]
  have span' : SpansTight b B t ws := by
    unfold SpansTight
    rw [same]
    exact span
  have bound := tight_loss feas rim good degree deg fix span'
  have first := count_unique (count_same_rows b eq 1 m one) (section_count feas rim 1)
  rw [first]
  by_cases equal : signedStretch a 1 = signedStretch b 1
  · rw [equal]
    omega
  · have := minimal a j deg good le (Nat.lt_of_le_of_ne (le 1) equal)
    omega

theorem tight_descend (g : Nat → Nat) (mono : ∀ a z, a ≤ z → g a ≤ g z)
    (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d) (large : g (signedStretch b 1) ≤ d) :
    ∃ (a : PartitionBoundary n) (j r : Nat), 1 ≤ signedStretch a 1 ∧
      (∀ s, signedStretch a s ≤ signedStretch b s) ∧ ExactDegree a j ∧
      g (signedStretch a 1) ≤ j ∧ Terminal a j ∧ 1 ≤ r ∧ Late a r ∧ FlatFixing a r ∧
      Obstruction a g r ∧ RankObstruction a g r := by
  let Q (m : Nat) := ∃ (z : PartitionBoundary n) (k : Nat), signedStretch z 1 = m ∧
    1 ≤ signedStretch z 1 ∧ (∀ s, signedStretch z s ≤ signedStretch b s) ∧
    ExactDegree z k ∧ g (signedStretch z 1) ≤ k
  obtain ⟨m, ⟨z, k, eq, good, counts, deg, bad⟩, least⟩ := GrowthBary.exists_least (P := Q)
    ⟨_, b, d, rfl, pos, fun _ => Nat.le_refl _, degree, large⟩
  obtain ⟨a, term, exactA, positive, smaller, _⟩ := terminal_exists good deg
  have le (s : Nat) := Nat.le_trans (smaller s) (counts s)
  have low := Nat.le_trans (mono _ _ (smaller 1)) bad
  have minimal : ∀ (w : PartitionBoundary n) (j : Nat), ExactDegree w j →
      1 ≤ signedStretch w 1 → (∀ t, signedStretch w t ≤ signedStretch a t) →
      signedStretch w 1 < signedStretch a 1 → j < g (signedStretch w 1) := by
    intro w j exactW posW lower strict
    apply Nat.lt_of_not_ge
    intro h
    have := least (signedStretch w 1) ⟨w, j, rfl, posW,
      fun s => Nat.le_trans (lower s) (le s), exactW, h⟩
    have := smaller 1
    omega
  obtain ⟨r, hr, fix, late, _⟩ := GrowthBary.codegree_exists a positive
  exact ⟨a, k, r, positive, le, exactA, low, term, hr, late, fix,
    obstruction_of_minimal g exactA term low minimal fix,
    rank_obstruction_of_minimal g exactA term low minimal fix⟩

end Shift
end InteriorLR

#print axioms InteriorLR.Shift.rank_obstruction_of_minimal
#print axioms InteriorLR.Shift.tight_descend
