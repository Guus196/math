import InteriorCorner
import InteriorSamples

/-!
Degree-preserving shifts descend to smaller positive multiplicities.
This reduces possible counterexamples to a family with no such shift.
The reduction is not by itself a bound on that family.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Shift

variable {b' : PartitionBoundary n} {A : Height} {s : Nat}

theorem singleton {α : Type} (x : α) (unique : ∀ y, y = x) : HasCount α 1 :=
  ⟨[x], by simp, fun y => List.mem_singleton.mpr (unique y), rfl⟩

theorem sub_singleton {α : Type} (count : HasCount α 1) (x y : α) : x = y := by
  obtain ⟨xs, _, all, len⟩ := count
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp len
  exact (List.mem_singleton.mp (all x)).trans (List.mem_singleton.mp (all y)).symm

/-- A cut exposing a single base hive exposes only its multiples at
    every scale. The input of Fulton is the translated LR boundary. -/
theorem one_survivor (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    (X : Fiber n (boundaryHeight b) 1) (above : Holds (n := n) A 1 X.val)
    (only : ∀ Y : Fiber n (boundaryHeight b) 1, Holds (n := n) A 1 Y.val → Y = X)
    (t : Nat) (Y : Fiber n (boundaryHeight b) t) (keep : Holds (n := n) A t Y.val) :
    Y = GrowthBary.scaleHive t X := by
  have one : signedMultiplicity b' = 1 := by
    rw [← stretch_one]
    exact count_unique (section_count ok rim 1)
      (singleton ⟨X, above⟩ (fun Z => Subtype.ext (only _ Z.property)))
  have count := section_count ok rim t
  rw [GrowthBary.fulton_all_ranks b' one t] at count
  have scaled : Holds (n := n) A t (GrowthBary.scaleHive t X).val := by
    intro e dom
    change (t : Int)*rh A e ≤ rh (fun p => (t : Int)*X.val p) e
    rw [GrowthBary.rh_smul]
    have h := above e dom
    rw [Int.natCast_one, Int.one_mul] at h
    exact Int.mul_le_mul_of_nonneg_left h (Int.ofNat_nonneg _)
  exact congrArg Subtype.val (sub_singleton count ⟨Y, keep⟩ ⟨_, scaled⟩)

def Descent (b b' : PartitionBoundary n) : Prop :=
  ∃ A : Height, Feasible n A ∧ HasPartitionBoundary (rimMinus b A) b' ∧
    (∃ X : Fiber n (boundaryHeight b) 1, Holds (n := n) A 1 X.val) ∧
    (∃ Z : Fiber n (boundaryHeight b) 1, ¬Holds (n := n) A 1 Z.val) ∧
    ∃ (s : Nat) (Y : Fiber n (boundaryHeight b) s), Holds (n := n) A (s+1) Y.val

def Reduced (b : PartitionBoundary n) : Prop := ∀ b', ¬Descent b b'

theorem descent_effect (h : Descent b b') :
    1 ≤ signedStretch b' 1 ∧ signedStretch b' 1 < signedStretch b 1 ∧
    (∀ t, signedStretch b' t ≤ signedStretch b t) ∧
    ∀ d, GrowthDegree (signedStretch b) d ↔ GrowthDegree (signedStretch b') d := by
  obtain ⟨_, ok, rim, ⟨X, above⟩, ⟨Z, below⟩, s, Y, margin⟩ := h
  exact ⟨(count_pos_iff (section_count ok rim 1)).mpr ⟨⟨X, above⟩⟩,
    strict_loss ok rim (X := Z) below, subcount ok rim, degree_iff ok rim Y margin⟩

/-- Every boundary has the very same degree as a reduced boundary
    of no greater positive multiplicity in its own rank. -/
theorem reduce (pos : 1 ≤ signedStretch b 1) :
    ∃ a : PartitionBoundary n, Reduced a ∧ 1 ≤ signedStretch a 1 ∧
      (∀ t, signedStretch a t ≤ signedStretch b t) ∧
      ∀ d, GrowthDegree (signedStretch b) d ↔ GrowthDegree (signedStretch a) d := by
  let Q (c : Nat) := ∃ a : PartitionBoundary n, signedStretch a 1 = c ∧
    1 ≤ signedStretch a 1 ∧ (∀ t, signedStretch a t ≤ signedStretch b t) ∧
    ∀ d, GrowthDegree (signedStretch b) d ↔ GrowthDegree (signedStretch a) d
  obtain ⟨c, ⟨a, value, positive, counts, degree⟩, least⟩ := GrowthBary.exists_least (P := Q)
    ⟨_, b, rfl, pos, fun _ => Nat.le_refl _, fun _ => Iff.rfl⟩
  refine ⟨a, fun b' h => ?_, positive, counts, degree⟩
  obtain ⟨good, less, le, eq⟩ := descent_effect h
  have := least (signedStretch b' 1) ⟨b', rfl, good,
    fun t => Nat.le_trans (le t) (counts t), fun d => (degree d).trans (eq d)⟩
  omega

theorem reduce_degree (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d) :
    ∃ a : PartitionBoundary n, Reduced a ∧ 1 ≤ signedStretch a 1 ∧
      signedStretch a 1 ≤ signedStretch b 1 ∧ ExactDegree a d := by
  obtain ⟨a, red, good, le, eq⟩ := reduce pos
  exact ⟨a, red, good, le _, (eq _).mp degree.1, fun j h => degree.2 j ((eq j).mpr h)⟩

theorem reduced_laws (c D : Nat) (hc : 1 ≤ c)
    (small : ∀ (n : Nat) (a : PartitionBoundary n), Reduced a → 1 ≤ signedStretch a 1 →
      signedStretch a 1 ≤ c → GrowthDegree (signedStretch a) D)
    (base : signedStretch b 1 = c) :
    ∃ F ∈ Samples.candidates c D 1, ∀ t, signedStretch b t = F t := by
  obtain ⟨a, red, good, le, eq⟩ := reduce (by omega : 1 ≤ signedStretch b 1)
  exact Samples.candidates_cover base hc ((eq D).mpr (small n a red good
    (by have := le 1; omega))) (Nat.le_refl _) (fun _ h _ => h)

end Shift

namespace Corner

theorem reduction (hn : 2 ≤ n) (X Z : Fiber n (boundaryHeight b) 1)
    (openCorner : 1 ≤ rh X.val edge) (flat : rh Z.val edge = 0)
    {s : Nat} (Y : Fiber n (boundaryHeight b) s) (large : (s : Int) < rh Y.val edge) :
    ∃ b' : PartitionBoundary n, Shift.Descent b b' := by
  obtain ⟨a, z⟩ := drops hn X openCorner
  exact ⟨trim b hn a z, pattern, feasible n, cut_rim hn a z,
    ⟨X, (holds_iff hn X 1).mpr openCorner⟩,
    ⟨Z, fun h => by have := (holds_iff hn Z 1).mp h; omega⟩,
    s, Y, (holds_iff hn Y _).mpr (by omega)⟩

/-- A mixed corner in a reduced boundary has width at most one, even
    when measured using every dilation, without an integrality hypothesis. -/
theorem reduced_width (red : Shift.Reduced b) (hn : 2 ≤ n)
    (X Z : Fiber n (boundaryHeight b) 1)
    (openCorner : 1 ≤ rh X.val edge) (flat : rh Z.val edge = 0)
    (s : Nat) (Y : Fiber n (boundaryHeight b) s) : rh Y.val edge ≤ (s : Int) := by
  apply Int.le_of_not_gt
  intro large
  obtain ⟨b', cut⟩ := reduction hn X Z openCorner flat Y large
  exact red b' cut

theorem singleton_corner (hn : 2 ≤ n)
    (X : Fiber n (boundaryHeight b) 1) (openCorner : 1 ≤ rh X.val edge)
    (only : ∀ Z : Fiber n (boundaryHeight b) 1, 1 ≤ rh Z.val edge → Z = X)
    (t : Nat) (Y : Fiber n (boundaryHeight b) t) (large : (t : Int) ≤ rh Y.val edge) :
    Y = GrowthBary.scaleHive t X := by
  obtain ⟨a, z⟩ := drops hn X openCorner
  exact Shift.one_survivor (feasible n) (cut_rim hn a z) X ((holds_iff hn X 1).mpr openCorner)
    (fun Z h => only Z ((holds_iff hn Z 1).mp h)) t Y ((holds_iff hn Y t).mpr large)

end Corner
end InteriorLR

#print axioms InteriorLR.Shift.one_survivor
#print axioms InteriorLR.Shift.descent_effect
#print axioms InteriorLR.Shift.reduce_degree
#print axioms InteriorLR.Shift.reduced_laws
#print axioms InteriorLR.Corner.reduction
#print axioms InteriorLR.Corner.reduced_width
#print axioms InteriorLR.Corner.singleton_corner
