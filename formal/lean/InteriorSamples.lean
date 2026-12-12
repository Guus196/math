import InteriorCover
import InteriorLate

/-!
For a growth bound d and a lower bound r≥1 on codegree, at most d-r
extra samples after the multiplicity are needed. The list of candidates
is computed by a shifted Newton sum with a fully explicit finite range.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Samples
variable {r c : Nat}

theorem diff_local (a f : Nat → Int) (k t : Nat)
    (same : ∀ i, t ≤ i → i ≤ t+k → a i = f i) :
    diffIter k a t = diffIter k f t := by
  induction k generalizing t with
  | zero => exact same t (Nat.le_refl _) (by omega)
  | succ k ih =>
    rw [diff_succ, diff_succ, ih (t+1) (fun i l u => same i (by omega) (by omega)),
      ih t (fun i l u => same i l (by omega))]

def input (c r : Nat) (v : Nat → Nat) (i : Nat) : Int :=
  if i+1 < r then 0 else if i+1 = r then 1 else if i = r then c else v (i-r-1)

def law (c d r : Nat) (v : Nat → Nat) (t : Nat) : Nat :=
  (nsum (d+1) (fun k => (binom (t+(r-1)) k : Int) *
    diffIter k (input c r v) 0)).toNat

theorem input_agrees (base : signedStretch b 1 = c) (hc : 1 ≤ c)
    (hr : 1 ≤ r) (late : Late b r) (v : Nat → Nat)
    (data : ∀ i, i < d-r → v i = signedStretch b (i+2)) (j : Nat)
    {i : Nat} (hi : i ≤ d) :
    input c r v i = offset b j (-((r-1 : Nat) : Int)) i := by
  have pos : 1 ≤ signedStretch b 1 := by omega
  unfold input offset
  split
  · next h =>
      let u := r-1-i
      have hu : 0 < u := by dsimp only [u]; omega
      rw [show (i : Int) + -((r-1 : Nat) : Int) = -(u : Int) by dsimp only [u]; omega,
        extension_neg b j hu, late.empty pos hu (by dsimp only [u]; omega),
        Int.natCast_zero, Int.mul_zero]
  · split
    · rw [show (i : Int) + -((r-1 : Nat) : Int) = 0 by omega, extension_zero]
    · split
      · rw [show (i : Int) + -((r-1 : Nat) : Int) = ((1 : Nat) : Int) by omega,
          extension_nat, base]
      · rw [show (i : Int) + -((r-1 : Nat) : Int) = ((i-r-1+2 : Nat) : Int) by omega,
          extension_nat, data (i-r-1) (by omega)]

/-- A common lower bound on codegree suffices, even if neither degree
    nor codegree is given exactly. -/
theorem reconstruct (base : signedStretch b 1 = c) (hc : 1 ≤ c)
    (growth : GrowthDegree (signedStretch b) d) (hr : 1 ≤ r) (late : Late b r)
    (v : Nat → Nat) (data : ∀ i, i < d-r → v i = signedStretch b (i+2)) :
    ∀ t, signedStretch b t = law c d r v t := by
  intro t
  have pos : 1 ≤ signedStretch b 1 := by omega
  obtain ⟨j, degree⟩ := exact_degree_exists pos
  let g := offset b j (-((r-1 : Nat) : Int))
  have z : ∀ t, diffIter (d+1) g t = 0 := diffIter_vanish (offset_diff_zero pos degree _)
    (d+1) (Nat.succ_le_succ (degree.2 _ growth))
  have value : g (t+(r-1)) = (signedStretch b t : Int) := by
    dsimp only [g, offset]
    rw [show ((t + (r-1) : Nat) : Int) + -((r-1 : Nat) : Int) = (t : Int) by omega,
      extension_nat]
  have result : (signedStretch b t : Int) = nsum (d+1) (fun k =>
      (binom (t+(r-1)) k : Int) * diffIter k (input c r v) 0) := by
    rw [← value, newton_trunc z]
    apply nsum_congr
    intro k hk
    rw [diff_local (input c r v) g k 0
      (fun i _ h => input_agrees base hc hr late v data j (by omega))]
  unfold law
  rw [← result]
  omega

theorem agree {n' : Nat} {b' : PartitionBoundary n'}
    (base : signedStretch b 1 = c) (base' : signedStretch b' 1 = c) (hc : 1 ≤ c)
    (growth : GrowthDegree (signedStretch b) d) (growth' : GrowthDegree (signedStretch b') d)
    (hr : 1 ≤ r) (late : Late b r) (late' : Late b' r)
    (same : ∀ t, 2 ≤ t → t ≤ d-r+1 → signedStretch b t = signedStretch b' t) :
    ∀ t, signedStretch b t = signedStretch b' t := by
  intro t
  let v (i : Nat) := signedStretch b (i+2)
  exact (reconstruct base hc growth hr late v (fun _ _ => rfl) t).trans
    (reconstruct base' hc growth' hr late' v (fun i hi => same (i+2) (by omega) (by omega)) t).symm

def tables (M : Nat) : Nat → List (Nat → Nat)
  | 0 => [fun _ => 0]
  | i+1 => (tables M i).flatMap (fun f =>
      (List.range M).map (fun a j => if j = i then a else f j))

theorem tables_length (M i : Nat) : (tables M i).length = M^i := by
  induction i with
  | zero => simp [tables]
  | succ i ih =>
    simp [tables, List.length_flatMap, List.map_const', ih, Nat.pow_succ]

theorem tables_cover {M : Nat} (f : Nat → Nat) (i : Nat)
    (small : ∀ j, j < i → f j < M) :
    ∃ v ∈ tables M i, ∀ j, j < i → v j = f j := by
  induction i with
  | zero => exact ⟨_, List.mem_cons_self, fun j h => absurd h (Nat.not_lt_zero _)⟩
  | succ i ih =>
    obtain ⟨v, mem, eq⟩ := ih (fun j hj => small j (by omega))
    refine ⟨_, List.mem_flatMap.mpr ⟨v, mem, List.mem_map.mpr
      ⟨f i, List.mem_range.mpr (small i (by omega)), rfl⟩⟩, ?_⟩
    intro j hj
    by_cases h : j = i
    · simp [h]
    · simp [h, eq j (by omega)]

def alphabet (c d r : Nat) : Nat := ((2*d+1)^d*(d-r+1))^d * c + 1

/-- This candidate list is executable. Some entries can be extraneous
    or equal, so its length only bounds the number of distinct laws. -/
def candidates (c d r : Nat) : List (Nat → Nat) :=
  (tables (alphabet c d r) (d-r)).map (law c d r)

theorem candidates_length (c d r : Nat) :
    (candidates c d r).length = (((2*d+1)^d*(d-r+1))^d*c+1)^(d-r) := by
  rw [candidates, List.length_map, tables_length]
  rfl

theorem candidates_cover (base : signedStretch b 1 = c) (hc : 1 ≤ c)
    (growth : GrowthDegree (signedStretch b) d) (hr : 1 ≤ r) (late : Late b r) :
    ∃ F ∈ candidates c d r, ∀ t, signedStretch b t = F t := by
  have small (i : Nat) (hi : i < d-r) : signedStretch b (i+2) < alphabet c d r := by
    have le := linear_cover (t := i+2) (by omega : 1 ≤ signedStretch b 1) growth (by omega)
    rw [base] at le
    exact Nat.lt_succ_of_le (Nat.le_trans le (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)))
  obtain ⟨v, mem, data⟩ := tables_cover (fun i => signedStretch b (i+2)) _ small
  exact ⟨_, List.mem_map.mpr ⟨v, mem, rfl⟩, reconstruct base hc growth hr late v data⟩

end Samples
end InteriorLR

#print axioms InteriorLR.Samples.reconstruct
#print axioms InteriorLR.Samples.agree
#print axioms InteriorLR.Samples.candidates_length
#print axioms InteriorLR.Samples.candidates_cover
