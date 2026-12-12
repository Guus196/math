import InteriorApprox

/-!
Approximate a multiple of any realisable displacement by a lattice
combination of cycles. The error has small height and small slack, with
constants independent of the ambient rank and boundary weights.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Approx
open GrowthBary (InSpan comb comb_lin rhVec rh_comb rh_smul)

theorem comb_bound {ι : Type} {vs : List (ι → Int)} (p : ι) {a : Nat → Int} {L J : Nat}
    (small : ∀ i, i < vs.length → (a i).natAbs ≤ L)
    (unit : ∀ v ∈ vs, (v p).natAbs ≤ J) :
    (comb vs a p).natAbs ≤ vs.length * (L * J) := by
  induction vs generalizing a with
  | nil => simp [comb]
  | cons v vs ih =>
    have head := Nat.mul_le_mul (small 0 (by simp)) (unit v List.mem_cons_self)
    have tail := ih (a := fun i => a (i+1))
      (fun i hi => small (i+1) (by simpa using hi)) (fun w h => unit w (List.mem_cons_of_mem _ h))
    rw [comb, List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ?_ tail)
    rwa [Int.natAbs_mul]

theorem positive_span {vs : List Height} {x : Height} (span : InSpan vs x) :
    ∃ m : Nat, 0 < m ∧ ∃ a : Nat → Int, ∀ p, (m : Int) * x p = comb vs a p := by
  obtain ⟨m, hm, a, eq⟩ := span
  by_cases pos : 0 < m
  · exact ⟨m.toNat, by omega, a, fun p => by rw [show (m.toNat : Int) = m by omega, eq]⟩
  refine ⟨(-m).toNat, by omega, fun j => (-1) * a j + 0 * a j, fun p => ?_⟩
  rw [show ((-m).toNat : Int) = -m by omega, Int.neg_mul, eq, comb_lin]
  omega

theorem cancel_bound {m : Nat} (hm : 0 < m) {d T J : Nat} {z : Int}
    (h : ((m : Int)*z).natAbs ≤ d * (m * T * J)) : z.natAbs ≤ d * T * J := by
  rw [Int.natAbs_mul, Int.natAbs_ofNat, show d * (m * T * J) = m * (d * T * J) by ac_rfl] at h
  exact Nat.le_of_mul_le_mul_left h hm

def err (k D : Nat) (x v : Height) : Height :=
  fun p => (k : Int) * x p - (D : Int) * v p

/-- At most d simple cycle increments suffice. Approximate the
    coefficients, then bound the error in both kinds of coordinates. -/
theorem round {M T : Nat} (hM : 0 < M) (hT : 0 < T)
    {vs : List Height} (size : vs.length ≤ d)
    (steps : ∀ v ∈ vs, ∃ a : Cycle n, v = a.increment)
    {x : Height} (span : InSpan vs x) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ M^d ∧ ∃ v : Height,
      (∀ p, ¬ Interior n p → v p = 0) ∧
      (∀ p, (err k (M*T) x v p).natAbs ≤ d * T) ∧
      (∀ e, (rh (err k (M*T) x v) e).natAbs ≤ d * T * 2) := by
  obtain ⟨m, hm, a, eq⟩ := positive_span span
  have pos : 0 < ((m*T : Nat) : Int) := Int.ofNat_pos.mpr (Nat.mul_pos hm hT)
  obtain ⟨k, hk, upper, w, good⟩ := box hM pos a d
  let c (j : Nat) := (k : Int)*a j + -((m : Int)*(M*T : Nat))*w j
  have small (i : Nat) (hi : i < d) : (c i).natAbs ≤ m*T := by
    have bound := good i hi
    rw [show ((m*T : Nat) : Int).toNat = m*T by omega, Int.natCast_mul, Int.mul_left_comm (M : Int)] at bound
    dsimp only [c]
    rw [Int.natCast_mul, Int.neg_mul, ← Int.sub_eq_add_neg]
    exact bound
  let E := err k (M*T) x (comb vs w)
  have reduce : (fun p => (m : Int) * E p) = comb vs c := by
    funext p
    dsimp only [c, E, err]
    rw [comb_lin, Int.mul_sub, Int.mul_left_comm (m : Int) (k : Int), eq,
      Int.neg_mul, ← Int.sub_eq_add_neg, Int.mul_assoc (m : Int)]
  refine ⟨k, hk, upper, comb vs w, ?_, ?_, ?_⟩
  · intro p outside
    apply GrowthBary.comb_vanish_at
    intro v hv
    obtain ⟨a, rfl⟩ := steps v hv
    exact a.increment_boundary outside
  · intro p
    change (E p).natAbs ≤ d * T
    rw [← Nat.mul_one (d * T)]
    apply cancel_bound hm
    rw [congrFun reduce p]
    refine Nat.le_trans (comb_bound p (L := m*T) (J := 1)
      (fun i h => small i (Nat.lt_of_lt_of_le h size)) ?_) (Nat.mul_le_mul_right _ size)
    intro v hv
    obtain ⟨a, rfl⟩ := steps v hv
    have := cycle_unit a p
    omega
  · intro e
    change (rh E e).natAbs ≤ d * T * 2
    apply cancel_bound hm
    rw [← GrowthBary.rh_smul, reduce, rh_comb]
    have len : (vs.map rhVec).length ≤ d := by simpa using size
    refine Nat.le_trans (comb_bound e (L := m*T) (J := 2)
      (fun i h => small i (Nat.lt_of_lt_of_le h len)) ?_) (Nat.mul_le_mul_right _ len)
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    obtain ⟨a, rfl⟩ := steps v hv
    have := LeanCycles.increment_rh_small a e
    unfold rhVec
    omega

end Approx
end InteriorLR

#print axioms InteriorLR.Approx.round
