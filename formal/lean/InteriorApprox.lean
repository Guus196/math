import InteriorBasis

/-!
A finite simultaneous approximation argument over the integers. Only d
coordinates are used in each pigeonhole step, even in arbitrarily high rank.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Approx

def digits {ι : Type} (M : Nat) (v : ι → Nat) : List ι → Nat
  | [] => 0
  | p :: ps => v p + M * digits M v ps

theorem digits_lt {ι : Type} {M : Nat} {v : ι → Nat} (bound : ∀ i, v i < M)
    (ps : List ι) : digits M v ps < M ^ ps.length := by
  induction ps with
  | nil => simp [digits]
  | cons p ps ih =>
    have step := Nat.mul_le_mul_left M (show digits M v ps + 1 ≤ M ^ ps.length from ih)
    rw [Nat.mul_add, Nat.mul_one] at step
    rw [digits, List.length_cons, Nat.pow_succ, Nat.mul_comm (M ^ ps.length)]
    have := bound p
    omega

theorem digits_eq {ι : Type} {M : Nat} {v w : ι → Nat} (a : ∀ i, v i < M)
    (b : ∀ i, w i < M) (ps : List ι) (eq : digits M v ps = digits M w ps) :
    ∀ p ∈ ps, v p = w p := by
  induction ps with
  | nil => simp
  | cons q ps ih =>
    rw [digits, digits] at eq
    have low := congrArg (· % M) eq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a q), Nat.mod_eq_of_lt (b q)] at low
    rw [low] at eq
    have high := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt (a q)) (Nat.add_left_cancel eq)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | m
    · exact low
    · exact ih high p m

theorem collision {K : Nat} (f : Fin (K+1) → Fin K) :
    ∃ i j, i.val < j.val ∧ f i = f j := by
  apply Classical.byContradiction
  intro no
  have inj : ∀ i j, f i = f j → i = j := by
    intro i j eq
    have h : ¬ i.val < j.val := fun h => no ⟨i, j, h, eq⟩
    have g : ¬ j.val < i.val := fun g => no ⟨j, i, g, eq.symm⟩
    exact Fin.ext (by omega)
  have := AllCPositivity.count_le_of_injection f inj
    (HiveDichotomy.fin_count (K+1)) (HiveDichotomy.fin_count K)
  omega

def slot (M : Nat) (L x : Int) := (x % ((M : Int)*L) / L).toNat

theorem slot_lt {M : Nat} (hM : 0 < M) {L : Int} (hL : 0 < L) (x : Int) :
    slot M L x < M := by
  have div := Int.emod_lt_of_pos x (Int.mul_pos (Int.ofNat_pos.mpr hM) hL)
  have lt := Int.ediv_lt_of_lt_mul hL div
  unfold slot
  omega

theorem near {M : Nat} (hM : 0 < M) {L x y : Int} (hL : 0 < L)
    (same : slot M L x = slot M L y) :
    (x - y - (M : Int)*L*(x / ((M : Int)*L) - y / ((M : Int)*L))).natAbs ≤ L.toNat := by
  let D := (M : Int)*L
  have hd : 0 < D := Int.mul_pos (by omega) hL
  have left := Int.ediv_nonneg (Int.emod_nonneg x (Int.ne_of_gt hd)) (Int.le_of_lt hL)
  have right := Int.ediv_nonneg (Int.emod_nonneg y (Int.ne_of_gt hd)) (Int.le_of_lt hL)
  change (x % D / L).toNat = (y % D / L).toNat at same
  have eq : x % D / L = y % D / L := by omega
  have px := Int.ediv_add_emod (x % D) L
  have py := Int.ediv_add_emod (y % D) L
  rw [eq] at px
  have := Int.emod_nonneg (x % D) (Int.ne_of_gt hL)
  have := Int.emod_nonneg (y % D) (Int.ne_of_gt hL)
  have := Int.emod_lt_of_pos (x % D) hL
  have := Int.emod_lt_of_pos (y % D) hL
  have := Int.ediv_add_emod x D
  have := Int.ediv_add_emod y D
  change (x - y - D*(x / D - y / D)).natAbs ≤ L.toNat
  rw [Int.mul_sub]
  omega

/-- Among the first M^d positive multiples, one reduces to a signed
    error ≤ L modulo ML in every coordinate. -/
theorem box {M : Nat} (hM : 0 < M) {L : Int} (hL : 0 < L) (a : Nat → Int) (d : Nat) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ M^d ∧ ∃ w : Nat → Int, ∀ j, j < d →
      ((k : Int) * a j - (M : Int) * L * w j).natAbs ≤ L.toNat := by
  let v (i : Fin (M^d+1)) (j : Nat) := slot M L ((i.val : Int)*a j)
  have bounded (i : Fin (M^d+1)) (j : Nat) : v i j < M := slot_lt hM hL _
  let f (i : Fin (M^d+1)) : Fin (M^d) :=
    ⟨digits M (v i) (List.range d), by simpa using digits_lt (bounded i) (List.range d)⟩
  obtain ⟨l, r, lt, eq⟩ := collision f
  refine ⟨r.val - l.val, by omega, by omega,
    fun j => (r.val : Int)*a j / ((M : Int)*L) - (l.val : Int)*a j / ((M : Int)*L), ?_⟩
  intro j hj
  have same := digits_eq (bounded r) (bounded l) (List.range d)
    (congrArg Fin.val eq.symm) j (List.mem_range.mpr hj)
  rw [show ((r.val - l.val : Nat) : Int) = (r.val : Int) - l.val by omega, Int.sub_mul]
  exact near hM hL same

end Approx
end InteriorLR

#print axioms InteriorLR.Approx.box
