import RankSelect

/-!
# KTT 3.3 is equivalent to a degree bound in terms of `c`

Every stretching function `f(t) = c^{tν}_{tλ,tμ}` agrees with a rational polynomial on a
tail (`EhrhartCells.signed_lr_eventual`, all-rank library), so `f(t) = O(t^d)` for some `d`
depending on `b` (`lr_growth_exists`). Hence fixed-`c` finiteness (KTT 3.3, uniformly in the
rank) holds **iff** the growth degree is bounded by a function of `c` alone
(`ktt33_iff_degree_bound`). The direction `⇐` is `ktt33_of_degree_bound` (RankSelect).
-/

namespace LeanCycles

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays

/-- `f(t) ≤ C t^d` for all large `t`. -/
def GrowthDegree (f : Nat → Nat) (d : Nat) : Prop :=
  ∃ C M : Nat, ∀ t, M ≤ t → f t ≤ C * t ^ d

/-- Every LR stretching function has polynomial growth (with a degree depending on `b`). -/
theorem lr_growth_exists {n : Nat} (b : PartitionBoundary n) :
    ∃ d, GrowthDegree (signedStretch b) d := by
  obtain ⟨D, pos, cs, N, law⟩ := signed_lr_eventual b
  refine ⟨cs.length - 1, PolynomialGrowth.coefficientMass cs, N + 1, fun t ht => ?_⟩
  have eq := law t (by omega)
  have bound := PolynomialGrowth.evaluation_bound cs t (by omega)
  rw [eq, Int.natAbs_mul, Int.natAbs_ofNat] at bound
  have D1 : 0 < D.natAbs := Int.natAbs_pos.mpr (by omega)
  calc signedStretch b t = 1 * signedStretch b t := (Nat.one_mul _).symm
    _ ≤ D.natAbs * signedStretch b t := Nat.mul_le_mul_right _ D1
    _ ≤ _ := bound

theorem growth_mono {f : Nat → Nat} {d e : Nat} (le : d ≤ e) (g : GrowthDegree f d) :
    GrowthDegree f e := by
  obtain ⟨C, M, bound⟩ := g
  refine ⟨C, M + 1, fun t ht => ?_⟩
  have first := bound t (by omega)
  have pw : t ^ d ≤ t ^ e := Nat.pow_le_pow_right (by omega) le
  exact Nat.le_trans first (Nat.mul_le_mul_left C pw)

/-- A growth degree of `f`, if `f` has one. -/
noncomputable def degOf (f : Nat → Nat) : Nat := by
  classical
  exact if h : ∃ d, GrowthDegree f d then Classical.choose h else 0

theorem degOf_spec {f : Nat → Nat} (h : ∃ d, GrowthDegree f d) : GrowthDegree f (degOf f) := by
  classical
  unfold degOf
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem le_sum_of_mem : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | [], _, mem => by simp at mem
  | a :: l, x, mem => by
      rw [List.sum_cons]
      rcases List.mem_cons.mp mem with rfl | mem'
      · omega
      · have := le_sum_of_mem mem'
        omega

/-- Finitely many laws at every fixed `c` bound the growth degree by a function of `c`. -/
theorem degree_bound_of_ktt33
    (finite : ∀ c, 1 ≤ c → ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c → ∃ F ∈ laws, ∀ t, signedStretch b t = F t) :
    ∃ g : Nat → Nat, ∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      ∃ C M, ∀ t, M ≤ t → signedStretch b t ≤ C * t ^ g (signedStretch b 1) := by
  classical
  have each : ∀ c, ∃ e : Nat, 1 ≤ c → ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c → GrowthDegree (signedStretch b) e := by
    intro c
    by_cases hc : 1 ≤ c
    · obtain ⟨laws, hlaws⟩ := finite c hc
      refine ⟨(laws.map degOf).sum, fun _ n b base => ?_⟩
      obtain ⟨F, hF, eq⟩ := hlaws n b base
      have fe : signedStretch b = F := funext eq
      have some : ∃ d, GrowthDegree F d := by
        obtain ⟨d, C, M, bound⟩ := lr_growth_exists b
        exact ⟨d, C, M, fun t ht => by rw [← fe]; exact bound t ht⟩
      have le : degOf F ≤ (laws.map degOf).sum := le_sum_of_mem (List.mem_map.mpr ⟨F, hF, rfl⟩)
      rw [fe]
      exact growth_mono le (degOf_spec some)
    · exact ⟨0, fun h => absurd h hc⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice each
  exact ⟨g, fun n b pos => hg (signedStretch b 1) pos n b rfl⟩

/-- **KTT 3.3 ⇔ degree bound.** For LR stretching of arbitrary rank: for every `c ≥ 1` only
finitely many functions `t ↦ c^{tν}_{tλ,tμ}` occur with `c^ν_{λμ} = c`, if and only if the
growth degree is bounded by a function of `c` alone. -/
theorem ktt33_iff_degree_bound :
    (∀ c, 1 ≤ c → ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c → ∃ F ∈ laws, ∀ t, signedStretch b t = F t) ↔
    (∃ g : Nat → Nat, ∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      ∃ C M, ∀ t, M ≤ t → signedStretch b t ≤ C * t ^ g (signedStretch b 1)) := by
  constructor
  · exact degree_bound_of_ktt33
  · intro bound c hc
    obtain ⟨g, degree⟩ := bound
    exact ktt33_of_degree_bound g degree c hc

end LeanCycles

#print axioms LeanCycles.lr_growth_exists
#print axioms LeanCycles.degree_bound_of_ktt33
#print axioms LeanCycles.ktt33_iff_degree_bound
