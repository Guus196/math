import UniformTwoRow

/-!
# Discrete rank compression for two-part `μ`

Every stretching function `t ↦ c^{tν}_{tλ,tμ}` with `μ_i = 0` for `i ≥ 2` and
`c = c^ν_{λμ} ≥ 1`, of any rank `n`, is the counting function `t ↦ #Sol m (t a) (t M)`
of a prefix model with **at most `c + 2` rows**, all widths positive
(`two_letter_rank_compression`). Degenerate data are replaced by the empty model
(`m = 0`, one solution at every scale).
-/

namespace LeanUniform

open HiveFlowTransport (PartitionBoundary)
open SchurBridge (partD)
open LatticeLaws (CountOf exists_of_count)

/-- The model with no rows has exactly one solution, `P = 0`. -/
theorem empty_count (g : Nat → Int) : CountOf (Sol 0 g 0) 1 := by
  refine ⟨[fun _ => 0], List.nodup_cons.mpr ⟨(fun h => nomatch h), List.nodup_nil⟩,
    fun P => ⟨fun h => ?_, fun h => ?_⟩, rfl⟩
  · have e : P = fun _ => 0 := funext fun i => h.top i (Nat.zero_le i)
    rw [e]
    exact List.mem_singleton.mpr rfl
  · rw [List.mem_singleton.mp h]
    exact ⟨rfl, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩

/-- **Discrete rank compression.** For `μ` with at most two nonzero parts and
`c^ν_{λμ} ≥ 1`, in any rank, the actual stretching function is the counting function of a
prefix model with at most `c^ν_{λμ} + 2` rows of positive width. -/
theorem two_letter_rank_compression {n : Nat} (b : PartitionBoundary n)
    (hmu : ∀ i, 2 ≤ i → partD b.mu i = 0) (hc : 1 ≤ EhrhartCells.signedStretch b 1) :
    ∃ (m : Nat) (a : Nat → Int) (M : Int), m ≤ EhrhartCells.signedStretch b 1 + 2 ∧
      (∀ i, i < m → 1 ≤ a i) ∧
      ∀ t, CountOf (Sol m (sc t a) ((t : Int) * M)) (EhrhartCells.signedStretch b t) := by
  obtain ⟨f, M, hcount⟩ := two_letter_count b hmu hc
  have one := hcount 1
  rw [sc_one, sc_one_mul] at one
  obtain ⟨P₁, hP₁⟩ := exists_of_count one (by omega)
  obtain ⟨m, a, pos, hiff⟩ := compress n f M hP₁.width_nonneg
  have hm : ∀ t, CountOf (Sol m (sc t a) ((t : Int) * M)) (EhrhartCells.signedStretch b t) :=
    fun t => (hiff t _).mp (hcount t)
  have one' := hm 1
  rw [sc_one, sc_one_mul] at one'
  obtain ⟨Q₁, hQ₁⟩ := exists_of_count one' (by omega)
  by_cases deg : Degenerate m a M
  · refine ⟨0, fun _ => 1, 0, by omega, fun i hi => absurd hi (Nat.not_lt_zero i), fun t => ?_⟩
    have e1 := countOf_unique (hm t) (deg_count_one deg hQ₁ t)
    rw [e1, Int.mul_zero]
    exact empty_count _
  · have hM : M ≠ 0 := fun e => deg (Or.inl e)
    have nd : ∀ j, j < m → M + a j < pre a m := by
      intro j hj
      apply Classical.byContradiction
      intro hn
      exact deg (Or.inr ⟨j, hj, by omega⟩)
    obtain ⟨M0, M2⟩ := hQ₁.top_le
    have le := many_solutions pos (by omega) M2 nd one'
    exact ⟨m, a, M, by omega, pos, hm⟩

end LeanUniform

#print axioms LeanUniform.empty_count
#print axioms LeanUniform.two_letter_rank_compression
