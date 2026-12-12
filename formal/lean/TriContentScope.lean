import TriContentLaw

/-!
# Day 12 · scope of the three-part family

* `WideTriContent.three_parts`: if `ν/λ` has at least four nonempty rows and `m2 ≥ 1`,
  then `λ`, `μ` and `ν` each have at least three nonzero parts (`λ_2, μ_2, ν_2 ≥ 1`,
  zero-based). So these instances lie outside every family in which `λ` or `μ` has at
  most two nonzero parts.
* `tri_content_degree`: if moreover `m1 > m2`, the top coefficient of the certificate is
  at least `1`, so the stretching polynomial has degree exactly `2k + 1`.
* `tri_content_ktt`: KTT monomial positivity for every member of the family with `c ≥ 1`,
  whatever the number of nonempty rows.
-/

namespace Day12Sign

open GeneralLR TwoLetter TwoLetterStretch
open HiveFlowTransport (Partition PartitionBoundary)
open SchurBridge (partD lamL nuL)
open LeanSigns (cntNE nonemptyRows inn_base out_base partD_anti evalNat fact signed_at_one)

theorem cntNE_le (S : Skew) : ∀ m, cntNE S m ≤ m
  | 0 => Nat.le_refl 0
  | m + 1 => by
    have ih := cntNE_le S m
    show cntNE S m + (if S.inn m < S.out m then 1 else 0) ≤ m + 1
    split <;> omega

/-- More than three nonempty rows: some nonempty row has index at least `3`. -/
theorem exists_late_row (S : Skew) :
    ∀ m, 4 ≤ cntNE S m → ∃ i, 3 ≤ i ∧ i < m ∧ S.inn i < S.out i
  | 0, h => by
    have : cntNE S 0 = 0 := rfl
    omega
  | m + 1, h => by
    by_cases hc : 4 ≤ cntNE S m
    · obtain ⟨i, h1, h2, h3⟩ := exists_late_row S m hc
      exact ⟨i, h1, by omega, h3⟩
    · have h' : 4 ≤ cntNE S m + (if S.inn m < S.out m then 1 else 0) := h
      by_cases hm : S.inn m < S.out m
      · have le := cntNE_le S m
        rw [if_pos hm] at h'
        exact ⟨m, by omega, by omega, hm⟩
      · rw [if_neg hm] at h'
        omega

theorem partD_anti_le {n : Nat} (p : Partition n) (i : Nat) : ∀ d, partD p (i + d) ≤ partD p i
  | 0 => Nat.le_refl _
  | d + 1 => Nat.le_trans (partD_anti p (i + d)) (partD_anti_le p i d)

/-- **Outside the two-part families.** -/
theorem WideTriContent.three_parts {n m1 m2 : Nat} {b : PartitionBoundary n}
    (h : WideTriContent m1 m2 b) (hr : 4 ≤ nonemptyRows b) (hm : 1 ≤ m2) :
    1 ≤ partD b.lambda 2 ∧ 1 ≤ partD b.mu 2 ∧ 1 ≤ partD b.nu 2 := by
  obtain ⟨i, h3, _, hlt⟩ := exists_late_row _ n hr
  rw [inn_base, out_base] at hlt
  have s := h.strip (i - 1)
  rw [show i - 1 + 1 = i by omega] at s
  have a := partD_anti_le b.lambda 2 (i - 1 - 2)
  rw [show 2 + (i - 1 - 2) = i - 1 by omega] at a
  have c2 := h.contained 2
  refine ⟨by omega, ?_, by omega⟩
  rw [h.mu_two]
  exact hm

/-- **Degree exactly `2k + 1`** when `m1 > m2 ≥ 1`: the top coefficient is positive. -/
theorem tri_content_degree (m1 m2 k : Nat) (h12 : m2 < m1) (h2 : 1 ≤ m2) :
    1 ≤ (triCoeffs m1 m2 k).getD (2 * k + 1) 0 := by
  rw [top_triCoeffs]
  exact Nat.mul_pos (Nat.pow_pos h2) (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))

/-- **Summary endpoint.** On a wide horizontal strip with `k + 4` nonempty rows and content
`(μ0, m1, m2)`, `m1 > m2 ≥ 1`: `λ`, `μ`, `ν` have at least three nonzero parts, `c ≥ 1`,
and `(k+2)! (k+1)! · c^{tν}_{tλ,tμ}` is a polynomial in `t` of degree exactly `2k + 3`
with natural-number monomial coefficients. -/
theorem tri_content_beyond {n k m1 m2 : Nat} (b : PartitionBoundary n)
    (h : WideTriContent m1 m2 b) (hp : nonemptyRows b = k + 4) (h12 : m2 < m1)
    (h2 : 1 ≤ m2) :
    (1 ≤ partD b.lambda 2 ∧ 1 ≤ partD b.mu 2 ∧ 1 ≤ partD b.nu 2) ∧
      1 ≤ signedMultiplicity b ∧
      ∃ cs : List Nat, cs.length = 2 * (k + 1) + 2 ∧ 1 ≤ cs.getD (2 * (k + 1) + 1) 0 ∧
        ∀ t : Nat, fact (k + 2) * fact (k + 1) * EhrhartCells.signedStretch b t =
          evalNat cs t := by
  have hp' : nonemptyRows b = (k + 1) + 3 := hp
  obtain ⟨c1, _, len, _, cert⟩ := tri_content_positivity b h hp'
  exact ⟨h.three_parts (by omega) h2, c1, triCoeffs m1 m2 (k + 1), len,
    tri_content_degree m1 m2 (k + 1) h12 h2, cert⟩

theorem gt2_zero (A B : Nat) : gt2 0 A B = if A = 0 ∧ B = 0 then 1 else 0 := rfl

theorem fact_pos' : ∀ k, 1 ≤ fact k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_pos (Nat.succ_pos k) (fact_pos' k)

/-- **KTT monomial positivity on the whole family.** Every boundary with
`WideTriContent m1 m2 b` and `c^ν_{λμ} ≥ 1`, with any number of nonempty rows, has
`D · c^{tν}_{tλ,tμ} = Σ_i cs_i t^i` for all `t`, with `D ≥ 1` and natural-number `cs`.
With at most two nonempty rows, `c ≥ 1` forces `c^{tν}_{tλ,tμ} = 1` for all `t`. -/
theorem tri_content_ktt {n m1 m2 : Nat} (b : PartitionBoundary n)
    (h : WideTriContent m1 m2 b) (hc : 1 ≤ signedMultiplicity b) :
    ∃ D : Nat, 1 ≤ D ∧ ∃ cs : List Nat, ∀ t : Nat,
      D * EhrhartCells.signedStretch b t = evalNat cs t := by
  rcases Nat.lt_or_ge (nonemptyRows b) 3 with hr | hr
  · have one : ∀ t, EhrhartCells.signedStretch b t = 1 := by
      intro t
      have law1 := tri_content_stretch b h 1
      rw [signed_at_one] at law1
      have law := tri_content_stretch b h t
      have e : nonemptyRows b - 1 = 0 ∨ nonemptyRows b - 1 = 1 := by omega
      rcases e with e | e
      · rw [e, gt2_zero] at law law1
        by_cases hh : 1 * m1 = 0 ∧ 1 * m2 = 0
        · have h1 : m1 = 0 := by
            have := hh.1
            omega
          have h2 : m2 = 0 := by
            have := hh.2
            omega
          have ht : t * m1 = 0 ∧ t * m2 = 0 := by
            rw [h1, h2, Nat.mul_zero]
            exact ⟨rfl, rfl⟩
          rw [if_pos ht] at law
          exact law
        · rw [if_neg hh] at law1
          omega
      · rw [e, gt2_one] at law law1
        by_cases hh : 1 * m2 = 0
        · have h2 : m2 = 0 := by omega
          have ht : t * m2 = 0 := by rw [h2, Nat.mul_zero]
          rw [if_pos ht] at law
          exact law
        · rw [if_neg hh] at law1
          omega
    refine ⟨1, Nat.le_refl 1, [1], fun t => ?_⟩
    have := one t
    simp only [evalNat]
    omega
  · obtain ⟨k, hk⟩ : ∃ k, nonemptyRows b = k + 3 := ⟨nonemptyRows b - 3, by omega⟩
    obtain ⟨_, _, _, _, cert⟩ := tri_content_positivity b h hk
    exact ⟨fact (k + 1) * fact k, Nat.mul_pos (fact_pos' _) (fact_pos' _), triCoeffs m1 m2 k,
      cert⟩

end Day12Sign

#print axioms Day12Sign.tri_content_ktt
#print axioms Day12Sign.exists_late_row
#print axioms Day12Sign.WideTriContent.three_parts
#print axioms Day12Sign.tri_content_degree
#print axioms Day12Sign.tri_content_beyond
