import KTTEquivalence
import PolyBound

/-!
# KTT 3.3 as an exact degree bound

`LeanCycles.ktt33_iff_degree_bound` (overnight round `lean-cycles`, compiled here
unchanged) shows that fixed-`c` finiteness (KTT 3.3, uniformly in the rank) is equivalent
to a growth bound `f(t) ≤ C t^{g(c)}` on a tail. With the degree certificate
`signed_lr_degree_iff`, the right-hand side becomes an exact statement about the
polynomial itself: `D·f` is, at every natural scale, one integer polynomial with at most
`g(c) + 1` coefficients and constant term `D`.

The counting bound `stretch_le_pow` bounds the growth degree by
`tri (n - 1) = (n - 1)(n - 2)/2` in rank `n` (`lr_growth_degree_le`). With
`LeanCycles.lr_finite_laws_bounded_degree` this gives fixed-`c` finiteness for all
boundaries of rank at most `N`, for every `N` (`lr_finite_laws_bounded_rank`). KTT 3.3 asks
for the same uniformly in the rank.
-/

namespace EhrhartCells.Poly

open HiveFlowTransport GeneralLR PolynomialGrowth

/-- Growth degree in the sense of `lean-cycles` is exact degree, for positive
    multiplicity. -/
theorem growthDegree_iff {n : Nat} (b : PartitionBoundary n)
    (positive : 0 < signedMultiplicity b) (d : Nat) :
    LeanCycles.GrowthDegree (signedStretch b) d ↔
      ∃ D : Int, 0 < D ∧ ∃ coefficients : List Int, coefficients.length ≤ d + 1 ∧
        (∀ t : Nat, evaluate coefficients t = D * (signedStretch b t : Int)) ∧
          evaluate coefficients 0 = D :=
  signed_lr_degree_iff b positive d

/-- **KTT 3.3 ⇔ an exact degree bound by `c`.** For LR stretching of arbitrary rank: for
    every `c ≥ 1` only finitely many functions `t ↦ c^{tν}_{tλ,tμ}` occur with
    `c^ν_{λμ} = c`, if and only if there is `g` such that every such stretch is, at every
    natural scale, `1/D` times one integer polynomial with at most `g(c) + 1` coefficients
    and constant term `D`. -/
theorem ktt33_iff_exact_degree_bound :
    (∀ c, 1 ≤ c → ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c → ∃ F ∈ laws, ∀ t, signedStretch b t = F t) ↔
    (∃ g : Nat → Nat, ∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      ∃ D : Int, 0 < D ∧ ∃ coefficients : List Int,
        coefficients.length ≤ g (signedStretch b 1) + 1 ∧
        (∀ t : Nat, evaluate coefficients t = D * (signedStretch b t : Int)) ∧
          evaluate coefficients 0 = D) := by
  rw [LeanCycles.ktt33_iff_degree_bound]
  constructor
  · rintro ⟨g, bound⟩
    refine ⟨g, fun n b pos => ?_⟩
    have positive : 0 < signedMultiplicity b := by rw [← stretch_one b]; omega
    exact (signed_lr_degree_iff b positive _).mp (bound n b pos)
  · rintro ⟨g, exact⟩
    refine ⟨g, fun n b pos => ?_⟩
    have positive : 0 < signedMultiplicity b := by rw [← stretch_one b]; omega
    exact (signed_lr_degree_iff b positive _).mpr (exact n b pos)

theorem tri_mono {m m' : Nat} (le : m ≤ m') : tri m ≤ tri m' := by
  induction m' with
  | zero =>
      have zero : m = 0 := by omega
      subst zero
      exact Nat.le_refl _
  | succ m' ih =>
      by_cases top : m = m' + 1
      · subst top
        exact Nat.le_refl _
      · have below := ih (by omega)
        simp only [tri]
        omega

/-- **Growth degree bounded by the rank.** Every LR stretch of rank `n` is `O(t^tri(n-1))`,
    `2·tri(n-1) = (n-1)(n-2)`, with no hypothesis on `c`. This strengthens
    `LeanCycles.lr_growth_exists`, whose degree depends on the boundary. -/
theorem lr_growth_degree_le {n : Nat} (b : PartitionBoundary n) :
    LeanCycles.GrowthDegree (signedStretch b) (tri (n - 1)) :=
  ⟨_, 1, stretch_growth b⟩

/-- **KTT 3.3 in bounded rank.** For every rank bound `N` and every `c ≥ 1` there is a
    finite list of functions containing `t ↦ c^{tν}_{tλ,tμ}` for every boundary of rank at
    most `N` with `c^ν_{λμ} = c`. Unconditional. KTT 3.3 asks for one list for all ranks. -/
theorem lr_finite_laws_bounded_rank (N c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n), n ≤ N →
      signedStretch b 1 = c → ∃ F ∈ laws, ∀ t : Nat, signedStretch b t = F t := by
  obtain ⟨laws, hlaws⟩ := LeanCycles.lr_finite_laws_bounded_degree (tri (N - 1)) c hc
  refine ⟨laws, fun n b hn base => hlaws n b base ?_⟩
  exact LeanCycles.growth_mono (tri_mono (by omega : n - 1 ≤ N - 1)) (lr_growth_degree_le b)

end EhrhartCells.Poly

#print axioms EhrhartCells.Poly.growthDegree_iff
#print axioms EhrhartCells.Poly.ktt33_iff_exact_degree_bound
#print axioms EhrhartCells.Poly.tri_mono
#print axioms EhrhartCells.Poly.lr_growth_degree_le
#print axioms EhrhartCells.Poly.lr_finite_laws_bounded_rank
