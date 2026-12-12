import LowerBound

/-!
# Hives of arbitrary size as a graded family

New in pilot-opus55. Hives follow the conventions of Appendix A of
`paper/ktt-three.tex`: labels on the triangular array `{(i,j) : i+j ≤ n}`,
`h(O) = 0` at `O = (0,0)`, boundary differences `λ` along `O → P = (n,0)`,
`μ` along `P → Q = (0,n)`, `ν` along `O → Q`, and in each unit rhombus the
obtuse labels sum to at least the acute labels. Labels outside the array are
zero so that a hive is a function `ℕ × ℕ → ℤ`.

The identification "integral hives of `(λ,μ,ν)` count `c^ν_{λ,μ}`" (Knutson–Tao,
Buch) is NOT formalized here; `checks_hive_convention.py` compares the
definition with lrcalc on small cases.
-/

namespace Hive

open LowerBound

/-- `h` is an integral hive of size `n` for the boundary `t·(λ, μ, ν)`. -/
structure IsHive (n : Nat) (lam mu nu : List Nat) (t : Nat) (h : Vec (Nat × Nat)) : Prop where
  outside : ∀ i j, n < i + j → h (i, j) = 0
  origin : h (0, 0) = 0
  lamEdge : ∀ k, k < n → h (k + 1, 0) - h (k, 0) = (t : Int) * lam.getD k 0
  muEdge : ∀ k, k < n → h (n - k - 1, k + 1) - h (n - k, k) = (t : Int) * mu.getD k 0
  nuEdge : ∀ k, k < n → h (0, k + 1) - h (0, k) = (t : Int) * nu.getD k 0
  rhombus₁ : ∀ i j, i + j + 2 ≤ n →
    h (i, j) + h (i + 1, j + 1) ≤ h (i + 1, j) + h (i, j + 1)
  rhombus₂ : ∀ i j, i + j + 2 ≤ n →
    h (i, j + 1) + h (i + 2, j) ≤ h (i + 1, j) + h (i + 1, j + 1)
  rhombus₃ : ∀ i j, i + j + 2 ≤ n →
    h (i + 1, j) + h (i, j + 2) ≤ h (i, j + 1) + h (i + 1, j + 1)

/-- The dilations of one hive polytope, as a graded family. -/
def family (n : Nat) (lam mu nu : List Nat) : Graded (Nat × Nat) where
  mem := IsHive n lam mu nu
  zero_mem := {
    outside := fun _ _ _ => rfl
    origin := rfl
    lamEdge := fun _ _ => by simp
    muEdge := fun _ _ => by simp
    nuEdge := fun _ _ => by simp
    rhombus₁ := fun _ _ _ => by simp
    rhombus₂ := fun _ _ _ => by simp
    rhombus₃ := fun _ _ _ => by simp }
  add_mem := fun {s t f g} hf hg => {
    outside := fun i j hij => by simp [hf.outside i j hij, hg.outside i j hij]
    origin := by simp [hf.origin, hg.origin]
    lamEdge := fun k hk => by
      have h1 := hf.lamEdge k hk
      have h2 := hg.lamEdge k hk
      simp only [Int.ofNat_add, Int.add_mul]
      omega
    muEdge := fun k hk => by
      have h1 := hf.muEdge k hk
      have h2 := hg.muEdge k hk
      simp only [Int.ofNat_add, Int.add_mul]
      omega
    nuEdge := fun k hk => by
      have h1 := hf.nuEdge k hk
      have h2 := hg.nuEdge k hk
      simp only [Int.ofNat_add, Int.add_mul]
      omega
    rhombus₁ := fun i j hij => by
      have := hf.rhombus₁ i j hij
      have := hg.rhombus₁ i j hij
      omega
    rhombus₂ := fun i j hij => by
      have := hf.rhombus₂ i j hij
      have := hg.rhombus₂ i j hij
      omega
    rhombus₃ := fun i j hij => by
      have := hf.rhombus₃ i j hij
      have := hg.rhombus₃ i j hij
      omega }

/-- **Hive lower bound, any size.** If the hive polytope of `(λ, μ, ν)` has three
distinct integral points, then for every `t` the dilated boundary has at least
`2t+1` distinct integral hives, and at least `(t+1)(t+2)/2` when the three are
affinely independent. Any complete list of integral hives of `t(λ, μ, ν)` is at
least that long. -/
theorem hive_lower_bound (n : Nat) (lam mu nu : List Nat) {x y z : Vec (Nat × Nat)}
    (hx : IsHive n lam mu nu 1 x) (hy : IsHive n lam mu nu 1 y) (hz : IsHive n lam mu nu 1 z)
    (hxy : ∃ p, x p ≠ y p) (hxz : ∃ p, x p ≠ z p) (hyz : ∃ p, y p ≠ z p) (t : Nat) :
    (∃ L, DistinctIn (family n lam mu nu) t L ∧ 2 * t + 1 ≤ L.length) ∧
    (Indep x y z → ∃ L, DistinctIn (family n lam mu nu) t L ∧
      L.length = (t + 1) * (t + 2) / 2) :=
  lower_bound (S := family n lam mu nu) hx hy hz hxy hxz hyz t

theorem hive_complete_lower_bound (n : Nat) (lam mu nu : List Nat) {x y z : Vec (Nat × Nat)}
    (hx : IsHive n lam mu nu 1 x) (hy : IsHive n lam mu nu 1 y) (hz : IsHive n lam mu nu 1 z)
    (hxy : ∃ p, x p ≠ y p) (hxz : ∃ p, x p ≠ z p) (hyz : ∃ p, y p ≠ z p) (t : Nat)
    (L : List (Vec (Nat × Nat))) (hL : ∀ f, IsHive n lam mu nu t f → f ∈ L) :
    2 * t + 1 ≤ L.length ∧ (Indep x y z → (t + 1) * (t + 2) / 2 ≤ L.length) := by
  obtain ⟨⟨L₁, h₁, l₁⟩, hq⟩ := hive_lower_bound n lam mu nu hx hy hz hxy hxz hyz t
  refine ⟨Nat.le_trans l₁ (complete_length h₁ hL), fun hI => ?_⟩
  obtain ⟨L₂, h₂, l₂⟩ := hq hI
  exact l₂ ▸ complete_length h₂ hL

#print axioms hive_lower_bound
#print axioms hive_complete_lower_bound

end Hive
