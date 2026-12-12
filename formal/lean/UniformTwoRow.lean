import SchurBridge
import UniformBridge

/-!
# KTT 3.3 for `ℓ(μ) ≤ 2`, all ranks, actual `signedStretch`

For every `c ≥ 1` there is one finite list of functions `ℕ → ℕ` containing the stretching
function `t ↦ EhrhartCells.signedStretch b t` of **every** partition boundary `b`, of any
rank `n`, whose `μ` has at most two nonzero parts and with `signedStretch b 1 = c`
(`two_letter_finite_laws`). No growth, degree or step hypothesis is assumed.

Proof: Schur bridge (`SchurBridge.stretched_count`) → two-letter vectors
(`TwoLetter.vec_bijection`) → forced dominoes removed (`scaled_count`) → rows of free width
zero removed (`compress`) → degenerate data have the law `1`, non-degenerate data have at
most `c + 2` positive rows (`many_solutions`) → finitely many laws for each number of rows
(`LatticeLaws.finite_laws_int`, overnight/lean-dickson).
-/

namespace LeanUniform

open GeneralLR TwoLetter TwoLetterStretch
open HiveEhrhart (HasCount count_of_bijection)
open HiveFlowTransport (Partition PartitionBoundary)
open SchurBridge (partD Represents lamL nuL getD_ofFn partD_of_lt partD_of_ge)
open LatticeLaws (CountOf exists_of_count)

theorem partD_anti' {n : Nat} (p : Partition n) (i : Nat) : partD p (i + 1) ≤ partD p i := by
  by_cases h : i + 1 < n
  · rw [partD_of_lt p h, partD_of_lt p (by omega : i < n)]
    exact p.decreasing ⟨i, by omega⟩ ⟨i + 1, h⟩ (by show i ≤ i + 1; omega)
  · rw [partD_of_ge p h]
    exact Nat.zero_le _

/-- `signedStretch b 1` is the base coefficient (same proof as lean-signs `signed_at_one`). -/
theorem signed_at_one' {n : Nat} (b : PartitionBoundary n) :
    EhrhartCells.signedStretch b 1 = signedMultiplicity b := by
  have oneScale : b.scale 1 = b := by
    cases b
    congr 1 <;> (cases ‹HiveFlowTransport.Partition n›; simp [PartitionBoundary.scale, HiveFlowTransport.Partition.scale])
  exact congrArg signedMultiplicity oneScale

/-- A positive coefficient forces `λ ⊆ ν`. -/
theorem contained_of_pos {n : Nat} {b : PartitionBoundary n}
    (h : 1 ≤ EhrhartCells.signedStretch b 1) : HiveLRCells.Contained b := by
  rw [signed_at_one'] at h
  obtain ⟨pts, _, _, len⟩ := (littlewood_richardson b).1
  cases pts with
  | nil =>
    rw [List.length_nil] at len
    omega
  | cons T _ => exact SchurBridge.contained_of_tableau T

theorem represents_two {n : Nat} {b : PartitionBoundary n}
    (hmu : ∀ i, 2 ≤ i → partD b.mu i = 0) :
    Represents b (lamL b) [partD b.mu 0, partD b.mu 1] (nuL b) where
  rows := List.length_ofFn
  lam_eq := getD_ofFn b.lambda
  nu_eq := getD_ofFn b.nu
  mu_eq := fun i => by
    match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 => exact (hmu (i + 2) (by omega)).symm

theorem inn_base' {n : Nat} (b : PartitionBoundary n) (i : Nat) :
    (base (lamL b) (nuL b)).inn i = partD b.lambda i :=
  getD_ofFn b.lambda i

theorem out_base' {n : Nat} (b : PartitionBoundary n) (i : Nat) :
    (base (lamL b) (nuL b)).out i = partD b.nu i :=
  getD_ofFn b.nu i

theorem good_base {n : Nat} {b : PartitionBoundary n} (hc : HiveLRCells.Contained b) :
    Good (base (lamL b) (nuL b)) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [inn_base', inn_base']
    exact partD_anti' _ i
  · rw [out_base', out_base']
    exact partD_anti' _ i
  · rw [inn_base', out_base']
    by_cases h : i < n
    · rw [partD_of_lt _ h, partD_of_lt _ h]
      exact hc ⟨i, h⟩
    · rw [partD_of_ge _ h, partD_of_ge _ h]
      exact Nat.le_refl 0

/-- Tableaux of a good shape with content `(m₁, m₂)` and their two-count vectors have the
same count. -/
theorem valid_hasCount {S : Skew} (hS : Good S) {m₁ m₂ k : Nat}
    (h : HasCount (Tableau S [m₁, m₂]) k) : CountOf (Valid S m₁ m₂) k := by
  have bij := vec_bijection hS m₁ m₂
  have h2 : HasCount {v : Nat → Int // Valid S m₁ m₂ v} k := by
    refine count_of_bijection (toVec hS) ?_ (fun v => ⟨ofVec v, bij.2 v⟩) h
    intro x y e
    have := congrArg ofVec e
    rwa [bij.1, bij.1] at this
  exact (LatticeLaws.hasCount_iff (Valid S m₁ m₂) k).mp h2

/-- **Bridge to the prefix model.** If `μ` has at most two nonzero parts and
`c^ν_{λμ} ≥ 1`, then for some data `(f, M)` (independent of `t`) and every `t`, the
actual stretched coefficient `signedStretch b t` is the number of solutions of the
prefix model with `n` rows at scale `t`. -/
theorem two_letter_count {n : Nat} (b : PartitionBoundary n)
    (hmu : ∀ i, 2 ≤ i → partD b.mu i = 0) (hc : 1 ≤ EhrhartCells.signedStretch b 1) :
    ∃ (f : Nat → Int) (M : Int), ∀ t,
      CountOf (Sol n (sc t f) ((t : Int) * M)) (EhrhartCells.signedStretch b t) := by
  have hcont := contained_of_pos hc
  have hr := represents_two hmu
  have hG := good_base hcont
  have hv : ∀ t, CountOf (Valid (scaled (lamL b) (nuL b) t) (t * partD b.mu 0)
      (t * partD b.mu 1)) (EhrhartCells.signedStretch b t) := fun t =>
    valid_hasCount (good_scaled hG t) (SchurBridge.stretched_count hr hcont t)
  obtain ⟨v₁, hv₁⟩ := exists_of_count (hv 1) (by omega)
  have hsize : rsum (wd (base (lamL b) (nuL b))) (nuL b).length =
      (partD b.mu 0 : Int) + (partD b.mu 1 : Int) := by
    have := ((valid_iff (lamL b) (nuL b) (partD b.mu 0) (partD b.mu 1) 1 v₁).mp hv₁).size
    omega
  refine ⟨fwS (base (lamL b) (nuL b)), MS (base (lamL b) (nuL b)) (partD b.mu 1), fun t => ?_⟩
  have h := (scaled_count hG hsize t _).mp (hv t)
  have len : (nuL b).length = n := List.length_ofFn
  rw [len] at h
  exact h

/-- **KTT Conjecture 3.3 for two-part `μ`, uniformly in the rank.** For every `c ≥ 1`
there is a finite list of functions `ℕ → ℕ` containing `t ↦ c^{tν}_{tλ,tμ}` for every
partition boundary `b` of any rank `n` with `μ_i = 0` for `i ≥ 2` and
`c^ν_{λμ} = c`. -/
theorem two_letter_finite_laws (c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      (∀ i, 2 ≤ i → partD b.mu i = 0) → EhrhartCells.signedStretch b 1 = c →
        ∃ F ∈ laws, ∀ t : Nat, EhrhartCells.signedStretch b t = F t := by
  obtain ⟨laws, hl⟩ := all_finite_laws c (by omega)
  refine ⟨laws, fun n b hmu base => ?_⟩
  obtain ⟨f, M, hcount⟩ := two_letter_count b hmu (by omega)
  have one := hcount 1
  rw [sc_one, sc_one_mul, base] at one
  obtain ⟨F, hF, law⟩ := hl n f M one
  exact ⟨F, hF, fun t => countOf_unique (hcount t) (law t)⟩

end LeanUniform

#print axioms LeanUniform.two_letter_count
#print axioms LeanUniform.two_letter_finite_laws
