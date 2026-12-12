import SignsStrip

/-!
# All-degree monomial positivity of `signedStretch` for hook-content strips

Let `b : PartitionBoundary (k + 2)` be any boundary of rank `k + 2` such that
* `ν/λ` is a horizontal strip, `ν_{i+1} ≤ λ_i`;
* every row of `ν/λ` is nonempty, `λ_i < ν_i` for `i < k + 2`;
* `μ = (μ_0, 1, 0, …, 0)`. The boundary's balance forces `μ_0 = |ν| − |λ| − 1`.

Then for every `t`, the all-rank signed Schur coefficient satisfies
`signedStretch b t = weakCount k t = C(t + k, k)`, the base value is
`signedMultiplicity b = k + 1`, and

  `k! · signedStretch b t = (t + 1)(t + 2)⋯(t + k) = Σ_i (risingCoeffs k)_i · t^i`

with natural-number coefficients, top coefficient `1`, degree exactly `k`.
The degree `k = c − 1` is unbounded along the family.
-/

namespace LeanSigns

open GeneralLR TwoLetter TwoLetterStretch
open HiveEhrhart (HasCount count_unique)
open HiveFlowTransport (Partition PartitionBoundary)
open SchurBridge (partD Represents lamL nuL getD_ofFn partD_of_lt partD_of_ge)
open EhrhartCells.TypeA.Kostant (weakCount weakCount_zero)

/-- The hypotheses of the family, read off a boundary of rank `k + 2`. -/
structure HookStrip {k : Nat} (b : PartitionBoundary (k + 2)) : Prop where
  strip : ∀ i, partD b.nu (i + 1) ≤ partD b.lambda i
  pos : ∀ i, i < k + 2 → partD b.lambda i < partD b.nu i
  mu_one : partD b.mu 1 = 1
  mu_rest : ∀ i, 2 ≤ i → partD b.mu i = 0

theorem partD_anti {n : Nat} (p : Partition n) (i : Nat) : partD p (i + 1) ≤ partD p i := by
  by_cases h : i + 1 < n
  · rw [partD_of_lt p h, partD_of_lt p (by omega : i < n)]
    exact p.decreasing ⟨i, by omega⟩ ⟨i + 1, h⟩ (by show i ≤ i + 1; omega)
  · rw [partD_of_ge p h]
    exact Nat.zero_le _

theorem total_eq_rsum (f : Nat → Int) : ∀ m, HiveLocal.Primitive.total m f = rsum f m
  | 0 => rfl
  | m + 1 => by
    show HiveLocal.Primitive.total m f + f m = rsum f m + f m
    rw [total_eq_rsum f m]

theorem size_eq_rsum {n : Nat} (p : Partition n) :
    p.size = rsum (fun i => (partD p i : Int)) n := by
  unfold Partition.size
  rw [total_eq_rsum]
  exact rsum_congr (fun i => SchurBridge.atIndex_eq_partD p i) n

theorem rsum_head_two {f : Nat → Int} (hf : ∀ i, 2 ≤ i → f i = 0) :
    ∀ m, rsum f (m + 2) = f 0 + f 1
  | 0 => by
    show (0 + f 0) + f 1 = f 0 + f 1
    omega
  | m + 1 => by
    show rsum f (m + 2) + f (m + 2) = f 0 + f 1
    rw [rsum_head_two hf m, hf (m + 2) (by omega), Int.add_zero]

theorem inn_base {n : Nat} (b : PartitionBoundary n) (i : Nat) :
    (base (lamL b) (nuL b)).inn i = partD b.lambda i :=
  getD_ofFn b.lambda i

theorem out_base {n : Nat} (b : PartitionBoundary n) (i : Nat) :
    (base (lamL b) (nuL b)).out i = partD b.nu i :=
  getD_ofFn b.nu i

theorem stripData_of {k : Nat} {b : PartitionBoundary (k + 2)} (h : HookStrip b) :
    StripData (lamL b) (nuL b) (partD b.mu 0) := by
  have len : (nuL b).length = k + 2 := List.length_ofFn
  have inn_le : ∀ i, partD b.lambda i ≤ partD b.nu i := by
    intro i
    by_cases hi : i < k + 2
    · exact Nat.le_of_lt (h.pos i hi)
    · rw [partD_of_ge _ hi, partD_of_ge _ hi]
      exact Nat.le_refl 0
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    rw [inn_base, inn_base]
    exact partD_anti _ i
  · intro i
    rw [out_base, out_base]
    exact partD_anti _ i
  · intro i
    rw [inn_base, out_base]
    exact inn_le i
  · intro i
    rw [out_base, inn_base]
    exact h.strip i
  · intro i hi
    rw [inn_base, out_base]
    exact h.pos i (by omega)
  · rw [len]
    have wd_eq : ∀ i, wd (base (lamL b) (nuL b)) i =
        (partD b.nu i : Int) - (partD b.lambda i : Int) := by
      intro i
      unfold wd Skew.width
      rw [out_base, inn_base]
      have := inn_le i
      omega
    rw [rsum_congr wd_eq, rsum_sub]
    have bal := b.balance
    rw [size_eq_rsum, size_eq_rsum, size_eq_rsum] at bal
    have mu2 := rsum_head_two (f := fun i => (partD b.mu i : Int))
      (fun i hi => by simp [h.mu_rest i hi]) k
    simp only [h.mu_one] at mu2
    omega

theorem represents_hook {k : Nat} {b : PartitionBoundary (k + 2)} (h : HookStrip b) :
    Represents b (lamL b) [partD b.mu 0, 1] (nuL b) where
  rows := List.length_ofFn
  lam_eq := getD_ofFn b.lambda
  nu_eq := getD_ofFn b.nu
  mu_eq := fun i => by
    match i with
    | 0 => rfl
    | 1 => exact h.mu_one.symm
    | i + 2 => exact (h.mu_rest (i + 2) (by omega)).symm

theorem contained_hook {k : Nat} {b : PartitionBoundary (k + 2)} (h : HookStrip b) :
    HiveLRCells.Contained b := fun r => by
  have := h.pos r.val r.isLt
  rw [partD_of_lt _ r.isLt, partD_of_lt _ r.isLt] at this
  exact Nat.le_of_lt this

/-- `signedStretch b 1` is the base coefficient (restated; the all-rank copy is private). -/
theorem signed_at_one {n : Nat} (b : PartitionBoundary n) :
    EhrhartCells.signedStretch b 1 = signedMultiplicity b := by
  have oneScale : b.scale 1 = b := by
    cases b
    congr 1 <;> (cases ‹HiveFlowTransport.Partition n›; simp [PartitionBoundary.scale, HiveFlowTransport.Partition.scale])
  exact congrArg signedMultiplicity oneScale

theorem weakCount_one : ∀ k, weakCount k 1 = k + 1
  | 0 => rfl
  | k + 1 => by
    have h0 := weakCount_zero k
    have h1 := weakCount_one k
    show ((List.range (1 + 1)).map (weakCount k)).sum = k + 1 + 1
    simp [List.range_succ, h0, h1] <;> omega

/-- **Stretching law.** For every boundary of the family and every `t`,
`c^{tν}_{tλ,tμ} = weakCount k t` (`= C(t + k, k)`). -/
theorem hook_strip_stretch {k : Nat} (b : PartitionBoundary (k + 2)) (h : HookStrip b)
    (t : Nat) : EhrhartCells.signedStretch b t = weakCount k t :=
  count_unique (SchurBridge.stretched_count (represents_hook h) (contained_hook h) t)
    (strip_tableau_count (stripData_of h) List.length_ofFn t)

/-- **Base value.** `c = c^ν_{λμ} = k + 1`, so every positive `c` occurs (`k = c − 1`). -/
theorem hook_strip_base {k : Nat} (b : PartitionBoundary (k + 2)) (h : HookStrip b) :
    signedMultiplicity b = k + 1 := by
  rw [← signed_at_one, hook_strip_stretch b h 1, weakCount_one]

/-- **Monomial identity.** `k! · c^{tν}_{tλ,tμ} = Σ_i (risingCoeffs k)_i · t^i` for every
`t`, where `risingCoeffs k` are the natural-number monomial coefficients of
`(t + 1)⋯(t + k)`. -/
theorem hook_strip_monomials {k : Nat} (b : PartitionBoundary (k + 2)) (h : HookStrip b)
    (t : Nat) :
    fact k * EhrhartCells.signedStretch b t = evalNat (risingCoeffs k) t := by
  rw [hook_strip_stretch b h t, fact_mul_weakCount]

/-- **All-degree monomial positivity for the family.** The stretching function is
`t ↦ (1/k!)·Σ_{i ≤ k} cs_i t^i` with natural-number coefficients `cs_i`, the top
coefficient `cs_k = 1` (degree exactly `k = c − 1`), and base value `c = k + 1`. -/
theorem hook_strip_monomial_positivity {k : Nat} (b : PartitionBoundary (k + 2))
    (h : HookStrip b) :
    signedMultiplicity b = k + 1 ∧
      ∃ cs : List Nat, cs.length = k + 1 ∧ cs.getD k 0 = 1 ∧
        ∀ t : Nat, fact k * EhrhartCells.signedStretch b t = evalNat cs t :=
  ⟨hook_strip_base b h, risingCoeffs k, length_risingCoeffs k, top_risingCoeffs k,
    hook_strip_monomials b h⟩

#print axioms stripData_of
#print axioms represents_hook
#print axioms contained_hook
#print axioms hook_strip_stretch
#print axioms hook_strip_base
#print axioms hook_strip_monomials
#print axioms hook_strip_monomial_positivity

end LeanSigns
