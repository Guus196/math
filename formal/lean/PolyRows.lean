import PolyKTT

/-!
# The degree bound by the number of parts of `ν`

If `ν` has at most `k` nonzero parts, the rows `r ≥ k` of every LR array vanish (their row
sum is `λ_r + Σ entries = ν_r = 0` with nonnegative terms). The reconstruction of
`PolyBound` then works with `k` in place of the rank `n`
(`rowArray_eq_of_free_rows`): `f(t) ≤ (t ν₁ + 1)^tri(k-1)` in every rank
(`stretch_le_pow_rows`). Consequences, in every rank:

* `signed_lr_degree_bound_length`: degree at most `(k - 1)(k - 2)/2` for positive
  multiplicity;
* `three_parts_line`, `three_parts_saturation`: if `ν` has at most three nonzero parts, the
  stretch is `(c - 1) t + 1` for `c ≥ 1` and vanishes at every positive scale for `c = 0`;
* `lr_finite_laws_bounded_length`: fixed-`c` finiteness over all ranks for boundaries whose
  `ν` has at most `N` nonzero parts (KTT 3.3 without the bound on the number of parts is
  open).
-/

namespace EhrhartCells.Poly

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR PolynomialGrowth HiveLRArrays

theorem total_nonneg_of {f : Nat → Int} (m : Nat) (nonneg : ∀ j, j < m → 0 ≤ f j) :
    0 ≤ HiveLocal.Primitive.total m f := by
  induction m with
  | zero => simp [HiveLocal.Primitive.total]
  | succ m ih =>
      simp only [HiveLocal.Primitive.total]
      have rest := ih (fun j hj => nonneg j (by omega))
      have top := nonneg m (by omega)
      omega

/-- A sum of nonnegative terms that is at most zero has only zero terms. -/
theorem total_zero_of_nonneg {f : Nat → Int} (m : Nat) (nonneg : ∀ j, j < m → 0 ≤ f j)
    (small : HiveLocal.Primitive.total m f ≤ 0) : ∀ j, j < m → f j = 0 := by
  induction m with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
      simp only [HiveLocal.Primitive.total] at small
      have rest := total_nonneg_of m (fun j hj => nonneg j (by omega))
      have top := nonneg m (by omega)
      intro j hj
      by_cases last : j = m
      · subst last
        omega
      · exact ih (fun i hi => nonneg i (by omega)) (by omega) j (by omega)

/-- A row of an LR array whose part of `ν` vanishes is zero. -/
theorem entry_zero_of_row {n : Nat} {b : PartitionBoundary n} (a : RowArray b) {r : Nat}
    (hr : r < n) (zero : b.nu.atIndex r = 0) (s : Nat) : a.entry r s = 0 := by
  by_cases hs : s < n
  · have row := a.rowSum r hr
    have lam : 0 ≤ b.lambda.atIndex r := AllCPositivity.atIndex_nonneg b.lambda r
    have prefixes : rowPrefix a.entry r n ≤ 0 := by omega
    have sums : HiveLocal.Primitive.total n (a.entry r) ≤ 0 := prefixes
    exact total_zero_of_nonneg n (fun j _ => a.nonnegative r j) sums s hs
  · exact a.outside r s (Or.inr (by omega))

/-- Two LR arrays of one boundary whose `ν` vanishes from index `k ≤ n` on, and which agree
    at the positions `s < r < k - 1`, are equal. -/
theorem rowArray_eq_of_free_rows {n k : Nat} {b : PartitionBoundary n} (hk : k ≤ n)
    (rows : ∀ r, k ≤ r → b.nu.atIndex r = 0) {a a' : RowArray b}
    (free : ∀ r s, s < r → r < k - 1 → a.entry r s = a'.entry r s) : a = a' := by
  have out : ∀ r s, n ≤ r ∨ r < s → a.entry r s = a'.entry r s := fun r s h => by
    rw [a.outside r s h, a'.outside r s h]
  have high : ∀ r s, k ≤ r → a.entry r s = a'.entry r s := fun r s hr => by
    by_cases hn : r < n
    · rw [entry_zero_of_row a hn (rows r hr) s, entry_zero_of_row a' hn (rows r hr) s]
    · exact out r s (Or.inl (by omega))
  apply RowArray.ext
  funext r s
  by_cases k0 : k = 0
  · exact high r s (by omega)
  have diag : ∀ i, i < k - 1 → a.entry i i = a'.entry i i := by
    intro i hi
    have rowsum := (a.rowSum i (by omega)).trans (a'.rowSum i (by omega)).symm
    have prefixes : rowPrefix a.entry i n = rowPrefix a'.entry i n := by omega
    have sums : HiveLocal.Primitive.total n (a.entry i) =
        HiveLocal.Primitive.total n (a'.entry i) := prefixes
    exact total_agree n i (by omega) (fun j _ ne => by
      rcases Nat.lt_or_gt_of_ne ne with lt | gt
      · exact free i j lt hi
      · exact out i j (Or.inr gt)) sums
  have last : ∀ j, j < k - 1 → a.entry (k - 1) j = a'.entry (k - 1) j := by
    intro j hj
    have letters := (a.contentSum j (by omega)).trans (a'.contentSum j (by omega)).symm
    have sums : HiveLocal.Primitive.total n (fun i => a.entry i j) =
        HiveLocal.Primitive.total n (fun i => a'.entry i j) := letters
    exact total_agree (f := fun i => a.entry i j) (g := fun i => a'.entry i j) n (k - 1)
      (by omega) (fun i hi ne => by
        by_cases big : k ≤ i
        · exact high i j big
        · by_cases lt : i < j
          · exact out i j (Or.inr lt)
          · by_cases same : i = j
            · subst same
              exact diag i hj
            · exact free i j (by omega) (by omega)) sums
  have corner : a.entry (k - 1) (k - 1) = a'.entry (k - 1) (k - 1) := by
    have rowsum := (a.rowSum (k - 1) (by omega)).trans (a'.rowSum (k - 1) (by omega)).symm
    have prefixes : rowPrefix a.entry (k - 1) n = rowPrefix a'.entry (k - 1) n := by omega
    have sums : HiveLocal.Primitive.total n (a.entry (k - 1)) =
        HiveLocal.Primitive.total n (a'.entry (k - 1)) := prefixes
    exact total_agree n (k - 1) (by omega) (fun j _ ne => by
      by_cases lt : j < k - 1
      · exact last j lt
      · exact out (k - 1) j (Or.inr (by omega))) sums
  by_cases outside : n ≤ r ∨ r < s
  · exact out r s outside
  · by_cases big : k ≤ r
    · exact high r s big
    · by_cases top : r = k - 1
      · subst top
        by_cases diagonal : s = k - 1
        · subst diagonal
          exact corner
        · exact last s (by omega)
      · by_cases diagonal : s = r
        · subst diagonal
          exact diag s (by omega)
        · exact free r s (by omega) (by omega)

/-- **Counting bound by the number of parts.** If `ν` vanishes from index `k ≤ n` on, there
    are at most `(t ν₁ + 1)^tri(k-1)` integral hives at scale `t`. -/
theorem stretch_le_pow_rows {n k : Nat} (b : PartitionBoundary n) (hk : k ≤ n)
    (rows : ∀ r, k ≤ r → b.nu.atIndex r = 0) (t : Nat) :
    signedStretch b t ≤ (t * (b.nu.atIndex 0).natAbs + 1) ^ tri (k - 1) := by
  have rim := boundaryHeight_rim b
  have count : HasCount (Fiber n (boundaryHeight b) t) (signedStretch b t) :=
    (littlewood_richardson_hives rim).hiveCount t
  have hB : ((t * (b.nu.atIndex 0).natAbs : Nat) : Int) = (t : Int) * b.nu.atIndex 0 := by
    rw [Int.natCast_mul, Int.natAbs_of_nonneg (AllCPositivity.atIndex_nonneg b.nu 0)]
  have digit_le : ∀ (y : Fiber n (boundaryHeight b) t) (r s : Nat),
      ((fromHive rim y).entry r s).toNat ≤ t * (b.nu.atIndex 0).natAbs := by
    intro y r s
    obtain ⟨lo, hi⟩ := AllCPositivity.entry_range (fromHive rim y) r s
    apply Int.ofNat_le.mp
    rw [Int.toNat_of_nonneg lo, hB]
    exact hi
  have scaledRows : ∀ r, k ≤ r → (b.scale t).nu.atIndex r = 0 := fun r hr => by
    have scaled : (b.scale t).nu.atIndex r = (t : Int) * b.nu.atIndex r :=
      Partition.atIndex_scale t b.nu r
    rw [scaled, rows r hr, Int.mul_zero]
  let code : Fiber n (boundaryHeight b) t →
      Fin ((t * (b.nu.atIndex 0).natAbs + 1) ^ tri (k - 1)) := fun y =>
    ⟨encode (t * (b.nu.atIndex 0).natAbs) (fun r s => ((fromHive rim y).entry r s).toNat)
      (freeIndex (k - 1)), by
        rw [← freeIndex_length (k - 1)]
        exact encode_lt (digit_le y) _⟩
  refine AllCPositivity.count_le_of_injection code (fun y y' same => ?_) count (fin_count _)
  have digits := encode_injective (digit_le y) (digit_le y') (freeIndex (k - 1))
    (congrArg Fin.val same)
  have arrays : fromHive rim y = fromHive rim y' :=
    rowArray_eq_of_free_rows hk scaledRows (fun r s hs hr => by
      have d : ((fromHive rim y).entry r s).toNat = ((fromHive rim y').entry r s).toNat :=
        digits (r, s) (mem_freeIndex hr hs)
      have c1 := Int.toNat_of_nonneg (AllCPositivity.entry_range (fromHive rim y) r s).1
      have c2 := Int.toNat_of_nonneg (AllCPositivity.entry_range (fromHive rim y') r s).1
      omega)
  rw [← toHive_fromHive rim y, ← toHive_fromHive rim y', arrays]

/-- Growth degree at most `tri (N - 1)` when `ν` has at most `N` nonzero parts, in every
    rank. -/
theorem growth_degree_of_length {n N : Nat} (b : PartitionBoundary n)
    (length : ∀ r, N ≤ r → b.nu.atIndex r = 0) :
    LeanCycles.GrowthDegree (signedStretch b) (tri (N - 1)) := by
  by_cases small : N ≤ n
  · refine ⟨((b.nu.atIndex 0).natAbs + 1) ^ tri (N - 1), 1, fun t ht => ?_⟩
    have base : t * (b.nu.atIndex 0).natAbs + 1 ≤ ((b.nu.atIndex 0).natAbs + 1) * t := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (b.nu.atIndex 0).natAbs t]
      omega
    calc signedStretch b t ≤ (t * (b.nu.atIndex 0).natAbs + 1) ^ tri (N - 1) :=
          stretch_le_pow_rows b small length t
      _ ≤ (((b.nu.atIndex 0).natAbs + 1) * t) ^ tri (N - 1) := Nat.pow_le_pow_left base _
      _ = _ := Nat.mul_pow _ _ _
  · exact LeanCycles.growth_mono (tri_mono (by omega : n - 1 ≤ N - 1)) (lr_growth_degree_le b)

/-- **Degree bound by the number of parts.** For positive multiplicity and `ν` with at most
    `N` nonzero parts, `D·f` is at every scale one integer polynomial of degree at most
    `tri (N - 1) = (N - 1)(N - 2)/2`, in every rank. -/
theorem signed_lr_degree_bound_length {n N : Nat} (b : PartitionBoundary n)
    (positive : 0 < signedMultiplicity b) (length : ∀ r, N ≤ r → b.nu.atIndex r = 0) :
    ∃ D : Int, 0 < D ∧ ∃ coefficients : List Int, coefficients.length ≤ tri (N - 1) + 1 ∧
      (∀ t : Nat, evaluate coefficients t = D * (signedStretch b t : Int)) ∧
        evaluate coefficients 0 = D :=
  (signed_lr_degree_iff b positive (tri (N - 1))).mp (growth_degree_of_length b length)

/-- **KTT 3.3 for boundedly many parts.** For every `N` and every `c ≥ 1`, one finite list of
    functions contains the stretch of every boundary, of any rank, whose `ν` has at most `N`
    nonzero parts and whose multiplicity is `c`. -/
theorem lr_finite_laws_bounded_length (N c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      (∀ r, N ≤ r → b.nu.atIndex r = 0) → signedStretch b 1 = c →
        ∃ F ∈ laws, ∀ t : Nat, signedStretch b t = F t := by
  obtain ⟨laws, hlaws⟩ := LeanCycles.lr_finite_laws_bounded_degree (tri (N - 1)) c hc
  exact ⟨laws, fun n b length base => hlaws n b base (growth_degree_of_length b length)⟩

/-- Positive multiplicity and linear growth give `f(t) = (c - 1) t + 1` at every scale. -/
theorem line_of_linear_growth {n : Nat} (b : PartitionBoundary n)
    (positive : 0 < signedMultiplicity b)
    (growth : LeanCycles.GrowthDegree (signedStretch b) 1) (t : Nat) :
    signedStretch b t = (signedMultiplicity b - 1) * t + 1 := by
  obtain ⟨D, Dpos, cs, length, law, atZero⟩ := (signed_lr_degree_iff b positive 1).mp growth
  obtain ⟨α, β, form⟩ : ∃ α β : Int, ∀ x : Int, evaluate cs x = α * x + β := by
    match cs, length with
    | [], _ => exact ⟨0, 0, fun x => by simp [evaluate]⟩
    | [β], _ => exact ⟨0, β, fun x => by simp [evaluate]⟩
    | [α, β], _ => exact ⟨α, β, fun x => by simp [evaluate, Int.pow_succ]⟩
    | _ :: _ :: _ :: _, h =>
        simp only [List.length_cons] at h
        omega
  have zero : β = D := by
    have := (form 0).symm.trans atZero
    simpa using this
  have one := law 1
  rw [form, stretch_one, zero] at one
  have hα : α = D * (signedMultiplicity b : Int) - D := by
    simp at one
    omega
  have value := law t
  rw [form, hα, zero] at value
  have key : D * (signedStretch b t : Int) =
      D * (((signedMultiplicity b : Int) - 1) * t + 1) := by
    rw [← value, Int.mul_add, Int.mul_one, ← Int.mul_assoc, Int.mul_sub, Int.mul_one]
  have cancel := Int.eq_of_mul_eq_mul_left (by omega : D ≠ 0) key
  have castc : ((signedMultiplicity b - 1 : Nat) : Int) = (signedMultiplicity b : Int) - 1 := by
    omega
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul, castc, Int.natCast_one]
  exact cancel

/-- **At most three nonzero parts, every rank, every `c ≥ 1`.** `f(t) = (c - 1) t + 1` at
    every natural scale. -/
theorem three_parts_line {n : Nat} (b : PartitionBoundary n)
    (length : ∀ r, 3 ≤ r → b.nu.atIndex r = 0) (positive : 0 < signedMultiplicity b)
    (t : Nat) : signedStretch b t = (signedMultiplicity b - 1) * t + 1 := by
  have growth := growth_degree_of_length (N := 3) b length
  have one : tri (3 - 1) = 1 := by decide
  rw [one] at growth
  exact line_of_linear_growth b positive growth t

/-- **Saturation for at most three nonzero parts, every rank.** -/
theorem three_parts_saturation {n : Nat} (b : PartitionBoundary n)
    (length : ∀ r, 3 ≤ r → b.nu.atIndex r = 0) (zero : signedMultiplicity b = 0) :
    ∀ t : Nat, 0 < t → signedStretch b t = 0 := by
  have growth := growth_degree_of_length (N := 3) b length
  have one : tri (3 - 1) = 1 := by decide
  rw [one] at growth
  obtain ⟨C, M, bound⟩ := growth
  refine signed_lr_saturation_of_growth b zero ⟨C, M + 1, fun t ht => ?_⟩
  have le := bound t (by omega)
  rw [Nat.pow_one] at le
  calc signedStretch b t ≤ C * t := le
    _ = C * t * 1 := (Nat.mul_one _).symm
    _ ≤ C * t * t := Nat.mul_le_mul_left _ (by omega)

end EhrhartCells.Poly

#print axioms EhrhartCells.Poly.entry_zero_of_row
#print axioms EhrhartCells.Poly.rowArray_eq_of_free_rows
#print axioms EhrhartCells.Poly.stretch_le_pow_rows
#print axioms EhrhartCells.Poly.growth_degree_of_length
#print axioms EhrhartCells.Poly.signed_lr_degree_bound_length
#print axioms EhrhartCells.Poly.lr_finite_laws_bounded_length
#print axioms EhrhartCells.Poly.line_of_linear_growth
#print axioms EhrhartCells.Poly.three_parts_line
#print axioms EhrhartCells.Poly.three_parts_saturation
