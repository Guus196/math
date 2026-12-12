import SignsHook

/-!
# Hook-content strips in any rank: empty rows below the strip

`SignsHook` needs the rank to equal the number of nonempty rows. Here the rank
`n` is arbitrary: rows `0, …, k + 1` of `ν/λ` are nonempty, and every row from
`k + 2` on is empty (`λ_i = ν_i`, for instance zero padding). The conclusion is
the same: `signedStretch b t = weakCount k t = C(t + k, k)` for every `t`,
`signedMultiplicity b = k + 1`, and `k! · signedStretch b t` has natural-number
monomial coefficients in degree exactly `k`.
-/

namespace LeanSigns

open GeneralLR TwoLetter TwoLetterStretch
open HiveEhrhart (HasCount count_unique count_of_bijection)
open HiveFlowTransport (Partition PartitionBoundary)
open SchurBridge (partD Represents lamL nuL getD_ofFn partD_of_lt partD_of_ge)
open EhrhartCells.TypeA.Kostant (weakCount)

/-- `p` leading nonempty rows of a horizontal strip, then empty rows only. -/
structure StripDataP (lam nu : List Nat) (a p : Nat) : Prop where
  good : Good (base lam nu)
  strip : ∀ i, (base lam nu).out (i + 1) ≤ (base lam nu).inn i
  pos : ∀ i, i < p → (base lam nu).inn i < (base lam nu).out i
  empty : ∀ i, p ≤ i → (base lam nu).out i ≤ (base lam nu).inn i
  le_rows : p ≤ nu.length
  size : rsum (wd (base lam nu)) nu.length = (a : Int) + 1

theorem rsum_stable {v : Nat → Int} {m : Nat} (hv : ∀ i, m ≤ i → v i = 0) :
    ∀ d, rsum v (m + d) = rsum v m
  | 0 => rfl
  | d + 1 => by
    show rsum v (m + d) + v (m + d) = rsum v m
    rw [rsum_stable hv d, hv (m + d) (by omega), Int.add_zero]

theorem rsum_le_total {m q : Nat} {v : Nat → Int} (hl : Lower m q v) (i : Nat) :
    rsum v i ≤ q := by
  rcases Nat.lt_or_ge i m with hi | hi
  · have := rsum_mono hl.nonneg (Nat.le_of_lt hi)
    have := hl.total
    omega
  · have := rsum_stable hl.beyond (i - m)
    rw [Nat.add_sub_of_le hi] at this
    have := hl.total
    omega

theorem valid_iffP {lam nu : List Nat} {a k : Nat} (hd : StripDataP lam nu a (k + 2))
    (t : Nat) (v : Nat → Int) :
    Valid (scaled lam nu t) (t * a) (t * 1) v ↔ Lower (k + 2) t v := by
  have rows : (scaled lam nu t).rows = nu.length := rows_scaled lam nu t
  have hrows := hd.le_rows
  have wd0 : ∀ i, 0 ≤ wd (scaled lam nu t) i := fun i => Int.ofNat_zero_le _
  have wdpos : ∀ i, i < k + 2 → (t : Int) ≤ wd (scaled lam nu t) i := by
    intro i hi
    have h1 : (1 : Int) ≤ wd (base lam nu) i := by
      have := hd.pos i hi
      unfold wd Skew.width
      omega
    rw [wd_scaled]
    have := Int.mul_le_mul_of_nonneg_left h1 (Int.ofNat_zero_le t)
    rwa [Int.mul_one] at this
  have wdzero : ∀ i, k + 2 ≤ i → wd (scaled lam nu t) i = 0 := by
    intro i hi
    have h1 : wd (base lam nu) i = 0 := by
      have := hd.empty i hi
      unfold wd Skew.width
      omega
    rw [wd_scaled, h1, Int.mul_zero]
  constructor
  · intro hv
    have b0 := hv.ballot 0 (by omega)
    have n0 := hv.nonneg 0
    have b0' : 0 + v 0 ≤ 0 - 0 := b0
    have beyond : ∀ i, k + 2 ≤ i → v i = 0 := by
      intro i hi
      have := hv.le_width i
      have := hv.nonneg i
      rw [wdzero i hi] at *
      omega
    refine ⟨by omega, beyond, hv.nonneg, ?_⟩
    have tw := hv.twos
    rw [rows] at tw
    have st := rsum_stable beyond (nu.length - (k + 2))
    rw [Nat.add_sub_of_le hrows] at st
    rw [← st, tw]
    simp
  · intro hl
    have hn := hl.nonneg
    have ht : rsum v (k + 2) = t := hl.total
    have le_t : ∀ i, v i ≤ t := by
      intro i
      rcases Nat.lt_or_ge i (k + 2) with hi | hi
      · have := le_rsum hn hi
        omega
      · rw [hl.beyond i hi]
        exact Int.ofNat_zero_le t
    have tot : ∀ i, rsum v i ≤ t := rsum_le_total hl
    have le_w : ∀ i, v i ≤ wd (scaled lam nu t) i := by
      intro i
      rcases Nat.lt_or_ge i (k + 2) with hi | hi
      · rcases Nat.eq_zero_or_pos i with h0 | _
        · subst h0
          rw [hl.zero]
          exact wd0 0
        · exact Int.le_trans (le_t i) (wdpos i hi)
      · rw [hl.beyond i hi]
        exact wd0 i
    have stripS : ∀ i, (scaled lam nu t).out (i + 1) ≤ (scaled lam nu t).inn i := by
      intro i
      simp only [out_scaled, inn_scaled]
      exact Nat.mul_le_mul_left t (hd.strip i)
    refine ⟨fun i hi => hl.beyond i (by omega), hn, le_w, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rows]
      have st := rsum_stable hl.beyond (nu.length - (k + 2))
      rw [Nat.add_sub_of_le hrows] at st
      rw [st, ht]
      simp
    · rw [rows_scaled, rsum_wd_scaled, hd.size]
      push_cast
      rw [Int.mul_add, Int.mul_one]
    · intro i _
      rcases Nat.lt_trichotomy i 1 with h0 | h1 | h2
      · have : i = 0 := by omega
        subst this
        show 0 + v 0 ≤ 0 - 0
        rw [hl.zero]
        omega
      · subst h1
        show (0 + v 0) + v 1 ≤ (0 + wd (scaled lam nu t) 0) - (0 + v 0)
        rw [hl.zero]
        have := le_t 1
        have := wdpos 0 (by omega)
        omega
      · have m1 := tot (i + 1)
        have m2 := tot i
        have m3 : rsum (wd (scaled lam nu t)) 2 ≤ rsum (wd (scaled lam nu t)) i :=
          rsum_mono wd0 (by omega)
        have e3 : rsum (wd (scaled lam nu t)) 2 =
            (0 + wd (scaled lam nu t) 0) + wd (scaled lam nu t) 1 := rfl
        have w0 := wdpos 0 (by omega)
        have w1 := wdpos 1 (by omega)
        have e4 : rsum v (i + 1) = rsum v i + v i := rfl
        omega
    · intro i _ _
      have g := (good_scaled hd.good t).inn_le (i + 1)
      have s := stripS i
      have nn := hn (i + 1)
      unfold wd Skew.width
      omega
    · intro i _ _
      have s := stripS i
      have lw := le_w i
      omega

theorem strip_tableau_countP {lam nu : List Nat} {a k : Nat} (hd : StripDataP lam nu a (k + 2))
    (t : Nat) : HasCount (StretchedTableau lam [a, 1] nu t) (weakCount k t) := by
  have hL := lower_count k t
  have hV : HasCount {v : Nat → Int // Valid (scaled lam nu t) (t * a) (t * 1) v}
      (weakCount k t) :=
    count_of_bijection (fun v => ⟨v.1, (valid_iffP hd t v.1).mpr v.2⟩)
      (by
        intro x y h
        have hv := congrArg Subtype.val h
        exact Subtype.ext hv)
      (fun y => ⟨⟨y.1, (valid_iffP hd t y.1).mp y.2⟩, rfl⟩) hL
  have hG := good_scaled hd.good t
  have hT : HasCount (Tableau (scaled lam nu t) [t * a, t * 1]) (weakCount k t) :=
    count_of_bijection (ofVec (S := scaled lam nu t) (m₁ := t * a) (m₂ := t * 1))
      (by
        intro x y h
        have := congrArg (toVec hG) h
        rwa [(vec_bijection hG _ _).2, (vec_bijection hG _ _).2] at this)
      (fun T => ⟨toVec hG T, (vec_bijection hG _ _).1 T⟩) hV
  exact hT

/-- The family in rank `n`: rows `0, …, k + 1` of the horizontal strip `ν/λ` are
nonempty, all later rows are empty, and `μ = (μ_0, 1, 0, …)`. -/
structure HookStripAt {n : Nat} (k : Nat) (b : PartitionBoundary n) : Prop where
  strip : ∀ i, partD b.nu (i + 1) ≤ partD b.lambda i
  pos : ∀ i, i < k + 2 → partD b.lambda i < partD b.nu i
  empty : ∀ i, k + 2 ≤ i → partD b.lambda i = partD b.nu i
  mu_one : partD b.mu 1 = 1
  mu_rest : ∀ i, 2 ≤ i → partD b.mu i = 0

theorem HookStripAt.rank_ge {n k : Nat} {b : PartitionBoundary n} (h : HookStripAt k b) :
    k + 2 ≤ n := by
  apply Decidable.byContradiction
  intro hn
  have := h.pos n (by omega)
  rw [partD_of_ge _ (Nat.lt_irrefl n), partD_of_ge _ (Nat.lt_irrefl n)] at this
  exact Nat.lt_irrefl 0 this

theorem stripDataP_of {n k : Nat} {b : PartitionBoundary n} (h : HookStripAt k b) :
    StripDataP (lamL b) (nuL b) (partD b.mu 0) (k + 2) := by
  have len : (nuL b).length = n := List.length_ofFn
  have hk := h.rank_ge
  have inn_le : ∀ i, partD b.lambda i ≤ partD b.nu i := by
    intro i
    by_cases hi : i < k + 2
    · exact Nat.le_of_lt (h.pos i hi)
    · rw [h.empty i (by omega)]
      exact Nat.le_refl _
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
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
    exact h.pos i hi
  · intro i hi
    rw [inn_base, out_base, h.empty i hi]
    exact Nat.le_refl _
  · omega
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
      (fun i hi => by simp [h.mu_rest i hi]) (n - 2)
    rw [show n - 2 + 2 = n by omega] at mu2
    simp only [h.mu_one] at mu2
    omega

theorem represents_hookAt {n k : Nat} {b : PartitionBoundary n} (h : HookStripAt k b) :
    Represents b (lamL b) [partD b.mu 0, 1] (nuL b) where
  rows := List.length_ofFn
  lam_eq := getD_ofFn b.lambda
  nu_eq := getD_ofFn b.nu
  mu_eq := fun i => by
    match i with
    | 0 => rfl
    | 1 => exact h.mu_one.symm
    | i + 2 => exact (h.mu_rest (i + 2) (by omega)).symm

theorem contained_hookAt {n k : Nat} {b : PartitionBoundary n} (h : HookStripAt k b) :
    HiveLRCells.Contained b := fun r => by
  have key : partD b.lambda r.val ≤ partD b.nu r.val := by
    by_cases hi : r.val < k + 2
    · exact Nat.le_of_lt (h.pos r.val hi)
    · rw [h.empty r.val (by omega)]
      exact Nat.le_refl _
  rw [partD_of_lt _ r.isLt, partD_of_lt _ r.isLt] at key
  exact key

/-- **Stretching law in any rank.** -/
theorem hook_strip_stretchAt {n k : Nat} (b : PartitionBoundary n) (h : HookStripAt k b)
    (t : Nat) : EhrhartCells.signedStretch b t = weakCount k t :=
  count_unique (SchurBridge.stretched_count (represents_hookAt h) (contained_hookAt h) t)
    (strip_tableau_countP (stripDataP_of h) t)

/-- **All-degree monomial positivity in any rank.** Base value `c = k + 1`; the
stretching function is `(1/k!)·Σ_{i ≤ k} cs_i t^i` with natural-number
coefficients and `cs_k = 1`. -/
theorem hook_strip_positivityAt {n k : Nat} (b : PartitionBoundary n) (h : HookStripAt k b) :
    signedMultiplicity b = k + 1 ∧
      ∃ cs : List Nat, cs.length = k + 1 ∧ cs.getD k 0 = 1 ∧
        ∀ t : Nat, fact k * EhrhartCells.signedStretch b t = evalNat cs t := by
  refine ⟨?_, risingCoeffs k, length_risingCoeffs k, top_risingCoeffs k, fun t => ?_⟩
  · rw [← signed_at_one, hook_strip_stretchAt b h 1, weakCount_one]
  · rw [hook_strip_stretchAt b h t, fact_mul_weakCount]

/-- The rank-`(k + 2)` hypotheses are the special case `n = k + 2`. -/
theorem HookStrip.toAt {k : Nat} {b : PartitionBoundary (k + 2)} (h : HookStrip b) :
    HookStripAt k b where
  strip := h.strip
  pos := h.pos
  empty i hi := by rw [partD_of_ge _ (by omega), partD_of_ge _ (by omega)]
  mu_one := h.mu_one
  mu_rest := h.mu_rest

#print axioms valid_iffP
#print axioms strip_tableau_countP
#print axioms stripDataP_of
#print axioms hook_strip_stretchAt
#print axioms hook_strip_positivityAt
#print axioms HookStrip.toAt

end LeanSigns
