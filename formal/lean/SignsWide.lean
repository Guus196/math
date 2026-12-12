import SignsGeneral

/-!
# Two-row content on an arbitrary wide horizontal strip

Common generalisation of `SignsTwoRow` (nonempty rows on top) and `SignsGeneral`
(content `(A − 1, 1)`, nonempty rows anywhere). The horizontal strip `ν/λ` may have
empty rows anywhere, in any rank; every nonempty row has width at least `m ≥ 1`;
there are `k + 2` nonempty rows; `μ = (μ_0, m, 0, …)`. Then for every `t`

  `c^{tν}_{tλ,tμ} = weakCount k (m·t) = C(m t + k, k)`,  `c = C(m + k, k)`,

and `k! · c^{tν}_{tλ,tμ}` has natural-number monomial coefficients, top coefficient
`m^k ≥ 1` in degree `k`.
-/

namespace LeanSigns

open GeneralLR TwoLetter TwoLetterStretch
open HiveEhrhart (HasCount count_unique count_of_bijection)
open HiveFlowTransport (Partition PartitionBoundary)
open SchurBridge (partD Represents lamL nuL getD_ofFn partD_of_lt partD_of_ge)
open EhrhartCells.TypeA.Kostant (weakCount)

/-! ## Running widths above a row -/

theorem rsum_wd_ge_one (S : Skew) (m : Nat)
    (hw : ∀ i, S.inn i < S.out i → S.inn i + m ≤ S.out i) :
    ∀ i, 1 ≤ cntNE S i → (m : Int) ≤ rsum (wd S) i
  | 0, h => by
    have : cntNE S 0 = 0 := rfl
    omega
  | i + 1, h => by
    have hwd : wd S i = ((S.out i - S.inn i : Nat) : Int) := rfl
    have hr : 0 ≤ rsum (wd S) i := rsum_nonneg (fun j => Int.ofNat_zero_le _) i
    have h' : 1 ≤ cntNE S i + (if S.inn i < S.out i then 1 else 0) := h
    show (m : Int) ≤ rsum (wd S) i + wd S i
    by_cases hc : 1 ≤ cntNE S i
    · have := rsum_wd_ge_one S m hw i hc
      omega
    · by_cases hne : S.inn i < S.out i
      · have := hw i hne
        omega
      · rw [if_neg hne] at h'
        omega

theorem rsum_wd_ge_two (S : Skew) (m : Nat)
    (hw : ∀ i, S.inn i < S.out i → S.inn i + m ≤ S.out i) :
    ∀ i, 2 ≤ cntNE S i → (m : Int) + m ≤ rsum (wd S) i
  | 0, h => by
    have : cntNE S 0 = 0 := rfl
    omega
  | i + 1, h => by
    have hwd : wd S i = ((S.out i - S.inn i : Nat) : Int) := rfl
    have h' : 2 ≤ cntNE S i + (if S.inn i < S.out i then 1 else 0) := h
    show (m : Int) + m ≤ rsum (wd S) i + wd S i
    by_cases hc : 2 ≤ cntNE S i
    · have := rsum_wd_ge_two S m hw i hc
      omega
    · by_cases hne : S.inn i < S.out i
      · rw [if_pos hne] at h'
        have := hw i hne
        have := rsum_wd_ge_one S m hw i (by omega)
        omega
      · rw [if_neg hne] at h'
        omega

/-! ## The two-letter conditions -/

structure StripGW (lam nu : List Nat) (a m : Nat) : Prop where
  good : Good (base lam nu)
  strip : ∀ i, (base lam nu).out (i + 1) ≤ (base lam nu).inn i
  wide : ∀ i, (base lam nu).inn i < (base lam nu).out i →
    (base lam nu).inn i + m ≤ (base lam nu).out i
  size : rsum (wd (base lam nu)) nu.length = (a : Int) + m

theorem valid_iffGW {lam nu : List Nat} {a m : Nat} (hd : StripGW lam nu a m) (t : Nat)
    (v : Nat → Int) :
    Valid (scaled lam nu t) (t * a) (t * m) v ↔
      LowF (freeRow (base lam nu)) nu.length (t * m) v := by
  have rows : (scaled lam nu t).rows = nu.length := rows_scaled lam nu t
  have wd0 : ∀ i, 0 ≤ wd (scaled lam nu t) i := fun i => Int.ofNat_zero_le _
  have wdS : ∀ i, wd (scaled lam nu t) i = (t : Int) * wd (base lam nu) i := wd_scaled lam nu t
  have tm : ((t * m : Nat) : Int) = (t : Int) * (m : Int) := Int.natCast_mul t m
  have wdpos : ∀ i, (base lam nu).inn i < (base lam nu).out i →
      ((t * m : Nat) : Int) ≤ wd (scaled lam nu t) i := by
    intro i hi
    have h1 : (m : Int) ≤ wd (base lam nu) i := by
      have := hd.wide i hi
      unfold wd Skew.width
      omega
    rw [wdS, tm]
    exact Int.mul_le_mul_of_nonneg_left h1 (Int.ofNat_zero_le t)
  have wdzero : ∀ i, ¬ (base lam nu).inn i < (base lam nu).out i →
      wd (scaled lam nu t) i = 0 := by
    intro i hi
    have h1 : wd (base lam nu) i = 0 := by
      unfold wd Skew.width
      omega
    rw [wdS, h1, Int.mul_zero]
  have rsumS : ∀ i, rsum (wd (scaled lam nu t)) i = (t : Int) * rsum (wd (base lam nu)) i :=
    rsum_wd_scaled lam nu t
  constructor
  · intro hv
    refine ⟨fun i hi => hv.beyond i (by omega), ?_, hv.nonneg, ?_⟩
    · intro i hi
      simp only [freeRow, decide_eq_false_iff_not] at hi
      by_cases hne : (base lam nu).inn i < (base lam nu).out i
      · have hc : cntNE (base lam nu) i = 0 := by
          rcases Nat.eq_zero_or_pos (cntNE (base lam nu) i) with h0 | h0
          · exact h0
          · exact (hi ⟨hne, by omega⟩).elim
        by_cases hr : i < nu.length
        · have b := hv.ballot i (by omega)
          rw [rsumS, rsum_wd_zero _ i hc, Int.mul_zero] at b
          have := rsum_nonneg hv.nonneg i
          have := hv.nonneg i
          omega
        · exact hv.beyond i (by omega)
      · have := hv.le_width i
        have := hv.nonneg i
        rw [wdzero i hne] at *
        omega
    · have tw := hv.twos
      rw [rows] at tw
      exact tw
  · intro hl
    have hn := hl.nonneg
    have free0 : freeRow (base lam nu) 0 = false := by
      simp [freeRow, cntNE]
    have hlow : Lower nu.length (t * m) v := ⟨hl.fixed 0 free0, hl.out, hl.nonneg, hl.total⟩
    have tot : ∀ i, rsum v i ≤ ((t * m : Nat) : Int) := rsum_le_total hlow
    have le_t : ∀ i, v i ≤ ((t * m : Nat) : Int) := by
      intro i
      rcases Nat.lt_or_ge i nu.length with hi | hi
      · have := le_rsum hn hi
        have := hl.total
        omega
      · rw [hl.out i hi]
        exact Int.ofNat_zero_le _
    have le_w : ∀ i, v i ≤ wd (scaled lam nu t) i := by
      intro i
      cases e : freeRow (base lam nu) i
      · rw [hl.fixed i e]
        exact wd0 i
      · have hf := e
        simp only [freeRow, decide_eq_true_eq] at hf
        exact Int.le_trans (le_t i) (wdpos i hf.1)
    have stripS : ∀ i, (scaled lam nu t).out (i + 1) ≤ (scaled lam nu t).inn i := by
      intro i
      simp only [out_scaled, inn_scaled]
      exact Nat.mul_le_mul_left t (hd.strip i)
    have below : ∀ i, cntNE (base lam nu) i ≤ 1 → rsum v i = 0 := by
      intro i hi
      have z : ∀ j, j < i → v j = 0 := by
        intro j hj
        cases e : freeRow (base lam nu) j
        · exact hl.fixed j e
        · have := two_le_of_free hj e
          omega
      rw [rsum_congr_lt (g := fun _ => 0) z, rsum_zero]
    refine ⟨fun i hi => hl.out i (by omega), hn, le_w, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rows, hl.total]
    · rw [rows_scaled, rsum_wd_scaled, hd.size]
      push_cast
      rw [Int.mul_add]
    · intro i _
      have wpos := rsum_nonneg wd0 i
      rcases Nat.lt_or_ge (cntNE (base lam nu) i) 2 with c2 | c2
      · have r0 := below i (by omega)
        rcases Nat.lt_or_ge (cntNE (base lam nu) i) 1 with c1 | c1
        · have vi : v i = 0 := by
            apply hl.fixed i
            simp only [freeRow, decide_eq_false_iff_not]
            intro h
            omega
          rw [r0, vi]
          omega
        · have g1 := rsum_wd_ge_one (base lam nu) m hd.wide i c1
          have s1 : (t : Int) * m ≤ (t : Int) * rsum (wd (base lam nu)) i :=
            Int.mul_le_mul_of_nonneg_left g1 (Int.ofNat_zero_le t)
          have := le_t i
          rw [r0, rsumS]
          omega
      · have g2 := rsum_wd_ge_two (base lam nu) m hd.wide i c2
        have s2 : (t : Int) * (m + m) ≤ (t : Int) * rsum (wd (base lam nu)) i :=
          Int.mul_le_mul_of_nonneg_left g2 (Int.ofNat_zero_le t)
        rw [Int.mul_add] at s2
        have m1 := tot (i + 1)
        have m2 := tot i
        have e4 : rsum v (i + 1) = rsum v i + v i := rfl
        rw [rsumS]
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

theorem strip_tableau_countGW {lam nu : List Nat} {a m k : Nat} (hd : StripGW lam nu a m)
    (hp : cntNE (base lam nu) nu.length = k + 2) (t : Nat) :
    HasCount (StretchedTableau lam [a, m] nu t) (weakCount k (t * m)) := by
  have hnf : nfree (freeRow (base lam nu)) nu.length = k + 1 := by
    have := nfree_freeRow (base lam nu) nu.length
    omega
  have hL := lowF_count (freeRow (base lam nu)) nu.length k (t * m) hnf
  have hV : HasCount {v : Nat → Int // Valid (scaled lam nu t) (t * a) (t * m) v}
      (weakCount k (t * m)) :=
    count_of_bijection (fun v => ⟨v.1, (valid_iffGW hd t v.1).mpr v.2⟩)
      (by
        intro x y h
        have hv := congrArg Subtype.val h
        exact Subtype.ext hv)
      (fun y => ⟨⟨y.1, (valid_iffGW hd t y.1).mp y.2⟩, rfl⟩) hL
  have hG := good_scaled hd.good t
  have hT : HasCount (Tableau (scaled lam nu t) [t * a, t * m]) (weakCount k (t * m)) :=
    count_of_bijection (ofVec (S := scaled lam nu t) (m₁ := t * a) (m₂ := t * m))
      (by
        intro x y h
        have := congrArg (toVec hG) h
        rwa [(vec_bijection hG _ _).2, (vec_bijection hG _ _).2] at this)
      (fun T => ⟨toVec hG T, (vec_bijection hG _ _).1 T⟩) hV
  exact hT

/-! ## The boundary statement -/

/-- Any horizontal strip `ν/λ ⊇ ∅` in any rank whose nonempty rows all have width at
least `m ≥ 1`, with content `μ = (μ_0, m, 0, …)`. -/
structure WideContentStrip {n : Nat} (m : Nat) (b : PartitionBoundary n) : Prop where
  m_pos : 1 ≤ m
  strip : ∀ i, partD b.nu (i + 1) ≤ partD b.lambda i
  contained : ∀ i, partD b.lambda i ≤ partD b.nu i
  wide : ∀ i, partD b.lambda i < partD b.nu i → partD b.lambda i + m ≤ partD b.nu i
  mu_one : partD b.mu 1 = m
  mu_rest : ∀ i, 2 ≤ i → partD b.mu i = 0

theorem WideContentStrip.rank_ge {n m : Nat} {b : PartitionBoundary n}
    (h : WideContentStrip m b) : 2 ≤ n := by
  apply Decidable.byContradiction
  intro hn
  have h1 := h.mu_one
  have h2 := h.m_pos
  rw [partD_of_ge _ (by omega)] at h1
  omega

theorem stripGW_of {n m : Nat} {b : PartitionBoundary n} (h : WideContentStrip m b) :
    StripGW (lamL b) (nuL b) (partD b.mu 0) m := by
  have len : (nuL b).length = n := List.length_ofFn
  have hn := h.rank_ge
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    rw [inn_base, inn_base]
    exact partD_anti _ i
  · intro i
    rw [out_base, out_base]
    exact partD_anti _ i
  · intro i
    rw [inn_base, out_base]
    exact h.contained i
  · intro i
    rw [out_base, inn_base]
    exact h.strip i
  · intro i hi
    rw [inn_base, out_base] at hi ⊢
    exact h.wide i hi
  · rw [len]
    have wd_eq : ∀ i, wd (base (lamL b) (nuL b)) i =
        (partD b.nu i : Int) - (partD b.lambda i : Int) := by
      intro i
      unfold wd Skew.width
      rw [out_base, inn_base]
      have := h.contained i
      omega
    rw [rsum_congr wd_eq, rsum_sub]
    have bal := b.balance
    rw [size_eq_rsum, size_eq_rsum, size_eq_rsum] at bal
    have mu2 := rsum_head_two (f := fun i => (partD b.mu i : Int))
      (fun i hi => by simp [h.mu_rest i hi]) (n - 2)
    rw [show n - 2 + 2 = n by omega] at mu2
    simp only [h.mu_one] at mu2
    omega

theorem represents_wideContent {n m : Nat} {b : PartitionBoundary n}
    (h : WideContentStrip m b) : Represents b (lamL b) [partD b.mu 0, m] (nuL b) where
  rows := List.length_ofFn
  lam_eq := getD_ofFn b.lambda
  nu_eq := getD_ofFn b.nu
  mu_eq := fun i => by
    match i with
    | 0 => rfl
    | 1 => exact h.mu_one.symm
    | i + 2 => exact (h.mu_rest (i + 2) (by omega)).symm

theorem contained_wideContent {n m : Nat} {b : PartitionBoundary n}
    (h : WideContentStrip m b) : HiveLRCells.Contained b := fun r => by
  have key := h.contained r.val
  rw [partD_of_lt _ r.isLt, partD_of_lt _ r.isLt] at key
  exact key

/-- **Stretching law for two-row content on any wide horizontal strip.** If `ν/λ` has
`k + 2` nonempty rows, in any positions, each at least `m` wide, then
`c^{tν}_{tλ,tμ} = weakCount k (t·m) = C(m t + k, k)`. -/
theorem wide_content_stretch {n k m : Nat} (b : PartitionBoundary n)
    (h : WideContentStrip m b) (hp : nonemptyRows b = k + 2) (t : Nat) :
    EhrhartCells.signedStretch b t = weakCount k (t * m) :=
  count_unique
    (SchurBridge.stretched_count (represents_wideContent h) (contained_wideContent h) t)
    (strip_tableau_countGW (stripGW_of h)
      (by rw [show (nuL b).length = n from List.length_ofFn]; exact hp) t)

/-- **All-degree monomial positivity for two-row content on any wide horizontal strip.**
`c = weakCount k m = C(m + k, k)`, and `k! · c^{tν}_{tλ,tμ} = Σ_{i ≤ k} cs_i t^i` with
natural-number coefficients, `cs_k = m^k ≥ 1`. -/
theorem wide_content_positivity {n k m : Nat} (b : PartitionBoundary n)
    (h : WideContentStrip m b) (hp : nonemptyRows b = k + 2) :
    signedMultiplicity b = weakCount k m ∧
      ∃ cs : List Nat, cs.length = k + 1 ∧ cs.getD k 0 = m ^ k ∧ 1 ≤ cs.getD k 0 ∧
        ∀ t : Nat, fact k * EhrhartCells.signedStretch b t = evalNat cs t := by
  refine ⟨?_, scaleVar m (risingCoeffs k), ?_, ?_, ?_, fun t => ?_⟩
  · rw [← signed_at_one, wide_content_stretch b h hp 1, Nat.one_mul]
  · rw [length_scaleVar, length_risingCoeffs]
  · rw [getD_scaleVar, top_risingCoeffs, Nat.mul_one]
  · rw [getD_scaleVar, top_risingCoeffs, Nat.mul_one]
    exact Nat.pow_pos h.m_pos
  · rw [wide_content_stretch b h hp t, fact_mul_weakCount, evalNat_scaleVar, Nat.mul_comm t m]

/-- The hook case `m = 1` is `HookContentStrip`. -/
theorem HookContentStrip.toWide {n : Nat} {b : PartitionBoundary n} (h : HookContentStrip b) :
    WideContentStrip 1 b where
  m_pos := Nat.le_refl 1
  strip := h.strip
  contained := h.contained
  wide _ hi := hi
  mu_one := h.mu_one
  mu_rest := h.mu_rest

#print axioms rsum_wd_ge_one
#print axioms rsum_wd_ge_two
#print axioms valid_iffGW
#print axioms strip_tableau_countGW
#print axioms wide_content_stretch
#print axioms wide_content_positivity
#print axioms HookContentStrip.toWide

end LeanSigns
