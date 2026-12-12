import SignsTwoRow

/-!
# Hook content on an arbitrary horizontal strip

No condition on where the nonempty rows of the horizontal strip `ν/λ` are: empty
rows may sit above, between or below them, in any rank. With `p ≥ 2` nonempty
rows and `μ = (|ν/λ| − 1, 1)`, for every `t`

  `c^{tν}_{tλ,tμ} = weakCount (p − 2) t = C(t + p − 2, p − 2)`,  `c = p − 1`,

and `(p − 2)! · c^{tν}_{tλ,tμ}` has natural-number monomial coefficients, top
coefficient `1` in degree `p − 2`. The free rows are the nonempty rows after the
first nonempty one; `lowF` enumerates weak compositions on any set of free
positions.
-/

namespace LeanSigns

open GeneralLR TwoLetter TwoLetterStretch
open HiveEhrhart (HasCount count_unique count_of_bijection)
open HiveFlowTransport (Partition PartitionBoundary)
open SchurBridge (partD Represents lamL nuL getD_ofFn partD_of_lt partD_of_ge)
open EhrhartCells.TypeA.Kostant (weakCount weakCount_zero)

/-! ## Weak compositions on an arbitrary set of free positions -/

/-- `v` vanishes from `M` on and at every non-free position, is nonnegative and
sums to `q`. -/
structure LowF (free : Nat → Bool) (M q : Nat) (v : Nat → Int) : Prop where
  out : ∀ i, M ≤ i → v i = 0
  fixed : ∀ i, free i = false → v i = 0
  nonneg : ∀ i, 0 ≤ v i
  total : rsum v M = q

def zeroVec : Nat → Int := fun _ => 0

/-- All `v` with `LowF free M q v`, position by position. -/
def lowF (free : Nat → Bool) : Nat → Nat → List (Nat → Int)
  | 0, q => if q = 0 then [zeroVec] else []
  | M + 1, q => if free M then
      (List.range (q + 1)).flatMap fun j => (lowF free M j).map (extend M (q - j))
    else lowF free M q

/-- The number of free positions below `M`. -/
def nfree (free : Nat → Bool) : Nat → Nat
  | 0 => 0
  | M + 1 => nfree free M + (if free M then 1 else 0)

theorem mem_lowF (free : Nat → Bool) : ∀ (M q : Nat) (v : Nat → Int),
    v ∈ lowF free M q ↔ LowF free M q v
  | 0, q, v => by
    simp only [lowF]
    by_cases hq : q = 0
    · subst hq
      rw [if_pos (rfl : (0 : Nat) = 0), List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => Int.le_refl 0, rfl⟩
      · intro h
        funext i
        exact h.out i (Nat.zero_le i)
    · rw [if_neg hq]
      constructor
      · intro h
        simp at h
      · intro h
        have t := h.total
        have h0 : rsum v 0 = 0 := rfl
        omega
  | M + 1, q, v => by
    by_cases hf : free M = true
    · simp only [lowF, if_pos hf, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨j, hj, w, hw, rfl⟩
        have hl := (mem_lowF free M j w).mp hw
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i hi
          simp only [extend]
          rw [if_neg (by omega)]
          exact hl.out i (by omega)
        · intro i hi
          simp only [extend]
          have hne : i ≠ M := fun e => by subst e; rw [hf] at hi; contradiction
          rw [if_neg hne]
          exact hl.fixed i hi
        · intro i
          simp only [extend]
          split
          · omega
          · exact hl.nonneg i
        · show rsum (extend M (q - j) w) M + extend M (q - j) w M = (q : Int)
          have hc : rsum (extend M (q - j) w) M = rsum w M :=
            rsum_congr_lt (fun i hi => by simp only [extend]; rw [if_neg (by omega)])
          rw [hc, hl.total]
          simp only [extend, if_pos]
          omega
      · intro h
        have hn := rsum_nonneg h.nonneg M
        have hlast := h.nonneg M
        have htot : rsum v M + v M = (q : Int) := h.total
        have hw : rsum (cut M v) M = rsum v M :=
          rsum_congr_lt (fun i hi => by simp only [cut]; rw [if_neg (by omega)])
        have hl : LowF free M (rsum v M).toNat (cut M v) :=
          { out := fun i hi => by
              simp only [cut]
              split
              · rfl
              · exact h.out i (by omega)
            fixed := fun i hi => by
              simp only [cut]
              split
              · rfl
              · exact h.fixed i hi
            nonneg := fun i => by
              simp only [cut]
              split
              · exact Int.le_refl 0
              · exact h.nonneg i
            total := by rw [hw]; omega }
        refine ⟨(rsum v M).toNat, by omega, cut M v, (mem_lowF free M _ _).mpr hl, ?_⟩
        funext i
        simp only [extend, cut]
        by_cases hi : i = M
        · rw [if_pos hi]
          subst hi
          omega
        · rw [if_neg hi, if_neg hi]
    · have hf' : free M = false := by simpa using hf
      simp only [lowF, hf', Bool.false_eq_true, ↓reduceIte]
      rw [mem_lowF free M q v]
      constructor
      · intro h
        refine ⟨fun i hi => h.out i (by omega), h.fixed, h.nonneg, ?_⟩
        show rsum v M + v M = (q : Int)
        rw [h.total, h.out M (Nat.le_refl M), Int.add_zero]
      · intro h
        refine ⟨fun i hi => ?_, h.fixed, h.nonneg, ?_⟩
        · by_cases e : i = M
          · subst e
            exact h.fixed _ hf'
          · exact h.out i (by omega)
        · have t := h.total
          have e : rsum v (M + 1) = rsum v M + v M := rfl
          rw [e, h.fixed M hf', Int.add_zero] at t
          exact t

theorem lowF_nodup (free : Nat → Bool) : ∀ M q : Nat, (lowF free M q).Nodup
  | 0, q => by
    simp only [lowF]
    split
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
  | M + 1, q => by
    by_cases hf : free M = true
    · simp only [lowF, if_pos hf]
      apply List.pairwise_flatMap.mpr
      constructor
      · intro j _
        apply List.pairwise_map.mpr
        apply pairwise_of_mem _ (lowF_nodup free M j)
        intro a b ha hb ne eq
        apply ne
        funext i
        have hai := congrFun eq i
        simp only [extend] at hai
        by_cases hi : i = M
        · rw [((mem_lowF free M j a).mp ha).out i (by omega),
            ((mem_lowF free M j b).mp hb).out i (by omega)]
        · rwa [if_neg hi, if_neg hi] at hai
      · apply (List.nodup_range).imp
        intro a b ne x hx y hy eq
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
        obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hy
        apply ne
        have e1 : rsum (extend M (q - a) w) M = rsum w M :=
          rsum_congr_lt (fun i hi => by simp only [extend]; rw [if_neg (by omega)])
        have e2 : rsum (extend M (q - b) w') M = rsum w' M :=
          rsum_congr_lt (fun i hi => by simp only [extend]; rw [if_neg (by omega)])
        have t1 := ((mem_lowF free M a w).mp hw).total
        have t2 := ((mem_lowF free M b w').mp hw').total
        rw [eq] at e1
        omega
    · have hf' : free M = false := by simpa using hf
      simp only [lowF, hf', Bool.false_eq_true, ↓reduceIte]
      exact lowF_nodup free M q

theorem sum_append_nat' (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem sum_indicator : ∀ q : Nat,
    ((List.range (q + 1)).map (fun j => if j = 0 then 1 else 0)).sum = 1
  | 0 => rfl
  | q + 1 => by
    rw [List.range_succ, List.map_append, sum_append_nat', sum_indicator q]
    simp

theorem length_lowF_zero (free : Nat → Bool) : ∀ M q : Nat, nfree free M = 0 →
    (lowF free M q).length = if q = 0 then 1 else 0
  | 0, q, _ => by
    simp only [lowF]
    split <;> rfl
  | M + 1, q, h => by
    have hf : free M = false := by
      cases e : free M
      · rfl
      · exfalso
        simp [nfree, e] at h
    have hM : nfree free M = 0 := by simpa [nfree, hf] using h
    simp only [lowF, hf, Bool.false_eq_true, ↓reduceIte]
    exact length_lowF_zero free M q hM

theorem length_lowF_succ (free : Nat → Bool) : ∀ (M f q : Nat), nfree free M = f + 1 →
    (lowF free M q).length = weakCount f q
  | 0, f, q, h => by simp [nfree] at h
  | M + 1, f, q, h => by
    cases e : free M
    · have hM : nfree free M = f + 1 := by simpa [nfree, e] using h
      simp only [lowF, e, Bool.false_eq_true, ↓reduceIte]
      exact length_lowF_succ free M f q hM
    · have hM : nfree free M = f := by simp [nfree, e] at h; omega
      simp only [lowF, e, ↓reduceIte, List.length_flatMap, List.length_map]
      cases f with
      | zero =>
        have L : ∀ j, (lowF free M j).length = if j = 0 then 1 else 0 :=
          fun j => length_lowF_zero free M j hM
        simp only [L]
        rw [sum_indicator q]
        rfl
      | succ f =>
        have L : ∀ j, (lowF free M j).length = weakCount f j :=
          fun j => length_lowF_succ free M f j hM
        simp only [L]
        rfl

theorem lowF_count (free : Nat → Bool) (M f q : Nat) (h : nfree free M = f + 1) :
    HasCount {v : Nat → Int // LowF free M q v} (weakCount f q) := by
  have c := EhrhartCells.count_of_list (lowF_nodup free M q) (fun v => mem_lowF free M q v)
  rwa [length_lowF_succ free M f q h] at c

/-! ## Nonempty rows of a skew shape -/

/-- The number of nonempty rows above row `i`. -/
def cntNE (S : Skew) : Nat → Nat
  | 0 => 0
  | i + 1 => cntNE S i + (if S.inn i < S.out i then 1 else 0)

/-- A row is free when it is nonempty and some row above it is nonempty. -/
def freeRow (S : Skew) (i : Nat) : Bool := decide (S.inn i < S.out i ∧ 1 ≤ cntNE S i)

theorem nfree_freeRow (S : Skew) : ∀ M, nfree (freeRow S) M = cntNE S M - 1
  | 0 => rfl
  | M + 1 => by
    have ih := nfree_freeRow S M
    simp only [nfree, cntNE, freeRow, decide_eq_true_eq]
    by_cases h1 : S.inn M < S.out M
    · by_cases h2 : 1 ≤ cntNE S M
      · rw [if_pos ⟨h1, h2⟩, if_pos h1]
        omega
      · rw [if_neg (fun h => h2 h.2), if_pos h1]
        omega
    · rw [if_neg (fun h => h1 h.1), if_neg h1]
      omega

theorem cntNE_le_add (S : Skew) (j : Nat) : ∀ d, cntNE S j ≤ cntNE S (j + d)
  | 0 => Nat.le_refl _
  | d + 1 => by
    have ih := cntNE_le_add S j d
    show cntNE S j ≤ cntNE S (j + d) + (if S.inn (j + d) < S.out (j + d) then 1 else 0)
    split <;> omega

theorem cntNE_mono (S : Skew) {j i : Nat} (h : j ≤ i) : cntNE S j ≤ cntNE S i := by
  have := cntNE_le_add S j (i - j)
  rwa [Nat.add_sub_of_le h] at this

theorem two_le_of_free {S : Skew} {j i : Nat} (hj : j < i) (hf : freeRow S j = true) :
    2 ≤ cntNE S i := by
  simp only [freeRow, decide_eq_true_eq] at hf
  have h1 : cntNE S (j + 1) = cntNE S j + 1 := by
    show cntNE S j + (if S.inn j < S.out j then 1 else 0) = cntNE S j + 1
    rw [if_pos hf.1]
  have := cntNE_mono S (show j + 1 ≤ i from hj)
  omega

theorem rsum_wd_ge_cnt (S : Skew) : ∀ i, (cntNE S i : Int) ≤ rsum (wd S) i
  | 0 => Int.le_refl 0
  | i + 1 => by
    have ih := rsum_wd_ge_cnt S i
    have hw : wd S i = ((S.out i - S.inn i : Nat) : Int) := rfl
    show ((cntNE S i + (if S.inn i < S.out i then 1 else 0) : Nat) : Int) ≤ rsum (wd S) i + wd S i
    split <;> omega

theorem rsum_wd_zero (S : Skew) : ∀ i, cntNE S i = 0 → rsum (wd S) i = 0
  | 0, _ => rfl
  | i + 1, h => by
    have h' : cntNE S i + (if S.inn i < S.out i then 1 else 0) = 0 := h
    have hw : wd S i = ((S.out i - S.inn i : Nat) : Int) := rfl
    show rsum (wd S) i + wd S i = 0
    rw [rsum_wd_zero S i (by split at h' <;> omega)]
    split at h' <;> omega

/-! ## The two-letter conditions on an arbitrary horizontal strip -/

structure StripG (lam nu : List Nat) (a : Nat) : Prop where
  good : Good (base lam nu)
  strip : ∀ i, (base lam nu).out (i + 1) ≤ (base lam nu).inn i
  size : rsum (wd (base lam nu)) nu.length = (a : Int) + 1

theorem valid_iffG {lam nu : List Nat} {a : Nat} (hd : StripG lam nu a) (t : Nat)
    (v : Nat → Int) :
    Valid (scaled lam nu t) (t * a) (t * 1) v ↔ LowF (freeRow (base lam nu)) nu.length t v := by
  have rows : (scaled lam nu t).rows = nu.length := rows_scaled lam nu t
  have wd0 : ∀ i, 0 ≤ wd (scaled lam nu t) i := fun i => Int.ofNat_zero_le _
  have wdS : ∀ i, wd (scaled lam nu t) i = (t : Int) * wd (base lam nu) i := wd_scaled lam nu t
  have wdpos : ∀ i, (base lam nu).inn i < (base lam nu).out i →
      (t : Int) ≤ wd (scaled lam nu t) i := by
    intro i hi
    have h1 : (1 : Int) ≤ wd (base lam nu) i := by
      unfold wd Skew.width
      omega
    rw [wdS]
    have := Int.mul_le_mul_of_nonneg_left h1 (Int.ofNat_zero_le t)
    rwa [Int.mul_one] at this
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
      rw [tw]
      simp
  · intro hl
    have hn := hl.nonneg
    have free0 : freeRow (base lam nu) 0 = false := by
      simp [freeRow, cntNE]
    have hlow : Lower nu.length t v := ⟨hl.fixed 0 free0, hl.out, hl.nonneg, hl.total⟩
    have tot : ∀ i, rsum v i ≤ t := rsum_le_total hlow
    have le_t : ∀ i, v i ≤ t := by
      intro i
      rcases Nat.lt_or_ge i nu.length with hi | hi
      · have := le_rsum hn hi
        have := hl.total
        omega
      · rw [hl.out i hi]
        exact Int.ofNat_zero_le t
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
      simp
    · rw [rows_scaled, rsum_wd_scaled, hd.size]
      push_cast
      rw [Int.mul_add, Int.mul_one]
    · intro i _
      have cnt := rsum_wd_ge_cnt (base lam nu) i
      have big : (t : Int) * (cntNE (base lam nu) i : Int) ≤ rsum (wd (scaled lam nu t)) i := by
        rw [rsumS]
        exact Int.mul_le_mul_of_nonneg_left cnt (Int.ofNat_zero_le t)
      rcases Nat.lt_or_ge (cntNE (base lam nu) i) 2 with c2 | c2
      · have r0 := below i (by omega)
        rcases Nat.lt_or_ge (cntNE (base lam nu) i) 1 with c1 | c1
        · have vi : v i = 0 := by
            apply hl.fixed i
            simp only [freeRow, decide_eq_false_iff_not]
            intro h
            omega
          have := rsum_nonneg wd0 i
          rw [r0, vi]
          omega
        · have one : (t : Int) * 1 ≤ (t : Int) * (cntNE (base lam nu) i : Int) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (Int.ofNat_zero_le t)
          have := le_t i
          rw [r0]
          omega
      · have two : (t : Int) * 2 ≤ (t : Int) * (cntNE (base lam nu) i : Int) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (Int.ofNat_zero_le t)
        have m1 := tot (i + 1)
        have m2 := tot i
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

theorem strip_tableau_countG {lam nu : List Nat} {a k : Nat} (hd : StripG lam nu a)
    (hp : cntNE (base lam nu) nu.length = k + 2) (t : Nat) :
    HasCount (StretchedTableau lam [a, 1] nu t) (weakCount k t) := by
  have hnf : nfree (freeRow (base lam nu)) nu.length = k + 1 := by
    have := nfree_freeRow (base lam nu) nu.length
    omega
  have hL := lowF_count (freeRow (base lam nu)) nu.length k t hnf
  have hV : HasCount {v : Nat → Int // Valid (scaled lam nu t) (t * a) (t * 1) v}
      (weakCount k t) :=
    count_of_bijection (fun v => ⟨v.1, (valid_iffG hd t v.1).mpr v.2⟩)
      (by
        intro x y h
        have hv := congrArg Subtype.val h
        exact Subtype.ext hv)
      (fun y => ⟨⟨y.1, (valid_iffG hd t y.1).mp y.2⟩, rfl⟩) hL
  have hG := good_scaled hd.good t
  have hT : HasCount (Tableau (scaled lam nu t) [t * a, t * 1]) (weakCount k t) :=
    count_of_bijection (ofVec (S := scaled lam nu t) (m₁ := t * a) (m₂ := t * 1))
      (by
        intro x y h
        have := congrArg (toVec hG) h
        rwa [(vec_bijection hG _ _).2, (vec_bijection hG _ _).2] at this)
      (fun T => ⟨toVec hG T, (vec_bijection hG _ _).1 T⟩) hV
  exact hT

/-! ## The boundary statement -/

/-- Any horizontal strip `ν/λ ⊇ ∅` in any rank, with content `μ = (μ_0, 1, 0, …)`. -/
structure HookContentStrip {n : Nat} (b : PartitionBoundary n) : Prop where
  strip : ∀ i, partD b.nu (i + 1) ≤ partD b.lambda i
  contained : ∀ i, partD b.lambda i ≤ partD b.nu i
  mu_one : partD b.mu 1 = 1
  mu_rest : ∀ i, 2 ≤ i → partD b.mu i = 0

/-- The number of nonempty rows of `ν/λ`. -/
def nonemptyRows {n : Nat} (b : PartitionBoundary n) : Nat :=
  cntNE (base (lamL b) (nuL b)) n

theorem HookContentStrip.rank_ge {n : Nat} {b : PartitionBoundary n}
    (h : HookContentStrip b) : 2 ≤ n := by
  apply Decidable.byContradiction
  intro hn
  have := h.mu_one
  rw [partD_of_ge _ (by omega)] at this
  exact absurd this (by decide)

theorem stripG_of {n : Nat} {b : PartitionBoundary n} (h : HookContentStrip b) :
    StripG (lamL b) (nuL b) (partD b.mu 0) := by
  have len : (nuL b).length = n := List.length_ofFn
  have hn := h.rank_ge
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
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

theorem represents_hookContent {n : Nat} {b : PartitionBoundary n} (h : HookContentStrip b) :
    Represents b (lamL b) [partD b.mu 0, 1] (nuL b) where
  rows := List.length_ofFn
  lam_eq := getD_ofFn b.lambda
  nu_eq := getD_ofFn b.nu
  mu_eq := fun i => by
    match i with
    | 0 => rfl
    | 1 => exact h.mu_one.symm
    | i + 2 => exact (h.mu_rest (i + 2) (by omega)).symm

theorem contained_hookContent {n : Nat} {b : PartitionBoundary n} (h : HookContentStrip b) :
    HiveLRCells.Contained b := fun r => by
  have key := h.contained r.val
  rw [partD_of_lt _ r.isLt, partD_of_lt _ r.isLt] at key
  exact key

/-- **Stretching law for every horizontal strip with hook content.** If `ν/λ` has
`k + 2` nonempty rows, in any positions, then `c^{tν}_{tλ,tμ} = weakCount k t`. -/
theorem hook_content_stretch {n k : Nat} (b : PartitionBoundary n) (h : HookContentStrip b)
    (hp : nonemptyRows b = k + 2) (t : Nat) :
    EhrhartCells.signedStretch b t = weakCount k t :=
  count_unique (SchurBridge.stretched_count (represents_hookContent h) (contained_hookContent h) t)
    (strip_tableau_countG (stripG_of h)
      (by rw [show (nuL b).length = n from List.length_ofFn]; exact hp) t)

/-- **All-degree monomial positivity for every horizontal strip with hook content and
at least two nonempty rows.** -/
theorem hook_content_positivity {n k : Nat} (b : PartitionBoundary n) (h : HookContentStrip b)
    (hp : nonemptyRows b = k + 2) :
    signedMultiplicity b = k + 1 ∧
      ∃ cs : List Nat, cs.length = k + 1 ∧ cs.getD k 0 = 1 ∧
        ∀ t : Nat, fact k * EhrhartCells.signedStretch b t = evalNat cs t := by
  refine ⟨?_, risingCoeffs k, length_risingCoeffs k, top_risingCoeffs k, fun t => ?_⟩
  · rw [← signed_at_one, hook_content_stretch b h hp 1, weakCount_one]
  · rw [hook_content_stretch b h hp t, fact_mul_weakCount]

#print axioms mem_lowF
#print axioms lowF_nodup
#print axioms lowF_count
#print axioms nfree_freeRow
#print axioms valid_iffG
#print axioms strip_tableau_countG
#print axioms hook_content_stretch
#print axioms hook_content_positivity

end LeanSigns
