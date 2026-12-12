import SignsPadded

/-!
# Two-row content `(A − m, m)` on wide horizontal strips

Generalisation of `SignsPadded` from `m = 1` to any `m ≥ 1`. Rank `n` is arbitrary;
rows `0, …, k + 1` of the horizontal strip `ν/λ` have width at least `m`, later rows
are empty, and `μ = (μ_0, m, 0, …, 0)`. Then for every `t`

  `c^{tν}_{tλ,tμ} = weakCount k (m·t) = C(m t + k, k)`,  `c = C(m + k, k)`,

and `k! · c^{tν}_{tλ,tμ} = (m t + 1)(m t + 2)⋯(m t + k)` has natural-number monomial
coefficients `(risingCoeffs k)_i · m^i`, top coefficient `m^k`, degree exactly `k`.
The proof is the one of `SignsPadded`: the twos of the lower `k + 1` rows form an
arbitrary weak composition of `m t`, and every other two-letter condition holds
because each row is at least `m` wide.
-/

namespace LeanSigns

open GeneralLR TwoLetter TwoLetterStretch
open HiveEhrhart (HasCount count_unique count_of_bijection)
open HiveFlowTransport (Partition PartitionBoundary)
open SchurBridge (partD Represents lamL nuL getD_ofFn partD_of_lt partD_of_ge)
open EhrhartCells.TypeA.Kostant (weakCount)

/-! ## Rescaling the variable of a coefficient list -/

/-- `scaleVar m [c₀, c₁, …] = [c₀, c₁ m, c₂ m², …]`. -/
def scaleVar (m : Nat) : List Nat → List Nat
  | [] => []
  | c :: cs => c :: (scaleVar m cs).map (m * ·)

theorem evalNat_scaleVar (m t : Nat) : ∀ cs : List Nat,
    evalNat (scaleVar m cs) t = evalNat cs (m * t)
  | [] => rfl
  | c :: cs => by
    simp only [scaleVar, evalNat, evalNat_map_mul, evalNat_scaleVar m t cs]
    rw [← Nat.mul_assoc, Nat.mul_comm t m]

theorem length_scaleVar (m : Nat) : ∀ cs : List Nat, (scaleVar m cs).length = cs.length
  | [] => rfl
  | c :: cs => by simp [scaleVar, length_scaleVar m cs]

theorem getD_scaleVar (m : Nat) : ∀ (cs : List Nat) (i : Nat),
    (scaleVar m cs).getD i 0 = m ^ i * cs.getD i 0
  | [], i => by simp [scaleVar]
  | c :: cs, 0 => by simp [scaleVar]
  | c :: cs, i + 1 => by
    simp only [scaleVar, List.getD_cons_succ, getD_map_mul, getD_scaleVar m cs i, Nat.pow_succ]
    rw [← Nat.mul_assoc, Nat.mul_comm m]

/-! ## The two-letter conditions on wide strips -/

/-- `k + 2` leading rows of width at least `m`, empty rows after them. -/
structure WideStrip (lam nu : List Nat) (a m p : Nat) : Prop where
  good : Good (base lam nu)
  strip : ∀ i, (base lam nu).out (i + 1) ≤ (base lam nu).inn i
  wide : ∀ i, i < p → (base lam nu).inn i + m ≤ (base lam nu).out i
  empty : ∀ i, p ≤ i → (base lam nu).out i ≤ (base lam nu).inn i
  le_rows : p ≤ nu.length
  size : rsum (wd (base lam nu)) nu.length = (a : Int) + m

theorem valid_iffW {lam nu : List Nat} {a m k : Nat} (hd : WideStrip lam nu a m (k + 2))
    (t : Nat) (v : Nat → Int) :
    Valid (scaled lam nu t) (t * a) (t * m) v ↔ Lower (k + 2) (t * m) v := by
  have rows : (scaled lam nu t).rows = nu.length := rows_scaled lam nu t
  have hrows := hd.le_rows
  have wd0 : ∀ i, 0 ≤ wd (scaled lam nu t) i := fun i => Int.ofNat_zero_le _
  have wdpos : ∀ i, i < k + 2 → ((t * m : Nat) : Int) ≤ wd (scaled lam nu t) i := by
    intro i hi
    have h1 : (m : Int) ≤ wd (base lam nu) i := by
      have := hd.wide i hi
      unfold wd Skew.width
      omega
    rw [wd_scaled]
    have := Int.mul_le_mul_of_nonneg_left h1 (Int.ofNat_zero_le t)
    rw [Int.natCast_mul]
    exact this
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
  · intro hl
    have hn := hl.nonneg
    have ht : rsum v (k + 2) = ((t * m : Nat) : Int) := hl.total
    have le_t : ∀ i, v i ≤ ((t * m : Nat) : Int) := by
      intro i
      rcases Nat.lt_or_ge i (k + 2) with hi | hi
      · have := le_rsum hn hi
        omega
      · rw [hl.beyond i hi]
        exact Int.ofNat_zero_le _
    have tot : ∀ i, rsum v i ≤ ((t * m : Nat) : Int) := rsum_le_total hl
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
    · rw [rows_scaled, rsum_wd_scaled, hd.size]
      push_cast
      rw [Int.mul_add]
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

theorem strip_tableau_countW {lam nu : List Nat} {a m k : Nat}
    (hd : WideStrip lam nu a m (k + 2)) (t : Nat) :
    HasCount (StretchedTableau lam [a, m] nu t) (weakCount k (t * m)) := by
  have hL := lower_count k (t * m)
  have hV : HasCount {v : Nat → Int // Valid (scaled lam nu t) (t * a) (t * m) v}
      (weakCount k (t * m)) :=
    count_of_bijection (fun v => ⟨v.1, (valid_iffW hd t v.1).mpr v.2⟩)
      (by
        intro x y h
        have hv := congrArg Subtype.val h
        exact Subtype.ext hv)
      (fun y => ⟨⟨y.1, (valid_iffW hd t y.1).mp y.2⟩, rfl⟩) hL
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

/-- The family in rank `n`: rows `0, …, k + 1` of the horizontal strip `ν/λ` have
width at least `m ≥ 1`, all later rows are empty, and `μ = (μ_0, m, 0, …)`. -/
structure TwoRowStrip {n : Nat} (k m : Nat) (b : PartitionBoundary n) : Prop where
  m_pos : 1 ≤ m
  strip : ∀ i, partD b.nu (i + 1) ≤ partD b.lambda i
  wide : ∀ i, i < k + 2 → partD b.lambda i + m ≤ partD b.nu i
  empty : ∀ i, k + 2 ≤ i → partD b.lambda i = partD b.nu i
  mu_one : partD b.mu 1 = m
  mu_rest : ∀ i, 2 ≤ i → partD b.mu i = 0

theorem TwoRowStrip.rank_ge {n k m : Nat} {b : PartitionBoundary n} (h : TwoRowStrip k m b) :
    k + 2 ≤ n := by
  apply Decidable.byContradiction
  intro hn
  have := h.wide n (by omega)
  have := h.m_pos
  rw [partD_of_ge _ (Nat.lt_irrefl n), partD_of_ge _ (Nat.lt_irrefl n)] at *
  omega

theorem wideStrip_of {n k m : Nat} {b : PartitionBoundary n} (h : TwoRowStrip k m b) :
    WideStrip (lamL b) (nuL b) (partD b.mu 0) m (k + 2) := by
  have len : (nuL b).length = n := List.length_ofFn
  have hk := h.rank_ge
  have inn_le : ∀ i, partD b.lambda i ≤ partD b.nu i := by
    intro i
    by_cases hi : i < k + 2
    · have := h.wide i hi
      omega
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
    exact h.wide i hi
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

theorem represents_twoRow {n k m : Nat} {b : PartitionBoundary n} (h : TwoRowStrip k m b) :
    Represents b (lamL b) [partD b.mu 0, m] (nuL b) where
  rows := List.length_ofFn
  lam_eq := getD_ofFn b.lambda
  nu_eq := getD_ofFn b.nu
  mu_eq := fun i => by
    match i with
    | 0 => rfl
    | 1 => exact h.mu_one.symm
    | i + 2 => exact (h.mu_rest (i + 2) (by omega)).symm

theorem contained_twoRow {n k m : Nat} {b : PartitionBoundary n} (h : TwoRowStrip k m b) :
    HiveLRCells.Contained b := fun r => by
  have key : partD b.lambda r.val ≤ partD b.nu r.val := by
    by_cases hi : r.val < k + 2
    · have := h.wide r.val hi
      omega
    · rw [h.empty r.val (by omega)]
      exact Nat.le_refl _
  rw [partD_of_lt _ r.isLt, partD_of_lt _ r.isLt] at key
  exact key

/-- **Stretching law.** `c^{tν}_{tλ,tμ} = weakCount k (t·m) = C(m t + k, k)` for every `t`. -/
theorem two_row_stretch {n k m : Nat} (b : PartitionBoundary n) (h : TwoRowStrip k m b)
    (t : Nat) : EhrhartCells.signedStretch b t = weakCount k (t * m) :=
  count_unique (SchurBridge.stretched_count (represents_twoRow h) (contained_twoRow h) t)
    (strip_tableau_countW (wideStrip_of h) t)

/-- **All-degree monomial positivity for two-row content on wide strips.** The base
value is `c = weakCount k m = C(m + k, k)`. The stretching function is
`(1/k!)·Σ_{i ≤ k} cs_i t^i` with natural-number coefficients, `cs_k = m^k ≥ 1`,
degree exactly `k`. -/
theorem two_row_positivity {n k m : Nat} (b : PartitionBoundary n) (h : TwoRowStrip k m b) :
    signedMultiplicity b = weakCount k m ∧
      ∃ cs : List Nat, cs.length = k + 1 ∧ cs.getD k 0 = m ^ k ∧ 1 ≤ cs.getD k 0 ∧
        ∀ t : Nat, fact k * EhrhartCells.signedStretch b t = evalNat cs t := by
  refine ⟨?_, scaleVar m (risingCoeffs k), ?_, ?_, ?_, fun t => ?_⟩
  · rw [← signed_at_one, two_row_stretch b h 1, Nat.one_mul]
  · rw [length_scaleVar, length_risingCoeffs]
  · rw [getD_scaleVar, top_risingCoeffs, Nat.mul_one]
  · rw [getD_scaleVar, top_risingCoeffs, Nat.mul_one]
    exact Nat.pow_pos h.m_pos
  · rw [two_row_stretch b h t, fact_mul_weakCount, evalNat_scaleVar, Nat.mul_comm t m]

/-- The hook case `m = 1` is `HookStripAt`. -/
theorem HookStripAt.toTwoRow {n k : Nat} {b : PartitionBoundary n} (h : HookStripAt k b) :
    TwoRowStrip k 1 b where
  m_pos := Nat.le_refl 1
  strip := h.strip
  wide i hi := h.pos i hi
  empty := h.empty
  mu_one := h.mu_one
  mu_rest := h.mu_rest

#print axioms evalNat_scaleVar
#print axioms getD_scaleVar
#print axioms valid_iffW
#print axioms strip_tableau_countW
#print axioms two_row_stretch
#print axioms two_row_positivity
#print axioms HookStripAt.toTwoRow

end LeanSigns
