import SchurBridge
import SignsRising

/-!
# Horizontal strips with content `(A − 1, 1)`: LR stretching in every degree

Let `ν/λ` be a horizontal strip of rank `n = k + 2` in which every row is
nonempty (`ν_{i+1} ≤ λ_i` and `λ_i < ν_i`), and let `μ = (A − 1, 1)` with
`A = |ν| − |λ|`. The two-letter bijection of `TwoLetter` identifies the LR
tableaux of shape `tν/tλ` and content `tμ` with the number `v_i` of twos in each
row. Here every such vector has `v_0 = 0`, and the remaining `k + 1` entries are an
arbitrary weak composition of `t`. All other conditions hold automatically. So

  `c^{tν}_{tλ,tμ} = weakCount k t = C(t + k, k)`,

and `k! · c^{tν}_{tλ,tμ} = (t + 1)(t + 2)⋯(t + k)` has natural-number monomial
coefficients. The link to the all-rank signed Schur coefficient `signedStretch`
is `SchurBridge.stretched_count`. Nothing about the expected number enters the
definitions.
-/

namespace LeanSigns

open GeneralLR TwoLetter TwoLetterStretch
open HiveEhrhart (HasCount count_unique count_of_bijection)
open EhrhartCells.TypeA.Kostant (weakCount weakCount_zero)

/-! ## Weak compositions as integer vectors -/

/-- `v` vanishes at `0` and from `m` on, is nonnegative, and sums to `q`. -/
structure Lower (m q : Nat) (v : Nat → Int) : Prop where
  zero : v 0 = 0
  beyond : ∀ i, m ≤ i → v i = 0
  nonneg : ∀ i, 0 ≤ v i
  total : rsum v m = q

/-- Set position `m` to `x`. -/
def extend (m x : Nat) (w : Nat → Int) : Nat → Int :=
  fun i => if i = m then (x : Int) else w i

/-- Set position `m` to `0`. -/
def cut (m : Nat) (v : Nat → Int) : Nat → Int :=
  fun i => if i = m then 0 else v i

/-- The vector with `q` at position `1`. -/
def single (q : Nat) : Nat → Int :=
  fun i => if i = 1 then (q : Int) else 0

/-- All vectors `v` with `Lower (k + 2) q v`, built position by position. -/
def lowers : Nat → Nat → List (Nat → Int)
  | 0, q => [single q]
  | k + 1, q => (List.range (q + 1)).flatMap fun j => (lowers k j).map (extend (k + 2) (q - j))

theorem rsum_congr_lt {f g : Nat → Int} : ∀ {m : Nat}, (∀ i, i < m → f i = g i) →
    rsum f m = rsum g m
  | 0, _ => rfl
  | m + 1, h => by
    show rsum f m + f m = rsum g m + g m
    rw [rsum_congr_lt (fun i hi => h i (by omega)), h m (by omega)]

theorem rsum_nonneg {f : Nat → Int} (h : ∀ i, 0 ≤ f i) : ∀ m, 0 ≤ rsum f m
  | 0 => Int.le_refl 0
  | m + 1 => by
    show 0 ≤ rsum f m + f m
    have := rsum_nonneg h m
    have := h m
    omega

theorem rsum_le_add {f : Nat → Int} (h : ∀ i, 0 ≤ f i) (m : Nat) :
    ∀ d, rsum f m ≤ rsum f (m + d)
  | 0 => Int.le_refl _
  | d + 1 => by
    have ih := rsum_le_add h m d
    have := h (m + d)
    show rsum f m ≤ rsum f (m + d) + f (m + d)
    omega

theorem rsum_mono {f : Nat → Int} (h : ∀ i, 0 ≤ f i) {m m' : Nat} (hm : m ≤ m') :
    rsum f m ≤ rsum f m' := by
  have := rsum_le_add h m (m' - m)
  rwa [Nat.add_sub_of_le hm] at this

theorem le_rsum {f : Nat → Int} (h : ∀ i, 0 ≤ f i) {i m : Nat} (hi : i < m) :
    f i ≤ rsum f m := by
  have h1 := rsum_mono h (show i + 1 ≤ m from hi)
  have h2 := rsum_nonneg h i
  have h3 : rsum f (i + 1) = rsum f i + f i := rfl
  omega

theorem lower_single (q : Nat) : Lower 2 q (single q) where
  zero := by unfold single; split <;> omega
  beyond i hi := by unfold single; split <;> omega
  nonneg i := by unfold single; split <;> omega
  total := by
    show (0 + single q 0) + single q 1 = (q : Int)
    unfold single
    simp

theorem mem_lowers : ∀ (k q : Nat) (v : Nat → Int), v ∈ lowers k q ↔ Lower (k + 2) q v
  | 0, q, v => by
    simp only [lowers, List.mem_singleton]
    constructor
    · rintro rfl
      exact lower_single q
    · intro h
      funext i
      have h0 := h.zero
      have ht : (0 + v 0) + v 1 = (q : Int) := h.total
      have hb := h.beyond i
      unfold single
      by_cases hi : i = 1
      · rw [if_pos hi]
        subst hi
        omega
      · rw [if_neg hi]
        rcases Nat.lt_or_ge i 2 with hl | hl
        · have : i = 0 := by omega
          subst this
          exact h0
        · exact hb hl
  | k + 1, q, v => by
    simp only [lowers, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨j, hj, w, hw, rfl⟩
      have hl := (mem_lowers k j w).mp hw
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [extend]
        rw [if_neg (by omega)]
        exact hl.zero
      · intro i hi
        simp only [extend]
        rw [if_neg (by omega)]
        exact hl.beyond i (by omega)
      · intro i
        simp only [extend]
        split
        · omega
        · exact hl.nonneg i
      · show rsum (extend (k + 2) (q - j) w) (k + 2) + extend (k + 2) (q - j) w (k + 2) = (q : Int)
        have hc : rsum (extend (k + 2) (q - j) w) (k + 2) = rsum w (k + 2) :=
          rsum_congr_lt (fun i hi => by simp only [extend]; rw [if_neg (by omega)])
        rw [hc, hl.total]
        simp only [extend, if_pos]
        omega
    · intro h
      have hn := rsum_nonneg h.nonneg (k + 2)
      have hlast := h.nonneg (k + 2)
      have htot : rsum v (k + 2) + v (k + 2) = (q : Int) := h.total
      have hw : rsum (cut (k + 2) v) (k + 2) = rsum v (k + 2) :=
        rsum_congr_lt (fun i hi => by simp only [cut]; rw [if_neg (by omega)])
      have hl : Lower (k + 2) (rsum v (k + 2)).toNat (cut (k + 2) v) :=
        { zero := by simp only [cut]; rw [if_neg (by omega)]; exact h.zero
          beyond := fun i hi => by
            simp only [cut]
            split
            · rfl
            · exact h.beyond i (by omega)
          nonneg := fun i => by
            simp only [cut]
            split
            · exact Int.le_refl 0
            · exact h.nonneg i
          total := by rw [hw]; omega }
      refine ⟨(rsum v (k + 2)).toNat, by omega, cut (k + 2) v, (mem_lowers k _ _).mpr hl, ?_⟩
      funext i
      simp only [extend, cut]
      by_cases hi : i = k + 2
      · rw [if_pos hi]
        subst hi
        omega
      · rw [if_neg hi, if_neg hi]

theorem pairwise_of_mem {α : Type} {R S : α → α → Prop} :
    ∀ {l : List α}, (∀ a b, a ∈ l → b ∈ l → R a b → S a b) → l.Pairwise R → l.Pairwise S
  | [], _, _ => List.Pairwise.nil
  | a :: l, H, p => by
    rw [List.pairwise_cons] at p ⊢
    exact ⟨fun b hb => H a b List.mem_cons_self (List.mem_cons_of_mem _ hb) (p.1 b hb),
      pairwise_of_mem (fun x y hx hy => H x y (List.mem_cons_of_mem _ hx)
        (List.mem_cons_of_mem _ hy)) p.2⟩

theorem lowers_nodup : ∀ k q : Nat, (lowers k q).Nodup
  | 0, q => List.pairwise_singleton _ _
  | k + 1, q => by
    unfold lowers
    apply List.pairwise_flatMap.mpr
    constructor
    · intro j _
      apply List.pairwise_map.mpr
      apply pairwise_of_mem _ (lowers_nodup k j)
      intro a b ha hb ne eq
      apply ne
      funext i
      have hai := congrFun eq i
      simp only [extend] at hai
      by_cases hi : i = k + 2
      · rw [((mem_lowers k j a).mp ha).beyond i (by omega),
          ((mem_lowers k j b).mp hb).beyond i (by omega)]
      · rwa [if_neg hi, if_neg hi] at hai
    · apply (List.nodup_range).imp
      intro a b ne x hx y hy eq
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hy
      apply ne
      have e1 : rsum (extend (k + 2) (q - a) w) (k + 2) = rsum w (k + 2) :=
        rsum_congr_lt (fun i hi => by simp only [extend]; rw [if_neg (by omega)])
      have e2 : rsum (extend (k + 2) (q - b) w') (k + 2) = rsum w' (k + 2) :=
        rsum_congr_lt (fun i hi => by simp only [extend]; rw [if_neg (by omega)])
      have t1 := ((mem_lowers k a w).mp hw).total
      have t2 := ((mem_lowers k b w').mp hw').total
      rw [eq] at e1
      omega

theorem length_lowers : ∀ k q : Nat, (lowers k q).length = weakCount k q
  | 0, _ => rfl
  | k + 1, q => by
    simp only [lowers, List.length_flatMap, List.length_map, length_lowers k, weakCount]

/-- The weak compositions of `q` into `k + 1` parts, placed at positions `1, …, k + 1`. -/
theorem lower_count (k q : Nat) :
    HasCount {v : Nat → Int // Lower (k + 2) q v} (weakCount k q) := by
  have h := EhrhartCells.count_of_list (lowers_nodup k q) (fun v => mem_lowers k q v)
  rwa [length_lowers] at h

/-! ## Horizontal strips: the two-letter conditions reduce to `Lower` -/

/-- The base shape `ν/λ` is a skew shape and a horizontal strip with every row
nonempty, and the content `(a, 1)` has the size of the shape. -/
structure StripData (lam nu : List Nat) (a : Nat) : Prop where
  good : Good (base lam nu)
  strip : ∀ i, (base lam nu).out (i + 1) ≤ (base lam nu).inn i
  pos : ∀ i, i < nu.length → (base lam nu).inn i < (base lam nu).out i
  size : rsum (wd (base lam nu)) nu.length = (a : Int) + 1

theorem valid_iff {lam nu : List Nat} {a k : Nat} (hd : StripData lam nu a)
    (hR : nu.length = k + 2) (t : Nat) (v : Nat → Int) :
    Valid (scaled lam nu t) (t * a) (t * 1) v ↔ Lower (k + 2) t v := by
  have rows : (scaled lam nu t).rows = k + 2 := by rw [rows_scaled, hR]
  have wd0 : ∀ i, 0 ≤ wd (scaled lam nu t) i := fun i => Int.ofNat_zero_le _
  have wdpos : ∀ i, i < k + 2 → (t : Int) ≤ wd (scaled lam nu t) i := by
    intro i hi
    have h1 : (1 : Int) ≤ wd (base lam nu) i := by
      have := hd.pos i (by omega)
      unfold wd Skew.width
      omega
    rw [wd_scaled]
    have := Int.mul_le_mul_of_nonneg_left h1 (Int.ofNat_zero_le t)
    rwa [Int.mul_one] at this
  constructor
  · intro hv
    have b0 := hv.ballot 0 (by omega)
    have n0 := hv.nonneg 0
    have b0' : 0 + v 0 ≤ 0 - 0 := b0
    refine ⟨by omega, fun i hi => hv.beyond i (by omega), hv.nonneg, ?_⟩
    have tw := hv.twos
    rw [rows] at tw
    rw [tw]
    simp
  · intro hl
    have hn := hl.nonneg
    have ht : rsum v (k + 2) = t := hl.total
    have le_t : ∀ i, i < k + 2 → v i ≤ t := by
      intro i hi
      have := le_rsum hn hi
      omega
    have le_w : ∀ i, v i ≤ wd (scaled lam nu t) i := by
      intro i
      rcases Nat.lt_or_ge i (k + 2) with hi | hi
      · rcases Nat.eq_zero_or_pos i with h0 | _
        · subst h0
          rw [hl.zero]
          exact wd0 0
        · exact Int.le_trans (le_t i hi) (wdpos i hi)
      · rw [hl.beyond i hi]
        exact wd0 i
    have stripS : ∀ i, (scaled lam nu t).out (i + 1) ≤ (scaled lam nu t).inn i := by
      intro i
      simp only [out_scaled, inn_scaled]
      exact Nat.mul_le_mul_left t (hd.strip i)
    refine ⟨fun i hi => hl.beyond i (by omega), hn, le_w, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rows, ht]
      simp
    · rw [rows_scaled, rsum_wd_scaled, hd.size]
      push_cast
      rw [Int.mul_add, Int.mul_one]
    · intro i hi
      rw [rows] at hi
      rcases Nat.lt_trichotomy i 1 with h0 | h1 | h2
      · have : i = 0 := by omega
        subst this
        show 0 + v 0 ≤ 0 - 0
        rw [hl.zero]
        omega
      · subst h1
        show (0 + v 0) + v 1 ≤ (0 + wd (scaled lam nu t) 0) - (0 + v 0)
        rw [hl.zero]
        have := le_t 1 hi
        have := wdpos 0 (by omega)
        omega
      · have m1 : rsum v (i + 1) ≤ t := by
          have := rsum_mono hn (show i + 1 ≤ k + 2 by omega)
          omega
        have m2 : rsum v i ≤ t := by
          have := rsum_mono hn (show i ≤ k + 2 by omega)
          omega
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

/-- **Tableau count.** For a horizontal strip `ν/λ` with `k + 2` nonempty rows and
content `(a, 1)` of the right size, the LR tableaux of shape `tν/tλ` and content
`t·(a, 1)` number `weakCount k t`, for every `t`. -/
theorem strip_tableau_count {lam nu : List Nat} {a k : Nat} (hd : StripData lam nu a)
    (hR : nu.length = k + 2) (t : Nat) :
    HasCount (StretchedTableau lam [a, 1] nu t) (weakCount k t) := by
  have hL := lower_count k t
  have hV : HasCount {v : Nat → Int // Valid (scaled lam nu t) (t * a) (t * 1) v}
      (weakCount k t) :=
    count_of_bijection (fun v => ⟨v.1, (valid_iff hd hR t v.1).mpr v.2⟩)
      (by
        intro x y h
        have hv := congrArg Subtype.val h
        exact Subtype.ext hv)
      (fun y => ⟨⟨y.1, (valid_iff hd hR t y.1).mp y.2⟩, rfl⟩) hL
  have hG := good_scaled hd.good t
  have hT : HasCount (Tableau (scaled lam nu t) [t * a, t * 1]) (weakCount k t) :=
    count_of_bijection (ofVec (S := scaled lam nu t) (m₁ := t * a) (m₂ := t * 1))
      (by
        intro x y h
        have := congrArg (toVec hG) h
        rwa [(vec_bijection hG _ _).2, (vec_bijection hG _ _).2] at this)
      (fun T => ⟨toVec hG T, (vec_bijection hG _ _).1 T⟩) hV
  exact hT

#print axioms mem_lowers
#print axioms lowers_nodup
#print axioms lower_count
#print axioms valid_iff
#print axioms strip_tableau_count

end LeanSigns
