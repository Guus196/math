import TriContentPairs
import AnyContentStretch

/-!
# Day 12 · three-letter LR tableaux on a wide horizontal strip

Let `ν/λ` be a horizontal strip (`ν_{i+1} ≤ λ_i`) in any rank, with empty rows anywhere,
whose nonempty rows all have width at least `m₁`, and let the content be
`μ = (a, m₁, m₂)`. For a genuine LR tableau (`GeneralLR.IsLR`) of shape `tν/tλ` and
content `tμ`, let `x_i` and `y_i` be the numbers of letters `2` and `3` in row `i`.

* `proj_ballot`: `(x, y)` satisfies `Ballot2 free R (t m₁) (t m₂)`, where `R` is the
  number of rows and `free` marks the nonempty rows below the first nonempty row.
* `fill_vb`: conversely, every such pair is the `(x, y)` of a letter-count array that
  satisfies all linear LR conditions (`AnyContentStretch.VB`): the letter-`1` counts are
  the remaining cells, the width caps and the `1`/`2` ballot hold because the first
  nonempty row is all `1`s and is at least `t m₁` wide.
* `tri_tableau_count`: the LR tableaux are counted by `gt2 q (t m₁) (t m₂)`, with `q`
  the number of free rows.

The tableau side is the pilot bijection `AnyContent.vec_bijection` (any shape, any
content), composed with `AnyContentStretch.valid_iff`.
-/

namespace Day12Sign

open GeneralLR TwoLetter TwoLetterStretch
open AnyContentStretch (VB valid_iff)
open HiveEhrhart (HasCount count_of_bijection)
open LeanSigns (cntNE freeRow nfree rsum_nonneg rsum_mono rsum_wd_zero rsum_congr_lt
  two_le_of_free)

/-- List-level hypotheses: a horizontal strip whose nonempty rows have width `≥ m1`, of
total size `a + m1 + m2`. -/
structure StripTW (lam nu : List Nat) (a m1 m2 : Nat) : Prop where
  good : Good (base lam nu)
  strip : ∀ i, (base lam nu).out (i + 1) ≤ (base lam nu).inn i
  wide : ∀ i, (base lam nu).inn i < (base lam nu).out i →
    (base lam nu).inn i + m1 ≤ (base lam nu).out i
  size : rsum (wd (base lam nu)) nu.length = (a : Int) + m1 + m2

theorem len3 (a b c : Nat) : [a, b, c].length = 3 := rfl

theorem rsum_three (f : Nat → Int) : rsum f 3 = f 0 + f 1 + f 2 := by
  show 0 + f 0 + f 1 + f 2 = f 0 + f 1 + f 2
  omega

theorem rsum_le_pt {f g : Nat → Int} (h : ∀ j, f j ≤ g j) : ∀ i, rsum f i ≤ rsum g i
  | 0 => by
    show (0 : Int) ≤ 0
    omega
  | i + 1 => by
    have h1 := rsum_le_pt h i
    have h2 := h i
    show rsum f i + f i ≤ rsum g i + g i
    omega

theorem rsum_sub3 (W x y : Nat → Int) :
    ∀ R, rsum (fun i => W i - x i - y i) R = rsum W R - rsum x R - rsum y R
  | 0 => by
    show (0 : Int) = 0 - 0 - 0
    omega
  | R + 1 => by
    have ih := rsum_sub3 W x y R
    show rsum (fun i => W i - x i - y i) R + (W R - x R - y R) =
      (rsum W R + W R) - (rsum x R + x R) - (rsum y R + y R)
    omega

/-- The letter-count array with `p.1`, `p.2` letters `2`, `3` per row and row widths `W`. -/
def fill (W : Nat → Int) (p : Vec2) : Nat × Nat → Int
  | (i, 0) => W i - p.1 i - p.2 i
  | (i, 1) => p.1 i
  | (i, 2) => p.2 i
  | (_, _ + 3) => 0

theorem fill_zero (W : Nat → Int) (p : Vec2) (i : Nat) :
    fill W p (i, 0) = W i - p.1 i - p.2 i := rfl

theorem fill_one (W : Nat → Int) (p : Vec2) (i : Nat) : fill W p (i, 1) = p.1 i := rfl

theorem fill_two (W : Nat → Int) (p : Vec2) (i : Nat) : fill W p (i, 2) = p.2 i := rfl

theorem fill_big (W : Nat → Int) (p : Vec2) (i k : Nat) : fill W p (i, k + 3) = 0 := rfl

/-- The letters `1` above row `i`: once a nonempty row lies above `i`, at least the
whole first nonempty row. -/
theorem rsum_first_ge (S : Skew) (c : Int) (W x y : Nat → Int)
    (hcap : ∀ j, x j + y j ≤ W j)
    (hfix : ∀ j, freeRow S j = false → x j = 0 ∧ y j = 0)
    (hW : ∀ j, S.inn j < S.out j → c ≤ W j) :
    ∀ i, 1 ≤ cntNE S i → c ≤ rsum (fun j => W j - x j - y j) i
  | 0, h => by
    have : cntNE S 0 = 0 := rfl
    omega
  | i + 1, h => by
    have h' : 1 ≤ cntNE S i + (if S.inn i < S.out i then 1 else 0) := h
    have nn : 0 ≤ rsum (fun j => W j - x j - y j) i :=
      rsum_nonneg (fun j => by have := hcap j; omega) i
    show c ≤ rsum (fun j => W j - x j - y j) i + (W i - x i - y i)
    by_cases hc : 1 ≤ cntNE S i
    · have h1 := rsum_first_ge S c W x y hcap hfix hW i hc
      have h2 := hcap i
      omega
    · have hne : S.inn i < S.out i := by
        apply Decidable.byContradiction
        intro hn
        rw [if_neg hn] at h'
        omega
      have nf : freeRow S i = false := by
        simp only [freeRow, decide_eq_false_iff_not]
        intro hh
        omega
      obtain ⟨e1, e2⟩ := hfix i nf
      have h3 := hW i hne
      omega

/-- Every pair of letter-`2`/letter-`3` row counts with the ballot coupling fills to a
letter-count array satisfying all LR conditions. -/
theorem fill_vb {lam nu : List Nat} {a m1 m2 : Nat} (hd : StripTW lam nu a m1 m2) (t : Nat)
    {p : Vec2} (hp : Ballot2 (freeRow (base lam nu)) nu.length (t * m1) (t * m2) p.1 p.2) :
    VB lam [a, m1, m2] nu t (fill (fun i => (t : Int) * wd (base lam nu) i) p) := by
  have tm1 : ((t * m1 : Nat) : Int) = (t : Int) * m1 := Int.natCast_mul t m1
  have tm2 : ((t * m2 : Nat) : Int) = (t : Int) * m2 := Int.natCast_mul t m2
  have W0 : ∀ i, 0 ≤ (t : Int) * wd (base lam nu) i :=
    fun i => Int.mul_nonneg (Int.ofNat_zero_le t) (Int.ofNat_zero_le _)
  have Wge : ∀ i, (base lam nu).inn i < (base lam nu).out i →
      (t : Int) * m1 ≤ (t : Int) * wd (base lam nu) i := by
    intro i hi
    have h1 : (m1 : Int) ≤ wd (base lam nu) i := by
      have := hd.wide i hi
      unfold wd Skew.width
      omega
    exact Int.mul_le_mul_of_nonneg_left h1 (Int.ofNat_zero_le t)
  have wbeyond : ∀ i, nu.length ≤ i → wd (base lam nu) i = 0 := by
    intro i hi
    have ho : (base lam nu).out i = 0 := by
      show nu.getD i 0 = 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
      rfl
    unfold wd Skew.width
    omega
  have cap : ∀ i, p.1 i + p.2 i ≤ (t : Int) * wd (base lam nu) i := by
    intro i
    rcases Nat.lt_or_ge i nu.length with hi | hi
    · cases e : freeRow (base lam nu) i
      · rw [hp.fixx i e, hp.fixy i e]
        have := W0 i
        omega
      · have hf := e
        simp only [freeRow, decide_eq_true_eq] at hf
        have w := Wge i hf.1
        have b := hp.ballot i hi
        have r2 := rsum_nonneg hp.nony i
        have r1 := rsum_mono hp.nonx (show i + 1 ≤ nu.length by omega)
        rw [hp.totx, tm1] at r1
        have e1 : rsum p.1 (i + 1) = rsum p.1 i + p.1 i := rfl
        omega
    · rw [hp.outx i hi, hp.outy i hi]
      have := W0 i
      omega
  have fnn : ∀ i k, 0 ≤ fill (fun i => (t : Int) * wd (base lam nu) i) p (i, k) := by
    intro i k
    match k with
    | 0 =>
      rw [fill_zero]
      have := cap i
      omega
    | 1 => exact hp.nonx i
    | 2 => exact hp.nony i
    | k + 3 =>
      rw [fill_big]
      exact Int.le_refl 0
  have rowF : ∀ i, rsum (fun l => fill (fun i => (t : Int) * wd (base lam nu) i) p (i, l)) 3 =
      (t : Int) * wd (base lam nu) i := by
    intro i
    rw [rsum_three, fill_zero, fill_one, fill_two]
    omega
  have below : ∀ i, cntNE (base lam nu) i = 0 → rsum p.1 i = 0 := by
    intro i hi
    have z : ∀ j, j < i → p.1 j = 0 := by
      intro j hj
      cases e : freeRow (base lam nu) j
      · exact hp.fixx j e
      · have := two_le_of_free hj e
        omega
    rw [rsum_congr_lt (g := fun _ => 0) z, rsum_zero]
  have first : ∀ i, 1 ≤ cntNE (base lam nu) i →
      (t : Int) * m1 ≤ rsum (fun j => (t : Int) * wd (base lam nu) j - p.1 j - p.2 j) i :=
    rsum_first_ge (base lam nu) ((t : Int) * m1)
      (fun i => (t : Int) * wd (base lam nu) i) p.1 p.2 cap
      (fun j hj => ⟨hp.fixx j hj, hp.fixy j hj⟩) Wge
  refine ⟨?_, fun i k => fnn i k, fun i => ?_, fun k => ?_, fun i k hi hk => ?_,
    fun i k hi hk => ?_⟩
  · intro i k hik
    rcases hik with hi | hk
    · match k with
      | 0 =>
        rw [fill_zero, hp.outx i hi, hp.outy i hi, wbeyond i hi, Int.mul_zero]
        rfl
      | 1 => exact hp.outx i hi
      | 2 => exact hp.outy i hi
      | k + 3 => rfl
    · rw [len3] at hk
      match k, hk with
      | k + 3, _ => rfl
  · rw [len3]
    exact rowF i
  · match k with
    | 0 =>
      show rsum (fun i => (t : Int) * wd (base lam nu) i - p.1 i - p.2 i) nu.length =
        (t : Int) * (a : Int)
      rw [rsum_sub3, rsum_mul, hd.size, hp.totx, hp.toty, tm1, tm2, Int.mul_add, Int.mul_add]
      omega
    | 1 =>
      show rsum p.1 nu.length = (t : Int) * (m1 : Int)
      rw [hp.totx, tm1]
    | 2 =>
      show rsum p.2 nu.length = (t : Int) * (m2 : Int)
      rw [hp.toty, tm2]
    | k + 3 =>
      show rsum (fun _ => (0 : Int)) nu.length = (t : Int) * ((0 : Nat) : Int)
      rw [rsum_zero]
      omega
  · rw [len3] at hk
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · show rsum p.1 i + p.1 i ≤ rsum (fun j => (t : Int) * wd (base lam nu) j - p.1 j - p.2 j) i
      have nn : 0 ≤ rsum (fun j => (t : Int) * wd (base lam nu) j - p.1 j - p.2 j) i :=
        rsum_nonneg (fun j => by have := cap j; omega) i
      by_cases hc : 1 ≤ cntNE (base lam nu) i
      · have f1 := first i hc
        have r1 := rsum_mono hp.nonx (show i + 1 ≤ nu.length by omega)
        rw [hp.totx, tm1] at r1
        have e1 : rsum p.1 (i + 1) = rsum p.1 i + p.1 i := rfl
        omega
      · have c0 : cntNE (base lam nu) i = 0 := by omega
        have nf : freeRow (base lam nu) i = false := by
          simp only [freeRow, decide_eq_false_iff_not]
          intro hh
          omega
        rw [below i c0, hp.fixx i nf]
        omega
    · exact hp.ballot i hi
  · rw [len3] at hk
    have u := rsum_mono (fun l => fnn (i + 1) l) (show k + 1 ≤ 3 by omega)
    rw [rowF (i + 1)] at u
    have v := rsum_nonneg (fun l => fnn i l) k
    have g := hd.good.inn_le (i + 1)
    have s := hd.strip i
    have h1 : ((base lam nu).inn (i + 1) : Int) + wd (base lam nu) (i + 1) ≤
        ((base lam nu).inn i : Int) := by
      unfold wd Skew.width
      omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.ofNat_zero_le t)
    rw [Int.mul_add] at h2
    omega

/-- Conversely, the letter-`2`/letter-`3` row counts of every array satisfying the LR
conditions have the ballot coupling. -/
theorem proj_ballot {lam nu : List Nat} {a m1 m2 : Nat} (t : Nat) {v : Nat × Nat → Int}
    (hv : VB lam [a, m1, m2] nu t v) :
    Ballot2 (freeRow (base lam nu)) nu.length (t * m1) (t * m2)
      (fun i => v (i, 1)) (fun i => v (i, 2)) := by
  have tm1 : ((t * m1 : Nat) : Int) = (t : Int) * m1 := Int.natCast_mul t m1
  have tm2 : ((t * m2 : Nat) : Int) = (t : Int) * m2 := Int.natCast_mul t m2
  have row : ∀ i, v (i, 0) + v (i, 1) + v (i, 2) = (t : Int) * wd (base lam nu) i := by
    intro i
    have := hv.rowsum i
    rw [len3, rsum_three] at this
    exact this
  have le_W : ∀ i k, k < 3 → v (i, k) ≤ (t : Int) * wd (base lam nu) i := by
    intro i k hk
    have := row i
    have := hv.nonneg i 0
    have := hv.nonneg i 1
    have := hv.nonneg i 2
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl <;> omega
  have pre : ∀ i k, k < 3 → cntNE (base lam nu) i = 0 → rsum (fun j => v (j, k)) i ≤ 0 := by
    intro i k hk hc
    have h1 := rsum_le_pt (fun j => le_W j k hk) i
    rw [rsum_mul, rsum_wd_zero _ i hc, Int.mul_zero] at h1
    exact h1
  have fix : ∀ i, freeRow (base lam nu) i = false → v (i, 1) = 0 ∧ v (i, 2) = 0 := by
    intro i hi
    rcases Nat.lt_or_ge i nu.length with hR | hR
    · simp only [freeRow, decide_eq_false_iff_not] at hi
      have n1 := hv.nonneg i 1
      have n2 := hv.nonneg i 2
      by_cases hne : (base lam nu).inn i < (base lam nu).out i
      · have hc : cntNE (base lam nu) i = 0 := by
          apply Decidable.byContradiction
          intro h0
          exact hi ⟨hne, by omega⟩
        have b0 : rsum (fun j => v (j, 1)) i + v (i, 1) ≤ rsum (fun j => v (j, 0)) i :=
          hv.ballot i 0 hR (by rw [len3]; omega)
        have b1 : rsum (fun j => v (j, 2)) i + v (i, 2) ≤ rsum (fun j => v (j, 1)) i :=
          hv.ballot i 1 hR (by rw [len3]; omega)
        have p0 := pre i 0 (by omega) hc
        have p1 := pre i 1 (by omega) hc
        have r1 := rsum_nonneg (fun j => hv.nonneg j 1) i
        have r2 := rsum_nonneg (fun j => hv.nonneg j 2) i
        constructor <;> omega
      · have w0 : wd (base lam nu) i = 0 := by
          unfold wd Skew.width
          omega
        have l1 := le_W i 1 (by omega)
        have l2 := le_W i 2 (by omega)
        rw [w0, Int.mul_zero] at l1 l2
        constructor <;> omega
    · exact ⟨hv.beyond i 1 (Or.inl hR), hv.beyond i 2 (Or.inl hR)⟩
  refine ⟨fun i hi => hv.beyond i 1 (Or.inl hi), fun i hi => hv.beyond i 2 (Or.inl hi),
    fun i hi => (fix i hi).1, fun i hi => (fix i hi).2, fun i => hv.nonneg i 1,
    fun i => hv.nonneg i 2, ?_, ?_, fun i hi => hv.ballot i 1 hi (by rw [len3]; omega)⟩
  · rw [tm1]
    exact hv.content 1
  · rw [tm2]
    exact hv.content 2

theorem fill_proj {lam nu : List Nat} {a m1 m2 : Nat} {t : Nat} {v : Nat × Nat → Int}
    (hv : VB lam [a, m1, m2] nu t v) :
    fill (fun i => (t : Int) * wd (base lam nu) i) ((fun i => v (i, 1)), (fun i => v (i, 2))) =
      v := by
  funext q
  obtain ⟨i, k⟩ := q
  match k with
  | 0 =>
    have := hv.rowsum i
    rw [len3, rsum_three] at this
    rw [fill_zero]
    show (t : Int) * wd (base lam nu) i - v (i, 1) - v (i, 2) = v (i, 0)
    omega
  | 1 => rfl
  | 2 => rfl
  | k + 3 =>
    rw [fill_big]
    exact (hv.beyond i (k + 3) (Or.inr (by rw [len3]; omega))).symm

/-- The letter-count arrays of the stretched LR tableaux are counted by `gt2`. -/
theorem tri_vb_count {lam nu : List Nat} {a m1 m2 : Nat} (hd : StripTW lam nu a m1 m2)
    (t : Nat) :
    HasCount {v : Nat × Nat → Int // VB lam [a, m1, m2] nu t v}
      (gt2 (nfree (freeRow (base lam nu)) nu.length) (t * m1) (t * m2)) :=
  count_of_bijection
    (fun p : {p : Vec2 // Ballot2 (freeRow (base lam nu)) nu.length (t * m1) (t * m2) p.1 p.2} =>
      (⟨fill (fun i => (t : Int) * wd (base lam nu) i) p.1, fill_vb hd t p.2⟩ :
        {v : Nat × Nat → Int // VB lam [a, m1, m2] nu t v}))
    (by
      intro p q h
      have h' := congrArg Subtype.val h
      apply Subtype.ext
      apply Prod.ext
      · funext i
        exact congrFun h' (i, 1)
      · funext i
        exact congrFun h' (i, 2))
    (fun v => ⟨⟨((fun i => v.1 (i, 1)), (fun i => v.1 (i, 2))), proj_ballot t v.2⟩,
      Subtype.ext (fill_proj v.2)⟩)
    (pairs_count _ _ _ _)

/-- **Tableau count.** On a horizontal strip whose nonempty rows have width `≥ m1`, the
genuine LR tableaux of shape `tν/tλ` and content `t·(a, m1, m2)` are counted by
`gt2 q (t m1) (t m2)`, `q` the number of nonempty rows below the first one. -/
theorem tri_tableau_count {lam nu : List Nat} {a m1 m2 : Nat} (hd : StripTW lam nu a m1 m2)
    (t : Nat) :
    HasCount (StretchedTableau lam [a, m1, m2] nu t)
      (gt2 (nfree (freeRow (base lam nu)) nu.length) (t * m1) (t * m2)) := by
  have hV : HasCount
      {v : Nat × Nat → Int // AnyContent.Valid (scaled lam nu t) (dilate t [a, m1, m2]) v}
      (gt2 (nfree (freeRow (base lam nu)) nu.length) (t * m1) (t * m2)) :=
    count_of_bijection (fun v => ⟨v.1, (valid_iff lam [a, m1, m2] nu t v.1).mpr v.2⟩)
      (by
        intro x y h
        have hv := congrArg Subtype.val h
        exact Subtype.ext hv)
      (fun y => ⟨⟨y.1, (valid_iff lam [a, m1, m2] nu t y.1).mp y.2⟩, rfl⟩)
      (tri_vb_count hd t)
  have hG := good_scaled hd.good t
  exact count_of_bijection (AnyContent.ofVec (S := scaled lam nu t) (μ := dilate t [a, m1, m2]))
    (by
      intro x y h
      have := congrArg (AnyContent.toVec hG) h
      rwa [(AnyContent.vec_bijection hG _).2, (AnyContent.vec_bijection hG _).2] at this)
    (fun T => ⟨AnyContent.toVec hG T, (AnyContent.vec_bijection hG _).1 T⟩) hV

end Day12Sign

#print axioms Day12Sign.fill_vb
#print axioms Day12Sign.proj_ballot
#print axioms Day12Sign.tri_tableau_count
