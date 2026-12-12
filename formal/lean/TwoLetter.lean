import GeneralLR
import ExactLaw

/-!
# Two-part content in arbitrary rank: LR tableaux as lattice points

New in pilot-opus55. For a skew shape with any number of rows (inner and outer
partitions given as lists) and content `μ = (m₁, m₂)`, the genuine LR tableaux
of `GeneralLR` are in bijection with integer vectors `v` (the number of twos in
each row) satisfying the explicit linear conditions `Valid`. The conditions
scale, so the dilations form a saturated graded family, and the results of
`LowerBound`/`ExactLaw` apply to genuine LR tableaux.
-/

namespace TwoLetter

open GeneralLR LowerBound ExactLaw
open IntrinsicLR (Ballot)

def rsum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => rsum f k + f k

/-- Antitone inner and outer rows and containment. -/
structure Good (S : Skew) : Prop where
  inn_anti : ∀ i, S.inn (i + 1) ≤ S.inn i
  out_anti : ∀ i, S.out (i + 1) ≤ S.out i
  inn_le : ∀ i, S.inn i ≤ S.out i

def wd (S : Skew) (i : Nat) : Int := (S.width i : Int)

/-- Linear conditions on the two-counts `v` of the rows. -/
structure Valid (S : Skew) (m₁ m₂ : Nat) (v : Nat → Int) : Prop where
  beyond : ∀ i, S.rows ≤ i → v i = 0
  nonneg : ∀ i, 0 ≤ v i
  le_width : ∀ i, v i ≤ wd S i
  twos : rsum v S.rows = m₂
  size : rsum (wd S) S.rows = m₁ + m₂
  ballot : ∀ i, i < S.rows → rsum v i + v i ≤ rsum (wd S) i - rsum v i
  col₁ : ∀ i, i + 1 < S.rows → S.inn i < S.out i →
    (S.inn (i + 1) : Int) + (wd S (i + 1) - v (i + 1)) ≤ S.inn i
  col₂ : ∀ i, i + 1 < S.rows → S.inn i < S.out i →
    (S.out (i + 1) : Int) ≤ S.inn i + (wd S i - v i)

/-! ## General facts about rows -/

theorem width_zero_beyond {S : Skew} {i : Nat} (h : S.rows ≤ i) : S.width i = 0 := by
  have := out_eq_zero (S := S) h
  unfold Skew.width
  omega

theorem count_wordUpTo {S : Skew} (T : Filling S) (c k : Nat) :
    ((wordUpTo T k).count c : Int) = rsum (fun j => ((rowWord T j).count c : Int)) k := by
  induction k with
  | zero => simp [wordUpTo, rsum]
  | succ k ih => simp [wordUpTo, rsum, List.count_append, ih]

theorem ballot_wordUpTo {S : Skew} (T : Filling S) (a b : Nat → Nat)
    (hrow : ∀ j, rowWord T j = run2 (a j) (b j)) :
    ∀ k, Ballot (wordUpTo T k) ↔
      ∀ i, i < k → (wordUpTo T i).count 2 + b i ≤ (wordUpTo T i).count 1 := by
  intro k
  induction k with
  | zero =>
    simp only [wordUpTo]
    constructor
    · intro _ i hi
      omega
    · intro _
      simp [Ballot]
  | succ k ih =>
    simp only [wordUpTo]
    rw [hrow k, ballot_run2, ih]
    constructor
    · rintro ⟨h₁, h₂⟩ i hi
      by_cases hik : i < k
      · exact h₁ i hik
      · have : i = k := by omega
        subst this
        exact h₂
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

/-! ## From tableaux to vectors -/

def encode {S : Skew} (T : Filling S) : Nat → Int := fun i => ((rowWord T i).count 2 : Int)

theorem rsum_encode {S : Skew} (T : Filling S) (k : Nat) :
    rsum (encode T) k = rsum (fun j => ((rowWord T j).count 2 : Int)) k := rfl

theorem getD_two (m₁ m₂ : Nat) : [m₁, m₂].getD 0 0 = m₁ ∧ [m₁, m₂].getD 1 0 = m₂ :=
  ⟨rfl, rfl⟩

theorem entry_one_two {S : Skew} {m₁ m₂ : Nat} {T : Filling S} (h : IsLR T [m₁, m₂])
    (x : Cell S) : T x = 1 ∨ T x = 2 := by
  have hs := entry_support h x
  rcases hk : T x with _ | _ | _ | k
  · omega
  · simp
  · simp
  · rw [hk] at hs
    simp at hs

theorem row_run {S : Skew} {m₁ m₂ : Nat} {T : Filling S} (h : IsLR T [m₁, m₂]) (i : Nat) :
    rowWord T i = run2 ((rowWord T i).count 1) ((rowWord T i).count 2) := by
  apply eq_run2 (rowWord_descending h.weakRows i)
  intro a ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  exact entry_one_two h _

theorem row_counts {S : Skew} {m₁ m₂ : Nat} {T : Filling S} (h : IsLR T [m₁, m₂]) (i : Nat) :
    (rowWord T i).count 1 + (rowWord T i).count 2 = S.width i := by
  have hl := length_rowWord T i
  rw [row_run h i] at hl
  simpa [run2, Nat.add_comm] using hl

theorem encode_valid {S : Skew} (hS : Good S) {m₁ m₂ : Nat} {T : Filling S}
    (h : IsLR T [m₁, m₂]) : Valid S m₁ m₂ (encode T) := by
  have hc i := row_counts h i
  have hrun := row_run h
  have hcnt1 : ∀ k, rsum (fun j => ((rowWord T j).count 1 : Int)) k =
      rsum (wd S) k - rsum (encode T) k := by
    intro k
    induction k with
    | zero => simp [rsum]
    | succ k ih =>
      simp only [rsum, ih, wd, encode]
      have := hc k
      omega
  have hcol1 : ∀ i, i + 1 < S.rows → S.inn i < S.out i →
      (S.inn (i + 1) : Int) + (wd S (i + 1) - encode T (i + 1)) ≤ S.inn i := by
    intro i hi hne
    apply Classical.byContradiction
    intro hn
    have hcl := hS.inn_le (i + 1)
    have hia := hS.inn_anti i
    have hcw := hc (i + 1)
    simp only [wd, encode, Skew.width] at hn hcw
    let x : Cell S := ⟨i, S.inn i, Nat.le_refl _, hne⟩
    let y : Cell S := ⟨i + 1, S.inn i, hia, by omega⟩
    have hv := h.strictColumns x y rfl rfl
    -- `y` carries a one: it lies among the first `count 1` cells of its row
    have hy : T y = 1 := by
      obtain ⟨j, hj⟩ := readCell_surjective y
      have hmem : T y = (rowWord T (i + 1))[j.val]'(by rw [length_rowWord]; exact j.isLt) := by
        simp only [rowWord, List.getElem_ofFn]
        rw [hj]
      rw [hmem]
      have hr := hrun (i + 1)
      simp only [List.getElem_of_eq hr, run2, List.getElem_append, List.length_replicate,
        List.getElem_replicate]
      have hjv : j.val = S.out (i + 1) - 1 - S.inn i := by
        have h1 := congrArg Cell.col hj
        change S.out (i + 1) - 1 - j.val = S.inn i at h1
        have h2 : j.val < S.width (i + 1) := j.isLt
        unfold Skew.width at h2
        omega
      split <;> omega
    have hx := h.positive x
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hc i
    rw [width_zero_beyond hi] at this
    simp [encode]
    omega
  · intro i
    simp [encode]
  · intro i
    have := hc i
    simp only [encode, wd]
    omega
  · have := h.content 1
    simp only [word] at this
    have h2 := count_wordUpTo T 2 S.rows
    rw [this, (getD_two m₁ m₂).2] at h2
    rw [rsum_encode]
    omega
  · have h1 := h.content 0
    have h2 := h.content 1
    simp only [word] at h1 h2
    have e1 := count_wordUpTo T 1 S.rows
    have e2 := count_wordUpTo T 2 S.rows
    rw [h1, (getD_two m₁ m₂).1] at e1
    rw [h2, (getD_two m₁ m₂).2] at e2
    have := hcnt1 S.rows
    rw [rsum_encode] at this
    omega
  · intro i hi
    have hb := h.ballot
    unfold word at hb
    rw [ballot_wordUpTo T _ _ hrun] at hb
    have := hb i hi
    have e1 := count_wordUpTo T 1 i
    have e2 := count_wordUpTo T 2 i
    have := hcnt1 i
    rw [rsum_encode] at this ⊢
    simp only [encode]
    omega
  · exact hcol1
  · intro i hi hne
    apply Classical.byContradiction
    intro hn
    have hoa := hS.out_anti i
    have hia := hS.inn_anti i
    have hcw := hc i
    have hcw' := hc (i + 1)
    have hcl := hS.inn_le (i + 1)
    -- column condition 1 already holds
    have h₁ := hcol1 i hi hne
    simp only [wd, encode, Skew.width] at hn hcw hcw' h₁
    let c := S.inn i + (rowWord T i).count 1
    let x : Cell S := ⟨i, c, by simp [c], by simp only [c]; omega⟩
    let y : Cell S := ⟨i + 1, c, by simp only [c]; omega, by simp only [c]; omega⟩
    have hv := h.strictColumns x y rfl rfl
    have h2 : ∀ (r : Nat) (z : Cell S), z.row = r → S.inn r + (rowWord T r).count 1 ≤ z.col →
        T z = 2 := by
      intro r z hr hz
      obtain ⟨j, hj⟩ := readCell_surjective z
      have hmem : T z = (rowWord T z.row)[j.val]'(by rw [length_rowWord]; exact j.isLt) := by
        simp only [rowWord, List.getElem_ofFn]
        rw [hj]
      rw [hmem]
      have hr' := hrun z.row
      simp only [List.getElem_of_eq hr', run2, List.getElem_append, List.length_replicate,
        List.getElem_replicate]
      have hjv : j.val = S.out z.row - 1 - z.col := by
        have := congrArg Cell.col hj
        simp only [readCell] at this
        have := j.isLt
        unfold Skew.width at this
        omega
      have hcz := hc z.row
      have hzr := z.right
      subst hr
      unfold Skew.width at hcz
      split <;> omega
    have hx2 := h2 i x rfl (by simp [x, c])
    have hy2 := h2 (i + 1) y rfl (by simp only [y, c]; omega)
    omega

/-! ## From vectors to tableaux -/

theorem rsum_congr {f g : Nat → Int} (h : ∀ j, f j = g j) (k : Nat) : rsum f k = rsum g k := by
  have : f = g := funext h
  rw [this]

theorem rsum_sub (f g : Nat → Int) (k : Nat) :
    rsum (fun j => f j - g j) k = rsum f k - rsum g k := by
  induction k with
  | zero => simp [rsum]
  | succ k ih => simp only [rsum, ih]; omega

theorem rsum_add (f g : Nat → Int) (k : Nat) :
    rsum (fun j => f j + g j) k = rsum f k + rsum g k := by
  induction k with
  | zero => simp [rsum]
  | succ k ih => simp only [rsum, ih]; omega

theorem rsum_zero (k : Nat) : rsum (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rsum, ih]; rfl

theorem rsum_mul (t : Int) (f : Nat → Int) (k : Nat) :
    rsum (fun j => t * f j) k = t * rsum f k := by
  induction k with
  | zero => simp [rsum]
  | succ k ih => simp only [rsum, ih, Int.mul_add]

/-- Paint each row: ones on the left, then `v i` twos. -/
def paint (S : Skew) (v : Nat → Int) : Filling S := fun c =>
  if (c.col : Int) < (S.inn c.row : Int) + (wd S c.row - v c.row) then 1 else 2

theorem rowWord_paint {S : Skew} {v : Nat → Int} (h0 : ∀ i, 0 ≤ v i) (hw : ∀ i, v i ≤ wd S i)
    (i : Nat) : rowWord (paint S v) i = run2 (wd S i - v i).toNat (v i).toNat := by
  have ha : ((wd S i - v i).toNat : Int) = wd S i - v i := Int.toNat_of_nonneg (by have := hw i; omega)
  have hb : ((v i).toNat : Int) = v i := Int.toNat_of_nonneg (h0 i)
  have hwd : wd S i = (S.width i : Int) := rfl
  apply rowWord_painted
  · omega
  · intro x hx
    subst hx
    simp only [paint]
    by_cases hc : (x.col : Int) < (S.inn x.row : Int) + (wd S x.row - v x.row)
    · rw [if_pos hc, if_pos (by omega)]
    · rw [if_neg hc, if_neg (by omega)]

theorem paint_isLR {S : Skew} {m₁ m₂ : Nat} {v : Nat → Int}
    (hv : Valid S m₁ m₂ v) : IsLR (paint S v) [m₁, m₂] := by
  have hrow := rowWord_paint hv.nonneg hv.le_width
  have hcnt : ∀ c k, ((wordUpTo (paint S v) k).count c : Int) =
      rsum (fun j => ((run2 (wd S j - v j).toNat (v j).toNat).count c : Int)) k := by
    intro c k
    rw [count_wordUpTo]
    exact rsum_congr (fun j => by rw [hrow j]) k
  have hc2 : ∀ k, ((wordUpTo (paint S v) k).count 2 : Int) = rsum v k := by
    intro k
    rw [hcnt]
    apply rsum_congr
    intro j
    simp only [count_run2, if_true, if_false]
    simp
    have := hv.nonneg j
    omega
  have hc1 : ∀ k, ((wordUpTo (paint S v) k).count 1 : Int) = rsum (wd S) k - rsum v k := by
    intro k
    rw [hcnt, ← rsum_sub]
    apply rsum_congr
    intro j
    simp only [count_run2]
    simp
    have := hv.le_width j
    omega
  have hc3 : ∀ c k, 3 ≤ c → (wordUpTo (paint S v) k).count c = 0 := by
    intro c k hc
    have := hcnt c k
    rw [show (fun j => ((run2 (wd S j - v j).toNat (v j).toNat).count c : Int)) = fun _ => 0 by
      funext j
      simp only [count_run2]
      rw [if_neg (by omega), if_neg (by omega)]
      rfl, rsum_zero] at this
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [paint]
    split <;> decide
  · intro x y hr hc
    simp only [paint]
    rw [hr]
    split <;> split <;> omega
  · intro x y hr hc
    have hyl := y.row_lt
    have hxl := x.left
    have hxr := x.right
    have hyr := y.right
    have hyl' := y.left
    have h1 := hv.col₁ x.row (by omega) (by omega)
    have h2 := hv.col₂ x.row (by omega) (by omega)
    rw [hr] at h1 h2
    simp only [paint]
    rw [← hc]
    split <;> split <;> omega
  · intro k
    simp only [word]
    rcases k with _ | _ | k
    · have := hc1 S.rows
      have hs := hv.size
      have ht := hv.twos
      show (wordUpTo (paint S v) S.rows).count 1 = m₁
      omega
    · have := hc2 S.rows
      have ht := hv.twos
      show (wordUpTo (paint S v) S.rows).count 2 = m₂
      omega
    · rw [hc3 _ _ (by omega)]
      rfl
  · simp only [word]
    rw [ballot_wordUpTo _ (fun j => (wd S j - v j).toNat) (fun j => (v j).toNat) hrow]
    intro i hi
    have h1 := hc1 i
    have h2 := hc2 i
    have hb := hv.ballot i hi
    have hvi : ((v i).toNat : Int) = v i := Int.toNat_of_nonneg (hv.nonneg i)
    omega

theorem encode_paint {S : Skew} {v : Nat → Int} (h0 : ∀ i, 0 ≤ v i) (hw : ∀ i, v i ≤ wd S i) :
    encode (paint S v) = v := by
  funext i
  simp only [encode, rowWord_paint h0 hw i, count_run2]
  simp
  have := h0 i
  omega

theorem paint_encode {S : Skew} (hS : Good S) {m₁ m₂ : Nat} {T : Filling S}
    (h : IsLR T [m₁, m₂]) : paint S (encode T) = T := by
  have hv := encode_valid hS h
  apply ext_rowWord
  intro i
  rw [rowWord_paint hv.nonneg hv.le_width i, row_run h i]
  have hc := row_counts h i
  congr 1
  simp only [wd, encode]
  omega

/-- **Bijection, any number of rows.** Genuine LR tableaux of a skew shape with
content `(m₁, m₂)` correspond to the integer vectors satisfying `Valid`. -/
def toVec {S : Skew} (hS : Good S) {m₁ m₂ : Nat} (T : Tableau S [m₁, m₂]) :
    {v : Nat → Int // Valid S m₁ m₂ v} :=
  ⟨encode T.val, encode_valid hS T.property⟩

def ofVec {S : Skew} {m₁ m₂ : Nat} (v : {v : Nat → Int // Valid S m₁ m₂ v}) :
    Tableau S [m₁, m₂] :=
  ⟨paint S v.val, paint_isLR v.property⟩

theorem vec_bijection {S : Skew} (hS : Good S) (m₁ m₂ : Nat) :
    (∀ T : Tableau S [m₁, m₂], ofVec (toVec hS T) = T) ∧
    (∀ v : {v : Nat → Int // Valid S m₁ m₂ v}, toVec hS (ofVec v) = v) :=
  ⟨fun T => Subtype.ext (paint_encode hS T.property),
   fun v => Subtype.ext (encode_paint v.property.nonneg v.property.le_width)⟩

#print axioms encode_valid
#print axioms paint_isLR
#print axioms vec_bijection

end TwoLetter
