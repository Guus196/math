import TwoLetterStretch
import UniformCompress

/-!
# From two-letter LR conditions to the prefix model (forced dominoes removed)

For a skew shape `S` (antitone rows, `inn ≤ out`) and content `(m₁, m₂)`, an LR tableau
is a vector `v` of two-counts with `Valid S m₁ m₂ v` (pilot `TwoLetter`). Row `i + 1`
has `lvS S (i+1) = (out (i+1) - inn i)₊` cells with a cell of the shape directly above;
those are forced to be twos, and the cells above them forced ones. Subtracting them
(`toP`, inverse `toV`) is a bijection onto the solutions of the prefix model with free
widths `fwS S i = wd S i - lvS S i - lvS S (i+1)` and `MS S m₂ = m₂ - Σ lvS` free twos
(`valid_count`). For the dilated shapes this gives the model at scale `t` with data
independent of `t` (`scaled_count`).
-/

namespace LeanUniform

open GeneralLR TwoLetter TwoLetterStretch
open LatticeLaws (CountOf)

/-- Forced twos of row `i`: cells of row `i` below a cell of row `i - 1`. -/
def lvS (S : Skew) : Nat → Int
  | 0 => 0
  | i + 1 => ((S.out (i + 1) - S.inn i : Nat) : Int)

/-- Free width of row `i`. -/
def fwS (S : Skew) (i : Nat) : Int := wd S i - lvS S i - lvS S (i + 1)

/-- Number of free twos. -/
def MS (S : Skew) (m₂ : Nat) : Int := (m₂ : Int) - rsum (lvS S) S.rows

/-- Free twos in the first `i` rows. -/
def toP (S : Skew) (v : Nat → Int) : Nat → Int := fun i => rsum v i - rsum (lvS S) i

/-- Two-counts from free prefix values. -/
def toV (S : Skew) (P : Nat → Int) : Nat → Int :=
  fun i => if i < S.rows then P (i + 1) - P i + lvS S i else 0

theorem rsum_succ' (f : Nat → Int) (k : Nat) : rsum f (k + 1) = rsum f k + f k := rfl

theorem rsum_zero' (f : Nat → Int) : rsum f 0 = 0 := rfl

theorem lvS_zero (S : Skew) : lvS S 0 = 0 := rfl

theorem lvS_succ (S : Skew) (i : Nat) :
    lvS S (i + 1) = ((S.out (i + 1) - S.inn i : Nat) : Int) := rfl

theorem lvS_nonneg (S : Skew) : ∀ i, 0 ≤ lvS S i
  | 0 => by rw [lvS_zero]; exact Int.le_refl 0
  | i + 1 => by rw [lvS_succ]; omega

theorem lvS_beyond (S : Skew) : ∀ i, S.rows ≤ i → lvS S i = 0
  | 0, _ => rfl
  | i + 1, h => by
    rw [lvS_succ, out_eq_zero h]
    omega

theorem wd_eq {S : Skew} (hG : Good S) (i : Nat) :
    wd S i = (S.out i : Int) - (S.inn i : Int) := by
  have := hG.inn_le i
  unfold wd Skew.width
  omega

theorem rsum_beyond {g : Nat → Int} {n : Nat} (h : ∀ j, n ≤ j → g j = 0) :
    ∀ i, n ≤ i → rsum g i = rsum g n
  | 0, hi => by
    have e : n = 0 := by omega
    rw [e]
  | i + 1, hi => by
    by_cases e : n = i + 1
    · rw [e]
    · rw [rsum_succ', rsum_beyond h i (by omega), h i (by omega), Int.add_zero]

theorem pre_fwS (S : Skew) : ∀ i,
    pre (fwS S) i = rsum (wd S) i - rsum (lvS S) i - rsum (lvS S) (i + 1)
  | 0 => by
    have h1 : rsum (lvS S) (0 + 1) = 0 := rfl
    have h2 : pre (fwS S) 0 = 0 := rfl
    have h3 : rsum (wd S) 0 = 0 := rfl
    have h4 : rsum (lvS S) 0 = 0 := rfl
    omega
  | i + 1 => by
    have e1 : pre (fwS S) (i + 1) = pre (fwS S) i + fwS S i := rfl
    have e2 := rsum_succ' (wd S) i
    have e3 := rsum_succ' (lvS S) i
    have e4 := rsum_succ' (lvS S) (i + 1)
    have e5 : fwS S i = wd S i - lvS S i - lvS S (i + 1) := rfl
    have ih := pre_fwS S i
    omega

section valid
variable {S : Skew} {m₁ m₂ : Nat}

/-- The forced twos are present. -/
theorem lv_lower (hG : Good S) {v : Nat → Int} (h : Valid S m₁ m₂ v) : ∀ i, lvS S i ≤ v i
  | 0 => by
    rw [lvS_zero]
    exact h.nonneg 0
  | i + 1 => by
    rw [lvS_succ]
    have h0 := h.nonneg (i + 1)
    by_cases hr : i + 1 < S.rows
    · by_cases hio : S.inn i < S.out i
      · have c := h.col₁ i hr hio
        have w := wd_eq hG (i + 1)
        omega
      · have a := hG.out_anti i
        omega
    · have z := out_eq_zero (S := S) (i := i + 1) (by omega)
      omega

/-- The forced ones are present. -/
theorem lv_upper (hG : Good S) {v : Nat → Int} (h : Valid S m₁ m₂ v) :
    ∀ i, i < S.rows → v i ≤ wd S i - lvS S (i + 1) := by
  intro i hi
  rw [lvS_succ]
  have hw := h.le_width i
  by_cases hr : i + 1 < S.rows
  · by_cases hio : S.inn i < S.out i
    · have c := h.col₂ i hr hio
      omega
    · have a := hG.out_anti i
      omega
  · have z := out_eq_zero (S := S) (i := i + 1) (by omega)
    omega

theorem sol_of_valid (hG : Good S) {v : Nat → Int} (h : Valid S m₁ m₂ v) :
    Sol S.rows (fwS S) (MS S m₂) (toP S v) := by
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · show rsum v 0 - rsum (lvS S) 0 = 0
    rw [rsum_zero', rsum_zero']
    rfl
  · show rsum v i - rsum (lvS S) i = (m₂ : Int) - rsum (lvS S) S.rows
    rw [rsum_beyond h.beyond i hi, rsum_beyond (lvS_beyond S) i hi, h.twos]
  · show rsum v i - rsum (lvS S) i ≤ rsum v (i + 1) - rsum (lvS S) (i + 1)
    rw [rsum_succ', rsum_succ']
    have := lv_lower hG h i
    omega
  · show rsum v (i + 1) - rsum (lvS S) (i + 1) ≤ rsum v i - rsum (lvS S) i + fwS S i
    rw [rsum_succ', rsum_succ']
    have := lv_upper hG h i hi
    have e : fwS S i = wd S i - lvS S i - lvS S (i + 1) := rfl
    omega
  · show rsum v i - rsum (lvS S) i + (rsum v (i + 1) - rsum (lvS S) (i + 1)) ≤ pre (fwS S) i
    rw [pre_fwS, rsum_succ' v i]
    have := h.ballot i hi
    omega

theorem rsum_toV {P : Nat → Int} (h : Sol S.rows (fwS S) (MS S m₂) P) :
    ∀ i, i ≤ S.rows → rsum (toV S P) i = P i + rsum (lvS S) i
  | 0, _ => by
    rw [rsum_zero', rsum_zero', h.zero]
    rfl
  | i + 1, hi => by
    rw [rsum_succ', rsum_succ', rsum_toV h i (by omega)]
    have e : toV S P i = P (i + 1) - P i + lvS S i := by
      simp only [toV, if_pos (show i < S.rows by omega)]
    rw [e]
    omega

theorem toV_lt (P : Nat → Int) {i : Nat} (hi : i < S.rows) :
    toV S P i = P (i + 1) - P i + lvS S i := by
  simp only [toV, if_pos hi]

theorem toV_ge (P : Nat → Int) {i : Nat} (hi : S.rows ≤ i) : toV S P i = 0 := by
  simp only [toV, if_neg (show ¬ i < S.rows by omega)]

theorem valid_of_sol (hG : Good S) (hsize : rsum (wd S) S.rows = (m₁ : Int) + m₂)
    {P : Nat → Int} (h : Sol S.rows (fwS S) (MS S m₂) P) : Valid S m₁ m₂ (toV S P) := by
  have cap : ∀ i, i < S.rows → toV S P i ≤ wd S i - lvS S (i + 1) := by
    intro i hi
    rw [toV_lt P hi]
    have := h.cap i hi
    have e : fwS S i = wd S i - lvS S i - lvS S (i + 1) := rfl
    omega
  have low : ∀ i, i < S.rows → lvS S i ≤ toV S P i := by
    intro i hi
    rw [toV_lt P hi]
    have := h.up i hi
    omega
  refine ⟨fun i hi => toV_ge P hi, fun i => ?_, fun i => ?_, ?_, hsize, fun i hi => ?_,
    fun i hi hio => ?_, fun i hi hio => ?_⟩
  · by_cases hi : i < S.rows
    · have := low i hi
      have := lvS_nonneg S i
      omega
    · rw [toV_ge P (by omega)]
      exact Int.le_refl 0
  · by_cases hi : i < S.rows
    · have := cap i hi
      have := lvS_nonneg S (i + 1)
      omega
    · rw [toV_ge P (by omega)]
      unfold wd
      omega
  · rw [rsum_toV h S.rows (Nat.le_refl _), h.top S.rows (Nat.le_refl _)]
    unfold MS
    omega
  · rw [rsum_toV h i (by omega), toV_lt P hi]
    have b := h.ballot i hi
    rw [pre_fwS, rsum_succ' (lvS S) i] at b
    omega
  · have lo := low (i + 1) hi
    rw [lvS_succ] at lo
    have w := wd_eq hG (i + 1)
    omega
  · have up := cap i (by omega)
    rw [lvS_succ] at up
    have w := wd_eq hG i
    omega

theorem toV_toP {v : Nat → Int} (h : Valid S m₁ m₂ v) : toV S (toP S v) = v := by
  funext i
  by_cases hi : i < S.rows
  · rw [toV_lt _ hi]
    show rsum v (i + 1) - rsum (lvS S) (i + 1) - (rsum v i - rsum (lvS S) i) + lvS S i = v i
    rw [rsum_succ', rsum_succ']
    omega
  · rw [toV_ge _ (by omega), h.beyond i (by omega)]

theorem toP_toV {P : Nat → Int} (h : Sol S.rows (fwS S) (MS S m₂) P) : toP S (toV S P) = P := by
  funext i
  show rsum (toV S P) i - rsum (lvS S) i = P i
  by_cases hi : i ≤ S.rows
  · rw [rsum_toV h i hi]
    omega
  · rw [rsum_beyond (fun j hj => toV_ge P hj) i (by omega),
      rsum_beyond (lvS_beyond S) i (by omega), rsum_toV h S.rows (Nat.le_refl _),
      h.top S.rows (Nat.le_refl _), h.top i (by omega)]
    omega

/-- **Domino removal.** LR vectors of `S` with content `(m₁, m₂)` and solutions of the
prefix model with the free widths of `S` have the same count. -/
theorem valid_count (hG : Good S) (hsize : rsum (wd S) S.rows = (m₁ : Int) + m₂) (k : Nat) :
    CountOf (Valid S m₁ m₂) k ↔ CountOf (Sol S.rows (fwS S) (MS S m₂)) k := by
  constructor
  · exact LatticeLaws.CountOf.bij (toP S) (toV S) (fun v hv => sol_of_valid hG hv)
      (fun P hP => valid_of_sol hG hsize hP) (fun v hv => toV_toP hv) (fun P hP => toP_toV hP)
  · exact LatticeLaws.CountOf.bij (toV S) (toP S) (fun P hP => valid_of_sol hG hsize hP)
      (fun v hv => sol_of_valid hG hv) (fun P hP => toP_toV hP) (fun v hv => toV_toP hv)

end valid

/-! ## Dilation -/

theorem lvS_scaled (lam nu : List Nat) (t : Nat) :
    ∀ i, lvS (scaled lam nu t) i = (t : Int) * lvS (base lam nu) i
  | 0 => by rw [lvS_zero, lvS_zero, Int.mul_zero]
  | i + 1 => by
    rw [lvS_succ, lvS_succ, out_scaled, inn_scaled, ← Nat.mul_sub]
    push_cast
    rfl

theorem fwS_scaled (lam nu : List Nat) (t : Nat) :
    fwS (scaled lam nu t) = sc t (fwS (base lam nu)) := by
  funext i
  simp only [fwS, sc, lvS_scaled, wd_scaled]
  rw [Int.mul_sub, Int.mul_sub]

theorem MS_scaled (lam nu : List Nat) (t m₂ : Nat) :
    MS (scaled lam nu t) (t * m₂) = (t : Int) * MS (base lam nu) m₂ := by
  unfold MS
  rw [rows_scaled, rows_base, rsum_congr (lvS_scaled lam nu t), rsum_mul, Int.mul_sub]
  push_cast
  rfl

/-- **All scales.** For a good base shape with `|ν| - |λ| = m₁ + m₂`, the LR vectors of
`tν/tλ` with content `(t m₁, t m₂)` are counted by the prefix model at scale `t` with
data independent of `t`. -/
theorem scaled_count {lam nu : List Nat} {m₁ m₂ : Nat} (hG : Good (base lam nu))
    (hsize : rsum (wd (base lam nu)) nu.length = (m₁ : Int) + m₂) (t k : Nat) :
    CountOf (Valid (scaled lam nu t) (t * m₁) (t * m₂)) k ↔
      CountOf (Sol nu.length (sc t (fwS (base lam nu))) ((t : Int) * MS (base lam nu) m₂)) k := by
  have size_t : rsum (wd (scaled lam nu t)) (scaled lam nu t).rows =
      ((t * m₁ : Nat) : Int) + ((t * m₂ : Nat) : Int) := by
    rw [rows_scaled, rsum_wd_scaled, hsize, Int.mul_add]
    push_cast
    rfl
  rw [valid_count (good_scaled hG t) size_t k, fwS_scaled, MS_scaled, rows_scaled]

end LeanUniform

#print axioms LeanUniform.valid_count
#print axioms LeanUniform.scaled_count
