import Std

namespace KTT

/-- For a skew shape with at most three rows, r are its row lengths,
g are the consecutive differences of the inner partition, and m is content.
Trailing zeros are permitted. -/
structure Boundary where
  r₁ : Int
  r₂ : Int
  r₃ : Int
  g₁ : Int
  g₂ : Int
  m₁ : Int
  m₂ : Int
  m₃ : Int

def Boundary.balanced (p : Boundary) : Prop :=
  p.r₁ + p.r₂ + p.r₃ = p.m₁ + p.m₂ + p.m₃

def Boundary.scale (p : Boundary) (t : Int) : Boundary :=
  ⟨t*p.r₁, t*p.r₂, t*p.r₃, t*p.g₁, t*p.g₂, t*p.m₁, t*p.m₂, t*p.m₃⟩

/-- Multiplicities of the letters 1 through i in row i, in row-major order. -/
structure Rows where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
deriving DecidableEq, Repr

/-- The row-sum, content, strict-column and lattice-word conditions. -/
def valid (p : Boundary) (s : Rows) : Prop :=
  (0 ≤ s.a ∧ 0 ≤ s.b ∧ 0 ≤ s.c ∧ 0 ≤ s.d ∧ 0 ≤ s.e ∧ 0 ≤ s.f) ∧
  (s.a = p.r₁ ∧ s.b + s.c = p.r₂ ∧ s.d + s.e + s.f = p.r₃) ∧
  (s.a + s.b + s.d = p.m₁ ∧ s.c + s.e = p.m₂ ∧ s.f = p.m₃) ∧
  (s.b ≤ p.g₁ ∧ s.d ≤ p.g₂ ∧ s.d + s.e ≤ p.g₂ + s.b) ∧
  (s.c ≤ s.a ∧ s.f ≤ s.c ∧ s.c + s.e ≤ s.a + s.b)

def lower (p : Boundary) : Int :=
  max (max (max 0 (p.r₂-p.m₂)) (max (p.m₁-p.r₁-p.g₂) (p.r₃-p.m₃-p.g₂)))
      (max (p.r₂-p.r₁) (p.m₂-p.r₁))

def upper (p : Boundary) : Int :=
  min (min p.r₂ (p.m₁-p.r₁)) (min p.g₁ (p.r₂-p.m₃))

def rebuild (p : Boundary) (x : Int) : Rows :=
  ⟨p.r₁, x, p.r₂-x, p.m₁-p.r₁-x, p.m₂-p.r₂+x, p.m₃⟩

theorem interval_characterization (p : Boundary) (s : Rows) (h : p.balanced)
    (hr : 0 ≤ p.r₁) (hm : 0 ≤ p.m₃) :
    valid p s ↔ s = rebuild p s.b ∧ lower p ≤ s.b ∧ s.b ≤ upper p := by
  cases s with
  | mk a b c d e f =>
    simp [valid, rebuild, lower, upper, Boundary.balanced, Int.max_le, Int.le_min] at *
    omega

/-- The interval index is zero-based. -/
def count (p : Boundary) : Nat := (upper p - lower p + 1).toNat

/-- Each index gives exactly one tableau and conversely. This certifies count. -/
def indexToRows (p : Boundary) (i : Fin (count p)) : Rows :=
  rebuild p (lower p + i.val)

theorem index_bijection (p : Boundary) (h : p.balanced) (hr : 0 ≤ p.r₁)
    (hm : 0 ≤ p.m₃) :
    (∀ i, valid p (indexToRows p i)) ∧
    (∀ s, valid p s → ∃ i, indexToRows p i = s) ∧
    (∀ i j, indexToRows p i = indexToRows p j → i = j) := by
  constructor
  · intro i
    apply (interval_characterization _ _ h hr hm).2
    have hi := i.isLt
    simp [indexToRows, rebuild, count] at *
    omega
  constructor
  · intro s hs
    obtain ⟨he, hl, hu⟩ := (interval_characterization _ _ h hr hm).1 hs
    let i : Fin (count p) := ⟨(s.b - lower p).toNat, by unfold count; omega⟩
    refine ⟨i, ?_⟩
    have hx : lower p + (i.val : Int) = s.b := by dsimp [i]; omega
    simpa [indexToRows, hx] using he.symm
  · intro i j he
    have hx := congrArg Rows.b he
    simp [indexToRows, rebuild] at hx
    apply Fin.ext
    omega

private theorem scaleMax (t a b : Int) (ht : 0 ≤ t) :
    max (t*a) (t*b) = t * max a b := by
  by_cases hab : a ≤ b
  · simp [Int.max_eq_right hab, Int.max_eq_right (Int.mul_le_mul_of_nonneg_left hab ht)]
  · have hba : b ≤ a := by omega
    simp [Int.max_eq_left hba, Int.max_eq_left (Int.mul_le_mul_of_nonneg_left hba ht)]

private theorem scaleMin (t a b : Int) (ht : 0 ≤ t) :
    min (t*a) (t*b) = t * min a b := by
  by_cases hab : a ≤ b
  · simp [Int.min_eq_left hab, Int.min_eq_left (Int.mul_le_mul_of_nonneg_left hab ht)]
  · have hba : b ≤ a := by omega
    simp [Int.min_eq_right hba, Int.min_eq_right (Int.mul_le_mul_of_nonneg_left hba ht)]

theorem lower_scale (p : Boundary) (t : Int) (ht : 0 ≤ t) :
    lower (p.scale t) = t * lower p := by
  unfold lower
  simp only [Boundary.scale, ← Int.mul_sub]
  conv => lhs; rw [← Int.mul_zero t]
  simp only [scaleMax _ _ _ ht]

theorem upper_scale (p : Boundary) (t : Int) (ht : 0 ≤ t) :
    upper (p.scale t) = t * upper p := by
  simp only [upper, Boundary.scale, ← Int.mul_sub, scaleMin _ _ _ ht]

/-- Every three-row boundary with three tableaux has linear stretching. -/
theorem rank_three_stretch (p : Boundary) (hc : count p = 3) (t : Nat) :
    count (p.scale t) = 2*t+1 := by
  unfold count at *
  have ht : (0 : Int) ≤ t := by omega
  have hw : upper p - lower p = 2 := by omega
  rw [upper_scale _ _ ht, lower_scale _ _ ht, ← Int.mul_sub, hw]
  omega

def manuscript : Boundary := ⟨3,3,3,2,2,5,3,1⟩

theorem manuscript_indices (t : Nat) : count (manuscript.scale t) = 2*t+1 :=
  rank_three_stretch _ (by decide) t

theorem manuscript_enumeration :
    (List.finRange (count manuscript)).map (indexToRows manuscript) =
    [⟨3,0,3,2,0,1⟩, ⟨3,1,2,1,1,1⟩, ⟨3,2,1,0,2,1⟩] := by decide

#print axioms interval_characterization
#print axioms index_bijection
#print axioms rank_three_stretch
#print axioms manuscript_indices
#print axioms manuscript_enumeration
end KTT
