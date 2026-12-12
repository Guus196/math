import TwoLetter

/-!
# Stretching genuine two-letter LR tableaux in arbitrary rank

New in pilot-opus55. For partitions `λ ⊆ ν` with any number of parts and
`μ = (m₁, m₂)`, the two-count vectors of the genuine LR tableaux of shape
`tν / tλ` and content `tμ` form a saturated graded family. Consequently:

* `lr_lower_bound`: three distinct LR tableaux at `t = 1` give at least `2t+1`
  distinct LR tableaux at every `t`, and at least `(t+1)(t+2)/2` when their
  two-count vectors are affinely independent;
* `lr_law_iff_generated`: if there are exactly three LR tableaux at `t = 1`,
  then for each `t` Theorem 1.1's count holds (as a complete list of that
  length) iff every LR tableau at scale `t` has two-count vector `a v₀ + b v₁ + c v₂`
  with `a + b + c = t`.
-/

namespace TwoLetterStretch

open GeneralLR LowerBound ExactLaw TwoLetter

theorem getD_dilate (t : Nat) : ∀ (l : List Nat) (i : Nat), (dilate t l).getD i 0 = t * l.getD i 0
  | [], i => by simp [dilate]
  | a :: l, 0 => by simp [dilate]
  | a :: l, i + 1 => by simpa [dilate] using getD_dilate t l i

def base (lam nu : List Nat) : Skew := ⟨nu, lam⟩
def scaled (lam nu : List Nat) (t : Nat) : Skew := ⟨dilate t nu, dilate t lam⟩

@[simp] theorem rows_scaled (lam nu : List Nat) (t : Nat) : (scaled lam nu t).rows = nu.length := by
  simp [scaled, Skew.rows, dilate]

@[simp] theorem rows_base (lam nu : List Nat) : (base lam nu).rows = nu.length := rfl

@[simp] theorem out_scaled (lam nu : List Nat) (t i : Nat) :
    (scaled lam nu t).out i = t * (base lam nu).out i := by
  simp only [scaled, base, Skew.out]
  exact getD_dilate t nu i

@[simp] theorem inn_scaled (lam nu : List Nat) (t i : Nat) :
    (scaled lam nu t).inn i = t * (base lam nu).inn i := by
  simp only [scaled, base, Skew.inn]
  exact getD_dilate t lam i

theorem wd_scaled (lam nu : List Nat) (t i : Nat) :
    wd (scaled lam nu t) i = (t : Int) * wd (base lam nu) i := by
  simp only [wd, Skew.width, out_scaled, inn_scaled, ← Nat.mul_sub]
  push_cast
  rfl

theorem rsum_wd_scaled (lam nu : List Nat) (t k : Nat) :
    rsum (wd (scaled lam nu t)) k = (t : Int) * rsum (wd (base lam nu)) k := by
  rw [← rsum_mul]
  exact rsum_congr (fun i => wd_scaled lam nu t i) k

theorem good_scaled {lam nu : List Nat} (h : Good (base lam nu)) (t : Nat) :
    Good (scaled lam nu t) :=
  ⟨fun i => by simp only [inn_scaled]; exact Nat.mul_le_mul_left t (h.inn_anti i),
   fun i => by simp only [out_scaled]; exact Nat.mul_le_mul_left t (h.out_anti i),
   fun i => by simp only [inn_scaled, out_scaled]; exact Nat.mul_le_mul_left t (h.inn_le i)⟩

/-- `Valid` for the dilated shape, written in terms of the base shape. -/
structure VB (lam nu : List Nat) (m₁ m₂ t : Nat) (v : Nat → Int) : Prop where
  beyond : ∀ i, nu.length ≤ i → v i = 0
  nonneg : ∀ i, 0 ≤ v i
  le_width : ∀ i, v i ≤ (t : Int) * wd (base lam nu) i
  twos : rsum v nu.length = (t : Int) * m₂
  size : (t : Int) * rsum (wd (base lam nu)) nu.length = (t : Int) * m₁ + (t : Int) * m₂
  ballot : ∀ i, i < nu.length →
    rsum v i + v i ≤ (t : Int) * rsum (wd (base lam nu)) i - rsum v i
  col₁ : ∀ i, i + 1 < nu.length → 0 < t → (base lam nu).inn i < (base lam nu).out i →
    (t : Int) * (base lam nu).inn (i + 1) + ((t : Int) * wd (base lam nu) (i + 1) - v (i + 1)) ≤
      (t : Int) * (base lam nu).inn i
  col₂ : ∀ i, i + 1 < nu.length → 0 < t → (base lam nu).inn i < (base lam nu).out i →
    (t : Int) * (base lam nu).out (i + 1) ≤
      (t : Int) * (base lam nu).inn i + ((t : Int) * wd (base lam nu) i - v i)

private theorem lt_scale {t a b : Nat} (ht : 0 < t) (h : a < b) : t * a < t * b := by
  have := Nat.mul_le_mul_left t (show a + 1 ≤ b by omega)
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

private theorem lt_unscale {t a b : Nat} (h : t * a < t * b) : 0 < t ∧ a < b := by
  constructor
  · rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      simp at h
    · exact h0
  · apply Classical.byContradiction
    intro hn
    have := Nat.mul_le_mul_left t (show b ≤ a by omega)
    omega

theorem valid_iff (lam nu : List Nat) (m₁ m₂ t : Nat) (v : Nat → Int) :
    Valid (scaled lam nu t) (t * m₁) (t * m₂) v ↔ VB lam nu m₁ m₂ t v := by
  constructor
  · intro h
    refine ⟨fun i hi => h.beyond i (by simpa using hi), h.nonneg, fun i => ?_, ?_, ?_,
      fun i hi => ?_, fun i hi ht hio => ?_, fun i hi ht hio => ?_⟩
    · rw [← wd_scaled]
      exact h.le_width i
    · have := h.twos
      simp only [rows_scaled] at this
      rw [this]
      push_cast
      rfl
    · have := h.size
      simp only [rows_scaled, rsum_wd_scaled] at this
      rw [this]
      push_cast
      rfl
    · have := h.ballot i (by simpa using hi)
      rw [rsum_wd_scaled] at this
      exact this
    · have := h.col₁ i (by simpa using hi) (by simp only [inn_scaled, out_scaled]; exact lt_scale ht hio)
      simp only [inn_scaled, wd_scaled] at this
      push_cast at this
      exact this
    · have := h.col₂ i (by simpa using hi) (by simp only [inn_scaled, out_scaled]; exact lt_scale ht hio)
      simp only [inn_scaled, out_scaled, wd_scaled] at this
      push_cast at this
      exact this
  · intro h
    refine ⟨fun i hi => h.beyond i (by simpa using hi), h.nonneg, fun i => ?_, ?_, ?_,
      fun i hi => ?_, fun i hi hio => ?_, fun i hi hio => ?_⟩
    · rw [wd_scaled]
      exact h.le_width i
    · simp only [rows_scaled]
      rw [h.twos]
      push_cast
      rfl
    · simp only [rows_scaled, rsum_wd_scaled]
      rw [h.size]
      push_cast
      rfl
    · rw [rsum_wd_scaled]
      exact h.ballot i (by simpa using hi)
    · simp only [inn_scaled, out_scaled] at hio
      obtain ⟨ht, hio⟩ := lt_unscale hio
      have := h.col₁ i (by simpa using hi) ht hio
      simp only [inn_scaled, wd_scaled]
      push_cast
      exact this
    · simp only [inn_scaled, out_scaled] at hio
      obtain ⟨ht, hio⟩ := lt_unscale hio
      have := h.col₂ i (by simpa using hi) ht hio
      simp only [inn_scaled, out_scaled, wd_scaled]
      push_cast
      exact this

#print axioms valid_iff

/-- The dilations as a graded family of integer vectors. -/
def family (lam nu : List Nat) (m₁ m₂ : Nat) : Graded Nat where
  mem t v := VB lam nu m₁ m₂ t v
  zero_mem := {
    beyond := fun _ _ => rfl
    nonneg := fun _ => Int.le_refl 0
    le_width := fun i => by simp
    twos := by rw [rsum_zero]; simp
    size := by simp
    ballot := fun i _ => by rw [rsum_zero]; simp
    col₁ := fun _ _ h => absurd h (Nat.lt_irrefl 0)
    col₂ := fun _ _ h => absurd h (Nat.lt_irrefl 0) }
  add_mem := fun {s t f g} hf hg => {
    beyond := fun i hi => by simp [hf.beyond i hi, hg.beyond i hi]
    nonneg := fun i => by have := hf.nonneg i; have := hg.nonneg i; omega
    le_width := fun i => by
      have := hf.le_width i
      have := hg.le_width i
      push_cast
      rw [Int.add_mul]
      omega
    twos := by
      rw [rsum_add, hf.twos, hg.twos]
      push_cast
      rw [Int.add_mul]
    size := by
      have := hf.size
      have := hg.size
      push_cast
      simp only [Int.add_mul]
      omega
    ballot := fun i hi => by
      rw [rsum_add]
      have := hf.ballot i hi
      have := hg.ballot i hi
      push_cast
      simp only [Int.add_mul]
      omega
    col₁ := fun i hi _ hio => by
      have hf' : (s : Int) * (base lam nu).inn (i + 1) +
          ((s : Int) * wd (base lam nu) (i + 1) - f (i + 1)) ≤ (s : Int) * (base lam nu).inn i := by
        rcases Nat.eq_zero_or_pos s with hs | hs
        · have h0 : (s : Int) = 0 := by omega
          have := hf.le_width (i + 1)
          have := hf.nonneg (i + 1)
          subst_vars
          push_cast at *
          omega
        · exact hf.col₁ i hi hs hio
      have hg' : (t : Int) * (base lam nu).inn (i + 1) +
          ((t : Int) * wd (base lam nu) (i + 1) - g (i + 1)) ≤ (t : Int) * (base lam nu).inn i := by
        rcases Nat.eq_zero_or_pos t with ht | ht
        · have h0 : (t : Int) = 0 := by omega
          have := hg.le_width (i + 1)
          have := hg.nonneg (i + 1)
          subst_vars
          push_cast at *
          omega
        · exact hg.col₁ i hi ht hio
      push_cast
      simp only [Int.add_mul]
      omega
    col₂ := fun i hi _ hio => by
      have hf' : (s : Int) * (base lam nu).out (i + 1) ≤
          (s : Int) * (base lam nu).inn i + ((s : Int) * wd (base lam nu) i - f i) := by
        rcases Nat.eq_zero_or_pos s with hs | hs
        · have h0 : (s : Int) = 0 := by omega
          have := hf.le_width i
          have := hf.nonneg i
          subst_vars
          push_cast at *
          omega
        · exact hf.col₂ i hi hs hio
      have hg' : (t : Int) * (base lam nu).out (i + 1) ≤
          (t : Int) * (base lam nu).inn i + ((t : Int) * wd (base lam nu) i - g i) := by
        rcases Nat.eq_zero_or_pos t with ht | ht
        · have h0 : (t : Int) = 0 := by omega
          have := hg.le_width i
          have := hg.nonneg i
          subst_vars
          push_cast at *
          omega
        · exact hg.col₂ i hi ht hio
      push_cast
      simp only [Int.add_mul]
      omega }

theorem family_saturated (lam nu : List Nat) (m₁ m₂ : Nat) : Saturated (family lam nu m₁ m₂) := by
  intro N t f hN h
  change VB lam nu m₁ m₂ (N * t) (fun i => (N : Int) * f i) at h
  have hN' : (0 : Int) < N := by omega
  have hne : (N : Int) ≠ 0 := by omega
  have ceq : ∀ a b : Int, (N : Int) * a = N * b → a = b :=
    fun a b e => Int.eq_of_mul_eq_mul_left hne e
  have cle : ∀ a b : Int, (N : Int) * a ≤ N * b → a ≤ b :=
    fun a b e => Int.le_of_mul_le_mul_left e hN'
  have hNt : ((N * t : Nat) : Int) = (N : Int) * t := by push_cast; rfl
  have hsum : ∀ k, rsum (fun i => (N : Int) * f i) k = (N : Int) * rsum f k := rsum_mul _ _
  exact {
    beyond := fun i hi => by
      have := h.beyond i hi
      rcases Int.mul_eq_zero.mp this with e | e
      · omega
      · exact e
    nonneg := fun i => by
      have := h.nonneg i
      apply Classical.byContradiction
      intro hn
      have := Int.mul_pos hN' (show 0 < -f i by omega)
      rw [Int.mul_neg] at this
      omega
    le_width := fun i => by
      have := h.le_width i
      rw [hNt, Int.mul_assoc] at this
      exact cle _ _ this
    twos := by
      have := h.twos
      rw [hsum, hNt, Int.mul_assoc] at this
      exact ceq _ _ this
    size := by
      have := h.size
      rw [hNt] at this
      apply ceq
      simp only [Int.mul_add, ← Int.mul_assoc]
      exact this
    ballot := fun i hi => by
      have := h.ballot i hi
      rw [hsum, hNt] at this
      apply cle
      simp only [Int.mul_add, Int.mul_sub, ← Int.mul_assoc]
      exact this
    col₁ := fun i hi ht hio => by
      have := h.col₁ i hi (Nat.mul_pos hN ht) hio
      rw [hNt] at this
      apply cle
      simp only [Int.mul_add, Int.mul_sub, ← Int.mul_assoc]
      exact this
    col₂ := fun i hi ht hio => by
      have := h.col₂ i hi (Nat.mul_pos hN ht) hio
      rw [hNt] at this
      apply cle
      simp only [Int.mul_add, Int.mul_sub, ← Int.mul_assoc]
      exact this }

#print axioms family_saturated

/-! ## Back to genuine stretched LR tableaux -/

section Tableaux

variable {lam nu : List Nat} {m₁ m₂ : Nat}

/-- The two-count vector of a genuine LR tableau of shape `tν/tλ`, content `tμ`. -/
def vecOf {t : Nat} (T : StretchedTableau lam [m₁, m₂] nu t) : Vec Nat := encode T.val

theorem vecOf_mem (hG : Good (base lam nu)) {t : Nat} (T : StretchedTableau lam [m₁, m₂] nu t) :
    (family lam nu m₁ m₂).mem t (vecOf T) :=
  (valid_iff lam nu m₁ m₂ t _).1
    (encode_valid (S := scaled lam nu t) (m₁ := t * m₁) (m₂ := t * m₂) (good_scaled hG t)
      T.property)

def tabOf {t : Nat} (v : Vec Nat) (hv : (family lam nu m₁ m₂).mem t v) :
    StretchedTableau lam [m₁, m₂] nu t :=
  ⟨paint (scaled lam nu t) v,
    paint_isLR (S := scaled lam nu t) (m₁ := t * m₁) (m₂ := t * m₂)
      ((valid_iff lam nu m₁ m₂ t v).2 hv)⟩

theorem vecOf_tabOf {t : Nat} (v : Vec Nat) (hv : (family lam nu m₁ m₂).mem t v) :
    vecOf (tabOf v hv) = v := by
  have h := (valid_iff lam nu m₁ m₂ t v).2 hv
  exact encode_paint h.nonneg h.le_width

theorem tabOf_vecOf (hG : Good (base lam nu)) {t : Nat} (T : StretchedTableau lam [m₁, m₂] nu t) :
    tabOf (vecOf T) (vecOf_mem hG T) = T :=
  Subtype.ext (paint_encode (S := scaled lam nu t) (m₁ := t * m₁) (m₂ := t * m₂)
    (good_scaled hG t) T.property)

theorem vecOf_ne (hG : Good (base lam nu)) {t : Nat} {T U : StretchedTableau lam [m₁, m₂] nu t}
    (h : T ≠ U) : ∃ i, vecOf T i ≠ vecOf U i := by
  apply Classical.byContradiction
  intro hn
  apply h
  have he : vecOf T = vecOf U := funext fun i => Classical.byContradiction fun hi => hn ⟨i, hi⟩
  rw [← tabOf_vecOf hG T, ← tabOf_vecOf hG U]
  simp only [he]

/-- Lists of distinct vectors become lists of distinct tableaux. -/
theorem tableaux_of_vectors {t : Nat} {L : List (Vec Nat)}
    (hL : DistinctIn (family lam nu m₁ m₂) t L) :
    ∃ L' : List (StretchedTableau lam [m₁, m₂] nu t), L'.Nodup ∧ L'.length = L.length ∧
      ∀ v ∈ L, ∃ T ∈ L', vecOf T = v := by
  refine ⟨L.pmap (fun v hv => tabOf v hv) hL.2, ?_, by simp, ?_⟩
  · unfold List.Nodup
    rw [List.pairwise_pmap]
    apply hL.1.imp
    intro v w hne hv hw he
    apply hne
    have := congrArg vecOf he
    rwa [vecOf_tabOf, vecOf_tabOf] at this
  · intro v hv
    exact ⟨tabOf v (hL.2 v hv), List.mem_pmap.2 ⟨v, hv, rfl⟩, vecOf_tabOf v _⟩

/-- **Lower bound for genuine LR tableaux, any number of rows, two-part `μ`.** -/
theorem lr_lower_bound (hG : Good (base lam nu)) (T₀ T₁ T₂ : StretchedTableau lam [m₁, m₂] nu 1)
    (h01 : T₀ ≠ T₁) (h02 : T₀ ≠ T₂) (h12 : T₁ ≠ T₂) (t : Nat) :
    (∃ L : List (StretchedTableau lam [m₁, m₂] nu t), L.Nodup ∧ 2 * t + 1 ≤ L.length) ∧
    (Indep (vecOf T₀) (vecOf T₁) (vecOf T₂) →
      ∃ L : List (StretchedTableau lam [m₁, m₂] nu t), L.Nodup ∧
        L.length = (t + 1) * (t + 2) / 2) := by
  obtain ⟨hA, hB⟩ := lower_bound (S := family lam nu m₁ m₂) (vecOf_mem hG T₀) (vecOf_mem hG T₁)
    (vecOf_mem hG T₂) (vecOf_ne hG h01) (vecOf_ne hG h02) (vecOf_ne hG h12) t
  refine ⟨?_, fun hI => ?_⟩
  · obtain ⟨L, hL, hl⟩ := hA
    obtain ⟨L', hnd, hlen, _⟩ := tableaux_of_vectors hL
    exact ⟨L', hnd, by omega⟩
  · obtain ⟨L, hL, hl⟩ := hB hI
    obtain ⟨L', hnd, hlen, _⟩ := tableaux_of_vectors hL
    exact ⟨L', hnd, by omega⟩

theorem exactlyThree_of (hG : Good (base lam nu)) {T₀ T₁ T₂ : StretchedTableau lam [m₁, m₂] nu 1}
    (h01 : T₀ ≠ T₁) (h02 : T₀ ≠ T₂) (h12 : T₁ ≠ T₂) (hall : ∀ T, T = T₀ ∨ T = T₁ ∨ T = T₂) :
    ExactlyThree (family lam nu m₁ m₂) (vecOf T₀) (vecOf T₁) (vecOf T₂) := by
  refine ⟨vecOf_mem hG T₀, vecOf_mem hG T₁, vecOf_mem hG T₂, vecOf_ne hG h01, vecOf_ne hG h02,
    vecOf_ne hG h12, fun f hf => ?_⟩
  rw [← vecOf_tabOf f hf]
  rcases hall (tabOf f hf) with e | e | e <;> rw [e] <;> simp

/-- **Theorem 1.1 for two-part `μ` and any number of rows ⇔ generation.**
Suppose the LR tableaux of shape `ν/λ` and content `(m₁, m₂)` are exactly
`T₀, T₁, T₂`. Then for every `t` the following are equivalent:
(a) all LR tableaux of shape `tν/tλ`, content `t(m₁,m₂)`, fit in a list of length
`(t+1)(t+2)/2` if the two-count vectors are affinely independent, `2t+1` otherwise;
(b) every such tableau has two-count vector `a v₀ + b v₁ + c v₂`, `a + b + c = t`.
Moreover (b) yields a duplicate-free complete list of exactly that length. -/
theorem lr_law_iff_generated (hG : Good (base lam nu))
    {T₀ T₁ T₂ : StretchedTableau lam [m₁, m₂] nu 1}
    (h01 : T₀ ≠ T₁) (h02 : T₀ ≠ T₂) (h12 : T₁ ≠ T₂) (hall : ∀ T, T = T₀ ∨ T = T₁ ∨ T = T₂)
    (t : Nat) :
    (∃ L : List (StretchedTableau lam [m₁, m₂] nu t), (∀ T, T ∈ L) ∧
      (Indep (vecOf T₀) (vecOf T₁) (vecOf T₂) → L.length ≤ (t + 1) * (t + 2) / 2) ∧
      (¬ Indep (vecOf T₀) (vecOf T₁) (vecOf T₂) → L.length ≤ 2 * t + 1)) ↔
    (∀ T : StretchedTableau lam [m₁, m₂] nu t, ∃ a b c : Nat, a + b + c = t ∧
      vecOf T = comb a b c (vecOf T₀) (vecOf T₁) (vecOf T₂)) := by
  have h3 := exactlyThree_of hG h01 h02 h12 hall
  constructor
  · rintro ⟨L, hc, hl⟩ T
    have hcv : ∀ f, (family lam nu m₁ m₂).mem t f → f ∈ L.map vecOf := by
      intro f hf
      rw [← vecOf_tabOf f hf]
      exact List.mem_map.2 ⟨_, hc _, rfl⟩
    exact generated_of_law h3 t (L.map vecOf) hcv (by simpa using hl) (vecOf T) (vecOf_mem hG T)
  · intro hgen
    have hGv : ∀ f, (family lam nu m₁ m₂).mem t f →
        ∃ a b c : Nat, a + b + c = t ∧ f = comb a b c (vecOf T₀) (vecOf T₁) (vecOf T₂) := by
      intro f hf
      rw [← vecOf_tabOf f hf]
      exact hgen _
    obtain ⟨hI, hN⟩ := exact_law_at (family_saturated lam nu m₁ m₂) h3 t hGv
    have conv : ∀ (L : List (Vec Nat)), L.Nodup → (∀ f, (family lam nu m₁ m₂).mem t f ↔ f ∈ L) →
        ∃ L' : List (StretchedTableau lam [m₁, m₂] nu t), (∀ T, T ∈ L') ∧ L'.length = L.length := by
      intro L hnd hc
      obtain ⟨L', _, hlen, hmem⟩ := tableaux_of_vectors (L := L)
        ⟨hnd, fun f hf => (hc f).2 hf⟩
      refine ⟨L', fun T => ?_, hlen⟩
      obtain ⟨U, hU, hUe⟩ := hmem (vecOf T) ((hc _).1 (vecOf_mem hG T))
      have : U = T := by
        rw [← tabOf_vecOf hG U, ← tabOf_vecOf hG T]
        simp only [hUe]
      exact this ▸ hU
    by_cases hi : Indep (vecOf T₀) (vecOf T₁) (vecOf T₂)
    · obtain ⟨L, hnd, hc, hl⟩ := hI hi
      obtain ⟨L', hc', hl'⟩ := conv L hnd hc
      exact ⟨L', hc', fun _ => by omega, fun h => absurd hi h⟩
    · obtain ⟨L, hnd, hc, hl⟩ := hN hi
      obtain ⟨L', hc', hl'⟩ := conv L hnd hc
      exact ⟨L', hc', fun h => absurd h hi, fun _ => by omega⟩

end Tableaux

#print axioms lr_lower_bound
#print axioms lr_law_iff_generated

end TwoLetterStretch
