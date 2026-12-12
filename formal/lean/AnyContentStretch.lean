import AnyContent
import TwoLetterStretch

/-!
# Stretching genuine LR tableaux of any content in any rank

New in pilot-opus55. For partitions `λ ⊆ ν` (any number of rows, `Good`) and any
content `μ`, the letter-count arrays of the genuine LR tableaux of shape `tν / tλ`
and content `tμ` form a saturated graded family indexed by `Nat × Nat`.
Consequently, without any restriction on the number of parts of `λ, μ, ν`:

* `lr_lower_bound`: three distinct LR tableaux at `t = 1` give at least `2t+1`
  distinct LR tableaux at every `t`, and `(t+1)(t+2)/2` when their count arrays
  are affinely independent;
* `lr_law_iff_generated`: if there are exactly three LR tableaux at `t = 1`, then
  for each `t` the count of Theorem 1.1 (as a complete list of that length) holds
  iff every LR tableau at scale `t` has count array `a v₀ + b v₁ + c v₂`,
  `a + b + c = t`.
-/

namespace AnyContentStretch

open GeneralLR LowerBound ExactLaw TwoLetter TwoLetterStretch

@[simp] theorem length_dilate (t : Nat) (l : List Nat) : (dilate t l).length = l.length := by
  simp [dilate]

/-- `AnyContent.Valid` for the dilated data, written in terms of the base data. -/
structure VB (lam mu nu : List Nat) (t : Nat) (v : Nat × Nat → Int) : Prop where
  beyond : ∀ i k, (nu.length ≤ i ∨ mu.length ≤ k) → v (i, k) = 0
  nonneg : ∀ i k, 0 ≤ v (i, k)
  rowsum : ∀ i, rsum (fun k => v (i, k)) mu.length = (t : Int) * wd (base lam nu) i
  content : ∀ k, rsum (fun i => v (i, k)) nu.length = (t : Int) * (mu.getD k 0 : Int)
  ballot : ∀ i k, i < nu.length → k + 1 < mu.length →
    rsum (fun j => v (j, k + 1)) i + v (i, k + 1) ≤ rsum (fun j => v (j, k)) i
  col : ∀ i k, i + 1 < nu.length → k < mu.length →
    (t : Int) * (base lam nu).inn (i + 1) + rsum (fun l => v (i + 1, l)) (k + 1) ≤
      (t : Int) * (base lam nu).inn i + rsum (fun l => v (i, l)) k

theorem valid_iff (lam mu nu : List Nat) (t : Nat) (v : Nat × Nat → Int) :
    AnyContent.Valid (scaled lam nu t) (dilate t mu) v ↔ VB lam mu nu t v := by
  constructor
  · intro h
    refine ⟨fun i k hik => h.beyond i k (by simpa using hik), h.nonneg, fun i => ?_, fun k => ?_,
      fun i k hi hk => ?_, fun i k hi hk => ?_⟩
    · have := h.rowsum i
      simp only [length_dilate] at this
      rw [this, wd_scaled]
    · have := h.content k
      simp only [rows_scaled, getD_dilate] at this
      rw [this]
      push_cast
      rfl
    · exact h.ballot i k (by simpa using hi) (by simpa using hk)
    · have := h.col i k (by simpa using hi) (by simpa using hk)
      simp only [inn_scaled] at this
      push_cast at this
      exact this
  · intro h
    refine ⟨fun i k hik => h.beyond i k (by simpa using hik), h.nonneg, fun i => ?_, fun k => ?_,
      fun i k hi hk => ?_, fun i k hi hk => ?_⟩
    · simp only [length_dilate]
      rw [h.rowsum i, wd_scaled]
    · simp only [rows_scaled, getD_dilate]
      rw [h.content k]
      push_cast
      rfl
    · exact h.ballot i k (by simpa using hi) (by simpa using hk)
    · have := h.col i k (by simpa using hi) (by simpa using hk)
      simp only [inn_scaled]
      push_cast
      exact this

#print axioms valid_iff

/-- The dilations as a graded family of integer arrays. -/
def family (lam mu nu : List Nat) : Graded (Nat × Nat) where
  mem t v := VB lam mu nu t v
  zero_mem := {
    beyond := fun _ _ _ => rfl
    nonneg := fun _ _ => Int.le_refl 0
    rowsum := fun _ => by simp [rsum_zero]
    content := fun _ => by simp [rsum_zero]
    ballot := fun _ _ _ _ => by simp [rsum_zero]
    col := fun _ _ _ _ => by simp [rsum_zero] }
  add_mem := fun {s t f g} hf hg => {
    beyond := fun i k hik => by simp [hf.beyond i k hik, hg.beyond i k hik]
    nonneg := fun i k => by have := hf.nonneg i k; have := hg.nonneg i k; omega
    rowsum := fun i => by
      simp only [rsum_add]
      rw [hf.rowsum i, hg.rowsum i]
      push_cast
      rw [Int.add_mul]
    content := fun k => by
      simp only [rsum_add]
      rw [hf.content k, hg.content k]
      push_cast
      rw [Int.add_mul]
    ballot := fun i k hi hk => by
      simp only [rsum_add]
      have := hf.ballot i k hi hk
      have := hg.ballot i k hi hk
      omega
    col := fun i k hi hk => by
      simp only [rsum_add]
      have := hf.col i k hi hk
      have := hg.col i k hi hk
      push_cast
      simp only [Int.add_mul]
      omega }

theorem family_saturated (lam mu nu : List Nat) : Saturated (family lam mu nu) := by
  intro N t f hN h
  change VB lam mu nu (N * t) (fun p => (N : Int) * f p) at h
  have hN' : (0 : Int) < N := by omega
  have hne : (N : Int) ≠ 0 := by omega
  have ceq : ∀ a b : Int, (N : Int) * a = N * b → a = b :=
    fun a b e => Int.eq_of_mul_eq_mul_left hne e
  have cle : ∀ a b : Int, (N : Int) * a ≤ N * b → a ≤ b :=
    fun a b e => Int.le_of_mul_le_mul_left e hN'
  have hNt : ((N * t : Nat) : Int) = (N : Int) * t := by push_cast; rfl
  exact {
    beyond := fun i k hik => by
      have := h.beyond i k hik
      rcases Int.mul_eq_zero.mp this with e | e
      · omega
      · exact e
    nonneg := fun i k => by
      have := h.nonneg i k
      apply Classical.byContradiction
      intro hn
      have := Int.mul_pos hN' (show 0 < -f (i, k) by omega)
      rw [Int.mul_neg] at this
      omega
    rowsum := fun i => by
      have := h.rowsum i
      simp only [rsum_mul] at this
      rw [hNt, Int.mul_assoc] at this
      exact ceq _ _ this
    content := fun k => by
      have := h.content k
      simp only [rsum_mul] at this
      rw [hNt, Int.mul_assoc] at this
      exact ceq _ _ this
    ballot := fun i k hi hk => by
      have := h.ballot i k hi hk
      simp only [rsum_mul] at this
      apply cle
      rw [Int.mul_add]
      exact this
    col := fun i k hi hk => by
      have := h.col i k hi hk
      simp only [rsum_mul] at this
      rw [hNt] at this
      apply cle
      simp only [Int.mul_add, ← Int.mul_assoc]
      exact this }

#print axioms family_saturated

/-! ## Back to genuine stretched LR tableaux -/

section Tableaux

variable {lam mu nu : List Nat}

/-- The letter-count array of a genuine LR tableau of shape `tν/tλ`, content `tμ`. -/
def vecOf {t : Nat} (T : StretchedTableau lam mu nu t) : Vec (Nat × Nat) :=
  AnyContent.encode T.val

theorem vecOf_mem (hG : Good (base lam nu)) {t : Nat} (T : StretchedTableau lam mu nu t) :
    (family lam mu nu).mem t (vecOf T) :=
  (valid_iff lam mu nu t _).1
    (AnyContent.encode_valid (S := scaled lam nu t) (good_scaled hG t) T.property)

def tabOf {t : Nat} (v : Vec (Nat × Nat)) (hv : (family lam mu nu).mem t v) :
    StretchedTableau lam mu nu t :=
  ⟨AnyContent.paint (scaled lam nu t) (dilate t mu) v,
    AnyContent.paint_isLR ((valid_iff lam mu nu t v).2 hv)⟩

theorem vecOf_tabOf {t : Nat} (v : Vec (Nat × Nat)) (hv : (family lam mu nu).mem t v) :
    vecOf (tabOf v hv) = v :=
  AnyContent.encode_paint ((valid_iff lam mu nu t v).2 hv)

theorem tabOf_vecOf (hG : Good (base lam nu)) {t : Nat} (T : StretchedTableau lam mu nu t) :
    tabOf (vecOf T) (vecOf_mem hG T) = T :=
  Subtype.ext (AnyContent.paint_encode (S := scaled lam nu t) (good_scaled hG t) T.property)

theorem vecOf_ne (hG : Good (base lam nu)) {t : Nat} {T U : StretchedTableau lam mu nu t}
    (h : T ≠ U) : ∃ i, vecOf T i ≠ vecOf U i := by
  apply Classical.byContradiction
  intro hn
  apply h
  have he : vecOf T = vecOf U := funext fun i => Classical.byContradiction fun hi => hn ⟨i, hi⟩
  rw [← tabOf_vecOf hG T, ← tabOf_vecOf hG U]
  simp only [he]

theorem tableaux_of_vectors {t : Nat} {L : List (Vec (Nat × Nat))}
    (hL : DistinctIn (family lam mu nu) t L) :
    ∃ L' : List (StretchedTableau lam mu nu t), L'.Nodup ∧ L'.length = L.length ∧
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

/-- **Lower bound for genuine LR tableaux, any shape, any content.** -/
theorem lr_lower_bound (hG : Good (base lam nu)) (T₀ T₁ T₂ : StretchedTableau lam mu nu 1)
    (h01 : T₀ ≠ T₁) (h02 : T₀ ≠ T₂) (h12 : T₁ ≠ T₂) (t : Nat) :
    (∃ L : List (StretchedTableau lam mu nu t), L.Nodup ∧ 2 * t + 1 ≤ L.length) ∧
    (Indep (vecOf T₀) (vecOf T₁) (vecOf T₂) →
      ∃ L : List (StretchedTableau lam mu nu t), L.Nodup ∧
        L.length = (t + 1) * (t + 2) / 2) := by
  obtain ⟨hA, hB⟩ := lower_bound (S := family lam mu nu) (vecOf_mem hG T₀) (vecOf_mem hG T₁)
    (vecOf_mem hG T₂) (vecOf_ne hG h01) (vecOf_ne hG h02) (vecOf_ne hG h12) t
  refine ⟨?_, fun hI => ?_⟩
  · obtain ⟨L, hL, hl⟩ := hA
    obtain ⟨L', hnd, hlen, _⟩ := tableaux_of_vectors hL
    exact ⟨L', hnd, by omega⟩
  · obtain ⟨L, hL, hl⟩ := hB hI
    obtain ⟨L', hnd, hlen, _⟩ := tableaux_of_vectors hL
    exact ⟨L', hnd, by omega⟩

theorem exactlyThree_of (hG : Good (base lam nu)) {T₀ T₁ T₂ : StretchedTableau lam mu nu 1}
    (h01 : T₀ ≠ T₁) (h02 : T₀ ≠ T₂) (h12 : T₁ ≠ T₂) (hall : ∀ T, T = T₀ ∨ T = T₁ ∨ T = T₂) :
    ExactlyThree (family lam mu nu) (vecOf T₀) (vecOf T₁) (vecOf T₂) := by
  refine ⟨vecOf_mem hG T₀, vecOf_mem hG T₁, vecOf_mem hG T₂, vecOf_ne hG h01, vecOf_ne hG h02,
    vecOf_ne hG h12, fun f hf => ?_⟩
  rw [← vecOf_tabOf f hf]
  rcases hall (tabOf f hf) with e | e | e <;> rw [e] <;> simp

/-- **Theorem 1.1 for any `λ, μ, ν` ⇔ generation.**
Suppose the LR tableaux of shape `ν/λ` and content `μ` are exactly `T₀, T₁, T₂`.
Then for every `t` the following are equivalent:
(a) all LR tableaux of shape `tν/tλ`, content `tμ`, fit in a list of length
`(t+1)(t+2)/2` if the count arrays are affinely independent, `2t+1` otherwise;
(b) every such tableau has count array `a v₀ + b v₁ + c v₂`, `a + b + c = t`.
Moreover (b) yields a duplicate-free complete list of exactly that length. -/
theorem lr_law_iff_generated (hG : Good (base lam nu))
    {T₀ T₁ T₂ : StretchedTableau lam mu nu 1}
    (h01 : T₀ ≠ T₁) (h02 : T₀ ≠ T₂) (h12 : T₁ ≠ T₂) (hall : ∀ T, T = T₀ ∨ T = T₁ ∨ T = T₂)
    (t : Nat) :
    (∃ L : List (StretchedTableau lam mu nu t), (∀ T, T ∈ L) ∧
      (Indep (vecOf T₀) (vecOf T₁) (vecOf T₂) → L.length ≤ (t + 1) * (t + 2) / 2) ∧
      (¬ Indep (vecOf T₀) (vecOf T₁) (vecOf T₂) → L.length ≤ 2 * t + 1)) ↔
    (∀ T : StretchedTableau lam mu nu t, ∃ a b c : Nat, a + b + c = t ∧
      vecOf T = comb a b c (vecOf T₀) (vecOf T₁) (vecOf T₂)) := by
  have h3 := exactlyThree_of hG h01 h02 h12 hall
  constructor
  · rintro ⟨L, hc, hl⟩ T
    have hcv : ∀ f, (family lam mu nu).mem t f → f ∈ L.map vecOf := by
      intro f hf
      rw [← vecOf_tabOf f hf]
      exact List.mem_map.2 ⟨_, hc _, rfl⟩
    exact generated_of_law h3 t (L.map vecOf) hcv (by simpa using hl) (vecOf T) (vecOf_mem hG T)
  · intro hgen
    have hGv : ∀ f, (family lam mu nu).mem t f →
        ∃ a b c : Nat, a + b + c = t ∧ f = comb a b c (vecOf T₀) (vecOf T₁) (vecOf T₂) := by
      intro f hf
      rw [← vecOf_tabOf f hf]
      exact hgen _
    obtain ⟨hI, hN⟩ := exact_law_at (family_saturated lam mu nu) h3 t hGv
    have conv : ∀ (L : List (Vec (Nat × Nat))), L.Nodup →
        (∀ f, (family lam mu nu).mem t f ↔ f ∈ L) →
        ∃ L' : List (StretchedTableau lam mu nu t), (∀ T, T ∈ L') ∧ L'.length = L.length := by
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

end AnyContentStretch
