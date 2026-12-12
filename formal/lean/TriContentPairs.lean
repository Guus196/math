import TriContentAlg

/-!
# Day 12 · pairs of row-count vectors with one ballot coupling

`Ballot2 free M A B x y` says: `x` and `y` vanish from row `M` on and at every
non-free row, are nonnegative, sum to `A` and `B`, and satisfy
`Σ_{j ≤ i} y_j ≤ Σ_{j < i} x_j` for every row `i < M`. These are the
semistandard tableaux of shape `(A, B)` whose entries are the free rows, read
through their content vectors (`x` for the first row, `y` for the second).

`pairs free M A B` lists all of them, row by row, without repetition. Its length
is `gt2 q A B`, with `q` the number of free rows below `M`.
-/

namespace Day12Sign

open TwoLetter (rsum rsum_congr)
open LeanSigns (extend cut nfree rsum_congr_lt rsum_nonneg)
open HiveEhrhart (HasCount)

structure Ballot2 (free : Nat → Bool) (M A B : Nat) (x y : Nat → Int) : Prop where
  outx : ∀ i, M ≤ i → x i = 0
  outy : ∀ i, M ≤ i → y i = 0
  fixx : ∀ i, free i = false → x i = 0
  fixy : ∀ i, free i = false → y i = 0
  nonx : ∀ i, 0 ≤ x i
  nony : ∀ i, 0 ≤ y i
  totx : rsum x M = A
  toty : rsum y M = B
  ballot : ∀ i, i < M → rsum y i + y i ≤ rsum x i

abbrev Vec2 := (Nat → Int) × (Nat → Int)

def zero2 : Vec2 := (fun _ => 0, fun _ => 0)

def ext2 (M a b : Nat) (p : Vec2) : Vec2 := (extend M a p.1, extend M b p.2)

/-- All pairs with `Ballot2 free M A B`, built row by row. -/
def pairs (free : Nat → Bool) : Nat → Nat → Nat → List Vec2
  | 0, A, B => if A = 0 ∧ B = 0 then [zero2] else []
  | M + 1, A, B =>
    if free M then
      (List.range (A + 1)).flatMap fun a =>
        if B ≤ a then
          (List.range (B + 1)).flatMap fun b => (pairs free M a b).map (ext2 M (A - a) (B - b))
        else []
    else if B ≤ A then pairs free M A B else []

theorem rsum_extend_below (M v : Nat) (w : Nat → Int) {i : Nat} (hi : i ≤ M) :
    rsum (extend M v w) i = rsum w i :=
  rsum_congr_lt (fun j hj => by simp only [extend]; rw [if_neg (by omega)])

theorem rsum_cut_below (M : Nat) (w : Nat → Int) {i : Nat} (hi : i ≤ M) :
    rsum (cut M w) i = rsum w i :=
  rsum_congr_lt (fun j hj => by simp only [cut]; rw [if_neg (by omega)])

theorem extend_ne (M v : Nat) (w : Nat → Int) {i : Nat} (hi : i ≠ M) : extend M v w i = w i := by
  simp only [extend]
  rw [if_neg hi]

theorem extend_at (M v : Nat) (w : Nat → Int) : extend M v w M = (v : Int) := by
  simp only [extend, if_pos]

theorem cut_ne (M : Nat) (w : Nat → Int) {i : Nat} (hi : i ≠ M) : cut M w i = w i := by
  simp only [cut]
  rw [if_neg hi]

theorem ballot2_succ_free {free : Nat → Bool} {M A B a b : Nat} {w : Vec2}
    (hf : free M = true) (ha : a ≤ A) (hb : b ≤ B) (hBa : B ≤ a)
    (hl : Ballot2 free M a b w.1 w.2) :
    Ballot2 free (M + 1) A B (extend M (A - a) w.1) (extend M (B - b) w.2) := by
  have neM : ∀ i, free i = false → i ≠ M := fun i hi e => by
    subst e
    rw [hf] at hi
    contradiction
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [extend_ne _ _ _ (by omega)]
    exact hl.outx i (by omega)
  · intro i hi
    rw [extend_ne _ _ _ (by omega)]
    exact hl.outy i (by omega)
  · intro i hi
    rw [extend_ne _ _ _ (neM i hi)]
    exact hl.fixx i hi
  · intro i hi
    rw [extend_ne _ _ _ (neM i hi)]
    exact hl.fixy i hi
  · intro i
    by_cases e : i = M
    · subst e
      rw [extend_at]
      omega
    · rw [extend_ne _ _ _ e]
      exact hl.nonx i
  · intro i
    by_cases e : i = M
    · subst e
      rw [extend_at]
      omega
    · rw [extend_ne _ _ _ e]
      exact hl.nony i
  · show rsum (extend M (A - a) w.1) M + extend M (A - a) w.1 M = (A : Int)
    rw [rsum_extend_below _ _ _ (Nat.le_refl M), hl.totx, extend_at]
    omega
  · show rsum (extend M (B - b) w.2) M + extend M (B - b) w.2 M = (B : Int)
    rw [rsum_extend_below _ _ _ (Nat.le_refl M), hl.toty, extend_at]
    omega
  · intro i hi
    by_cases e : i = M
    · subst e
      rw [rsum_extend_below _ _ _ (Nat.le_refl i), rsum_extend_below _ _ _ (Nat.le_refl i),
        extend_at, hl.totx, hl.toty]
      omega
    · rw [rsum_extend_below _ _ _ (by omega), rsum_extend_below _ _ _ (by omega),
        extend_ne _ _ _ e]
      exact hl.ballot i (by omega)

theorem ballot2_cut {free : Nat → Bool} {M A B : Nat} {x y : Nat → Int}
    (hb : Ballot2 free (M + 1) A B x y) :
    Ballot2 free M (rsum x M).toNat (rsum y M).toNat (cut M x) (cut M y) := by
  have nx := rsum_nonneg hb.nonx M
  have ny := rsum_nonneg hb.nony M
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases e : i = M
    · subst e
      simp [cut]
    · rw [cut_ne _ _ e]
      exact hb.outx i (by omega)
  · intro i hi
    by_cases e : i = M
    · subst e
      simp [cut]
    · rw [cut_ne _ _ e]
      exact hb.outy i (by omega)
  · intro i hi
    by_cases e : i = M
    · subst e
      simp [cut]
    · rw [cut_ne _ _ e]
      exact hb.fixx i hi
  · intro i hi
    by_cases e : i = M
    · subst e
      simp [cut]
    · rw [cut_ne _ _ e]
      exact hb.fixy i hi
  · intro i
    by_cases e : i = M
    · subst e
      simp [cut]
    · rw [cut_ne _ _ e]
      exact hb.nonx i
  · intro i
    by_cases e : i = M
    · subst e
      simp [cut]
    · rw [cut_ne _ _ e]
      exact hb.nony i
  · rw [rsum_cut_below _ _ (Nat.le_refl M)]
    omega
  · rw [rsum_cut_below _ _ (Nat.le_refl M)]
    omega
  · intro i hi
    rw [rsum_cut_below _ _ (by omega), rsum_cut_below _ _ (by omega), cut_ne _ _ (by omega)]
    exact hb.ballot i (by omega)

theorem mem_pairs (free : Nat → Bool) : ∀ (M A B : Nat) (p : Vec2),
    p ∈ pairs free M A B ↔ Ballot2 free M A B p.1 p.2
  | 0, A, B, p => by
    simp only [pairs]
    by_cases h : A = 0 ∧ B = 0
    · rw [if_pos h, List.mem_singleton]
      obtain ⟨rfl, rfl⟩ := h
      constructor
      · rintro rfl
        exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
          fun _ => Int.le_refl 0, fun _ => Int.le_refl 0, rfl, rfl,
          fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      · intro hb
        apply Prod.ext
        · funext i
          exact hb.outx i (Nat.zero_le i)
        · funext i
          exact hb.outy i (Nat.zero_le i)
    · rw [if_neg h]
      constructor
      · intro hm
        simp at hm
      · intro hb
        have tx := hb.totx
        have ty := hb.toty
        have z1 : rsum p.1 0 = 0 := rfl
        have z2 : rsum p.2 0 = 0 := rfl
        exact (h ⟨by omega, by omega⟩).elim
  | M + 1, A, B, p => by
    by_cases hf : free M = true
    · simp only [pairs, if_pos hf, List.mem_flatMap, List.mem_range]
      constructor
      · rintro ⟨a, ha, hmem⟩
        by_cases hBa : B ≤ a
        · rw [if_pos hBa] at hmem
          simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hmem
          obtain ⟨b, hb, w, hw, heq⟩ := hmem
          subst heq
          exact ballot2_succ_free hf (by omega) (by omega) hBa ((mem_pairs free M a b w).mp hw)
        · rw [if_neg hBa] at hmem
          simp at hmem
      · intro hb
        have nx := rsum_nonneg hb.nonx M
        have ny := rsum_nonneg hb.nony M
        have lx := hb.nonx M
        have ly := hb.nony M
        have tx : rsum p.1 M + p.1 M = A := hb.totx
        have ty : rsum p.2 M + p.2 M = B := hb.toty
        have bal := hb.ballot M (by omega)
        refine ⟨(rsum p.1 M).toNat, by omega, ?_⟩
        rw [if_pos (by omega)]
        simp only [List.mem_flatMap, List.mem_range, List.mem_map]
        refine ⟨(rsum p.2 M).toNat, by omega, (cut M p.1, cut M p.2),
          (mem_pairs free M _ _ _).mpr (ballot2_cut hb), ?_⟩
        apply Prod.ext
        · funext i
          show extend M (A - (rsum p.1 M).toNat) (cut M p.1) i = p.1 i
          by_cases e : i = M
          · subst e
            rw [extend_at]
            omega
          · rw [extend_ne _ _ _ e, cut_ne _ _ e]
        · funext i
          show extend M (B - (rsum p.2 M).toNat) (cut M p.2) i = p.2 i
          by_cases e : i = M
          · subst e
            rw [extend_at]
            omega
          · rw [extend_ne _ _ _ e, cut_ne _ _ e]
    · have hf' : free M = false := by simpa using hf
      simp only [pairs, hf', Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hm
        by_cases hBA : B ≤ A
        · rw [if_pos hBA] at hm
          have hl := (mem_pairs free M A B p).mp hm
          refine ⟨fun i hi => hl.outx i (by omega), fun i hi => hl.outy i (by omega), hl.fixx,
            hl.fixy, hl.nonx, hl.nony, ?_, ?_, ?_⟩
          · show rsum p.1 M + p.1 M = (A : Int)
            rw [hl.totx, hl.outx M (Nat.le_refl M), Int.add_zero]
          · show rsum p.2 M + p.2 M = (B : Int)
            rw [hl.toty, hl.outy M (Nat.le_refl M), Int.add_zero]
          · intro i hi
            by_cases e : i = M
            · subst e
              rw [hl.totx, hl.toty, hl.outy i (Nat.le_refl i)]
              omega
            · exact hl.ballot i (by omega)
        · rw [if_neg hBA] at hm
          simp at hm
      · intro hb
        have x0 := hb.fixx M hf'
        have y0 := hb.fixy M hf'
        have tx : rsum p.1 M + p.1 M = A := hb.totx
        have ty : rsum p.2 M + p.2 M = B := hb.toty
        have bal := hb.ballot M (by omega)
        rw [if_pos (by omega)]
        apply (mem_pairs free M A B p).mpr
        refine ⟨?_, ?_, hb.fixx, hb.fixy, hb.nonx, hb.nony, by omega, by omega,
          fun i hi => hb.ballot i (by omega)⟩
        · intro i hi
          by_cases e : i = M
          · subst e
            exact x0
          · exact hb.outx i (by omega)
        · intro i hi
          by_cases e : i = M
          · subst e
            exact y0
          · exact hb.outy i (by omega)

theorem rsum_fst_of_block {free : Nat → Bool} {M A B a : Nat} {u : Vec2}
    (hu : u ∈ (if B ≤ a then (List.range (B + 1)).flatMap fun b =>
      (pairs free M a b).map (ext2 M (A - a) (B - b)) else [])) :
    rsum u.1 M = a := by
  by_cases hBa : B ≤ a
  · rw [if_pos hBa] at hu
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hu
    obtain ⟨b, _, w, hw, rfl⟩ := hu
    show rsum (extend M (A - a) w.1) M = a
    rw [rsum_extend_below _ _ _ (Nat.le_refl M)]
    exact ((mem_pairs free M a b w).mp hw).totx
  · rw [if_neg hBa] at hu
    simp at hu

theorem pairs_nodup (free : Nat → Bool) : ∀ M A B : Nat, (pairs free M A B).Nodup
  | 0, A, B => by
    simp only [pairs]
    split
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
  | M + 1, A, B => by
    by_cases hf : free M = true
    · simp only [pairs, if_pos hf]
      apply List.pairwise_flatMap.mpr
      constructor
      · intro a _
        split
        · apply List.pairwise_flatMap.mpr
          constructor
          · intro b _
            apply List.pairwise_map.mpr
            apply LeanSigns.pairwise_of_mem _ (pairs_nodup free M a b)
            intro u v hu hv ne eq
            apply ne
            have hu' := (mem_pairs free M a b u).mp hu
            have hv' := (mem_pairs free M a b v).mp hv
            have e1 := congrArg Prod.fst eq
            have e2 := congrArg Prod.snd eq
            apply Prod.ext
            · funext i
              have hi := congrFun e1 i
              change extend M (A - a) u.1 i = extend M (A - a) v.1 i at hi
              by_cases e : i = M
              · rw [hu'.outx i (by omega), hv'.outx i (by omega)]
              · rwa [extend_ne _ _ _ e, extend_ne _ _ _ e] at hi
            · funext i
              have hi := congrFun e2 i
              change extend M (B - b) u.2 i = extend M (B - b) v.2 i at hi
              by_cases e : i = M
              · rw [hu'.outy i (by omega), hv'.outy i (by omega)]
              · rwa [extend_ne _ _ _ e, extend_ne _ _ _ e] at hi
          · apply (List.nodup_range).imp
            intro b1 b2 ne u hu v hv eq
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
            obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hv
            apply ne
            have e := congrArg (fun p : Vec2 => rsum p.2 M) eq
            change rsum (extend M (B - b1) w.2) M = rsum (extend M (B - b2) w'.2) M at e
            rw [rsum_extend_below _ _ _ (Nat.le_refl M),
              rsum_extend_below _ _ _ (Nat.le_refl M)] at e
            have t1 := ((mem_pairs free M a b1 w).mp hw).toty
            have t2 := ((mem_pairs free M a b2 w').mp hw').toty
            omega
        · exact List.Pairwise.nil
      · apply (List.nodup_range).imp
        intro a1 a2 ne u hu v hv eq
        apply ne
        have t1 := rsum_fst_of_block hu
        have t2 := rsum_fst_of_block hv
        rw [eq] at t1
        omega
    · have hf' : free M = false := by simpa using hf
      simp only [pairs, hf', Bool.false_eq_true, ↓reduceIte]
      split
      · exact pairs_nodup free M A B
      · exact List.Pairwise.nil

theorem length_pairs (free : Nat → Bool) : ∀ M A B : Nat,
    (pairs free M A B).length = gt2 (nfree free M) A B
  | 0, A, B => by
    simp only [pairs, nfree, gt2]
    split <;> rfl
  | M + 1, A, B => by
    cases e : free M
    · have hM : nfree free (M + 1) = nfree free M := by simp [nfree, e]
      simp only [pairs, e, Bool.false_eq_true, ↓reduceIte, hM]
      split
      · exact length_pairs free M A B
      · rw [gt2_lt _ A B (by omega)]
        rfl
    · have hM : nfree free (M + 1) = nfree free M + 1 := by simp [nfree, e]
      simp only [pairs, e, ↓reduceIte, hM, List.length_flatMap, gt2]
      congr 1
      apply List.map_congr_left
      intro a _
      by_cases hBa : B ≤ a
      · rw [if_pos hBa, if_pos hBa]
        simp only [List.length_flatMap, List.length_map]
        congr 1
        apply List.map_congr_left
        intro b _
        exact length_pairs free M a b
      · rw [if_neg hBa, if_neg hBa]
        rfl

/-- **The pair count.** -/
theorem pairs_count (free : Nat → Bool) (M A B : Nat) :
    HasCount {p : Vec2 // Ballot2 free M A B p.1 p.2} (gt2 (nfree free M) A B) := by
  have c := EhrhartCells.count_of_list (pairs_nodup free M A B) (fun p => mem_pairs free M A B p)
  rwa [length_pairs] at c

end Day12Sign

#print axioms Day12Sign.pairs_count
