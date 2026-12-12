import GeneralLR

/-!
# Rows as runs, for any alphabet

New in pilot-opus55. A weakly increasing row with letters in `1..K`, read from
right to left, is `runs c K` = `K^{c_{K-1}} … 2^{c_1} 1^{c_0}`. Ballot across such a
row reduces to one inequality per adjacent pair of letters, and the letter at a
position (from the left) is `letterAt`.
-/

namespace Runs

open GeneralLR
open IntrinsicLR (Ballot ballot_append_run)

def runs (c : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => List.replicate (c k) (k + 1) ++ runs c k

/-- `asum c m = c 0 + … + c (m-1)`. -/
def asum (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => asum c m + c m

theorem asum_mono (c : Nat → Nat) {a b : Nat} (h : a ≤ b) : asum c a ≤ asum c b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ b ih =>
    by_cases hab : a ≤ b
    · have := ih hab
      simp only [asum]
      omega
    · have : a = b + 1 := by omega
      subst this
      exact Nat.le_refl _

@[simp] theorem length_runs (c : Nat → Nat) (K : Nat) : (runs c K).length = asum c K := by
  induction K with
  | zero => rfl
  | succ K ih => simp [runs, asum, ih, Nat.add_comm]

theorem count_runs (c : Nat → Nat) (K a : Nat) :
    (runs c K).count a = if 1 ≤ a ∧ a ≤ K then c (a - 1) else 0 := by
  induction K with
  | zero =>
    simp only [runs, List.count_nil]
    rw [if_neg (by omega)]
  | succ K ih =>
    simp only [runs, List.count_append, ih, count_replicate_eq]
    by_cases h1 : a = K + 1
    · subst h1
      simp <;> omega
    · by_cases h2 : 1 ≤ a ∧ a ≤ K
      · rw [if_neg h1, if_pos h2, if_pos (by omega)]
        simp
      · rw [if_neg h1, if_neg h2, if_neg (by omega)]

theorem runs_descending (c : Nat → Nat) (K : Nat) : (runs c K).Pairwise (· ≥ ·) := by
  induction K with
  | zero => simp [runs]
  | succ K ih =>
    simp only [runs, List.pairwise_append, List.pairwise_replicate, ih, true_and]
    refine ⟨by intros; omega, ?_⟩
    intro a ha b hb
    have h1 := (List.eq_of_mem_replicate ha)
    have h2 : (runs c K).count b ≠ 0 := by
      have := List.count_pos_iff.mpr hb
      omega
    rw [count_runs] at h2
    split at h2
    · omega
    · exact absurd rfl h2

theorem eq_runs {w : List Nat} {K : Nat} (hd : w.Pairwise (· ≥ ·))
    (h : ∀ a ∈ w, 1 ≤ a ∧ a ≤ K) : w = runs (fun k => w.count (k + 1)) K := by
  apply List.Perm.eq_of_sorted (le := (· ≥ ·)) (fun _ _ _ _ h₁ h₂ => Nat.le_antisymm h₂ h₁)
    hd (runs_descending _ _)
  apply List.perm_iff_count.mpr
  intro a
  rw [count_runs]
  split
  · show w.count a = w.count (a - 1 + 1)
    rw [show a - 1 + 1 = a by omega]
  · apply List.count_eq_zero_of_not_mem
    intro hm
    have := h a hm
    omega

/-- Ballot across a row of runs: one inequality per adjacent pair of letters. -/
theorem ballot_runs (c : Nat → Nat) (K : Nat) : ∀ pre : List Nat,
    Ballot (pre ++ runs c K) ↔
      Ballot pre ∧ ∀ a, 2 ≤ a → a ≤ K → pre.count a + c (a - 1) ≤ pre.count (a - 1) := by
  induction K with
  | zero =>
    intro pre
    simp only [runs, List.append_nil]
    constructor
    · intro h
      exact ⟨h, fun a h1 h2 => by omega⟩
    · intro h
      exact h.1
  | succ K ih =>
    intro pre
    simp only [runs]
    rw [← List.append_assoc, ih, ballot_append_run]
    simp only [List.count_append, count_replicate_eq]
    constructor
    · rintro ⟨⟨hb, hK⟩, hrest⟩
      refine ⟨hb, fun a h1 h2 => ?_⟩
      by_cases ha : a = K + 1
      · subst ha
        have := hK (by omega)
        simpa using this
      · have := hrest a h1 (by omega)
        rw [if_neg ha, if_neg (by omega)] at this
        simpa using this
    · rintro ⟨hb, hall⟩
      refine ⟨⟨hb, fun h2 => ?_⟩, fun a h1 h2 => ?_⟩
      · have := hall (K + 1) h2 (Nat.le_refl _)
        simpa using this
      · have := hall a h1 (by omega)
        rw [if_neg (by omega), if_neg (by omega)]
        simpa using this

/-- The letter at position `p` (from the left) of `1^{c_0} 2^{c_1} … K^{c_{K-1}}`. -/
def letterAt (c : Nat → Nat) (p : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if asum c k ≤ p then k + 1 else letterAt c p k

theorem letterAt_le (c : Nat → Nat) (p K : Nat) : letterAt c p K ≤ K := by
  induction K with
  | zero => exact Nat.le_refl _
  | succ K ih =>
    simp only [letterAt]
    split <;> omega

/-- `letterAt ≥ k+1` iff the first `k` letters end at or before `p`. -/
theorem le_letterAt_iff (c : Nat → Nat) (p : Nat) :
    ∀ K k, k < K → (k + 1 ≤ letterAt c p K ↔ asum c k ≤ p) := by
  intro K
  induction K with
  | zero => intro k hk; omega
  | succ K ih =>
    intro k hk
    simp only [letterAt]
    by_cases hK : asum c K ≤ p
    · rw [if_pos hK]
      have := asum_mono c (show k ≤ K by omega)
      constructor
      · intro _; omega
      · intro _; omega
    · rw [if_neg hK]
      by_cases hkK : k = K
      · subst hkK
        have := letterAt_le c p k
        constructor
        · intro h; omega
        · intro h; exact absurd h hK
      · exact ih k (by omega)

theorem getElem_runs (c : Nat → Nat) (K : Nat) (j : Nat) (hj : j < (runs c K).length) :
    (runs c K)[j] = letterAt c (asum c K - 1 - j) K := by
  induction K generalizing j with
  | zero => simp [asum] at hj
  | succ K ih =>
    simp only [runs, List.getElem_append, List.length_replicate, List.getElem_replicate]
    have hlen : (runs c (K + 1)).length = asum c K + c K := by simp [asum]
    simp only [runs] at hj
    simp only [letterAt, asum]
    split
    · rw [if_pos (by omega)]
    · have hj' : j - c K < (runs c K).length := by simp at hj ⊢; omega
      rw [ih (j - c K) hj', if_neg (by simp at hj; omega)]
      congr 1
      omega

#print axioms eq_runs
#print axioms ballot_runs
#print axioms le_letterAt_iff
#print axioms getElem_runs

end Runs
