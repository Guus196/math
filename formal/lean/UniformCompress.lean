import UniformLaws

/-!
# Removing rows of free width zero

A row of free width `0` carries no free two: `P (j+1) = P j`. Deleting it is a bijection
of solutions at every scale (`drop_count`). Repeating this (`compress`) replaces any data
with nonnegative widths by data whose widths are all positive, with the same count at
every scale. With `model_finite_laws` this removes the positivity hypothesis:
`all_finite_laws` gives, for every `c ≥ 1`, one finite list of laws for all `n`, all
widths and all `M` with count `c` at scale one.
-/

namespace LeanUniform

open LatticeLaws (CountOf exists_of_count length_le_of_nodup_subset)

/-- Delete entry `j` of a sequence. -/
def del (j : Nat) (g : Nat → Int) : Nat → Int := fun i => if i < j then g i else g (i + 1)

theorem del_lt {j i : Nat} (g : Nat → Int) (h : i < j) : del j g i = g i := by
  simp only [del, if_pos h]

theorem del_ge {j i : Nat} (g : Nat → Int) (h : j ≤ i) : del j g i = g (i + 1) := by
  simp only [del, if_neg (show ¬ i < j by omega)]

theorem pre_del_le {j : Nat} (g : Nat → Int) : ∀ i, i ≤ j → pre (del j g) i = pre g i
  | 0, _ => rfl
  | i + 1, h => by
    rw [pre_succ, pre_succ, pre_del_le g i (by omega), del_lt g (by omega : i < j)]

theorem pre_del_ge {j : Nat} {g : Nat → Int} (hz : g j = 0) :
    ∀ i, j ≤ i → pre (del j g) i = pre g (i + 1)
  | 0, h => by
    have e : j = 0 := by omega
    rw [e] at hz
    have h0 : pre g 0 = 0 := rfl
    have h1 : pre (del j g) 0 = 0 := rfl
    rw [pre_succ]
    omega
  | i + 1, h => by
    by_cases e : j = i + 1
    · rw [pre_del_le g (i + 1) (by omega), pre_succ g (i + 1)]
      rw [e] at hz
      omega
    · rw [pre_succ (del j g) i, pre_del_ge hz i (by omega), del_ge g (by omega : j ≤ i),
        pre_succ g (i + 1)]

theorem del_sc (j t : Nat) (f : Nat → Int) : del j (sc t f) = sc t (del j f) := by
  funext i
  by_cases h : i < j
  · simp only [del, sc, if_pos h]
  · simp only [del, sc, if_neg h]

/-- Delete the prefix value at `j + 1` (equal to the one at `j`). -/
def dn (j : Nat) (P : Nat → Int) : Nat → Int := fun i => if i ≤ j then P i else P (i + 1)

/-- Repeat the prefix value at `j`. -/
def upF (j : Nat) (Q : Nat → Int) : Nat → Int := fun i => if i ≤ j then Q i else Q (i - 1)

theorem dn_le {j i : Nat} (P : Nat → Int) (h : i ≤ j) : dn j P i = P i := by
  simp only [dn, if_pos h]

theorem dn_gt {j i : Nat} (P : Nat → Int) (h : j < i) : dn j P i = P (i + 1) := by
  simp only [dn, if_neg (show ¬ i ≤ j by omega)]

theorem upF_le {j i : Nat} (Q : Nat → Int) (h : i ≤ j) : upF j Q i = Q i := by
  simp only [upF, if_pos h]

theorem upF_gt {j i : Nat} (Q : Nat → Int) (h : j < i) : upF j Q i = Q (i - 1) := by
  simp only [upF, if_neg (show ¬ i ≤ j by omega)]

theorem Sol.flat {n j : Nat} {g : Nat → Int} {N : Int} {P : Nat → Int} (h : Sol n g N P)
    (hj : j < n) (hz : g j = 0) : P (j + 1) = P j := by
  have a := h.up j hj
  have b := h.cap j hj
  rw [hz] at b
  omega

theorem drop_sol {n j : Nat} {g : Nat → Int} {N : Int} {P : Nat → Int} (hj : j < n)
    (hz : g j = 0) (h : Sol n g N P) : Sol (n - 1) (del j g) N (dn j P) := by
  have hP := h.flat hj hz
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [dn_le P (Nat.zero_le j)]
    exact h.zero
  · by_cases c : i ≤ j
    · have e : i = j := by omega
      rw [dn_le P c, e, ← hP]
      exact h.top (j + 1) (by omega)
    · rw [dn_gt P (by omega : j < i)]
      exact h.top (i + 1) (by omega)
  · rcases Nat.lt_trichotomy i j with c | c | c
    · rw [dn_le P (by omega : i ≤ j), dn_le P (by omega : i + 1 ≤ j)]
      exact h.up i (by omega)
    · rw [dn_le P (by omega : i ≤ j), dn_gt P (by omega : j < i + 1)]
      have := h.up (i + 1) (by omega)
      rw [c] at this ⊢
      omega
    · rw [dn_gt P (by omega : j < i), dn_gt P (by omega : j < i + 1)]
      exact h.up (i + 1) (by omega)
  · rcases Nat.lt_trichotomy i j with c | c | c
    · rw [dn_le P (by omega : i ≤ j), dn_le P (by omega : i + 1 ≤ j), del_lt g c]
      exact h.cap i (by omega)
    · rw [dn_le P (by omega : i ≤ j), dn_gt P (by omega : j < i + 1),
        del_ge g (by omega : j ≤ i)]
      have := h.cap (i + 1) (by omega)
      rw [c] at this ⊢
      omega
    · rw [dn_gt P (by omega : j < i), dn_gt P (by omega : j < i + 1),
        del_ge g (by omega : j ≤ i)]
      exact h.cap (i + 1) (by omega)
  · rcases Nat.lt_trichotomy i j with c | c | c
    · rw [dn_le P (by omega : i ≤ j), dn_le P (by omega : i + 1 ≤ j),
        pre_del_le g i (by omega)]
      exact h.ballot i (by omega)
    · rw [dn_le P (by omega : i ≤ j), dn_gt P (by omega : j < i + 1),
        pre_del_ge hz i (by omega)]
      have := h.ballot (i + 1) (by omega)
      rw [c] at this ⊢
      omega
    · rw [dn_gt P (by omega : j < i), dn_gt P (by omega : j < i + 1),
        pre_del_ge hz i (by omega)]
      exact h.ballot (i + 1) (by omega)

theorem lift_sol {n j : Nat} {g : Nat → Int} {N : Int} {Q : Nat → Int} (hj : j < n)
    (hz : g j = 0) (h : Sol (n - 1) (del j g) N Q) : Sol n g N (upF j Q) := by
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [upF_le Q (Nat.zero_le j)]
    exact h.zero
  · rw [upF_gt Q (by omega : j < i)]
    exact h.top (i - 1) (by omega)
  · rcases Nat.lt_trichotomy i j with c | c | c
    · rw [upF_le Q (by omega : i ≤ j), upF_le Q (by omega : i + 1 ≤ j)]
      exact h.up i (by omega)
    · rw [upF_le Q (by omega : i ≤ j), upF_gt Q (by omega : j < i + 1)]
      have e : i + 1 - 1 = i := by omega
      simp only [e, Int.le_refl]
    · rw [upF_gt Q (by omega : j < i), upF_gt Q (by omega : j < i + 1)]
      have := h.up (i - 1) (by omega)
      have e : i - 1 + 1 = i := by omega
      have e' : i + 1 - 1 = i := by omega
      rw [e] at this
      rw [e']
      exact this
  · rcases Nat.lt_trichotomy i j with c | c | c
    · rw [upF_le Q (by omega : i ≤ j), upF_le Q (by omega : i + 1 ≤ j)]
      have := h.cap i (by omega)
      rw [del_lt g c] at this
      exact this
    · rw [upF_le Q (by omega : i ≤ j), upF_gt Q (by omega : j < i + 1)]
      have e : i + 1 - 1 = i := by omega
      rw [e, c, hz]
      omega
    · rw [upF_gt Q (by omega : j < i), upF_gt Q (by omega : j < i + 1)]
      have := h.cap (i - 1) (by omega)
      have e : i - 1 + 1 = i := by omega
      have e' : i + 1 - 1 = i := by omega
      rw [del_ge g (by omega : j ≤ i - 1), e] at this
      rw [e']
      exact this
  · rcases Nat.lt_trichotomy i j with c | c | c
    · rw [upF_le Q (by omega : i ≤ j), upF_le Q (by omega : i + 1 ≤ j)]
      have := h.ballot i (by omega)
      rw [pre_del_le g i (by omega)] at this
      exact this
    · rw [upF_le Q (by omega : i ≤ j), upF_gt Q (by omega : j < i + 1)]
      have e : i + 1 - 1 = i := by omega
      rw [e]
      have := h.half i (by omega)
      rw [pre_del_le g i (by omega)] at this
      omega
    · rw [upF_gt Q (by omega : j < i), upF_gt Q (by omega : j < i + 1)]
      have := h.ballot (i - 1) (by omega)
      have e : i - 1 + 1 = i := by omega
      have e' : i + 1 - 1 = i := by omega
      rw [pre_del_ge hz (i - 1) (by omega), e] at this
      rw [e']
      exact this

theorem dn_upF (j : Nat) (Q : Nat → Int) : dn j (upF j Q) = Q := by
  funext i
  by_cases c : i ≤ j
  · rw [dn_le _ c, upF_le Q c]
  · rw [dn_gt _ (by omega : j < i), upF_gt Q (by omega : j < i + 1)]
    have e : i + 1 - 1 = i := by omega
    rw [e]

theorem upF_dn {n j : Nat} {g : Nat → Int} {N : Int} {P : Nat → Int} (h : Sol n g N P)
    (hj : j < n) (hz : g j = 0) : upF j (dn j P) = P := by
  have hP := h.flat hj hz
  funext i
  by_cases c : i ≤ j
  · rw [upF_le _ c, dn_le P c]
  · rw [upF_gt _ (by omega : j < i)]
    by_cases d : i - 1 ≤ j
    · have e : i = j + 1 := by omega
      rw [dn_le P d, e, hP]
      have e' : j + 1 - 1 = j := by omega
      rw [e']
    · rw [dn_gt P (by omega : j < i - 1)]
      have e : i - 1 + 1 = i := by omega
      rw [e]

/-- **Deleting a row of free width zero** preserves the count. -/
theorem drop_count {n j : Nat} {g : Nat → Int} {N : Int} (hj : j < n) (hz : g j = 0)
    (k : Nat) : CountOf (Sol n g N) k ↔ CountOf (Sol (n - 1) (del j g) N) k := by
  constructor
  · exact LatticeLaws.CountOf.bij (dn j) (upF j) (fun P hP => drop_sol hj hz hP)
      (fun Q hQ => lift_sol hj hz hQ) (fun P hP => upF_dn hP hj hz) (fun Q _ => dn_upF j Q)
  · exact LatticeLaws.CountOf.bij (upF j) (dn j) (fun Q hQ => lift_sol hj hz hQ)
      (fun P hP => drop_sol hj hz hP) (fun Q _ => dn_upF j Q) (fun P hP => upF_dn hP hj hz)

/-- **Compression.** Data with nonnegative widths have the counts, at every scale, of data
whose widths are all positive. -/
theorem compress : ∀ (n : Nat) (f : Nat → Int) (M : Int), (∀ i, i < n → 0 ≤ f i) →
    ∃ (m : Nat) (a : Nat → Int), (∀ i, i < m → 1 ≤ a i) ∧
      ∀ t k, CountOf (Sol n (sc t f) ((t : Int) * M)) k ↔
        CountOf (Sol m (sc t a) ((t : Int) * M)) k
  | 0, f, _, _ => ⟨0, f, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => Iff.rfl⟩
  | n + 1, f, M, hf => by
    by_cases hall : ∀ i, i < n + 1 → 1 ≤ f i
    · exact ⟨n + 1, f, hall, fun _ _ => Iff.rfl⟩
    · have hz : ∃ j, j < n + 1 ∧ f j = 0 := by
        apply Classical.byContradiction
        intro hne
        apply hall
        intro i hi
        have h0 := hf i hi
        have h1 : f i ≠ 0 := fun e => hne ⟨i, hi, e⟩
        omega
      obtain ⟨j, hj, fj⟩ := hz
      have hf' : ∀ i, i < n → 0 ≤ del j f i := by
        intro i hi
        by_cases c : i < j
        · rw [del_lt f c]
          exact hf i (by omega)
        · rw [del_ge f (by omega : j ≤ i)]
          exact hf (i + 1) (by omega)
      obtain ⟨m, a, pos, hiff⟩ := compress n (del j f) M hf'
      refine ⟨m, a, pos, fun t k => ?_⟩
      have z : sc t f j = 0 := by
        simp only [sc, fj, Int.mul_zero]
      rw [drop_count (N := (t : Int) * M) hj z k, Nat.add_sub_cancel, del_sc]
      exact hiff t k

theorem Sol.width_nonneg {n : Nat} {f : Nat → Int} {M : Int} {P : Nat → Int} (h : Sol n f M P) :
    ∀ i, i < n → 0 ≤ f i := by
  intro i hi
  have a := h.up i hi
  have b := h.cap i hi
  omega

/-- Two complete duplicate-free lists of the same predicate have the same length. -/
theorem countOf_unique {α : Type} {P : α → Prop} {k k' : Nat} (h : CountOf P k)
    (h' : CountOf P k') : k = k' := by
  obtain ⟨l, nd, mem, len⟩ := h
  obtain ⟨l', nd', mem', len'⟩ := h'
  have a := length_le_of_nodup_subset nd (fun x hx => (mem' x).mp ((mem x).mpr hx))
  have b := length_le_of_nodup_subset nd' (fun x hx => (mem x).mp ((mem' x).mpr hx))
  omega

theorem sc_one_mul (M : Int) : ((1 : Nat) : Int) * M = M := by omega

/-- **Finitely many laws for the prefix model, no positivity hypothesis.** For every
`c ≥ 1` one finite list of laws contains `t ↦ #Sol n (t f) (t M)` for every `n`, all
widths `f` and every `M` with count `c` at scale one. -/
theorem all_finite_laws (c : Nat) (hc : 0 < c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (f : Nat → Int) (M : Int),
      CountOf (Sol n f M) c →
        ∃ F ∈ laws, ∀ t, CountOf (Sol n (sc t f) ((t : Int) * M)) (F t) := by
  obtain ⟨laws, hl⟩ := model_finite_laws c hc
  refine ⟨laws, fun n f M h1 => ?_⟩
  obtain ⟨P₁, hP₁⟩ := exists_of_count h1 hc
  obtain ⟨m, a, pos, hiff⟩ := compress n f M hP₁.width_nonneg
  have one := (hiff 1 c).mp (by rw [sc_one, sc_one_mul]; exact h1)
  rw [sc_one, sc_one_mul] at one
  obtain ⟨F, hF, law⟩ := hl m a M pos one
  exact ⟨F, hF, fun t => (hiff t (F t)).mpr (law t)⟩

end LeanUniform

#print axioms LeanUniform.drop_count
#print axioms LeanUniform.compress
#print axioms LeanUniform.all_finite_laws
