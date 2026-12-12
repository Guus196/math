import TermTrace

/-!
# Terminal case, part 8: generic position from an irreducible family

Effective §1.5 justifies the genericity used in (4b) and (4c) by two sentences: "Generic lengths
are well-defined by finite-dimensional matrix ranks" and "these are finitely many dense open
conditions on an irreducible product". This module proves that step.

An `IrreducibleFamily` on the family `fam` (the family `𝓛` of linear sections) consists of open
sets on every parameter space `𝓛^n` (tuples `u : Nat → A` with `u i ∈ 𝓛` for `i < n`), closed
under finite intersections, such that

* (irreducibility) two open sets meeting `𝓛^n` meet each other on `𝓛^n`, and
* (upper semicontinuity of the length, a matrix-rank condition) for every choice `σ` of `k`
  distinct coordinates and every `d`, the set where `A` modulo the selected members has length at
  most `d` is open.

`generic_of_irreducible` derives `GenericPosition` from these two facts and `𝓛 ≠ ∅`: the least
length `b_k` is attained (`bmin_attained`), so each condition "the members `u ∘ σ` give `b_k`" is
a nonempty open condition on `𝓛^n`; for fixed `n` there are finitely many choices `(k, σ)`
(`k ≤ n` by the pigeonhole principle `pigeonhole`, and `σ` matters only below `k`), enumerated by
`AllCodes`; finitely many nonempty open conditions on an irreducible space hold simultaneously
(`ball_open_ne`).

Conversely `GenericPosition` yields an irreducible family (`irreducible_of_generic`: the open
sets of `𝓛^n` are the sets containing one fixed generic tuple, and the sets missing `𝓛^n`), so
the two formulations are equivalent. The point of `IrreducibleFamily` is that it consists of the
two standard facts the paper cites. `JetModelIrr` is `JetModel` with the field `generic`
replaced by an irreducible family and `𝓛 ≠ ∅`; `TerminalJetIrr` uses it.
-/

namespace TermLin

section Pigeon

/-- The `a`-th index different from `a₀`. -/
def skip (a₀ a : Nat) : Nat := if a < a₀ then a else a + 1

theorem skip_ne (a₀ a : Nat) : skip a₀ a ≠ a₀ := by
  unfold skip
  by_cases h : a < a₀
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem skip_le (a₀ a : Nat) : skip a₀ a ≤ a + 1 := by
  unfold skip
  by_cases h : a < a₀
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem skip_inj {a₀ a b : Nat} (h : skip a₀ a = skip a₀ b) : a = b := by
  unfold skip at h
  by_cases ha : a < a₀ <;> by_cases hb : b < a₀
  · rw [if_pos ha, if_pos hb] at h; exact h
  · rw [if_pos ha, if_neg hb] at h; omega
  · rw [if_neg ha, if_pos hb] at h; omega
  · rw [if_neg ha, if_neg hb] at h; omega

/-- **Pigeonhole**: `k` distinct values below `n` force `k ≤ n`. -/
theorem pigeonhole (n : Nat) : ∀ (k : Nat) (σ : Nat → Nat),
    (∀ a b, a < k → b < k → σ a = σ b → a = b) → (∀ a, a < k → σ a < n) → k ≤ n := by
  induction n with
  | zero =>
    intro k _ _ hr
    cases k with
    | zero => exact Nat.le_refl 0
    | succ k => exact absurd (hr 0 (Nat.succ_pos k)) (Nat.not_lt_zero _)
  | succ n ih =>
    intro k σ hi hr
    by_cases h : ∃ a, a < k ∧ σ a = n
    · obtain ⟨a₀, ha₀, hσ⟩ := h
      have key := ih (k - 1) (fun a => σ (skip a₀ a))
        (by
          intro a b ha hb hab
          have h1 := skip_le a₀ a
          have h2 := skip_le a₀ b
          exact skip_inj (hi (skip a₀ a) (skip a₀ b) (by omega) (by omega) hab))
        (by
          intro a ha
          have h1 := skip_le a₀ a
          have hlt := hr (skip a₀ a) (by omega)
          have hne : σ (skip a₀ a) ≠ n := by
            intro e
            rw [← hσ] at e
            exact skip_ne a₀ a (hi (skip a₀ a) a₀ (by omega) ha₀ e)
          show σ (skip a₀ a) < n
          omega)
      omega
    · have hr' : ∀ a, a < k → σ a < n := by
        intro a ha
        have h1 := hr a ha
        have h2 : σ a ≠ n := fun e => h ⟨a, ha, e⟩
        omega
      have := ih k σ hi hr'
      omega

/-- A nonempty set of natural numbers has a least element. -/
theorem exists_least (P : Nat → Prop) (h : ∃ e, P e) : ∃ e, P e ∧ ∀ e', P e' → e ≤ e' := by
  apply Classical.byContradiction
  intro H
  have low : ∀ N, ∀ e, e < N → ¬ P e := by
    intro N
    induction N with
    | zero => intro e he; exact absurd he (Nat.not_lt_zero e)
    | succ N ih =>
      intro e he hP
      by_cases hlt : e < N
      · exact ih e hlt hP
      · apply H
        refine ⟨e, hP, fun e' hP' => ?_⟩
        apply Classical.byContradiction
        intro hne
        exact ih e' (by omega) hP'
  obtain ⟨e, hP⟩ := h
  exact low (e + 1) e (Nat.lt_succ_self e) hP

end Pigeon

section Finite

variable {A : Type}

/-- `u` is a point of `𝓛^n`: its first `n` entries are members of the family. -/
def Pts (fam : A → Prop) (n : Nat) (u : Nat → A) : Prop := ∀ i, i < n → fam (u i)

/-- The sequence `h, τ 0, τ 1, …`. -/
def consSeq (h : Nat) (τ : Nat → Nat) : Nat → Nat
  | 0 => h
  | a + 1 => τ a

/-- The conjunction of the conditions `C σ` over all sequences `σ` with `σ a < n` for `a < j`
    (and `σ a = 0` for `a ≥ j`): finitely many conditions. -/
def AllCodes (n : Nat) : Nat → ((Nat → Nat) → (Nat → A) → Prop) → (Nat → A) → Prop
  | 0, C => C (fun _ => 0)
  | j + 1, C => fun u => ∀ h, h < n → AllCodes n j (fun τ => C (consSeq h τ)) u

theorem allCodes_succ (n j : Nat) (C : (Nat → Nat) → (Nat → A) → Prop) (u : Nat → A) :
    AllCodes n (j + 1) C u = ∀ h, h < n → AllCodes n j (fun τ => C (consSeq h τ)) u := rfl

/-- A finite intersection of open sets is open. -/
theorem ball_open (O : ((Nat → A) → Prop) → Prop) (huniv : O (fun _ => True))
    (hinter : ∀ S T, O S → O T → O (fun u => S u ∧ T u)) :
    ∀ (N : Nat) (S : Nat → (Nat → A) → Prop), (∀ h, h < N → O (S h)) →
      O (fun u => ∀ h, h < N → S h u)
  | 0, S, _ => by
    have e : (fun u => ∀ h, h < 0 → S h u) = (fun _ => True) := by
      funext u
      apply propext
      constructor
      · intro _; trivial
      · intro _ h hh; exact absurd hh (Nat.not_lt_zero h)
    rw [e]
    exact huniv
  | N + 1, S, hS => by
    have e : (fun u => ∀ h, h < N + 1 → S h u) = (fun u => (∀ h, h < N → S h u) ∧ S N u) := by
      funext u
      apply propext
      constructor
      · intro H
        exact ⟨fun h hh => H h (Nat.lt_succ_of_lt hh), H N (Nat.lt_succ_self N)⟩
      · intro H h hh
        by_cases hlt : h < N
        · exact H.1 h hlt
        · have hN : h = N := by omega
          rw [hN]
          exact H.2
    rw [e]
    exact hinter _ _ (ball_open O huniv hinter N S (fun h hh => hS h (Nat.lt_succ_of_lt hh)))
      (hS N (Nat.lt_succ_self N))

/-- **Finitely many nonempty open conditions on an irreducible space hold simultaneously.** -/
theorem ball_open_ne (O : ((Nat → A) → Prop) → Prop) (P : (Nat → A) → Prop)
    (huniv : O (fun _ => True)) (hP : ∃ u, P u)
    (hinter : ∀ S T, O S → O T → O (fun u => S u ∧ T u))
    (hirr : ∀ S T, O S → O T → (∃ u, P u ∧ S u) → (∃ u, P u ∧ T u) → ∃ u, P u ∧ S u ∧ T u) :
    ∀ (N : Nat) (S : Nat → (Nat → A) → Prop), (∀ h, h < N → O (S h) ∧ ∃ u, P u ∧ S h u) →
      O (fun u => ∀ h, h < N → S h u) ∧ ∃ u, P u ∧ ∀ h, h < N → S h u
  | 0, S, _ => by
    refine ⟨ball_open O huniv hinter 0 S (fun h hh => absurd hh (Nat.not_lt_zero h)), ?_⟩
    obtain ⟨u, hu⟩ := hP
    exact ⟨u, hu, fun h hh => absurd hh (Nat.not_lt_zero h)⟩
  | N + 1, S, hS => by
    have ih := ball_open_ne O P huniv hP hinter hirr N S
      (fun h hh => hS h (Nat.lt_succ_of_lt hh))
    have hopen := ball_open O huniv hinter (N + 1) S (fun h hh => (hS h hh).1)
    refine ⟨hopen, ?_⟩
    obtain ⟨u, hu, hS', hSN⟩ := hirr _ _ ih.1 (hS N (Nat.lt_succ_self N)).1 ih.2
      (hS N (Nat.lt_succ_self N)).2
    refine ⟨u, hu, fun h hh => ?_⟩
    by_cases hlt : h < N
    · exact hS' h hlt
    · have hN : h = N := by omega
      rw [hN]
      exact hSN

/-- `AllCodes` of nonempty open conditions is a nonempty open condition. -/
theorem allCodes_open_ne (O : ((Nat → A) → Prop) → Prop) (P : (Nat → A) → Prop)
    (huniv : O (fun _ => True)) (hP : ∃ u, P u)
    (hinter : ∀ S T, O S → O T → O (fun u => S u ∧ T u))
    (hirr : ∀ S T, O S → O T → (∃ u, P u ∧ S u) → (∃ u, P u ∧ T u) → ∃ u, P u ∧ S u ∧ T u)
    (n : Nat) : ∀ (j : Nat) (C : (Nat → Nat) → (Nat → A) → Prop),
      (∀ σ, O (C σ) ∧ ∃ u, P u ∧ C σ u) → O (AllCodes n j C) ∧ ∃ u, P u ∧ AllCodes n j C u
  | 0, _, hC => hC (fun _ => 0)
  | j + 1, C, hC =>
    ball_open_ne O P huniv hP hinter hirr n (fun h => AllCodes n j (fun τ => C (consSeq h τ)))
      (fun h _ => allCodes_open_ne O P huniv hP hinter hirr n j (fun τ => C (consSeq h τ))
        (fun σ => hC (consSeq h σ)))

/-- `AllCodes` contains the condition of every sequence below `n`, up to its values from `j` on. -/
theorem allCodes_spec (n : Nat) : ∀ (j : Nat) (C : (Nat → Nat) → (Nat → A) → Prop) (u : Nat → A),
    AllCodes n j C u → ∀ σ : Nat → Nat, (∀ a, a < j → σ a < n) →
      ∃ σ' : Nat → Nat, (∀ a, a < j → σ' a = σ a) ∧ C σ' u
  | 0, _, _, hA, _, _ => ⟨fun _ => 0, fun a ha => absurd ha (Nat.not_lt_zero a), hA⟩
  | j + 1, C, u, hA, σ, hσ => by
    rw [allCodes_succ] at hA
    have h1 : AllCodes n j (fun τ => C (consSeq (σ 0) τ)) u := hA (σ 0) (hσ 0 (Nat.succ_pos j))
    obtain ⟨τ', hτ', hC⟩ := allCodes_spec n j _ u h1 (fun a => σ (a + 1))
      (fun a ha => hσ (a + 1) (by omega))
    refine ⟨consSeq (σ 0) τ', fun a ha => ?_, hC⟩
    cases a with
    | zero => rfl
    | succ a => exact hτ' a (by omega)

/-- Put `v a` at coordinate `σ a` (for `a < k`) and `x₀` elsewhere. -/
noncomputable def spread (σ : Nat → Nat) (k : Nat) (v : Nat → A) (x₀ : A) (i : Nat) : A :=
  @dite A (∃ a, a < k ∧ σ a = i) (Classical.propDecidable _) (fun h => v (Classical.choose h))
    (fun _ => x₀)

theorem spread_at {σ : Nat → Nat} {k : Nat} (hσ : ∀ a b, a < k → b < k → σ a = σ b → a = b)
    (v : Nat → A) (x₀ : A) {a : Nat} (ha : a < k) : spread σ k v x₀ (σ a) = v a := by
  have h : ∃ a', a' < k ∧ σ a' = σ a := ⟨a, ha, rfl⟩
  unfold spread
  rw [dif_pos h]
  have hs := Classical.choose_spec h
  exact congrArg v (hσ _ _ hs.1 ha hs.2)

theorem spread_mem {fam : A → Prop} {σ : Nat → Nat} {k : Nat} {v : Nat → A} {x₀ : A}
    (hv : ∀ a, a < k → fam (v a)) (hx₀ : fam x₀) (i : Nat) : fam (spread σ k v x₀ i) := by
  unfold spread
  by_cases h : ∃ a, a < k ∧ σ a = i
  · rw [dif_pos h]
    exact hv _ (Classical.choose_spec h).1
  · rw [dif_neg h]
    exact hx₀

end Finite

/-- **An irreducible family with upper semicontinuous lengths** (effective §1.5): open sets on
    every parameter space `𝓛^n`, closed under finite intersections; irreducibility of `𝓛^n`;
    and, for `k` distinct coordinates `σ`, the set where the length of `A` modulo the selected
    members is at most `d` is open (the length is `dim A` minus a matrix rank). -/
structure IrreducibleFamily (K : Type) {A : Type} [LField K] [LAlg K A] [FinDim K A]
    (fam : A → Prop) where
  /-- the open sets of `𝓛^n` -/
  IsOpen : Nat → ((Nat → A) → Prop) → Prop
  open_univ : ∀ n, IsOpen n (fun _ => True)
  open_inter : ∀ n (S T : (Nat → A) → Prop), IsOpen n S → IsOpen n T →
    IsOpen n (fun u => S u ∧ T u)
  /-- `𝓛^n` is irreducible: open sets meeting it meet each other on it -/
  irreducible : ∀ n (S T : (Nat → A) → Prop), IsOpen n S → IsOpen n T →
    (∃ u, Pts fam n u ∧ S u) → (∃ u, Pts fam n u ∧ T u) → ∃ u, Pts fam n u ∧ S u ∧ T u
  /-- upper semicontinuity of the length (generic lengths by matrix ranks) -/
  semicont : ∀ n k (σ : Nat → Nat), (∀ a b, a < k → b < k → σ a = σ b → a = b) →
    (∀ a, a < k → σ a < n) → ∀ d,
      IsOpen n (fun u => colen (genIdeal K (fun a => u (σ a)) k) ≤ d)

section Generic

variable {K : Type} [LField K] {A : Type} [LAlg K A] [FinDim K A]

/-- `b_k` is attained once the family is nonempty. -/
theorem bmin_attained {fam : A → Prop} (hne : ∃ x, fam x) (k : Nat) :
    Attained K fam k (bmin K fam k) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have h0 : ∃ e, Attained K fam k e := ⟨_, fun _ => x₀, fun _ _ => hx₀, rfl⟩
  obtain ⟨e, he, hmin⟩ := exists_least (Attained K fam k) h0
  rw [bmin_eq he hmin]
  exact he

/-- The condition that the members `u ∘ σ` give the generic length `b_k`, when `σ` selects `k`
    distinct coordinates of `𝓛^n` (no condition otherwise). -/
def GoodAt (K : Type) {A : Type} [LField K] [LAlg K A] [FinDim K A] (fam : A → Prop)
    (n k : Nat) (σ : Nat → Nat) (u : Nat → A) : Prop :=
  ((∀ a b, a < k → b < k → σ a = σ b → a = b) ∧ (∀ a, a < k → σ a < n)) →
    colen (genIdeal K (fun a => u (σ a)) k) ≤ bmin K fam k

/-- Each condition `GoodAt` is open (semicontinuity) and nonempty (`b_k` is attained). -/
theorem goodAt_open_ne {fam : A → Prop} (F : IrreducibleFamily K fam) (hne : ∃ x, fam x)
    (n k : Nat) (σ : Nat → Nat) :
    F.IsOpen n (GoodAt K fam n k σ) ∧ ∃ u, Pts fam n u ∧ GoodAt K fam n k σ u := by
  obtain ⟨x₀, hx₀⟩ := hne
  by_cases H : (∀ a b, a < k → b < k → σ a = σ b → a = b) ∧ (∀ a, a < k → σ a < n)
  · refine ⟨?_, ?_⟩
    · have e : GoodAt K fam n k σ =
          (fun u => colen (genIdeal K (fun a => u (σ a)) k) ≤ bmin K fam k) := by
        funext u
        apply propext
        exact ⟨fun h => h H, fun h _ => h⟩
      rw [e]
      exact F.semicont n k σ H.1 H.2 _
    · obtain ⟨v, hv, hcv⟩ := bmin_attained (K := K) ⟨x₀, hx₀⟩ k
      refine ⟨spread σ k v x₀, fun i _ => spread_mem hv hx₀ i, fun _ => ?_⟩
      have e2 : genIdeal K (fun a => spread σ k v x₀ (σ a)) k = genIdeal K v k :=
        genIdeal_congr _ _ k (fun a ha => spread_at H.1 v x₀ ha)
      rw [e2]
      exact Nat.le_of_eq hcv
  · refine ⟨?_, ⟨fun _ => x₀, fun _ _ => hx₀, fun h => absurd h H⟩⟩
    have e : GoodAt K fam n k σ = (fun _ => True) := by
      funext u
      apply propext
      exact ⟨fun _ => trivial, fun _ h => absurd h H⟩
    rw [e]
    exact F.open_univ n

/-- **Generic position from an irreducible family** (effective §1.5: "finitely many dense open
    conditions on an irreducible product"). -/
theorem generic_of_irreducible {fam : A → Prop} (F : IrreducibleFamily K fam)
    (hne : ∃ x, fam x) : GenericPosition K fam := by
  intro n
  have hP : ∃ u, Pts fam n u := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨fun _ => x₀, fun _ _ => hx₀⟩
  have hall := ball_open_ne (F.IsOpen n) (Pts fam n) (F.open_univ n) hP (F.open_inter n)
    (F.irreducible n) (n + 1) (fun k => AllCodes n k (GoodAt K fam n k))
    (fun k _ => allCodes_open_ne (F.IsOpen n) (Pts fam n) (F.open_univ n) hP (F.open_inter n)
      (F.irreducible n) n k (GoodAt K fam n k) (fun σ => goodAt_open_ne F hne n k σ))
  obtain ⟨u, hu, hgood⟩ := hall.2
  refine ⟨u, hu, fun k σ hinj hrange => ?_⟩
  have hk : k ≤ n := pigeonhole n k σ hinj hrange
  obtain ⟨σ', hσ', hG⟩ := allCodes_spec n k (GoodAt K fam n k) u (hgood k (by omega)) σ hrange
  have hinj' : ∀ a b, a < k → b < k → σ' a = σ' b → a = b := by
    intro a b ha hb h
    rw [hσ' a ha, hσ' b hb] at h
    exact hinj a b ha hb h
  have hrange' : ∀ a, a < k → σ' a < n := by
    intro a ha
    rw [hσ' a ha]
    exact hrange a ha
  have hle : colen (genIdeal K (fun a => u (σ' a)) k) ≤ bmin K fam k := hG ⟨hinj', hrange'⟩
  have e : genIdeal K (fun a => u (σ' a)) k = genIdeal K (fun a => u (σ a)) k :=
    genIdeal_congr _ _ k (fun a ha => by show u (σ' a) = u (σ a); rw [hσ' a ha])
  rw [e] at hle
  have hge : bmin K fam k ≤ colen (genIdeal K (fun a => u (σ a)) k) :=
    bmin_le ⟨fun a => u (σ a), fun a ha => hu (σ a) (hrange a ha), rfl⟩
  exact Nat.le_antisymm hle hge

/-- **Conversely**, generic position gives an irreducible family: the open sets of `𝓛^n` are the
    sets containing a fixed generic tuple, and the sets missing `𝓛^n`. -/
theorem irreducible_of_generic {fam : A → Prop} (hg : GenericPosition K fam) :
    Nonempty (IrreducibleFamily K fam) := by
  refine ⟨{
    IsOpen := fun n S => S (Classical.choose (hg n)) ∨ ∀ u, Pts fam n u → ¬ S u
    open_univ := fun _ => Or.inl trivial
    open_inter := ?_
    irreducible := ?_
    semicont := ?_ }⟩
  · intro n S T hS hT
    cases hS with
    | inl hS =>
      cases hT with
      | inl hT => exact Or.inl ⟨hS, hT⟩
      | inr hT => exact Or.inr (fun u hu h => hT u hu h.2)
    | inr hS => exact Or.inr (fun u hu h => hS u hu h.1)
  · intro n S T hS hT hSne hTne
    obtain ⟨u, hu, hSu⟩ := hSne
    obtain ⟨w, hw, hTw⟩ := hTne
    have hspec := Classical.choose_spec (hg n)
    cases hS with
    | inl hS =>
      cases hT with
      | inl hT => exact ⟨_, hspec.1, hS, hT⟩
      | inr hT => exact absurd hTw (hT w hw)
    | inr hS => exact absurd hSu (hS u hu)
  · intro n k σ hinj hrange d
    have hspec := Classical.choose_spec (hg n)
    by_cases hd : bmin K fam k ≤ d
    · refine Or.inl ?_
      show colen (genIdeal K (fun a => Classical.choose (hg n) (σ a)) k) ≤ d
      rw [hspec.2 k σ hinj hrange]
      exact hd
    · refine Or.inr ?_
      intro u hu hle
      have hge : bmin K fam k ≤ colen (genIdeal K (fun a => u (σ a)) k) :=
        bmin_le ⟨fun a => u (σ a), fun a ha => hu (σ a) (hrange a ha), rfl⟩
      exact hd (Nat.le_trans hge hle)

end Generic

/-- **The jet model with an irreducible family**: as `JetModel`, with `generic` replaced by an
    irreducible family with upper semicontinuous lengths, and `𝓛 ≠ ∅`. -/
structure JetModelIrr (m r g : Nat) where
  /-- the field `F̄` -/
  K : Type
  /-- the intrinsic jet algebra `S/I ⊗ F̄` -/
  A : Type
  [instField : LField K]
  [instAlg : LAlg K A]
  [instFin : FinDim K A]
  /-- §1.4, last paragraph: `S/I` has length `g + 1` -/
  length : dim (Sub.top : Sub K A) = g + 1
  /-- the maximal ideal `(S/I)_+` -/
  maxIdeal : Sub K A
  maxIdeal_isIdeal : IsIdeal maxIdeal
  /-- `I₀ = 0` -/
  maxIdeal_colen : colen maxIdeal = 1
  /-- the family `𝓛` of linear sections -/
  fam : A → Prop
  /-- `𝓛 ≠ ∅` -/
  fam_nonempty : ∃ x, fam x
  /-- linear sections have positive degree -/
  fam_maxIdeal : ∀ u, fam u → maxIdeal.mem u
  /-- spanning (§1.5): `r` members of `𝓛` generate the maximal ideal -/
  spans : ∃ u : Nat → A, (∀ i, i < r → fam (u i)) ∧
    ∀ x, maxIdeal.mem x → (genIdeal K u r).mem x
  /-- §1.5: `𝓛` is irreducible and lengths are upper semicontinuous -/
  family : IrreducibleFamily K fam
  /-- the linear factors of the products `L_i` of (4a) -/
  factors : Nat → Nat → A
  /-- (4a) arrangement: each individual factor gives length (at most) `b₁` -/
  factor_len : ∀ j, j + 2 ≤ m → ∀ i, i ≤ j → colen (princ K (factors j i)) ≤ bmin K fam 1
  /-- (4a) -/
  trace_count : g + (m - 1) ≤
    EffLean.sumBelow (fun j => colen (princ K (prodF K (factors j) (j + 1)))) (m - 1)

attribute [instance] JetModelIrr.instField JetModelIrr.instAlg JetModelIrr.instFin

/-- The jet model of a jet model with an irreducible family (`generic` derived). -/
def JetModelIrr.toJetModel {m r g : Nat} (M : JetModelIrr m r g) : JetModel m r g where
  K := M.K
  A := M.A
  length := M.length
  maxIdeal := M.maxIdeal
  maxIdeal_isIdeal := M.maxIdeal_isIdeal
  maxIdeal_colen := M.maxIdeal_colen
  fam := M.fam
  fam_maxIdeal := M.fam_maxIdeal
  spans := M.spans
  generic := generic_of_irreducible M.family M.fam_nonempty
  factors := M.factors
  factor_len := M.factor_len
  trace_count := M.trace_count

/-- Conversely every jet model gives a jet model with an irreducible family. -/
theorem JetModel.toJetModelIrr {m r g : Nat} (M : JetModel m r g) :
    Nonempty (JetModelIrr m r g) := by
  obtain ⟨F⟩ := irreducible_of_generic M.generic
  obtain ⟨u, hu, _⟩ := M.generic 1
  exact ⟨{
    K := M.K
    A := M.A
    length := M.length
    maxIdeal := M.maxIdeal
    maxIdeal_isIdeal := M.maxIdeal_isIdeal
    maxIdeal_colen := M.maxIdeal_colen
    fam := M.fam
    fam_nonempty := ⟨u 0, hu 0 (Nat.succ_pos 0)⟩
    fam_maxIdeal := M.fam_maxIdeal
    spans := M.spans
    family := F
    factors := M.factors
    factor_len := M.factor_len
    trace_count := M.trace_count }⟩

/-- **Structural terminal data with the trace identity and an irreducible family.** -/
def TerminalJetIrr (m g : Nat) : Prop :=
  ∃ r, Nonempty (AlbaneseTraceModel m r) ∧ Nonempty (JetModelIrr m r g)

theorem terminalJetTrace_of_irr {m g : Nat} (h : TerminalJetIrr m g) : TerminalJetTrace m g := by
  obtain ⟨r, hA, ⟨MJ⟩⟩ := h
  exact ⟨r, hA, ⟨MJ.toJetModel⟩⟩

theorem terminalJetIrr_of_trace {m g : Nat} (h : TerminalJetTrace m g) : TerminalJetIrr m g := by
  obtain ⟨r, hA, ⟨MJ⟩⟩ := h
  exact ⟨r, hA, MJ.toJetModelIrr⟩

/-- **`EffLean.JetData` from the structural terminal data with an irreducible family.** -/
theorem jetData_of_terminal_irr {m g : Nat} (h : TerminalJetIrr m g) : EffLean.JetData m g :=
  jetData_of_terminal_trace (terminalJetTrace_of_irr h)

end TermLin
