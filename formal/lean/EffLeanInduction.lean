import EffLeanJet

/-!
# Effective route, the induction of effective §2.2 over explicit local reductions

`overnight/effective/proof.md` §2.2 bounds both growth degrees `d_A, d_B` of every acyclic
orthogonal quiver pair `(a,b)` with `c = a∘b > 0` by `D(c)`, by a minimal counterexample in
the lexicographic order of `(c, #Q₀, |a|+|b|)`. The quiver geometry is not formalized here.
Instead `PairData` records, for an arbitrary type `X` of objects, the numbers the induction
uses, and `Reduction` lists the local cases of §2.2 with exactly the numerical conclusions
that the paper draws in each case. `degree_bound_of_reductions` proves the induction:

  if every object with `c ≥ 1` admits one of these reductions, and `Irr m g → g ≤ Q m`,
  then `d_A, d_B ≤ D(c)` for **every** admissible `D` (`EffLeanArith.Admissible`).

`effective_degree_bound` instantiates `Irr := JetData`, `Q := Qbound` (proved bound, effective
§1.5 with the rounding note) and `D := degreeBound Qbound` (values 0, 1, 2, 4, 61, 6831).

Correspondence with the paper (letters refer to `review-h3/proof-r1.md`/`proof-r2.md`):

| constructor | §2.2 case | numerical conclusion used |
|---|---|---|
| `fulton` | `c = 1`, generalized Fulton | `d_A = d_B = 0` |
| `shrink` | restriction to sincere support; single active factor with `n = 1`; input 1 (unstable divisor, R1 A.2/C.2/E.2) | same `c`, smaller `(#Q₀, |a|+|b|)`, degrees do not decrease |
| `decompose` | proper stable decomposition (Derksen–Weyman 2.23, 3.16–3.20), of `a` or of `b` | `c = Π h_i`, degrees add over factors |
| `isotropic` | isotropic stable side | degrees `1, c-1` |
| `divisibleB/A` | `b = t·b₀` (resp. `a = t·a₀`) | `c ≥ 1 + t(c₀-1)`, `c₀ ≥ 2`, one degree unchanged, other `1 + t²(d₀-1)` |
| `split` | reducible determinant, input 2 (R1 H.2) | `c₁+c₂-1 ≤ c`, `c_i ≥ 2`, `d ≤ d₁+d₂`, on each axis |
| `terminal` | irreducible determinant, input 3 (R1 F.2–F.4, G.2–G.4) | `d_A ≤ c-1+g_A`, `d_B ≤ c-1+g_B`, `Irr (c-1) (g_A+g_B)` |
-/

namespace EffLean

/-- The numbers attached to an acyclic orthogonal quiver pair `(a,b)` (R1 C.1). -/
structure PairData (X : Type) where
  /-- `c = a ∘ b`, the dimension of the semi-invariants of weight `σ_b` on dimension `a`. -/
  base : X → Nat
  /-- `d_A`, the growth degree of `t ↦ a ∘ (t b)`. -/
  degA : X → Nat
  /-- `d_B`, the growth degree of `s ↦ (s a) ∘ b`. -/
  degB : X → Nat
  /-- the number of vertices `#Q₀`. -/
  vertices : X → Nat
  /-- the coordinate sum `|a| + |b|`. -/
  size : X → Nat

variable {X : Type}

/-- `y` precedes `x` in the lexicographic order of `(c, #Q₀, |a|+|b|)`. -/
def PairData.Below (I : PairData X) (y x : X) : Prop :=
  I.base y < I.base x ∨ (I.base y = I.base x ∧
    (I.vertices y < I.vertices x ∨ (I.vertices y = I.vertices x ∧ I.size y < I.size x)))

/-- A summand of a stable decomposition of `x`, recorded as `(h_i, e_A, e_B)`: its factor of
    the base count and its contributions to the two degrees.
    * `inert`: a factor with `h_i = 1` contributes nothing (Fulton);
    * `pair y`: a factor of multiplicity one, the pair `y = (a_i, b)` (or `(a, b_i)`), which
      precedes `x`;
    * `repeatedA k n`, `repeatedB k n`: an active isotropic factor (`c_i = k ≥ 2`) repeated
      `n` times, `h_i = C(k+n-1, n)`, contributing `n` and `k-1` (decomposition of `a`,
      resp. of `b`). -/
inductive Factor (I : PairData X) (x : X) : Nat → Nat → Nat → Prop
  | inert : Factor I x 1 0 0
  | pair (y : X) : 1 ≤ I.base y → I.Below y x → Factor I x (I.base y) (I.degA y) (I.degB y)
  | repeatedA (k n : Nat) : 2 ≤ k → 1 ≤ n → Factor I x (multichoose k n) n (k - 1)
  | repeatedB (k n : Nat) : 2 ≤ k → 1 ≤ n → Factor I x (multichoose k n) (k - 1) n

/-- The local cases of effective §2.2 at an object `x`, with the numerical conclusions drawn
    there. `Irr m g` is the irregularity certificate of the terminal case (for example
    `JetData m g`). -/
inductive Reduction (I : PairData X) (Irr : Nat → Nat → Prop) (x : X) : Prop
  | fulton : I.base x = 1 → I.degA x = 0 → I.degB x = 0 → Reduction I Irr x
  | shrink (y : X) : I.base y = I.base x → I.Below y x →
      I.degA x ≤ I.degA y → I.degB x ≤ I.degB y → Reduction I Irr x
  | decompose (fs : List (Nat × Nat × Nat)) :
      (∀ f ∈ fs, Factor I x f.1 f.2.1 f.2.2) →
      I.base x = prodL (fs.map fun f => f.1) →
      I.degA x ≤ sumL (fs.map fun f => f.2.1) →
      I.degB x ≤ sumL (fs.map fun f => f.2.2) → Reduction I Irr x
  | isotropic : 2 ≤ I.base x → I.degA x ≤ I.base x - 1 → I.degB x ≤ I.base x - 1 →
      Reduction I Irr x
  | divisibleB (y : X) (t : Nat) : 2 ≤ t → 2 ≤ I.base y → 1 + t * (I.base y - 1) ≤ I.base x →
      I.degA x = I.degA y → I.degB x + t * t = t * t * I.degB y + 1 → Reduction I Irr x
  | divisibleA (y : X) (t : Nat) : 2 ≤ t → 2 ≤ I.base y → 1 + t * (I.base y - 1) ≤ I.base x →
      I.degB x = I.degB y → I.degA x + t * t = t * t * I.degA y + 1 → Reduction I Irr x
  | split (y₁ y₂ z₁ z₂ : X) :
      2 ≤ I.base y₁ → 2 ≤ I.base y₂ → I.base y₁ + I.base y₂ ≤ I.base x + 1 →
      I.degA x ≤ I.degA y₁ + I.degA y₂ →
      2 ≤ I.base z₁ → 2 ≤ I.base z₂ → I.base z₁ + I.base z₂ ≤ I.base x + 1 →
      I.degB x ≤ I.degB z₁ + I.degB z₂ → Reduction I Irr x
  | terminal (gA gB : Nat) : 2 ≤ I.base x →
      I.degA x ≤ I.base x - 1 + gA → I.degB x ≤ I.base x - 1 + gB →
      Irr (I.base x - 1) (gA + gB) → Reduction I Irr x

/-! ## Induction principle for the lexicographic order -/

theorem strong_nat {p : Nat → Prop} (h : ∀ n, (∀ m, m < n → p m) → p n) : ∀ n, p n := by
  intro n
  have key : ∀ k, ∀ m, m < k → p m := by
    intro k
    induction k with
    | zero => intro m hm; omega
    | succ k ih => intro m hm; exact h m (fun j hj => ih j (by omega))
  exact key (n + 1) n (by omega)

/-- Well-founded induction along `PairData.Below`. -/
theorem below_induction (I : PairData X) (motive : X → Prop)
    (h : ∀ x, (∀ y, I.Below y x → motive y) → motive x) : ∀ x, motive x := by
  have key : ∀ c v s : Nat, ∀ x, I.base x = c → I.vertices x = v → I.size x = s → motive x := by
    refine strong_nat (p := fun c => ∀ v s : Nat, ∀ x, I.base x = c → I.vertices x = v →
      I.size x = s → motive x) ?_
    intro c ihc
    refine strong_nat (p := fun v => ∀ s : Nat, ∀ x, I.base x = c → I.vertices x = v →
      I.size x = s → motive x) ?_
    intro v ihv
    refine strong_nat (p := fun s => ∀ x, I.base x = c → I.vertices x = v →
      I.size x = s → motive x) ?_
    intro s ihs x hc hv hs
    apply h x
    intro y hy
    rcases hy with hlt | ⟨heq, hlt | ⟨heqv, hlts⟩⟩
    · exact ihc (I.base y) (by omega) (I.vertices y) (I.size y) y rfl rfl rfl
    · exact ihv (I.vertices y) (by omega) (I.size y) y (by omega) rfl rfl
    · exact ihs (I.size y) (by omega) y (by omega) (by omega) rfl
  exact fun x => key _ _ _ x rfl rfl rfl

/-! ## The inductive step -/

section Step

variable (I : PairData X) (Irr : Nat → Nat → Prop) (Q D : Nat → Nat)

/-- Both degrees of `x` are at most `D(c)`. -/
abbrev Bounded (x : X) : Prop := I.degA x ≤ D (I.base x) ∧ I.degB x ≤ D (I.base x)

theorem sumL_map_le {α : Type} (g g' : α → Nat) :
    ∀ l : List α, (∀ a ∈ l, g a ≤ g' a) → sumL (l.map g) ≤ sumL (l.map g')
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    simp only [List.map, sumL]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (sumL_map_le g g' l (fun b hb => h b (List.mem_cons_of_mem _ hb)))

variable {I Irr Q D}

theorem factor_bound (adm : Admissible Q D) {x : X}
    (ih : ∀ y, 1 ≤ I.base y → I.Below y x → Bounded I D y) :
    ∀ {h eA eB : Nat}, Factor I x h eA eB → 1 ≤ h ∧ eA ≤ D h ∧ eB ≤ D h
  | _, _, _, .inert => ⟨Nat.le_refl _, Nat.zero_le _, Nat.zero_le _⟩
  | _, _, _, .pair y hy hb => by
    obtain ⟨h1, h2⟩ := ih y hy hb
    exact ⟨hy, h1, h2⟩
  | _, _, _, .repeatedA k n hk hn => by
    have h1 := succ_le_multichoose (n := n) hk
    have h2 := le_multichoose (k := k) (n := n) (by omega) hn
    have h3 := adm.pred_le (multichoose k n) (by omega)
    exact ⟨by omega, by omega, by omega⟩
  | _, _, _, .repeatedB k n hk hn => by
    have h1 := succ_le_multichoose (n := n) hk
    have h2 := le_multichoose (k := k) (n := n) (by omega) hn
    have h3 := adm.pred_le (multichoose k n) (by omega)
    exact ⟨by omega, by omega, by omega⟩

/-- The divisible case: `d + t² = t²·d₀ + 1`, `c ≥ 1 + t(c₀ - 1)`, `d₀ ≤ D(c₀)`. -/
theorem divisible_bound (adm : Admissible Q D) {c c0 d d0 t : Nat} (ht : 2 ≤ t) (hc0 : 2 ≤ c0)
    (hc : 1 + t * (c0 - 1) ≤ c) (hd : d + t * t = t * t * d0 + 1) (hd0 : d0 ≤ D c0) :
    d ≤ D c := by
  have hmul : t * (c0 - 1) ≤ c - 1 := by omega
  have hq : c0 - 1 ≤ (c - 1) / t := (Nat.le_div_iff_mul_le (by omega)).mpr
    (by rw [Nat.mul_comm]; exact hmul)
  have hmono : D c0 ≤ D (1 + (c - 1) / t) := adm.mono _ _ (by omega)
  have htc : t + 1 ≤ c := by
    have : t * 1 ≤ t * (c0 - 1) := Nat.mul_le_mul_left t (by omega)
    omega
  have hdiv := adm.divisible c t ht htc
  have htt : 4 ≤ t * t := Nat.mul_le_mul ht ht
  have hd0pos : 1 ≤ d0 := by
    cases d0 with
    | zero => rw [Nat.mul_zero] at hd; omega
    | succ d0 => omega
  have hK : d0 ≤ D (1 + (c - 1) / t) := Nat.le_trans hd0 hmono
  have h1 : t * t * d0 ≤ t * t * D (1 + (c - 1) / t) := Nat.mul_le_mul_left _ hK
  have h2 : t * t * 1 ≤ t * t * D (1 + (c - 1) / t) := Nat.mul_le_mul_left _ (by omega)
  have e : t * t * (D (1 + (c - 1) / t) - 1) = t * t * D (1 + (c - 1) / t) - t * t :=
    Nat.mul_sub_one _ _
  rw [e] at hdiv
  rw [Nat.mul_one] at h2
  omega

theorem step (adm : Admissible Q D) (irr : ∀ m g, Irr m g → g ≤ Q m) (x : X)
    (hx : 1 ≤ I.base x) (red : Reduction I Irr x)
    (ih : ∀ y, 1 ≤ I.base y → I.Below y x → Bounded I D y) : Bounded I D x := by
  cases red with
  | fulton h1 hA hB => exact ⟨by rw [hA]; exact Nat.zero_le _, by rw [hB]; exact Nat.zero_le _⟩
  | shrink y hb hbelow hA hB =>
    obtain ⟨hy1, hy2⟩ := ih y (by omega) hbelow
    rw [hb] at hy1 hy2
    exact ⟨Nat.le_trans hA hy1, Nat.le_trans hB hy2⟩
  | decompose fs hf hprod hA hB =>
    have fb : ∀ f ∈ fs, 1 ≤ f.1 ∧ f.2.1 ≤ D f.1 ∧ f.2.2 ≤ D f.1 :=
      fun f hmem => factor_bound adm ih (hf f hmem)
    have hpos : ∀ h ∈ fs.map (fun f => f.1), 1 ≤ h := by
      intro h hh
      obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hh
      exact (fb f hfm).1
    have hsum := adm.sum_le_prod (fs.map fun f => f.1) hpos
    rw [List.map_map, ← hprod] at hsum
    have sA := sumL_map_le (fun f : Nat × Nat × Nat => f.2.1) (D ∘ fun f => f.1) fs
      (fun f hmem => (fb f hmem).2.1)
    have sB := sumL_map_le (fun f : Nat × Nat × Nat => f.2.2) (D ∘ fun f => f.1) fs
      (fun f hmem => (fb f hmem).2.2)
    exact ⟨Nat.le_trans hA (Nat.le_trans sA hsum), Nat.le_trans hB (Nat.le_trans sB hsum)⟩
  | isotropic h2 hA hB =>
    have := adm.pred_le (I.base x) h2
    exact ⟨Nat.le_trans hA this, Nat.le_trans hB this⟩
  | divisibleB y t ht hy hc hA hB =>
    have hlt : I.base y < I.base x := by
      have : 2 * (I.base y - 1) ≤ t * (I.base y - 1) := Nat.mul_le_mul_right _ ht
      omega
    obtain ⟨ihA, ihB⟩ := ih y (by omega) (Or.inl hlt)
    refine ⟨?_, ?_⟩
    · rw [hA]; exact Nat.le_trans ihA (adm.mono _ _ (Nat.le_of_lt hlt))
    · exact divisible_bound adm ht hy hc hB ihB
  | divisibleA y t ht hy hc hB hA =>
    have hlt : I.base y < I.base x := by
      have : 2 * (I.base y - 1) ≤ t * (I.base y - 1) := Nat.mul_le_mul_right _ ht
      omega
    obtain ⟨ihA, ihB⟩ := ih y (by omega) (Or.inl hlt)
    refine ⟨?_, ?_⟩
    · exact divisible_bound adm ht hy hc hA ihA
    · rw [hB]; exact Nat.le_trans ihB (adm.mono _ _ (Nat.le_of_lt hlt))
  | split y₁ y₂ z₁ z₂ hy₁ hy₂ hy hA hz₁ hz₂ hz hB =>
    obtain ⟨i1, -⟩ := ih y₁ (by omega) (Or.inl (by omega))
    obtain ⟨i2, -⟩ := ih y₂ (by omega) (Or.inl (by omega))
    obtain ⟨-, j1⟩ := ih z₁ (by omega) (Or.inl (by omega))
    obtain ⟨-, j2⟩ := ih z₂ (by omega) (Or.inl (by omega))
    have sy := adm.split _ _ hy₁ hy₂
    have sz := adm.split _ _ hz₁ hz₂
    have my := adm.mono (I.base y₁ + I.base y₂ - 1) (I.base x) (by omega)
    have mz := adm.mono (I.base z₁ + I.base z₂ - 1) (I.base x) (by omega)
    exact ⟨by omega, by omega⟩
  | terminal gA gB h2 hA hB hirr =>
    have hg := irr _ _ hirr
    have ht := adm.terminal (I.base x) h2
    exact ⟨by omega, by omega⟩

end Step

/-- **The induction of effective §2.2.** If every object with `c ≥ 1` admits one of the local
    reductions, terminal irregularities are bounded by `Q`, and `D` is admissible for `Q`, then
    both degrees of every object are at most `D(c)`. No bound on ranks, dimensions or the quiver
    enters. -/
theorem degree_bound_of_reductions (I : PairData X) (Irr : Nat → Nat → Prop) (Q D : Nat → Nat)
    (adm : Admissible Q D) (irr : ∀ m g, Irr m g → g ≤ Q m)
    (reduce : ∀ x, 1 ≤ I.base x → Reduction I Irr x) :
    ∀ x, 1 ≤ I.base x → I.degA x ≤ D (I.base x) ∧ I.degB x ≤ D (I.base x) := by
  apply below_induction I (fun x => 1 ≤ I.base x → Bounded I D x)
  intro x ih hx
  exact step adm irr x hx (reduce x hx) (fun y hy hb => ih y hb hy)

/-- **Effective instance.** With the jet-length certificates of §1.5 in the terminal case, both
    degrees are at most `degreeBound Qbound c` (values 0, 1, 2, 4, 61, 6831 for c = 1, …, 6). -/
theorem effective_degree_bound (I : PairData X)
    (reduce : ∀ x, 1 ≤ I.base x → Reduction I JetData x) :
    ∀ x, 1 ≤ I.base x →
      I.degA x ≤ degreeBound Qbound (I.base x) ∧ I.degB x ≤ degreeBound Qbound (I.base x) :=
  degree_bound_of_reductions I JetData Qbound (degreeBound Qbound)
    (degreeBound_admissible Qbound) (fun _ _ h => irregularity_bound h) reduce

/-- The same with the coarser bound (1a) (effective (5a): 0, 1, 2, 4, 67, 7031). -/
theorem effective_degree_bound_1a (I : PairData X)
    (reduce : ∀ x, 1 ≤ I.base x → Reduction I JetData x) :
    ∀ x, 1 ≤ I.base x →
      I.degA x ≤ degreeBound Q1a (I.base x) ∧ I.degB x ≤ degreeBound Q1a (I.base x) :=
  degree_bound_of_reductions I JetData Q1a (degreeBound Q1a)
    (degreeBound_admissible Q1a) (fun _ _ h => irregularity_bound_1a h) reduce

end EffLean
