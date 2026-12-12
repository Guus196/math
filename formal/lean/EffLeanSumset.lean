import PolyNewton

/-!
# Effective route: the product-span inequalities for actual LR coefficients

Two inferences of effective §2.2 rest on the estimate "product spaces of dimensions `u, v` in
a polynomial domain span at least `u + v - 1` dimensions" (ordering bases by leading
monomials and following a monotone path through their pairs):

* divisibility: `b = t b₀` gives `c ≥ 1 + t (c₀ - 1)`, hence `t ≤ c - 1` and
  `c₀ ≤ 1 + ⌊(c-1)/t⌋`;
* factor case (R1 H.2): `c₁ + c₂ - 1 ≤ c`.

On the quiver side these concern semi-invariants and stay inputs of `EffLean.Reduction`.
For ordinary LR coefficients, however, the same estimate holds **unconditionally** by the
identical argument applied to integral hives, and this module proves it for the actual
`EhrhartCells.signedStretch` in every rank:

* `fiber_sumset`: if the rims satisfy `s·m₁ + t·m₂ = u·m` off the interior, then
  `|P(m₁,s)| + |P(m₂,t)| ≤ |P(m,u)| + 1` for nonempty fibres (sum of hives, lexicographic order
  along `hiveSites n`, monotone path `a_min + B ∪ (A ∖ a_min) + b_max`);
* `stretch_superadditive`: `f(s) + f(t) ≤ f(s+t) + 1` for `f(t) = c^{tν}_{tλ,tμ}`, `f(s), f(t) ≥ 1`;
* `stretch_linear_lower`: `1 + t (c - 1) ≤ f(t)` for `c = f(1) ≥ 1`, `t ≥ 1`, and
  `stretch_step_lower`: `f(t+1) ≥ f(t) + c - 1`;
* `stretch_divisibility`: for `c₀ = f(1) ≥ 2` and `t ≥ 1`: `t + 1 ≤ f(t)` and
  `c₀ ≤ 1 + ⌊(f(t) - 1)/t⌋`, the exact inequalities of the divisibility case at the LR level;
* `stretch_split`: if the rims of `b₁, b₂, b` add, `f_{b₁}(t) + f_{b₂}(t) ≤ f_b(t) + 1`.
-/

namespace EffLean

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays

/-! ## 1. Lists -/

theorem nodup_map_of_inj {α β : Type} (f : α → β) (inj : ∀ a a', f a = f a' → a = a') :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj f inj l rest⟩
    intro hm
    obtain ⟨a', ha', e⟩ := List.mem_map.mp hm
    exact fresh (inj a' a e ▸ ha')

theorem nodup_append_of {α : Type} {l₁ l₂ : List α} (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (h : ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b) : (l₁ ++ l₂).Nodup :=
  List.pairwise_append.mpr ⟨h1, h2, h⟩

theorem nodup_append_parts {α : Type} {l₁ l₂ : List α} (h : (l₁ ++ l₂).Nodup) :
    l₁.Nodup ∧ l₂.Nodup ∧ ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b :=
  List.pairwise_append.mp h

/-- Removing one occurrence from a nodup list. -/
theorem nodup_remove {α : Type} {l₁ l₂ : List α} {a : α} (h : (l₁ ++ a :: l₂).Nodup) :
    (l₁ ++ l₂).Nodup ∧ a ∉ l₁ ++ l₂ := by
  obtain ⟨h1, h2, cross⟩ := nodup_append_parts h
  obtain ⟨fresh, rest⟩ := List.nodup_cons.mp h2
  refine ⟨nodup_append_of h1 rest (fun x hx y hy => cross x hx y (List.mem_cons_of_mem _ hy)), ?_⟩
  intro hm
  rcases List.mem_append.mp hm with hm | hm
  · exact cross a hm a (List.mem_cons_self ..) rfl
  · exact fresh hm

/-- A nodup list inside a list is not longer. -/
theorem nodup_length_le {α : Type} :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, nd, sub => by
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (sub x (List.mem_cons_self ..))
    have inner : ∀ y ∈ xs, y ∈ s ++ t := by
      intro y hy
      have h := sub y (List.mem_cons_of_mem _ hy)
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append.mpr (Or.inl h)
      · rcases List.mem_cons.mp h with e | h
        · subst e; exact absurd hy fresh
        · exact List.mem_append.mpr (Or.inr h)
    have ih := nodup_length_le rest inner
    simp only [List.length_append, List.length_cons] at ih ⊢
    omega

/-- A least element of a nonempty list for a strict total order. -/
theorem exists_min_of_total {α : Type} (lt : α → α → Prop)
    (total : ∀ x y, x = y ∨ lt x y ∨ lt y x) (trans : ∀ x y z, lt x y → lt y z → lt x z) :
    ∀ l : List α, l ≠ [] → ∃ a ∈ l, ∀ x ∈ l, x ≠ a → lt a x
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_singleton_self a,
      fun x hx hne => absurd (List.mem_singleton.mp hx) hne⟩
  | a :: b :: l, _ => by
    obtain ⟨m, hm, least⟩ := exists_min_of_total lt total trans (b :: l) (List.cons_ne_nil b l)
    rcases total a m with e | h | h
    · subst e
      refine ⟨a, List.mem_cons_self .., fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with e | hx
      · exact absurd e hne
      · exact least x hx hne
    · refine ⟨a, List.mem_cons_self .., fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with e | hx
      · exact absurd e hne
      · by_cases xm : x = m
        · rw [xm]; exact h
        · exact trans _ _ _ h (least x hx xm)
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with e | hx
      · rw [e]; exact h
      · exact least x hx hne

/-- **The monotone-path count** `|A| + |B| ≤ |C| + 1` for a sum map strictly monotone in
    each argument, abstractly. -/
theorem sumset_count {α β γ : Type} (ltA : α → α → Prop) (ltB : β → β → Prop)
    (ltC : γ → γ → Prop)
    (totA : ∀ x y, x = y ∨ ltA x y ∨ ltA y x) (trA : ∀ x y z, ltA x y → ltA y z → ltA x z)
    (totB : ∀ x y, x = y ∨ ltB x y ∨ ltB y x) (trB : ∀ x y z, ltB x y → ltB y z → ltB x z)
    (irrC : ∀ x, ¬ ltC x x) (trC : ∀ x y z, ltC x y → ltC y z → ltC x z)
    (add : α → β → γ)
    (monoA : ∀ a a' b, ltA a a' → ltC (add a b) (add a' b))
    (monoB : ∀ a b b', ltB b b' → ltC (add a b) (add a b'))
    (A : List α) (B : List β) (C : List γ) (ndA : A.Nodup) (ndB : B.Nodup)
    (allC : ∀ z, z ∈ C) (hA : A ≠ []) (hB : B ≠ []) :
    A.length + B.length ≤ C.length + 1 := by
  obtain ⟨a₀, ha₀, least⟩ := exists_min_of_total ltA totA trA A hA
  obtain ⟨b₁, hb₁, most⟩ := exists_min_of_total (fun x y => ltB y x)
    (fun x y => (totB x y).elim Or.inl
      (fun h => h.elim (fun h => Or.inr (Or.inr h)) (fun h => Or.inr (Or.inl h))))
    (fun x y z h1 h2 => trB z y x h2 h1) B hB
  obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem ha₀
  obtain ⟨ndA', fresh⟩ := nodup_remove ndA
  have injB : ∀ b b', add a₀ b = add a₀ b' → b = b' := by
    intro b b' e
    rcases totB b b' with h | h | h
    · exact h
    · have := monoB a₀ b b' h; rw [e] at this; exact absurd this (irrC _)
    · have := monoB a₀ b' b h; rw [e] at this; exact absurd this (irrC _)
  have injA : ∀ a a', add a b₁ = add a' b₁ → a = a' := by
    intro a a' e
    rcases totA a a' with h | h | h
    · exact h
    · have := monoA a a' b₁ h; rw [e] at this; exact absurd this (irrC _)
    · have := monoA a' a b₁ h; rw [e] at this; exact absurd this (irrC _)
  have ndS : (B.map (add a₀) ++ (A₁ ++ A₂).map (fun a => add a b₁)).Nodup := by
    refine nodup_append_of (nodup_map_of_inj _ injB B ndB)
      (nodup_map_of_inj _ injA _ ndA') ?_
    intro z hz w hw e
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
    have ne : a ≠ a₀ := fun h => fresh (h ▸ ha)
    have haA : a ∈ A₁ ++ a₀ :: A₂ := by
      rcases List.mem_append.mp ha with h | h
      · exact List.mem_append.mpr (Or.inl h)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h))
    have step := monoA a₀ a b₁ (least a haA ne)
    by_cases eb : b = b₁
    · subst eb; rw [e] at step; exact irrC _ step
    · have first := monoB a₀ b b₁ (most b hb eb)
      have := trC _ _ _ first step
      rw [e] at this
      exact irrC _ this
  have bound := nodup_length_le ndS (fun z _ => allC z)
  simp only [List.length_append, List.length_map, List.length_cons] at bound ⊢
  omega

/-! ## 2. Hives -/

/-- Lexicographic strict order of two heights along a list of points. -/
def lexLt : List Pt → Height → Height → Prop
  | [], _, _ => False
  | p :: ps, x, y => x p < y p ∨ (x p = y p ∧ lexLt ps x y)

theorem lexLt_cons {p : Pt} {ps : List Pt} {x y : Height} :
    lexLt (p :: ps) x y ↔ x p < y p ∨ (x p = y p ∧ lexLt ps x y) := Iff.rfl

theorem lexLt_irrefl (ps : List Pt) : ∀ x : Height, ¬ lexLt ps x x := by
  induction ps with
  | nil => intro x h; exact (show False from h)
  | cons p ps ih =>
    intro x h
    rcases lexLt_cons.mp h with h | ⟨_, h⟩
    · exact Int.lt_irrefl _ h
    · exact ih x h

theorem lexLt_trans (ps : List Pt) :
    ∀ x y z : Height, lexLt ps x y → lexLt ps y z → lexLt ps x z := by
  induction ps with
  | nil => intro x y z h _; exact (show False from h).elim
  | cons p ps ih =>
    intro x y z h1 h2
    rcases lexLt_cons.mp h1 with a | ⟨a, a'⟩ <;> rcases lexLt_cons.mp h2 with b | ⟨b, b'⟩
    · exact lexLt_cons.mpr (Or.inl (Int.lt_trans a b))
    · exact lexLt_cons.mpr (Or.inl (by omega))
    · exact lexLt_cons.mpr (Or.inl (by omega))
    · exact lexLt_cons.mpr (Or.inr ⟨a.trans b, ih x y z a' b'⟩)

theorem lexLt_add_right (ps : List Pt) (z : Height) :
    ∀ x y : Height, lexLt ps x y → lexLt ps (fun q => x q + z q) (fun q => y q + z q) := by
  induction ps with
  | nil => intro x y h; exact (show False from h).elim
  | cons p ps ih =>
    intro x y h
    rcases lexLt_cons.mp h with a | ⟨a, a'⟩
    · exact lexLt_cons.mpr (Or.inl (by show x p + z p < y p + z p; omega))
    · exact lexLt_cons.mpr (Or.inr ⟨by show x p + z p = y p + z p; omega, ih x y a'⟩)

theorem lexLt_add_left (ps : List Pt) (z : Height) :
    ∀ x y : Height, lexLt ps x y → lexLt ps (fun q => z q + x q) (fun q => z q + y q) := by
  induction ps with
  | nil => intro x y h; exact (show False from h).elim
  | cons p ps ih =>
    intro x y h
    rcases lexLt_cons.mp h with a | ⟨a, a'⟩
    · exact lexLt_cons.mpr (Or.inl (by show z p + x p < z p + y p; omega))
    · exact lexLt_cons.mpr (Or.inr ⟨by show z p + x p = z p + y p; omega, ih x y a'⟩)

theorem lexLt_total (ps : List Pt) :
    ∀ x y : Height, (∀ p ∈ ps, x p = y p) ∨ lexLt ps x y ∨ lexLt ps y x := by
  induction ps with
  | nil => intro x y; exact Or.inl (fun _ h => nomatch h)
  | cons p ps ih =>
    intro x y
    rcases Int.lt_trichotomy (x p) (y p) with lt | eq | gt
    · exact Or.inr (Or.inl (lexLt_cons.mpr (Or.inl lt)))
    · rcases ih x y with h | h | h
      · refine Or.inl (fun q hq => ?_)
        rcases List.mem_cons.mp hq with e | hq
        · rw [e]; exact eq
        · exact h q hq
      · exact Or.inr (Or.inl (lexLt_cons.mpr (Or.inr ⟨eq, h⟩)))
      · exact Or.inr (Or.inr (lexLt_cons.mpr (Or.inr ⟨eq.symm, h⟩)))
    · exact Or.inr (Or.inr (lexLt_cons.mpr (Or.inl gt)))

theorem interior_mem_sites {n : Nat} {p : Pt} (hp : Interior n p) : p ∈ hiveSites n := by
  apply mem_hiveSites
  obtain ⟨h1, h2, h3⟩ := hp
  exact ⟨by omega, by omega, by omega⟩

/-- Two integral hives with the same rim agree as soon as they agree on `hiveSites n`. -/
theorem hiveFiber_ext {n : Nat} {m : Height} {t : Nat} {x y : Fiber n m t}
    (h : ∀ p ∈ hiveSites n, x.val p = y.val p) : x = y := by
  apply Subtype.ext
  funext p
  by_cases hp : Interior n p
  · exact h p (interior_mem_sites hp)
  · rw [x.property.2 p hp, y.property.2 p hp]

/-- The lexicographic order on a fibre. -/
def fiberLt {n : Nat} {m : Height} {t : Nat} (x y : Fiber n m t) : Prop :=
  lexLt (hiveSites n) x.val y.val

theorem fiberLt_total {n : Nat} {m : Height} {t : Nat} (x y : Fiber n m t) :
    x = y ∨ fiberLt x y ∨ fiberLt y x := by
  rcases lexLt_total (hiveSites n) x.val y.val with h | h | h
  · exact Or.inl (hiveFiber_ext h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem rh_sum (f g : Height) (e : Segment) : rh (fun p => f p + g p) e = rh f e + rh g e := by
  simp only [rh, slack]
  omega

/-- The sum of two integral hives whose rims add. -/
def addFib {n : Nat} {m₁ m₂ m : Height} {s t u : Nat}
    (rim : ∀ p, ¬ Interior n p → scaled s m₁ p + scaled t m₂ p = scaled u m p)
    (x : Fiber n m₁ s) (y : Fiber n m₂ t) : Fiber n m u :=
  ⟨fun p => x.val p + y.val p,
    fun e dom => by
      have h1 := x.property.1 e dom
      have h2 := y.property.1 e dom
      rw [rh_sum]
      omega,
    fun p hp => by
      show x.val p + y.val p = scaled u m p
      rw [x.property.2 p hp, y.property.2 p hp]
      exact rim p hp⟩

/-- **Hive sumset inequality.** If the rims satisfy `s·m₁ + t·m₂ = u·m` off the interior,
    then for nonempty fibres `|P(m₁,s)| + |P(m₂,t)| ≤ |P(m,u)| + 1`. -/
theorem fiber_sumset {n : Nat} {m₁ m₂ m : Height} {s t u : Nat}
    (rim : ∀ p, ¬ Interior n p → scaled s m₁ p + scaled t m₂ p = scaled u m p)
    (A : List (Fiber n m₁ s)) (B : List (Fiber n m₂ t)) (C : List (Fiber n m u))
    (ndA : A.Nodup) (ndB : B.Nodup) (allC : ∀ z, z ∈ C) (hA : A ≠ []) (hB : B ≠ []) :
    A.length + B.length ≤ C.length + 1 :=
  sumset_count (α := Fiber n m₁ s) (β := Fiber n m₂ t) (γ := Fiber n m u)
    fiberLt fiberLt fiberLt fiberLt_total
    (fun x y z => lexLt_trans _ x.val y.val z.val) fiberLt_total
    (fun x y z => lexLt_trans _ x.val y.val z.val)
    (fun x => lexLt_irrefl _ x.val) (fun x y z => lexLt_trans _ x.val y.val z.val)
    (addFib rim)
    (fun a a' b h => lexLt_add_right _ b.val a.val a'.val h)
    (fun a b b' h => lexLt_add_left _ a.val b.val b'.val h)
    A B C ndA ndB allC hA hB

/-! ## 3. LR consequences (unconditional, all ranks) -/

theorem ne_nil_of_length_pos {α : Type} {l : List α} {k : Nat} (e : l.length = k) (h : 1 ≤ k) :
    l ≠ [] := by
  intro hl
  rw [hl, List.length_nil] at e
  omega

/-- **Superadditivity up to one**: `f(s) + f(t) ≤ f(s+t) + 1` for `f(t) = c^{tν}_{tλ,tμ}`. -/
theorem stretch_superadditive {n : Nat} (b : PartitionBoundary n) (s t : Nat)
    (hs : 1 ≤ signedStretch b s) (ht : 1 ≤ signedStretch b t) :
    signedStretch b s + signedStretch b t ≤ signedStretch b (s + t) + 1 := by
  have model := littlewood_richardson_hives (boundaryHeight_rim b)
  obtain ⟨A, ndA, -, lenA⟩ := model.hiveCount s
  obtain ⟨B, ndB, -, lenB⟩ := model.hiveCount t
  obtain ⟨C, -, allC, lenC⟩ := model.hiveCount (s + t)
  have eA : A.length = signedStretch b s := lenA
  have eB : B.length = signedStretch b t := lenB
  have eC : C.length = signedStretch b (s + t) := lenC
  have rim : ∀ p, ¬ Interior n p →
      scaled s (boundaryHeight b) p + scaled t (boundaryHeight b) p =
        scaled (s + t) (boundaryHeight b) p := by
    intro p _
    show (s : Int) * boundaryHeight b p + (t : Int) * boundaryHeight b p =
      ((s + t : Nat) : Int) * boundaryHeight b p
    rw [Int.natCast_add, Int.add_mul]
  have key := fiber_sumset rim A B C ndA ndB allC (ne_nil_of_length_pos eA hs)
    (ne_nil_of_length_pos eB ht)
  rw [eA, eB, eC] at key
  exact key

/-- **Linear lower bound**: `1 + t (c - 1) ≤ c^{tν}_{tλ,tμ}` for `c = c^ν_{λμ} ≥ 1`, `t ≥ 1`. -/
theorem stretch_linear_lower {n : Nat} (b : PartitionBoundary n) (h : 1 ≤ signedStretch b 1) :
    ∀ t, 1 ≤ t → 1 + t * (signedStretch b 1 - 1) ≤ signedStretch b t := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases t0 : t = 0
    · subst t0
      show 1 + 1 * (signedStretch b 1 - 1) ≤ signedStretch b 1
      omega
    · have ih' := ih (by omega)
      have sup := stretch_superadditive b t 1 (by omega) h
      have e := Nat.add_mul t 1 (signedStretch b 1 - 1)
      omega

/-- Increments: `f(t+1) ≥ f(t) + c - 1` for `t ≥ 1`; strictly increasing when `c ≥ 2`. -/
theorem stretch_step_lower {n : Nat} (b : PartitionBoundary n) (h : 1 ≤ signedStretch b 1)
    (t : Nat) (ht : 1 ≤ t) :
    signedStretch b t + (signedStretch b 1 - 1) ≤ signedStretch b (t + 1) := by
  have low := stretch_linear_lower b h t ht
  have sup := stretch_superadditive b t 1 (by omega) h
  omega

/-- **The divisibility inequalities of effective §2.2, for LR coefficients.** If
    `c₀ = c^ν_{λμ} ≥ 2` and `t ≥ 1`, then `c = c^{tν}_{tλ,tμ}` satisfies `t + 1 ≤ c` and
    `c₀ ≤ 1 + ⌊(c - 1)/t⌋`. -/
theorem stretch_divisibility {n : Nat} (b : PartitionBoundary n) (t : Nat) (ht : 1 ≤ t)
    (h2 : 2 ≤ signedStretch b 1) :
    t + 1 ≤ signedStretch b t ∧ signedStretch b 1 ≤ 1 + (signedStretch b t - 1) / t := by
  have low := stretch_linear_lower b (by omega) t ht
  have m1 : t * 1 ≤ t * (signedStretch b 1 - 1) := Nat.mul_le_mul_left t (by omega)
  refine ⟨by omega, ?_⟩
  have : signedStretch b 1 - 1 ≤ (signedStretch b t - 1) / t := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm]
    omega
  omega

/-- **The split inequality for LR coefficients.** If the rims of `b₁, b₂` add up to the rim
    of `b` (e.g. `(λ,μ,ν) = (λ₁+λ₂, μ₁+μ₂, ν₁+ν₂)`), then at every scale with both terms
    positive, `f_{b₁}(t) + f_{b₂}(t) ≤ f_b(t) + 1`. -/
theorem stretch_split {n : Nat} (b b₁ b₂ : PartitionBoundary n)
    (rimAdd : ∀ p, ¬ Interior n p → boundaryHeight b₁ p + boundaryHeight b₂ p = boundaryHeight b p)
    (t : Nat) (h₁ : 1 ≤ signedStretch b₁ t) (h₂ : 1 ≤ signedStretch b₂ t) :
    signedStretch b₁ t + signedStretch b₂ t ≤ signedStretch b t + 1 := by
  obtain ⟨A, ndA, -, lenA⟩ := (littlewood_richardson_hives (boundaryHeight_rim b₁)).hiveCount t
  obtain ⟨B, ndB, -, lenB⟩ := (littlewood_richardson_hives (boundaryHeight_rim b₂)).hiveCount t
  obtain ⟨C, -, allC, lenC⟩ := (littlewood_richardson_hives (boundaryHeight_rim b)).hiveCount t
  have eA : A.length = signedStretch b₁ t := lenA
  have eB : B.length = signedStretch b₂ t := lenB
  have eC : C.length = signedStretch b t := lenC
  have rim : ∀ p, ¬ Interior n p →
      scaled t (boundaryHeight b₁) p + scaled t (boundaryHeight b₂) p =
        scaled t (boundaryHeight b) p := by
    intro p hp
    show (t : Int) * boundaryHeight b₁ p + (t : Int) * boundaryHeight b₂ p =
      (t : Int) * boundaryHeight b p
    rw [← Int.mul_add, rimAdd p hp]
  have key := fiber_sumset rim A B C ndA ndB allC (ne_nil_of_length_pos eA h₁)
    (ne_nil_of_length_pos eB h₂)
  rw [eA, eB, eC] at key
  exact key

end EffLean
