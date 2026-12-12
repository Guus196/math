import Hive

/-!
# Theorem 1.1 is equivalent to a generation statement

New in pilot-opus55. For a saturated graded family (integral points of the
dilations of a rational polytope) whose first layer consists of exactly three
points `x, y, z`:

* `collinear_midpoint`: if the three points are not affinely independent, the
  middle one is the exact midpoint of the other two (saturation + exactly three);
* `exact_law`: if every point of `S t` is a `t`-fold sum of `x, y, z`
  (`Generated`), then `S t` has exactly `(t+1)(t+2)/2` points (independent case)
  or exactly `2t+1` points (collinear case), for every `t`.

Instantiated for hives of any size in `hive_exact_law`.
-/

namespace ExactLaw

open LowerBound

variable {ι : Type}

/-- Divisibility, true for integral points of dilated rational polytopes. -/
def Saturated (S : Graded ι) : Prop :=
  ∀ (N t : Nat) (f : Vec ι), 0 < N → S.mem (N * t) (fun i => (N : Int) * f i) → S.mem t f

/-- Every point of every layer is a `t`-fold sum of the three base points. -/
def Generated (S : Graded ι) (x y z : Vec ι) : Prop :=
  ∀ t f, S.mem t f → ∃ a b c : Nat, a + b + c = t ∧ f = comb a b c x y z

/-- The first layer is exactly `{x, y, z}`, with three distinct points. -/
structure ExactlyThree (S : Graded ι) (x y z : Vec ι) : Prop where
  memx : S.mem 1 x
  memy : S.mem 1 y
  memz : S.mem 1 z
  xy : ∃ i, x i ≠ y i
  xz : ∃ i, x i ≠ z i
  yz : ∃ i, y i ≠ z i
  only : ∀ f, S.mem 1 f → f = x ∨ f = y ∨ f = z

theorem ExactlyThree.swap23 {S : Graded ι} {x y z : Vec ι} (h : ExactlyThree S x y z) :
    ExactlyThree S x z y :=
  ⟨h.memx, h.memz, h.memy, h.xz, h.xy, let ⟨i, hi⟩ := h.yz; ⟨i, Ne.symm hi⟩,
    fun f hf => by rcases h.only f hf with e | e | e <;> simp [e]⟩

theorem ExactlyThree.rot {S : Graded ι} {x y z : Vec ι} (h : ExactlyThree S x y z) :
    ExactlyThree S z x y :=
  ⟨h.memz, h.memx, h.memy, let ⟨i, hi⟩ := h.xz; ⟨i, Ne.symm hi⟩,
    let ⟨i, hi⟩ := h.yz; ⟨i, Ne.symm hi⟩, h.xy,
    fun f hf => by rcases h.only f hf with e | e | e <;> simp [e]⟩

private theorem ne_of_coord {f g : Vec ι} {i : ι} (h : f i ≠ g i) : f ≠ g :=
  fun e => h (congrFun e i)

/-- A point strictly between, with saturation and exactly three points in the
first layer, is the midpoint. -/
theorem collinear_midpoint {S : Graded ι} (hs : Saturated S) {x y z : Vec ι}
    (h3 : ExactlyThree S x y z) (hb : Between x y z) : ∀ i, x i + z i = y i + y i := by
  obtain ⟨p, q, hp, hq, hl⟩ := hb
  obtain ⟨i₀, h₀⟩ := h3.xy
  rcases Int.lt_trichotomy p q with hpq | hpq | hpq
  · -- w = 2y - x is a fourth point
    exfalso
    let w : Vec ι := fun i => y i + y i - x i
    have hw : S.mem 1 w := by
      apply hs (p.toNat + q.toNat) 1 w (by omega)
      have hm := S.mem_comb h3.memx h3.memy h3.memz (q.toNat - p.toNat) 0 (2 * p.toNat)
      rw [show q.toNat - p.toNat + 0 + 2 * p.toNat = (p.toNat + q.toNat) * 1 by omega] at hm
      have hp' : (p.toNat : Int) = p := Int.toNat_of_nonneg (by omega)
      have hq' : (q.toNat : Int) = q := Int.toNat_of_nonneg (by omega)
      have he : comb (q.toNat - p.toNat) 0 (2 * p.toNat) x y z =
          fun i => ((p.toNat + q.toNat : Nat) : Int) * w i := by
        funext i
        have hli := hl i
        simp only [comb, w]
        rw [Int.ofNat_sub (by omega)]
        push_cast
        simp only [hp', hq']
        simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.zero_mul] at hli ⊢
        try simp only [Int.mul_assoc] at hli ⊢
        omega
      rw [he] at hm
      exact hm
    rcases h3.only w hw with e | e | e
    · have := congrFun e i₀
      simp only [w] at this
      omega
    · have := congrFun e i₀
      simp only [w] at this
      omega
    · have hli := hl i₀
      have := congrFun e i₀
      simp only [w] at this
      have hz : z i₀ - y i₀ = y i₀ - x i₀ := by omega
      rw [hz] at hli
      have : (q - p) * (y i₀ - x i₀) = 0 := by rw [Int.sub_mul]; omega
      rcases Int.mul_eq_zero.mp this with h | h <;> omega
  · subst hpq
    intro i
    have := Int.eq_of_mul_eq_mul_left (by omega) (hl i)
    omega
  · exfalso
    let w : Vec ι := fun i => y i + y i - z i
    have hw : S.mem 1 w := by
      apply hs (p.toNat + q.toNat) 1 w (by omega)
      have hm := S.mem_comb h3.memx h3.memy h3.memz (2 * q.toNat) 0 (p.toNat - q.toNat)
      rw [show 2 * q.toNat + 0 + (p.toNat - q.toNat) = (p.toNat + q.toNat) * 1 by omega] at hm
      have hp' : (p.toNat : Int) = p := Int.toNat_of_nonneg (by omega)
      have hq' : (q.toNat : Int) = q := Int.toNat_of_nonneg (by omega)
      have he : comb (2 * q.toNat) 0 (p.toNat - q.toNat) x y z =
          fun i => ((p.toNat + q.toNat : Nat) : Int) * w i := by
        funext i
        have hli := hl i
        simp only [comb, w]
        rw [Int.ofNat_sub (by omega)]
        push_cast
        simp only [hp', hq']
        simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.zero_mul] at hli ⊢
        try simp only [Int.mul_assoc] at hli ⊢
        omega
      rw [he] at hm
      exact hm
    rcases h3.only w hw with e | e | e
    · have hli := hl i₀
      have := congrFun e i₀
      simp only [w] at this
      have hz : z i₀ - y i₀ = y i₀ - x i₀ := by omega
      rw [hz] at hli
      have : (q - p) * (y i₀ - x i₀) = 0 := by rw [Int.sub_mul]; omega
      rcases Int.mul_eq_zero.mp this with h | h <;> omega
    · obtain ⟨i₁, h₁⟩ := h3.yz
      have := congrFun e i₁
      simp only [w] at this
      omega
    · obtain ⟨i₁, h₁⟩ := h3.yz
      have := congrFun e i₁
      simp only [w] at this
      omega

/-- On the line through a midpoint configuration every `t`-fold sum is a chain point. -/
theorem comb_eq_chain {x m z : Vec ι} (hmid : ∀ i, x i + z i = m i + m i)
    (a b c t : Nat) (hs : a + b + c = t) :
    comb a b c x m z = chain t x m z (b + 2 * c) := by
  funext i
  have hk : b + 2 * c ≤ 2 * t := by omega
  rw [chain_coord_eq t x m z (b + 2 * c) hk i]
  have hmi := hmid i
  have ha : (a : Int) = t - b - c := by omega
  simp only [comb, ha]
  split
  · push_cast
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add] at *
    rw [show (c : Int) * z i = c * (m i + m i - x i) by congr 1; omega]
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add] at *
    try simp only [Int.mul_assoc] at *
    omega
  · push_cast
    rw [show z i - m i = m i - x i by omega]
    rw [show (c : Int) * z i = c * (m i + m i - x i) by congr 1; omega]
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add] at *
    try simp only [Int.mul_assoc] at *
    omega

private theorem comb_swap23 (a b c : Nat) (x y z : Vec ι) :
    comb a b c x y z = comb a c b x z y := by
  funext i
  simp only [comb]
  omega

private theorem comb_rot (a b c : Nat) (x y z : Vec ι) :
    comb a b c x y z = comb c a b z x y := by
  funext i
  simp only [comb]
  omega

/-- The collinear case: exactly the `2t+1` chain points. -/
theorem exact_chain {S : Graded ι} {x m z : Vec ι} (hb : Between x m z)
    (hx : S.mem 1 x) (hm : S.mem 1 m) (hz : S.mem 1 z) (hne : ∃ i, x i ≠ m i)
    (hmid : ∀ i, x i + z i = m i + m i) (t : Nat)
    (hG : ∀ f, S.mem t f → ∃ a b c : Nat, a + b + c = t ∧ f = comb a b c x m z) :
    ∃ L : List (Vec ι), L.Nodup ∧ (∀ f, S.mem t f ↔ f ∈ L) ∧ L.length = 2 * t + 1 := by
  obtain ⟨i₀, h₀⟩ := hne
  refine ⟨(List.range (2 * t + 1)).map (chain t x m z), ?_, fun f => ⟨fun hf => ?_, fun hf => ?_⟩,
    by simp⟩
  · exact nodup_map_range _ _ fun k k' hk hk' he =>
      chain_injective hb h₀ t k k' (by omega) (by omega) he
  · obtain ⟨a, b, c, hs, rfl⟩ := hG f hf
    rw [comb_eq_chain hmid a b c t hs]
    exact List.mem_map.mpr ⟨b + 2 * c, by simp; omega, rfl⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
    exact chain_mem S hx hm hz t k (by simp at hk; omega)

/-- **Exact law from generation at one scale.** -/
theorem exact_law_at {S : Graded ι} (hs : Saturated S) {x y z : Vec ι} (h3 : ExactlyThree S x y z)
    (t : Nat) (hG : ∀ f, S.mem t f → ∃ a b c : Nat, a + b + c = t ∧ f = comb a b c x y z) :
    (Indep x y z → ∃ L : List (Vec ι), L.Nodup ∧ (∀ f, S.mem t f ↔ f ∈ L) ∧
        L.length = (t + 1) * (t + 2) / 2) ∧
    (¬ Indep x y z → ∃ L : List (Vec ι), L.Nodup ∧ (∀ f, S.mem t f ↔ f ∈ L) ∧
        L.length = 2 * t + 1) := by
  constructor
  · intro hI
    have hsum : ∀ p ∈ KTT.Triangle.enumerate t, p.1 + p.2.1 + p.2.2 = t := by
      intro ⟨a, b, c⟩ hp
      exact (KTT.Triangle.mem_enumerate t a b c).1 hp
    obtain ⟨L, ⟨hnd, hmem⟩, hl⟩ := simplex_list h3.memx h3.memy h3.memz hI t
    refine ⟨(KTT.Triangle.enumerate t).map (fun p => comb p.1 p.2.1 p.2.2 x y z), ?_, ?_, ?_⟩
    · -- same list as in `simplex_list`
      unfold List.Nodup
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij he
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map] at he
      have hnd := List.pairwise_iff_getElem.1 (KTT.Triangle.nodup_enumerate t) i j hi hj hij
      exact hnd (comb_injective hI _ _ (hsum _ (List.getElem_mem hi))
        (hsum _ (List.getElem_mem hj)) he)
    · intro f
      constructor
      · intro hf
        obtain ⟨a, b, c, hs', rfl⟩ := hG f hf
        exact List.mem_map.mpr ⟨(a, b, c), (KTT.Triangle.mem_enumerate t a b c).2 hs', rfl⟩
      · intro hf
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
        have := S.mem_comb h3.memx h3.memy h3.memz p.1 p.2.1 p.2.2
        rwa [hsum p hp] at this
    · simp [KTT.Triangle.length_enumerate]
  · intro hI
    rcases trichotomy h3.xy h3.xz h3.yz with h | hb | hb | hb
    · exact absurd h hI
    · exact exact_chain hb h3.memx h3.memy h3.memz h3.xy (collinear_midpoint hs h3 hb) t hG
    · have h3' := h3.swap23
      exact exact_chain hb h3.memx h3.memz h3.memy h3.xz (collinear_midpoint hs h3' hb) t
        (fun f hf => by
          obtain ⟨a, b, c, hs', e⟩ := hG f hf
          exact ⟨a, c, b, by omega, e.trans (comb_swap23 a b c x y z)⟩)
    · have h3' := h3.rot
      exact exact_chain hb h3.memz h3.memx h3.memy h3'.xy (collinear_midpoint hs h3' hb) t
        (fun f hf => by
          obtain ⟨a, b, c, hs', e⟩ := hG f hf
          exact ⟨c, a, b, by omega, e.trans (comb_rot a b c x y z)⟩)

/-! ## The converse: the two laws force generation -/

/-- A duplicate-free sublist as long as a list containing everything is everything. -/
theorem mem_of_nodup_long {α : Type} {l₁ l₂ : List α} (h₁ : l₁.Nodup) (hs : ∀ a ∈ l₁, a ∈ l₂)
    (hl : l₂.length ≤ l₁.length) : ∀ a ∈ l₂, a ∈ l₁ := by
  intro a ha
  apply Classical.byContradiction
  intro hn
  have := @length_le_of_nodup_subset _ (fun a b => Classical.propDecidable (a = b))
    (a :: l₁) l₂ (List.nodup_cons.2 ⟨hn, h₁⟩)
    (fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hs b hb)
  simp only [List.length_cons] at this
  omega

/-- If the integral points of `S t` fit in a list of length `(t+1)(t+2)/2`
(independent case) or `2t+1` (otherwise), then every point of `S t` is a
`t`-fold sum of the three base points. -/
theorem generated_of_law {S : Graded ι} {x y z : Vec ι}
    (h3 : ExactlyThree S x y z) (t : Nat) (L : List (Vec ι)) (hc : ∀ f, S.mem t f → f ∈ L)
    (hlen : (Indep x y z → L.length ≤ (t + 1) * (t + 2) / 2) ∧
      (¬ Indep x y z → L.length ≤ 2 * t + 1)) :
    ∀ f, S.mem t f → ∃ a b c : Nat, a + b + c = t ∧ f = comb a b c x y z := by
  intro f hf
  by_cases hI : Indep x y z
  · have hlen := hlen.1 hI
    have hsum : ∀ p ∈ KTT.Triangle.enumerate t, p.1 + p.2.1 + p.2.2 = t := by
      intro ⟨a, b, c⟩ hp
      exact (KTT.Triangle.mem_enumerate t a b c).1 hp
    obtain ⟨L₁, ⟨hnd, hmem⟩, hl⟩ := simplex_list h3.memx h3.memy h3.memz hI t
    -- the simplex list is literally the map of `enumerate`
    have hL₁ : ∃ L₀ : List (Vec ι), L₀.Nodup ∧ (∀ g ∈ L₀, S.mem t g) ∧
        L₀.length = (t + 1) * (t + 2) / 2 ∧
        (∀ g ∈ L₀, ∃ a b c : Nat, a + b + c = t ∧ g = comb a b c x y z) := by
      refine ⟨(KTT.Triangle.enumerate t).map (fun p => comb p.1 p.2.1 p.2.2 x y z), ?_, ?_, ?_, ?_⟩
      · unfold List.Nodup
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij he
        simp only [List.length_map] at hi hj
        simp only [List.getElem_map] at he
        have hnd := List.pairwise_iff_getElem.1 (KTT.Triangle.nodup_enumerate t) i j hi hj hij
        exact hnd (comb_injective hI _ _ (hsum _ (List.getElem_mem hi))
          (hsum _ (List.getElem_mem hj)) he)
      · intro g hg
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
        have := S.mem_comb h3.memx h3.memy h3.memz p.1 p.2.1 p.2.2
        rwa [hsum p hp] at this
      · simp [KTT.Triangle.length_enumerate]
      · intro g hg
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
        exact ⟨p.1, p.2.1, p.2.2, hsum p hp, rfl⟩
    obtain ⟨L₀, hnd₀, hmem₀, hl₀, hcomb₀⟩ := hL₁
    exact hcomb₀ f (mem_of_nodup_long hnd₀ (fun g hg => hc g (hmem₀ g hg)) (by omega) f (hc f hf))
  · have hlen := hlen.2 hI
    -- chain points are sums; relabel according to the trichotomy
    have chain_sum : ∀ {x' m z' : Vec ι}, Between x' m z' → S.mem 1 x' → S.mem 1 m → S.mem 1 z' →
        (∃ i, x' i ≠ m i) →
        (∀ a b c : Nat, ∃ a' b' c' : Nat, a' + b' + c' = a + b + c ∧
          comb a b c x' m z' = comb a' b' c' x y z) → S.mem t f →
        ∃ a b c : Nat, a + b + c = t ∧ f = comb a b c x y z := by
      intro x' m z' hb hx' hm hz' hne hre hf
      obtain ⟨i₀, h₀⟩ := hne
      let L₀ := (List.range (2 * t + 1)).map (chain t x' m z')
      have hnd₀ : L₀.Nodup := nodup_map_range _ _ fun k k' hk hk' he =>
        chain_injective hb h₀ t k k' (by omega) (by omega) he
      have hmem₀ : ∀ g ∈ L₀, S.mem t g := by
        intro g hg
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
        exact chain_mem S hx' hm hz' t k (by simp at hk; omega)
      have hf₀ := mem_of_nodup_long hnd₀ (fun g hg => hc g (hmem₀ g hg)) (by simp [L₀]; omega)
        f (hc f hf)
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf₀
      simp at hk
      unfold chain
      split
      · obtain ⟨a', b', c', hs', he⟩ := hre (t - k) k 0
        exact ⟨a', b', c', by omega, he⟩
      · obtain ⟨a', b', c', hs', he⟩ := hre 0 (2 * t - k) (k - t)
        exact ⟨a', b', c', by omega, he⟩
    rcases trichotomy h3.xy h3.xz h3.yz with h | hb | hb | hb
    · exact absurd h hI
    · exact chain_sum hb h3.memx h3.memy h3.memz h3.xy
        (fun a b c => ⟨a, b, c, rfl, rfl⟩) hf
    · exact chain_sum hb h3.memx h3.memz h3.memy h3.xz
        (fun a b c => ⟨a, c, b, by omega, (comb_swap23 a c b x y z).symm⟩) hf
    · exact chain_sum hb h3.memz h3.memx h3.memy h3.rot.xy
        (fun a b c => ⟨b, c, a, by omega, (comb_rot b c a x y z).symm⟩) hf

/-! ## Hives -/

theorem hive_saturated (n : Nat) (lam mu nu : List Nat) :
    Saturated (Hive.family n lam mu nu) := by
  intro N t f hN h
  have hN' : (0 : Int) < N := by omega
  have hne : (N : Int) ≠ 0 := by omega
  have cancel_eq : ∀ a b : Int, (N : Int) * a = N * b → a = b :=
    fun a b e => Int.eq_of_mul_eq_mul_left hne e
  have cancel_le : ∀ a b : Int, (N : Int) * a ≤ N * b → a ≤ b :=
    fun a b e => Int.le_of_mul_le_mul_left e hN'
  exact {
    outside := fun i j hij => by
      have := h.outside i j hij
      simp only at this
      rcases Int.mul_eq_zero.mp this with e | e
      · omega
      · exact e
    origin := by
      have := h.origin
      simp only at this
      rcases Int.mul_eq_zero.mp this with e | e
      · omega
      · exact e
    lamEdge := fun k hk => by
      have := h.lamEdge k hk
      apply cancel_eq
      push_cast at this ⊢
      simp only [Int.mul_sub, Int.mul_assoc] at this ⊢
      omega
    muEdge := fun k hk => by
      have := h.muEdge k hk
      apply cancel_eq
      push_cast at this ⊢
      simp only [Int.mul_sub, Int.mul_assoc] at this ⊢
      omega
    nuEdge := fun k hk => by
      have := h.nuEdge k hk
      apply cancel_eq
      push_cast at this ⊢
      simp only [Int.mul_sub, Int.mul_assoc] at this ⊢
      omega
    rhombus₁ := fun i j hij => by
      have := h.rhombus₁ i j hij
      apply cancel_le
      simp only [Int.mul_add] at this ⊢
      omega
    rhombus₂ := fun i j hij => by
      have := h.rhombus₂ i j hij
      apply cancel_le
      simp only [Int.mul_add] at this ⊢
      omega
    rhombus₃ := fun i j hij => by
      have := h.rhombus₃ i j hij
      apply cancel_le
      simp only [Int.mul_add] at this ⊢
      omega }

/-- **Theorem 1.1 for hives of any size, conditional on generation.** If the
integral hives of `(λ, μ, ν)` are exactly three, `x, y, z`, and every integral
hive of `t(λ, μ, ν)` is a `t`-fold sum of them, then for every `t` the integral
hives of `t(λ, μ, ν)` form a duplicate-free list of length `(t+1)(t+2)/2`
(affinely independent case) or `2t+1` (otherwise). -/
theorem hive_exact_law (n : Nat) (lam mu nu : List Nat) {x y z : Vec (Nat × Nat)}
    (h3 : ExactlyThree (Hive.family n lam mu nu) x y z)
    (hG : Generated (Hive.family n lam mu nu) x y z) (t : Nat) :
    (Indep x y z → ∃ L : List (Vec (Nat × Nat)), L.Nodup ∧
        (∀ f, Hive.IsHive n lam mu nu t f ↔ f ∈ L) ∧ L.length = (t + 1) * (t + 2) / 2) ∧
    (¬ Indep x y z → ∃ L : List (Vec (Nat × Nat)), L.Nodup ∧
        (∀ f, Hive.IsHive n lam mu nu t f ↔ f ∈ L) ∧ L.length = 2 * t + 1) :=
  exact_law_at (hive_saturated n lam mu nu) h3 t (hG t)

/-- **Equivalence for hives.** With exactly three integral hives, Theorem 1.1's
count at scale `t` (as an upper bound on a complete list) holds iff every
integral hive at scale `t` is a `t`-fold sum of the three. -/
theorem hive_law_iff_generated (n : Nat) (lam mu nu : List Nat) {x y z : Vec (Nat × Nat)}
    (h3 : ExactlyThree (Hive.family n lam mu nu) x y z) (t : Nat) :
    (∃ L : List (Vec (Nat × Nat)), (∀ f, Hive.IsHive n lam mu nu t f → f ∈ L) ∧
        (Indep x y z → L.length ≤ (t + 1) * (t + 2) / 2) ∧
        (¬ Indep x y z → L.length ≤ 2 * t + 1)) ↔
    (∀ f, Hive.IsHive n lam mu nu t f → ∃ a b c : Nat, a + b + c = t ∧ f = comb a b c x y z) := by
  constructor
  · rintro ⟨L, hc, hl⟩
    exact generated_of_law h3 t L hc hl
  · intro hG
    obtain ⟨hI, hN⟩ := exact_law_at (hive_saturated n lam mu nu) h3 t hG
    by_cases h : Indep x y z
    · obtain ⟨L, _, hc, hl⟩ := hI h
      exact ⟨L, fun f hf => (hc f).1 hf, fun _ => by omega, fun h' => absurd h h'⟩
    · obtain ⟨L, _, hc, hl⟩ := hN h
      exact ⟨L, fun f hf => (hc f).1 hf, fun h' => absurd h' h, fun _ => by omega⟩

#print axioms collinear_midpoint
#print axioms exact_law_at
#print axioms hive_law_iff_generated
#print axioms generated_of_law
#print axioms hive_saturated
#print axioms hive_exact_law

end ExactLaw
