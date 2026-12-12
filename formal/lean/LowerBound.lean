import Triangle

/-!
# Lower bounds for graded families closed under addition

New in pilot-opus55. A graded family `S t ⊆ ℤ^ι` with `0 ∈ S 0` and
`S s + S t ⊆ S (s+t)` models the integral points of the dilations `tP` of a
rational polytope `P` cut out by homogeneous-in-`t` linear constraints (hives,
or any linear model of LR tableaux). If `S 1` contains three distinct points:

* `S t` always contains at least `2t+1` distinct points;
* if the three points are affinely independent, `S t` contains at least
  `(t+1)(t+2)/2` distinct points;
* the three points are either affinely independent or one lies strictly
  between the other two (`trichotomy`).

So each of the two laws of Theorem 1.1 holds as a lower bound; what remains is
the matching upper bound ("no further integral points under dilation").
Only `Std`/core lemmas are used; no Mathlib.
-/

namespace LowerBound

abbrev Vec (ι : Type) := ι → Int

structure Graded (ι : Type) where
  mem : Nat → Vec ι → Prop
  zero_mem : mem 0 (fun _ => 0)
  add_mem : ∀ {s t : Nat} {f g : Vec ι}, mem s f → mem t g → mem (s + t) (fun i => f i + g i)

variable {ι : Type}

/-- `a x + b y + c z` with natural coefficients. -/
def comb (a b c : Nat) (x y z : Vec ι) : Vec ι :=
  fun i => (a : Int) * x i + (b : Int) * y i + (c : Int) * z i

theorem Graded.mem_nsmul (S : Graded ι) {x : Vec ι} (hx : S.mem 1 x) :
    ∀ n : Nat, S.mem n (fun i => (n : Int) * x i)
  | 0 => by
    have h := S.zero_mem
    simpa using h
  | n + 1 => by
    have h := S.add_mem (S.mem_nsmul hx n) hx
    have he : (fun i => (n : Int) * x i + x i) = (fun i => ((n + 1 : Nat) : Int) * x i) := by
      funext i
      simp [Int.add_mul]
    rw [he] at h
    exact h

theorem Graded.mem_comb (S : Graded ι) {x y z : Vec ι} (hx : S.mem 1 x) (hy : S.mem 1 y)
    (hz : S.mem 1 z) (a b c : Nat) : S.mem (a + b + c) (comb a b c x y z) :=
  S.add_mem (S.add_mem (S.mem_nsmul hx a) (S.mem_nsmul hy b)) (S.mem_nsmul hz c)

/-- Affine independence over the integers. -/
def Indep (x y z : Vec ι) : Prop :=
  ∀ B C : Int, (∀ i, B * (y i - x i) + C * (z i - x i) = 0) → B = 0 ∧ C = 0

/-- `y` lies strictly between `x` and `z` on a line. -/
def Between (x y z : Vec ι) : Prop :=
  ∃ p q : Int, 0 < p ∧ 0 < q ∧ ∀ i, q * (y i - x i) = p * (z i - y i)

theorem comb_injective {x y z : Vec ι} (h : Indep x y z) {t : Nat}
    (u v : Nat × Nat × Nat) (hu : u.1 + u.2.1 + u.2.2 = t) (hv : v.1 + v.2.1 + v.2.2 = t)
    (he : comb u.1 u.2.1 u.2.2 x y z = comb v.1 v.2.1 v.2.2 x y z) : u = v := by
  obtain ⟨a, b, c⟩ := u
  obtain ⟨a', b', c'⟩ := v
  simp only at hu hv
  have hBC := h ((b : Int) - b') ((c : Int) - c') (by
    intro i
    have hi := congrFun he i
    simp only [comb] at hi
    have ha : (a : Int) = (t : Int) - b - c := by omega
    have ha' : (a' : Int) = (t : Int) - b' - c' := by omega
    rw [ha, ha'] at hi
    simp only [Int.sub_mul, Int.mul_sub] at hi ⊢
    omega)
  have hb : b = b' := by omega
  have hc : c = c' := by omega
  subst hb hc
  have ha : a = a' := by omega
  subst ha
  rfl

private theorem mul_eq_zero_of_ne {B d : Int} (hd : d ≠ 0) (h : B * d = 0) : B = 0 := by
  rcases Int.mul_eq_zero.mp h with h | h
  · exact h
  · exact absurd h hd

/-- Points `t x + k (y - x)` for `k ≤ t`, then `t y + (k-t)(z - y)`. -/
def chain (t : Nat) (x y z : Vec ι) (k : Nat) : Vec ι :=
  if k ≤ t then comb (t - k) k 0 x y z else comb 0 (2 * t - k) (k - t) x y z

theorem chain_mem (S : Graded ι) {x y z : Vec ι} (hx : S.mem 1 x) (hy : S.mem 1 y)
    (hz : S.mem 1 z) (t k : Nat) (hk : k ≤ 2 * t) : S.mem t (chain t x y z k) := by
  unfold chain
  split
  · have := S.mem_comb hx hy hz (t - k) k 0
    rwa [show t - k + k + 0 = t by omega] at this
  · have := S.mem_comb hx hy hz 0 (2 * t - k) (k - t)
    rwa [show 0 + (2 * t - k) + (k - t) = t by omega] at this

/-- The value of the chain at one coordinate, in a linear form. -/
theorem chain_coord_eq (t : Nat) (x y z : Vec ι) (k : Nat) (hk : k ≤ 2 * t) (i : ι) :
    chain t x y z k i =
      if k ≤ t then (t : Int) * x i + (k : Int) * (y i - x i)
      else (t : Int) * x i + (t : Int) * (y i - x i) + ((k : Int) - t) * (z i - y i) := by
  unfold chain comb
  split
  · rw [Int.ofNat_sub (by omega)]
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  · rw [Int.ofNat_sub (by omega), Int.ofNat_sub (by omega)]
    push_cast
    try simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.zero_mul, Int.mul_assoc]
    omega

/-- Along a chain through a point strictly between, the coordinate where
`x ≠ y` is strictly monotone; hence the `2t+1` chain points are distinct. -/
theorem chain_injective {x y z : Vec ι} (hb : Between x y z) {i₀ : ι} (hne : x i₀ ≠ y i₀)
    (t k k' : Nat) (hk : k ≤ 2 * t) (hk' : k' ≤ 2 * t)
    (he : chain t x y z k = chain t x y z k') : k = k' := by
  obtain ⟨p, q, hp, hq, hl⟩ := hb
  have hv := congrFun he i₀
  rw [chain_coord_eq t x y z k hk, chain_coord_eq t x y z k' hk'] at hv
  have hrel := hl i₀
  generalize hd : y i₀ - x i₀ = d at hv hrel
  generalize hee : z i₀ - y i₀ = e at hv hrel
  have hd0 : d ≠ 0 := by omega
  -- d and e have the same strict sign
  have hsign : (0 < d ∧ 0 < e) ∨ (d < 0 ∧ e < 0) := by
    rcases Int.lt_or_gt_of_ne hd0 with hdn | hdp
    · right
      refine ⟨hdn, ?_⟩
      apply Decidable.byContradiction
      intro hen
      have h1 : 0 < q * (-d) := Int.mul_pos hq (by omega)
      have h2 : 0 ≤ p * e := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_neg] at h1
      omega
    · left
      refine ⟨hdp, ?_⟩
      apply Decidable.byContradiction
      intro hen
      have h1 : 0 < q * d := Int.mul_pos hq hdp
      have h2 : 0 ≤ p * (-e) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_neg] at h2
      omega
  -- strictly monotone up to the sign
  have key : ∀ m m' : Nat, m < m' → m' ≤ 2 * t →
      (if m ≤ t then (t : Int) * x i₀ + (m : Int) * d
        else (t : Int) * x i₀ + (t : Int) * d + ((m : Int) - t) * e) ≠
      (if m' ≤ t then (t : Int) * x i₀ + (m' : Int) * d
        else (t : Int) * x i₀ + (t : Int) * d + ((m' : Int) - t) * e) := by
    intro m m' hmm hm' heq
    by_cases h1 : m ≤ t <;> by_cases h2 : m' ≤ t <;> simp only [h1, h2, if_true, if_false] at heq
    · have : ((m' : Int) - m) * d = 0 := by rw [Int.sub_mul]; omega
      have := mul_eq_zero_of_ne hd0 this
      omega
    · -- (t - m) d + (m' - t) e = 0 with t - m ≥ 0, m' - t > 0
      have ha : 0 ≤ ((t : Int) - m) := by omega
      have hb : 0 < ((m' : Int) - t) := by omega
      have hx : ((t : Int) - m) * d + ((m' : Int) - t) * e = 0 := by
        simp only [Int.sub_mul] at heq ⊢
        omega
      rcases hsign with ⟨hdp, hep⟩ | ⟨hdn, hen⟩
      · have := Int.mul_nonneg ha (Int.le_of_lt hdp)
        have := Int.mul_pos hb hep
        omega
      · have h3 := Int.mul_nonneg ha (by omega : (0 : Int) ≤ -d)
        have h4 := Int.mul_pos hb (by omega : (0 : Int) < -e)
        rw [Int.mul_neg] at h3 h4
        omega
    · omega
    · have he0 : e ≠ 0 := by omega
      have : ((m' : Int) - m) * e = 0 := by
        simp only [Int.sub_mul] at heq ⊢
        omega
      have := mul_eq_zero_of_ne he0 this
      omega
  rcases Nat.lt_trichotomy k k' with h | h | h
  · exact absurd hv (key k k' h hk')
  · exact h
  · exact absurd hv.symm (key k' k h hk)

/-- Three distinct integral points are affinely independent, or one of them
lies strictly between the other two. -/
theorem trichotomy {x y z : Vec ι} (hxy : ∃ i, x i ≠ y i) (hxz : ∃ i, x i ≠ z i)
    (hyz : ∃ i, y i ≠ z i) :
    Indep x y z ∨ Between x y z ∨ Between x z y ∨ Between z x y := by
  by_cases hI : Indep x y z
  · exact Or.inl hI
  right
  unfold Indep at hI
  have : ∃ B C : Int, (∀ i, B * (y i - x i) + C * (z i - x i) = 0) ∧ ¬(B = 0 ∧ C = 0) := by
    apply Classical.byContradiction
    intro hn
    apply hI
    intro B C hBC
    apply Classical.byContradiction
    intro hne
    exact hn ⟨B, C, hBC, hne⟩
  obtain ⟨B, C, hBC, hne⟩ := this
  obtain ⟨i₁, h₁⟩ := hxy
  obtain ⟨i₂, h₂⟩ := hxz
  obtain ⟨i₃, h₃⟩ := hyz
  have hB : B ≠ 0 := by
    intro hB0
    subst hB0
    have h := hBC i₂
    simp only [Int.zero_mul, Int.zero_add] at h
    have := mul_eq_zero_of_ne (by omega : z i₂ - x i₂ ≠ 0) h
    exact hne ⟨rfl, this⟩
  have hC : C ≠ 0 := by
    intro hC0
    subst hC0
    have h := hBC i₁
    simp only [Int.zero_mul, Int.add_zero] at h
    have := mul_eq_zero_of_ne (by omega : y i₁ - x i₁ ≠ 0) h
    exact hB this
  -- normalise to a > 0 with a (y - x) = b (z - x)
  have norm : ∃ a b : Int, 0 < a ∧ b ≠ 0 ∧ ∀ i, a * (y i - x i) = b * (z i - x i) := by
    rcases Int.lt_or_gt_of_ne hB with hBn | hBp
    · refine ⟨-B, C, by omega, hC, fun i => ?_⟩
      have := hBC i
      rw [Int.neg_mul]
      omega
    · refine ⟨B, -C, hBp, by omega, fun i => ?_⟩
      have := hBC i
      rw [Int.neg_mul]
      omega
  obtain ⟨a, b, ha, hb0, hab⟩ := norm
  rcases Int.lt_or_gt_of_ne hb0 with hbn | hbp
  · -- x between z and y
    refine Or.inr (Or.inr ⟨a, -b, ha, by omega, fun i => ?_⟩)
    have := hab i
    simp only [Int.neg_mul, Int.mul_sub, Int.sub_mul] at this ⊢
    omega
  · rcases Nat.lt_trichotomy b.toNat a.toNat with hlt | heq | hgt
    · refine Or.inl ⟨b, a - b, hbp, by omega, fun i => ?_⟩
      have := hab i
      simp only [Int.mul_sub, Int.sub_mul] at this ⊢
      omega
    · exfalso
      have hab' : a = b := by omega
      subst hab'
      have h := hab i₃
      have : a * (y i₃ - z i₃) = 0 := by
        simp only [Int.mul_sub] at h ⊢
        omega
      have := mul_eq_zero_of_ne (by omega : y i₃ - z i₃ ≠ 0) this
      omega
    · refine Or.inr (Or.inl ⟨a, b - a, ha, by omega, fun i => ?_⟩)
      have := hab i
      simp only [Int.mul_sub, Int.sub_mul] at this ⊢
      omega

/-- A list of distinct points of `S t`. -/
def DistinctIn (S : Graded ι) (t : Nat) (L : List (Vec ι)) : Prop :=
  L.Nodup ∧ ∀ f ∈ L, S.mem t f

theorem nodup_map_range (g : Nat → Vec ι) (n : Nat)
    (hg : ∀ k k', k < n → k' < n → g k = g k' → k = k') : ((List.range n).map g).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij he
  simp only [List.getElem_map, List.getElem_range] at he
  simp only [List.length_map, List.length_range] at hi hj
  have := hg i j hi hj he
  omega

/-- `2t+1` distinct points along a chain through a point strictly between. -/
theorem chain_list {S : Graded ι} {x y z : Vec ι} (hx : S.mem 1 x) (hy : S.mem 1 y)
    (hz : S.mem 1 z) (hb : Between x y z) (hne : ∃ i, x i ≠ y i) (t : Nat) :
    ∃ L, DistinctIn S t L ∧ L.length = 2 * t + 1 := by
  obtain ⟨i₀, h₀⟩ := hne
  refine ⟨(List.range (2 * t + 1)).map (chain t x y z), ⟨?_, ?_⟩, by simp⟩
  · exact nodup_map_range _ _ fun k k' hk hk' he =>
      chain_injective hb h₀ t k k' (by omega) (by omega) he
  · intro f hf
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
    exact chain_mem S hx hy hz t k (by simp at hk; omega)

/-- `(t+1)(t+2)/2` distinct points `a x + b y + c z`, `a+b+c = t`. -/
theorem simplex_list {S : Graded ι} {x y z : Vec ι} (hx : S.mem 1 x) (hy : S.mem 1 y)
    (hz : S.mem 1 z) (hI : Indep x y z) (t : Nat) :
    ∃ L, DistinctIn S t L ∧ L.length = (t + 1) * (t + 2) / 2 := by
  have hsum : ∀ p ∈ KTT.Triangle.enumerate t, p.1 + p.2.1 + p.2.2 = t := by
    intro ⟨a, b, c⟩ hp
    exact (KTT.Triangle.mem_enumerate t a b c).1 hp
  refine ⟨(KTT.Triangle.enumerate t).map (fun p => comb p.1 p.2.1 p.2.2 x y z), ⟨?_, ?_⟩, ?_⟩
  · unfold List.Nodup
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij he
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at he
    have hnd := List.pairwise_iff_getElem.1 (KTT.Triangle.nodup_enumerate t) i j hi hj hij
    exact hnd (comb_injective hI _ _ (hsum _ (List.getElem_mem hi)) (hsum _ (List.getElem_mem hj)) he)
  · intro f hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    have := S.mem_comb hx hy hz p.1 p.2.1 p.2.2
    rwa [hsum p hp] at this
  · simp [KTT.Triangle.length_enumerate]

private theorem two_t_le (t : Nat) : 2 * t + 1 ≤ (t + 1) * (t + 2) / 2 := by
  have h : (t + 1) * (t + 2) = t * t + 3 * t + 2 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  have : t ≤ t * t := by
    rcases t with _ | n
    · simp
    · have := Nat.mul_le_mul_left (n + 1) (show 1 ≤ n + 1 by omega)
      simpa using this
  rw [h]
  omega

/-- **Lower-bound dichotomy.** Three distinct points of `S 1` give at least
`2t+1` distinct points of `S t`, and at least `(t+1)(t+2)/2` if they are
affinely independent. -/
theorem lower_bound {S : Graded ι} {x y z : Vec ι} (hx : S.mem 1 x) (hy : S.mem 1 y)
    (hz : S.mem 1 z) (hxy : ∃ i, x i ≠ y i) (hxz : ∃ i, x i ≠ z i) (hyz : ∃ i, y i ≠ z i)
    (t : Nat) :
    (∃ L, DistinctIn S t L ∧ 2 * t + 1 ≤ L.length) ∧
    (Indep x y z → ∃ L, DistinctIn S t L ∧ L.length = (t + 1) * (t + 2) / 2) := by
  refine ⟨?_, fun hI => simplex_list hx hy hz hI t⟩
  rcases trichotomy hxy hxz hyz with hI | hb | hb | hb
  · obtain ⟨L, hL, hl⟩ := simplex_list hx hy hz hI t
    exact ⟨L, hL, hl ▸ two_t_le t⟩
  · obtain ⟨L, hL, hl⟩ := chain_list hx hy hz hb hxy t
    exact ⟨L, hL, by omega⟩
  · obtain ⟨L, hL, hl⟩ := chain_list hx hz hy hb hxz t
    exact ⟨L, hL, by omega⟩
  · obtain ⟨i, hi⟩ := hxz
    obtain ⟨L, hL, hl⟩ := chain_list hz hx hy hb ⟨i, Ne.symm hi⟩ t
    exact ⟨L, hL, by omega⟩

/-- Pigeonhole for lists. -/
theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ a ∈ l₁, a ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l₁, l₂, hn, hs => by
    have hn' := List.nodup_cons.1 hn
    have ha : a ∈ l₂ := hs a List.mem_cons_self
    have hrec := length_le_of_nodup_subset l₁ (l₂.erase a) hn'.2 (fun b hb =>
      (List.mem_erase_of_ne (fun e => hn'.1 (by subst e; exact hb))).2 (hs b (List.mem_cons_of_mem _ hb)))
    rw [List.length_erase_of_mem ha] at hrec
    have : 0 < l₂.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- Any complete list of `S t` is at least as long as a distinct list. -/
theorem complete_length {S : Graded ι} {t : Nat} {L L' : List (Vec ι)} (hL : DistinctIn S t L)
    (hc : ∀ f, S.mem t f → f ∈ L') : L.length ≤ L'.length :=
  @length_le_of_nodup_subset _ (fun a b => Classical.propDecidable (a = b)) L L' hL.1 (fun f hf => hc f (hL.2 f hf))

#print axioms comb_injective
#print axioms chain_injective
#print axioms trichotomy
#print axioms lower_bound
#print axioms complete_length

end LowerBound
