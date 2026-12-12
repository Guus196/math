/-!
# Finitely many count laws for lattice slack vectors

Lean 4.19.0, standard library only.

Fix a subgroup `L` of `ℤ^r` (for instance the image `A ℤ^m` of an integer matrix).
For `b ∈ ℕ^r` and a scale `t` count the DISTINCT vectors `y ∈ L` with `y ≤ t b`.
If the count at scale one is `c`, the whole count function `t ↦ #{y}` is one of
finitely many functions, independently of `b` (`finite_laws`). For matrices with
entries in `{-2,…,2}` the list depends only on `(m, r, c)` (`matrix_finite_laws`).

Proof.
1. Dickson (`dickson`): every set of vectors has a finite list of members below
   which every member lies, for the order given by a finite list of `ℕ`-valued
   functionals. With positive and negative parts as functionals this is the
   conformal order, so `L ∖ 0` has a finite conformal basis `V`.
2. Greedy decomposition (`decompose`): every `y ∈ L` is a conformal sum of
   elements of `V`, with multiplicities `cnt g` and `cnt g • g` conformal to `y`.
3. If `cnt g > c t`, the `c + 1` points `0, g, …, c g` are feasible at scale one
   (`multiples_feasible`), contradicting the base count. So `|y_i| ≤ t c W`
   (`linear_bound`).
4. Hence `b` may be clipped at `c W` at every scale at once (`clip_equiv`), and only
   finitely many clipped vectors exist (`finite_laws`).
-/

namespace LatticeLaws

open Classical

/-! ## Basic objects -/

/-- Integer vectors with `r` coordinates. -/
abbrev Vec (r : Nat) := Fin r → Int

/-- `P` holds exactly on the entries of a duplicate-free list of length `k`. -/
def CountOf {α : Type} (P : α → Prop) (k : Nat) : Prop :=
  ∃ l : List α, l.Nodup ∧ (∀ x, P x ↔ x ∈ l) ∧ l.length = k

/-- An additive subgroup of `ℤ^r`, given as a predicate. -/
structure IsSubgroup {r : Nat} (L : Vec r → Prop) : Prop where
  zero : L (fun _ => 0)
  add : ∀ {x y : Vec r}, L x → L y → L (fun i => x i + y i)
  neg : ∀ {x : Vec r}, L x → L (fun i => -x i)

/-- Attainable slack vectors at scale `t`: `y ∈ L` and `y ≤ t b` coordinatewise. -/
def Feas {r : Nat} (L : Vec r → Prop) (b : Fin r → Nat) (t : Nat) (y : Vec r) : Prop :=
  L y ∧ ∀ i, y i ≤ ((t * b i : Nat) : Int)

/-- Conformal order: every coordinate of `g` lies between `0` and that of `y`. -/
def Conf {r : Nat} (g y : Vec r) : Prop :=
  ∀ i, (0 ≤ g i ∧ g i ≤ y i) ∨ (y i ≤ g i ∧ g i ≤ 0)

/-- Natural multiple. -/
def smul {r : Nat} (k : Nat) (g : Vec r) : Vec r := fun i => (k : Int) * g i

/-- Difference. -/
def vsub {r : Nat} (y g : Vec r) : Vec r := fun i => y i - g i

/-- All coordinates. -/
def coords (r : Nat) : List (Fin r) := List.ofFn fun i => i

theorem mem_coords {r : Nat} (i : Fin r) : i ∈ coords r := List.mem_ofFn.mpr ⟨i, rfl⟩

/-- `ℓ¹` norm. -/
def nrm {r : Nat} (y : Vec r) : Nat := ((coords r).map fun i => (y i).natAbs).sum

/-! ## List arithmetic -/

theorem le_sum_map {X : Type} (f : X → Nat) : ∀ {l : List X} {x : X}, x ∈ l → f x ≤ (l.map f).sum
  | [], _, h => by simp at h
  | a :: l, x, h => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with e | h
    · subst e; omega
    · have := le_sum_map f h
      omega

theorem le_nrm {r : Nat} (y : Vec r) (i : Fin r) : (y i).natAbs ≤ nrm y :=
  le_sum_map (fun i => (y i).natAbs) (mem_coords i)

theorem sum_map_le {X : Type} (f h : X → Nat) :
    ∀ (l : List X), (∀ x ∈ l, f x ≤ h x) → (l.map f).sum ≤ (l.map h).sum
  | [], _ => by simp
  | a :: l, hl => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := hl a (by simp)
    have h2 := sum_map_le f h l (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    omega

theorem sum_map_bump {X : Type} (f h : X → Nat) (x0 : X) (d : Nat) :
    ∀ (l : List X), x0 ∈ l → (∀ x ∈ l, f x ≤ h x) → f x0 + d ≤ h x0 →
      (l.map f).sum + d ≤ (l.map h).sum
  | [], hx, _, _ => by simp at hx
  | a :: l, hx, hl, h0 => by
    simp only [List.map_cons, List.sum_cons]
    have ha := hl a (by simp)
    have hrest := sum_map_le f h l (fun x hx' => hl x (List.mem_cons_of_mem _ hx'))
    rcases List.mem_cons.mp hx with e | hx
    · subst e; omega
    · have := sum_map_bump f h x0 d l hx (fun x hx' => hl x (List.mem_cons_of_mem _ hx')) h0
      omega

theorem sum_map_mul_left {X : Type} (k : Nat) (f : X → Nat) :
    ∀ (l : List X), (l.map fun x => k * f x).sum = k * (l.map f).sum
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, sum_map_mul_left k f l, Nat.mul_add]

/-! ## Counting -/

theorem length_le_of_nodup_subset {α : Type} {xs ys : List α} (distinct : xs.Nodup)
    (subset : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    have present : x ∈ ys := subset x (by simp)
    have rest : ∀ y ∈ xs, y ∈ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (subset y (List.mem_cons_of_mem _ hy))
    have less := ih tail rest
    have shorter := List.length_erase_of_mem present
    have positive : 0 < ys.length := List.length_pos_of_mem present
    simp only [List.length_cons]
    omega

/-- A predicate contained in a finite list has a count. -/
theorem count_of_subset {α : Type} :
    ∀ (l : List α) (P : α → Prop), (∀ x, P x → x ∈ l) → ∃ k, CountOf P k
  | [], _, h => ⟨0, [], List.nodup_nil, fun x => ⟨fun hx => h x hx, fun hx => by simp at hx⟩, rfl⟩
  | a :: l, P, h => by
    obtain ⟨k, l', nd, mem, len⟩ := count_of_subset l (fun x => P x ∧ x ≠ a)
      (fun x hx => by
        rcases List.mem_cons.mp (h x hx.1) with e | e
        · exact absurd e hx.2
        · exact e)
    by_cases ha : P a
    · refine ⟨k + 1, a :: l', ?_, fun x => ?_, by simp [len]⟩
      · exact List.nodup_cons.mpr ⟨fun hm => ((mem a).mpr hm).2 rfl, nd⟩
      · by_cases hx : x = a
        · subst hx; simp [ha]
        · rw [List.mem_cons]
          constructor
          · intro hp; exact Or.inr ((mem x).mp ⟨hp, hx⟩)
          · intro hm
            rcases hm with e | e
            · exact absurd e hx
            · exact ((mem x).mpr e).1
    · refine ⟨k, l', nd, fun x => ⟨fun hp => (mem x).mp ⟨hp, fun e => ha (e ▸ hp)⟩,
        fun hm => ((mem x).mpr hm).1⟩, len⟩

theorem CountOf.congr {α : Type} {P Q : α → Prop} {k : Nat} (h : ∀ x, P x ↔ Q x)
    (hc : CountOf P k) : CountOf Q k := by
  obtain ⟨l, nd, mem, len⟩ := hc
  exact ⟨l, nd, fun x => (h x).symm.trans (mem x), len⟩

/-- `c + 1` distinct points cannot satisfy a predicate counted by `c`. -/
theorem not_many {α : Type} {P : α → Prop} {c : Nat} (hc : CountOf P c) (f : Nat → α)
    (hf : ∀ a b, f a = f b → a = b) (hP : ∀ k, k ≤ c → P (f k)) : False := by
  obtain ⟨l, _, mem, len⟩ := hc
  have nd : ((List.range (c + 1)).map f).Nodup := by
    show List.Pairwise (· ≠ ·) _
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun hab heq => hab (hf _ _ heq)) List.nodup_range
  have sub : ∀ x ∈ (List.range (c + 1)).map f, x ∈ l := by
    intro x hx
    obtain ⟨k, hk, e⟩ := List.mem_map.mp hx
    subst e
    exact (mem _).mp (hP k (by have := List.mem_range.mp hk; omega))
  have := length_le_of_nodup_subset nd sub
  rw [List.length_map, List.length_range] at this
  omega

/-! ## Finite enumerations -/

/-- All functions `Fin r → α` with values in `vals`. -/
def funs {α : Type} (vals : List α) : (r : Nat) → List (Fin r → α)
  | 0 => [fun i => Fin.elim0 i]
  | r + 1 => vals.flatMap fun a => (funs vals r).map fun g =>
      fun i : Fin (r + 1) => if h : i.val = 0 then a else g ⟨i.val - 1, by have := i.isLt; omega⟩

theorem mem_funs {α : Type} (vals : List α) :
    ∀ (r : Nat) (f : Fin r → α), (∀ i, f i ∈ vals) → f ∈ funs vals r
  | 0, f, _ => by
    simp only [funs, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | r + 1, f, hf => by
    simp only [funs, List.mem_flatMap, List.mem_map]
    refine ⟨f ⟨0, by omega⟩, hf _, fun j => f ⟨j.val + 1, by have := j.isLt; omega⟩,
      mem_funs vals r _ (fun j => hf _), ?_⟩
    funext i
    by_cases h : i.val = 0
    · rw [dif_pos h]; exact congrArg f (Fin.ext h.symm)
    · rw [dif_neg h]; exact congrArg f (Fin.ext (by show i.val - 1 + 1 = i.val; omega))

/-- The integers of absolute value at most `B`. -/
def ints (B : Nat) : List Int := (List.range (2 * B + 1)).map fun k : Nat => (k : Int) - (B : Int)

theorem mem_ints {B : Nat} {v : Int} (h : v.natAbs ≤ B) : v ∈ ints B := by
  simp only [ints, List.mem_map, List.mem_range]
  exact ⟨(v + B).natAbs, by omega, by omega⟩

/-! ## Dickson's lemma, in finite-basis form -/

/-- For any finite list `Φ` of `ℕ`-valued functionals and any set `M`, a finite list of
members of `M` lies below every member of `M` in the order defined by `Φ`. -/
theorem dickson {X : Type} : ∀ (Φ : List (X → Nat)) (M : X → Prop),
    ∃ V : List X, (∀ g ∈ V, M g) ∧ ∀ y, M y → ∃ g ∈ V, ∀ φ ∈ Φ, φ g ≤ φ y
  | [], M => by
    by_cases h : ∃ y, M y
    · obtain ⟨y0, hy0⟩ := h
      exact ⟨[y0], fun g hg => by simp at hg; subst hg; exact hy0,
        fun _ _ => ⟨y0, by simp, fun φ hφ => by simp at hφ⟩⟩
    · exact ⟨[], fun g hg => by simp at hg, fun y hy => absurd ⟨y, hy⟩ h⟩
  | φ :: Φ, M => by
    obtain ⟨V0, hV0M, hV0⟩ := dickson Φ M
    have slice : ∀ v : Nat, ∃ W : List X, (∀ g ∈ W, M g ∧ φ g = v) ∧
        ∀ y, (M y ∧ φ y = v) → ∃ g ∈ W, ∀ ψ ∈ Φ, ψ g ≤ ψ y :=
      fun v => dickson Φ (fun y => M y ∧ φ y = v)
    obtain ⟨F, hF⟩ := Classical.axiomOfChoice slice
    refine ⟨V0 ++ (List.range ((V0.map φ).sum + 1)).flatMap F, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact hV0M g hg
      · obtain ⟨v, _, hgv⟩ := List.mem_flatMap.mp hg
        exact ((hF v).1 g hgv).1
    · intro y hy
      obtain ⟨g, hgV, hgle⟩ := hV0 y hy
      by_cases hφ : φ g ≤ φ y
      · refine ⟨g, List.mem_append.mpr (Or.inl hgV), fun ψ hψ => ?_⟩
        rcases List.mem_cons.mp hψ with e | hψ
        · subst e; exact hφ
        · exact hgle ψ hψ
      · have hA : φ g ≤ (V0.map φ).sum := le_sum_map φ hgV
        obtain ⟨w, hwW, hwle⟩ := (hF (φ y)).2 y ⟨hy, rfl⟩
        refine ⟨w, List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
          ⟨φ y, List.mem_range.mpr (by omega), hwW⟩)), fun ψ hψ => ?_⟩
        rcases List.mem_cons.mp hψ with e | hψ
        · rw [e]; exact Nat.le_of_eq ((hF (φ y)).1 w hwW).2
        · exact hwle ψ hψ

/-- Positive and negative parts of all coordinates. -/
def parts (r : Nat) : List (Vec r → Nat) :=
  (coords r).flatMap fun i => [fun y => (max (y i) 0).natAbs, fun y => (min (y i) 0).natAbs]

theorem conf_of_parts {r : Nat} {g y : Vec r} (h : ∀ φ ∈ parts r, φ g ≤ φ y) : Conf g y := by
  intro i
  have h1 : (max (g i) 0).natAbs ≤ (max (y i) 0).natAbs :=
    h (fun y => (max (y i) 0).natAbs) (List.mem_flatMap.mpr ⟨i, mem_coords i, by simp⟩)
  have h2 : (min (g i) 0).natAbs ≤ (min (y i) 0).natAbs :=
    h (fun y => (min (y i) 0).natAbs) (List.mem_flatMap.mpr ⟨i, mem_coords i, by simp⟩)
  omega

/-! ## Conformal decomposition -/

theorem smul_succ {r : Nat} (k : Nat) (g : Vec r) (i : Fin r) :
    smul (k + 1) g i = smul k g i + g i := by
  simp [smul, Int.add_mul]

theorem smul_mem {r : Nat} {L : Vec r → Prop} (hL : IsSubgroup L) {g : Vec r} (hg : L g) :
    ∀ k : Nat, L (smul k g)
  | 0 => by
    have e : smul 0 g = fun _ => 0 := by funext i; simp [smul]
    rw [e]; exact hL.zero
  | k + 1 => by
    have e : smul (k + 1) g = fun i => smul k g i + g i := by funext i; exact smul_succ k g i
    rw [e]; exact hL.add (smul_mem hL hg k) hg

theorem smul_inj {r : Nat} {g : Vec r} (hg : ∃ i, g i ≠ 0) {a b : Nat}
    (h : smul a g = smul b g) : a = b := by
  obtain ⟨i, hi⟩ := hg
  have h1 : (a : Int) * g i = (b : Int) * g i := congrFun h i
  have h2 := Int.eq_of_mul_eq_mul_right hi h1
  omega

/-- `y` is a conformal sum of elements of `V` with multiplicities `cnt`. -/
def Dec {r : Nat} (V : List (Vec r)) (y : Vec r) : Prop :=
  ∃ cnt : Vec r → Nat, (∀ g ∈ V, Conf (smul (cnt g) g) y) ∧
    ∀ i, (y i).natAbs ≤ (V.map fun g => cnt g * (g i).natAbs).sum

theorem dec_zero {r : Nat} (V : List (Vec r)) {y : Vec r} (hy : ∀ i, y i = 0) : Dec V y := by
  refine ⟨fun _ => 0, fun g _ i => Or.inl ?_, fun i => ?_⟩
  · simp [smul, hy i]
  · simp [hy i]

theorem decompose {r : Nat} {L : Vec r → Prop} (hL : IsSubgroup L) {V : List (Vec r)}
    (hVL : ∀ g ∈ V, L g) (hVnz : ∀ g ∈ V, ∃ i, g i ≠ 0)
    (hV : ∀ y, L y → (∃ i, y i ≠ 0) → ∃ g ∈ V, Conf g y) :
    ∀ (n : Nat) (y : Vec r), L y → nrm y ≤ n → Dec V y := by
  intro n
  induction n with
  | zero =>
    intro y _ hn
    apply dec_zero
    intro i
    have := le_nrm y i
    omega
  | succ n ih =>
    intro y hy hn
    by_cases hz : ∃ i, y i ≠ 0
    · obtain ⟨g0, hg0V, hg0⟩ := hV y hy hz
      obtain ⟨i0, hi0⟩ := hVnz g0 hg0V
      have hy' : L (vsub y g0) := by
        have h : L (fun i => y i + -g0 i) := hL.add hy (hL.neg (hVL g0 hg0V))
        have e : (fun i => y i + -g0 i) = vsub y g0 := by
          funext i; simp only [vsub]; omega
        rw [e] at h; exact h
      have hdec : nrm (vsub y g0) < nrm y := by
        have := sum_map_bump (fun i => (vsub y g0 i).natAbs) (fun i => (y i).natAbs) i0 1
          (coords r) (mem_coords i0)
          (fun i _ => by have := hg0 i; simp only [vsub]; omega)
          (by have := hg0 i0; simp only [vsub]; omega)
        unfold nrm; omega
      obtain ⟨cnt, hconf, hbound⟩ := ih (vsub y g0) hy' (by omega)
      refine ⟨fun g => if g = g0 then cnt g + 1 else cnt g, fun g hg i => ?_, fun i => ?_⟩
      · show (0 ≤ smul (if g = g0 then cnt g + 1 else cnt g) g i ∧
            smul (if g = g0 then cnt g + 1 else cnt g) g i ≤ y i) ∨
          (y i ≤ smul (if g = g0 then cnt g + 1 else cnt g) g i ∧
            smul (if g = g0 then cnt g + 1 else cnt g) g i ≤ 0)
        by_cases hgg : g = g0
        · subst hgg
          rw [if_pos rfl, smul_succ]
          have h1 := hconf _ hg i
          have h2 := hg0 i
          simp only [vsub] at h1
          omega
        · rw [if_neg hgg]
          have h1 := hconf g hg i
          have h2 := hg0 i
          simp only [vsub] at h1
          omega
      · show (y i).natAbs ≤ (V.map fun g => (if g = g0 then cnt g + 1 else cnt g) * (g i).natAbs).sum
        have h1 := hbound i
        have h2 := hg0 i
        have h3 := sum_map_bump (fun g => cnt g * (g i).natAbs)
          (fun g => (if g = g0 then cnt g + 1 else cnt g) * (g i).natAbs) g0 (g0 i).natAbs V hg0V
          (fun g _ => by
            apply Nat.mul_le_mul_right
            split <;> omega)
          (Nat.le_of_eq (by
            show cnt g0 * (g0 i).natAbs + (g0 i).natAbs =
              (if g0 = g0 then cnt g0 + 1 else cnt g0) * (g0 i).natAbs
            rw [if_pos rfl, Nat.add_mul, Nat.one_mul]))
        simp only [vsub] at h1
        omega
    · apply dec_zero
      intro i
      exact Classical.byContradiction fun hne => hz ⟨i, hne⟩

/-! ## Linear bound from the base count -/

theorem key {c t k n : Nat} {G B Y : Int} (hG : 0 < G) (hk : k ≤ c) (hn : c * t + 1 ≤ n)
    (h1 : (n : Int) * G ≤ Y) (h2 : Y ≤ (t : Int) * B) : (k : Int) * G ≤ B := by
  have hk' : (k : Int) ≤ c := Int.ofNat_le.mpr hk
  have hn' : (c : Int) * t + 1 ≤ n := by
    have : ((c * t + 1 : Nat) : Int) ≤ (n : Int) := Int.ofNat_le.mpr hn
    rw [Int.natCast_add, Int.natCast_mul] at this
    exact this
  have e1 : ((c : Int) * t + 1) * G ≤ (n : Int) * G :=
    Int.mul_le_mul_of_nonneg_right hn' (Int.le_of_lt hG)
  have e2 : (k : Int) * G ≤ (c : Int) * G := Int.mul_le_mul_of_nonneg_right hk' (Int.le_of_lt hG)
  have ht : (0 : Int) ≤ t := by omega
  have e3 : (t : Int) * ((k : Int) * G) ≤ (t : Int) * ((c : Int) * G) :=
    Int.mul_le_mul_of_nonneg_left e2 ht
  have e5 : ((c : Int) * t + 1) * G = (t : Int) * ((c : Int) * G) + G := by
    rw [Int.add_mul, Int.one_mul, Int.mul_comm (c : Int) t, Int.mul_assoc]
  have e6 : (t : Int) * (B + 1) = (t : Int) * B + t := by rw [Int.mul_add, Int.mul_one]
  apply Int.not_lt.mp
  intro hlt
  have e4 : (t : Int) * (B + 1) ≤ (t : Int) * ((k : Int) * G) :=
    Int.mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hlt) ht
  omega

/-- If a multiple `n • g` with `n > c t` sits conformally below a vector feasible at scale `t`,
then `0, g, …, c g` are all feasible at scale one. -/
theorem multiples_feasible {r : Nat} {L : Vec r → Prop} (hL : IsSubgroup L) {b : Fin r → Nat}
    {c t n : Nat} {g y : Vec r} (hgL : L g) (hn : c * t + 1 ≤ n) (hconf : Conf (smul n g) y)
    (hy : ∀ i, y i ≤ ((t * b i : Nat) : Int)) : ∀ k, k ≤ c → Feas L b 1 (smul k g) := by
  intro k hk
  refine ⟨smul_mem hL hgL k, fun i => ?_⟩
  show (k : Int) * g i ≤ ((1 * b i : Nat) : Int)
  rw [Nat.one_mul]
  by_cases hgi : 0 < g i
  · have hpos : 0 < (n : Int) * g i := Int.mul_pos (by omega) hgi
    have h1 : (n : Int) * g i ≤ y i := by
      have := hconf i
      simp only [smul] at this
      omega
    have h2 : y i ≤ (t : Int) * (b i : Int) := by
      have := hy i
      rw [Int.natCast_mul] at this
      exact this
    exact key hgi hk hn h1 h2
  · have h3 : (k : Int) * g i ≤ (k : Int) * 0 :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_zero] at h3
    omega

/-- Every vector feasible at scale `t` has coordinates at most `t c W` in absolute value,
where `W` depends only on `L`. -/
theorem linear_bound {r : Nat} {L : Vec r → Prop} (hL : IsSubgroup L) :
    ∃ W : Nat, ∀ (b : Fin r → Nat) (c t : Nat), CountOf (Feas L b 1) c →
      ∀ y, Feas L b t y → ∀ i, (y i).natAbs ≤ t * (c * W) := by
  obtain ⟨V, hVM, hV⟩ := dickson (parts r) (fun y => L y ∧ ∃ i, y i ≠ 0)
  have hVL : ∀ g ∈ V, L g := fun g hg => (hVM g hg).1
  have hVnz : ∀ g ∈ V, ∃ i, g i ≠ 0 := fun g hg => (hVM g hg).2
  have hV' : ∀ y, L y → (∃ i, y i ≠ 0) → ∃ g ∈ V, Conf g y := by
    intro y hy hz
    obtain ⟨g, hgV, hle⟩ := hV y ⟨hy, hz⟩
    exact ⟨g, hgV, conf_of_parts hle⟩
  refine ⟨(V.map nrm).sum, fun b c t hc y hy i => ?_⟩
  obtain ⟨cnt, hconf, hbound⟩ := decompose hL hVL hVnz hV' (nrm y) y hy.1 (Nat.le_refl _)
  have hcnt : ∀ g ∈ V, cnt g ≤ c * t := by
    intro g hg
    rcases Nat.lt_or_ge (c * t) (cnt g) with hlt | hle
    · exact (not_many hc (fun k => smul k g) (fun a b h => smul_inj (hVnz g hg) h)
        (multiples_feasible hL (hVL g hg) hlt (hconf g hg) hy.2)).elim
    · exact hle
  calc (y i).natAbs ≤ (V.map fun g => cnt g * (g i).natAbs).sum := hbound i
    _ ≤ (V.map fun g => (c * t) * nrm g).sum :=
        sum_map_le _ _ V (fun g hg => Nat.mul_le_mul (hcnt g hg) (le_nrm g i))
    _ = (c * t) * (V.map nrm).sum := sum_map_mul_left _ _ V
    _ = t * (c * (V.map nrm).sum) := by rw [Nat.mul_comm c t, Nat.mul_assoc]

/-! ## Clipping and finitely many laws -/

theorem clip_equiv {r : Nat} {L : Vec r → Prop} {b : Fin r → Nat} {K : Nat}
    (hK : ∀ t y, Feas L b t y → ∀ i, (y i).natAbs ≤ t * K) (t : Nat) (y : Vec r) :
    Feas L b t y ↔ Feas L (fun i => min (b i) K) t y := by
  constructor
  · intro hy
    refine ⟨hy.1, fun i => ?_⟩
    have h1 := hy.2 i
    have h2 := hK t y hy i
    show y i ≤ ((t * min (b i) K : Nat) : Int)
    rcases Nat.le_total (b i) K with h | h
    · rw [Nat.min_eq_left h]; exact h1
    · rw [Nat.min_eq_right h]
      omega
  · intro hy
    refine ⟨hy.1, fun i => ?_⟩
    have h1 : y i ≤ ((t * min (b i) K : Nat) : Int) := hy.2 i
    have h2 : t * min (b i) K ≤ t * b i := Nat.mul_le_mul_left t (Nat.min_le_left _ _)
    have h3 : ((t * min (b i) K : Nat) : Int) ≤ ((t * b i : Nat) : Int) := Int.ofNat_le.mpr h2
    omega

theorem feas_finite {r : Nat} {L : Vec r → Prop} {b : Fin r → Nat} {t K : Nat}
    (hK : ∀ y, Feas L b t y → ∀ i, (y i).natAbs ≤ t * K) : ∃ k, CountOf (Feas L b t) k :=
  count_of_subset (funs (ints (t * K)) r) _
    (fun y hy => mem_funs _ r y (fun i => mem_ints (hK y hy i)))

/-- The count function of a right-hand side (zero where no finite count exists). -/
noncomputable def law {r : Nat} (L : Vec r → Prop) (b : Fin r → Nat) (t : Nat) : Nat :=
  if h : ∃ k, CountOf (Feas L b t) k then Classical.choose h else 0

theorem law_spec {r : Nat} {L : Vec r → Prop} {b : Fin r → Nat} {t : Nat}
    (h : ∃ k, CountOf (Feas L b t) k) : CountOf (Feas L b t) (law L b t) := by
  unfold law
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- **Finitely many count laws** for a fixed subgroup and a fixed base count `c`. -/
theorem finite_laws {r : Nat} {L : Vec r → Prop} (hL : IsSubgroup L) (c : Nat) :
    ∃ laws : List (Nat → Nat), ∀ b : Fin r → Nat, CountOf (Feas L b 1) c →
      ∃ F ∈ laws, ∀ t, CountOf (Feas L b t) (F t) := by
  obtain ⟨W, hW⟩ := linear_bound hL
  refine ⟨(funs (List.range (c * W + 1)) r).map (law L), fun b hc => ?_⟩
  have hK : ∀ t y, Feas L b t y → ∀ i, (y i).natAbs ≤ t * (c * W) :=
    fun t y hy i => hW b c t hc y hy i
  refine ⟨law L (fun i => min (b i) (c * W)), List.mem_map.mpr ⟨_, mem_funs _ r _
    (fun i => List.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right _ _))), rfl⟩,
    fun t => ?_⟩
  have equiv := clip_equiv hK t
  have fin : ∃ k, CountOf (Feas L (fun i => min (b i) (c * W)) t) k := by
    obtain ⟨k, hk⟩ := feas_finite (hK t)
    exact ⟨k, hk.congr equiv⟩
  exact (law_spec fin).congr (fun y => (equiv y).symm)

/-! ## Matrices with entries in `{-2,…,2}` -/

/-- `Σ_j a j * x j`. -/
def dot {m : Nat} (a x : Fin m → Int) : Int := ((coords m).map fun j => a j * x j).sum

/-- The image lattice `A ℤ^m`. -/
def image {m r : Nat} (A : Fin r → Fin m → Int) (y : Vec r) : Prop :=
  ∃ x : Fin m → Int, ∀ i, y i = dot (A i) x

theorem sum_map_add' {X : Type} (f g : X → Int) :
    ∀ (l : List X), (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, sum_map_add' f g l]
    omega

theorem sum_map_neg' {X : Type} (f : X → Int) :
    ∀ (l : List X), (l.map fun x => -f x).sum = -(l.map f).sum
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, sum_map_neg' f l]
    omega

theorem sum_map_zero' {X : Type} : ∀ (l : List X), (l.map fun _ => (0 : Int)).sum = 0
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, sum_map_zero' l]
    omega

theorem image_subgroup {m r : Nat} (A : Fin r → Fin m → Int) : IsSubgroup (image A) where
  zero := ⟨fun _ => 0, fun i => by
    show (0 : Int) = dot (A i) (fun _ => 0)
    simp only [dot, Int.mul_zero]
    exact (sum_map_zero' _).symm⟩
  add := by
    intro y z hy hz
    obtain ⟨x, hx⟩ := hy
    obtain ⟨x', hx'⟩ := hz
    refine ⟨fun j => x j + x' j, fun i => ?_⟩
    show y i + z i = dot (A i) (fun j => x j + x' j)
    rw [hx i, hx' i]
    simp only [dot, Int.mul_add]
    exact (sum_map_add' _ _ _).symm
  neg := by
    intro y hy
    obtain ⟨x, hx⟩ := hy
    refine ⟨fun j => -x j, fun i => ?_⟩
    show -y i = dot (A i) (fun j => -x j)
    rw [hx i]
    simp only [dot, Int.mul_neg]
    exact (sum_map_neg' _ _).symm

/-- **Finitely many count laws for matrices**, entries bounded by any `E`. For fixed `E`,
`m`, `r` and base count `c`, as `A` ranges over `r × m` integer matrices with entries of
absolute value at most `E` and `b` over `ℕ^r`, the count functions of distinct attainable
slack vectors form a finite list. -/
theorem matrix_finite_laws_bounded (E m r c : Nat) :
    ∃ laws : List (Nat → Nat), ∀ A : Fin r → Fin m → Int, (∀ i j, (A i j).natAbs ≤ E) →
      ∀ b : Fin r → Nat, CountOf (Feas (image A) b 1) c →
        ∃ F ∈ laws, ∀ t, CountOf (Feas (image A) b t) (F t) := by
  have each := fun A : Fin r → Fin m → Int => finite_laws (image_subgroup A) c
  obtain ⟨G, hG⟩ := Classical.axiomOfChoice each
  refine ⟨(funs (funs (ints E) m) r).flatMap G, fun A hA b hc => ?_⟩
  obtain ⟨F, hF, hlaw⟩ := hG A b hc
  exact ⟨F, List.mem_flatMap.mpr ⟨A, mem_funs _ r A (fun i => mem_funs _ m (A i)
    (fun j => mem_ints (hA i j))), hF⟩, hlaw⟩

theorem natAbs_le_two {v : Int} (h : -2 ≤ v ∧ v ≤ 2) : v.natAbs ≤ 2 := by omega

/-- **Finitely many count laws for matrices** with entries in `{-2,…,2}` (fixed `m`, `r`). -/
theorem matrix_finite_laws (m r c : Nat) :
    ∃ laws : List (Nat → Nat), ∀ A : Fin r → Fin m → Int, (∀ i j, -2 ≤ A i j ∧ A i j ≤ 2) →
      ∀ b : Fin r → Nat, CountOf (Feas (image A) b 1) c →
        ∃ F ∈ laws, ∀ t, CountOf (Feas (image A) b t) (F t) := by
  obtain ⟨laws, hlaws⟩ := matrix_finite_laws_bounded 2 m r c
  exact ⟨laws, fun A hA => hlaws A (fun i j => natAbs_le_two (hA i j))⟩

/-! ## Removing the number of rows

Equal rows of `A` give equal coordinates of `A x`, so only the set of rows matters, with
the smallest right-hand side among equal rows. Every row lies in the fixed list
`rows E m` of `(2E+1)^m` admissible rows, so each `(A, b)` with any number of rows has the same
count law as a matrix with exactly `(rows E m).length` rows (a zero row where a row is
absent). -/

/-- A minimiser of a natural-valued function on a nonempty set. -/
theorem exists_min {β : Type} (P : β → Prop) (f : β → Nat) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ x', P x' → f x ≤ f x' := by
  apply Classical.byContradiction
  intro hno
  have all : ∀ n, ∀ x, P x → n ≤ f x := by
    intro n
    induction n with
    | zero => intro x _; exact Nat.zero_le _
    | succ n ih =>
      intro x hx
      rcases Nat.lt_or_ge n (f x) with hlt | hge
      · exact hlt
      · exact absurd ⟨x, hx, fun x' hx' => by have := ih x' hx'; omega⟩ hno
  obtain ⟨x0, hx0⟩ := h
  have := all (f x0 + 1) x0 hx0
  omega

/-- Counts transfer along a bijection between two predicates. -/
theorem CountOf.bij {α β : Type} {P : α → Prop} {Q : β → Prop} {k : Nat} (f : α → β)
    (g : β → α) (hf : ∀ x, P x → Q (f x)) (hg : ∀ z, Q z → P (g z))
    (hgf : ∀ x, P x → g (f x) = x) (hfg : ∀ z, Q z → f (g z) = z) (hc : CountOf P k) :
    CountOf Q k := by
  obtain ⟨l, nd, mem, len⟩ := hc
  refine ⟨l.map f, ?_, fun z => ⟨fun hz => ?_, fun hz => ?_⟩, by rw [List.length_map, len]⟩
  · show List.Pairwise (· ≠ ·) _
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {a b} ha hb hab heq => hab (by
      have h1 := hgf a ((mem a).mpr ha)
      have h2 := hgf b ((mem b).mpr hb)
      rw [heq] at h1
      exact h1.symm.trans h2)) nd
  · exact List.mem_map.mpr ⟨g z, (mem _).mp (hg z hz), hfg z hz⟩
  · obtain ⟨x, hx, e⟩ := List.mem_map.mp hz
    subst e
    exact hf x ((mem x).mpr hx)

/-- All `(2E+1)^m` rows with entries of absolute value at most `E`. -/
def rows (E m : Nat) : List (Fin m → Int) := funs (ints E) m

/-- Among the rows of `A` equal to `row`, one with the smallest right-hand side. -/
noncomputable def pick {m r : Nat} (A : Fin r → Fin m → Int) (b : Fin r → Nat)
    (row : Fin m → Int) (h : ∃ i, A i = row) : Fin r :=
  Classical.choose (exists_min (fun i => A i = row) b h)

theorem pick_spec {m r : Nat} (A : Fin r → Fin m → Int) (b : Fin r → Nat)
    (row : Fin m → Int) (h : ∃ i, A i = row) :
    A (pick A b row h) = row ∧ ∀ i', A i' = row → b (pick A b row h) ≤ b i' :=
  Classical.choose_spec (exists_min (fun i => A i = row) b h)

/-- Deduplicated matrix: row `j` of `rows m` if `A` has it, else the zero row. -/
noncomputable def redA (E : Nat) {m r : Nat} (A : Fin r → Fin m → Int) (b : Fin r → Nat) :
    Fin (rows E m).length → Fin m → Int := fun j =>
  if h : ∃ i, A i = (rows E m).get j then A (pick A b _ h) else fun _ => 0

/-- Deduplicated right-hand side: the minimum of `b` over the equal rows. -/
noncomputable def redB (E : Nat) {m r : Nat} (A : Fin r → Fin m → Int) (b : Fin r → Nat) :
    Fin (rows E m).length → Nat := fun j =>
  if h : ∃ i, A i = (rows E m).get j then b (pick A b _ h) else 0

/-- The coordinate map from `A x` to the deduplicated slack vector. -/
noncomputable def fwd (E : Nat) {m r : Nat} (A : Fin r → Fin m → Int) (b : Fin r → Nat) (y : Vec r) :
    Vec (rows E m).length := fun j =>
  if h : ∃ i, A i = (rows E m).get j then y (pick A b _ h) else 0

theorem dot_zero_left {m : Nat} (x : Fin m → Int) : dot (fun _ => 0) x = 0 := by
  simp only [dot, Int.zero_mul]
  exact sum_map_zero' _

theorem redA_small {E m r : Nat} (A : Fin r → Fin m → Int) (b : Fin r → Nat)
    (hA : ∀ i j, (A i j).natAbs ≤ E) : ∀ j k, (redA E A b j k).natAbs ≤ E := by
  intro j k
  show ((if h : ∃ i, A i = (rows E m).get j then A (pick A b _ h) else fun _ => 0) k).natAbs ≤ E
  by_cases h : ∃ i, A i = (rows E m).get j
  · rw [dif_pos h]; exact hA _ k
  · rw [dif_neg h]
    show (0 : Int).natAbs ≤ E
    omega

/-- The count of distinct slack vectors is the same for `(A, b)` and for its
deduplication, at every scale. -/
theorem reduce_rows {E m r : Nat} (A : Fin r → Fin m → Int) (b : Fin r → Nat)
    (jdx : Fin r → Fin (rows E m).length) (hjdx : ∀ i, (rows E m).get (jdx i) = A i) (t k : Nat) :
    CountOf (Feas (image A) b t) k ↔ CountOf (Feas (image (redA E A b)) (redB E A b) t) k := by
  have hred : ∀ p, redA E A b (jdx p) = A p := by
    intro p
    have h : ∃ i, A i = (rows E m).get (jdx p) := ⟨p, (hjdx p).symm⟩
    show (if h : ∃ i, A i = (rows E m).get (jdx p) then A (pick A b _ h) else fun _ => 0) = A p
    rw [dif_pos h]
    exact (pick_spec A b _ h).1.trans (hjdx p)
  have hF : ∀ y, Feas (image A) b t y →
      Feas (image (redA E A b)) (redB E A b) t (fwd E A b y) := by
    intro y hy
    obtain ⟨⟨x, hx⟩, hle⟩ := hy
    refine ⟨⟨x, fun j => ?_⟩, fun j => ?_⟩
    · show (if h : ∃ i, A i = (rows E m).get j then y (pick A b _ h) else 0) =
        dot (if h : ∃ i, A i = (rows E m).get j then A (pick A b _ h) else fun _ => 0) x
      by_cases h : ∃ i, A i = (rows E m).get j
      · rw [dif_pos h, dif_pos h]; exact hx _
      · rw [dif_neg h, dif_neg h, dot_zero_left]
    · show (if h : ∃ i, A i = (rows E m).get j then y (pick A b _ h) else 0) ≤
        ((t * (if h : ∃ i, A i = (rows E m).get j then b (pick A b _ h) else 0) : Nat) : Int)
      by_cases h : ∃ i, A i = (rows E m).get j
      · rw [dif_pos h, dif_pos h]; exact hle _
      · rw [dif_neg h, dif_neg h]
        show (0 : Int) ≤ ((t * 0 : Nat) : Int)
        omega
  have hG : ∀ z, Feas (image (redA E A b)) (redB E A b) t z →
      Feas (image A) b t (fun i => z (jdx i)) := by
    intro z hz
    obtain ⟨⟨x, hx⟩, hle⟩ := hz
    refine ⟨⟨x, fun i => ?_⟩, fun i => ?_⟩
    · show z (jdx i) = dot (A i) x
      rw [hx (jdx i), hred i]
    · show z (jdx i) ≤ ((t * b i : Nat) : Int)
      have h : ∃ i', A i' = (rows E m).get (jdx i) := ⟨i, (hjdx i).symm⟩
      have h1 : z (jdx i) ≤ ((t * redB E A b (jdx i) : Nat) : Int) := hle (jdx i)
      have h2 : redB E A b (jdx i) = b (pick A b _ h) := by
        show (if h : ∃ i', A i' = (rows E m).get (jdx i) then b (pick A b _ h) else 0) = _
        rw [dif_pos h]
      have h3 : b (pick A b _ h) ≤ b i := (pick_spec A b _ h).2 i (hjdx i).symm
      have h4 : t * redB E A b (jdx i) ≤ t * b i := by rw [h2]; exact Nat.mul_le_mul_left t h3
      have h5 : ((t * redB E A b (jdx i) : Nat) : Int) ≤ ((t * b i : Nat) : Int) :=
        Int.ofNat_le.mpr h4
      omega
  have hgf : ∀ y, Feas (image A) b t y → (fun i => fwd E A b y (jdx i)) = y := by
    intro y hy
    obtain ⟨⟨x, hx⟩, _⟩ := hy
    funext i
    have h : ∃ i', A i' = (rows E m).get (jdx i) := ⟨i, (hjdx i).symm⟩
    show (if h : ∃ i', A i' = (rows E m).get (jdx i) then y (pick A b _ h) else 0) = y i
    rw [dif_pos h, hx (pick A b _ h), hx i, (pick_spec A b _ h).1, hjdx i]
  have hfg : ∀ z, Feas (image (redA E A b)) (redB E A b) t z → fwd E A b (fun i => z (jdx i)) = z := by
    intro z hz
    obtain ⟨⟨x, hx⟩, _⟩ := hz
    funext j
    show (if h : ∃ i, A i = (rows E m).get j then z (jdx (pick A b _ h)) else 0) = z j
    by_cases h : ∃ i, A i = (rows E m).get j
    · rw [dif_pos h, hx (jdx (pick A b _ h)), hx j, hred]
      show dot (A (pick A b _ h)) x =
        dot (if h : ∃ i, A i = (rows E m).get j then A (pick A b _ h) else fun _ => 0) x
      rw [dif_pos h]
    · rw [dif_neg h, hx j]
      show 0 = dot (if h : ∃ i, A i = (rows E m).get j then A (pick A b _ h) else fun _ => 0) x
      rw [dif_neg h, dot_zero_left]
  constructor
  · exact CountOf.bij (fwd E A b) (fun z i => z (jdx i)) hF hG hgf hfg
  · exact CountOf.bij (fun z i => z (jdx i)) (fwd E A b) hG hF hfg hgf

/-- **Finitely many count laws, any number of rows**, entries bounded by `E`. For fixed
`E`, `m` and base count `c`, as `r`, the `r × m` matrix `A` with entries of absolute value
at most `E` and `b ∈ ℕ^r` all vary, the count functions
`t ↦ #{A x : x ∈ ℤ^m, A x ≤ t b}` (distinct vectors) form a finite list. -/
theorem all_rows_finite_laws_bounded (E m c : Nat) :
    ∃ laws : List (Nat → Nat), ∀ (r : Nat) (A : Fin r → Fin m → Int),
      (∀ i j, (A i j).natAbs ≤ E) → ∀ b : Fin r → Nat, CountOf (Feas (image A) b 1) c →
        ∃ F ∈ laws, ∀ t, CountOf (Feas (image A) b t) (F t) := by
  obtain ⟨laws, hlaws⟩ := matrix_finite_laws_bounded E m (rows E m).length c
  refine ⟨laws, fun r A hA b hc => ?_⟩
  obtain ⟨jdx, hjdx⟩ := Classical.axiomOfChoice (fun i : Fin r =>
    List.get_of_mem (mem_funs (ints E) m (A i) (fun j => mem_ints (hA i j))))
  obtain ⟨F, hF, hlaw⟩ := hlaws (redA E A b) (redA_small A b hA) (redB E A b)
    ((reduce_rows A b jdx hjdx 1 c).mp hc)
  exact ⟨F, hF, fun t => (reduce_rows A b jdx hjdx t (F t)).mpr (hlaw t)⟩

/-- **Finitely many count laws, any number of rows**, entries in `{-2,…,2}`, `b ≥ 0`. -/
theorem all_rows_finite_laws (m c : Nat) :
    ∃ laws : List (Nat → Nat), ∀ (r : Nat) (A : Fin r → Fin m → Int),
      (∀ i j, -2 ≤ A i j ∧ A i j ≤ 2) → ∀ b : Fin r → Nat, CountOf (Feas (image A) b 1) c →
        ∃ F ∈ laws, ∀ t, CountOf (Feas (image A) b t) (F t) := by
  obtain ⟨laws, hlaws⟩ := all_rows_finite_laws_bounded 2 m c
  exact ⟨laws, fun r A hA => hlaws r A (fun i j => natAbs_le_two (hA i j))⟩

/-! ## Integral right-hand sides of any sign

For `b ∈ ℤ^r` and a positive base count, translate by a point `y₀` feasible at scale one:
`y ↦ y - t y₀` identifies the scale-`t` sets for `b` and for the nonnegative `b - y₀`. -/

/-- Attainable slack vectors for an integral right-hand side of any sign. -/
def FeasZ {r : Nat} (L : Vec r → Prop) (b : Fin r → Int) (t : Nat) (y : Vec r) : Prop :=
  L y ∧ ∀ i, y i ≤ (t : Int) * b i

theorem recenter {r : Nat} {L : Vec r → Prop} (hL : IsSubgroup L) {b : Fin r → Int}
    {y0 : Vec r} (h0 : FeasZ L b 1 y0) (t k : Nat) :
    CountOf (FeasZ L b t) k ↔ CountOf (Feas L (fun i => (b i - y0 i).toNat) t) k := by
  have hs : L (smul t y0) := smul_mem hL h0.1 t
  have hns : L (fun i => -smul t y0 i) := hL.neg hs
  have key : ∀ i, ((t * (b i - y0 i).toNat : Nat) : Int) = (t : Int) * b i - smul t y0 i := by
    intro i
    have h1 : y0 i ≤ ((1 : Nat) : Int) * b i := h0.2 i
    have h2 : ((b i - y0 i).toNat : Int) = b i - y0 i := Int.toNat_of_nonneg (by omega)
    rw [Int.natCast_mul, h2, Int.mul_sub]
    rfl
  have hF : ∀ y, FeasZ L b t y →
      Feas L (fun i => (b i - y0 i).toNat) t (fun i => y i + -smul t y0 i) := by
    intro y hy
    refine ⟨hL.add hy.1 hns, fun i => ?_⟩
    show y i + -smul t y0 i ≤ ((t * (b i - y0 i).toNat : Nat) : Int)
    rw [key i]
    have := hy.2 i
    omega
  have hG : ∀ z, Feas L (fun i => (b i - y0 i).toNat) t z →
      FeasZ L b t (fun i => z i + smul t y0 i) := by
    intro z hz
    refine ⟨hL.add hz.1 hs, fun i => ?_⟩
    show z i + smul t y0 i ≤ (t : Int) * b i
    have h1 : z i ≤ ((t * (b i - y0 i).toNat : Nat) : Int) := hz.2 i
    rw [key i] at h1
    omega
  have hgf : ∀ y, FeasZ L b t y →
      (fun i => (fun i => y i + -smul t y0 i) i + smul t y0 i) = y := by
    intro y _
    funext i
    show y i + -smul t y0 i + smul t y0 i = y i
    omega
  have hfg : ∀ z, Feas L (fun i => (b i - y0 i).toNat) t z →
      (fun i => (fun i => z i + smul t y0 i) i + -smul t y0 i) = z := by
    intro z _
    funext i
    show z i + smul t y0 i + -smul t y0 i = z i
    omega
  constructor
  · exact CountOf.bij (fun y i => y i + -smul t y0 i) (fun z i => z i + smul t y0 i)
      hF hG hgf hfg
  · exact CountOf.bij (fun z i => z i + smul t y0 i) (fun y i => y i + -smul t y0 i)
      hG hF hfg hgf

theorem exists_of_count {α : Type} {P : α → Prop} {c : Nat} (hc : CountOf P c) (hc0 : 0 < c) :
    ∃ y, P y := by
  obtain ⟨l, _, mem, len⟩ := hc
  cases l with
  | nil => rw [List.length_nil] at len; omega
  | cons y _ => exact ⟨y, (mem y).mpr (by simp)⟩

/-- Finitely many count laws for a fixed subgroup, integral right-hand sides of any sign,
positive base count. -/
theorem finite_laws_int {r : Nat} {L : Vec r → Prop} (hL : IsSubgroup L) (c : Nat)
    (hc0 : 0 < c) :
    ∃ laws : List (Nat → Nat), ∀ b : Fin r → Int, CountOf (FeasZ L b 1) c →
      ∃ F ∈ laws, ∀ t, CountOf (FeasZ L b t) (F t) := by
  obtain ⟨laws, hlaws⟩ := finite_laws hL c
  refine ⟨laws, fun b hc => ?_⟩
  obtain ⟨y0, h0⟩ := exists_of_count hc hc0
  obtain ⟨F, hF, hlaw⟩ := hlaws _ ((recenter hL h0 1 c).mp hc)
  exact ⟨F, hF, fun t => (recenter hL h0 t (F t)).mpr (hlaw t)⟩

/-- **Main endpoint, general entry bound.** Fix `E`, the number `m` of lattice steps and a
positive base count `c`. As the number of rows `r`, the matrix `A` with entries of absolute
value at most `E` and the integral right-hand side `b` (any signs) vary, the count functions
`t ↦ #{A x : x ∈ ℤ^m, A x ≤ t b}` (distinct vectors, all scales `t ≥ 0`) with value `c`
at `t = 1` form a finite list. -/
theorem int_rhs_finite_laws_bounded (E m c : Nat) (hc0 : 0 < c) :
    ∃ laws : List (Nat → Nat), ∀ (r : Nat) (A : Fin r → Fin m → Int),
      (∀ i j, (A i j).natAbs ≤ E) → ∀ b : Fin r → Int,
        CountOf (FeasZ (image A) b 1) c →
          ∃ F ∈ laws, ∀ t, CountOf (FeasZ (image A) b t) (F t) := by
  obtain ⟨laws, hlaws⟩ := all_rows_finite_laws_bounded E m c
  refine ⟨laws, fun r A hA b hc => ?_⟩
  obtain ⟨y0, h0⟩ := exists_of_count hc hc0
  obtain ⟨F, hF, hlaw⟩ := hlaws r A hA _ ((recenter (image_subgroup A) h0 1 c).mp hc)
  exact ⟨F, hF, fun t => (recenter (image_subgroup A) h0 t (F t)).mpr (hlaw t)⟩

/-- **Main endpoint.** Fix the number `m` of lattice steps and a positive base count `c`.
As the number of rows `r`, the matrix `A` with entries in `{-2,…,2}` and the integral
right-hand side `b` (any signs) vary, the count functions
`t ↦ #{A x : x ∈ ℤ^m, A x ≤ t b}` (distinct vectors, all scales `t ≥ 0`) with value `c`
at `t = 1` form a finite list. -/
theorem int_rhs_finite_laws (m c : Nat) (hc0 : 0 < c) :
    ∃ laws : List (Nat → Nat), ∀ (r : Nat) (A : Fin r → Fin m → Int),
      (∀ i j, -2 ≤ A i j ∧ A i j ≤ 2) → ∀ b : Fin r → Int,
        CountOf (FeasZ (image A) b 1) c →
          ∃ F ∈ laws, ∀ t, CountOf (FeasZ (image A) b t) (F t) := by
  obtain ⟨laws, hlaws⟩ := int_rhs_finite_laws_bounded 2 m c hc0
  exact ⟨laws, fun r A hA => hlaws r A (fun i j => natAbs_le_two (hA i j))⟩

/-! ## Link to the all-rank library's counting predicate -/

/-- Same definition as `HiveEhrhart.HasCount` in the all-rank library (a type with a
duplicate-free complete list of the given length). -/
def HasCount (α : Type) (size : Nat) : Prop :=
  ∃ points : List α, points.Nodup ∧ (∀ x, x ∈ points) ∧ points.length = size

theorem lift_list {α : Type} {P : α → Prop} : ∀ (l : List α), l.Nodup → (∀ x ∈ l, P x) →
    ∃ points : List {x // P x}, points.Nodup ∧ (∀ p : {x // P x}, p ∈ points ↔ p.val ∈ l) ∧
      points.length = l.length
  | [], _, _ => ⟨[], List.nodup_nil, fun p => by simp, rfl⟩
  | a :: l, nd, h => by
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    obtain ⟨pts, pnd, pmem, plen⟩ := lift_list l tail (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨⟨a, h a (by simp)⟩ :: pts, List.nodup_cons.mpr ⟨fun hm => fresh ((pmem _).mp hm), pnd⟩,
      fun p => ?_, by simp [plen]⟩
    constructor
    · intro hp
      rcases List.mem_cons.mp hp with e | e
      · exact List.mem_cons.mpr (Or.inl (congrArg Subtype.val e))
      · exact List.mem_cons.mpr (Or.inr ((pmem p).mp e))
    · intro hp
      rcases List.mem_cons.mp hp with e | e
      · exact List.mem_cons.mpr (Or.inl (Subtype.ext e))
      · exact List.mem_cons.mpr (Or.inr ((pmem p).mpr e))

/-- `CountOf P k` is the library's `HasCount` of the subtype `{x // P x}`. -/
theorem hasCount_iff {α : Type} (P : α → Prop) (k : Nat) :
    HasCount {x // P x} k ↔ CountOf P k := by
  constructor
  · rintro ⟨points, nd, all, len⟩
    refine ⟨points.map Subtype.val, ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, by
      rw [List.length_map, len]⟩
    · show List.Pairwise (· ≠ ·) _
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hab heq => hab (Subtype.ext heq)) nd
    · exact List.mem_map.mpr ⟨⟨x, hx⟩, all _, rfl⟩
    · obtain ⟨p, _, e⟩ := List.mem_map.mp hx
      exact e ▸ p.property
  · rintro ⟨l, nd, mem, len⟩
    obtain ⟨points, pnd, pmem, plen⟩ := lift_list (P := P) l nd (fun x hx => (mem x).mpr hx)
    exact ⟨points, pnd, fun p => (pmem p).mpr ((mem p.val).mp p.property), plen.trans len⟩

end LatticeLaws

#print axioms LatticeLaws.dickson
#print axioms LatticeLaws.linear_bound
#print axioms LatticeLaws.clip_equiv
#print axioms LatticeLaws.finite_laws
#print axioms LatticeLaws.matrix_finite_laws_bounded
#print axioms LatticeLaws.matrix_finite_laws
#print axioms LatticeLaws.reduce_rows
#print axioms LatticeLaws.all_rows_finite_laws_bounded
#print axioms LatticeLaws.all_rows_finite_laws
#print axioms LatticeLaws.recenter
#print axioms LatticeLaws.finite_laws_int
#print axioms LatticeLaws.int_rhs_finite_laws_bounded
#print axioms LatticeLaws.int_rhs_finite_laws
#print axioms LatticeLaws.hasCount_iff
