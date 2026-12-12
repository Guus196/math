import EffLeanMain
import EffLeanSumset
import PolyRows

/-!
# Realize · core: an LR-only induction for KTT 3.3 on actual LR boundaries

Everything here is about the actual ordinary LR stretching function
`f_b(t) = EhrhartCells.signedStretch b t = c^{tν}_{tλ,tμ}` of a `PartitionBoundary n`, in every
rank `n`. No quiver data, no `AxisFunctions`, no three-flag realization.

Reductions proved for actual LR boundaries (all ranks):

* **Fulton** (`c = 1`): `f_b ≡ 1` (existing `GrowthBary.fulton_all_ranks`).
* **Imprimitive dilations** (`dilation_reduces`): if `b = k·b₀` with `k ≥ 2` and `c(b₀) ≥ 1`,
  then `f_b(t) = f_{b₀}(k t)`, every growth exponent of `f_{b₀}` is one of `f_b`, and for
  `c(b) ≥ 2`: `c(b₀) ≥ 2` and `2 c(b₀) ≤ c(b) + 1`, so `c(b₀) < c(b)`.
* **Hive sums** (`HiveSum`, `stretch_le_mul_of_hiveSum`): if the rims of `b₁, b₂` add to the
  rim of `b` and every integral hive of `t·b` is the sum of an integral hive of `t·b₁` and one
  of `t·b₂`, then `f_b(t) ≤ f_{b₁}(t)·f_{b₂}(t)`; together with the hive sumset inequality
  (`EffLean.stretch_split`) `c(b₁) + c(b₂) ≤ c(b) + 1`. An inert summand (`c = 1`) leaves the
  function unchanged and lowers the weight `|ν|`; otherwise both summands have smaller `c`.

`growth_of_irreducible_upto` is the resulting induction on `(c, |ν|)`: for every `D` that is
monotone and split-superadditive, a bound `O(t^{D(c)})` on the **irreducible** boundaries
(`c ≥ 2`, not a proper dilation, not a hive sum of two nonzero boundaries with positive
multiplicity) gives it for every LR boundary with `c ≥ 1`. Consequences:

* `ktt33_iff_irreducible_bounded`: KTT 3.3 ⇔ for every `c ≥ 2` the irreducible boundaries of
  multiplicity `c` have one common growth exponent;
* `minimal_counterexample`: if KTT 3.3 fails, there is a least `c ≥ 2` at which it fails; all
  smaller `c` are bounded, and for every `d` there is an **irreducible** boundary of
  multiplicity `c` without growth exponent `d`, whose `ν` has more than `N` nonzero parts for
  every `N` with `tri (N-1) ≤ d`.
-/

namespace Realize

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays PolynomialGrowth

/-! ## 1. Growth exponents -/

theorem growth_of_le {f g : Nat → Nat} {d : Nat} (le : ∀ t, f t ≤ g t)
    (h : LeanCycles.GrowthDegree g d) : LeanCycles.GrowthDegree f d := by
  obtain ⟨C, M, bound⟩ := h
  exact ⟨C, M, fun t ht => Nat.le_trans (le t) (bound t ht)⟩

theorem growth_mul {f g h : Nat → Nat} {d e : Nat} (le : ∀ t, f t ≤ g t * h t)
    (hg : LeanCycles.GrowthDegree g d) (hh : LeanCycles.GrowthDegree h e) :
    LeanCycles.GrowthDegree f (d + e) := by
  obtain ⟨C, M, bg⟩ := hg
  obtain ⟨C', M', bh⟩ := hh
  refine ⟨C * C', M + M', fun t ht => ?_⟩
  have h1 := bg t (by omega)
  have h2 := bh t (by omega)
  have e1 : C * t ^ d * (C' * t ^ e) = C * C' * t ^ (d + e) := by
    rw [Nat.pow_add, Nat.mul_assoc C (t ^ d), Nat.mul_left_comm (t ^ d) C' (t ^ e),
      ← Nat.mul_assoc C C' (t ^ d * t ^ e)]
  calc f t ≤ g t * h t := le t
    _ ≤ C * t ^ d * (C' * t ^ e) := Nat.mul_le_mul h1 h2
    _ = C * C' * t ^ (d + e) := e1

theorem growth_dilate {f : Nat → Nat} {d : Nat} (k : Nat) (hk : 1 ≤ k)
    (h : LeanCycles.GrowthDegree f d) : LeanCycles.GrowthDegree (fun t => f (t * k)) d := by
  obtain ⟨C, M, bound⟩ := h
  refine ⟨C * k ^ d, M, fun t ht => ?_⟩
  have big : M ≤ t * k := by
    have : t * 1 ≤ t * k := Nat.mul_le_mul_left t hk
    omega
  have e1 : C * (t * k) ^ d = C * k ^ d * t ^ d := by
    rw [Nat.mul_pow, Nat.mul_assoc C (k ^ d) (t ^ d), Nat.mul_comm (k ^ d) (t ^ d)]
  show f (t * k) ≤ C * k ^ d * t ^ d
  rw [← e1]
  exact bound (t * k) big

/-! ## 2. Dilations -/

theorem partition_ext {n : Nat} {p q : HiveFlowTransport.Partition n} (h : ∀ k, p.part k = q.part k) : p = q := by
  cases p
  cases q
  simp only [HiveFlowTransport.Partition.mk.injEq]
  funext k
  exact h k

theorem boundary_ext {n : Nat} {b c : PartitionBoundary n} (hl : b.lambda = c.lambda)
    (hm : b.mu = c.mu) (hn : b.nu = c.nu) : b = c := by
  cases b
  cases c
  simp only [PartitionBoundary.mk.injEq]
  exact ⟨hl, hm, hn⟩

theorem partition_scale_scale {n : Nat} (k t : Nat) (p : HiveFlowTransport.Partition n) :
    (p.scale k).scale t = p.scale (t * k) :=
  partition_ext (fun i => (Nat.mul_assoc t k (p.part i)).symm)

theorem boundary_scale_scale {n : Nat} (k t : Nat) (b : PartitionBoundary n) :
    (b.scale k).scale t = b.scale (t * k) :=
  boundary_ext (partition_scale_scale k t b.lambda) (partition_scale_scale k t b.mu)
    (partition_scale_scale k t b.nu)

/-- `f_{k·b}(t) = f_b(t·k)`. -/
theorem stretch_dilate {n : Nat} (b : PartitionBoundary n) (k t : Nat) :
    signedStretch (b.scale k) t = signedStretch b (t * k) := by
  show signedMultiplicity ((b.scale k).scale t) = signedMultiplicity (b.scale (t * k))
  rw [boundary_scale_scale]

/-- Fulton in every rank, as a statement about `signedStretch`. -/
theorem stretch_eq_one {n : Nat} (b : PartitionBoundary n) (one : signedStretch b 1 = 1)
    (t : Nat) : signedStretch b t = 1 := by
  have hm : signedMultiplicity b = 1 := by rw [← Poly.stretch_one b]; exact one
  exact GrowthBary.fulton_all_ranks b hm t

/-- **Dilation reduction.** For `b = k·b₀`, `k ≥ 2`, `c(b₀) ≥ 1` and `c(b) ≥ 2`:
    `c(b₀) ≥ 2`, `2 c(b₀) ≤ c(b) + 1`, and every growth exponent of `f_{b₀}` is one of `f_b`. -/
theorem dilation_reduces {n : Nat} (b₀ : PartitionBoundary n) (k : Nat) (hk : 2 ≤ k)
    (pos : 1 ≤ signedStretch b₀ 1) (two : 2 ≤ signedStretch (b₀.scale k) 1) :
    2 ≤ signedStretch b₀ 1 ∧
    signedStretch b₀ 1 + signedStretch b₀ 1 ≤ signedStretch (b₀.scale k) 1 + 1 ∧
    ∀ d, LeanCycles.GrowthDegree (signedStretch b₀) d →
      LeanCycles.GrowthDegree (signedStretch (b₀.scale k)) d := by
  have base : signedStretch (b₀.scale k) 1 = signedStretch b₀ k := by
    rw [stretch_dilate, Nat.one_mul]
  have c0 : 2 ≤ signedStretch b₀ 1 := by
    by_cases one : signedStretch b₀ 1 = 1
    · have e := stretch_eq_one b₀ one k
      omega
    · omega
  refine ⟨c0, ?_, fun d hd => ?_⟩
  · have low := EffLean.stretch_linear_lower b₀ pos k (by omega)
    have m := Nat.mul_le_mul_right (signedStretch b₀ 1 - 1) hk
    omega
  · exact EffLean.growth_congr (fun t => stretch_dilate b₀ k t) (growth_dilate k (by omega) hd)

/-! ## 3. Hive sums -/

/-- **Hive sum.** The rims of `b₁` and `b₂` add to the rim of `b` off the interior, and at every
    scale `t` every integral hive with rim `t·b` is the sum of an integral hive with rim `t·b₁`
    and one with rim `t·b₂`. -/
def HiveSum {n : Nat} (b b₁ b₂ : PartitionBoundary n) : Prop :=
  (∀ p, ¬ Interior n p → boundaryHeight b₁ p + boundaryHeight b₂ p = boundaryHeight b p) ∧
  ∀ (t : Nat) (z : Fiber n (boundaryHeight b) t),
    ∃ (x : Fiber n (boundaryHeight b₁) t) (y : Fiber n (boundaryHeight b₂) t),
      ∀ p, z.val p = x.val p + y.val p

/-- All pairs, as a list. -/
def pairList {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | a :: as, bs => bs.map (fun b => (a, b)) ++ pairList as bs

theorem pairList_length {α β : Type} (as : List α) (bs : List β) :
    (pairList as bs).length = as.length * bs.length := by
  induction as with
  | nil => simp [pairList]
  | cons a as ih =>
    simp only [pairList, List.length_append, List.length_map, ih, List.length_cons,
      Nat.add_mul, Nat.one_mul] <;> omega

theorem mem_pairList {α β : Type} {a : α} {b : β} :
    ∀ {as : List α} {bs : List β}, a ∈ as → b ∈ bs → (a, b) ∈ pairList as bs
  | [], _, ha, _ => nomatch ha
  | x :: as, bs, ha, hb => by
    simp only [pairList, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp ha with e | ha
    · exact Or.inl ⟨b, hb, by rw [e]⟩
    · exact Or.inr (mem_pairList ha hb)

/-- An injection into a product of complete lists bounds a nodup list. -/
theorem count_le_mul {α β γ : Type} {A : List α} {B : List β} {C : List γ}
    (allA : ∀ a, a ∈ A) (allB : ∀ b, b ∈ B) (ndC : C.Nodup)
    (g : γ → α × β) (inj : ∀ x y, g x = g y → x = y) :
    C.length ≤ A.length * B.length := by
  have nd := EffLean.nodup_map_of_inj g inj C ndC
  have sub : ∀ x ∈ C.map g, x ∈ pairList A B := fun x _ => mem_pairList (allA x.1) (allB x.2)
  have le := EffLean.nodup_length_le nd sub
  rw [List.length_map, pairList_length] at le
  exact le

/-- **Product bound for hive sums**: `f_b(t) ≤ f_{b₁}(t) · f_{b₂}(t)`. -/
theorem stretch_le_mul_of_hiveSum {n : Nat} {b b₁ b₂ : PartitionBoundary n}
    (sum : HiveSum b b₁ b₂) (t : Nat) :
    signedStretch b t ≤ signedStretch b₁ t * signedStretch b₂ t := by
  obtain ⟨A, -, allA, lenA⟩ := (littlewood_richardson_hives (boundaryHeight_rim b₁)).hiveCount t
  obtain ⟨B, -, allB, lenB⟩ := (littlewood_richardson_hives (boundaryHeight_rim b₂)).hiveCount t
  obtain ⟨C, ndC, -, lenC⟩ := (littlewood_richardson_hives (boundaryHeight_rim b)).hiveCount t
  have eA : A.length = signedStretch b₁ t := lenA
  have eB : B.length = signedStretch b₂ t := lenB
  have eC : C.length = signedStretch b t := lenC
  obtain ⟨g, spec⟩ : ∃ g : Fiber n (boundaryHeight b) t →
      Fiber n (boundaryHeight b₁) t × Fiber n (boundaryHeight b₂) t,
      ∀ z p, z.val p = (g z).1.val p + (g z).2.val p :=
    ⟨fun z => (Classical.choose (sum.2 t z), Classical.choose (Classical.choose_spec (sum.2 t z))),
      fun z => Classical.choose_spec (Classical.choose_spec (sum.2 t z))⟩
  have inj : ∀ z z', g z = g z' → z = z' := by
    intro z z' e
    apply Subtype.ext
    funext p
    rw [spec z p, spec z' p, e]
  have le := count_le_mul allA allB ndC g inj
  rw [eA, eB, eC] at le
  exact le

theorem growth_of_hiveSum {n : Nat} {b b₁ b₂ : PartitionBoundary n} (sum : HiveSum b b₁ b₂)
    {d₁ d₂ : Nat} (g₁ : LeanCycles.GrowthDegree (signedStretch b₁) d₁)
    (g₂ : LeanCycles.GrowthDegree (signedStretch b₂) d₂) :
    LeanCycles.GrowthDegree (signedStretch b) (d₁ + d₂) :=
  growth_mul (stretch_le_mul_of_hiveSum sum) g₁ g₂

/-- The weight `|ν|`, read off the rim corner `(0, n)`. -/
def weight {n : Nat} (b : PartitionBoundary n) : Nat := (boundaryHeight b (0, (n : Int))).toNat

theorem atIndex_nonneg {n : Nat} (p : HiveFlowTransport.Partition n) (k : Nat) :
    0 ≤ p.atIndex k := by
  unfold HiveFlowTransport.Partition.atIndex
  split <;> omega

theorem boundaryHeight_nonneg {n : Nat} (b : PartitionBoundary n) (p : Pt) :
    0 ≤ boundaryHeight b p := by
  have hl := Poly.total_nonneg_of (f := b.lambda.atIndex) p.1.toNat
    (fun j _ => atIndex_nonneg _ j)
  have hn := Poly.total_nonneg_of (f := b.nu.atIndex) p.2.toNat (fun j _ => atIndex_nonneg _ j)
  have hm := Poly.total_nonneg_of (f := b.mu.atIndex) p.2.toNat (fun j _ => atIndex_nonneg _ j)
  have hs := Poly.total_nonneg_of (f := b.lambda.atIndex) n (fun j _ => atIndex_nonneg _ j)
  unfold boundaryHeight
  split
  · exact hl
  · split
    · exact hn
    · show 0 ≤ HiveLocal.Primitive.total n b.lambda.atIndex +
        HiveLocal.Primitive.total p.2.toNat b.mu.atIndex
      omega

theorem not_interior_corner (n : Nat) : ¬ Interior n (0, (n : Int)) :=
  fun h => absurd h.1 (Int.lt_irrefl 0)

theorem weight_add {n : Nat} {b b₁ b₂ : PartitionBoundary n}
    (rim : ∀ p, ¬ Interior n p → boundaryHeight b₁ p + boundaryHeight b₂ p = boundaryHeight b p) :
    weight b₁ + weight b₂ = weight b := by
  have e := rim (0, (n : Int)) (not_interior_corner n)
  have h1 := Int.toNat_of_nonneg (boundaryHeight_nonneg b₁ (0, (n : Int)))
  have h2 := Int.toNat_of_nonneg (boundaryHeight_nonneg b₂ (0, (n : Int)))
  have h3 := Int.toNat_of_nonneg (boundaryHeight_nonneg b (0, (n : Int)))
  unfold weight
  omega

/-! ## 4. The reduced class -/

/-- `b = k·b₀` with `k ≥ 2` and `c(b₀) ≥ 1`. -/
def ProperDilation {n : Nat} (b : PartitionBoundary n) : Prop :=
  ∃ (b₀ : PartitionBoundary n) (k : Nat), 2 ≤ k ∧ 1 ≤ signedStretch b₀ 1 ∧ b = b₀.scale k

/-- `b` is a hive sum of two boundaries of positive weight and positive multiplicity. -/
def HiveDecomposable {n : Nat} (b : PartitionBoundary n) : Prop :=
  ∃ b₁ b₂ : PartitionBoundary n, HiveSum b b₁ b₂ ∧ 1 ≤ signedStretch b₁ 1 ∧
    1 ≤ signedStretch b₂ 1 ∧ 0 < weight b₁ ∧ 0 < weight b₂

/-- **Irreducible boundaries**: `c ≥ 2`, not a proper dilation, not hive decomposable. -/
def Irreducible {n : Nat} (b : PartitionBoundary n) : Prop :=
  2 ≤ signedStretch b 1 ∧ ¬ ProperDilation b ∧ ¬ HiveDecomposable b

/-! ## 5. The LR-only induction -/

theorem strong_nat {P : Nat → Prop} (h : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  intro n
  have key : ∀ k m, m < k → P m := by
    intro k
    induction k with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
    | succ k ih => intro m hm; exact h m (fun j hj => ih j (by omega))
  exact key (n + 1) n (Nat.lt_succ_self n)

/-- One step: the case analysis for a single boundary. -/
theorem growth_step (D : Nat → Nat) (mono : ∀ a b, a ≤ b → D a ≤ D b)
    (split : ∀ p q, 2 ≤ p → 2 ≤ q → D p + D q ≤ D (p + q - 1))
    {n : Nat} (b : PartitionBoundary n) (pos : 1 ≤ signedStretch b 1)
    (irr : Irreducible b → LeanCycles.GrowthDegree (signedStretch b) (D (signedStretch b 1)))
    (below : ∀ (n' : Nat) (b' : PartitionBoundary n'), 1 ≤ signedStretch b' 1 →
      signedStretch b' 1 < signedStretch b 1 →
      LeanCycles.GrowthDegree (signedStretch b') (D (signedStretch b' 1)))
    (lighter : ∀ b' : PartitionBoundary n, signedStretch b' 1 = signedStretch b 1 →
      weight b' < weight b → LeanCycles.GrowthDegree (signedStretch b') (D (signedStretch b 1))) :
    LeanCycles.GrowthDegree (signedStretch b) (D (signedStretch b 1)) := by
  by_cases one : signedStretch b 1 = 1
  · exact EffLean.growth_of_one b one _
  by_cases hirr : Irreducible b
  · exact irr hirr
  have two : 2 ≤ signedStretch b 1 := by omega
  by_cases hdil : ProperDilation b
  · obtain ⟨b₀, k, hk, pos₀, e⟩ := hdil
    subst e
    obtain ⟨_, sum, transfer⟩ := dilation_reduces b₀ k hk pos₀ two
    have lt : signedStretch b₀ 1 < signedStretch (b₀.scale k) 1 := by omega
    exact LeanCycles.growth_mono (mono _ _ (Nat.le_of_lt lt)) (transfer _ (below n b₀ pos₀ lt))
  by_cases hdec : HiveDecomposable b
  · obtain ⟨b₁, b₂, sum, h₁, h₂, w₁, w₂⟩ := hdec
    have cs := EffLean.stretch_split b b₁ b₂ sum.1 1 h₁ h₂
    have ws := weight_add sum.1
    have le := stretch_le_mul_of_hiveSum sum
    by_cases e₁ : signedStretch b₁ 1 = 1
    · have f₁ := stretch_eq_one b₁ e₁
      have le' : ∀ t, signedStretch b t ≤ signedStretch b₂ t := fun t => by
        have := le t
        rw [f₁ t, Nat.one_mul] at this
        exact this
      have c₂ : signedStretch b₂ 1 = signedStretch b 1 := by
        have := le' 1
        omega
      exact growth_of_le le' (lighter b₂ c₂ (by omega))
    by_cases e₂ : signedStretch b₂ 1 = 1
    · have f₂ := stretch_eq_one b₂ e₂
      have le' : ∀ t, signedStretch b t ≤ signedStretch b₁ t := fun t => by
        have := le t
        rw [f₂ t, Nat.mul_one] at this
        exact this
      have c₁ : signedStretch b₁ 1 = signedStretch b 1 := by
        have := le' 1
        omega
      exact growth_of_le le' (lighter b₁ c₁ (by omega))
    have lt₁ : signedStretch b₁ 1 < signedStretch b 1 := by omega
    have lt₂ : signedStretch b₂ 1 < signedStretch b 1 := by omega
    have g := growth_mul le (below n b₁ h₁ lt₁) (below n b₂ h₂ lt₂)
    have sp := split (signedStretch b₁ 1) (signedStretch b₂ 1) (by omega) (by omega)
    have mo := mono (signedStretch b₁ 1 + signedStretch b₂ 1 - 1) (signedStretch b 1) (by omega)
    exact LeanCycles.growth_mono (Nat.le_trans sp mo) g
  exact (hirr ⟨two, hdil, hdec⟩).elim

/-- **LR-only induction, up to a level `L`.** For monotone, split-superadditive `D`, a bound
    `O(t^{D(c)})` on the irreducible boundaries with `c ≤ L` gives it for every LR boundary
    with `1 ≤ c ≤ L`, in every rank. -/
theorem growth_of_irreducible_upto (D : Nat → Nat) (mono : ∀ a b, a ≤ b → D a ≤ D b)
    (split : ∀ p q, 2 ≤ p → 2 ≤ q → D p + D q ≤ D (p + q - 1)) (L : Nat)
    (irr : ∀ (n : Nat) (b : PartitionBoundary n), Irreducible b → signedStretch b 1 ≤ L →
      LeanCycles.GrowthDegree (signedStretch b) (D (signedStretch b 1))) :
    ∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 → signedStretch b 1 ≤ L →
      LeanCycles.GrowthDegree (signedStretch b) (D (signedStretch b 1)) := by
  have main : ∀ c w (n : Nat) (b : PartitionBoundary n), signedStretch b 1 = c → weight b = w →
      1 ≤ c → c ≤ L → LeanCycles.GrowthDegree (signedStretch b) (D c) := by
    refine strong_nat (fun c ihc => ?_)
    refine strong_nat (fun w ihw => ?_)
    intro n b hc hw pos hL
    subst hc
    subst hw
    exact growth_step D mono split b pos (fun h => irr n b h hL)
      (fun n' b' p' lt => ihc _ lt _ n' b' rfl rfl p' (by omega))
      (fun b' e lw => ihw _ lw n b' e rfl pos hL)
  intro n b pos hL
  exact main _ _ n b rfl rfl pos hL

/-- **LR-only induction.** -/
theorem growth_of_irreducible (D : Nat → Nat) (mono : ∀ a b, a ≤ b → D a ≤ D b)
    (split : ∀ p q, 2 ≤ p → 2 ≤ q → D p + D q ≤ D (p + q - 1))
    (irr : ∀ (n : Nat) (b : PartitionBoundary n), Irreducible b →
      LeanCycles.GrowthDegree (signedStretch b) (D (signedStretch b 1))) :
    ∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      LeanCycles.GrowthDegree (signedStretch b) (D (signedStretch b 1)) :=
  fun n b pos => growth_of_irreducible_upto D mono split (signedStretch b 1)
    (fun n' b' h _ => irr n' b' h) n b pos (Nat.le_refl _)

/-! ## 6. KTT 3.3 and the irreducible class -/

/-- One growth exponent for all boundaries of multiplicity `c` (all ranks). -/
def Bounded (c : Nat) : Prop :=
  ∃ d, ∀ (n : Nat) (b : PartitionBoundary n), signedStretch b 1 = c →
    LeanCycles.GrowthDegree (signedStretch b) d

/-- One growth exponent for the irreducible boundaries of multiplicity `c` (all ranks). -/
def IrreducibleBounded (c : Nat) : Prop :=
  ∃ d, ∀ (n : Nat) (b : PartitionBoundary n), Irreducible b → signedStretch b 1 = c →
    LeanCycles.GrowthDegree (signedStretch b) d

/-- A monotone, split-superadditive majorant of `B`. -/
def accum (B : Nat → Nat) : Nat → Nat
  | 0 => B 0
  | c + 1 => B (c + 1) + 2 * accum B c

theorem le_accum (B : Nat → Nat) (c : Nat) : B c ≤ accum B c := by
  cases c <;> simp only [accum] <;> omega

theorem accum_mono (B : Nat → Nat) : ∀ a b, a ≤ b → accum B a ≤ accum B b := by
  intro a b h
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ b ih =>
    by_cases e : a = b + 1
    · subst e
      exact Nat.le_refl _
    · have := ih (by omega)
      simp only [accum]
      omega

theorem accum_split (B : Nat → Nat) :
    ∀ p q, 2 ≤ p → 2 ≤ q → accum B p + accum B q ≤ accum B (p + q - 1) := by
  intro p q hp hq
  have e : p + q - 1 = (p + q - 2) + 1 := by omega
  rw [e]
  have hp' := accum_mono B p (p + q - 2) (by omega)
  have hq' := accum_mono B q (p + q - 2) (by omega)
  simp only [accum]
  omega

/-- Bounded irreducible classes up to `L` give bounded classes up to `L`. -/
theorem bounded_upto (L : Nat) (h : ∀ c, 2 ≤ c → c ≤ L → IrreducibleBounded c) :
    ∀ c, 1 ≤ c → c ≤ L → Bounded c := by
  have choice : ∀ c, ∃ d, 2 ≤ c → c ≤ L → ∀ (n : Nat) (b : PartitionBoundary n),
      Irreducible b → signedStretch b 1 = c → LeanCycles.GrowthDegree (signedStretch b) d := by
    intro c
    by_cases hc : 2 ≤ c ∧ c ≤ L
    · obtain ⟨d, hd⟩ := h c hc.1 hc.2
      exact ⟨d, fun _ _ => hd⟩
    · exact ⟨0, fun h2 hL => absurd ⟨h2, hL⟩ hc⟩
  obtain ⟨B, hB⟩ := Classical.axiomOfChoice choice
  have all := growth_of_irreducible_upto (accum B) (accum_mono B) (accum_split B) L
    (fun n b hb hL => LeanCycles.growth_mono (le_accum B _) (hB _ hb.1 hL n b hb rfl))
  intro c hc hL
  exact ⟨accum B c, fun n b e => by
    rw [← e]
    exact all n b (by omega) (by omega)⟩

theorem bounded_of_ktt33 (k : EffLean.KTT33) : ∀ c, 1 ≤ c → Bounded c := by
  obtain ⟨g, hg⟩ := LeanCycles.degree_bound_of_ktt33 k
  intro c hc
  exact ⟨g c, fun n b e => by
    have := hg n b (by omega)
    rw [e] at this
    exact this⟩

theorem ktt33_of_bounded (h : ∀ c, 1 ≤ c → Bounded c) : EffLean.KTT33 :=
  fun c hc => by
    obtain ⟨d, hd⟩ := h c hc
    obtain ⟨laws, hl⟩ := LeanCycles.lr_finite_laws_bounded_degree d c hc
    exact ⟨laws, fun n b e => hl n b e (hd n b e)⟩

/-- **KTT 3.3 ⇔ bounded irreducible classes.** KTT 3.3 (finitely many stretching functions for
    every `c ≥ 1`, all ranks) holds if and only if, for every `c ≥ 2`, the irreducible
    boundaries of multiplicity `c` share one growth exponent. -/
theorem ktt33_iff_irreducible_bounded :
    EffLean.KTT33 ↔ ∀ c, 2 ≤ c → IrreducibleBounded c := by
  constructor
  · intro k c hc
    obtain ⟨d, hd⟩ := bounded_of_ktt33 k c (by omega)
    exact ⟨d, fun n b _ e => hd n b e⟩
  · intro h
    exact ktt33_of_bounded (fun c hc =>
      bounded_upto c (fun c' h2 _ => h c' h2) c hc (Nat.le_refl c))

theorem exists_least {P : Nat → Prop} : ∀ n, P n → ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  refine strong_nat (P := fun n => P n → ∃ m, P m ∧ ∀ k, P k → m ≤ k) (fun n ih hn => ?_)
  by_cases h : ∃ k, k < n ∧ P k
  · obtain ⟨k, hk, pk⟩ := h
    exact ih k hk pk
  · exact ⟨n, hn, fun k pk => Classical.byContradiction fun hk => h ⟨k, by omega, pk⟩⟩

/-- **Minimal counterexamples are irreducible and have long `ν`.** If KTT 3.3 fails, there is
    a least `c ≥ 2` at which it fails: every `1 ≤ c' < c` is bounded, `c` is not, and for every
    exponent `d` some irreducible boundary of multiplicity `c` (some rank) has no growth
    exponent `d`, and its `ν` has more than `N` nonzero parts whenever `tri (N - 1) ≤ d`
    (in particular its rank `n` has `d < tri (n - 1)`). -/
theorem minimal_counterexample (fail : ¬ EffLean.KTT33) :
    ∃ c, 2 ≤ c ∧ (∀ c', 1 ≤ c' → c' < c → Bounded c') ∧ ¬ Bounded c ∧
      ∀ d, ∃ (n : Nat) (b : PartitionBoundary n), Irreducible b ∧ signedStretch b 1 = c ∧
        ¬ LeanCycles.GrowthDegree (signedStretch b) d ∧
        ∀ N, (∀ r, N ≤ r → b.nu.atIndex r = 0) → d < Poly.tri (N - 1) := by
  have some : ∃ c, 2 ≤ c ∧ ¬ IrreducibleBounded c := by
    refine Classical.byContradiction fun none => fail ?_
    exact ktt33_iff_irreducible_bounded.mpr
      (fun c hc => Classical.byContradiction fun nb => none ⟨c, hc, nb⟩)
  obtain ⟨c, hc⟩ := some
  obtain ⟨c₀, ⟨two, nb⟩, least⟩ :=
    exists_least (P := fun c => 2 ≤ c ∧ ¬ IrreducibleBounded c) c hc
  have belowIrr : ∀ c', 2 ≤ c' → c' ≤ c₀ - 1 → IrreducibleBounded c' := fun c' h2 hle =>
    Classical.byContradiction fun nb' => by
      have := least c' ⟨h2, nb'⟩
      omega
  have belowB := bounded_upto (c₀ - 1) belowIrr
  refine ⟨c₀, two, fun c' h1 hlt => belowB c' h1 (by omega), fun bd => nb ?_, fun d => ?_⟩
  · obtain ⟨d, hd⟩ := bd
    exact ⟨d, fun n b _ e => hd n b e⟩
  · refine Classical.byContradiction fun none => nb ⟨d, fun n b hb e => ?_⟩
    refine Classical.byContradiction fun ng => none ⟨n, b, hb, e, ng, fun N hN => ?_⟩
    refine Classical.byContradiction fun hlt => ng ?_
    exact LeanCycles.growth_mono (by omega) (Poly.growth_degree_of_length b hN)

/-! ## 7. The effective form, with the long-`ν` restriction -/

/-- Irreducible, and `ν` too long for the parts bound `tri (N - 1)` to give `D(c)`. -/
def LongIrreducible {n : Nat} (D : Nat → Nat) (b : PartitionBoundary n) : Prop :=
  Irreducible b ∧ ∀ N, (∀ r, N ≤ r → b.nu.atIndex r = 0) → D (signedStretch b 1) < Poly.tri (N - 1)

/-- **LR-only induction, effective form.** Only the long irreducible boundaries need the
    bound: the others are covered by the reductions and by the parts bound
    `Poly.growth_degree_of_length`. -/
theorem growth_of_longIrreducible (D : Nat → Nat) (mono : ∀ a b, a ≤ b → D a ≤ D b)
    (split : ∀ p q, 2 ≤ p → 2 ≤ q → D p + D q ≤ D (p + q - 1))
    (irr : ∀ (n : Nat) (b : PartitionBoundary n), LongIrreducible D b →
      LeanCycles.GrowthDegree (signedStretch b) (D (signedStretch b 1))) :
    ∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      LeanCycles.GrowthDegree (signedStretch b) (D (signedStretch b 1)) :=
  growth_of_irreducible D mono split (fun n b hb => by
    by_cases long : ∀ N, (∀ r, N ≤ r → b.nu.atIndex r = 0) →
        D (signedStretch b 1) < Poly.tri (N - 1)
    · exact irr n b ⟨hb, long⟩
    · refine Classical.byContradiction fun ng => long fun N hN => ?_
      refine Classical.byContradiction fun hlt => ng ?_
      exact LeanCycles.growth_mono (by omega) (Poly.growth_degree_of_length b hN))

end Realize
