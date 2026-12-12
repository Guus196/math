import RealizeCore

/-!
# Realize · inert flat summands are actual hive sums

For `α, γ ≥ 0` the boundary `(α^n, γ^n, (α+γ)^n)` (full columns) has the **flat** height
`p ↦ α p₁ + (α+γ) p₂` on its rim, and every rhombus of a flat height has slack `0`
(`rh_flat`). Hence, if `λ, μ, ν` contain these columns, every integral hive of `t·b` is the
flat hive of `t·(α^n, γ^n, (α+γ)^n)` plus an integral hive of `t·(λ-α, μ-γ, ν-α-γ)`
(`hiveSum_of_flat`), at every scale. So `b` is an actual hive sum with an inert summand
(`hiveDecomposable_of_columns`) and is **not** irreducible.

The containment needed for this, `ν_n ≥ λ_n + μ_n` (a Horn inequality), is proved from a
single integral hive by telescoping `n - 1` north rhombi along the strip next to the `μ` side
(`horn_last`, in `RealizeHorn`). Consequently (`irreducible_no_columns`, in `RealizeHorn`): an
irreducible boundary of rank `n ≥ 1` has `λ_n = μ_n = 0`, or `ν` is the rectangle
`(λ_n + μ_n)^n`.
-/

namespace Realize

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays PolynomialGrowth

/-! ## 1. Sums -/

theorem total_add (m : Nat) (f g : Nat → Int) :
    HiveLocal.Primitive.total m (fun j => f j + g j) =
      HiveLocal.Primitive.total m f + HiveLocal.Primitive.total m g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [HiveLocal.Primitive.total, ih]; omega

theorem total_split {m : Nat} {f g h : Nat → Int} (e : ∀ j, h j = f j + g j) :
    HiveLocal.Primitive.total m h =
      HiveLocal.Primitive.total m f + HiveLocal.Primitive.total m g := by
  rw [← total_add]
  exact HiveLocal.Primitive.total_congr m _ _ (fun j _ => e j)

theorem total_ge_term {f : Nat → Int} (nonneg : ∀ j, 0 ≤ f j) :
    ∀ m j, j < m → f j ≤ HiveLocal.Primitive.total m f := by
  intro m
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    simp only [HiveLocal.Primitive.total]
    have hm := nonneg m
    have tot := Poly.total_nonneg_of (f := f) m (fun k _ => nonneg k)
    by_cases e : j = m
    · subst e
      omega
    · have := ih j (by omega)
      omega

/-! ## 2. Columns -/

/-- The rectangle `a^n`. -/
def constPart (n a : Nat) : HiveFlowTransport.Partition n where
  part _ := a
  decreasing _ _ _ := Nat.le_refl a

/-- `p - a^n`, for `a` at most every part. -/
def subPart {n : Nat} (p : HiveFlowTransport.Partition n) (a : Nat) :
    HiveFlowTransport.Partition n where
  part k := p.part k - a
  decreasing i j h := Nat.sub_le_sub_right (p.decreasing i j h) a

theorem const_atIndex (n a k : Nat) (hk : k < n) : (constPart n a).atIndex k = a := by
  unfold HiveFlowTransport.Partition.atIndex
  rw [dif_pos hk]
  rfl

theorem total_const (n a : Nat) :
    ∀ m, m ≤ n → HiveLocal.Primitive.total m (constPart n a).atIndex = ((m * a : Nat) : Int) := by
  intro m
  induction m with
  | zero => intro _; simp [HiveLocal.Primitive.total]
  | succ m ih =>
    intro hm
    simp only [HiveLocal.Primitive.total, ih (by omega), const_atIndex n a m (by omega),
      Nat.add_mul, Nat.one_mul, Int.natCast_add]

theorem atIndex_split {n : Nat} (p : HiveFlowTransport.Partition n) (a : Nat)
    (low : ∀ k, a ≤ p.part k) (k : Nat) :
    p.atIndex k = (constPart n a).atIndex k + (subPart p a).atIndex k := by
  unfold HiveFlowTransport.Partition.atIndex
  by_cases h : k < n
  · rw [dif_pos h, dif_pos h, dif_pos h]
    show (p.part ⟨k, h⟩ : Int) = (a : Int) + ((p.part ⟨k, h⟩ - a : Nat) : Int)
    have := low ⟨k, h⟩
    omega
  · rw [dif_neg h, dif_neg h, dif_neg h]
    omega

/-- The flat boundary `(α^n, γ^n, (α+γ)^n)`. -/
def flatBoundary (n α γ : Nat) : PartitionBoundary n where
  lambda := constPart n α
  mu := constPart n γ
  nu := constPart n (α + γ)
  balance := by
    have cl := total_const n α n (Nat.le_refl n)
    have cm := total_const n γ n (Nat.le_refl n)
    have cn := total_const n (α + γ) n (Nat.le_refl n)
    simp only [HiveFlowTransport.Partition.size]
    rw [cl, cm, cn, Nat.mul_add, Int.natCast_add]

/-- Remove the columns: `(λ - α^n, μ - γ^n, ν - (α+γ)^n)`. -/
def reduceCols {n : Nat} (b : PartitionBoundary n) (α γ : Nat) (hl : ∀ k, α ≤ b.lambda.part k)
    (hm : ∀ k, γ ≤ b.mu.part k) (hn : ∀ k, α + γ ≤ b.nu.part k) : PartitionBoundary n where
  lambda := subPart b.lambda α
  mu := subPart b.mu γ
  nu := subPart b.nu (α + γ)
  balance := by
    have sl := total_split (m := n) (atIndex_split b.lambda α hl)
    have sm := total_split (m := n) (atIndex_split b.mu γ hm)
    have sn := total_split (m := n) (atIndex_split b.nu (α + γ) hn)
    have cl := total_const n α n (Nat.le_refl n)
    have cm := total_const n γ n (Nat.le_refl n)
    have cn := total_const n (α + γ) n (Nat.le_refl n)
    have bal := b.balance
    simp only [HiveFlowTransport.Partition.size] at bal ⊢
    rw [Nat.mul_add, Int.natCast_add] at cn
    omega

/-- Rims add when the three partitions add part by part. -/
theorem bh_add {n : Nat} {b b₁ b₂ : PartitionBoundary n}
    (hl : ∀ k, b.lambda.atIndex k = b₁.lambda.atIndex k + b₂.lambda.atIndex k)
    (hm : ∀ k, b.mu.atIndex k = b₁.mu.atIndex k + b₂.mu.atIndex k)
    (hn : ∀ k, b.nu.atIndex k = b₁.nu.atIndex k + b₂.nu.atIndex k) (p : Pt) :
    boundaryHeight b₁ p + boundaryHeight b₂ p = boundaryHeight b p := by
  have L := total_split (m := p.1.toNat) hl
  have N := total_split (m := p.2.toNat) hn
  have M := total_split (m := p.2.toNat) hm
  have S := total_split (m := n) hl
  unfold boundaryHeight
  by_cases h2 : p.2 = 0
  · simp only [if_pos h2]
    omega
  · by_cases h1 : p.1 = 0
    · simp only [if_neg h2, if_pos h1]
      omega
    · simp only [if_neg h2, if_neg h1, HiveFlowTransport.Partition.size]
      omega

/-! ## 3. Flat heights -/

/-- The flat height with east slope `α` and north slope `α + γ`. -/
def flatHeight (α γ : Int) : Height := fun p => α * p.1 + (α + γ) * p.2

/-- Every rhombus of a flat height is flat. -/
theorem rh_flat (α γ : Int) (e : Segment) : rh (flatHeight α γ) e = 0 := by
  obtain ⟨⟨i, j⟩, ax⟩ := e
  cases ax <;>
    simp only [rh, slack, flatHeight, Segment.src, Segment.dst, Segment.tips, neighbor,
      Int.mul_add, Int.mul_sub, Int.add_mul, Int.mul_one] <;> omega

theorem flat_rim {n α γ : Nat} (p : Pt) (inside : Inside n p) (rim : ¬ Interior n p) :
    boundaryHeight (flatBoundary n α γ) p = flatHeight α γ p := by
  obtain ⟨h1, h2, h3⟩ := inside
  have e1 := Int.toNat_of_nonneg h1
  have e2 := Int.toNat_of_nonneg h2
  have cl := total_const n α p.1.toNat (by omega)
  have cn := total_const n (α + γ) p.2.toNat (by omega)
  have cm := total_const n γ p.2.toNat (by omega)
  have cs := total_const n α n (Nat.le_refl n)
  have A : ((p.1.toNat * α : Nat) : Int) = (α : Int) * p.1 := by
    rw [Int.natCast_mul, e1, Int.mul_comm]
  have B : ((p.2.toNat * (α + γ) : Nat) : Int) = ((α : Int) + γ) * p.2 := by
    rw [Int.natCast_mul, e2, Int.natCast_add, Int.mul_comm]
  have C : ((p.2.toNat * γ : Nat) : Int) = (γ : Int) * p.2 := by
    rw [Int.natCast_mul, e2, Int.mul_comm]
  have Dn : ((n * α : Nat) : Int) = (α : Int) * n := by
    rw [Int.natCast_mul, Int.mul_comm]
  have F : ((α : Int) + γ) * p.2 = (α : Int) * p.2 + (γ : Int) * p.2 := Int.add_mul _ _ _
  unfold boundaryHeight flatHeight
  by_cases z2 : p.2 = 0
  · have Z : ((α : Int) + γ) * p.2 = 0 := by rw [z2, Int.mul_zero]
    simp only [if_pos z2]
    show HiveLocal.Primitive.total p.1.toNat (constPart n α).atIndex = _
    omega
  · by_cases z1 : p.1 = 0
    · have Z : (α : Int) * p.1 = 0 := by rw [z1, Int.mul_zero]
      simp only [if_neg z2, if_pos z1]
      show HiveLocal.Primitive.total p.2.toNat (constPart n (α + γ)).atIndex = _
      omega
    · have side : p.1 = (n : Int) - p.2 := by
        unfold Interior at rim
        omega
      have G : (α : Int) * p.1 = (α : Int) * n - (α : Int) * p.2 := by
        rw [side, Int.mul_sub]
      simp only [if_neg z2, if_neg z1]
      show HiveLocal.Primitive.total n (constPart n α).atIndex +
        HiveLocal.Primitive.total p.2.toNat (constPart n γ).atIndex = _
      omega

/-! ## 4. Flat summands give hive sums -/

open Classical in
/-- **Flat summand.** If the rims of `b₁, b₂` add to the rim of `b` everywhere, and the rim of
    `b₁` is that of a flat height `m₁` (every rhombus slack zero), then `b` is the hive sum of
    `b₁` and `b₂`: every integral hive `z` of `t·b` is `x + (z - x)` with `x` the flat hive of
    `t·b₁`. -/
theorem hiveSum_of_flat {n : Nat} {b b₁ b₂ : PartitionBoundary n}
    (add : ∀ p, boundaryHeight b₁ p + boundaryHeight b₂ p = boundaryHeight b p)
    (m₁ : Height) (flat : ∀ e, rh m₁ e = 0)
    (rim : ∀ p, Inside n p → ¬ Interior n p → boundaryHeight b₁ p = m₁ p) :
    HiveSum b b₁ b₂ := by
  refine ⟨fun p _ => add p, fun t z => ?_⟩
  let xv : Height := fun p => if Interior n p then (t : Int) * m₁ p else (t : Int) * boundaryHeight b₁ p
  have xin : ∀ p, Inside n p → xv p = (t : Int) * m₁ p := by
    intro p hp
    by_cases hi : Interior n p
    · simp only [xv, if_pos hi]
    · simp only [xv, if_neg hi, rim p hp hi]
  have rhx : ∀ e, DomainRhombus (Inside n) e → rh xv e = 0 := by
    intro e dom
    obtain ⟨d1, d2, d3, d4⟩ := dom
    have key : (t : Int) * (m₁ e.src + m₁ e.dst - m₁ e.tips.1 - m₁ e.tips.2) = 0 := by
      have := flat e
      simp only [rh, slack] at this
      rw [this, Int.mul_zero]
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add] at key
    simp only [rh, slack]
    rw [xin _ d1, xin _ d2, xin _ d3, xin _ d4]
    exact key
  let x : Fiber n (boundaryHeight b₁) t :=
    ⟨xv, fun e dom => by rw [rhx e dom]; exact Int.le_refl 0,
      fun p hp => by simp only [xv, if_neg hp]; rfl⟩
  let y : Fiber n (boundaryHeight b₂) t :=
    ⟨fun p => z.val p - xv p,
      fun e dom => by
        have hz := z.property.1 e dom
        have hx := rhx e dom
        simp only [rh, slack] at hz hx ⊢
        omega,
      fun p hp => by
        have hz := z.property.2 p hp
        have ha := add p
        show z.val p - xv p = (t : Int) * boundaryHeight b₂ p
        simp only [xv, if_neg hp]
        rw [hz]
        show (t : Int) * boundaryHeight b p - (t : Int) * boundaryHeight b₁ p =
          (t : Int) * boundaryHeight b₂ p
        rw [← ha, Int.mul_add]
        omega⟩
  exact ⟨x, y, fun p => by show z.val p = xv p + (z.val p - xv p); omega⟩

/-! ## 5. Removing full columns -/

theorem corner_height {n : Nat} (b : PartitionBoundary n) (hn : 1 ≤ n) :
    boundaryHeight b (0, (n : Int)) = HiveLocal.Primitive.total n b.nu.atIndex := by
  have ne : ¬ ((n : Int) = 0) := by omega
  show (if (n : Int) = 0 then HiveLocal.Primitive.total 0 b.lambda.atIndex
      else if (0 : Int) = 0 then HiveLocal.Primitive.total n b.nu.atIndex
      else b.lambda.size + HiveLocal.Primitive.total n b.mu.atIndex) = _
  rw [if_neg ne, if_pos rfl]

theorem weight_cast {n : Nat} (b : PartitionBoundary n) (hn : 1 ≤ n) :
    (weight b : Int) = HiveLocal.Primitive.total n b.nu.atIndex := by
  have h := corner_height b hn
  have nn := boundaryHeight_nonneg b (0, (n : Int))
  unfold weight
  rw [Int.toNat_of_nonneg nn, h]

theorem fiber_of_pos {n : Nat} {b : PartitionBoundary n} (pos : 1 ≤ signedStretch b 1) :
    Nonempty (Fiber n (boundaryHeight b) 1) := by
  obtain ⟨A, -, -, lenA⟩ := (littlewood_richardson_hives (boundaryHeight_rim b)).hiveCount 1
  have eA : A.length = signedStretch b 1 := lenA
  match A, eA with
  | [], e => simp at e; omega
  | a :: _, _ => exact ⟨a⟩

theorem pos_of_fiber' {n : Nat} {b : PartitionBoundary n} (x : Fiber n (boundaryHeight b) 1) :
    1 ≤ signedStretch b 1 := by
  obtain ⟨A, -, allA, lenA⟩ := (littlewood_richardson_hives (boundaryHeight_rim b)).hiveCount 1
  have eA : A.length = signedStretch b 1 := lenA
  have hx := allA x
  match A, eA, hx with
  | [], _, h => exact absurd h (fun h' => nomatch h')
  | _ :: as, e, _ => rw [← e, List.length_cons]; omega

/-- **Full columns are inert hive summands.** If `α ≤ λ_k`, `γ ≤ μ_k`, `α + γ ≤ ν_k` for all
    `k`, `α + γ ≥ 1`, some part of `ν` exceeds `α + γ`, and `c(b) ≥ 1`, then `b` is the hive
    sum of the flat boundary `(α^n, γ^n, (α+γ)^n)` and `(λ - α, μ - γ, ν - α - γ)`. -/
theorem hiveDecomposable_of_columns {n : Nat} (b : PartitionBoundary n) (α γ : Nat)
    (hl : ∀ k, α ≤ b.lambda.part k) (hm : ∀ k, γ ≤ b.mu.part k) (hn : ∀ k, α + γ ≤ b.nu.part k)
    (pos : 1 ≤ signedStretch b 1) (cols : 1 ≤ α + γ) (top : ∃ k, α + γ < b.nu.part k) :
    HiveDecomposable b := by
  obtain ⟨k₀, hk₀⟩ := top
  have n1 : 1 ≤ n := by have := k₀.isLt; omega
  have add : ∀ p, boundaryHeight (flatBoundary n α γ) p +
      boundaryHeight (reduceCols b α γ hl hm hn) p = boundaryHeight b p :=
    bh_add (atIndex_split b.lambda α hl) (atIndex_split b.mu γ hm)
      (atIndex_split b.nu (α + γ) hn)
  have sum : HiveSum b (flatBoundary n α γ) (reduceCols b α γ hl hm hn) :=
    hiveSum_of_flat add (flatHeight α γ) (rh_flat α γ) (fun p hi hr => flat_rim p hi hr)
  obtain ⟨z⟩ := fiber_of_pos pos
  obtain ⟨x, y, -⟩ := sum.2 1 z
  refine ⟨_, _, sum, pos_of_fiber' x, pos_of_fiber' y, ?_, ?_⟩
  · have w := weight_cast (flatBoundary n α γ) n1
    have c := total_const n (α + γ) n (Nat.le_refl n)
    have m := Nat.mul_le_mul n1 cols
    have c' : HiveLocal.Primitive.total n (flatBoundary n α γ).nu.atIndex =
        ((n * (α + γ) : Nat) : Int) := c
    omega
  · have w := weight_cast (reduceCols b α γ hl hm hn) n1
    have term := total_ge_term (f := (reduceCols b α γ hl hm hn).nu.atIndex)
      (fun j => atIndex_nonneg _ j) n k₀.val k₀.isLt
    have v : (reduceCols b α γ hl hm hn).nu.atIndex k₀.val = ((b.nu.part k₀ - (α + γ) : Nat) : Int) := by
      unfold HiveFlowTransport.Partition.atIndex
      rw [dif_pos k₀.isLt]
      rfl
    omega

end Realize
