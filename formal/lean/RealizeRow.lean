import RealizeHorn

/-!
# Realize · forced first rows

Horn's first-row inequality `ν₁ ≤ λ₁ + μ₁` holds on every integral hive: along the bottom strip
the gaps `G(k) = z(k,1) - z(k+1,0)` are non-decreasing (one north rhombus each, `stripGap_mono`),
from `G(0) = t(ν₁ - λ₁)` to `G(n-1) = t μ₁` (`horn_first`).

If it is tight, `ν₁ = λ₁ + μ₁`, every gap equals `t μ₁`, so the second row line of every
integral hive of `t·b` is forced (`forced_row`). Deleting the first row is then a bijection
between the integral hives of `t·b` and those of `t·b̄`, where `b̄ = (λ₂…, μ₂…, ν₂…)` has rank one
less (`lowerRow`, `liftRow`; the inverse needs the gap bound `G ≤ t μ₂ ≤ t μ₁` of the smaller
hive for the east rhombi on the seam). Hence `f_b = f_{b̄}` at every scale (`stretch_dropRow`)
and `|ν̄| = |ν| - ν₁` (`weight_dropRow`): a **forced first row is a lighter boundary with the
same stretching function** (`lighter_of_tight`).

The LR-only induction is rerun with this extra reduction (`growth_of_rowReduced_upto`), and
the irreducible class shrinks to `RowReduced` boundaries, which in rank `≥ 2` have
`ν₁ = 0` or `ν₁ < λ₁ + μ₁`, and `λ_n = μ_n = 0` or a rectangular `ν` (`rowReduced_shape`).
-/

namespace Realize

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays PolynomialGrowth

/-! ## 1. Dropping the first part -/

theorem total_succ_shift (f : Nat → Int) : ∀ m : Nat,
    HiveLocal.Primitive.total (m + 1) f =
      f 0 + HiveLocal.Primitive.total m (fun k => f (k + 1))
  | 0 => by
    show (0 : Int) + f 0 = f 0 + 0
    omega
  | m + 1 => by
    have ih := total_succ_shift f m
    show HiveLocal.Primitive.total (m + 1) f + f (m + 1) =
      f 0 + (HiveLocal.Primitive.total m (fun k => f (k + 1)) + f (m + 1))
    rw [ih]
    omega

theorem total_one (f : Nat → Int) : HiveLocal.Primitive.total 1 f = f 0 := by
  show (0 : Int) + f 0 = f 0
  omega

/-- Delete the first part. -/
def dropPart {n : Nat} (p : HiveFlowTransport.Partition (n + 1)) :
    HiveFlowTransport.Partition n where
  part k := p.part k.succ
  decreasing i j h := p.decreasing i.succ j.succ (by
    show i.val + 1 ≤ j.val + 1
    have h' : i.val ≤ j.val := h
    omega)

theorem dropPart_atIndex {n : Nat} (p : HiveFlowTransport.Partition (n + 1)) (k : Nat) :
    (dropPart p).atIndex k = p.atIndex (k + 1) := by
  unfold HiveFlowTransport.Partition.atIndex
  by_cases h : k < n
  · rw [dif_pos h, dif_pos (by omega : k + 1 < n + 1)]
    rfl
  · rw [dif_neg h, dif_neg (by omega : ¬ (k + 1 < n + 1))]

theorem total_dropPart {n : Nat} (p : HiveFlowTransport.Partition (n + 1)) (m : Nat) :
    HiveLocal.Primitive.total (m + 1) p.atIndex =
      p.atIndex 0 + HiveLocal.Primitive.total m (dropPart p).atIndex := by
  have e : (dropPart p).atIndex = fun k => p.atIndex (k + 1) := funext (dropPart_atIndex p)
  rw [e, total_succ_shift]

theorem atIndex_succ_le {n : Nat} (p : HiveFlowTransport.Partition n) (k : Nat) :
    p.atIndex (k + 1) ≤ p.atIndex k := by
  have nn := atIndex_nonneg p k
  unfold HiveFlowTransport.Partition.atIndex at nn ⊢
  by_cases h : k + 1 < n
  · rw [dif_pos h, dif_pos (by omega : k < n)]
    have := p.decreasing ⟨k, by omega⟩ ⟨k + 1, h⟩ (by show k ≤ k + 1; omega)
    omega
  · rw [dif_neg h]
    exact nn

/-- Delete the first row `(λ₁, μ₁, ν₁)`; balanced when `ν₁ = λ₁ + μ₁`. -/
def dropRow {n : Nat} (b : PartitionBoundary (n + 1))
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex 0) : PartitionBoundary n where
  lambda := dropPart b.lambda
  mu := dropPart b.mu
  nu := dropPart b.nu
  balance := by
    have bal := b.balance
    have l := total_dropPart b.lambda n
    have m := total_dropPart b.mu n
    have v := total_dropPart b.nu n
    simp only [HiveFlowTransport.Partition.size] at bal ⊢
    omega

/-! ## 2. Values at lattice points with natural coordinates -/

/-- The value of a height at the lattice point `(a, c)`. -/
def ptv (h : Height) (a c : Nat) : Int := h ((a : Int), (c : Int))

theorem val_congr (h : Height) {a b c d : Int} (h1 : a = c) (h2 : b = d) :
    h (a, b) = h (c, d) := by
  rw [h1, h2]

theorem pt_congr {a b c d : Int} (h1 : a = c) (h2 : b = d) : ((a, b) : Pt) = (c, d) := by
  rw [h1, h2]

theorem tmul_add (t : Nat) {A B C : Int} (h : A = B + C) :
    (t : Int) * A = (t : Int) * B + (t : Int) * C := by
  rw [h, Int.mul_add]

theorem tmul_le (t : Nat) {A B : Int} (h : A ≤ B) : (t : Int) * A ≤ (t : Int) * B :=
  Int.mul_le_mul_of_nonneg_left h (by omega)

theorem interior_nat {N a c : Nat} :
    Interior N ((a : Int), (c : Int)) ↔ (0 < a ∧ 0 < c ∧ a + c < N) := by
  constructor
  · intro h
    have h1 : (0 : Int) < (a : Int) := h.1
    have h2 : (0 : Int) < (c : Int) := h.2.1
    have h3 : (a : Int) + (c : Int) < (N : Int) := h.2.2
    omega
  · intro h
    exact ⟨by show (0 : Int) < (a : Int); omega, by show (0 : Int) < (c : Int); omega,
      by show (a : Int) + (c : Int) < (N : Int); omega⟩

theorem inside_nat {N a c : Nat} (h : a + c ≤ N) : Inside N ((a : Int), (c : Int)) :=
  ⟨by show (0 : Int) ≤ (a : Int); omega, by show (0 : Int) ≤ (c : Int); omega,
    by show (a : Int) + (c : Int) ≤ (N : Int); omega⟩

theorem bh_nat {n : Nat} (b : PartitionBoundary n) (a c : Nat) :
    boundaryHeight b ((a : Int), (c : Int)) =
      if (c : Int) = 0 then HiveLocal.Primitive.total a b.lambda.atIndex
      else if (a : Int) = 0 then HiveLocal.Primitive.total c b.nu.atIndex
      else HiveLocal.Primitive.total n b.lambda.atIndex +
        HiveLocal.Primitive.total c b.mu.atIndex := rfl

theorem bh_row0' {n : Nat} (b : PartitionBoundary n) (a : Nat) :
    boundaryHeight b ((a : Int), ((0 : Nat) : Int)) =
      HiveLocal.Primitive.total a b.lambda.atIndex := by
  have h : ((0 : Nat) : Int) = 0 := rfl
  rw [bh_nat, if_pos h]

theorem bh_left' {n : Nat} (b : PartitionBoundary n) (c : Nat) :
    boundaryHeight b (((0 : Nat) : Int), (c : Int)) =
      HiveLocal.Primitive.total c b.nu.atIndex := by
  rw [bh_nat]
  by_cases hc : c = 0
  · subst hc
    have h : ((0 : Nat) : Int) = 0 := rfl
    rw [if_pos h]
    rfl
  · have h : ¬ ((c : Int) = 0) := by omega
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [if_neg h, if_pos h0]

theorem bh_diag' {n : Nat} (b : PartitionBoundary n) (a c : Nat) (ha : 1 ≤ a) (hs : a + c = n) :
    boundaryHeight b ((a : Int), (c : Int)) =
      HiveLocal.Primitive.total n b.lambda.atIndex + HiveLocal.Primitive.total c b.mu.atIndex := by
  rw [bh_nat]
  by_cases hc : c = 0
  · subst hc
    have h : ((0 : Nat) : Int) = 0 := rfl
    rw [if_pos h]
    have e : a = n := by omega
    subst e
    have z : HiveLocal.Primitive.total 0 b.mu.atIndex = 0 := rfl
    rw [z]
    omega
  · have h : ¬ ((c : Int) = 0) := by omega
    have h' : ¬ ((a : Int) = 0) := by omega
    rw [if_neg h, if_neg h']

theorem fiber_rim_pv {N : Nat} {b : PartitionBoundary N} {t : Nat}
    (z : Fiber N (boundaryHeight b) t) (a c : Nat) (h : ¬ (0 < a ∧ 0 < c ∧ a + c < N)) :
    ptv z.val a c = (t : Int) * boundaryHeight b ((a : Int), (c : Int)) :=
  z.property.2 _ (fun hi => h (interior_nat.mp hi))

theorem row0_pv {N : Nat} {b : PartitionBoundary N} {t : Nat}
    (z : Fiber N (boundaryHeight b) t) (a : Nat) :
    ptv z.val a 0 = (t : Int) * HiveLocal.Primitive.total a b.lambda.atIndex := by
  rw [fiber_rim_pv z a 0 (by omega), bh_row0']

theorem left_pv {N : Nat} {b : PartitionBoundary N} {t : Nat}
    (z : Fiber N (boundaryHeight b) t) (c : Nat) :
    ptv z.val 0 c = (t : Int) * HiveLocal.Primitive.total c b.nu.atIndex := by
  rw [fiber_rim_pv z 0 c (by omega), bh_left']

theorem diag_pv {N : Nat} {b : PartitionBoundary N} {t : Nat}
    (z : Fiber N (boundaryHeight b) t) (a c : Nat) (ha : 1 ≤ a) (hs : a + c = N) :
    ptv z.val a c = (t : Int) * (HiveLocal.Primitive.total N b.lambda.atIndex +
      HiveLocal.Primitive.total c b.mu.atIndex) := by
  rw [fiber_rim_pv z a c (by omega), bh_diag' b a c ha hs]

/-! ## 3. The bottom strip and Horn's first-row inequality -/

theorem north_nat {N : Nat} {m : Height} {t : Nat} (y : Fiber N m t) (k c : Nat)
    (h : k + c + 2 ≤ N) :
    ptv y.val k (c + 1) + ptv y.val (k + 2) c ≤ ptv y.val (k + 1) c + ptv y.val (k + 1) (c + 1) := by
  have dom : DomainRhombus (Inside N) ⟨(((k + 1 : Nat) : Int), (c : Int)), Axis.north⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Inside, Segment.src, Segment.dst, Segment.tips, neighbor] <;> omega
  have r : 0 ≤ y.val (((k + 1 : Nat) : Int), (c : Int)) +
      y.val (((k + 1 : Nat) : Int), (c : Int) + 1) -
      y.val (((k + 1 : Nat) : Int) - 1, (c : Int) + 1) -
      y.val (((k + 1 : Nat) : Int) + 1, (c : Int)) := y.property.1 _ dom
  have e0 : y.val (((k + 1 : Nat) : Int), (c : Int)) = ptv y.val (k + 1) c := rfl
  have e1 : y.val (((k + 1 : Nat) : Int), (c : Int) + 1) = ptv y.val (k + 1) (c + 1) :=
    val_congr _ rfl (by omega)
  have e2 : y.val (((k + 1 : Nat) : Int) - 1, (c : Int) + 1) = ptv y.val k (c + 1) :=
    val_congr _ (by omega) (by omega)
  have e3 : y.val (((k + 1 : Nat) : Int) + 1, (c : Int)) = ptv y.val (k + 2) c :=
    val_congr _ (by omega) rfl
  omega

/-- The gap `G(k) = h(k,1) - h(k+1,0)` along the bottom strip. -/
def stripGap (h : Height) (k : Nat) : Int := ptv h k 1 - ptv h (k + 1) 0

theorem stripGap_step {r : Nat} {m : Height} {t : Nat} (y : Fiber (r + 1) m t) (k : Nat)
    (hk : k + 1 ≤ r) : stripGap y.val k ≤ stripGap y.val (k + 1) := by
  have s : ptv y.val k 1 + ptv y.val (k + 2) 0 ≤ ptv y.val (k + 1) 0 + ptv y.val (k + 1) 1 :=
    north_nat y k 0 (by omega)
  show ptv y.val k 1 - ptv y.val (k + 1) 0 ≤ ptv y.val (k + 1) 1 - ptv y.val (k + 2) 0
  omega

theorem stripGap_mono {r : Nat} {m : Height} {t : Nat} (y : Fiber (r + 1) m t) :
    ∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ r → stripGap y.val k₁ ≤ stripGap y.val k₂ := by
  intro k₁ k₂
  induction k₂ with
  | zero =>
    intro h _
    have : k₁ = 0 := by omega
    subst this
    exact Int.le_refl _
  | succ k ih =>
    intro h hr
    by_cases e : k₁ = k + 1
    · subst e
      exact Int.le_refl _
    · exact Int.le_trans (ih (by omega) (by omega)) (stripGap_step y k (by omega))

theorem stripGap_first {r : Nat} {b : PartitionBoundary (r + 1)} {t : Nat}
    (y : Fiber (r + 1) (boundaryHeight b) t) :
    stripGap y.val 0 = (t : Int) * b.nu.atIndex 0 - (t : Int) * b.lambda.atIndex 0 := by
  have l : ptv y.val 0 1 = (t : Int) * b.nu.atIndex 0 := by rw [left_pv y 1, total_one]
  have w : ptv y.val 1 0 = (t : Int) * b.lambda.atIndex 0 := by rw [row0_pv y 1, total_one]
  show ptv y.val 0 1 - ptv y.val 1 0 = _
  omega

theorem stripGap_last {r : Nat} {b : PartitionBoundary (r + 1)} {t : Nat}
    (y : Fiber (r + 1) (boundaryHeight b) t) :
    stripGap y.val r = (t : Int) * b.mu.atIndex 0 := by
  by_cases hr : r = 0
  · subst hr
    have l : ptv y.val 0 1 = (t : Int) * b.nu.atIndex 0 := by rw [left_pv y 1, total_one]
    have w : ptv y.val 1 0 = (t : Int) * b.lambda.atIndex 0 := by rw [row0_pv y 1, total_one]
    have bal : HiveLocal.Primitive.total 1 b.nu.atIndex =
        HiveLocal.Primitive.total 1 b.lambda.atIndex + HiveLocal.Primitive.total 1 b.mu.atIndex :=
      b.balance
    rw [total_one, total_one, total_one] at bal
    have sc := tmul_add t bal
    show ptv y.val 0 1 - ptv y.val 1 0 = _
    omega
  · have d : ptv y.val r 1 = (t : Int) * (HiveLocal.Primitive.total (r + 1) b.lambda.atIndex +
        HiveLocal.Primitive.total 1 b.mu.atIndex) := diag_pv y r 1 (by omega) rfl
    rw [total_one, Int.mul_add] at d
    have w := row0_pv y (r + 1)
    show ptv y.val r 1 - ptv y.val (r + 1) 0 = _
    omega

/-- **Horn's first-row inequality from one integral hive**: `ν₁ ≤ λ₁ + μ₁`. -/
theorem horn_first {r : Nat} (b : PartitionBoundary (r + 1))
    (z : Fiber (r + 1) (boundaryHeight b) 1) :
    b.nu.atIndex 0 ≤ b.lambda.atIndex 0 + b.mu.atIndex 0 := by
  have g0 := stripGap_first z
  have gl := stripGap_last z
  have mono := stripGap_mono z 0 r (Nat.zero_le r) (Nat.le_refl r)
  have e1 : ((1 : Nat) : Int) = 1 := rfl
  rw [e1] at g0 gl
  omega

/-- **The forced row.** If `ν₁ = λ₁ + μ₁`, then `z(a,1) = z(a+1,0) + t μ₁` along the strip. -/
theorem forced_row {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex 0)
    (z : Fiber (m + 2) (boundaryHeight b) t) (a : Nat) (ha : a ≤ m + 1) :
    ptv z.val a 1 = ptv z.val (a + 1) 0 + (t : Int) * b.mu.atIndex 0 := by
  have g0 := stripGap_first z
  have gl := stripGap_last z
  have lo := stripGap_mono z 0 a (Nat.zero_le a) ha
  have hi := stripGap_mono z a (m + 1) ha (Nat.le_refl _)
  have sc := tmul_add t tight
  have ga : stripGap z.val a = ptv z.val a 1 - ptv z.val (a + 1) 0 := rfl
  omega

/-! ## 4. Rims of `b` and of `b̄` -/

theorem rim_consistent {m : Nat} (b : PartitionBoundary (m + 2))
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex 0) (a c : Nat)
    (h : a = 0 ∨ (1 ≤ a ∧ a + c = m + 1)) :
    boundaryHeight b ((a : Int), ((c + 1 : Nat) : Int)) =
      boundaryHeight (dropRow b tight) ((a : Int), (c : Int)) + b.nu.atIndex 0 := by
  rcases h with h | ⟨h1, h2⟩
  · subst h
    rw [bh_left' b (c + 1), bh_left' (dropRow b tight) c]
    have v : HiveLocal.Primitive.total (c + 1) b.nu.atIndex =
        b.nu.atIndex 0 + HiveLocal.Primitive.total c (dropRow b tight).nu.atIndex :=
      total_dropPart b.nu c
    omega
  · rw [bh_diag' b a (c + 1) h1 (by omega), bh_diag' (dropRow b tight) a c h1 h2]
    have l : HiveLocal.Primitive.total (m + 2) b.lambda.atIndex =
        b.lambda.atIndex 0 + HiveLocal.Primitive.total (m + 1) (dropRow b tight).lambda.atIndex :=
      total_dropPart b.lambda (m + 1)
    have u : HiveLocal.Primitive.total (c + 1) b.mu.atIndex =
        b.mu.atIndex 0 + HiveLocal.Primitive.total c (dropRow b tight).mu.atIndex :=
      total_dropPart b.mu c
    omega

/-! ## 5. Shifting rhombi one row up -/

/-- The segment one row up. -/
def rowUp (e : Segment) : Segment := ⟨(e.base.1, e.base.2 + 1), e.axis⟩

theorem rowUp_src (e : Segment) : (rowUp e).src = (e.src.1, e.src.2 + 1) := by
  obtain ⟨⟨i, j⟩, ax⟩ := e
  cases ax <;> rfl

theorem rowUp_dst (e : Segment) : (rowUp e).dst = (e.dst.1, e.dst.2 + 1) := by
  obtain ⟨⟨i, j⟩, ax⟩ := e
  cases ax <;> rfl

theorem rowUp_tip1 (e : Segment) : (rowUp e).tips.1 = (e.tips.1.1, e.tips.1.2 + 1) := by
  obtain ⟨⟨i, j⟩, ax⟩ := e
  cases ax <;> rfl

theorem rowUp_tip2 (e : Segment) : (rowUp e).tips.2 = (e.tips.2.1, e.tips.2.2 + 1) := by
  obtain ⟨⟨i, j⟩, ax⟩ := e
  cases ax
  · show ((i + 1, j + 1 - 1) : Pt) = (i + 1, j - 1 + 1)
    exact pt_congr rfl (by omega)
  · rfl
  · rfl

theorem rh_rowUp {N : Nat} {H K : Height} {s : Int}
    (hk : ∀ p, Inside N p → H p = K (p.1, p.2 + 1) - s) (e : Segment)
    (dom : DomainRhombus (Inside N) e) : rh H e = rh K (rowUp e) := by
  obtain ⟨d1, d2, d3, d4⟩ := dom
  unfold rh slack
  rw [hk _ d1, hk _ d2, hk _ d3, hk _ d4, rowUp_src, rowUp_dst, rowUp_tip1, rowUp_tip2]
  omega

theorem inside_up {N : Nat} {p : Pt} (h : Inside N p) : Inside (N + 1) (p.1, p.2 + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · show 0 ≤ p.2 + 1
    omega
  · show p.1 + (p.2 + 1) ≤ ((N + 1 : Nat) : Int)
    omega

theorem dom_rowUp {N : Nat} {e : Segment} (dom : DomainRhombus (Inside N) e) :
    DomainRhombus (Inside (N + 1)) (rowUp e) := by
  obtain ⟨d1, d2, d3, d4⟩ := dom
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rowUp_src]; exact inside_up d1
  · rw [rowUp_dst]; exact inside_up d2
  · rw [rowUp_tip1]; exact inside_up d3
  · rw [rowUp_tip2]; exact inside_up d4

/-! ## 6. Deleting the forced row -/

open Classical in
/-- Delete the first row of a height and shift it one row down (off the interior: `rim`). -/
noncomputable def lowerRow (N : Nat) (rim : Height) (z : Height) (s : Int) (p : Pt) : Int :=
  if Interior N p then z (p.1, p.2 + 1) - s else rim p

theorem lowerRow_inside {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex 0)
    (z : Fiber (m + 2) (boundaryHeight b) t) (p : Pt) (hp : Inside (m + 1) p) :
    lowerRow (m + 1) (scaled t (boundaryHeight (dropRow b tight))) z.val
        ((t : Int) * b.nu.atIndex 0) p =
      z.val (p.1, p.2 + 1) - (t : Int) * b.nu.atIndex 0 := by
  obtain ⟨p1, p2⟩ := p
  have i1 : 0 ≤ p1 := hp.1
  have i2 : 0 ≤ p2 := hp.2.1
  have i3 : p1 + p2 ≤ ((m + 1 : Nat) : Int) := hp.2.2
  obtain ⟨a, rfl⟩ : ∃ a : Nat, p1 = (a : Int) := ⟨p1.toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : Nat, p2 = (c : Int) := ⟨p2.toNat, by omega⟩
  unfold lowerRow
  by_cases hi : Interior (m + 1) ((a : Int), (c : Int))
  · rw [if_pos hi]
  · rw [if_neg hi]
    have hi' : ¬ (0 < a ∧ 0 < c ∧ a + c < m + 1) := fun h => hi (interior_nat.mpr h)
    show (t : Int) * boundaryHeight (dropRow b tight) ((a : Int), (c : Int)) =
      z.val ((a : Int), (c : Int) + 1) - (t : Int) * b.nu.atIndex 0
    have zc : z.val ((a : Int), (c : Int) + 1) = ptv z.val a (c + 1) := val_congr _ rfl (by omega)
    rw [zc]
    have st := tmul_add t tight
    by_cases hc : c = 0
    · subst hc
      have f := forced_row tight z a (by omega)
      have w := row0_pv z (a + 1)
      have l : HiveLocal.Primitive.total (a + 1) b.lambda.atIndex =
          b.lambda.atIndex 0 + HiveLocal.Primitive.total a (dropRow b tight).lambda.atIndex :=
        total_dropPart b.lambda a
      have sl := tmul_add t l
      rw [bh_row0']
      show (t : Int) * HiveLocal.Primitive.total a (dropRow b tight).lambda.atIndex =
        ptv z.val a 1 - (t : Int) * b.nu.atIndex 0
      omega
    · have hcase : a = 0 ∨ (1 ≤ a ∧ a + c = m + 1) := by omega
      have rc := rim_consistent b tight a c hcase
      have zr := fiber_rim_pv z a (c + 1) (by omega)
      rw [zr, rc, Int.mul_add]
      omega

theorem lowerRow_feasible {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex 0)
    (z : Fiber (m + 2) (boundaryHeight b) t) :
    Feasible (m + 1) (lowerRow (m + 1) (scaled t (boundaryHeight (dropRow b tight))) z.val
      ((t : Int) * b.nu.atIndex 0)) := by
  intro e dom
  rw [rh_rowUp (lowerRow_inside tight z) e dom]
  exact z.property.1 _ (dom_rowUp dom)

theorem lowerRow_rim (N : Nat) (rim z : Height) (s : Int) (p : Pt) (hp : ¬ Interior N p) :
    lowerRow N rim z s p = rim p := by
  unfold lowerRow
  rw [if_neg hp]

theorem lowerRow_inj {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex 0)
    (z z' : Fiber (m + 2) (boundaryHeight b) t)
    (e : lowerRow (m + 1) (scaled t (boundaryHeight (dropRow b tight))) z.val
        ((t : Int) * b.nu.atIndex 0) =
      lowerRow (m + 1) (scaled t (boundaryHeight (dropRow b tight))) z'.val
        ((t : Int) * b.nu.atIndex 0)) : z = z' := by
  apply Subtype.ext
  funext p
  obtain ⟨i, j⟩ := p
  by_cases hi : Interior (m + 2) (i, j)
  · have h1 : 0 < i := hi.1
    have h2 : 0 < j := hi.2.1
    have h3 : i + j < ((m + 2 : Nat) : Int) := hi.2.2
    have q : Inside (m + 1) (i, j - 1) := by
      refine ⟨?_, ?_, ?_⟩
      · show 0 ≤ i
        omega
      · show 0 ≤ j - 1
        omega
      · show i + (j - 1) ≤ ((m + 1 : Nat) : Int)
        omega
    have a := lowerRow_inside tight z _ q
    have a' := lowerRow_inside tight z' _ q
    have ee := congrFun e (i, j - 1)
    have c : z.val ((i, j - 1).1, (i, j - 1).2 + 1) = z.val (i, j) :=
      val_congr _ rfl (by show j - 1 + 1 = j; omega)
    have c' : z'.val ((i, j - 1).1, (i, j - 1).2 + 1) = z'.val (i, j) :=
      val_congr _ rfl (by show j - 1 + 1 = j; omega)
    omega
  · rw [z.property.2 _ hi, z'.property.2 _ hi]

/-! ## 7. Putting the forced row back -/

open Classical in
/-- Shift a height one row up and put it on the forced row (off the interior: `rim`). -/
noncomputable def liftRow (N : Nat) (rim : Height) (y : Height) (s : Int) (p : Pt) : Int :=
  if Interior N p then y (p.1, p.2 - 1) + s else rim p

theorem liftRow_upper {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex 0)
    (y : Fiber (m + 1) (boundaryHeight (dropRow b tight)) t) (p : Pt) (hp : Inside (m + 1) p) :
    y.val p = liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
      (p.1, p.2 + 1) - (t : Int) * b.nu.atIndex 0 := by
  obtain ⟨p1, p2⟩ := p
  have i1 : 0 ≤ p1 := hp.1
  have i2 : 0 ≤ p2 := hp.2.1
  have i3 : p1 + p2 ≤ ((m + 1 : Nat) : Int) := hp.2.2
  obtain ⟨a, rfl⟩ : ∃ a : Nat, p1 = (a : Int) := ⟨p1.toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : Nat, p2 = (c : Int) := ⟨p2.toNat, by omega⟩
  show y.val ((a : Int), (c : Int)) = liftRow (m + 2) (scaled t (boundaryHeight b)) y.val
    ((t : Int) * b.nu.atIndex 0) ((a : Int), (c : Int) + 1) - (t : Int) * b.nu.atIndex 0
  unfold liftRow
  by_cases hi : Interior (m + 2) ((a : Int), (c : Int) + 1)
  · rw [if_pos hi]
    have cv : y.val (((a : Int), (c : Int) + 1).1, ((a : Int), (c : Int) + 1).2 - 1) =
        y.val ((a : Int), (c : Int)) :=
      val_congr _ rfl (by show (c : Int) + 1 - 1 = c; omega)
    rw [cv]
    omega
  · rw [if_neg hi]
    have hcase : a = 0 ∨ (1 ≤ a ∧ a + c = m + 1) := Classical.byContradiction fun hne =>
      hi ⟨by show (0 : Int) < (a : Int); omega, by show (0 : Int) < (c : Int) + 1; omega,
        by show (a : Int) + ((c : Int) + 1) < ((m + 2 : Nat) : Int); omega⟩
    have yr : y.val ((a : Int), (c : Int)) =
        (t : Int) * boundaryHeight (dropRow b tight) ((a : Int), (c : Int)) :=
      fiber_rim_pv y a c (by omega)
    have rc := rim_consistent b tight a c hcase
    have sc : scaled t (boundaryHeight b) ((a : Int), (c : Int) + 1) =
        (t : Int) * boundaryHeight b ((a : Int), ((c + 1 : Nat) : Int)) := by
      show (t : Int) * boundaryHeight b ((a : Int), (c : Int) + 1) = _
      rw [val_congr (boundaryHeight b) (rfl : (a : Int) = a)
        (by omega : (c : Int) + 1 = ((c + 1 : Nat) : Int))]
    rw [yr, sc, rc, Int.mul_add]
    omega

theorem liftRow_rim (N : Nat) (rim y : Height) (s : Int) (p : Pt) (hp : ¬ Interior N p) :
    liftRow N rim y s p = rim p := by
  unfold liftRow
  rw [if_neg hp]

theorem liftRow_feasible {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex 0)
    (y : Fiber (m + 1) (boundaryHeight (dropRow b tight)) t) :
    Feasible (m + 2) (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val
      ((t : Int) * b.nu.atIndex 0)) := by
  -- values on the two bottom rows
  have up : ∀ a c : Nat, a + c ≤ m + 1 →
      ptv (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0))
        a (c + 1) = ptv y.val a c + (t : Int) * b.nu.atIndex 0 := by
    intro a c h
    have u := liftRow_upper tight y ((a : Int), (c : Int)) (inside_nat h)
    have cv : liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
        (((a : Int), (c : Int)).1, ((a : Int), (c : Int)).2 + 1) =
        ptv (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0))
          a (c + 1) :=
      val_congr _ rfl (by show (c : Int) + 1 = ((c + 1 : Nat) : Int); omega)
    have yv : y.val ((a : Int), (c : Int)) = ptv y.val a c := rfl
    omega
  have row0 : ∀ a : Nat,
      ptv (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0))
        a 0 = (t : Int) * HiveLocal.Primitive.total a b.lambda.atIndex := by
    intro a
    have r := liftRow_rim (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
      ((a : Int), ((0 : Nat) : Int)) (fun hi => by have := interior_nat.mp hi; omega)
    show liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
      ((a : Int), ((0 : Nat) : Int)) = _
    rw [r]
    show (t : Int) * boundaryHeight b ((a : Int), ((0 : Nat) : Int)) = _
    rw [bh_row0']
  have st := tmul_add t tight
  -- rhombi off the bottom row: shifted rhombi of `y`
  have shifted : ∀ e : Segment, DomainRhombus (Inside (m + 1)) e →
      0 ≤ rh (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0))
        (rowUp e) := fun e dom => by
    rw [← rh_rowUp (liftRow_upper tight y) e dom]
    exact y.property.1 e dom
  intro e dom
  obtain ⟨⟨i, j⟩, ax⟩ := e
  have d := dom
  cases ax with
  | east =>
    simp only [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at d
    by_cases hj : j = 1
    · subst hj
      obtain ⟨a, rfl⟩ : ∃ a : Nat, i = (a : Int) := ⟨i.toNat, by omega⟩
      have ha : a ≤ m := by omega
      show 0 ≤ liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((a : Int), 1) +
        liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((a : Int) + 1, 1) -
        liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((a : Int), 1 + 1) -
        liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((a : Int) + 1, 1 - 1)
      have v1 := up a 0 (by omega)
      have v2 := up (a + 1) 0 (by omega)
      have v3 := up a 1 (by omega)
      have v4 := row0 (a + 1)
      have c1 : liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((a : Int), 1) =
          ptv (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0))
            a (0 + 1) := val_congr _ rfl (by omega)
      have c2 : liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((a : Int) + 1, 1) =
          ptv (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0))
            (a + 1) (0 + 1) := val_congr _ (by omega) (by omega)
      have c3 : liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((a : Int), 1 + 1) =
          ptv (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0))
            a (1 + 1) := val_congr _ rfl (by omega)
      have c4 : liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((a : Int) + 1, 1 - 1) =
          ptv (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0))
            (a + 1) 0 := val_congr _ (by omega) (by omega)
      have y0 := row0_pv y a
      have y1 := row0_pv y (a + 1)
      have g := stripGap_mono y a m ha (Nat.le_refl m)
      have gl := stripGap_last y
      have ga : stripGap y.val a = ptv y.val a 1 - ptv y.val (a + 1) 0 := rfl
      have mu1 : (dropRow b tight).mu.atIndex 0 = b.mu.atIndex (0 + 1) := dropPart_atIndex b.mu 0
      have mu2 := tmul_le t (atIndex_succ_le b.mu 0)
      have l : HiveLocal.Primitive.total (a + 1) b.lambda.atIndex =
          b.lambda.atIndex 0 + HiveLocal.Primitive.total a (dropRow b tight).lambda.atIndex :=
        total_dropPart b.lambda a
      have sl := tmul_add t l
      rw [mu1] at gl
      omega
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact shifted ⟨(i, j'), Axis.east⟩ (by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [Inside, Segment.src, Segment.dst, Segment.tips, neighbor] <;> omega)
  | north =>
    simp only [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at d
    by_cases hj : j = 0
    · subst hj
      obtain ⟨k, hk⟩ : ∃ k : Nat, i = (k : Int) + 1 := ⟨(i - 1).toNat, by omega⟩
      subst hk
      have hkm : k + 2 ≤ m + 2 := by omega
      show 0 ≤ liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((k : Int) + 1, 0) +
        liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((k : Int) + 1, 0 + 1) -
        liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((k : Int) + 1 - 1, 0 + 1) -
        liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((k : Int) + 1 + 1, 0)
      have v1 := row0 (k + 1)
      have v2 := up (k + 1) 0 (by omega)
      have v3 := up k 0 (by omega)
      have v4 := row0 (k + 2)
      have c1 : liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((k : Int) + 1, 0) =
          ptv (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0))
            (k + 1) 0 := val_congr _ (by omega) (by omega)
      have c2 : liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((k : Int) + 1, 0 + 1) =
          ptv (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0))
            (k + 1) (0 + 1) := val_congr _ (by omega) (by omega)
      have c3 : liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((k : Int) + 1 - 1, 0 + 1) =
          ptv (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0))
            k (0 + 1) := val_congr _ (by omega) (by omega)
      have c4 : liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((k : Int) + 1 + 1, 0) =
          ptv (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0))
            (k + 2) 0 := val_congr _ (by omega) (by omega)
      have y0 := row0_pv y k
      have y1 := row0_pv y (k + 1)
      have t1 : HiveLocal.Primitive.total (k + 2) b.lambda.atIndex =
          HiveLocal.Primitive.total (k + 1) b.lambda.atIndex + b.lambda.atIndex (k + 1) := rfl
      have t2 : HiveLocal.Primitive.total (k + 1) (dropRow b tight).lambda.atIndex =
          HiveLocal.Primitive.total k (dropRow b tight).lambda.atIndex +
            (dropRow b tight).lambda.atIndex k := rfl
      have t3 : (dropRow b tight).lambda.atIndex k = b.lambda.atIndex (k + 1) :=
        dropPart_atIndex b.lambda k
      have s1 := tmul_add t t1
      have s2 := tmul_add t t2
      rw [t3] at s2
      omega
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact shifted ⟨(i, j'), Axis.north⟩ (by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [Inside, Segment.src, Segment.dst, Segment.tips, neighbor] <;> omega)
  | diag =>
    simp only [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at d
    by_cases hj : j = 0
    · subst hj
      obtain ⟨a, rfl⟩ : ∃ a : Nat, i = (a : Int) := ⟨i.toNat, by omega⟩
      have ha : a + 2 ≤ m + 2 := by omega
      show 0 ≤ liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((a : Int) + 1, 0) +
        liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((a : Int), 0 + 1) -
        liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((a : Int), 0) -
        liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((a : Int) + 1, 0 + 1)
      have v1 := row0 (a + 1)
      have v2 := up a 0 (by omega)
      have v3 := row0 a
      have v4 := up (a + 1) 0 (by omega)
      have c1 : liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((a : Int) + 1, 0) =
          ptv (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0))
            (a + 1) 0 := val_congr _ (by omega) (by omega)
      have c2 : liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((a : Int), 0 + 1) =
          ptv (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0))
            a (0 + 1) := val_congr _ rfl (by omega)
      have c3 : liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((a : Int), 0) =
          ptv (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0))
            a 0 := val_congr _ rfl (by omega)
      have c4 : liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0)
          ((a : Int) + 1, 0 + 1) =
          ptv (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0))
            (a + 1) (0 + 1) := val_congr _ (by omega) (by omega)
      have y0 := row0_pv y a
      have y1 := row0_pv y (a + 1)
      have t1 : HiveLocal.Primitive.total (a + 1) b.lambda.atIndex =
          HiveLocal.Primitive.total a b.lambda.atIndex + b.lambda.atIndex a := rfl
      have t2 : HiveLocal.Primitive.total (a + 1) (dropRow b tight).lambda.atIndex =
          HiveLocal.Primitive.total a (dropRow b tight).lambda.atIndex +
            (dropRow b tight).lambda.atIndex a := rfl
      have t3 : (dropRow b tight).lambda.atIndex a = b.lambda.atIndex (a + 1) :=
        dropPart_atIndex b.lambda a
      have s1 := tmul_add t t1
      have s2 := tmul_add t t2
      have dec := tmul_le t (atIndex_succ_le b.lambda a)
      rw [t3] at s2
      omega
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact shifted ⟨(i, j'), Axis.diag⟩ (by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [Inside, Segment.src, Segment.dst, Segment.tips, neighbor] <;> omega)

theorem liftRow_inj {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex 0)
    (y y' : Fiber (m + 1) (boundaryHeight (dropRow b tight)) t)
    (e : liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0) =
      liftRow (m + 2) (scaled t (boundaryHeight b)) y'.val ((t : Int) * b.nu.atIndex 0)) :
    y = y' := by
  apply Subtype.ext
  funext p
  by_cases hi : Interior (m + 1) p
  · have hin : Inside (m + 1) p := ⟨Int.le_of_lt hi.1, Int.le_of_lt hi.2.1, Int.le_of_lt hi.2.2⟩
    rw [liftRow_upper tight y p hin, liftRow_upper tight y' p hin, e]
  · rw [y.property.2 p hi, y'.property.2 p hi]

/-! ## 8. Equal stretching functions -/

theorem count_le_of_inj {α β : Type} {A : List α} {B : List β} (ndA : A.Nodup)
    (allB : ∀ x, x ∈ B) (g : α → β) (inj : ∀ x y, g x = g y → x = y) :
    A.length ≤ B.length := by
  have nd := EffLean.nodup_map_of_inj g inj A ndA
  have le := EffLean.nodup_length_le nd (fun x _ => allB x)
  rw [List.length_map] at le
  exact le

/-- An injection of integral hives bounds the stretching functions (any two ranks). -/
theorem stretch_le_of_inj {n n' : Nat} (b : PartitionBoundary n) (b' : PartitionBoundary n')
    (t : Nat) (g : Fiber n (boundaryHeight b) t → Fiber n' (boundaryHeight b') t)
    (inj : ∀ x y, g x = g y → x = y) : signedStretch b t ≤ signedStretch b' t := by
  obtain ⟨A, ndA, -, lenA⟩ := (littlewood_richardson_hives (boundaryHeight_rim b)).hiveCount t
  obtain ⟨B, -, allB, lenB⟩ := (littlewood_richardson_hives (boundaryHeight_rim b')).hiveCount t
  have eA : A.length = signedStretch b t := lenA
  have eB : B.length = signedStretch b' t := lenB
  rw [← eA, ← eB]
  exact count_le_of_inj ndA allB g inj

/-- **Forced first row**: if `ν₁ = λ₁ + μ₁`, then `f_b(t) = f_{b̄}(t)` for every `t`, with
    `b̄ = (λ₂…, μ₂…, ν₂…)` of rank one less. -/
theorem stretch_dropRow {m : Nat} (b : PartitionBoundary (m + 2))
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex 0) (t : Nat) :
    signedStretch b t = signedStretch (dropRow b tight) t := by
  apply Nat.le_antisymm
  · exact stretch_le_of_inj b (dropRow b tight) t
      (fun z => ⟨lowerRow (m + 1) (scaled t (boundaryHeight (dropRow b tight))) z.val
          ((t : Int) * b.nu.atIndex 0),
        lowerRow_feasible tight z, fun p hp => lowerRow_rim _ _ _ _ p hp⟩)
      (fun z z' h => lowerRow_inj tight z z' (congrArg Subtype.val h))
  · exact stretch_le_of_inj (dropRow b tight) b t
      (fun y => ⟨liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0),
        liftRow_feasible tight y, fun p hp => liftRow_rim _ _ _ _ p hp⟩)
      (fun y y' h => liftRow_inj tight y y' (congrArg Subtype.val h))

theorem weight_dropRow {m : Nat} (b : PartitionBoundary (m + 2))
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex 0) :
    (weight (dropRow b tight) : Int) + b.nu.atIndex 0 = (weight b : Int) := by
  have w := weight_cast b (by omega)
  have w' := weight_cast (dropRow b tight) (by omega)
  have v : HiveLocal.Primitive.total (m + 2) b.nu.atIndex =
      b.nu.atIndex 0 + HiveLocal.Primitive.total (m + 1) (dropRow b tight).nu.atIndex :=
    total_dropPart b.nu (m + 1)
  omega

/-! ## 9. The induction with forced rows -/

/-- `b` has the stretching function of a boundary of smaller weight (any rank). -/
def Lighter {n : Nat} (b : PartitionBoundary n) : Prop :=
  ∃ (n' : Nat) (b' : PartitionBoundary n'),
    (∀ t, signedStretch b' t = signedStretch b t) ∧ weight b' < weight b

/-- A forced first row with `ν₁ ≥ 1` makes `b` lighter. -/
theorem lighter_of_tight {m : Nat} (b : PartitionBoundary (m + 2))
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex 0) (pos : 0 < b.nu.atIndex 0) :
    Lighter b :=
  ⟨m + 1, dropRow b tight, fun t => (stretch_dropRow b tight t).symm, by
    have := weight_dropRow b tight
    omega⟩

/-- In rank `≤ 1` there is no interior point, hence at most one integral hive. -/
theorem stretch_le_one_of_rank {n : Nat} (b : PartitionBoundary n) (hn : n ≤ 1) (t : Nat) :
    signedStretch b t ≤ 1 := by
  obtain ⟨A, ndA, -, lenA⟩ := (littlewood_richardson_hives (boundaryHeight_rim b)).hiveCount t
  have eA : A.length = signedStretch b t := lenA
  rw [← eA]
  have same : ∀ x y : Fiber n (boundaryHeight b) t, x = y := fun x y => by
    apply Subtype.ext
    funext p
    have np : ¬ Interior n p := fun h => by
      have h1 : 0 < p.1 := h.1
      have h2 : 0 < p.2 := h.2.1
      have h3 : p.1 + p.2 < (n : Int) := h.2.2
      omega
    rw [x.property.2 p np, y.property.2 p np]
  have le := count_le_of_inj ndA (B := [()]) (fun x => by cases x; exact List.mem_singleton.mpr rfl)
    (fun _ => ()) (fun x y _ => same x y)
  exact le

/-- Irreducible, and not lighter. -/
def RowReduced {n : Nat} (b : PartitionBoundary n) : Prop := Irreducible b ∧ ¬ Lighter b

/-- Reduced boundaries have rank at least two. -/
theorem rowReduced_rank {n : Nat} {b : PartitionBoundary n} (red : RowReduced b) : 2 ≤ n :=
  Classical.byContradiction fun h => by
    have := stretch_le_one_of_rank b (by omega) 1
    have := red.1.1
    omega

/-- **Shape of the reduced class**: rank `≥ 2`, `ν₁ = 0` or `ν₁ < λ₁ + μ₁`, and `λ_n = μ_n = 0` or
    `ν` the rectangle `(λ_n + μ_n)^n`. -/
theorem rowReduced_shape {m : Nat} {b : PartitionBoundary (m + 2)} (red : RowReduced b) :
    (b.nu.atIndex 0 = 0 ∨ b.nu.atIndex 0 < b.lambda.atIndex 0 + b.mu.atIndex 0) ∧
    ((b.lambda.part ⟨m + 1, by omega⟩ = 0 ∧ b.mu.part ⟨m + 1, by omega⟩ = 0) ∨
      (∀ k, b.nu.part k = b.lambda.part ⟨m + 1, by omega⟩ + b.mu.part ⟨m + 1, by omega⟩)) := by
  have pos : 1 ≤ signedStretch b 1 := by have := red.1.1; omega
  obtain ⟨z⟩ := fiber_of_pos pos
  have horn := horn_first b z
  have nn := atIndex_nonneg b.nu 0
  refine ⟨?_, irreducible_no_columns red.1 ⟨m + 1, by omega⟩ rfl⟩
  by_cases e : b.nu.atIndex 0 = 0
  · exact Or.inl e
  · refine Or.inr ?_
    by_cases tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex 0
    · exact absurd (lighter_of_tight b tight (by omega)) red.2
    · omega

/-- **LR-only induction with forced rows, up to a level `L`.** -/
theorem growth_of_rowReduced_upto (D : Nat → Nat) (mono : ∀ a b, a ≤ b → D a ≤ D b)
    (split : ∀ p q, 2 ≤ p → 2 ≤ q → D p + D q ≤ D (p + q - 1)) (L : Nat)
    (irr : ∀ (n : Nat) (b : PartitionBoundary n), RowReduced b → signedStretch b 1 ≤ L →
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
    refine growth_step D mono split b pos (fun h => ?_)
      (fun n' b' p' lt => ihc _ lt _ n' b' rfl rfl p' (by omega))
      (fun b' e lw => ihw _ lw n b' e rfl pos hL)
    by_cases lt : Lighter b
    · obtain ⟨n', b', same, lw⟩ := lt
      have g := ihw _ lw n' b' (same 1) rfl pos hL
      exact growth_of_le (fun t => Nat.le_of_eq (same t).symm) g
    · exact irr n b ⟨h, lt⟩ hL
  intro n b pos hL
  exact main _ _ n b rfl rfl pos hL

/-- One growth exponent for the reduced boundaries of multiplicity `c` (all ranks). -/
def RowReducedBounded (c : Nat) : Prop :=
  ∃ d, ∀ (n : Nat) (b : PartitionBoundary n), RowReduced b → signedStretch b 1 = c →
    LeanCycles.GrowthDegree (signedStretch b) d

theorem bounded_upto_rowReduced (L : Nat) (h : ∀ c, 2 ≤ c → c ≤ L → RowReducedBounded c) :
    ∀ c, 1 ≤ c → c ≤ L → Bounded c := by
  have choice : ∀ c, ∃ d, 2 ≤ c → c ≤ L → ∀ (n : Nat) (b : PartitionBoundary n),
      RowReduced b → signedStretch b 1 = c → LeanCycles.GrowthDegree (signedStretch b) d := by
    intro c
    by_cases hc : 2 ≤ c ∧ c ≤ L
    · obtain ⟨d, hd⟩ := h c hc.1 hc.2
      exact ⟨d, fun _ _ => hd⟩
    · exact ⟨0, fun h2 hL => absurd ⟨h2, hL⟩ hc⟩
  obtain ⟨B, hB⟩ := Classical.axiomOfChoice choice
  have all := growth_of_rowReduced_upto (accum B) (accum_mono B) (accum_split B) L
    (fun n b hb hL => LeanCycles.growth_mono (le_accum B _) (hB _ hb.1.1 hL n b hb rfl))
  intro c hc hL
  exact ⟨accum B c, fun n b e => by
    rw [← e]
    exact all n b (by omega) (by omega)⟩

/-- **KTT 3.3 ⇔ bounded reduced classes.** -/
theorem ktt33_iff_rowReduced_bounded :
    EffLean.KTT33 ↔ ∀ c, 2 ≤ c → RowReducedBounded c := by
  constructor
  · intro k c hc
    obtain ⟨d, hd⟩ := bounded_of_ktt33 k c (by omega)
    exact ⟨d, fun n b _ e => hd n b e⟩
  · intro h
    exact ktt33_of_bounded (fun c hc =>
      bounded_upto_rowReduced c (fun c' h2 _ => h c' h2) c hc (Nat.le_refl c))

/-- **Minimal counterexamples, with forced rows removed.** If KTT 3.3 fails, there is a least
    `c ≥ 2` at which it fails; below it every class is bounded, and for every exponent `d` some
    `RowReduced` boundary of multiplicity `c` has no growth exponent `d` and a `ν` with more
    than `N` nonzero parts whenever `tri (N - 1) ≤ d`. -/
theorem minimal_counterexample_rowReduced (fail : ¬ EffLean.KTT33) :
    ∃ c, 2 ≤ c ∧ (∀ c', 1 ≤ c' → c' < c → Bounded c') ∧ ¬ Bounded c ∧
      ∀ d, ∃ (n : Nat) (b : PartitionBoundary n), RowReduced b ∧ signedStretch b 1 = c ∧
        ¬ LeanCycles.GrowthDegree (signedStretch b) d ∧
        ∀ N, (∀ r, N ≤ r → b.nu.atIndex r = 0) → d < Poly.tri (N - 1) := by
  have some : ∃ c, 2 ≤ c ∧ ¬ RowReducedBounded c := by
    refine Classical.byContradiction fun none => fail ?_
    exact ktt33_iff_rowReduced_bounded.mpr
      (fun c hc => Classical.byContradiction fun nb => none ⟨c, hc, nb⟩)
  obtain ⟨c, hc⟩ := some
  obtain ⟨c₀, ⟨two, nb⟩, least⟩ :=
    exists_least (P := fun c => 2 ≤ c ∧ ¬ RowReducedBounded c) c hc
  have belowRed : ∀ c', 2 ≤ c' → c' ≤ c₀ - 1 → RowReducedBounded c' := fun c' h2 hle =>
    Classical.byContradiction fun nb' => by
      have := least c' ⟨h2, nb'⟩
      omega
  have belowB := bounded_upto_rowReduced (c₀ - 1) belowRed
  refine ⟨c₀, two, fun c' h1 hlt => belowB c' h1 (by omega), fun bd => nb ?_, fun d => ?_⟩
  · obtain ⟨d, hd⟩ := bd
    exact ⟨d, fun n b _ e => hd n b e⟩
  · refine Classical.byContradiction fun none => nb ⟨d, fun n b hb e => ?_⟩
    refine Classical.byContradiction fun ng => none ⟨n, b, hb, e, ng, fun N hN => ?_⟩
    refine Classical.byContradiction fun hlt => ng ?_
    exact LeanCycles.growth_mono (by omega) (Poly.growth_degree_of_length b hN)

/-- Reduced, and `ν` too long for the parts bound `tri (N - 1)` to give `D(c)`. -/
def LongRowReduced {n : Nat} (D : Nat → Nat) (b : PartitionBoundary n) : Prop :=
  RowReduced b ∧
    ∀ N, (∀ r, N ≤ r → b.nu.atIndex r = 0) → D (signedStretch b 1) < Poly.tri (N - 1)

/-- **LR-only induction with forced rows, effective form.** -/
theorem growth_of_longRowReduced (D : Nat → Nat) (mono : ∀ a b, a ≤ b → D a ≤ D b)
    (split : ∀ p q, 2 ≤ p → 2 ≤ q → D p + D q ≤ D (p + q - 1))
    (irr : ∀ (n : Nat) (b : PartitionBoundary n), LongRowReduced D b →
      LeanCycles.GrowthDegree (signedStretch b) (D (signedStretch b 1))) :
    ∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      LeanCycles.GrowthDegree (signedStretch b) (D (signedStretch b 1)) :=
  fun n b pos => growth_of_rowReduced_upto D mono split (signedStretch b 1) (fun n' b' hb _ => by
    by_cases long : ∀ N, (∀ r, N ≤ r → b'.nu.atIndex r = 0) →
        D (signedStretch b' 1) < Poly.tri (N - 1)
    · exact irr n' b' ⟨hb, long⟩
    · refine Classical.byContradiction fun ng => long fun N hN => ?_
      refine Classical.byContradiction fun hlt => ng ?_
      exact LeanCycles.growth_mono (by omega) (Poly.growth_degree_of_length b' hN))
    n b pos (Nat.le_refl _)

/-- **KTT 3.3 and the effective bounds from the reduced long class** (`D = Dq`). -/
theorem ktt33_rowReduced
    (irr : ∀ (n : Nat) (b : PartitionBoundary n), LongRowReduced EffLean.Dq b →
      LeanCycles.GrowthDegree (signedStretch b) (EffLean.Dq (signedStretch b 1))) :
    EffLean.KTT33 ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      LeanCycles.GrowthDegree (signedStretch b) (EffLean.Dq (signedStretch b 1))) ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      ∃ coefficients : List Int,
        coefficients.length ≤ EffLean.Dq (signedStretch b 1) + 1 ∧
        (∀ t : Nat, evaluate coefficients t =
          (Poly.fact (EffLean.Dq (signedStretch b 1)) : Int) * (signedStretch b t : Int)) ∧
        evaluate coefficients 0 = (Poly.fact (EffLean.Dq (signedStretch b 1)) : Int)) ∧
    (∀ (n n' : Nat) (b : PartitionBoundary n) (b' : PartitionBoundary n'),
      1 ≤ signedStretch b 1 → signedStretch b' 1 = signedStretch b 1 →
      (∀ t, 1 ≤ t → t ≤ EffLean.Dq (signedStretch b 1) → signedStretch b t = signedStretch b' t) →
      ∀ t, signedStretch b t = signedStretch b' t) :=
  EffLean.lr_bounds_of_growth EffLean.Dq
    (growth_of_longRowReduced EffLean.Dq EffLean.Dq_admissible.mono EffLean.Dq_admissible.split irr)

/-! ## 10. The shape of the reduced class, every rank -/

theorem total_zero_of {f : Nat → Int} :
    ∀ m, (∀ k, k < m → f k = 0) → HiveLocal.Primitive.total m f = 0
  | 0, _ => rfl
  | m + 1, h => by
    have ih := total_zero_of m (fun k hk => h k (by omega))
    have hm := h m (by omega)
    show HiveLocal.Primitive.total m f + f m = 0
    omega

/-- Irreducible boundaries have `ν₁ ≥ 1`: if `ν₁ = 0`, then `b = 0 = 2·b` is a proper dilation
    of itself (with `c(b) ≥ 1`). -/
theorem irreducible_nu_pos {n : Nat} {b : PartitionBoundary n} (irr : Irreducible b)
    (hn : 1 ≤ n) : 0 < b.nu.atIndex 0 := by
  refine Classical.byContradiction fun h =>
    irr.2.1 ⟨b, 2, Nat.le_refl 2, by have := irr.1; omega, ?_⟩
  let z0 : Fin n := ⟨0, by omega⟩
  have nn := atIndex_nonneg b.nu 0
  have a0 : b.nu.atIndex 0 = (b.nu.part z0 : Int) := part_atIndex b.nu z0
  have nuk : ∀ k : Fin n, b.nu.part k = 0 := fun k => by
    have d := b.nu.decreasing z0 k (by show 0 ≤ k.val; omega)
    omega
  have nuz : ∀ k, k < n → b.nu.atIndex k = 0 := fun k hk => by
    have e1 : b.nu.atIndex k = (b.nu.part ⟨k, hk⟩ : Int) := part_atIndex b.nu ⟨k, hk⟩
    have e2 := nuk ⟨k, hk⟩
    omega
  have tn := total_zero_of n nuz
  have bal := b.balance
  simp only [HiveFlowTransport.Partition.size] at bal
  have zero_of : ∀ p : HiveFlowTransport.Partition n,
      HiveLocal.Primitive.total n p.atIndex ≤ 0 → ∀ k : Fin n, p.part k = 0 := fun p hp k => by
    have g := total_ge_term (f := p.atIndex) (fun j => atIndex_nonneg p j) n k.val k.isLt
    have a := part_atIndex p k
    omega
  have tl := Poly.total_nonneg_of (f := b.lambda.atIndex) n (fun k _ => atIndex_nonneg _ k)
  have tm := Poly.total_nonneg_of (f := b.mu.atIndex) n (fun k _ => atIndex_nonneg _ k)
  have lz := zero_of b.lambda (by omega)
  have mz := zero_of b.mu (by omega)
  exact boundary_ext
    (partition_ext fun k => by
      show b.lambda.part k = 2 * b.lambda.part k
      have := lz k
      omega)
    (partition_ext fun k => by
      show b.mu.part k = 2 * b.mu.part k
      have := mz k
      omega)
    (partition_ext fun k => by
      show b.nu.part k = 2 * b.nu.part k
      have := nuk k
      omega)

/-- **Shape of the reduced class, every rank.** A `RowReduced` boundary of rank `n` has
    `n ≥ 2`, `1 ≤ ν₁ < λ₁ + μ₁`, and either `λ_n = μ_n = 0` or `ν = (λ_n + μ_n)^n`. -/
theorem rowReduced_shape_all {n : Nat} {b : PartitionBoundary n} (red : RowReduced b) :
    2 ≤ n ∧ 0 < b.nu.atIndex 0 ∧ b.nu.atIndex 0 < b.lambda.atIndex 0 + b.mu.atIndex 0 ∧
    ((b.lambda.atIndex (n - 1) = 0 ∧ b.mu.atIndex (n - 1) = 0) ∨
      ∀ k, k < n → b.nu.atIndex k = b.lambda.atIndex (n - 1) + b.mu.atIndex (n - 1)) := by
  have two := rowReduced_rank red
  have pos := irreducible_nu_pos red.1 (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have first := (rowReduced_shape red).1
  let last : Fin (m + 2) := ⟨m + 1, by omega⟩
  have cols := irreducible_no_columns red.1 last rfl
  have al : b.lambda.atIndex (m + 2 - 1) = (b.lambda.part last : Int) :=
    part_atIndex b.lambda last
  have am : b.mu.atIndex (m + 2 - 1) = (b.mu.part last : Int) := part_atIndex b.mu last
  refine ⟨two, pos, by omega, ?_⟩
  rcases cols with ⟨hl, hm⟩ | hn
  · left
    omega
  · right
    intro k hk
    have an : b.nu.atIndex k = (b.nu.part ⟨k, hk⟩ : Int) := part_atIndex b.nu ⟨k, hk⟩
    have hk' := hn ⟨k, hk⟩
    omega

/-- **Minimal counterexamples, packaged.** If KTT 3.3 fails, there is a least `c ≥ 2` at which
    it fails (every `1 ≤ c' < c` bounded, `c` not), and for every exponent `d` a boundary `b`
    (some rank `n`) with `c(b) = c` and no growth exponent `d` which is `RowReduced` (not a
    proper dilation, not hive decomposable, not lighter), has more than `N` nonzero parts in
    `ν` whenever `tri (N - 1) ≤ d`, rank `n ≥ 2`, `1 ≤ ν₁ < λ₁ + μ₁`, and `λ_n = μ_n = 0` or
    `ν` rectangular. -/
theorem minimal_counterexample_shape (fail : ¬ EffLean.KTT33) :
    ∃ c, 2 ≤ c ∧ (∀ c', 1 ≤ c' → c' < c → Bounded c') ∧ ¬ Bounded c ∧
      ∀ d, ∃ (n : Nat) (b : PartitionBoundary n), RowReduced b ∧ signedStretch b 1 = c ∧
        ¬ LeanCycles.GrowthDegree (signedStretch b) d ∧
        (∀ N, (∀ r, N ≤ r → b.nu.atIndex r = 0) → d < Poly.tri (N - 1)) ∧
        2 ≤ n ∧ 0 < b.nu.atIndex 0 ∧ b.nu.atIndex 0 < b.lambda.atIndex 0 + b.mu.atIndex 0 ∧
        ((b.lambda.atIndex (n - 1) = 0 ∧ b.mu.atIndex (n - 1) = 0) ∨
          ∀ k, k < n → b.nu.atIndex k = b.lambda.atIndex (n - 1) + b.mu.atIndex (n - 1)) := by
  obtain ⟨c, two, below, nb, each⟩ := minimal_counterexample_rowReduced fail
  refine ⟨c, two, below, nb, fun d => ?_⟩
  obtain ⟨n, b, red, e, ng, long⟩ := each d
  exact ⟨n, b, red, e, ng, long, rowReduced_shape_all red⟩

end Realize
