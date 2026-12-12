import RealizeRow

/-!
# Realize · forced columns along the `ν` side

Along the `ν` side the gaps `L(j) = z(1,j) - z(0,j+1)` are non-decreasing (one east rhombus
each, `leftGap_mono`), from `L(0) = t(λ₁ - ν₁)` to `L(n-1) = -t μ_n`; so every integral hive
gives `ν₁ ≥ λ₁ + μ_n` (`horn_left`).

If it is tight, `ν₁ = λ₁ + μ_n`, every gap equals `-t μ_n`: the column next to the `ν` side is
forced (`forced_col`). Deleting the `ν` side and shifting one column left is then a bijection
between the integral hives of `t·b` and those of `t·b̃`, where `b̃ = (λ₂…, (μ₁ … μ_{n-1}), ν₂…)`
has rank one less (`lowerCol`, `liftCol`; the inverse needs `L ≤ -t μ_{n-1} ≤ -t μ_n` of the
smaller hive for the north rhombi on the seam). Hence `f_b = f_{b̃}` (`stretch_dropCol`) and
`|ν̃| = |ν| - ν₁` (`weight_dropCol`): `b` is `Lighter` (`lighter_of_colTight`).

So `RowReduced` boundaries satisfy `λ₁ + μ_n < ν₁ < λ₁ + μ₁` (`rowReduced_shape_full`); with
the column reduction of `RealizeFlat`/`RealizeHorn` this forces `λ_n = μ_n = 0` and
`λ₁ < ν₁ < λ₁ + μ₁` (`rowReduced_final`), and the minimal counterexample carries all of it
(`minimal_counterexample_final`).
-/

namespace Realize

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays PolynomialGrowth

/-! ## 1. Dropping the last part -/

/-- Delete the last part. -/
def dropLastPart {n : Nat} (p : HiveFlowTransport.Partition (n + 1)) :
    HiveFlowTransport.Partition n where
  part k := p.part ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  decreasing i j h := p.decreasing ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (by
      show i.val ≤ j.val
      exact h)

theorem dropLastPart_atIndex {n : Nat} (p : HiveFlowTransport.Partition (n + 1)) (k : Nat)
    (hk : k < n) : (dropLastPart p).atIndex k = p.atIndex k := by
  unfold HiveFlowTransport.Partition.atIndex
  rw [dif_pos hk, dif_pos (by omega : k < n + 1)]
  rfl

theorem total_dropLastPart {n : Nat} (p : HiveFlowTransport.Partition (n + 1)) (m : Nat)
    (hm : m ≤ n) : HiveLocal.Primitive.total m (dropLastPart p).atIndex =
      HiveLocal.Primitive.total m p.atIndex :=
  HiveLocal.Primitive.total_congr m _ _ (fun j hj => dropLastPart_atIndex p j (by omega))

/-- Delete `λ₁`, `μ_n` and `ν₁`; balanced when `ν₁ = λ₁ + μ_n`. -/
def dropCol {n : Nat} (b : PartitionBoundary (n + 1))
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex n) : PartitionBoundary n where
  lambda := dropPart b.lambda
  mu := dropLastPart b.mu
  nu := dropPart b.nu
  balance := by
    have bal := b.balance
    have l := total_dropPart b.lambda n
    have v := total_dropPart b.nu n
    have u := total_dropLastPart b.mu n (Nat.le_refl n)
    have u' : HiveLocal.Primitive.total (n + 1) b.mu.atIndex =
        HiveLocal.Primitive.total n b.mu.atIndex + b.mu.atIndex n := rfl
    simp only [HiveFlowTransport.Partition.size] at bal ⊢
    omega

/-! ## 2. The strip along the `ν` side and Horn's inequality `ν₁ ≥ λ₁ + μ_n` -/

theorem east_nat {N : Nat} {m : Height} {t : Nat} (y : Fiber N m t) (i c : Nat)
    (h : i + c + 2 ≤ N) :
    ptv y.val i (c + 2) + ptv y.val (i + 1) c ≤ ptv y.val i (c + 1) + ptv y.val (i + 1) (c + 1) := by
  have dom : DomainRhombus (Inside N) ⟨((i : Int), ((c + 1 : Nat) : Int)), Axis.east⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Inside, Segment.src, Segment.dst, Segment.tips, neighbor] <;> omega
  have r : 0 ≤ y.val ((i : Int), ((c + 1 : Nat) : Int)) +
      y.val ((i : Int) + 1, ((c + 1 : Nat) : Int)) -
      y.val ((i : Int), ((c + 1 : Nat) : Int) + 1) -
      y.val ((i : Int) + 1, ((c + 1 : Nat) : Int) - 1) := y.property.1 _ dom
  have e0 : y.val ((i : Int), ((c + 1 : Nat) : Int)) = ptv y.val i (c + 1) := rfl
  have e1 : y.val ((i : Int) + 1, ((c + 1 : Nat) : Int)) = ptv y.val (i + 1) (c + 1) :=
    val_congr _ (by omega) rfl
  have e2 : y.val ((i : Int), ((c + 1 : Nat) : Int) + 1) = ptv y.val i (c + 2) :=
    val_congr _ rfl (by omega)
  have e3 : y.val ((i : Int) + 1, ((c + 1 : Nat) : Int) - 1) = ptv y.val (i + 1) c :=
    val_congr _ (by omega) (by omega)
  omega

/-- The gap `L(j) = h(1,j) - h(0,j+1)` along the `ν` side. -/
def leftGap (h : Height) (j : Nat) : Int := ptv h 1 j - ptv h 0 (j + 1)

theorem leftGap_step {r : Nat} {m : Height} {t : Nat} (y : Fiber (r + 1) m t) (j : Nat)
    (hj : j + 1 ≤ r) : leftGap y.val j ≤ leftGap y.val (j + 1) := by
  have s : ptv y.val 0 (j + 2) + ptv y.val 1 j ≤ ptv y.val 0 (j + 1) + ptv y.val 1 (j + 1) :=
    east_nat y 0 j (by omega)
  show ptv y.val 1 j - ptv y.val 0 (j + 1) ≤ ptv y.val 1 (j + 1) - ptv y.val 0 (j + 2)
  omega

theorem leftGap_mono {r : Nat} {m : Height} {t : Nat} (y : Fiber (r + 1) m t) :
    ∀ j₁ j₂, j₁ ≤ j₂ → j₂ ≤ r → leftGap y.val j₁ ≤ leftGap y.val j₂ := by
  intro j₁ j₂
  induction j₂ with
  | zero =>
    intro h _
    have : j₁ = 0 := by omega
    subst this
    exact Int.le_refl _
  | succ k ih =>
    intro h hr
    by_cases e : j₁ = k + 1
    · subst e
      exact Int.le_refl _
    · exact Int.le_trans (ih (by omega) (by omega)) (leftGap_step y k (by omega))

theorem leftGap_first {r : Nat} {b : PartitionBoundary (r + 1)} {t : Nat}
    (y : Fiber (r + 1) (boundaryHeight b) t) :
    leftGap y.val 0 = (t : Int) * b.lambda.atIndex 0 - (t : Int) * b.nu.atIndex 0 := by
  have l : ptv y.val 0 1 = (t : Int) * b.nu.atIndex 0 := by rw [left_pv y 1, total_one]
  have w : ptv y.val 1 0 = (t : Int) * b.lambda.atIndex 0 := by rw [row0_pv y 1, total_one]
  show ptv y.val 1 0 - ptv y.val 0 1 = _
  omega

theorem leftGap_last {r : Nat} {b : PartitionBoundary (r + 1)} {t : Nat}
    (y : Fiber (r + 1) (boundaryHeight b) t) :
    leftGap y.val r = -((t : Int) * b.mu.atIndex r) := by
  have d := diag_pv y 1 r (Nat.le_refl 1) (by omega)
  rw [Int.mul_add] at d
  have l := left_pv y (r + 1)
  have bal : HiveLocal.Primitive.total (r + 1) b.nu.atIndex =
      HiveLocal.Primitive.total (r + 1) b.lambda.atIndex +
        HiveLocal.Primitive.total (r + 1) b.mu.atIndex := b.balance
  have u : HiveLocal.Primitive.total (r + 1) b.mu.atIndex =
      HiveLocal.Primitive.total r b.mu.atIndex + b.mu.atIndex r := rfl
  have s1 := tmul_add t bal
  have s2 := tmul_add t u
  show ptv y.val 1 r - ptv y.val 0 (r + 1) = _
  omega

/-- **Horn's inequality `ν₁ ≥ λ₁ + μ_n` from one integral hive.** -/
theorem horn_left {r : Nat} (b : PartitionBoundary (r + 1))
    (z : Fiber (r + 1) (boundaryHeight b) 1) :
    b.lambda.atIndex 0 + b.mu.atIndex r ≤ b.nu.atIndex 0 := by
  have g0 := leftGap_first z
  have gl := leftGap_last z
  have mono := leftGap_mono z 0 r (Nat.zero_le r) (Nat.le_refl r)
  have e1 : ((1 : Nat) : Int) = 1 := rfl
  rw [e1] at g0 gl
  omega

/-- **The forced column.** If `ν₁ = λ₁ + μ_n`, then `z(1,c) = z(0,c+1) - t μ_n`. -/
theorem forced_col {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex (m + 1))
    (z : Fiber (m + 2) (boundaryHeight b) t) (c : Nat) (hc : c ≤ m + 1) :
    ptv z.val 1 c = ptv z.val 0 (c + 1) - (t : Int) * b.mu.atIndex (m + 1) := by
  have g0 := leftGap_first z
  have gl := leftGap_last z
  have lo := leftGap_mono z 0 c (Nat.zero_le c) hc
  have hi := leftGap_mono z c (m + 1) hc (Nat.le_refl _)
  have sc := tmul_add t tight
  have ga : leftGap z.val c = ptv z.val 1 c - ptv z.val 0 (c + 1) := rfl
  omega

/-! ## 3. Rims of `b` and of `b̃` -/

theorem rim_consistent_col {m : Nat} (b : PartitionBoundary (m + 2))
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex (m + 1)) (a c : Nat)
    (h : c = 0 ∨ a + c = m + 1) :
    boundaryHeight b (((a + 1 : Nat) : Int), (c : Int)) =
      boundaryHeight (dropCol b tight) ((a : Int), (c : Int)) + b.lambda.atIndex 0 := by
  have l : HiveLocal.Primitive.total (a + 1) b.lambda.atIndex =
      b.lambda.atIndex 0 + HiveLocal.Primitive.total a (dropCol b tight).lambda.atIndex :=
    total_dropPart b.lambda a
  rcases h with h | h
  · subst h
    rw [bh_row0' b (a + 1), bh_row0' (dropCol b tight) a]
    omega
  · rw [bh_diag' b (a + 1) c (by omega) (by omega)]
    have lm : HiveLocal.Primitive.total (m + 2) b.lambda.atIndex =
        b.lambda.atIndex 0 + HiveLocal.Primitive.total (m + 1) (dropCol b tight).lambda.atIndex :=
      total_dropPart b.lambda (m + 1)
    have um : HiveLocal.Primitive.total c (dropCol b tight).mu.atIndex =
        HiveLocal.Primitive.total c b.mu.atIndex := total_dropLastPart b.mu c (by omega)
    by_cases ha : a = 0
    · subst ha
      rw [bh_left' (dropCol b tight) c]
      have bal : HiveLocal.Primitive.total (m + 1) (dropCol b tight).nu.atIndex =
          HiveLocal.Primitive.total (m + 1) (dropCol b tight).lambda.atIndex +
            HiveLocal.Primitive.total (m + 1) (dropCol b tight).mu.atIndex :=
        (dropCol b tight).balance
      have hc : c = m + 1 := by omega
      subst hc
      omega
    · rw [bh_diag' (dropCol b tight) a c (by omega) h]
      omega

/-! ## 4. Shifting rhombi one column right -/

/-- The segment one column right. -/
def colRight (e : Segment) : Segment := ⟨(e.base.1 + 1, e.base.2), e.axis⟩

theorem colRight_src (e : Segment) : (colRight e).src = (e.src.1 + 1, e.src.2) := by
  obtain ⟨⟨i, j⟩, ax⟩ := e
  cases ax <;> rfl

theorem colRight_dst (e : Segment) : (colRight e).dst = (e.dst.1 + 1, e.dst.2) := by
  obtain ⟨⟨i, j⟩, ax⟩ := e
  cases ax <;> rfl

theorem colRight_tip1 (e : Segment) : (colRight e).tips.1 = (e.tips.1.1 + 1, e.tips.1.2) := by
  obtain ⟨⟨i, j⟩, ax⟩ := e
  cases ax
  · rfl
  · show ((i + 1 - 1, j + 1) : Pt) = (i - 1 + 1, j + 1)
    exact pt_congr (by omega) rfl
  · rfl

theorem colRight_tip2 (e : Segment) : (colRight e).tips.2 = (e.tips.2.1 + 1, e.tips.2.2) := by
  obtain ⟨⟨i, j⟩, ax⟩ := e
  cases ax <;> rfl

theorem rh_colRight {N : Nat} {H K : Height} {s : Int}
    (hk : ∀ p, Inside N p → H p = K (p.1 + 1, p.2) - s) (e : Segment)
    (dom : DomainRhombus (Inside N) e) : rh H e = rh K (colRight e) := by
  obtain ⟨d1, d2, d3, d4⟩ := dom
  unfold rh slack
  rw [hk _ d1, hk _ d2, hk _ d3, hk _ d4, colRight_src, colRight_dst, colRight_tip1,
    colRight_tip2]
  omega

theorem inside_right {N : Nat} {p : Pt} (h : Inside N p) : Inside (N + 1) (p.1 + 1, p.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h2, ?_⟩
  · show 0 ≤ p.1 + 1
    omega
  · show p.1 + 1 + p.2 ≤ ((N + 1 : Nat) : Int)
    omega

theorem dom_colRight {N : Nat} {e : Segment} (dom : DomainRhombus (Inside N) e) :
    DomainRhombus (Inside (N + 1)) (colRight e) := by
  obtain ⟨d1, d2, d3, d4⟩ := dom
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [colRight_src]; exact inside_right d1
  · rw [colRight_dst]; exact inside_right d2
  · rw [colRight_tip1]; exact inside_right d3
  · rw [colRight_tip2]; exact inside_right d4

/-! ## 5. Deleting the forced column -/

open Classical in
/-- Delete the `ν` side of a height and shift it one column left (off the interior: `rim`). -/
noncomputable def lowerCol (N : Nat) (rim : Height) (z : Height) (s : Int) (p : Pt) : Int :=
  if Interior N p then z (p.1 + 1, p.2) - s else rim p

theorem lowerCol_inside {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex (m + 1))
    (z : Fiber (m + 2) (boundaryHeight b) t) (p : Pt) (hp : Inside (m + 1) p) :
    lowerCol (m + 1) (scaled t (boundaryHeight (dropCol b tight))) z.val
        ((t : Int) * b.lambda.atIndex 0) p =
      z.val (p.1 + 1, p.2) - (t : Int) * b.lambda.atIndex 0 := by
  obtain ⟨p1, p2⟩ := p
  have i1 : 0 ≤ p1 := hp.1
  have i2 : 0 ≤ p2 := hp.2.1
  have i3 : p1 + p2 ≤ ((m + 1 : Nat) : Int) := hp.2.2
  obtain ⟨a, rfl⟩ : ∃ a : Nat, p1 = (a : Int) := ⟨p1.toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : Nat, p2 = (c : Int) := ⟨p2.toNat, by omega⟩
  unfold lowerCol
  by_cases hi : Interior (m + 1) ((a : Int), (c : Int))
  · rw [if_pos hi]
  · rw [if_neg hi]
    have hi' : ¬ (0 < a ∧ 0 < c ∧ a + c < m + 1) := fun h => hi (interior_nat.mpr h)
    show (t : Int) * boundaryHeight (dropCol b tight) ((a : Int), (c : Int)) =
      z.val ((a : Int) + 1, (c : Int)) - (t : Int) * b.lambda.atIndex 0
    have zc : z.val ((a : Int) + 1, (c : Int)) = ptv z.val (a + 1) c := val_congr _ (by omega) rfl
    rw [zc]
    have st := tmul_add t tight
    by_cases ha : a = 0
    · subst ha
      have f := forced_col tight z c (by omega)
      have l := left_pv z (c + 1)
      have v : HiveLocal.Primitive.total (c + 1) b.nu.atIndex =
          b.nu.atIndex 0 + HiveLocal.Primitive.total c (dropCol b tight).nu.atIndex :=
        total_dropPart b.nu c
      have sv := tmul_add t v
      rw [bh_left']
      show (t : Int) * HiveLocal.Primitive.total c (dropCol b tight).nu.atIndex =
        ptv z.val 1 c - (t : Int) * b.lambda.atIndex 0
      omega
    · have hcase : c = 0 ∨ a + c = m + 1 := by omega
      have rc := rim_consistent_col b tight a c hcase
      have zr := fiber_rim_pv z (a + 1) c (by omega)
      rw [zr, rc, Int.mul_add]
      omega

theorem lowerCol_feasible {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex (m + 1))
    (z : Fiber (m + 2) (boundaryHeight b) t) :
    Feasible (m + 1) (lowerCol (m + 1) (scaled t (boundaryHeight (dropCol b tight))) z.val
      ((t : Int) * b.lambda.atIndex 0)) := by
  intro e dom
  rw [rh_colRight (lowerCol_inside tight z) e dom]
  exact z.property.1 _ (dom_colRight dom)

theorem lowerCol_rim (N : Nat) (rim z : Height) (s : Int) (p : Pt) (hp : ¬ Interior N p) :
    lowerCol N rim z s p = rim p := by
  unfold lowerCol
  rw [if_neg hp]

theorem lowerCol_inj {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex (m + 1))
    (z z' : Fiber (m + 2) (boundaryHeight b) t)
    (e : lowerCol (m + 1) (scaled t (boundaryHeight (dropCol b tight))) z.val
        ((t : Int) * b.lambda.atIndex 0) =
      lowerCol (m + 1) (scaled t (boundaryHeight (dropCol b tight))) z'.val
        ((t : Int) * b.lambda.atIndex 0)) : z = z' := by
  apply Subtype.ext
  funext p
  obtain ⟨i, j⟩ := p
  by_cases hi : Interior (m + 2) (i, j)
  · have h1 : 0 < i := hi.1
    have h2 : 0 < j := hi.2.1
    have h3 : i + j < ((m + 2 : Nat) : Int) := hi.2.2
    have q : Inside (m + 1) (i - 1, j) := by
      refine ⟨?_, ?_, ?_⟩
      · show 0 ≤ i - 1
        omega
      · show 0 ≤ j
        omega
      · show i - 1 + j ≤ ((m + 1 : Nat) : Int)
        omega
    have a := lowerCol_inside tight z _ q
    have a' := lowerCol_inside tight z' _ q
    have ee := congrFun e (i - 1, j)
    have c : z.val ((i - 1, j).1 + 1, (i - 1, j).2) = z.val (i, j) :=
      val_congr _ (by show i - 1 + 1 = i; omega) rfl
    have c' : z'.val ((i - 1, j).1 + 1, (i - 1, j).2) = z'.val (i, j) :=
      val_congr _ (by show i - 1 + 1 = i; omega) rfl
    omega
  · rw [z.property.2 _ hi, z'.property.2 _ hi]

/-! ## 6. Putting the forced column back -/

open Classical in
/-- Shift a height one column right and put the `ν` side back (off the interior: `rim`). -/
noncomputable def liftCol (N : Nat) (rim : Height) (y : Height) (s : Int) (p : Pt) : Int :=
  if Interior N p then y (p.1 - 1, p.2) + s else rim p

/-- The lifted height of a hive `y` of `t·b̃`. -/
noncomputable def liftColH {m : Nat} (b : PartitionBoundary (m + 2)) (t : Nat) (y : Height) :
    Height :=
  liftCol (m + 2) (scaled t (boundaryHeight b)) y ((t : Int) * b.lambda.atIndex 0)

theorem liftCol_right {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex (m + 1))
    (y : Fiber (m + 1) (boundaryHeight (dropCol b tight)) t) (p : Pt) (hp : Inside (m + 1) p) :
    y.val p = liftColH b t y.val (p.1 + 1, p.2) - (t : Int) * b.lambda.atIndex 0 := by
  obtain ⟨p1, p2⟩ := p
  have i1 : 0 ≤ p1 := hp.1
  have i2 : 0 ≤ p2 := hp.2.1
  have i3 : p1 + p2 ≤ ((m + 1 : Nat) : Int) := hp.2.2
  obtain ⟨a, rfl⟩ : ∃ a : Nat, p1 = (a : Int) := ⟨p1.toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : Nat, p2 = (c : Int) := ⟨p2.toNat, by omega⟩
  show y.val ((a : Int), (c : Int)) = liftCol (m + 2) (scaled t (boundaryHeight b)) y.val
    ((t : Int) * b.lambda.atIndex 0) ((a : Int) + 1, (c : Int)) - (t : Int) * b.lambda.atIndex 0
  unfold liftCol
  by_cases hi : Interior (m + 2) ((a : Int) + 1, (c : Int))
  · rw [if_pos hi]
    have cv : y.val (((a : Int) + 1, (c : Int)).1 - 1, ((a : Int) + 1, (c : Int)).2) =
        y.val ((a : Int), (c : Int)) :=
      val_congr _ (by show (a : Int) + 1 - 1 = a; omega) rfl
    rw [cv]
    omega
  · rw [if_neg hi]
    have hcase : c = 0 ∨ a + c = m + 1 := Classical.byContradiction fun hne =>
      hi ⟨by show (0 : Int) < (a : Int) + 1; omega, by show (0 : Int) < (c : Int); omega,
        by show (a : Int) + 1 + (c : Int) < ((m + 2 : Nat) : Int); omega⟩
    have yr : y.val ((a : Int), (c : Int)) =
        (t : Int) * boundaryHeight (dropCol b tight) ((a : Int), (c : Int)) :=
      fiber_rim_pv y a c (by omega)
    have rc := rim_consistent_col b tight a c hcase
    have sc : scaled t (boundaryHeight b) ((a : Int) + 1, (c : Int)) =
        (t : Int) * boundaryHeight b (((a + 1 : Nat) : Int), (c : Int)) := by
      show (t : Int) * boundaryHeight b ((a : Int) + 1, (c : Int)) = _
      rw [val_congr (boundaryHeight b) (by omega : (a : Int) + 1 = ((a + 1 : Nat) : Int))
        (rfl : (c : Int) = c)]
    rw [yr, sc, rc, Int.mul_add]
    omega

theorem liftCol_rim {m : Nat} (b : PartitionBoundary (m + 2)) (t : Nat) (y : Height) (p : Pt)
    (hp : ¬ Interior (m + 2) p) : liftColH b t y p = scaled t (boundaryHeight b) p := by
  unfold liftColH liftCol
  rw [if_neg hp]

theorem liftCol_feasible {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex (m + 1))
    (y : Fiber (m + 1) (boundaryHeight (dropCol b tight)) t) :
    Feasible (m + 2) (liftColH b t y.val) := by
  have right : ∀ a c : Nat, a + c ≤ m + 1 →
      ptv (liftColH b t y.val) (a + 1) c = ptv y.val a c + (t : Int) * b.lambda.atIndex 0 := by
    intro a c h
    have u := liftCol_right tight y ((a : Int), (c : Int)) (inside_nat h)
    have cv : liftColH b t y.val (((a : Int), (c : Int)).1 + 1, ((a : Int), (c : Int)).2) =
        ptv (liftColH b t y.val) (a + 1) c :=
      val_congr _ (by show (a : Int) + 1 = ((a + 1 : Nat) : Int); omega) rfl
    have yv : y.val ((a : Int), (c : Int)) = ptv y.val a c := rfl
    omega
  have left0 : ∀ c : Nat, ptv (liftColH b t y.val) 0 c =
      (t : Int) * HiveLocal.Primitive.total c b.nu.atIndex := by
    intro c
    have r := liftCol_rim b t y.val (((0 : Nat) : Int), (c : Int))
      (fun hi => by have := interior_nat.mp hi; omega)
    show liftColH b t y.val (((0 : Nat) : Int), (c : Int)) = _
    rw [r]
    show (t : Int) * boundaryHeight b (((0 : Nat) : Int), (c : Int)) = _
    rw [bh_left']
  have st := tmul_add t tight
  have shifted : ∀ e : Segment, DomainRhombus (Inside (m + 1)) e →
      0 ≤ rh (liftColH b t y.val) (colRight e) := fun e dom => by
    rw [← rh_colRight (liftCol_right tight y) e dom]
    exact y.property.1 e dom
  intro e dom
  obtain ⟨⟨i, j⟩, ax⟩ := e
  have d := dom
  cases ax with
  | east =>
    simp only [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at d
    by_cases hi0 : i = 0
    · subst hi0
      obtain ⟨c, rfl⟩ : ∃ c : Nat, j = (c : Int) + 1 := ⟨(j - 1).toNat, by omega⟩
      have hc : c + 2 ≤ m + 2 := by omega
      show 0 ≤ liftColH b t y.val (0, (c : Int) + 1) + liftColH b t y.val (0 + 1, (c : Int) + 1) -
        liftColH b t y.val (0, (c : Int) + 1 + 1) - liftColH b t y.val (0 + 1, (c : Int) + 1 - 1)
      have c1 : liftColH b t y.val (0, (c : Int) + 1) = ptv (liftColH b t y.val) 0 (c + 1) :=
        val_congr _ (by omega) (by omega)
      have c2 : liftColH b t y.val (0 + 1, (c : Int) + 1) =
          ptv (liftColH b t y.val) (0 + 1) (c + 1) := val_congr _ (by omega) (by omega)
      have c3 : liftColH b t y.val (0, (c : Int) + 1 + 1) = ptv (liftColH b t y.val) 0 (c + 2) :=
        val_congr _ (by omega) (by omega)
      have c4 : liftColH b t y.val (0 + 1, (c : Int) + 1 - 1) =
          ptv (liftColH b t y.val) (0 + 1) c := val_congr _ (by omega) (by omega)
      have v1 := left0 (c + 1)
      have v2 := right 0 (c + 1) (by omega)
      have v3 := left0 (c + 2)
      have v4 := right 0 c (by omega)
      have y1 := left_pv y (c + 1)
      have y0 := left_pv y c
      have t1 : HiveLocal.Primitive.total (c + 2) b.nu.atIndex =
          HiveLocal.Primitive.total (c + 1) b.nu.atIndex + b.nu.atIndex (c + 1) := rfl
      have t2 : HiveLocal.Primitive.total (c + 1) (dropCol b tight).nu.atIndex =
          HiveLocal.Primitive.total c (dropCol b tight).nu.atIndex +
            (dropCol b tight).nu.atIndex c := rfl
      have t3 : (dropCol b tight).nu.atIndex c = b.nu.atIndex (c + 1) := dropPart_atIndex b.nu c
      have s1 := tmul_add t t1
      have s2 := tmul_add t t2
      rw [t3] at s2
      omega
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact shifted ⟨(i', j), Axis.east⟩ (by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [Inside, Segment.src, Segment.dst, Segment.tips, neighbor] <;> omega)
  | north =>
    simp only [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at d
    by_cases hi1 : i = 1
    · subst hi1
      obtain ⟨c, rfl⟩ : ∃ c : Nat, j = (c : Int) := ⟨j.toNat, by omega⟩
      have hc : c ≤ m := by omega
      show 0 ≤ liftColH b t y.val (1, (c : Int)) + liftColH b t y.val (1, (c : Int) + 1) -
        liftColH b t y.val (1 - 1, (c : Int) + 1) - liftColH b t y.val (1 + 1, (c : Int))
      have c1 : liftColH b t y.val (1, (c : Int)) = ptv (liftColH b t y.val) (0 + 1) c :=
        val_congr _ (by omega) rfl
      have c2 : liftColH b t y.val (1, (c : Int) + 1) =
          ptv (liftColH b t y.val) (0 + 1) (c + 1) := val_congr _ (by omega) (by omega)
      have c3 : liftColH b t y.val (1 - 1, (c : Int) + 1) =
          ptv (liftColH b t y.val) 0 (c + 1) := val_congr _ (by omega) (by omega)
      have c4 : liftColH b t y.val (1 + 1, (c : Int)) = ptv (liftColH b t y.val) (1 + 1) c :=
        val_congr _ (by omega) rfl
      have v1 := right 0 c (by omega)
      have v2 := right 0 (c + 1) (by omega)
      have v3 := left0 (c + 1)
      have v4 := right 1 c (by omega)
      have y0 := left_pv y c
      have y1 := left_pv y (c + 1)
      have g := leftGap_mono y c m hc (Nat.le_refl m)
      have gl := leftGap_last y
      have ga : leftGap y.val c = ptv y.val 1 c - ptv y.val 0 (c + 1) := rfl
      have mu1 : (dropCol b tight).mu.atIndex m = b.mu.atIndex m :=
        dropLastPart_atIndex b.mu m (by omega)
      have mu2 := tmul_le t (atIndex_succ_le b.mu m)
      have v : HiveLocal.Primitive.total (c + 1) b.nu.atIndex =
          b.nu.atIndex 0 + HiveLocal.Primitive.total c (dropCol b tight).nu.atIndex :=
        total_dropPart b.nu c
      have sv := tmul_add t v
      rw [mu1] at gl
      omega
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact shifted ⟨(i', j), Axis.north⟩ (by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [Inside, Segment.src, Segment.dst, Segment.tips, neighbor] <;> omega)
  | diag =>
    simp only [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at d
    by_cases hi0 : i = 0
    · subst hi0
      obtain ⟨c, rfl⟩ : ∃ c : Nat, j = (c : Int) := ⟨j.toNat, by omega⟩
      have hc : c + 2 ≤ m + 2 := by omega
      show 0 ≤ liftColH b t y.val (0 + 1, (c : Int)) + liftColH b t y.val (0, (c : Int) + 1) -
        liftColH b t y.val (0, (c : Int)) - liftColH b t y.val (0 + 1, (c : Int) + 1)
      have c1 : liftColH b t y.val (0 + 1, (c : Int)) = ptv (liftColH b t y.val) (0 + 1) c :=
        val_congr _ (by omega) rfl
      have c2 : liftColH b t y.val (0, (c : Int) + 1) = ptv (liftColH b t y.val) 0 (c + 1) :=
        val_congr _ (by omega) (by omega)
      have c3 : liftColH b t y.val (0, (c : Int)) = ptv (liftColH b t y.val) 0 c :=
        val_congr _ (by omega) rfl
      have c4 : liftColH b t y.val (0 + 1, (c : Int) + 1) =
          ptv (liftColH b t y.val) (0 + 1) (c + 1) := val_congr _ (by omega) (by omega)
      have v1 := right 0 c (by omega)
      have v2 := left0 (c + 1)
      have v3 := left0 c
      have v4 := right 0 (c + 1) (by omega)
      have y0 := left_pv y c
      have y1 := left_pv y (c + 1)
      have t1 : HiveLocal.Primitive.total (c + 1) b.nu.atIndex =
          HiveLocal.Primitive.total c b.nu.atIndex + b.nu.atIndex c := rfl
      have t2 : HiveLocal.Primitive.total (c + 1) (dropCol b tight).nu.atIndex =
          HiveLocal.Primitive.total c (dropCol b tight).nu.atIndex +
            (dropCol b tight).nu.atIndex c := rfl
      have t3 : (dropCol b tight).nu.atIndex c = b.nu.atIndex (c + 1) := dropPart_atIndex b.nu c
      have s1 := tmul_add t t1
      have s2 := tmul_add t t2
      have dec := tmul_le t (atIndex_succ_le b.nu c)
      rw [t3] at s2
      omega
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact shifted ⟨(i', j), Axis.diag⟩ (by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [Inside, Segment.src, Segment.dst, Segment.tips, neighbor] <;> omega)

theorem liftCol_inj {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex (m + 1))
    (y y' : Fiber (m + 1) (boundaryHeight (dropCol b tight)) t)
    (e : liftColH b t y.val = liftColH b t y'.val) : y = y' := by
  apply Subtype.ext
  funext p
  by_cases hi : Interior (m + 1) p
  · have hin : Inside (m + 1) p := ⟨Int.le_of_lt hi.1, Int.le_of_lt hi.2.1, Int.le_of_lt hi.2.2⟩
    rw [liftCol_right tight y p hin, liftCol_right tight y' p hin, e]
  · rw [y.property.2 p hi, y'.property.2 p hi]

/-! ## 7. Equal stretching functions, and the reduced class -/

/-- **Forced column**: if `ν₁ = λ₁ + μ_n`, then `f_b(t) = f_{b̃}(t)` for every `t`, with
    `b̃ = (λ₂…, (μ₁ … μ_{n-1}), ν₂…)` of rank one less. -/
theorem stretch_dropCol {m : Nat} (b : PartitionBoundary (m + 2))
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex (m + 1)) (t : Nat) :
    signedStretch b t = signedStretch (dropCol b tight) t := by
  apply Nat.le_antisymm
  · exact stretch_le_of_inj b (dropCol b tight) t
      (fun z => ⟨lowerCol (m + 1) (scaled t (boundaryHeight (dropCol b tight))) z.val
          ((t : Int) * b.lambda.atIndex 0),
        lowerCol_feasible tight z, fun p hp => lowerCol_rim _ _ _ _ p hp⟩)
      (fun z z' h => lowerCol_inj tight z z' (congrArg Subtype.val h))
  · exact stretch_le_of_inj (dropCol b tight) b t
      (fun y => ⟨liftColH b t y.val, liftCol_feasible tight y,
        fun p hp => liftCol_rim b t y.val p hp⟩)
      (fun y y' h => liftCol_inj tight y y' (congrArg Subtype.val h))

theorem weight_dropCol {m : Nat} (b : PartitionBoundary (m + 2))
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex (m + 1)) :
    (weight (dropCol b tight) : Int) + b.nu.atIndex 0 = (weight b : Int) := by
  have w := weight_cast b (by omega)
  have w' := weight_cast (dropCol b tight) (by omega)
  have v : HiveLocal.Primitive.total (m + 2) b.nu.atIndex =
      b.nu.atIndex 0 + HiveLocal.Primitive.total (m + 1) (dropCol b tight).nu.atIndex :=
    total_dropPart b.nu (m + 1)
  omega

/-- A forced column with `ν₁ ≥ 1` makes `b` lighter. -/
theorem lighter_of_colTight {m : Nat} (b : PartitionBoundary (m + 2))
    (tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex (m + 1))
    (pos : 0 < b.nu.atIndex 0) : Lighter b :=
  ⟨m + 1, dropCol b tight, fun t => (stretch_dropCol b tight t).symm, by
    have := weight_dropCol b tight
    omega⟩

/-- **Shape of the reduced class, every rank, both strips.** A `RowReduced` boundary of rank
    `n` has `n ≥ 2`, `λ₁ + μ_n < ν₁ < λ₁ + μ₁` (so `μ₁ > μ_n`), `ν₁ ≥ 1`, and either
    `λ_n = μ_n = 0` or `ν = (λ_n + μ_n)^n`. -/
theorem rowReduced_shape_full {n : Nat} {b : PartitionBoundary n} (red : RowReduced b) :
    2 ≤ n ∧ 0 < b.nu.atIndex 0 ∧
    b.lambda.atIndex 0 + b.mu.atIndex (n - 1) < b.nu.atIndex 0 ∧
    b.nu.atIndex 0 < b.lambda.atIndex 0 + b.mu.atIndex 0 ∧
    ((b.lambda.atIndex (n - 1) = 0 ∧ b.mu.atIndex (n - 1) = 0) ∨
      ∀ k, k < n → b.nu.atIndex k = b.lambda.atIndex (n - 1) + b.mu.atIndex (n - 1)) := by
  obtain ⟨two, pos, upper, cols⟩ := rowReduced_shape_all red
  refine ⟨two, pos, ?_, upper, cols⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have c1 : 1 ≤ signedStretch b 1 := by have := red.1.1; omega
  obtain ⟨z⟩ := fiber_of_pos c1
  have horn := horn_left b z
  show b.lambda.atIndex 0 + b.mu.atIndex (m + 1) < b.nu.atIndex 0
  by_cases tight : b.nu.atIndex 0 = b.lambda.atIndex 0 + b.mu.atIndex (m + 1)
  · exact absurd (lighter_of_colTight b tight pos) red.2
  · omega

/-- **Minimal counterexamples, with both strips.** If KTT 3.3 fails, there is a least `c ≥ 2` at
    which it fails (every `1 ≤ c' < c` bounded, `c` not), and for every exponent `d` there is a
    boundary `b` of some rank `n` with `c(b) = c` and no growth exponent `d` such that: `b` is
    `RowReduced` (not a proper dilation, not hive decomposable, not lighter); `ν` has more than
    `N` nonzero parts whenever `tri (N - 1) ≤ d`; `n ≥ 2`; `1 ≤ ν₁`;
    `λ₁ + μ_n < ν₁ < λ₁ + μ₁`; and `λ_n = μ_n = 0` or `ν` is the rectangle `(λ_n + μ_n)^n`. -/
theorem minimal_counterexample_full (fail : ¬ EffLean.KTT33) :
    ∃ c, 2 ≤ c ∧ (∀ c', 1 ≤ c' → c' < c → Bounded c') ∧ ¬ Bounded c ∧
      ∀ d, ∃ (n : Nat) (b : PartitionBoundary n), RowReduced b ∧ signedStretch b 1 = c ∧
        ¬ LeanCycles.GrowthDegree (signedStretch b) d ∧
        (∀ N, (∀ r, N ≤ r → b.nu.atIndex r = 0) → d < Poly.tri (N - 1)) ∧
        2 ≤ n ∧ 0 < b.nu.atIndex 0 ∧
        b.lambda.atIndex 0 + b.mu.atIndex (n - 1) < b.nu.atIndex 0 ∧
        b.nu.atIndex 0 < b.lambda.atIndex 0 + b.mu.atIndex 0 ∧
        ((b.lambda.atIndex (n - 1) = 0 ∧ b.mu.atIndex (n - 1) = 0) ∨
          ∀ k, k < n → b.nu.atIndex k = b.lambda.atIndex (n - 1) + b.mu.atIndex (n - 1)) := by
  obtain ⟨c, two, below, nb, each⟩ := minimal_counterexample_rowReduced fail
  refine ⟨c, two, below, nb, fun d => ?_⟩
  obtain ⟨n, b, red, e, ng, long⟩ := each d
  exact ⟨n, b, red, e, ng, long, rowReduced_shape_full red⟩

theorem atIndex_antitone {n : Nat} (p : HiveFlowTransport.Partition n) :
    ∀ i j, i ≤ j → p.atIndex j ≤ p.atIndex i := by
  intro i j h
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this
    exact Int.le_refl _
  | succ j ih =>
    by_cases e : i = j + 1
    · subst e
      exact Int.le_refl _
    · exact Int.le_trans (atIndex_succ_le p j) (ih (by omega))

/-- **Reduced boundaries have `λ_n = μ_n = 0`**: a rectangular `ν = (λ_n + μ_n)^n` would give
    `λ₁ + μ_n < ν₁ = λ_n + μ_n ≤ λ₁ + μ_n`. Hence `λ₁ < ν₁ < λ₁ + μ₁` (so `μ₁ ≥ 2`). -/
theorem rowReduced_final {n : Nat} {b : PartitionBoundary n} (red : RowReduced b) :
    2 ≤ n ∧ b.lambda.atIndex (n - 1) = 0 ∧ b.mu.atIndex (n - 1) = 0 ∧
    b.lambda.atIndex 0 < b.nu.atIndex 0 ∧
    b.nu.atIndex 0 < b.lambda.atIndex 0 + b.mu.atIndex 0 := by
  obtain ⟨two, pos, lower, upper, cols⟩ := rowReduced_shape_full red
  have anti := atIndex_antitone b.lambda 0 (n - 1) (Nat.zero_le _)
  have last : b.lambda.atIndex (n - 1) = 0 ∧ b.mu.atIndex (n - 1) = 0 := by
    rcases cols with h | h
    · exact h
    · have h0 := h 0 (by omega)
      omega
  exact ⟨two, last.1, last.2, by omega, upper⟩

/-- **Minimal counterexamples, final form.** If KTT 3.3 fails, there is a least `c ≥ 2` at which
    it fails (every `1 ≤ c' < c` bounded, `c` not), and for every exponent `d` a boundary `b`
    of some rank `n` with `c(b) = c` and no growth exponent `d` such that: `b` is `RowReduced`
    (not a proper dilation, not hive decomposable, not lighter); `ν` has more than `N` nonzero
    parts whenever `tri (N - 1) ≤ d`; `n ≥ 2`; `λ_n = μ_n = 0`; and `λ₁ < ν₁ < λ₁ + μ₁`. -/
theorem minimal_counterexample_final (fail : ¬ EffLean.KTT33) :
    ∃ c, 2 ≤ c ∧ (∀ c', 1 ≤ c' → c' < c → Bounded c') ∧ ¬ Bounded c ∧
      ∀ d, ∃ (n : Nat) (b : PartitionBoundary n), RowReduced b ∧ signedStretch b 1 = c ∧
        ¬ LeanCycles.GrowthDegree (signedStretch b) d ∧
        (∀ N, (∀ r, N ≤ r → b.nu.atIndex r = 0) → d < Poly.tri (N - 1)) ∧
        2 ≤ n ∧ b.lambda.atIndex (n - 1) = 0 ∧ b.mu.atIndex (n - 1) = 0 ∧
        b.lambda.atIndex 0 < b.nu.atIndex 0 ∧
        b.nu.atIndex 0 < b.lambda.atIndex 0 + b.mu.atIndex 0 := by
  obtain ⟨c, two, below, nb, each⟩ := minimal_counterexample_rowReduced fail
  refine ⟨c, two, below, nb, fun d => ?_⟩
  obtain ⟨n, b, red, e, ng, long⟩ := each d
  exact ⟨n, b, red, e, ng, long, rowReduced_final red⟩

end Realize
