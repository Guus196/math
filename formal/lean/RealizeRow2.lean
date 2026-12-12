import RealizeDiag

/-!
# Realize · the second forced row: `ν₁ = λ_n + μ₁`

Along the bottom strip the vertical gaps `V(k) = h(k,1) - h(k,0)` are non-increasing (one
diagonal rhombus each), with `V(0) = t ν₁` and `V(n-1) = t(λ_n + μ₁)`: Horn's inequality
`ν₁ ≥ λ_n + μ₁` from one integral hive (`horn_row2`). If it is tight, row 1 is forced,
`h(k,1) = h(k,0) + t ν₁` (`forced_row2`), and deleting row 0 is a bijection onto the integral
hives of `t·(λ₁…λ_{n-1}, μ₂…, ν₂…)` (`stretch_dropRow2`), with `|ν|` lower by `ν₁`
(`weight_dropRow2`). The rhombi on the seam reduce to `μ` and `λ` decreasing and to the vertical
gaps of the smaller hive, which start at `t ν₂ ≤ t ν₁`.

In the reduced class `λ_n = 0`, so this adds `μ₁ < ν₁`: the minimal counterexample has
`max(λ₁, μ₁) < ν₁ < λ₁ + μ₁`, and, as ranks `≤ 2` have no interior points, rank `≥ 3`
(`minimal_counterexample_sym`, `ktt33_symExact`).
-/

namespace Realize

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays PolynomialGrowth

/-! ## 1. The boundary without `λ_n`, `μ₁`, `ν₁` -/

/-- Delete `λ_n`, `μ₁` and `ν₁`; balanced when `ν₁ = λ_n + μ₁`. -/
def dropRow2 {n : Nat} (b : PartitionBoundary (n + 1))
    (tight : b.nu.atIndex 0 = b.lambda.atIndex n + b.mu.atIndex 0) : PartitionBoundary n where
  lambda := dropLastPart b.lambda
  mu := dropPart b.mu
  nu := dropPart b.nu
  balance := by
    have bal := b.balance
    have l := total_dropLastPart b.lambda n (Nat.le_refl n)
    have tl : HiveLocal.Primitive.total (n + 1) b.lambda.atIndex =
        HiveLocal.Primitive.total n b.lambda.atIndex + b.lambda.atIndex n := rfl
    have u := total_dropPart b.mu n
    have v := total_dropPart b.nu n
    simp only [HiveFlowTransport.Partition.size] at bal ⊢
    omega

/-! ## 2. Vertical gaps along the bottom strip -/

theorem diag_nat {N : Nat} {m : Height} {t : Nat} (y : Fiber N m t) (k c : Nat)
    (h : k + c + 2 ≤ N) :
    ptv y.val (k + 1) (c + 1) + ptv y.val k c ≤ ptv y.val (k + 1) c + ptv y.val k (c + 1) := by
  have dom : DomainRhombus (Inside N) ⟨((k : Int), (c : Int)), Axis.diag⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Inside, Segment.src, Segment.dst, Segment.tips, neighbor] <;> omega
  have r : 0 ≤ y.val ((k : Int) + 1, (c : Int)) + y.val ((k : Int), (c : Int) + 1) -
      y.val ((k : Int), (c : Int)) - y.val ((k : Int) + 1, (c : Int) + 1) := y.property.1 _ dom
  have e1 : y.val ((k : Int) + 1, (c : Int)) = ptv y.val (k + 1) c := val_congr _ (by omega) rfl
  have e2 : y.val ((k : Int), (c : Int) + 1) = ptv y.val k (c + 1) := val_congr _ rfl (by omega)
  have e3 : y.val ((k : Int), (c : Int)) = ptv y.val k c := rfl
  have e4 : y.val ((k : Int) + 1, (c : Int) + 1) = ptv y.val (k + 1) (c + 1) :=
    val_congr _ (by omega) (by omega)
  omega

/-- The vertical gap `V(k) = h(k,1) - h(k,0)`. -/
def vertGap (h : Height) (k : Nat) : Int := ptv h k 1 - ptv h k 0

theorem vertGap_step {N : Nat} {m : Height} {t : Nat} (y : Fiber N m t) (k : Nat)
    (h : k + 2 ≤ N) : vertGap y.val (k + 1) ≤ vertGap y.val k := by
  have s : ptv y.val (k + 1) 1 + ptv y.val k 0 ≤ ptv y.val (k + 1) 0 + ptv y.val k 1 :=
    diag_nat y k 0 (by omega)
  show ptv y.val (k + 1) 1 - ptv y.val (k + 1) 0 ≤ ptv y.val k 1 - ptv y.val k 0
  omega

theorem vertGap_mono {N : Nat} {m : Height} {t : Nat} (y : Fiber N m t) :
    ∀ k₁ k₂, k₁ ≤ k₂ → k₂ + 1 ≤ N → vertGap y.val k₂ ≤ vertGap y.val k₁ := by
  intro k₁ k₂
  induction k₂ with
  | zero =>
    intro h _
    have : k₁ = 0 := by omega
    subst this
    exact Int.le_refl _
  | succ k ih =>
    intro h hN
    by_cases e : k₁ = k + 1
    · subst e
      exact Int.le_refl _
    · exact Int.le_trans (vertGap_step y k (by omega)) (ih (by omega) (by omega))

theorem vertGap_first {r : Nat} {b : PartitionBoundary (r + 1)} {t : Nat}
    (y : Fiber (r + 1) (boundaryHeight b) t) :
    vertGap y.val 0 = (t : Int) * b.nu.atIndex 0 := by
  have l : ptv y.val 0 1 = (t : Int) * b.nu.atIndex 0 := by rw [left_pv y 1, total_one]
  have w := row0_pv y 0
  have z0 : HiveLocal.Primitive.total 0 b.lambda.atIndex = 0 := rfl
  rw [z0, Int.mul_zero] at w
  show ptv y.val 0 1 - ptv y.val 0 0 = _
  omega

theorem vertGap_last {r : Nat} {b : PartitionBoundary (r + 1)} {t : Nat}
    (y : Fiber (r + 1) (boundaryHeight b) t) :
    vertGap y.val r = (t : Int) * b.lambda.atIndex r + (t : Int) * b.mu.atIndex 0 := by
  by_cases hr : r = 0
  · subst hr
    have l : ptv y.val 0 1 = (t : Int) * b.nu.atIndex 0 := by rw [left_pv y 1, total_one]
    have w := row0_pv y 0
    have z0 : HiveLocal.Primitive.total 0 b.lambda.atIndex = 0 := rfl
    rw [z0, Int.mul_zero] at w
    have bal : HiveLocal.Primitive.total 1 b.nu.atIndex =
        HiveLocal.Primitive.total 1 b.lambda.atIndex + HiveLocal.Primitive.total 1 b.mu.atIndex :=
      b.balance
    rw [total_one, total_one, total_one] at bal
    have sc := tmul_add t bal
    show ptv y.val 0 1 - ptv y.val 0 0 = _
    omega
  · have d : ptv y.val r 1 = (t : Int) * (HiveLocal.Primitive.total (r + 1) b.lambda.atIndex +
        HiveLocal.Primitive.total 1 b.mu.atIndex) := diag_pv y r 1 (by omega) rfl
    rw [total_one, Int.mul_add] at d
    have w := row0_pv y r
    have tl : HiveLocal.Primitive.total (r + 1) b.lambda.atIndex =
        HiveLocal.Primitive.total r b.lambda.atIndex + b.lambda.atIndex r := rfl
    have sl := tmul_add t tl
    show ptv y.val r 1 - ptv y.val r 0 = _
    omega

/-- **Horn's inequality `ν₁ ≥ λ_n + μ₁` from one integral hive.** -/
theorem horn_row2 {r : Nat} (b : PartitionBoundary (r + 1))
    (z : Fiber (r + 1) (boundaryHeight b) 1) :
    b.lambda.atIndex r + b.mu.atIndex 0 ≤ b.nu.atIndex 0 := by
  have g0 := vertGap_first z
  have gl := vertGap_last z
  have mono := vertGap_mono z 0 r (Nat.zero_le r) (Nat.le_refl _)
  have e1 : ((1 : Nat) : Int) = 1 := rfl
  rw [e1] at g0 gl
  omega

/-- **The second forced row.** If `ν₁ = λ_n + μ₁`, then `z(a,1) = z(a,0) + t ν₁`. -/
theorem forced_row2 {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex (m + 1) + b.mu.atIndex 0)
    (z : Fiber (m + 2) (boundaryHeight b) t) (a : Nat) (ha : a ≤ m + 1) :
    ptv z.val a 1 = ptv z.val a 0 + (t : Int) * b.nu.atIndex 0 := by
  have g0 := vertGap_first z
  have gl := vertGap_last z
  have lo := vertGap_mono z 0 a (Nat.zero_le a) (by omega)
  have hi := vertGap_mono z a (m + 1) ha (by omega)
  have st := tmul_add t tight
  have ga : vertGap z.val a = ptv z.val a 1 - ptv z.val a 0 := rfl
  omega

/-! ## 3. Rims of `b` and of `b̄` -/

theorem rim_consistent2 {m : Nat} (b : PartitionBoundary (m + 2))
    (tight : b.nu.atIndex 0 = b.lambda.atIndex (m + 1) + b.mu.atIndex 0) (a c : Nat)
    (h : a = 0 ∨ (1 ≤ a ∧ a + c = m + 1)) :
    boundaryHeight b ((a : Int), ((c + 1 : Nat) : Int)) =
      boundaryHeight (dropRow2 b tight) ((a : Int), (c : Int)) + b.nu.atIndex 0 := by
  rcases h with h | ⟨h1, h2⟩
  · subst h
    rw [bh_left' b (c + 1), bh_left' (dropRow2 b tight) c]
    have v : HiveLocal.Primitive.total (c + 1) b.nu.atIndex =
        b.nu.atIndex 0 + HiveLocal.Primitive.total c (dropRow2 b tight).nu.atIndex :=
      total_dropPart b.nu c
    omega
  · rw [bh_diag' b a (c + 1) h1 (by omega), bh_diag' (dropRow2 b tight) a c h1 h2]
    have l : HiveLocal.Primitive.total (m + 1) (dropRow2 b tight).lambda.atIndex =
        HiveLocal.Primitive.total (m + 1) b.lambda.atIndex :=
      total_dropLastPart b.lambda (m + 1) (Nat.le_refl _)
    have tl : HiveLocal.Primitive.total (m + 2) b.lambda.atIndex =
        HiveLocal.Primitive.total (m + 1) b.lambda.atIndex + b.lambda.atIndex (m + 1) := rfl
    have u : HiveLocal.Primitive.total (c + 1) b.mu.atIndex =
        b.mu.atIndex 0 + HiveLocal.Primitive.total c (dropRow2 b tight).mu.atIndex :=
      total_dropPart b.mu c
    omega

/-! ## 4. Deleting the forced row -/

theorem lowerRow2_inside {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex (m + 1) + b.mu.atIndex 0)
    (z : Fiber (m + 2) (boundaryHeight b) t) (p : Pt) (hp : Inside (m + 1) p) :
    lowerRow (m + 1) (scaled t (boundaryHeight (dropRow2 b tight))) z.val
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
    show (t : Int) * boundaryHeight (dropRow2 b tight) ((a : Int), (c : Int)) =
      z.val ((a : Int), (c : Int) + 1) - (t : Int) * b.nu.atIndex 0
    have zc : z.val ((a : Int), (c : Int) + 1) = ptv z.val a (c + 1) := val_congr _ rfl (by omega)
    rw [zc]
    by_cases hc : c = 0
    · subst hc
      have f := forced_row2 tight z a (by omega)
      have w := row0_pv z a
      have l : HiveLocal.Primitive.total a (dropRow2 b tight).lambda.atIndex =
          HiveLocal.Primitive.total a b.lambda.atIndex :=
        total_dropLastPart b.lambda a (by omega)
      have sl : (t : Int) * HiveLocal.Primitive.total a (dropRow2 b tight).lambda.atIndex =
          (t : Int) * HiveLocal.Primitive.total a b.lambda.atIndex := by rw [l]
      rw [bh_row0']
      show (t : Int) * HiveLocal.Primitive.total a (dropRow2 b tight).lambda.atIndex =
        ptv z.val a 1 - (t : Int) * b.nu.atIndex 0
      omega
    · have hcase : a = 0 ∨ (1 ≤ a ∧ a + c = m + 1) := by omega
      have rc := rim_consistent2 b tight a c hcase
      have zr := fiber_rim_pv z a (c + 1) (by omega)
      rw [zr, rc, Int.mul_add]
      omega

theorem lowerRow2_feasible {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex (m + 1) + b.mu.atIndex 0)
    (z : Fiber (m + 2) (boundaryHeight b) t) :
    Feasible (m + 1) (lowerRow (m + 1) (scaled t (boundaryHeight (dropRow2 b tight))) z.val
      ((t : Int) * b.nu.atIndex 0)) := by
  intro e dom
  rw [rh_rowUp (lowerRow2_inside tight z) e dom]
  exact z.property.1 _ (dom_rowUp dom)

theorem lowerRow2_inj {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex (m + 1) + b.mu.atIndex 0)
    (z z' : Fiber (m + 2) (boundaryHeight b) t)
    (e : lowerRow (m + 1) (scaled t (boundaryHeight (dropRow2 b tight))) z.val
        ((t : Int) * b.nu.atIndex 0) =
      lowerRow (m + 1) (scaled t (boundaryHeight (dropRow2 b tight))) z'.val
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
    have a := lowerRow2_inside tight z _ q
    have a' := lowerRow2_inside tight z' _ q
    have ee := congrFun e (i, j - 1)
    have c : z.val ((i, j - 1).1, (i, j - 1).2 + 1) = z.val (i, j) :=
      val_congr _ rfl (by show j - 1 + 1 = j; omega)
    have c' : z'.val ((i, j - 1).1, (i, j - 1).2 + 1) = z'.val (i, j) :=
      val_congr _ rfl (by show j - 1 + 1 = j; omega)
    omega
  · rw [z.property.2 _ hi, z'.property.2 _ hi]

/-! ## 5. Putting the forced row back -/

theorem liftRow2_upper {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex (m + 1) + b.mu.atIndex 0)
    (y : Fiber (m + 1) (boundaryHeight (dropRow2 b tight)) t) (p : Pt) (hp : Inside (m + 1) p) :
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
        (t : Int) * boundaryHeight (dropRow2 b tight) ((a : Int), (c : Int)) :=
      fiber_rim_pv y a c (by omega)
    have rc := rim_consistent2 b tight a c hcase
    have sc : scaled t (boundaryHeight b) ((a : Int), (c : Int) + 1) =
        (t : Int) * boundaryHeight b ((a : Int), ((c + 1 : Nat) : Int)) := by
      show (t : Int) * boundaryHeight b ((a : Int), (c : Int) + 1) = _
      rw [val_congr (boundaryHeight b) (rfl : (a : Int) = a)
        (by omega : (c : Int) + 1 = ((c + 1 : Nat) : Int))]
    rw [yr, sc, rc, Int.mul_add]
    omega

theorem liftRow2_feasible {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex (m + 1) + b.mu.atIndex 0)
    (y : Fiber (m + 1) (boundaryHeight (dropRow2 b tight)) t) :
    Feasible (m + 2) (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val
      ((t : Int) * b.nu.atIndex 0)) := by
  -- values on the two bottom rows
  have up : ∀ a c : Nat, a + c ≤ m + 1 →
      ptv (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0))
        a (c + 1) = ptv y.val a c + (t : Int) * b.nu.atIndex 0 := by
    intro a c h
    have u := liftRow2_upper tight y ((a : Int), (c : Int)) (inside_nat h)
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
  -- rhombi off the bottom row: shifted rhombi of `y`
  have shifted : ∀ e : Segment, DomainRhombus (Inside (m + 1)) e →
      0 ≤ rh (liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0))
        (rowUp e) := fun e dom => by
    rw [← rh_rowUp (liftRow2_upper tight y) e dom]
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
      have y1 := row0_pv y (a + 1)
      have l1 : HiveLocal.Primitive.total (a + 1) (dropRow2 b tight).lambda.atIndex =
          HiveLocal.Primitive.total (a + 1) b.lambda.atIndex :=
        total_dropLastPart b.lambda (a + 1) (by omega)
      have sl1 : (t : Int) * HiveLocal.Primitive.total (a + 1) (dropRow2 b tight).lambda.atIndex =
          (t : Int) * HiveLocal.Primitive.total (a + 1) b.lambda.atIndex := by rw [l1]
      have g := vertGap_mono y 0 a (Nat.zero_le a) (by omega)
      have g0 := vertGap_first y
      have ga : vertGap y.val a = ptv y.val a 1 - ptv y.val a 0 := rfl
      have nu1 : (dropRow2 b tight).nu.atIndex 0 = b.nu.atIndex (0 + 1) := dropPart_atIndex b.nu 0
      have nu2 := tmul_le t (atIndex_succ_le b.nu 0)
      rw [nu1] at g0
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
      have l0 : HiveLocal.Primitive.total k (dropRow2 b tight).lambda.atIndex =
          HiveLocal.Primitive.total k b.lambda.atIndex :=
        total_dropLastPart b.lambda k (by omega)
      have l1 : HiveLocal.Primitive.total (k + 1) (dropRow2 b tight).lambda.atIndex =
          HiveLocal.Primitive.total (k + 1) b.lambda.atIndex :=
        total_dropLastPart b.lambda (k + 1) (by omega)
      have sl0 : (t : Int) * HiveLocal.Primitive.total k (dropRow2 b tight).lambda.atIndex =
          (t : Int) * HiveLocal.Primitive.total k b.lambda.atIndex := by rw [l0]
      have sl1 : (t : Int) * HiveLocal.Primitive.total (k + 1) (dropRow2 b tight).lambda.atIndex =
          (t : Int) * HiveLocal.Primitive.total (k + 1) b.lambda.atIndex := by rw [l1]
      have t1 : HiveLocal.Primitive.total (k + 2) b.lambda.atIndex =
          HiveLocal.Primitive.total (k + 1) b.lambda.atIndex + b.lambda.atIndex (k + 1) := rfl
      have t2 : HiveLocal.Primitive.total (k + 1) b.lambda.atIndex =
          HiveLocal.Primitive.total k b.lambda.atIndex + b.lambda.atIndex k := rfl
      have s1 := tmul_add t t1
      have s2 := tmul_add t t2
      have dec := tmul_le t (atIndex_succ_le b.lambda k)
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
      have l0 : HiveLocal.Primitive.total a (dropRow2 b tight).lambda.atIndex =
          HiveLocal.Primitive.total a b.lambda.atIndex :=
        total_dropLastPart b.lambda a (by omega)
      have l1 : HiveLocal.Primitive.total (a + 1) (dropRow2 b tight).lambda.atIndex =
          HiveLocal.Primitive.total (a + 1) b.lambda.atIndex :=
        total_dropLastPart b.lambda (a + 1) (by omega)
      have sl0 : (t : Int) * HiveLocal.Primitive.total a (dropRow2 b tight).lambda.atIndex =
          (t : Int) * HiveLocal.Primitive.total a b.lambda.atIndex := by rw [l0]
      have sl1 : (t : Int) * HiveLocal.Primitive.total (a + 1) (dropRow2 b tight).lambda.atIndex =
          (t : Int) * HiveLocal.Primitive.total (a + 1) b.lambda.atIndex := by rw [l1]
      omega
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact shifted ⟨(i, j'), Axis.diag⟩ (by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [Inside, Segment.src, Segment.dst, Segment.tips, neighbor] <;> omega)

theorem liftRow2_inj {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex 0 = b.lambda.atIndex (m + 1) + b.mu.atIndex 0)
    (y y' : Fiber (m + 1) (boundaryHeight (dropRow2 b tight)) t)
    (e : liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0) =
      liftRow (m + 2) (scaled t (boundaryHeight b)) y'.val ((t : Int) * b.nu.atIndex 0)) :
    y = y' := by
  apply Subtype.ext
  funext p
  by_cases hi : Interior (m + 1) p
  · have hin : Inside (m + 1) p := ⟨Int.le_of_lt hi.1, Int.le_of_lt hi.2.1, Int.le_of_lt hi.2.2⟩
    rw [liftRow2_upper tight y p hin, liftRow2_upper tight y' p hin, e]
  · rw [y.property.2 p hi, y'.property.2 p hi]

/-! ## 6. Equal stretching functions, and the reduced class -/

theorem stretch_dropRow2 {m : Nat} (b : PartitionBoundary (m + 2))
    (tight : b.nu.atIndex 0 = b.lambda.atIndex (m + 1) + b.mu.atIndex 0) (t : Nat) :
    signedStretch b t = signedStretch (dropRow2 b tight) t := by
  apply Nat.le_antisymm
  · exact stretch_le_of_inj b (dropRow2 b tight) t
      (fun z => ⟨lowerRow (m + 1) (scaled t (boundaryHeight (dropRow2 b tight))) z.val
          ((t : Int) * b.nu.atIndex 0),
        lowerRow2_feasible tight z, fun p hp => lowerRow_rim _ _ _ _ p hp⟩)
      (fun z z' h => lowerRow2_inj tight z z' (congrArg Subtype.val h))
  · exact stretch_le_of_inj (dropRow2 b tight) b t
      (fun y => ⟨liftRow (m + 2) (scaled t (boundaryHeight b)) y.val ((t : Int) * b.nu.atIndex 0),
        liftRow2_feasible tight y, fun p hp => liftRow_rim _ _ _ _ p hp⟩)
      (fun y y' h => liftRow2_inj tight y y' (congrArg Subtype.val h))

theorem weight_dropRow2 {m : Nat} (b : PartitionBoundary (m + 2))
    (tight : b.nu.atIndex 0 = b.lambda.atIndex (m + 1) + b.mu.atIndex 0) :
    (weight (dropRow2 b tight) : Int) + b.nu.atIndex 0 = (weight b : Int) := by
  have w := weight_cast b (by omega)
  have w' := weight_cast (dropRow2 b tight) (by omega)
  have v : HiveLocal.Primitive.total (m + 2) b.nu.atIndex =
      b.nu.atIndex 0 + HiveLocal.Primitive.total (m + 1) (dropRow2 b tight).nu.atIndex :=
    total_dropPart b.nu (m + 1)
  omega

/-- A tight `ν₁ = λ_n + μ₁` with `ν₁ ≥ 1` makes `b` lighter. -/
theorem lighter_of_tight2 {m : Nat} (b : PartitionBoundary (m + 2))
    (tight : b.nu.atIndex 0 = b.lambda.atIndex (m + 1) + b.mu.atIndex 0)
    (pos : 0 < b.nu.atIndex 0) : Lighter b :=
  ⟨m + 1, dropRow2 b tight, fun t => (stretch_dropRow2 b tight t).symm, by
    have := weight_dropRow2 b tight
    omega⟩

/-- **Reduced boundaries have `λ_n + μ₁ < ν₁`.** -/
theorem rowReduced_row2 {n : Nat} {b : PartitionBoundary n} (red : RowReduced b) :
    b.lambda.atIndex (n - 1) + b.mu.atIndex 0 < b.nu.atIndex 0 := by
  have two := rowReduced_rank red
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have pos : 1 ≤ signedStretch b 1 := by have := red.1.1; omega
  obtain ⟨z⟩ := fiber_of_pos pos
  have horn := horn_row2 b z
  have nu := irreducible_nu_pos red.1 (by omega)
  have hm : m + 2 - 1 = m + 1 := by omega
  rw [hm]
  by_cases tight : b.nu.atIndex 0 = b.lambda.atIndex (m + 1) + b.mu.atIndex 0
  · exact absurd (lighter_of_tight2 b tight nu) red.2
  · omega

/-- Ranks `≤ 2` have no interior lattice points, so at most one hive. -/
theorem stretch_le_one_of_rank2 {n : Nat} (b : PartitionBoundary n) (hn : n ≤ 2) (t : Nat) :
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

/-- Reduced boundaries have rank at least three. -/
theorem rowReduced_rank3 {n : Nat} {b : PartitionBoundary n} (red : RowReduced b) : 3 ≤ n :=
  Classical.byContradiction fun h => by
    have := stretch_le_one_of_rank2 b (by omega) 1
    have := red.1.1
    omega

/-- **Minimal counterexamples, symmetric form.** As `minimal_counterexample_rank`, and moreover
    `μ₁ < ν₁` and rank `n ≥ 3`: `n = ℓ(ν) ≥ 3`, `λ_n = μ_n = 0 < ν_n`,
    `max(λ₁, μ₁) < ν₁ < λ₁ + μ₁`. -/
theorem minimal_counterexample_sym (fail : ¬ EffLean.KTT33) :
    ∃ c, 2 ≤ c ∧ (∀ c', 1 ≤ c' → c' < c → Bounded c') ∧ ¬ Bounded c ∧
      ∀ d, ∃ (n : Nat) (b : PartitionBoundary n), RowReduced b ∧ signedStretch b 1 = c ∧
        ¬ LeanCycles.GrowthDegree (signedStretch b) d ∧
        (∀ N, (∀ r, N ≤ r → b.nu.atIndex r = 0) → d < Poly.tri (N - 1)) ∧
        3 ≤ n ∧ b.lambda.atIndex (n - 1) = 0 ∧ b.mu.atIndex (n - 1) = 0 ∧
        0 < b.nu.atIndex (n - 1) ∧
        b.lambda.atIndex 0 < b.nu.atIndex 0 ∧ b.mu.atIndex 0 < b.nu.atIndex 0 ∧
        b.nu.atIndex 0 < b.lambda.atIndex 0 + b.mu.atIndex 0 := by
  obtain ⟨c, two, below, nb, each⟩ := minimal_counterexample_rank fail
  refine ⟨c, two, below, nb, fun d => ?_⟩
  obtain ⟨n, b, red, e, ng, long, two', zl, zm, pos, lo, hi⟩ := each d
  have r2 := rowReduced_row2 red
  exact ⟨n, b, red, e, ng, long, rowReduced_rank3 red, zl, zm, pos, lo, by omega, hi⟩

/-- **KTT 3.3 and the effective bounds from the symmetric explicit class.** It suffices to bound,
    by `O(t^{Dq(c)})`, the stretching functions of the `RowReduced` boundaries with `ν` too long
    for the parts bound, rank `n = ℓ(ν) ≥ 3`, `λ_n = μ_n = 0 < ν_n` and
    `max(λ₁, μ₁) < ν₁ < λ₁ + μ₁`. -/
theorem ktt33_symExact
    (irr : ∀ (n : Nat) (b : PartitionBoundary n), LongRowReduced EffLean.Dq b → 3 ≤ n →
      b.lambda.atIndex (n - 1) = 0 → b.mu.atIndex (n - 1) = 0 → 0 < b.nu.atIndex (n - 1) →
      b.lambda.atIndex 0 < b.nu.atIndex 0 → b.mu.atIndex 0 < b.nu.atIndex 0 →
      b.nu.atIndex 0 < b.lambda.atIndex 0 + b.mu.atIndex 0 →
      LeanCycles.GrowthDegree (signedStretch b) (EffLean.Dq (signedStretch b 1))) :
    EffLean.KTT33 ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      LeanCycles.GrowthDegree (signedStretch b) (EffLean.Dq (signedStretch b 1))) :=
  ktt33_rankExact fun n b long _ zl zm pos lo hi =>
    irr n b long (rowReduced_rank3 long.1) zl zm pos lo
      (by have := rowReduced_row2 long.1; omega) hi

end Realize
