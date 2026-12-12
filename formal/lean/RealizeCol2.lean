import RealizeRow2

/-!
# Realize · the second forced column: `ν_n = λ₁ + μ_n`

Along the `ν` side the horizontal gaps `H(c) = h(1,c) - h(0,c)` are non-increasing (one
diagonal rhombus each), with `H(0) = t λ₁` and `H(n-1) = t(ν_n - μ_n)`: Horn's inequality
`ν_n ≤ λ₁ + μ_n` from one integral hive (`horn_col2`). If it is tight, column 1 is forced,
`h(1,c) = h(0,c) + t λ₁` (`forced_col2`), and deleting column 0 (the maps `lowerCol` and
`liftColH` of `RealizeCol`) is a bijection onto the integral hives of
`t·(λ₂…, μ₁…μ_{n-1}, ν₁…ν_{n-1})` (`stretch_dropCol2`), with `|ν|` lower by `ν_n`
(`weight_dropCol2`). The rhombi on the seam reduce to `ν` decreasing and to the horizontal
gaps of the smaller hive, which start at `t λ₂ ≤ t λ₁`.

In the reduced class `μ_n = 0 < ν_n`, so this adds `ν_n < λ₁` (`minimal_counterexample_explicit`,
`ktt33_explicit`).
-/

namespace Realize

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays PolynomialGrowth

/-! ## 1. The boundary without `λ₁`, `μ_n`, `ν_n` -/

/-- Delete `λ₁`, `μ_n` and `ν_n`; balanced when `ν_n = λ₁ + μ_n`. -/
def dropCol2 {n : Nat} (b : PartitionBoundary (n + 1))
    (tight : b.nu.atIndex n = b.lambda.atIndex 0 + b.mu.atIndex n) : PartitionBoundary n where
  lambda := dropPart b.lambda
  mu := dropLastPart b.mu
  nu := dropLastPart b.nu
  balance := by
    have bal := b.balance
    have l := total_dropPart b.lambda n
    have u := total_dropLastPart b.mu n (Nat.le_refl n)
    have u' : HiveLocal.Primitive.total (n + 1) b.mu.atIndex =
        HiveLocal.Primitive.total n b.mu.atIndex + b.mu.atIndex n := rfl
    have v := total_dropLastPart b.nu n (Nat.le_refl n)
    have v' : HiveLocal.Primitive.total (n + 1) b.nu.atIndex =
        HiveLocal.Primitive.total n b.nu.atIndex + b.nu.atIndex n := rfl
    simp only [HiveFlowTransport.Partition.size] at bal ⊢
    omega

/-! ## 2. Horizontal gaps along the `ν` side -/

/-- The horizontal gap `H(c) = h(1,c) - h(0,c)`. -/
def horizGap (h : Height) (c : Nat) : Int := ptv h 1 c - ptv h 0 c

theorem horizGap_step {N : Nat} {m : Height} {t : Nat} (y : Fiber N m t) (c : Nat)
    (h : c + 2 ≤ N) : horizGap y.val (c + 1) ≤ horizGap y.val c := by
  have s : ptv y.val 1 (c + 1) + ptv y.val 0 c ≤ ptv y.val 1 c + ptv y.val 0 (c + 1) :=
    diag_nat y 0 c (by omega)
  show ptv y.val 1 (c + 1) - ptv y.val 0 (c + 1) ≤ ptv y.val 1 c - ptv y.val 0 c
  omega

theorem horizGap_mono {N : Nat} {m : Height} {t : Nat} (y : Fiber N m t) :
    ∀ c₁ c₂, c₁ ≤ c₂ → c₂ + 1 ≤ N → horizGap y.val c₂ ≤ horizGap y.val c₁ := by
  intro c₁ c₂
  induction c₂ with
  | zero =>
    intro h _
    have : c₁ = 0 := by omega
    subst this
    exact Int.le_refl _
  | succ k ih =>
    intro h hN
    by_cases e : c₁ = k + 1
    · subst e
      exact Int.le_refl _
    · exact Int.le_trans (horizGap_step y k (by omega)) (ih (by omega) (by omega))

theorem horizGap_first {r : Nat} {b : PartitionBoundary (r + 1)} {t : Nat}
    (y : Fiber (r + 1) (boundaryHeight b) t) :
    horizGap y.val 0 = (t : Int) * b.lambda.atIndex 0 := by
  have r1 := row0_pv y 1
  rw [total_one] at r1
  have w := row0_pv y 0
  have z0 : HiveLocal.Primitive.total 0 b.lambda.atIndex = 0 := rfl
  rw [z0, Int.mul_zero] at w
  show ptv y.val 1 0 - ptv y.val 0 0 = _
  omega

theorem horizGap_last {r : Nat} {b : PartitionBoundary (r + 1)} {t : Nat}
    (y : Fiber (r + 1) (boundaryHeight b) t) :
    horizGap y.val r = (t : Int) * b.nu.atIndex r - (t : Int) * b.mu.atIndex r := by
  have d : ptv y.val 1 r = (t : Int) * (HiveLocal.Primitive.total (r + 1) b.lambda.atIndex +
      HiveLocal.Primitive.total r b.mu.atIndex) := diag_pv y 1 r (Nat.le_refl 1) (by omega)
  rw [Int.mul_add] at d
  have l := left_pv y r
  have bal : HiveLocal.Primitive.total (r + 1) b.nu.atIndex =
      HiveLocal.Primitive.total (r + 1) b.lambda.atIndex +
        HiveLocal.Primitive.total (r + 1) b.mu.atIndex := b.balance
  have tn : HiveLocal.Primitive.total (r + 1) b.nu.atIndex =
      HiveLocal.Primitive.total r b.nu.atIndex + b.nu.atIndex r := rfl
  have tm : HiveLocal.Primitive.total (r + 1) b.mu.atIndex =
      HiveLocal.Primitive.total r b.mu.atIndex + b.mu.atIndex r := rfl
  have s1 := tmul_add t tn
  have s2 := tmul_add t tm
  have s3 := tmul_add t bal
  show ptv y.val 1 r - ptv y.val 0 r = _
  omega

/-- **Horn's inequality `ν_n ≤ λ₁ + μ_n` from one integral hive.** -/
theorem horn_col2 {r : Nat} (b : PartitionBoundary (r + 1))
    (z : Fiber (r + 1) (boundaryHeight b) 1) :
    b.nu.atIndex r ≤ b.lambda.atIndex 0 + b.mu.atIndex r := by
  have g0 := horizGap_first z
  have gl := horizGap_last z
  have mono := horizGap_mono z 0 r (Nat.zero_le r) (Nat.le_refl _)
  have e1 : ((1 : Nat) : Int) = 1 := rfl
  rw [e1] at g0 gl
  omega

/-- **The second forced column.** If `ν_n = λ₁ + μ_n`, then `z(1,c) = z(0,c) + t λ₁`. -/
theorem forced_col2 {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex 0 + b.mu.atIndex (m + 1))
    (z : Fiber (m + 2) (boundaryHeight b) t) (c : Nat) (hc : c ≤ m + 1) :
    ptv z.val 1 c = ptv z.val 0 c + (t : Int) * b.lambda.atIndex 0 := by
  have g0 := horizGap_first z
  have gl := horizGap_last z
  have lo := horizGap_mono z 0 c (Nat.zero_le c) (by omega)
  have hi := horizGap_mono z c (m + 1) hc (by omega)
  have st := tmul_add t tight
  have ga : horizGap z.val c = ptv z.val 1 c - ptv z.val 0 c := rfl
  omega

/-! ## 3. Rims of `b` and of `b̂` -/

theorem rim_consistent_col2 {m : Nat} (b : PartitionBoundary (m + 2))
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex 0 + b.mu.atIndex (m + 1)) (a c : Nat)
    (h : c = 0 ∨ a + c = m + 1) :
    boundaryHeight b (((a + 1 : Nat) : Int), (c : Int)) =
      boundaryHeight (dropCol2 b tight) ((a : Int), (c : Int)) + b.lambda.atIndex 0 := by
  have l : HiveLocal.Primitive.total (a + 1) b.lambda.atIndex =
      b.lambda.atIndex 0 + HiveLocal.Primitive.total a (dropCol2 b tight).lambda.atIndex :=
    total_dropPart b.lambda a
  rcases h with h | h
  · subst h
    rw [bh_row0' b (a + 1), bh_row0' (dropCol2 b tight) a]
    omega
  · rw [bh_diag' b (a + 1) c (by omega) (by omega)]
    have lm : HiveLocal.Primitive.total (m + 2) b.lambda.atIndex =
        b.lambda.atIndex 0 + HiveLocal.Primitive.total (m + 1) (dropCol2 b tight).lambda.atIndex :=
      total_dropPart b.lambda (m + 1)
    have um : HiveLocal.Primitive.total c (dropCol2 b tight).mu.atIndex =
        HiveLocal.Primitive.total c b.mu.atIndex := total_dropLastPart b.mu c (by omega)
    by_cases ha : a = 0
    · subst ha
      rw [bh_left' (dropCol2 b tight) c]
      have bal : HiveLocal.Primitive.total (m + 1) (dropCol2 b tight).nu.atIndex =
          HiveLocal.Primitive.total (m + 1) (dropCol2 b tight).lambda.atIndex +
            HiveLocal.Primitive.total (m + 1) (dropCol2 b tight).mu.atIndex :=
        (dropCol2 b tight).balance
      have hc : c = m + 1 := by omega
      subst hc
      omega
    · rw [bh_diag' (dropCol2 b tight) a c (by omega) h]
      omega

/-! ## 4. Deleting the forced column -/

theorem lowerCol2_inside {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex 0 + b.mu.atIndex (m + 1))
    (z : Fiber (m + 2) (boundaryHeight b) t) (p : Pt) (hp : Inside (m + 1) p) :
    lowerCol (m + 1) (scaled t (boundaryHeight (dropCol2 b tight))) z.val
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
    show (t : Int) * boundaryHeight (dropCol2 b tight) ((a : Int), (c : Int)) =
      z.val ((a : Int) + 1, (c : Int)) - (t : Int) * b.lambda.atIndex 0
    have zc : z.val ((a : Int) + 1, (c : Int)) = ptv z.val (a + 1) c := val_congr _ (by omega) rfl
    rw [zc]
    by_cases ha : a = 0
    · subst ha
      have f := forced_col2 tight z c (by omega)
      have l := left_pv z c
      have v : HiveLocal.Primitive.total c (dropCol2 b tight).nu.atIndex =
          HiveLocal.Primitive.total c b.nu.atIndex :=
        total_dropLastPart b.nu c (by omega)
      have sv : (t : Int) * HiveLocal.Primitive.total c (dropCol2 b tight).nu.atIndex =
          (t : Int) * HiveLocal.Primitive.total c b.nu.atIndex := by rw [v]
      rw [bh_left']
      show (t : Int) * HiveLocal.Primitive.total c (dropCol2 b tight).nu.atIndex =
        ptv z.val 1 c - (t : Int) * b.lambda.atIndex 0
      omega
    · have hcase : c = 0 ∨ a + c = m + 1 := by omega
      have rc := rim_consistent_col2 b tight a c hcase
      have zr := fiber_rim_pv z (a + 1) c (by omega)
      rw [zr, rc, Int.mul_add]
      omega

theorem lowerCol2_feasible {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex 0 + b.mu.atIndex (m + 1))
    (z : Fiber (m + 2) (boundaryHeight b) t) :
    Feasible (m + 1) (lowerCol (m + 1) (scaled t (boundaryHeight (dropCol2 b tight))) z.val
      ((t : Int) * b.lambda.atIndex 0)) := by
  intro e dom
  rw [rh_colRight (lowerCol2_inside tight z) e dom]
  exact z.property.1 _ (dom_colRight dom)

theorem lowerCol2_inj {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex 0 + b.mu.atIndex (m + 1))
    (z z' : Fiber (m + 2) (boundaryHeight b) t)
    (e : lowerCol (m + 1) (scaled t (boundaryHeight (dropCol2 b tight))) z.val
        ((t : Int) * b.lambda.atIndex 0) =
      lowerCol (m + 1) (scaled t (boundaryHeight (dropCol2 b tight))) z'.val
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
    have a := lowerCol2_inside tight z _ q
    have a' := lowerCol2_inside tight z' _ q
    have ee := congrFun e (i - 1, j)
    have c : z.val ((i - 1, j).1 + 1, (i - 1, j).2) = z.val (i, j) :=
      val_congr _ (by show i - 1 + 1 = i; omega) rfl
    have c' : z'.val ((i - 1, j).1 + 1, (i - 1, j).2) = z'.val (i, j) :=
      val_congr _ (by show i - 1 + 1 = i; omega) rfl
    omega
  · rw [z.property.2 _ hi, z'.property.2 _ hi]

/-! ## 5. Putting the forced column back -/

theorem liftCol2_right {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex 0 + b.mu.atIndex (m + 1))
    (y : Fiber (m + 1) (boundaryHeight (dropCol2 b tight)) t) (p : Pt) (hp : Inside (m + 1) p) :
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
        (t : Int) * boundaryHeight (dropCol2 b tight) ((a : Int), (c : Int)) :=
      fiber_rim_pv y a c (by omega)
    have rc := rim_consistent_col2 b tight a c hcase
    have sc : scaled t (boundaryHeight b) ((a : Int) + 1, (c : Int)) =
        (t : Int) * boundaryHeight b (((a + 1 : Nat) : Int), (c : Int)) := by
      show (t : Int) * boundaryHeight b ((a : Int) + 1, (c : Int)) = _
      rw [val_congr (boundaryHeight b) (by omega : (a : Int) + 1 = ((a + 1 : Nat) : Int))
        (rfl : (c : Int) = c)]
    rw [yr, sc, rc, Int.mul_add]
    omega

theorem liftCol2_feasible {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex 0 + b.mu.atIndex (m + 1))
    (y : Fiber (m + 1) (boundaryHeight (dropCol2 b tight)) t) :
    Feasible (m + 2) (liftColH b t y.val) := by
  have right : ∀ a c : Nat, a + c ≤ m + 1 →
      ptv (liftColH b t y.val) (a + 1) c = ptv y.val a c + (t : Int) * b.lambda.atIndex 0 := by
    intro a c h
    have u := liftCol2_right tight y ((a : Int), (c : Int)) (inside_nat h)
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
  have shifted : ∀ e : Segment, DomainRhombus (Inside (m + 1)) e →
      0 ≤ rh (liftColH b t y.val) (colRight e) := fun e dom => by
    rw [← rh_colRight (liftCol2_right tight y) e dom]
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
      have n1 : HiveLocal.Primitive.total (c + 1) (dropCol2 b tight).nu.atIndex =
          HiveLocal.Primitive.total (c + 1) b.nu.atIndex :=
        total_dropLastPart b.nu (c + 1) (by omega)
      have n0 : HiveLocal.Primitive.total c (dropCol2 b tight).nu.atIndex =
          HiveLocal.Primitive.total c b.nu.atIndex :=
        total_dropLastPart b.nu c (by omega)
      have sn1 : (t : Int) * HiveLocal.Primitive.total (c + 1) (dropCol2 b tight).nu.atIndex =
          (t : Int) * HiveLocal.Primitive.total (c + 1) b.nu.atIndex := by rw [n1]
      have sn0 : (t : Int) * HiveLocal.Primitive.total c (dropCol2 b tight).nu.atIndex =
          (t : Int) * HiveLocal.Primitive.total c b.nu.atIndex := by rw [n0]
      have t1 : HiveLocal.Primitive.total (c + 2) b.nu.atIndex =
          HiveLocal.Primitive.total (c + 1) b.nu.atIndex + b.nu.atIndex (c + 1) := rfl
      have t2 : HiveLocal.Primitive.total (c + 1) b.nu.atIndex =
          HiveLocal.Primitive.total c b.nu.atIndex + b.nu.atIndex c := rfl
      have s1 := tmul_add t t1
      have s2 := tmul_add t t2
      have dec := tmul_le t (atIndex_succ_le b.nu c)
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
      have y1 := left_pv y (c + 1)
      have n1 : HiveLocal.Primitive.total (c + 1) (dropCol2 b tight).nu.atIndex =
          HiveLocal.Primitive.total (c + 1) b.nu.atIndex :=
        total_dropLastPart b.nu (c + 1) (by omega)
      have sn1 : (t : Int) * HiveLocal.Primitive.total (c + 1) (dropCol2 b tight).nu.atIndex =
          (t : Int) * HiveLocal.Primitive.total (c + 1) b.nu.atIndex := by rw [n1]
      have g := horizGap_mono y 0 c (Nat.zero_le c) (by omega)
      have g0 := horizGap_first y
      have ga : horizGap y.val c = ptv y.val 1 c - ptv y.val 0 c := rfl
      have l1 : (dropCol2 b tight).lambda.atIndex 0 = b.lambda.atIndex (0 + 1) :=
        dropPart_atIndex b.lambda 0
      have l2 := tmul_le t (atIndex_succ_le b.lambda 0)
      rw [l1] at g0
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
      have n1 : HiveLocal.Primitive.total (c + 1) (dropCol2 b tight).nu.atIndex =
          HiveLocal.Primitive.total (c + 1) b.nu.atIndex :=
        total_dropLastPart b.nu (c + 1) (by omega)
      have n0 : HiveLocal.Primitive.total c (dropCol2 b tight).nu.atIndex =
          HiveLocal.Primitive.total c b.nu.atIndex :=
        total_dropLastPart b.nu c (by omega)
      have sn1 : (t : Int) * HiveLocal.Primitive.total (c + 1) (dropCol2 b tight).nu.atIndex =
          (t : Int) * HiveLocal.Primitive.total (c + 1) b.nu.atIndex := by rw [n1]
      have sn0 : (t : Int) * HiveLocal.Primitive.total c (dropCol2 b tight).nu.atIndex =
          (t : Int) * HiveLocal.Primitive.total c b.nu.atIndex := by rw [n0]
      omega
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact shifted ⟨(i', j), Axis.diag⟩ (by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [Inside, Segment.src, Segment.dst, Segment.tips, neighbor] <;> omega)

theorem liftCol2_inj {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex 0 + b.mu.atIndex (m + 1))
    (y y' : Fiber (m + 1) (boundaryHeight (dropCol2 b tight)) t)
    (e : liftColH b t y.val = liftColH b t y'.val) : y = y' := by
  apply Subtype.ext
  funext p
  by_cases hi : Interior (m + 1) p
  · have hin : Inside (m + 1) p := ⟨Int.le_of_lt hi.1, Int.le_of_lt hi.2.1, Int.le_of_lt hi.2.2⟩
    rw [liftCol2_right tight y p hin, liftCol2_right tight y' p hin, e]
  · rw [y.property.2 p hi, y'.property.2 p hi]

/-! ## 6. Equal stretching functions, and the reduced class -/

theorem stretch_dropCol2 {m : Nat} (b : PartitionBoundary (m + 2))
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex 0 + b.mu.atIndex (m + 1)) (t : Nat) :
    signedStretch b t = signedStretch (dropCol2 b tight) t := by
  apply Nat.le_antisymm
  · exact stretch_le_of_inj b (dropCol2 b tight) t
      (fun z => ⟨lowerCol (m + 1) (scaled t (boundaryHeight (dropCol2 b tight))) z.val
          ((t : Int) * b.lambda.atIndex 0),
        lowerCol2_feasible tight z, fun p hp => lowerCol_rim _ _ _ _ p hp⟩)
      (fun z z' h => lowerCol2_inj tight z z' (congrArg Subtype.val h))
  · exact stretch_le_of_inj (dropCol2 b tight) b t
      (fun y => ⟨liftColH b t y.val, liftCol2_feasible tight y,
        fun p hp => liftCol_rim b t y.val p hp⟩)
      (fun y y' h => liftCol2_inj tight y y' (congrArg Subtype.val h))

theorem weight_dropCol2 {m : Nat} (b : PartitionBoundary (m + 2))
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex 0 + b.mu.atIndex (m + 1)) :
    (weight (dropCol2 b tight) : Int) + b.nu.atIndex (m + 1) = (weight b : Int) := by
  have w := weight_cast b (by omega)
  have w' := weight_cast (dropCol2 b tight) (by omega)
  have v : HiveLocal.Primitive.total (m + 1) (dropCol2 b tight).nu.atIndex =
      HiveLocal.Primitive.total (m + 1) b.nu.atIndex :=
    total_dropLastPart b.nu (m + 1) (Nat.le_refl _)
  have v' : HiveLocal.Primitive.total (m + 2) b.nu.atIndex =
      HiveLocal.Primitive.total (m + 1) b.nu.atIndex + b.nu.atIndex (m + 1) := rfl
  omega

/-- A tight `ν_n = λ₁ + μ_n` with `ν_n ≥ 1` makes `b` lighter. -/
theorem lighter_of_col2Tight {m : Nat} (b : PartitionBoundary (m + 2))
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex 0 + b.mu.atIndex (m + 1))
    (pos : 0 < b.nu.atIndex (m + 1)) : Lighter b :=
  ⟨m + 1, dropCol2 b tight, fun t => (stretch_dropCol2 b tight t).symm, by
    have := weight_dropCol2 b tight
    omega⟩

/-- **Reduced boundaries with `ν_n ≥ 1` have `ν_n < λ₁ + μ_n`.** -/
theorem rowReduced_col2 {n : Nat} {b : PartitionBoundary n} (red : RowReduced b)
    (pos : 0 < b.nu.atIndex (n - 1)) :
    b.nu.atIndex (n - 1) < b.lambda.atIndex 0 + b.mu.atIndex (n - 1) := by
  have two := rowReduced_rank red
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have one : 1 ≤ signedStretch b 1 := by have := red.1.1; omega
  obtain ⟨z⟩ := fiber_of_pos one
  have horn := horn_col2 b z
  have hm : m + 2 - 1 = m + 1 := by omega
  rw [hm] at pos ⊢
  by_cases tight : b.nu.atIndex (m + 1) = b.lambda.atIndex 0 + b.mu.atIndex (m + 1)
  · exact absurd (lighter_of_col2Tight b tight pos) red.2
  · omega

/-- **Minimal counterexamples, explicit class.** As `minimal_counterexample_sym`, and moreover
    `ν_n < λ₁`: rank `n = ℓ(ν) ≥ 3`, `λ_n = μ_n = 0 < ν_n < λ₁`,
    `max(λ₁, μ₁) < ν₁ < λ₁ + μ₁`. -/
theorem minimal_counterexample_explicit (fail : ¬ EffLean.KTT33) :
    ∃ c, 2 ≤ c ∧ (∀ c', 1 ≤ c' → c' < c → Bounded c') ∧ ¬ Bounded c ∧
      ∀ d, ∃ (n : Nat) (b : PartitionBoundary n), RowReduced b ∧ signedStretch b 1 = c ∧
        ¬ LeanCycles.GrowthDegree (signedStretch b) d ∧
        (∀ N, (∀ r, N ≤ r → b.nu.atIndex r = 0) → d < Poly.tri (N - 1)) ∧
        3 ≤ n ∧ b.lambda.atIndex (n - 1) = 0 ∧ b.mu.atIndex (n - 1) = 0 ∧
        0 < b.nu.atIndex (n - 1) ∧ b.nu.atIndex (n - 1) < b.lambda.atIndex 0 ∧
        b.lambda.atIndex 0 < b.nu.atIndex 0 ∧ b.mu.atIndex 0 < b.nu.atIndex 0 ∧
        b.nu.atIndex 0 < b.lambda.atIndex 0 + b.mu.atIndex 0 := by
  obtain ⟨c, two, below, nb, each⟩ := minimal_counterexample_sym fail
  refine ⟨c, two, below, nb, fun d => ?_⟩
  obtain ⟨n, b, red, e, ng, long, three, zl, zm, pos, lo, lo2, hi⟩ := each d
  have c2 := rowReduced_col2 red pos
  exact ⟨n, b, red, e, ng, long, three, zl, zm, pos, by omega, lo, lo2, hi⟩

/-- **KTT 3.3 and the effective bounds from the explicit class.** It suffices to bound, by
    `O(t^{Dq(c)})`, the stretching functions of the `RowReduced` boundaries with `ν` too long
    for the parts bound, rank `n = ℓ(ν) ≥ 3`, `λ_n = μ_n = 0 < ν_n < λ₁` and
    `max(λ₁, μ₁) < ν₁ < λ₁ + μ₁`. -/
theorem ktt33_explicit
    (irr : ∀ (n : Nat) (b : PartitionBoundary n), LongRowReduced EffLean.Dq b → 3 ≤ n →
      b.lambda.atIndex (n - 1) = 0 → b.mu.atIndex (n - 1) = 0 → 0 < b.nu.atIndex (n - 1) →
      b.nu.atIndex (n - 1) < b.lambda.atIndex 0 →
      b.lambda.atIndex 0 < b.nu.atIndex 0 → b.mu.atIndex 0 < b.nu.atIndex 0 →
      b.nu.atIndex 0 < b.lambda.atIndex 0 + b.mu.atIndex 0 →
      LeanCycles.GrowthDegree (signedStretch b) (EffLean.Dq (signedStretch b 1))) :
    EffLean.KTT33 ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      LeanCycles.GrowthDegree (signedStretch b) (EffLean.Dq (signedStretch b 1))) :=
  ktt33_symExact fun n b long three zl zm pos lo lo2 hi =>
    irr n b long three zl zm pos (by have := rowReduced_col2 long.1 pos; omega) lo lo2 hi

end Realize
