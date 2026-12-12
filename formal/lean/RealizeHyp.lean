import RealizeCol2

/-!
# Realize · the forced line along the `μ` side: `ν_n = λ_n + μ₁`

On the line `a + c = n - 1` the north differences `N(a, c) = h(a, c+1) - h(a, c)` are
non-decreasing in `a` (one east rhombus each), from `N(0, n-1) = t ν_n` to
`N(n-1, 0) = t(λ_n + μ₁)`: Horn's inequality `ν_n ≤ λ_n + μ₁` from one integral hive
(`horn_hyp`). If it is tight, the line `a + c = n - 1` is forced, `h(a, c) = h(a, c+1) - t ν_n`
(`forced_hyp`), and restricting to the rank-`(n-1)` triangle is a bijection onto the integral
hives of `t·(λ₁…λ_{n-1}, μ₂…μ_n, ν₁…ν_{n-1})` (`stretch_dropHyp`), with `|ν|` lower by `ν_n`
(`weight_dropHyp`). On the seam the east rhombi are flat, the north rhombi reduce to `μ`
decreasing, and the diagonal rhombi to the north differences of the smaller hive, which start
at `t ν_{n-1} ≥ t ν_n`.

In the reduced class `λ_n = 0 < ν_n`, so this adds `ν_n < μ₁`. With `RealizeRow`,
`RealizeCol`, `RealizeRow2`, `RealizeCol2` and `RealizeHorn`, all six boundary-strip
inequalities are strict in the minimal counterexample (`minimal_counterexample_strict`,
`ktt33_strict`).
-/

namespace Realize

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays PolynomialGrowth

/-! ## 1. The boundary without `λ_n`, `μ₁`, `ν_n` -/

/-- Delete `λ_n`, `μ₁` and `ν_n`; balanced when `ν_n = λ_n + μ₁`. -/
def dropHyp {n : Nat} (b : PartitionBoundary (n + 1))
    (tight : b.nu.atIndex n = b.lambda.atIndex n + b.mu.atIndex 0) : PartitionBoundary n where
  lambda := dropLastPart b.lambda
  mu := dropPart b.mu
  nu := dropLastPart b.nu
  balance := by
    have bal := b.balance
    have l := total_dropLastPart b.lambda n (Nat.le_refl n)
    have l' : HiveLocal.Primitive.total (n + 1) b.lambda.atIndex =
        HiveLocal.Primitive.total n b.lambda.atIndex + b.lambda.atIndex n := rfl
    have u := total_dropPart b.mu n
    have v := total_dropLastPart b.nu n (Nat.le_refl n)
    have v' : HiveLocal.Primitive.total (n + 1) b.nu.atIndex =
        HiveLocal.Primitive.total n b.nu.atIndex + b.nu.atIndex n := rfl
    simp only [HiveFlowTransport.Partition.size] at bal ⊢
    omega

/-! ## 2. North differences along a line -/

/-- The north difference `h(a, c+1) - h(a, c)`. -/
def northDiff (h : Height) (a c : Nat) : Int := ptv h a (c + 1) - ptv h a c

theorem northDiff_step {R : Nat} {m : Height} {t : Nat} (y : Fiber R m t) (a c : Nat)
    (h : a + c + 2 ≤ R) : northDiff y.val a (c + 1) ≤ northDiff y.val (a + 1) c := by
  have s := east_nat y a c h
  show ptv y.val a (c + 2) - ptv y.val a (c + 1) ≤ ptv y.val (a + 1) (c + 1) - ptv y.val (a + 1) c
  omega

/-- On the line `a + c = K` of a rank-`(K+1)` hive, `N(0, K) ≤ N(a, c)`. -/
theorem northDiff_lo {K : Nat} {m : Height} {t : Nat} (y : Fiber (K + 1) m t) :
    ∀ a c, a + c = K → northDiff y.val 0 K ≤ northDiff y.val a c := by
  intro a
  induction a with
  | zero =>
    intro c h
    have e : c = K := by omega
    have q : northDiff y.val 0 c = northDiff y.val 0 K := by rw [e]
    omega
  | succ a ih =>
    intro c h
    exact Int.le_trans (ih (c + 1) (by omega)) (northDiff_step y a c (by omega))

/-- On the line `a + c = K` of a rank-`(K+1)` hive, `N(a, c) ≤ N(K, 0)`. -/
theorem northDiff_hi {K : Nat} {m : Height} {t : Nat} (y : Fiber (K + 1) m t) :
    ∀ c a, a + c = K → northDiff y.val a c ≤ northDiff y.val K 0 := by
  intro c
  induction c with
  | zero =>
    intro a h
    have e : a = K := by omega
    have q : northDiff y.val a 0 = northDiff y.val K 0 := by rw [e]
    omega
  | succ c ih =>
    intro a h
    exact Int.le_trans (northDiff_step y a c (by omega)) (ih (a + 1) (by omega))

/-- The rim on the line `a + c = n`, uniformly (the corner `(0, n)` by the balance). -/
theorem bh_hyp_outer {m : Nat} (b : PartitionBoundary (m + 2)) (a c : Nat) (h : a + c = m + 2) :
    boundaryHeight b ((a : Int), (c : Int)) =
      HiveLocal.Primitive.total (m + 2) b.lambda.atIndex +
        HiveLocal.Primitive.total c b.mu.atIndex := by
  by_cases hc : c = 0
  · subst hc
    have ha : a = m + 2 := by omega
    subst ha
    rw [bh_row0']
    have z0 : HiveLocal.Primitive.total 0 b.mu.atIndex = 0 := rfl
    omega
  · by_cases ha : a = 0
    · subst ha
      have hc' : c = m + 2 := by omega
      subst hc'
      rw [bh_left']
      have bal : HiveLocal.Primitive.total (m + 2) b.nu.atIndex =
          HiveLocal.Primitive.total (m + 2) b.lambda.atIndex +
            HiveLocal.Primitive.total (m + 2) b.mu.atIndex := b.balance
      exact bal
    · exact bh_diag b a c (by omega) (by omega)

/-! ## 3. Horn's inequality and the forced line -/

theorem horn_hyp_gap {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (z : Fiber (m + 2) (boundaryHeight b) t) :
    northDiff z.val 0 (m + 1) = (t : Int) * b.nu.atIndex (m + 1) ∧
    northDiff z.val (m + 1) 0 =
      (t : Int) * b.lambda.atIndex (m + 1) + (t : Int) * b.mu.atIndex 0 := by
  have e0 : northDiff z.val 0 (m + 1) = ptv z.val 0 (m + 2) - ptv z.val 0 (m + 1) := rfl
  have e1 : northDiff z.val (m + 1) 0 = ptv z.val (m + 1) 1 - ptv z.val (m + 1) 0 := rfl
  have l2 := left_pv z (m + 2)
  have l1 := left_pv z (m + 1)
  have tn : HiveLocal.Primitive.total (m + 2) b.nu.atIndex =
      HiveLocal.Primitive.total (m + 1) b.nu.atIndex + b.nu.atIndex (m + 1) := rfl
  have sn := tmul_add t tn
  have d1 : ptv z.val (m + 1) 1 = (t : Int) * (HiveLocal.Primitive.total (m + 2) b.lambda.atIndex +
      HiveLocal.Primitive.total 1 b.mu.atIndex) := diag_pv z (m + 1) 1 (by omega) (by omega)
  rw [total_one, Int.mul_add] at d1
  have w := row0_pv z (m + 1)
  have tl : HiveLocal.Primitive.total (m + 2) b.lambda.atIndex =
      HiveLocal.Primitive.total (m + 1) b.lambda.atIndex + b.lambda.atIndex (m + 1) := rfl
  have sl := tmul_add t tl
  constructor <;> omega

/-- **Horn's inequality `ν_n ≤ λ_n + μ₁` from one integral hive.** -/
theorem horn_hyp {m : Nat} (b : PartitionBoundary (m + 2))
    (z : Fiber (m + 2) (boundaryHeight b) 1) :
    b.nu.atIndex (m + 1) ≤ b.lambda.atIndex (m + 1) + b.mu.atIndex 0 := by
  obtain ⟨g0, g1⟩ := horn_hyp_gap z
  have mono := northDiff_lo z (m + 1) 0 (by omega)
  have e1 : ((1 : Nat) : Int) = 1 := rfl
  rw [e1] at g0 g1
  omega

/-- **The forced line.** If `ν_n = λ_n + μ₁`, then `z(a, c+1) = z(a, c) + t ν_n` on
    `a + c = n - 1`. -/
theorem forced_hyp {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex (m + 1) + b.mu.atIndex 0)
    (z : Fiber (m + 2) (boundaryHeight b) t) (a c : Nat) (hs : a + c = m + 1) :
    ptv z.val a (c + 1) = ptv z.val a c + (t : Int) * b.nu.atIndex (m + 1) := by
  obtain ⟨g0, g1⟩ := horn_hyp_gap z
  have lo := northDiff_lo z a c hs
  have hi := northDiff_hi z c a hs
  have st := tmul_add t tight
  have ea : northDiff z.val a c = ptv z.val a (c + 1) - ptv z.val a c := rfl
  omega

/-- Values of an integral hive of `t·b̂` on its outer line `a + c = n - 1`. -/
theorem inner_hyp {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex (m + 1) + b.mu.atIndex 0)
    (y : Fiber (m + 1) (boundaryHeight (dropHyp b tight)) t) (a c : Nat) (hs : a + c = m + 1) :
    ptv y.val a c + (t : Int) * b.mu.atIndex 0 =
      (t : Int) * HiveLocal.Primitive.total (m + 1) b.lambda.atIndex +
        (t : Int) * HiveLocal.Primitive.total (c + 1) b.mu.atIndex := by
  have r := fiber_rim_pv y a c (by omega)
  have u : HiveLocal.Primitive.total (c + 1) b.mu.atIndex =
      b.mu.atIndex 0 + HiveLocal.Primitive.total c (dropHyp b tight).mu.atIndex :=
    total_dropPart b.mu c
  have su := tmul_add t u
  have l : HiveLocal.Primitive.total (m + 1) (dropHyp b tight).lambda.atIndex =
      HiveLocal.Primitive.total (m + 1) b.lambda.atIndex :=
    total_dropLastPart b.lambda (m + 1) (Nat.le_refl _)
  have sl : (t : Int) * HiveLocal.Primitive.total (m + 1) (dropHyp b tight).lambda.atIndex =
      (t : Int) * HiveLocal.Primitive.total (m + 1) b.lambda.atIndex := by rw [l]
  by_cases ha : a = 0
  · subst ha
    have hc : c = m + 1 := by omega
    subst hc
    rw [bh_left'] at r
    have bal : HiveLocal.Primitive.total (m + 1) (dropHyp b tight).nu.atIndex =
        HiveLocal.Primitive.total (m + 1) (dropHyp b tight).lambda.atIndex +
          HiveLocal.Primitive.total (m + 1) (dropHyp b tight).mu.atIndex :=
      (dropHyp b tight).balance
    have sb := tmul_add t bal
    omega
  · rw [bh_diag' (dropHyp b tight) a c (by omega) hs, Int.mul_add] at r
    omega

/-! ## 4. Restricting to the smaller triangle -/

open Classical in
/-- Keep a height on the interior of the rank-`N` triangle (off the interior: `rim`). -/
noncomputable def restrictH (N : Nat) (rim z : Height) (p : Pt) : Int :=
  if Interior N p then z p else rim p

theorem restrictH_rim (N : Nat) (rim z : Height) (p : Pt) (hp : ¬ Interior N p) :
    restrictH N rim z p = rim p := by
  unfold restrictH
  rw [if_neg hp]

/-- The lifted height of a hive `y` of `t·b̂` (off the rank-`n` interior: the rim of `t·b`). -/
noncomputable def liftHypH {m : Nat} (b : PartitionBoundary (m + 2)) (t : Nat) (y : Height) :
    Height :=
  restrictH (m + 2) (scaled t (boundaryHeight b)) y

theorem liftHyp_rim {m : Nat} (b : PartitionBoundary (m + 2)) (t : Nat) (y : Height) (p : Pt)
    (hp : ¬ Interior (m + 2) p) : liftHypH b t y p = scaled t (boundaryHeight b) p := by
  unfold liftHypH restrictH
  rw [if_neg hp]

theorem rh_eq_on {N : Nat} {H K : Height} (hk : ∀ p, Inside N p → H p = K p) (e : Segment)
    (dom : DomainRhombus (Inside N) e) : rh H e = rh K e := by
  obtain ⟨d1, d2, d3, d4⟩ := dom
  unfold rh slack
  rw [hk _ d1, hk _ d2, hk _ d3, hk _ d4]

theorem lowerHyp_inside {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex (m + 1) + b.mu.atIndex 0)
    (z : Fiber (m + 2) (boundaryHeight b) t) (p : Pt) (hp : Inside (m + 1) p) :
    restrictH (m + 1) (scaled t (boundaryHeight (dropHyp b tight))) z.val p = z.val p := by
  obtain ⟨p1, p2⟩ := p
  have i1 : 0 ≤ p1 := hp.1
  have i2 : 0 ≤ p2 := hp.2.1
  have i3 : p1 + p2 ≤ ((m + 1 : Nat) : Int) := hp.2.2
  obtain ⟨a, rfl⟩ : ∃ a : Nat, p1 = (a : Int) := ⟨p1.toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : Nat, p2 = (c : Int) := ⟨p2.toNat, by omega⟩
  unfold restrictH
  by_cases hi : Interior (m + 1) ((a : Int), (c : Int))
  · rw [if_pos hi]
  · rw [if_neg hi]
    have hi' : ¬ (0 < a ∧ 0 < c ∧ a + c < m + 1) := fun h => hi (interior_nat.mpr h)
    show (t : Int) * boundaryHeight (dropHyp b tight) ((a : Int), (c : Int)) = ptv z.val a c
    by_cases hc : c = 0
    · subst hc
      rw [bh_row0', row0_pv z a]
      have l : HiveLocal.Primitive.total a (dropHyp b tight).lambda.atIndex =
          HiveLocal.Primitive.total a b.lambda.atIndex :=
        total_dropLastPart b.lambda a (by omega)
      rw [l]
    · by_cases ha : a = 0
      · subst ha
        rw [bh_left', left_pv z c]
        have v : HiveLocal.Primitive.total c (dropHyp b tight).nu.atIndex =
            HiveLocal.Primitive.total c b.nu.atIndex :=
          total_dropLastPart b.nu c (by omega)
        rw [v]
      · have hs : a + c = m + 1 := by omega
        rw [bh_diag' (dropHyp b tight) a c (by omega) hs, Int.mul_add]
        have f := forced_hyp tight z a c hs
        have r := fiber_rim_pv z a (c + 1) (by omega)
        rw [bh_diag' b a (c + 1) (by omega) (by omega), Int.mul_add] at r
        have l : HiveLocal.Primitive.total (m + 1) (dropHyp b tight).lambda.atIndex =
            HiveLocal.Primitive.total (m + 1) b.lambda.atIndex :=
          total_dropLastPart b.lambda (m + 1) (Nat.le_refl _)
        have sl : (t : Int) * HiveLocal.Primitive.total (m + 1) (dropHyp b tight).lambda.atIndex =
            (t : Int) * HiveLocal.Primitive.total (m + 1) b.lambda.atIndex := by rw [l]
        have u : HiveLocal.Primitive.total (c + 1) b.mu.atIndex =
            b.mu.atIndex 0 + HiveLocal.Primitive.total c (dropHyp b tight).mu.atIndex :=
          total_dropPart b.mu c
        have su := tmul_add t u
        have tl : HiveLocal.Primitive.total (m + 2) b.lambda.atIndex =
            HiveLocal.Primitive.total (m + 1) b.lambda.atIndex + b.lambda.atIndex (m + 1) := rfl
        have stl := tmul_add t tl
        have st := tmul_add t tight
        omega

theorem lowerHyp_feasible {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex (m + 1) + b.mu.atIndex 0)
    (z : Fiber (m + 2) (boundaryHeight b) t) :
    Feasible (m + 1) (restrictH (m + 1) (scaled t (boundaryHeight (dropHyp b tight))) z.val) := by
  intro e dom
  rw [rh_eq_on (lowerHyp_inside tight z) e dom]
  exact z.property.1 e (dom_succ dom)

theorem lowerHyp_inj {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex (m + 1) + b.mu.atIndex 0)
    (z z' : Fiber (m + 2) (boundaryHeight b) t)
    (e : restrictH (m + 1) (scaled t (boundaryHeight (dropHyp b tight))) z.val =
      restrictH (m + 1) (scaled t (boundaryHeight (dropHyp b tight))) z'.val) : z = z' := by
  apply Subtype.ext
  funext p
  obtain ⟨i, j⟩ := p
  by_cases hi : Interior (m + 2) (i, j)
  · have h1 : 0 < i := hi.1
    have h2 : 0 < j := hi.2.1
    have h3 : i + j < ((m + 2 : Nat) : Int) := hi.2.2
    have q : Inside (m + 1) (i, j) := by
      refine ⟨?_, ?_, ?_⟩
      · show 0 ≤ i
        omega
      · show 0 ≤ j
        omega
      · show i + j ≤ ((m + 1 : Nat) : Int)
        omega
    have a1 := lowerHyp_inside tight z _ q
    have a2 := lowerHyp_inside tight z' _ q
    have ee := congrFun e (i, j)
    omega
  · rw [z.property.2 _ hi, z'.property.2 _ hi]

theorem liftHyp_inside {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex (m + 1) + b.mu.atIndex 0)
    (y : Fiber (m + 1) (boundaryHeight (dropHyp b tight)) t) (p : Pt) (hp : Inside (m + 1) p) :
    liftHypH b t y.val p = y.val p := by
  obtain ⟨p1, p2⟩ := p
  have i1 : 0 ≤ p1 := hp.1
  have i2 : 0 ≤ p2 := hp.2.1
  have i3 : p1 + p2 ≤ ((m + 1 : Nat) : Int) := hp.2.2
  obtain ⟨a, rfl⟩ : ∃ a : Nat, p1 = (a : Int) := ⟨p1.toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : Nat, p2 = (c : Int) := ⟨p2.toNat, by omega⟩
  unfold liftHypH restrictH
  by_cases hi : Interior (m + 2) ((a : Int), (c : Int))
  · rw [if_pos hi]
  · rw [if_neg hi]
    have hi' : ¬ (0 < a ∧ 0 < c ∧ a + c < m + 2) := fun h => hi (interior_nat.mpr h)
    show (t : Int) * boundaryHeight b ((a : Int), (c : Int)) = ptv y.val a c
    by_cases hc : c = 0
    · subst hc
      rw [bh_row0', row0_pv y a]
      have l : HiveLocal.Primitive.total a (dropHyp b tight).lambda.atIndex =
          HiveLocal.Primitive.total a b.lambda.atIndex :=
        total_dropLastPart b.lambda a (by omega)
      rw [l]
    · have ha : a = 0 := by omega
      subst ha
      rw [bh_left', left_pv y c]
      have v : HiveLocal.Primitive.total c (dropHyp b tight).nu.atIndex =
          HiveLocal.Primitive.total c b.nu.atIndex :=
        total_dropLastPart b.nu c (by omega)
      rw [v]

/-- **A rank-`(n-1)` hive of `t·b̂`, put back on the forced line, is a rank-`n` hive of `t·b`.** -/
theorem liftHyp_feasible {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex (m + 1) + b.mu.atIndex 0)
    (y : Fiber (m + 1) (boundaryHeight (dropHyp b tight)) t) :
    Feasible (m + 2) (liftHypH b t y.val) := by
  have ins := liftHyp_inside tight y
  have inP : ∀ a c : Nat, a + c ≤ m + 1 → ptv (liftHypH b t y.val) a c = ptv y.val a c :=
    fun a c h => ins _ (inside_nat h)
  have outP : ∀ a c : Nat, a + c = m + 2 → ptv (liftHypH b t y.val) a c =
        (t : Int) * HiveLocal.Primitive.total (m + 2) b.lambda.atIndex +
          (t : Int) * HiveLocal.Primitive.total c b.mu.atIndex := by
    intro a c h
    show liftHypH b t y.val ((a : Int), (c : Int)) = _
    rw [liftHyp_rim b t y.val _ (fun hi => by have := interior_nat.mp hi; omega)]
    show (t : Int) * boundaryHeight b ((a : Int), (c : Int)) = _
    rw [bh_hyp_outer b a c h, Int.mul_add]
  have inner := inner_hyp tight y
  intro e dom
  obtain ⟨⟨i, j⟩, ax⟩ := e
  have d := dom
  cases ax with
  | east =>
    simp only [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at d
    by_cases hs : i + j ≤ (m : Int)
    · have dom' : DomainRhombus (Inside (m + 1)) ⟨(i, j), Axis.east⟩ := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [Inside, Segment.src, Segment.dst, Segment.tips, neighbor] <;> omega
      rw [rh_eq_on ins _ dom']
      exact y.property.1 _ dom'
    · obtain ⟨a, rfl⟩ : ∃ a : Nat, i = (a : Int) := ⟨i.toNat, by omega⟩
      obtain ⟨c, rfl⟩ : ∃ c : Nat, j = (c : Int) + 1 := ⟨(j - 1).toNat, by omega⟩
      have hac : a + c = m := by omega
      show 0 ≤ liftHypH b t y.val ((a : Int), (c : Int) + 1) +
          liftHypH b t y.val ((a : Int) + 1, (c : Int) + 1) -
          liftHypH b t y.val ((a : Int), (c : Int) + 1 + 1) -
          liftHypH b t y.val ((a : Int) + 1, (c : Int) + 1 - 1)
      have c1 : liftHypH b t y.val ((a : Int), (c : Int) + 1) =
          ptv (liftHypH b t y.val) a (c + 1) :=
        val_congr _ rfl (by omega)
      have c2 : liftHypH b t y.val ((a : Int) + 1, (c : Int) + 1) =
          ptv (liftHypH b t y.val) (a + 1) (c + 1) :=
        val_congr _ (by omega) (by omega)
      have c3 : liftHypH b t y.val ((a : Int), (c : Int) + 1 + 1) =
          ptv (liftHypH b t y.val) a (c + 2) :=
        val_congr _ rfl (by omega)
      have c4 : liftHypH b t y.val ((a : Int) + 1, (c : Int) + 1 - 1) =
          ptv (liftHypH b t y.val) (a + 1) c :=
        val_congr _ (by omega) (by omega)
      have v1 := inP a (c + 1) (by omega)
      have v2 := outP (a + 1) (c + 1) (by omega)
      have v3 := outP a (c + 2) (by omega)
      have v4 := inP (a + 1) c (by omega)
      have w1 : ptv y.val a (c + 1) + (t : Int) * b.mu.atIndex 0 =
          (t : Int) * HiveLocal.Primitive.total (m + 1) b.lambda.atIndex +
            (t : Int) * HiveLocal.Primitive.total (c + 2) b.mu.atIndex := inner a (c + 1) (by omega)
      have w4 := inner (a + 1) c (by omega)
      omega
  | north =>
    simp only [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at d
    by_cases hs : i + j ≤ (m : Int)
    · have dom' : DomainRhombus (Inside (m + 1)) ⟨(i, j), Axis.north⟩ := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [Inside, Segment.src, Segment.dst, Segment.tips, neighbor] <;> omega
      rw [rh_eq_on ins _ dom']
      exact y.property.1 _ dom'
    · obtain ⟨a, rfl⟩ : ∃ a : Nat, i = (a : Int) + 1 := ⟨(i - 1).toNat, by omega⟩
      obtain ⟨c, rfl⟩ : ∃ c : Nat, j = (c : Int) := ⟨j.toNat, by omega⟩
      have hac : a + c = m := by omega
      show 0 ≤ liftHypH b t y.val ((a : Int) + 1, (c : Int)) +
          liftHypH b t y.val ((a : Int) + 1, (c : Int) + 1) -
          liftHypH b t y.val ((a : Int) + 1 - 1, (c : Int) + 1) -
          liftHypH b t y.val ((a : Int) + 1 + 1, (c : Int))
      have c1 : liftHypH b t y.val ((a : Int) + 1, (c : Int)) =
          ptv (liftHypH b t y.val) (a + 1) c :=
        val_congr _ (by omega) rfl
      have c2 : liftHypH b t y.val ((a : Int) + 1, (c : Int) + 1) =
          ptv (liftHypH b t y.val) (a + 1) (c + 1) :=
        val_congr _ (by omega) (by omega)
      have c3 : liftHypH b t y.val ((a : Int) + 1 - 1, (c : Int) + 1) =
          ptv (liftHypH b t y.val) a (c + 1) :=
        val_congr _ (by omega) (by omega)
      have c4 : liftHypH b t y.val ((a : Int) + 1 + 1, (c : Int)) =
          ptv (liftHypH b t y.val) (a + 2) c :=
        val_congr _ (by omega) rfl
      have v1 := inP (a + 1) c (by omega)
      have v2 := outP (a + 1) (c + 1) (by omega)
      have v3 := inP a (c + 1) (by omega)
      have v4 := outP (a + 2) c (by omega)
      have w1 := inner (a + 1) c (by omega)
      have w3 : ptv y.val a (c + 1) + (t : Int) * b.mu.atIndex 0 =
          (t : Int) * HiveLocal.Primitive.total (m + 1) b.lambda.atIndex +
            (t : Int) * HiveLocal.Primitive.total (c + 2) b.mu.atIndex := inner a (c + 1) (by omega)
      have m1 : HiveLocal.Primitive.total (c + 1) b.mu.atIndex =
          HiveLocal.Primitive.total c b.mu.atIndex + b.mu.atIndex c := rfl
      have m2 : HiveLocal.Primitive.total (c + 2) b.mu.atIndex =
          HiveLocal.Primitive.total (c + 1) b.mu.atIndex + b.mu.atIndex (c + 1) := rfl
      have s1 := tmul_add t m1
      have s2 := tmul_add t m2
      have dec := tmul_le t (atIndex_succ_le b.mu c)
      omega
  | diag =>
    simp only [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at d
    by_cases hs : i + j + 1 ≤ (m : Int)
    · have dom' : DomainRhombus (Inside (m + 1)) ⟨(i, j), Axis.diag⟩ := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [Inside, Segment.src, Segment.dst, Segment.tips, neighbor] <;> omega
      rw [rh_eq_on ins _ dom']
      exact y.property.1 _ dom'
    · obtain ⟨a, rfl⟩ : ∃ a : Nat, i = (a : Int) := ⟨i.toNat, by omega⟩
      obtain ⟨c, rfl⟩ : ∃ c : Nat, j = (c : Int) := ⟨j.toNat, by omega⟩
      have hac : a + c = m := by omega
      show 0 ≤ liftHypH b t y.val ((a : Int) + 1, (c : Int)) +
          liftHypH b t y.val ((a : Int), (c : Int) + 1) -
          liftHypH b t y.val ((a : Int), (c : Int)) -
          liftHypH b t y.val ((a : Int) + 1, (c : Int) + 1)
      have c1 : liftHypH b t y.val ((a : Int) + 1, (c : Int)) =
          ptv (liftHypH b t y.val) (a + 1) c :=
        val_congr _ (by omega) rfl
      have c2 : liftHypH b t y.val ((a : Int), (c : Int) + 1) =
          ptv (liftHypH b t y.val) a (c + 1) :=
        val_congr _ rfl (by omega)
      have c3 : liftHypH b t y.val ((a : Int), (c : Int)) = ptv (liftHypH b t y.val) a c := rfl
      have c4 : liftHypH b t y.val ((a : Int) + 1, (c : Int) + 1) =
          ptv (liftHypH b t y.val) (a + 1) (c + 1) :=
        val_congr _ (by omega) (by omega)
      have v1 := inP (a + 1) c (by omega)
      have v2 := inP a (c + 1) (by omega)
      have v3 := inP a c (by omega)
      have v4 := outP (a + 1) (c + 1) (by omega)
      have w1 := inner (a + 1) c (by omega)
      have lo := northDiff_lo y a c hac
      have e0 : northDiff y.val 0 m = ptv y.val 0 (m + 1) - ptv y.val 0 m := rfl
      have ea : northDiff y.val a c = ptv y.val a (c + 1) - ptv y.val a c := rfl
      have l1 := left_pv y (m + 1)
      have l0 := left_pv y m
      have tn : HiveLocal.Primitive.total (m + 1) (dropHyp b tight).nu.atIndex =
          HiveLocal.Primitive.total m (dropHyp b tight).nu.atIndex +
            (dropHyp b tight).nu.atIndex m := rfl
      have sn := tmul_add t tn
      have nm : (dropHyp b tight).nu.atIndex m = b.nu.atIndex m :=
        dropLastPart_atIndex b.nu m (by omega)
      have dn := tmul_le t (atIndex_succ_le b.nu m)
      have tl : HiveLocal.Primitive.total (m + 2) b.lambda.atIndex =
          HiveLocal.Primitive.total (m + 1) b.lambda.atIndex + b.lambda.atIndex (m + 1) := rfl
      have sl := tmul_add t tl
      have st := tmul_add t tight
      rw [nm] at sn
      omega

theorem liftHyp_inj {m : Nat} {b : PartitionBoundary (m + 2)} {t : Nat}
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex (m + 1) + b.mu.atIndex 0)
    (y y' : Fiber (m + 1) (boundaryHeight (dropHyp b tight)) t)
    (e : liftHypH b t y.val = liftHypH b t y'.val) : y = y' := by
  apply Subtype.ext
  funext p
  by_cases hi : Interior (m + 1) p
  · have hin : Inside (m + 1) p := ⟨Int.le_of_lt hi.1, Int.le_of_lt hi.2.1, Int.le_of_lt hi.2.2⟩
    have a1 := liftHyp_inside tight y p hin
    have a2 := liftHyp_inside tight y' p hin
    have ee := congrFun e p
    omega
  · rw [y.property.2 p hi, y'.property.2 p hi]

/-! ## 5. Equal stretching functions, and the reduced class -/

/-- **Forced line along the `μ` side**: if `ν_n = λ_n + μ₁`, then `f_b(t) = f_{b̂}(t)` for every
    `t`, with `b̂ = (λ₁…λ_{n-1}, μ₂…μ_n, ν₁…ν_{n-1})` of rank one less. -/
theorem stretch_dropHyp {m : Nat} (b : PartitionBoundary (m + 2))
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex (m + 1) + b.mu.atIndex 0) (t : Nat) :
    signedStretch b t = signedStretch (dropHyp b tight) t := by
  apply Nat.le_antisymm
  · exact stretch_le_of_inj b (dropHyp b tight) t
      (fun z => ⟨restrictH (m + 1) (scaled t (boundaryHeight (dropHyp b tight))) z.val,
        lowerHyp_feasible tight z, fun p hp => restrictH_rim _ _ _ p hp⟩)
      (fun z z' h => lowerHyp_inj tight z z' (congrArg Subtype.val h))
  · exact stretch_le_of_inj (dropHyp b tight) b t
      (fun y => ⟨liftHypH b t y.val, liftHyp_feasible tight y,
        fun p hp => liftHyp_rim b t y.val p hp⟩)
      (fun y y' h => liftHyp_inj tight y y' (congrArg Subtype.val h))

theorem weight_dropHyp {m : Nat} (b : PartitionBoundary (m + 2))
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex (m + 1) + b.mu.atIndex 0) :
    (weight (dropHyp b tight) : Int) + b.nu.atIndex (m + 1) = (weight b : Int) := by
  have w := weight_cast b (by omega)
  have w' := weight_cast (dropHyp b tight) (by omega)
  have v : HiveLocal.Primitive.total (m + 1) (dropHyp b tight).nu.atIndex =
      HiveLocal.Primitive.total (m + 1) b.nu.atIndex :=
    total_dropLastPart b.nu (m + 1) (Nat.le_refl _)
  have v' : HiveLocal.Primitive.total (m + 2) b.nu.atIndex =
      HiveLocal.Primitive.total (m + 1) b.nu.atIndex + b.nu.atIndex (m + 1) := rfl
  omega

/-- A tight `ν_n = λ_n + μ₁` with `ν_n ≥ 1` makes `b` lighter. -/
theorem lighter_of_hypTight {m : Nat} (b : PartitionBoundary (m + 2))
    (tight : b.nu.atIndex (m + 1) = b.lambda.atIndex (m + 1) + b.mu.atIndex 0)
    (pos : 0 < b.nu.atIndex (m + 1)) : Lighter b :=
  ⟨m + 1, dropHyp b tight, fun t => (stretch_dropHyp b tight t).symm, by
    have := weight_dropHyp b tight
    omega⟩

/-- **Reduced boundaries with `ν_n ≥ 1` have `ν_n < λ_n + μ₁`.** -/
theorem rowReduced_hyp {n : Nat} {b : PartitionBoundary n} (red : RowReduced b)
    (pos : 0 < b.nu.atIndex (n - 1)) :
    b.nu.atIndex (n - 1) < b.lambda.atIndex (n - 1) + b.mu.atIndex 0 := by
  have two := rowReduced_rank red
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have one : 1 ≤ signedStretch b 1 := by have := red.1.1; omega
  obtain ⟨z⟩ := fiber_of_pos one
  have horn := horn_hyp b z
  have hm : m + 2 - 1 = m + 1 := by omega
  rw [hm] at pos ⊢
  by_cases tight : b.nu.atIndex (m + 1) = b.lambda.atIndex (m + 1) + b.mu.atIndex 0
  · exact absurd (lighter_of_hypTight b tight pos) red.2
  · omega

/-- **Minimal counterexamples, all six boundary-strip inequalities strict.** As
    `minimal_counterexample_explicit`, and moreover `ν_n < μ₁`: rank `n = ℓ(ν) ≥ 3`,
    `λ_n = μ_n = 0 < ν_n < min(λ₁, μ₁)`, `max(λ₁, μ₁) < ν₁ < λ₁ + μ₁`. -/
theorem minimal_counterexample_strict (fail : ¬ EffLean.KTT33) :
    ∃ c, 2 ≤ c ∧ (∀ c', 1 ≤ c' → c' < c → Bounded c') ∧ ¬ Bounded c ∧
      ∀ d, ∃ (n : Nat) (b : PartitionBoundary n), RowReduced b ∧ signedStretch b 1 = c ∧
        ¬ LeanCycles.GrowthDegree (signedStretch b) d ∧
        (∀ N, (∀ r, N ≤ r → b.nu.atIndex r = 0) → d < Poly.tri (N - 1)) ∧
        3 ≤ n ∧ b.lambda.atIndex (n - 1) = 0 ∧ b.mu.atIndex (n - 1) = 0 ∧
        0 < b.nu.atIndex (n - 1) ∧ b.nu.atIndex (n - 1) < b.lambda.atIndex 0 ∧
        b.nu.atIndex (n - 1) < b.mu.atIndex 0 ∧
        b.lambda.atIndex 0 < b.nu.atIndex 0 ∧ b.mu.atIndex 0 < b.nu.atIndex 0 ∧
        b.nu.atIndex 0 < b.lambda.atIndex 0 + b.mu.atIndex 0 := by
  obtain ⟨c, two, below, nb, each⟩ := minimal_counterexample_explicit fail
  refine ⟨c, two, below, nb, fun d => ?_⟩
  obtain ⟨n, b, red, e, ng, long, three, zl, zm, pos, nl, lo, lo2, hi⟩ := each d
  have h2 := rowReduced_hyp red pos
  exact ⟨n, b, red, e, ng, long, three, zl, zm, pos, nl, by omega, lo, lo2, hi⟩

/-- **KTT 3.3 and the effective bounds from the strict class.** It suffices to bound, by
    `O(t^{Dq(c)})`, the stretching functions of the `RowReduced` boundaries with `ν` too long
    for the parts bound, rank `n = ℓ(ν) ≥ 3`, `λ_n = μ_n = 0 < ν_n < min(λ₁, μ₁)` and
    `max(λ₁, μ₁) < ν₁ < λ₁ + μ₁`. -/
theorem ktt33_strict
    (irr : ∀ (n : Nat) (b : PartitionBoundary n), LongRowReduced EffLean.Dq b → 3 ≤ n →
      b.lambda.atIndex (n - 1) = 0 → b.mu.atIndex (n - 1) = 0 → 0 < b.nu.atIndex (n - 1) →
      b.nu.atIndex (n - 1) < b.lambda.atIndex 0 → b.nu.atIndex (n - 1) < b.mu.atIndex 0 →
      b.lambda.atIndex 0 < b.nu.atIndex 0 → b.mu.atIndex 0 < b.nu.atIndex 0 →
      b.nu.atIndex 0 < b.lambda.atIndex 0 + b.mu.atIndex 0 →
      LeanCycles.GrowthDegree (signedStretch b) (EffLean.Dq (signedStretch b 1))) :
    EffLean.KTT33 ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      LeanCycles.GrowthDegree (signedStretch b) (EffLean.Dq (signedStretch b 1))) :=
  ktt33_explicit fun n b long three zl zm pos nl lo lo2 hi =>
    irr n b long three zl zm pos nl (by have := rowReduced_hyp long.1 pos; omega) lo lo2 hi

end Realize
