import RealizeCol

/-!
# Realize · reducible supports: zero last parts

If `λ_n = μ_n = ν_n = 0`, the integral hives of `t·b` in rank `n` and those of `t·b̄` in rank
`n - 1` (`b̄` deletes the three zero last parts) are **the same height functions**:

* `forced_diag`: the line of points `(a, n-1-a)` next to the `μ` side is forced. The east
  differences `D(a) = h(a+1, n-1-a) - h(a, n-1-a)` are non-increasing in `a` (one north rhombus
  each), with `D(0) = t(ν_n - μ_n) = 0` and `D(n-1) = t λ_n = 0` on the rim.
* `lift_feasible`: conversely a rank-`(n-1)` hive satisfies every rhombus inequality of rank `n`.
  Rhombi on the two outer lines only see the rim, where the height is `t(|λ| + μ_1 + … + μ_c)`
  (`μ` decreasing). A rhombus with its acute tip on the line `n-2` needs `h(a,c) ≤ h(a+1,c)` on
  the last line of rank `n-1`: that east difference is non-decreasing from `t λ_{n-1} ≥ 0`.

Hence `f_b = f_{b̄}` and `|ν|` is unchanged (`stretch_same`, `weight_same`). A proper dilation or a
hive decomposition of `b̄` extends by zero parts to one of `b` (`dilation_extends`,
`decomposable_extends`), so `RowReduced b → RowReduced b̄` (`rowReduced_drop`). Consequently the
minimal counterexample can be taken of rank exactly `ℓ(ν)` (`minimal_counterexample_rank`).
-/

namespace Realize

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays PolynomialGrowth

/-! ## 1. The same parts in two consecutive ranks -/

/-- `b` (rank `N + 1`) is `b'` (rank `N`) with zero last parts. -/
def SameParts {N : Nat} (b : PartitionBoundary (N + 1)) (b' : PartitionBoundary N) : Prop :=
  (∀ k, b.lambda.atIndex k = b'.lambda.atIndex k) ∧ (∀ k, b.mu.atIndex k = b'.mu.atIndex k) ∧
    (∀ k, b.nu.atIndex k = b'.nu.atIndex k)

theorem atIndex_top {n : Nat} (p : HiveFlowTransport.Partition n) (k : Nat) (hk : n ≤ k) :
    p.atIndex k = 0 := by
  unfold HiveFlowTransport.Partition.atIndex
  split
  · omega
  · rfl

theorem total_same {f g : Nat → Int} (h : ∀ k, f k = g k) (m : Nat) :
    HiveLocal.Primitive.total m f = HiveLocal.Primitive.total m g :=
  HiveLocal.Primitive.total_congr m f g (fun j _ => h j)

theorem last_zero {N : Nat} {p : HiveFlowTransport.Partition (N + 1)}
    {q : HiveFlowTransport.Partition N} (h : ∀ k, p.atIndex k = q.atIndex k) :
    p.atIndex N = 0 := by
  rw [h N]
  exact atIndex_top q N (Nat.le_refl N)

theorem size_same {N : Nat} {p : HiveFlowTransport.Partition (N + 1)}
    {q : HiveFlowTransport.Partition N} (h : ∀ k, p.atIndex k = q.atIndex k) :
    p.size = q.size := by
  have z := last_zero h
  have e : HiveLocal.Primitive.total (N + 1) p.atIndex =
      HiveLocal.Primitive.total N p.atIndex + p.atIndex N := rfl
  have t := total_same h N
  show HiveLocal.Primitive.total (N + 1) p.atIndex = HiveLocal.Primitive.total N q.atIndex
  omega

theorem sameParts_zero {N : Nat} {b : PartitionBoundary (N + 1)} {b' : PartitionBoundary N}
    (s : SameParts b b') :
    b.lambda.atIndex N = 0 ∧ b.mu.atIndex N = 0 ∧ b.nu.atIndex N = 0 :=
  ⟨last_zero s.1, last_zero s.2.1, last_zero s.2.2⟩

/-- The rims agree everywhere. -/
theorem bh_same {N : Nat} {b : PartitionBoundary (N + 1)} {b' : PartitionBoundary N}
    (s : SameParts b b') (p : Pt) : boundaryHeight b p = boundaryHeight b' p := by
  have hl := total_same s.1 p.1.toNat
  have hm := total_same s.2.1 p.2.toNat
  have hn := total_same s.2.2 p.2.toNat
  have hs := size_same s.1
  show (if p.2 = 0 then HiveLocal.Primitive.total p.1.toNat b.lambda.atIndex
      else if p.1 = 0 then HiveLocal.Primitive.total p.2.toNat b.nu.atIndex
      else b.lambda.size + HiveLocal.Primitive.total p.2.toNat b.mu.atIndex) =
    (if p.2 = 0 then HiveLocal.Primitive.total p.1.toNat b'.lambda.atIndex
      else if p.1 = 0 then HiveLocal.Primitive.total p.2.toNat b'.nu.atIndex
      else b'.lambda.size + HiveLocal.Primitive.total p.2.toNat b'.mu.atIndex)
  rw [hl, hm, hn, hs]

/-- On the two outer lines `K + 1 ≤ a + c ≤ K + 2` the rim of a boundary with zero last parts is
    `|λ| + μ_1 + … + μ_c`. -/
theorem bh_outer {K : Nat} (b : PartitionBoundary (K + 2)) (zl : b.lambda.atIndex (K + 1) = 0)
    (zm : b.mu.atIndex (K + 1) = 0) (zn : b.nu.atIndex (K + 1) = 0) (a c : Nat)
    (h1 : K + 1 ≤ a + c) (h2 : a + c ≤ K + 2) :
    boundaryHeight b ((a : Int), (c : Int)) =
      HiveLocal.Primitive.total (K + 2) b.lambda.atIndex +
        HiveLocal.Primitive.total c b.mu.atIndex := by
  have tl : HiveLocal.Primitive.total (K + 2) b.lambda.atIndex =
      HiveLocal.Primitive.total (K + 1) b.lambda.atIndex + b.lambda.atIndex (K + 1) := rfl
  have tm : HiveLocal.Primitive.total (K + 2) b.mu.atIndex =
      HiveLocal.Primitive.total (K + 1) b.mu.atIndex + b.mu.atIndex (K + 1) := rfl
  have tn : HiveLocal.Primitive.total (K + 2) b.nu.atIndex =
      HiveLocal.Primitive.total (K + 1) b.nu.atIndex + b.nu.atIndex (K + 1) := rfl
  have bal : HiveLocal.Primitive.total (K + 2) b.nu.atIndex =
      HiveLocal.Primitive.total (K + 2) b.lambda.atIndex +
        HiveLocal.Primitive.total (K + 2) b.mu.atIndex := b.balance
  have z0 : HiveLocal.Primitive.total 0 b.mu.atIndex = 0 := rfl
  by_cases hc : c = 0
  · subst hc
    rw [bh_row0']
    rcases (show a = K + 1 ∨ a = K + 2 by omega) with ha | ha <;> subst ha <;> omega
  · by_cases ha : a = 0
    · subst ha
      rw [bh_left']
      rcases (show c = K + 1 ∨ c = K + 2 by omega) with hc' | hc' <;> subst hc' <;> omega
    · exact bh_diag b a c (by omega) (by omega)

/-! ## 2. East differences along a line -/

/-- The east difference `h(a+1, c) - h(a, c)`. -/
def eastDiff (h : Height) (a c : Nat) : Int := ptv h (a + 1) c - ptv h a c

theorem eastDiff_step {R : Nat} {m : Height} {t : Nat} (y : Fiber R m t) (a c : Nat)
    (h : a + c + 2 ≤ R) : eastDiff y.val (a + 1) c ≤ eastDiff y.val a (c + 1) := by
  have s := north_nat y a c h
  show ptv y.val (a + 2) c - ptv y.val (a + 1) c ≤ ptv y.val (a + 1) (c + 1) - ptv y.val a (c + 1)
  omega

/-- On the line `a + c = K` of a rank-`(K+1)` hive, `D(K, 0) ≤ D(a, c)`. -/
theorem eastDiff_lo {K : Nat} {m : Height} {t : Nat} (y : Fiber (K + 1) m t) :
    ∀ c a, a + c = K → eastDiff y.val K 0 ≤ eastDiff y.val a c := by
  intro c
  induction c with
  | zero =>
    intro a h
    have e : a = K := by omega
    have q : eastDiff y.val a 0 = eastDiff y.val K 0 := by rw [e]
    omega
  | succ c ih =>
    intro a h
    exact Int.le_trans (ih (a + 1) (by omega)) (eastDiff_step y a c (by omega))

/-- On the line `a + c = K` of a rank-`(K+1)` hive, `D(a, c) ≤ D(0, K)`. -/
theorem eastDiff_hi {K : Nat} {m : Height} {t : Nat} (y : Fiber (K + 1) m t) :
    ∀ a c, a + c = K → eastDiff y.val a c ≤ eastDiff y.val 0 K := by
  intro a
  induction a with
  | zero =>
    intro c h
    have e : c = K := by omega
    have q : eastDiff y.val 0 c = eastDiff y.val 0 K := by rw [e]
    omega
  | succ a ih =>
    intro c h
    exact Int.le_trans (eastDiff_step y a c (by omega)) (ih (c + 1) (by omega))

/-! ## 3. The forced line next to the `μ` side -/

/-- **The forced line.** With `λ_n = μ_n = ν_n = 0` (rank `n = K + 2`), every integral hive takes
    its rim formula on the line `a + c = n - 1`. -/
theorem forced_diag {K : Nat} {b : PartitionBoundary (K + 2)} {t : Nat}
    (zl : b.lambda.atIndex (K + 1) = 0) (zm : b.mu.atIndex (K + 1) = 0)
    (zn : b.nu.atIndex (K + 1) = 0) (z : Fiber (K + 2) (boundaryHeight b) t) (a c : Nat)
    (hs : a + c = K + 1) :
    ptv z.val a c = (t : Int) * boundaryHeight b ((a : Int), (c : Int)) := by
  have lo := eastDiff_lo z c a hs
  have hi := eastDiff_hi z a c hs
  have e1 : eastDiff z.val (K + 1) 0 = ptv z.val (K + 2) 0 - ptv z.val (K + 1) 0 := rfl
  have e2 : eastDiff z.val 0 (K + 1) = ptv z.val 1 (K + 1) - ptv z.val 0 (K + 1) := rfl
  have ea : eastDiff z.val a c = ptv z.val (a + 1) c - ptv z.val a c := rfl
  have w1 := row0_pv z (K + 2)
  have w0 := row0_pv z (K + 1)
  have tl : HiveLocal.Primitive.total (K + 2) b.lambda.atIndex =
      HiveLocal.Primitive.total (K + 1) b.lambda.atIndex + b.lambda.atIndex (K + 1) := rfl
  have sl := tmul_add t tl
  have zl' : (t : Int) * b.lambda.atIndex (K + 1) = 0 := by rw [zl, Int.mul_zero]
  have d1 := diag_pv z 1 (K + 1) (Nat.le_refl 1) (by omega)
  have l1 := left_pv z (K + 1)
  have tm : HiveLocal.Primitive.total (K + 2) b.mu.atIndex =
      HiveLocal.Primitive.total (K + 1) b.mu.atIndex + b.mu.atIndex (K + 1) := rfl
  have tn : HiveLocal.Primitive.total (K + 2) b.nu.atIndex =
      HiveLocal.Primitive.total (K + 1) b.nu.atIndex + b.nu.atIndex (K + 1) := rfl
  have bal : HiveLocal.Primitive.total (K + 2) b.nu.atIndex =
      HiveLocal.Primitive.total (K + 2) b.lambda.atIndex +
        HiveLocal.Primitive.total (K + 2) b.mu.atIndex := b.balance
  have key : HiveLocal.Primitive.total (K + 1) b.nu.atIndex =
      HiveLocal.Primitive.total (K + 2) b.lambda.atIndex +
        HiveLocal.Primitive.total (K + 1) b.mu.atIndex := by omega
  have sk := tmul_add t key
  rw [Int.mul_add] at d1
  have r := fiber_rim_pv z (a + 1) c (by omega)
  rw [bh_outer b zl zm zn (a + 1) c (by omega) (by omega)] at r
  rw [bh_outer b zl zm zn a c (by omega) (by omega)]
  omega

/-! ## 4. The two maps of hives: both are the identity on heights -/

theorem inside_succ {N : Nat} {p : Pt} (h : Inside N p) : Inside (N + 1) p :=
  ⟨h.1, h.2.1, by
    have := h.2.2
    show p.1 + p.2 ≤ ((N + 1 : Nat) : Int)
    omega⟩

theorem dom_succ {N : Nat} {e : Segment} (d : DomainRhombus (Inside N) e) :
    DomainRhombus (Inside (N + 1)) e :=
  ⟨inside_succ d.1, inside_succ d.2.1, inside_succ d.2.2.1, inside_succ d.2.2.2⟩

theorem not_interior_succ {N : Nat} {p : Pt} (h : ¬ Interior (N + 1) p) : ¬ Interior N p :=
  fun hi => h ⟨hi.1, hi.2.1, by
    have := hi.2.2
    show p.1 + p.2 < ((N + 1 : Nat) : Int)
    omega⟩

theorem drop_feasible {K : Nat} {m : Height} {t : Nat} (z : Fiber (K + 2) m t) :
    Feasible (K + 1) z.val := fun e dom => z.property.1 e (dom_succ dom)

theorem drop_rim {K : Nat} {b : PartitionBoundary (K + 2)} {b' : PartitionBoundary (K + 1)}
    (s : SameParts b b') {t : Nat} (z : Fiber (K + 2) (boundaryHeight b) t) (p : Pt)
    (hp : ¬ Interior (K + 1) p) : z.val p = scaled t (boundaryHeight b') p := by
  obtain ⟨zl, zm, zn⟩ := sameParts_zero s
  show z.val p = (t : Int) * boundaryHeight b' p
  rw [← bh_same s p]
  by_cases hi : Interior (K + 2) p
  · obtain ⟨i, j⟩ := p
    have h1 : 0 < i := hi.1
    have h2 : 0 < j := hi.2.1
    have h3 : i + j < ((K + 2 : Nat) : Int) := hi.2.2
    have h4 : ¬ (0 < i ∧ 0 < j ∧ i + j < ((K + 1 : Nat) : Int)) := hp
    obtain ⟨a, rfl⟩ : ∃ a : Nat, i = (a : Int) := ⟨i.toNat, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c : Nat, j = (c : Int) := ⟨j.toNat, by omega⟩
    exact forced_diag zl zm zn z a c (by omega)
  · exact z.property.2 p hi

theorem outer_pv {K : Nat} {b : PartitionBoundary (K + 2)} {b' : PartitionBoundary (K + 1)}
    (s : SameParts b b') {t : Nat} (y : Fiber (K + 1) (boundaryHeight b') t) (a c : Nat)
    (h1 : K + 1 ≤ a + c) (h2 : a + c ≤ K + 2) :
    ptv y.val a c = (t : Int) * (HiveLocal.Primitive.total (K + 2) b.lambda.atIndex +
      HiveLocal.Primitive.total c b.mu.atIndex) := by
  obtain ⟨zl, zm, zn⟩ := sameParts_zero s
  rw [fiber_rim_pv y a c (by omega), ← bh_same s, bh_outer b zl zm zn a c h1 h2]

theorem lift_rim {K : Nat} {b : PartitionBoundary (K + 2)} {b' : PartitionBoundary (K + 1)}
    (s : SameParts b b') {t : Nat} (y : Fiber (K + 1) (boundaryHeight b') t) (p : Pt)
    (hp : ¬ Interior (K + 2) p) : y.val p = scaled t (boundaryHeight b) p := by
  show y.val p = (t : Int) * boundaryHeight b p
  rw [bh_same s p]
  exact y.property.2 p (not_interior_succ hp)

/-- **A rank-`(n-1)` hive is a rank-`n` hive** when `λ_n = μ_n = ν_n = 0`. -/
theorem lift_feasible {K : Nat} {b : PartitionBoundary (K + 2)} {b' : PartitionBoundary (K + 1)}
    (s : SameParts b b') {t : Nat} (y : Fiber (K + 1) (boundaryHeight b') t) :
    Feasible (K + 2) y.val := by
  have out := outer_pv s y
  intro e dom
  obtain ⟨⟨i, j⟩, ax⟩ := e
  have d := dom
  cases ax with
  | east =>
    simp only [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at d
    by_cases hs : i + j ≤ (K : Int)
    · exact y.property.1 _ (by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [Inside, Segment.src, Segment.dst, Segment.tips, neighbor] <;> omega)
    · obtain ⟨a, rfl⟩ : ∃ a : Nat, i = (a : Int) := ⟨i.toNat, by omega⟩
      obtain ⟨c, rfl⟩ : ∃ c : Nat, j = (c : Int) + 1 := ⟨(j - 1).toNat, by omega⟩
      have hac : a + c = K := by omega
      show 0 ≤ y.val ((a : Int), (c : Int) + 1) + y.val ((a : Int) + 1, (c : Int) + 1) -
        y.val ((a : Int), (c : Int) + 1 + 1) - y.val ((a : Int) + 1, (c : Int) + 1 - 1)
      have v1 := out a (c + 1) (by omega) (by omega)
      have v2 := out (a + 1) (c + 1) (by omega) (by omega)
      have v3 := out a (c + 2) (by omega) (by omega)
      have v4 := out (a + 1) c (by omega) (by omega)
      have c1 : y.val ((a : Int), (c : Int) + 1) = ptv y.val a (c + 1) :=
        val_congr _ rfl (by omega)
      have c2 : y.val ((a : Int) + 1, (c : Int) + 1) = ptv y.val (a + 1) (c + 1) :=
        val_congr _ (by omega) (by omega)
      have c3 : y.val ((a : Int), (c : Int) + 1 + 1) = ptv y.val a (c + 2) :=
        val_congr _ rfl (by omega)
      have c4 : y.val ((a : Int) + 1, (c : Int) + 1 - 1) = ptv y.val (a + 1) c :=
        val_congr _ (by omega) (by omega)
      have m1 : HiveLocal.Primitive.total (c + 1) b.mu.atIndex =
          HiveLocal.Primitive.total c b.mu.atIndex + b.mu.atIndex c := rfl
      have m2 : HiveLocal.Primitive.total (c + 2) b.mu.atIndex =
          HiveLocal.Primitive.total (c + 1) b.mu.atIndex + b.mu.atIndex (c + 1) := rfl
      have s1 := tmul_add t (show HiveLocal.Primitive.total (K + 2) b.lambda.atIndex +
          HiveLocal.Primitive.total (c + 1) b.mu.atIndex =
          (HiveLocal.Primitive.total (K + 2) b.lambda.atIndex +
            HiveLocal.Primitive.total c b.mu.atIndex) + b.mu.atIndex c by omega)
      have s2 := tmul_add t (show HiveLocal.Primitive.total (K + 2) b.lambda.atIndex +
          HiveLocal.Primitive.total (c + 2) b.mu.atIndex =
          (HiveLocal.Primitive.total (K + 2) b.lambda.atIndex +
            HiveLocal.Primitive.total (c + 1) b.mu.atIndex) + b.mu.atIndex (c + 1) by omega)
      have dec := tmul_le t (atIndex_succ_le b.mu c)
      omega
  | north =>
    simp only [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at d
    by_cases hs : i + j ≤ (K : Int)
    · exact y.property.1 _ (by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [Inside, Segment.src, Segment.dst, Segment.tips, neighbor] <;> omega)
    · obtain ⟨a, rfl⟩ : ∃ a : Nat, i = (a : Int) + 1 := ⟨(i - 1).toNat, by omega⟩
      obtain ⟨c, rfl⟩ : ∃ c : Nat, j = (c : Int) := ⟨j.toNat, by omega⟩
      have hac : a + c = K := by omega
      show 0 ≤ y.val ((a : Int) + 1, (c : Int)) + y.val ((a : Int) + 1, (c : Int) + 1) -
        y.val ((a : Int) + 1 - 1, (c : Int) + 1) - y.val ((a : Int) + 1 + 1, (c : Int))
      have v1 := out (a + 1) c (by omega) (by omega)
      have v2 := out (a + 1) (c + 1) (by omega) (by omega)
      have v3 := out a (c + 1) (by omega) (by omega)
      have v4 := out (a + 2) c (by omega) (by omega)
      have c1 : y.val ((a : Int) + 1, (c : Int)) = ptv y.val (a + 1) c :=
        val_congr _ (by omega) rfl
      have c2 : y.val ((a : Int) + 1, (c : Int) + 1) = ptv y.val (a + 1) (c + 1) :=
        val_congr _ (by omega) (by omega)
      have c3 : y.val ((a : Int) + 1 - 1, (c : Int) + 1) = ptv y.val a (c + 1) :=
        val_congr _ (by omega) (by omega)
      have c4 : y.val ((a : Int) + 1 + 1, (c : Int)) = ptv y.val (a + 2) c :=
        val_congr _ (by omega) rfl
      omega
  | diag =>
    simp only [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at d
    by_cases hs : i + j + 1 ≤ (K : Int)
    · exact y.property.1 _ (by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [Inside, Segment.src, Segment.dst, Segment.tips, neighbor] <;> omega)
    · obtain ⟨a, rfl⟩ : ∃ a : Nat, i = (a : Int) := ⟨i.toNat, by omega⟩
      obtain ⟨c, rfl⟩ : ∃ c : Nat, j = (c : Int) := ⟨j.toNat, by omega⟩
      have hac : a + c = K := by omega
      show 0 ≤ y.val ((a : Int) + 1, (c : Int)) + y.val ((a : Int), (c : Int) + 1) -
        y.val ((a : Int), (c : Int)) - y.val ((a : Int) + 1, (c : Int) + 1)
      have v1 := out (a + 1) c (by omega) (by omega)
      have v2 := out a (c + 1) (by omega) (by omega)
      have v4 := out (a + 1) (c + 1) (by omega) (by omega)
      have c1 : y.val ((a : Int) + 1, (c : Int)) = ptv y.val (a + 1) c :=
        val_congr _ (by omega) rfl
      have c2 : y.val ((a : Int), (c : Int) + 1) = ptv y.val a (c + 1) :=
        val_congr _ rfl (by omega)
      have c3 : y.val ((a : Int), (c : Int)) = ptv y.val a c := rfl
      have c4 : y.val ((a : Int) + 1, (c : Int) + 1) = ptv y.val (a + 1) (c + 1) :=
        val_congr _ (by omega) (by omega)
      have lo := eastDiff_lo y c a hac
      have e0 : eastDiff y.val K 0 = ptv y.val (K + 1) 0 - ptv y.val K 0 := rfl
      have ea : eastDiff y.val a c = ptv y.val (a + 1) c - ptv y.val a c := rfl
      have w1 := row0_pv y (K + 1)
      have w0 := row0_pv y K
      have tl : HiveLocal.Primitive.total (K + 1) b'.lambda.atIndex =
          HiveLocal.Primitive.total K b'.lambda.atIndex + b'.lambda.atIndex K := rfl
      have sl := tmul_add t tl
      have nn := tmul_le t (atIndex_nonneg b'.lambda K)
      rw [Int.mul_zero] at nn
      omega

/-! ## 5. Equal stretching functions and weights -/

/-- **Reducible support.** If `b` is `b'` with zero last parts, then `f_b = f_{b'}`. -/
theorem stretch_same {K : Nat} {b : PartitionBoundary (K + 2)} {b' : PartitionBoundary (K + 1)}
    (s : SameParts b b') (t : Nat) : signedStretch b t = signedStretch b' t := by
  apply Nat.le_antisymm
  · exact stretch_le_of_inj b b' t
      (fun z => ⟨z.val, drop_feasible z, fun p hp => drop_rim s z p hp⟩)
      (fun z z' h => Subtype.ext (by have q := congrArg Subtype.val h; exact q))
  · exact stretch_le_of_inj b' b t
      (fun y => ⟨y.val, lift_feasible s y, fun p hp => lift_rim s y p hp⟩)
      (fun y y' h => Subtype.ext (by have q := congrArg Subtype.val h; exact q))

theorem weight_same {K : Nat} {b : PartitionBoundary (K + 2)} {b' : PartitionBoundary (K + 1)}
    (s : SameParts b b') : weight b = weight b' := by
  have w := weight_cast b (by omega)
  have w' := weight_cast b' (by omega)
  have tn : HiveLocal.Primitive.total (K + 2) b.nu.atIndex =
      HiveLocal.Primitive.total (K + 1) b.nu.atIndex + b.nu.atIndex (K + 1) := rfl
  have e := total_same s.2.2 (K + 1)
  have z := (sameParts_zero s).2.2
  omega

/-! ## 6. Deleting and appending zero last parts -/

/-- Delete the last parts of `λ`, `μ`, `ν` (all zero). -/
def dropLast {K : Nat} (b : PartitionBoundary (K + 2)) (zl : b.lambda.atIndex (K + 1) = 0)
    (zm : b.mu.atIndex (K + 1) = 0) (zn : b.nu.atIndex (K + 1) = 0) :
    PartitionBoundary (K + 1) where
  lambda := dropLastPart b.lambda
  mu := dropLastPart b.mu
  nu := dropLastPart b.nu
  balance := by
    have bal := b.balance
    have l := total_dropLastPart b.lambda (K + 1) (Nat.le_refl _)
    have u := total_dropLastPart b.mu (K + 1) (Nat.le_refl _)
    have v := total_dropLastPart b.nu (K + 1) (Nat.le_refl _)
    have tl : HiveLocal.Primitive.total (K + 2) b.lambda.atIndex =
        HiveLocal.Primitive.total (K + 1) b.lambda.atIndex + b.lambda.atIndex (K + 1) := rfl
    have tm : HiveLocal.Primitive.total (K + 2) b.mu.atIndex =
        HiveLocal.Primitive.total (K + 1) b.mu.atIndex + b.mu.atIndex (K + 1) := rfl
    have tn : HiveLocal.Primitive.total (K + 2) b.nu.atIndex =
        HiveLocal.Primitive.total (K + 1) b.nu.atIndex + b.nu.atIndex (K + 1) := rfl
    simp only [HiveFlowTransport.Partition.size] at bal ⊢
    omega

theorem atIndex_dropLast {K : Nat} (p : HiveFlowTransport.Partition (K + 2))
    (z : p.atIndex (K + 1) = 0) (k : Nat) : p.atIndex k = (dropLastPart p).atIndex k := by
  by_cases hk : k < K + 1
  · exact (dropLastPart_atIndex p k hk).symm
  · rw [atIndex_top (dropLastPart p) k (by omega)]
    by_cases e : k = K + 1
    · rw [e]
      exact z
    · exact atIndex_top p k (by omega)

theorem sameParts_dropLast {K : Nat} (b : PartitionBoundary (K + 2))
    (zl : b.lambda.atIndex (K + 1) = 0) (zm : b.mu.atIndex (K + 1) = 0)
    (zn : b.nu.atIndex (K + 1) = 0) : SameParts b (dropLast b zl zm zn) :=
  ⟨atIndex_dropLast b.lambda zl, atIndex_dropLast b.mu zm, atIndex_dropLast b.nu zn⟩

/-- Append a zero part. -/
def extPart {n : Nat} (p : HiveFlowTransport.Partition n) :
    HiveFlowTransport.Partition (n + 1) where
  part k := if h : k.val < n then p.part ⟨k.val, h⟩ else 0
  decreasing i j hij := by
    have hv : i.val ≤ j.val := hij
    show (if h : j.val < n then p.part ⟨j.val, h⟩ else 0) ≤
      (if h : i.val < n then p.part ⟨i.val, h⟩ else 0)
    by_cases hj : j.val < n
    · have hi : i.val < n := by omega
      rw [dif_pos hj, dif_pos hi]
      exact p.decreasing ⟨i.val, hi⟩ ⟨j.val, hj⟩ hv
    · rw [dif_neg hj]
      exact Nat.zero_le _

theorem extPart_atIndex {n : Nat} (p : HiveFlowTransport.Partition n) (k : Nat) :
    (extPart p).atIndex k = p.atIndex k := by
  have e : ∀ h : k < n + 1,
      (extPart p).part ⟨k, h⟩ = if h' : k < n then p.part ⟨k, h'⟩ else 0 := fun _ => rfl
  unfold HiveFlowTransport.Partition.atIndex
  by_cases hk : k < n
  · rw [dif_pos (by omega : k < n + 1), dif_pos hk, e, dif_pos hk]
  · rw [dif_neg hk]
    by_cases hk' : k < n + 1
    · rw [dif_pos hk', e]
      simp [hk]
    · rw [dif_neg hk']

/-- Append zero parts to `λ`, `μ`, `ν`. -/
def extBoundary {N : Nat} (b : PartitionBoundary N) : PartitionBoundary (N + 1) where
  lambda := extPart b.lambda
  mu := extPart b.mu
  nu := extPart b.nu
  balance := by
    have bal := b.balance
    have l := total_same (extPart_atIndex b.lambda) (N + 1)
    have u := total_same (extPart_atIndex b.mu) (N + 1)
    have v := total_same (extPart_atIndex b.nu) (N + 1)
    have tl : HiveLocal.Primitive.total (N + 1) b.lambda.atIndex =
        HiveLocal.Primitive.total N b.lambda.atIndex + b.lambda.atIndex N := rfl
    have tm : HiveLocal.Primitive.total (N + 1) b.mu.atIndex =
        HiveLocal.Primitive.total N b.mu.atIndex + b.mu.atIndex N := rfl
    have tn : HiveLocal.Primitive.total (N + 1) b.nu.atIndex =
        HiveLocal.Primitive.total N b.nu.atIndex + b.nu.atIndex N := rfl
    have zl := atIndex_top b.lambda N (Nat.le_refl N)
    have zm := atIndex_top b.mu N (Nat.le_refl N)
    have zn := atIndex_top b.nu N (Nat.le_refl N)
    simp only [HiveFlowTransport.Partition.size] at bal ⊢
    omega

theorem sameParts_ext {N : Nat} (b : PartitionBoundary N) : SameParts (extBoundary b) b :=
  ⟨extPart_atIndex b.lambda, extPart_atIndex b.mu, extPart_atIndex b.nu⟩

theorem partition_eq_of_atIndex {n : Nat} {p q : HiveFlowTransport.Partition n}
    (h : ∀ k, p.atIndex k = q.atIndex k) : p = q := by
  apply partition_ext
  intro k
  have e := h k.val
  rw [part_atIndex p k, part_atIndex q k] at e
  omega

theorem sameParts_unique {N : Nat} {b c : PartitionBoundary (N + 1)} {b' : PartitionBoundary N}
    (s : SameParts b b') (s' : SameParts c b') : b = c :=
  boundary_ext (partition_eq_of_atIndex fun k => by rw [s.1 k, s'.1 k])
    (partition_eq_of_atIndex fun k => by rw [s.2.1 k, s'.2.1 k])
    (partition_eq_of_atIndex fun k => by rw [s.2.2 k, s'.2.2 k])

theorem sameParts_scale {N : Nat} {b : PartitionBoundary (N + 1)} {b' : PartitionBoundary N}
    (s : SameParts b b') (k : Nat) : SameParts (b.scale k) (b'.scale k) :=
  ⟨fun j => by
    show (b.lambda.scale k).atIndex j = (b'.lambda.scale k).atIndex j
    rw [HiveFlowTransport.Partition.atIndex_scale, HiveFlowTransport.Partition.atIndex_scale,
      s.1 j],
   fun j => by
    show (b.mu.scale k).atIndex j = (b'.mu.scale k).atIndex j
    rw [HiveFlowTransport.Partition.atIndex_scale, HiveFlowTransport.Partition.atIndex_scale,
      s.2.1 j],
   fun j => by
    show (b.nu.scale k).atIndex j = (b'.nu.scale k).atIndex j
    rw [HiveFlowTransport.Partition.atIndex_scale, HiveFlowTransport.Partition.atIndex_scale,
      s.2.2 j]⟩

/-! ## 7. Irreducibility passes to the deleted boundary -/

/-- A proper dilation of `b̄` extends by zero parts to one of `b`. -/
theorem dilation_extends {K : Nat} {b : PartitionBoundary (K + 2)}
    {b' : PartitionBoundary (K + 1)} (s : SameParts b b') (d : ProperDilation b') :
    ProperDilation b := by
  obtain ⟨b₀, k, hk, pos, e⟩ := d
  refine ⟨extBoundary b₀, k, hk, ?_, ?_⟩
  · rw [stretch_same (sameParts_ext b₀) 1]
    exact pos
  · subst e
    exact sameParts_unique s (sameParts_scale (sameParts_ext b₀) k)

/-- A hive sum for `b̄` extends by zero parts to one for `b`. -/
theorem hiveSum_extends {K : Nat} {b : PartitionBoundary (K + 2)}
    {b' b₁ b₂ : PartitionBoundary (K + 1)} (s : SameParts b b') (h : HiveSum b' b₁ b₂) :
    HiveSum b (extBoundary b₁) (extBoundary b₂) := by
  obtain ⟨rim, fib⟩ := h
  refine ⟨fun p hp => ?_, fun t z => ?_⟩
  · rw [bh_same (sameParts_ext b₁) p, bh_same (sameParts_ext b₂) p, bh_same s p]
    exact rim p (not_interior_succ hp)
  · obtain ⟨x, y, sum⟩ := fib t ⟨z.val, drop_feasible z, fun p hp => drop_rim s z p hp⟩
    exact ⟨⟨x.val, lift_feasible (sameParts_ext b₁) x, fun p hp => lift_rim (sameParts_ext b₁) x p hp⟩,
      ⟨y.val, lift_feasible (sameParts_ext b₂) y, fun p hp => lift_rim (sameParts_ext b₂) y p hp⟩,
      sum⟩

theorem decomposable_extends {K : Nat} {b : PartitionBoundary (K + 2)}
    {b' : PartitionBoundary (K + 1)} (s : SameParts b b') (d : HiveDecomposable b') :
    HiveDecomposable b := by
  obtain ⟨b₁, b₂, sum, p1, p2, w1, w2⟩ := d
  refine ⟨extBoundary b₁, extBoundary b₂, hiveSum_extends s sum, ?_, ?_, ?_, ?_⟩
  · rw [stretch_same (sameParts_ext b₁) 1]
    exact p1
  · rw [stretch_same (sameParts_ext b₂) 1]
    exact p2
  · rw [weight_same (sameParts_ext b₁)]
    exact w1
  · rw [weight_same (sameParts_ext b₂)]
    exact w2

theorem irreducible_drop {K : Nat} {b : PartitionBoundary (K + 2)}
    {b' : PartitionBoundary (K + 1)} (s : SameParts b b') (irr : Irreducible b) :
    Irreducible b' :=
  ⟨by rw [← stretch_same s 1]; exact irr.1, fun d => irr.2.1 (dilation_extends s d),
    fun d => irr.2.2 (decomposable_extends s d)⟩

theorem lighter_drop {K : Nat} {b : PartitionBoundary (K + 2)}
    {b' : PartitionBoundary (K + 1)} (s : SameParts b b') (l : Lighter b') : Lighter b := by
  obtain ⟨n'', b'', e, w⟩ := l
  exact ⟨n'', b'', fun t => by rw [e t, stretch_same s t], by rw [weight_same s]; exact w⟩

/-- **Reduced boundaries stay reduced when zero last parts are deleted.** -/
theorem rowReduced_drop {K : Nat} {b : PartitionBoundary (K + 2)}
    {b' : PartitionBoundary (K + 1)} (s : SameParts b b') (red : RowReduced b) :
    RowReduced b' :=
  ⟨irreducible_drop s red.1, fun l => red.2 (lighter_drop s l)⟩

/-! ## 8. Minimal counterexamples of rank `ℓ(ν)` -/

/-- **Minimal counterexamples, rank `ℓ(ν)`.** As `minimal_counterexample_final`, and moreover
    `ν_n > 0`: the rank is exactly the length of `ν`, and `λ_n = μ_n = 0 < ν_n`. -/
theorem minimal_counterexample_rank (fail : ¬ EffLean.KTT33) :
    ∃ c, 2 ≤ c ∧ (∀ c', 1 ≤ c' → c' < c → Bounded c') ∧ ¬ Bounded c ∧
      ∀ d, ∃ (n : Nat) (b : PartitionBoundary n), RowReduced b ∧ signedStretch b 1 = c ∧
        ¬ LeanCycles.GrowthDegree (signedStretch b) d ∧
        (∀ N, (∀ r, N ≤ r → b.nu.atIndex r = 0) → d < Poly.tri (N - 1)) ∧
        2 ≤ n ∧ b.lambda.atIndex (n - 1) = 0 ∧ b.mu.atIndex (n - 1) = 0 ∧
        0 < b.nu.atIndex (n - 1) ∧
        b.lambda.atIndex 0 < b.nu.atIndex 0 ∧
        b.nu.atIndex 0 < b.lambda.atIndex 0 + b.mu.atIndex 0 := by
  obtain ⟨c, two, below, nb, each⟩ := minimal_counterexample_rowReduced fail
  refine ⟨c, two, below, nb, fun d => ?_⟩
  obtain ⟨n, b, red, e, ng, long⟩ := each d
  obtain ⟨n₀, ⟨b₀, red₀, e₀, ng₀, long₀⟩, least⟩ := exists_least
    (P := fun n => ∃ b : PartitionBoundary n, RowReduced b ∧ signedStretch b 1 = c ∧
      ¬ LeanCycles.GrowthDegree (signedStretch b) d ∧
      ∀ N, (∀ r, N ≤ r → b.nu.atIndex r = 0) → d < Poly.tri (N - 1))
    n ⟨b, red, e, ng, long⟩
  obtain ⟨two₀, zl, zm, lo, hi⟩ := rowReduced_final red₀
  refine ⟨n₀, b₀, red₀, e₀, ng₀, long₀, two₀, zl, zm, ?_, lo, hi⟩
  refine Classical.byContradiction fun npos => ?_
  have zn : b₀.nu.atIndex (n₀ - 1) = 0 := by
    have := atIndex_nonneg b₀.nu (n₀ - 1)
    omega
  obtain ⟨K, rfl⟩ : ∃ K, n₀ = K + 2 := ⟨n₀ - 2, by omega⟩
  have hK : K + 2 - 1 = K + 1 := by omega
  rw [hK] at zl zm zn
  have s := sameParts_dropLast b₀ zl zm zn
  have fe : signedStretch (dropLast b₀ zl zm zn) = signedStretch b₀ :=
    funext fun t => (stretch_same s t).symm
  have le := least (K + 1) ⟨dropLast b₀ zl zm zn, rowReduced_drop s red₀,
    by rw [fe]; exact e₀, by rw [fe]; exact ng₀,
    fun N hN => long₀ N fun r hr => by rw [s.2.2 r]; exact hN r hr⟩
  omega

/-- Every reduced boundary has a reduced boundary of rank `ℓ(ν)` with the same stretching
    function and the same sequence `ν`: delete zero last parts while `ν_n = 0`. -/
theorem rankExact_of_rowReduced : ∀ (n : Nat) (b : PartitionBoundary n), RowReduced b →
    ∃ (n' : Nat) (b' : PartitionBoundary n'), RowReduced b' ∧
      (∀ t, signedStretch b' t = signedStretch b t) ∧ (∀ r, b'.nu.atIndex r = b.nu.atIndex r) ∧
      0 < b'.nu.atIndex (n' - 1) := by
  refine strong_nat (P := fun n => ∀ b : PartitionBoundary n, RowReduced b →
    ∃ (n' : Nat) (b' : PartitionBoundary n'), RowReduced b' ∧
      (∀ t, signedStretch b' t = signedStretch b t) ∧ (∀ r, b'.nu.atIndex r = b.nu.atIndex r) ∧
      0 < b'.nu.atIndex (n' - 1)) ?_
  intro n ih b red
  by_cases pos : 0 < b.nu.atIndex (n - 1)
  · exact ⟨n, b, red, fun t => rfl, fun r => rfl, pos⟩
  · obtain ⟨two, zl, zm, -, -⟩ := rowReduced_final red
    have zn : b.nu.atIndex (n - 1) = 0 := by
      have := atIndex_nonneg b.nu (n - 1)
      omega
    obtain ⟨K, rfl⟩ : ∃ K, n = K + 2 := ⟨n - 2, by omega⟩
    have hK : K + 2 - 1 = K + 1 := by omega
    rw [hK] at zl zm zn
    have s := sameParts_dropLast b zl zm zn
    obtain ⟨n', b', red', e', v', pos'⟩ := ih (K + 1) (by omega) (dropLast b zl zm zn)
      (rowReduced_drop s red)
    exact ⟨n', b', red', fun t => by rw [e' t, stretch_same s t],
      fun r => by rw [v' r, s.2.2 r], pos'⟩

/-- **KTT 3.3 and the effective bounds from the explicit reduced class of rank `ℓ(ν)`.** It
    suffices to bound, by `O(t^{Dq(c)})`, the stretching functions of the boundaries that are
    `RowReduced` with `ν` too long for the parts bound, rank `n ≥ 2`, `λ_n = μ_n = 0 < ν_n`, and
    `λ₁ < ν₁ < λ₁ + μ₁`. -/
theorem ktt33_rankExact
    (irr : ∀ (n : Nat) (b : PartitionBoundary n), LongRowReduced EffLean.Dq b → 2 ≤ n →
      b.lambda.atIndex (n - 1) = 0 → b.mu.atIndex (n - 1) = 0 → 0 < b.nu.atIndex (n - 1) →
      b.lambda.atIndex 0 < b.nu.atIndex 0 →
      b.nu.atIndex 0 < b.lambda.atIndex 0 + b.mu.atIndex 0 →
      LeanCycles.GrowthDegree (signedStretch b) (EffLean.Dq (signedStretch b 1))) :
    EffLean.KTT33 ∧
    (∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      LeanCycles.GrowthDegree (signedStretch b) (EffLean.Dq (signedStretch b 1))) := by
  have h := ktt33_rowReduced fun n b long => by
    obtain ⟨n', b', red', e', v', pos'⟩ := rankExact_of_rowReduced n b long.1
    have fe : signedStretch b' = signedStretch b := funext e'
    have fin := rowReduced_final red'
    have g := irr n' b' ⟨red', fun N hN => by
      rw [fe]
      exact long.2 N fun r hr => by rw [← v' r]; exact hN r hr⟩
      fin.1 fin.2.1 fin.2.2.1 pos' fin.2.2.2.1 fin.2.2.2.2
    rw [fe] at g
    exact g
  exact ⟨h.1, h.2.1⟩

end Realize
