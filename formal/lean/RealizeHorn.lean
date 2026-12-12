import RealizeFlat

/-!
# Realize · the last-part Horn inequality from one hive, and no columns in irreducibles

`horn_last`: if `t·b` has an integral hive at scale one, then `λ_n + μ_n ≤ ν_n`. Proof: along
the strip of points `(k, n-1-k)` next to the `μ` side, the east differences
`D(k) = h(k+1, n-1-k) - h(k, n-1-k)` are non-increasing (one north rhombus each), and
`D(0) = ν_n - μ_n`, `D(n-1) = λ_n` on the rim.

`irreducible_no_columns`: an irreducible boundary of rank `n ≥ 1` has `λ_n = μ_n = 0`, or `ν`
is the rectangle `(λ_n + μ_n)^n`.
-/

namespace Realize

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays PolynomialGrowth

theorem bh_east {n : Nat} (b : PartitionBoundary n) (i : Nat) :
    boundaryHeight b ((i : Int), 0) = HiveLocal.Primitive.total i b.lambda.atIndex := by
  show (if (0 : Int) = 0 then HiveLocal.Primitive.total i b.lambda.atIndex
      else if (i : Int) = 0 then HiveLocal.Primitive.total 0 b.nu.atIndex
      else b.lambda.size + HiveLocal.Primitive.total 0 b.mu.atIndex) = _
  rw [if_pos rfl]

theorem bh_left {n : Nat} (b : PartitionBoundary n) (j : Nat) (hj : 1 ≤ j) :
    boundaryHeight b (0, (j : Int)) = HiveLocal.Primitive.total j b.nu.atIndex := by
  have ne : ¬ ((j : Int) = 0) := by omega
  show (if (j : Int) = 0 then HiveLocal.Primitive.total 0 b.lambda.atIndex
      else if (0 : Int) = 0 then HiveLocal.Primitive.total j b.nu.atIndex
      else b.lambda.size + HiveLocal.Primitive.total j b.mu.atIndex) = _
  rw [if_neg ne, if_pos rfl]

theorem bh_diag {n : Nat} (b : PartitionBoundary n) (i j : Nat) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    boundaryHeight b ((i : Int), (j : Int)) =
      HiveLocal.Primitive.total n b.lambda.atIndex + HiveLocal.Primitive.total j b.mu.atIndex := by
  have ne : ¬ ((j : Int) = 0) := by omega
  have ne' : ¬ ((i : Int) = 0) := by omega
  show (if (j : Int) = 0 then HiveLocal.Primitive.total i b.lambda.atIndex
      else if (i : Int) = 0 then HiveLocal.Primitive.total j b.nu.atIndex
      else HiveLocal.Primitive.total n b.lambda.atIndex +
        HiveLocal.Primitive.total j b.mu.atIndex) = _
  rw [if_neg ne, if_neg ne']

/-- **Horn's last-part inequality from one integral hive**, rank `m + 2`. -/
theorem horn_last {m : Nat} (b : PartitionBoundary (m + 2))
    (z : Fiber (m + 2) (boundaryHeight b) 1) :
    b.lambda.atIndex (m + 1) + b.mu.atIndex (m + 1) ≤ b.nu.atIndex (m + 1) := by
  have zc : ∀ a c a' c' : Int, a = a' → c = c' → z.val (a, c) = z.val (a', c') := by
    intro a c a' c' h1 h2
    rw [h1, h2]
  have zrim : ∀ p, ¬ Interior (m + 2) p → z.val p = boundaryHeight b p := by
    intro p hp
    rw [z.property.2 p hp]
    show ((1 : Nat) : Int) * boundaryHeight b p = boundaryHeight b p
    rw [Int.natCast_one, Int.one_mul]
  let D : Nat → Int := fun k =>
    z.val (((k + 1 : Nat) : Int), ((m + 1 - k : Nat) : Int)) -
      z.val (((k : Nat) : Int), ((m + 1 - k : Nat) : Int))
  have step : ∀ k, k + 2 ≤ m + 2 → D (k + 1) ≤ D k := by
    intro k hk
    have dom : DomainRhombus (Inside (m + 2))
        ⟨(((k + 1 : Nat) : Int), ((m - k : Nat) : Int)), Axis.north⟩ := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Inside, Segment.src, Segment.dst, Segment.tips, neighbor] <;> omega
    have r := z.property.1 _ dom
    simp only [rh, slack, Segment.src, Segment.dst, Segment.tips, neighbor] at r
    have a1 := zc (((k + 1 : Nat) : Int)) (((m - k : Nat) : Int) + 1)
      (((k + 1 : Nat) : Int)) (((m + 1 - k : Nat) : Int)) rfl (by omega)
    have a2 := zc (((k + 1 : Nat) : Int) - 1) (((m - k : Nat) : Int) + 1)
      (((k : Nat) : Int)) (((m + 1 - k : Nat) : Int)) (by omega) (by omega)
    have a3 := zc (((k + 1 : Nat) : Int) + 1) (((m - k : Nat) : Int))
      (((k + 1 + 1 : Nat) : Int)) (((m + 1 - (k + 1) : Nat) : Int)) (by omega) (by omega)
    have a4 := zc (((k + 1 : Nat) : Int)) (((m - k : Nat) : Int))
      (((k + 1 : Nat) : Int)) (((m + 1 - (k + 1) : Nat) : Int)) rfl (by omega)
    show z.val (((k + 1 + 1 : Nat) : Int), ((m + 1 - (k + 1) : Nat) : Int)) -
        z.val (((k + 1 : Nat) : Int), ((m + 1 - (k + 1) : Nat) : Int)) ≤
      z.val (((k + 1 : Nat) : Int), ((m + 1 - k : Nat) : Int)) -
        z.val (((k : Nat) : Int), ((m + 1 - k : Nat) : Int))
    omega
  have tele : ∀ k, k ≤ m + 1 → D k ≤ D 0 := by
    intro k
    induction k with
    | zero => intro _; exact Int.le_refl _
    | succ k ih =>
      intro hk
      have s := step k (by omega)
      have i := ih (by omega)
      omega
  have ends := tele (m + 1) (Nat.le_refl _)
  have p1 := zc (((m + 1 + 1 : Nat) : Int)) (((m + 1 - (m + 1) : Nat) : Int))
    (((m + 2 : Nat) : Int)) 0 (by omega) (by omega)
  have p2 := zc (((m + 1 : Nat) : Int)) (((m + 1 - (m + 1) : Nat) : Int))
    (((m + 1 : Nat) : Int)) 0 rfl (by omega)
  have p3 := zc (((0 + 1 : Nat) : Int)) (((m + 1 - 0 : Nat) : Int))
    (((1 : Nat) : Int)) (((m + 1 : Nat) : Int)) (by omega) (by omega)
  have p4 := zc (((0 : Nat) : Int)) (((m + 1 - 0 : Nat) : Int))
    0 (((m + 1 : Nat) : Int)) (by omega) (by omega)
  have r1 := zrim (((m + 2 : Nat) : Int), 0) (fun h => absurd h.2.1 (Int.lt_irrefl 0))
  have r2 := zrim (((m + 1 : Nat) : Int), 0) (fun h => absurd h.2.1 (Int.lt_irrefl 0))
  have r3 := zrim (((1 : Nat) : Int), ((m + 1 : Nat) : Int)) (fun h => by
    have := h.2.2
    simp only at this
    omega)
  have r4 := zrim (0, ((m + 1 : Nat) : Int)) (fun h => absurd h.1 (Int.lt_irrefl 0))
  rw [bh_east] at r1 r2
  rw [bh_diag b 1 (m + 1) (Nat.le_refl 1) (by omega)] at r3
  rw [bh_left b (m + 1) (by omega)] at r4
  have tl : HiveLocal.Primitive.total (m + 2) b.lambda.atIndex =
      HiveLocal.Primitive.total (m + 1) b.lambda.atIndex + b.lambda.atIndex (m + 1) := rfl
  have tn : HiveLocal.Primitive.total (m + 2) b.nu.atIndex =
      HiveLocal.Primitive.total (m + 1) b.nu.atIndex + b.nu.atIndex (m + 1) := rfl
  have tm : HiveLocal.Primitive.total (m + 2) b.mu.atIndex =
      HiveLocal.Primitive.total (m + 1) b.mu.atIndex + b.mu.atIndex (m + 1) := rfl
  have bal := b.balance
  simp only [HiveFlowTransport.Partition.size] at bal
  have e1 : D (m + 1) = z.val (((m + 1 + 1 : Nat) : Int), ((m + 1 - (m + 1) : Nat) : Int)) -
      z.val (((m + 1 : Nat) : Int), ((m + 1 - (m + 1) : Nat) : Int)) := rfl
  have e0 : D 0 = z.val (((0 + 1 : Nat) : Int), ((m + 1 - 0 : Nat) : Int)) -
      z.val (((0 : Nat) : Int), ((m + 1 - 0 : Nat) : Int)) := rfl
  omega

theorem part_atIndex {n : Nat} (p : HiveFlowTransport.Partition n) (k : Fin n) :
    p.atIndex k.val = (p.part k : Int) := by
  unfold HiveFlowTransport.Partition.atIndex
  rw [dif_pos k.isLt]

/-- Horn's last-part inequality, every rank `n ≥ 1`, in terms of parts. -/
theorem horn_last_part {n : Nat} (b : PartitionBoundary n) (z : Fiber n (boundaryHeight b) 1)
    (last : Fin n) (hlast : last.val + 1 = n) :
    b.lambda.part last + b.mu.part last ≤ b.nu.part last := by
  have al := part_atIndex b.lambda last
  have am := part_atIndex b.mu last
  have an := part_atIndex b.nu last
  cases n with
  | zero => exact absurd last.isLt (Nat.not_lt_zero _)
  | succ n =>
    cases n with
    | zero =>
      have bal := b.balance
      simp only [HiveFlowTransport.Partition.size, HiveLocal.Primitive.total] at bal
      have hv : last.val = 0 := by omega
      rw [hv] at al am an
      omega
    | succ m =>
      have h := horn_last b z
      have hv : last.val = m + 1 := by omega
      rw [hv] at al am an
      omega

/-- **No full columns in irreducible boundaries.** An irreducible boundary of rank `n ≥ 1`
    has `λ_n = μ_n = 0`, or its `ν` is the rectangle `(λ_n + μ_n)^n`. -/
theorem irreducible_no_columns {n : Nat} {b : PartitionBoundary n} (irr : Irreducible b)
    (last : Fin n) (hlast : last.val + 1 = n) :
    (b.lambda.part last = 0 ∧ b.mu.part last = 0) ∨
      (∀ k, b.nu.part k = b.lambda.part last + b.mu.part last) := by
  have pos : 1 ≤ signedStretch b 1 := by have := irr.1; omega
  obtain ⟨z⟩ := fiber_of_pos pos
  have horn := horn_last_part b z last hlast
  have below : ∀ k : Fin n, k ≤ last := fun k => by
    show k.val ≤ last.val
    have := k.isLt
    omega
  have hl : ∀ k, b.lambda.part last ≤ b.lambda.part k := fun k => b.lambda.decreasing k last (below k)
  have hm : ∀ k, b.mu.part last ≤ b.mu.part k := fun k => b.mu.decreasing k last (below k)
  have hn : ∀ k, b.lambda.part last + b.mu.part last ≤ b.nu.part k := fun k =>
    Nat.le_trans horn (b.nu.decreasing k last (below k))
  by_cases zero : b.lambda.part last + b.mu.part last = 0
  · exact Or.inl ⟨by omega, by omega⟩
  by_cases top : ∃ k, b.lambda.part last + b.mu.part last < b.nu.part k
  · exact absurd (hiveDecomposable_of_columns b _ _ hl hm hn pos (by omega) top) irr.2.2
  · refine Or.inr fun k => ?_
    have := hn k
    have : ¬ (b.lambda.part last + b.mu.part last < b.nu.part k) := fun h => top ⟨k, h⟩
    omega

end Realize
