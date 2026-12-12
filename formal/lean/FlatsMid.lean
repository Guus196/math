import FlatsPair
import FlatsCode

/-!
# Day 12 / flats — the midpoint tangent criterion for `c = 2` (every rank)

Unconditional. With `PairData D` (`P₁ = {x, y}`, `y = x + v`):

* `FlatsPair.PairData.preserving_criterion` (declared here): the KTT law `f t = t + 1` holds iff every cycle preserving
  at the midpoint hive `x + y` lies in the rational span of `v`. Preserving is a first-order
  condition: it says that the tangent cone of the hive polytope at `x + y` contains no cycle
  direction off the line through `x` and `y`.
* `FlatsPair.PairData.shortest_obstruction` and `FlatsMid.c2_shortest_obstruction`: if the law fails, a
  shortest cycle `c` preserving at `x + y` off that line exists; it is secure at `x + y`, it
  is secure at every integral hive of every scale whose flat rhombi contain those of `x + y`
  and at which it is preserving (Lemma A, `FlatsCode.shortestNew_secure`), and it is
  preserving at neither `x` nor `y`.
* `FlatsMid.c2_obstruction_rhombi`: such an obstruction has two-sided rhombus witnesses, a
  rhombus flat at `x` where `c` decreases and `v` increases, and a rhombus flat at `y` where
  `c` and `v` both decrease.
* `FlatsMid.c2_law_iff_baseVisible`: for `c = 2` the KTT law is equivalent to the
  base-visibility hypothesis `FlatsCode.BaseVisible` of the general degree bound
  (`FlatsCode.degree_bound_baseVisible`). Under the law `x + y` is relatively interior
  (`PairData.relInterior_of_law`), and every integral hive is `s·x + b·v`, `0 ≤ b ≤ s`
  (`PairData.line_of_law`).
-/

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays AllCPositivity GrowthBary FlatsPair FlatsCode

namespace FlatsPair.PairData
variable {rank : Nat} {boundary : PartitionBoundary rank} (D : FlatsPair.PairData boundary)

theorem mid_at (p : Pt) : (sumHive D.x D.y).val p = D.x.val p + D.y.val p := rfl

theorem rh_mid (e : Segment) :
    rh (sumHive D.x D.y).val e = rh D.x.val e + rh D.y.val e := by
  simp only [rh, slack, D.mid_at]
  omega

theorem rh_v (e : Segment) : rh D.v.increment e = rh D.y.val e - rh D.x.val e := by
  simp only [rh, slack, D.step]
  omega

/-- The base hives are flat on the flat rhombi of `x + y`. -/
theorem x_flat {e : Segment} (dom : DomainRhombus (Inside rank) e)
    (flat : rh (sumHive D.x D.y).val e = 0) : rh D.x.val e = 0 := by
  have := D.x.property.1 e dom
  have := D.y.property.1 e dom
  rw [D.rh_mid] at flat
  omega

theorem y_flat {e : Segment} (dom : DomainRhombus (Inside rank) e)
    (flat : rh (sumHive D.x D.y).val e = 0) : rh D.y.val e = 0 := by
  have := D.x.property.1 e dom
  have := D.y.property.1 e dom
  rw [D.rh_mid] at flat
  omega

/-- `v` vanishes on the flat rhombi of `x + y`. -/
theorem v_flat : ∀ w ∈ [D.v.increment], FlatOn rank (sumHive D.x D.y).val w := by
  intro w mem e dom flat
  rw [List.mem_singleton.mp mem]
  have h1 := D.rh_v e
  have h2 := D.x_flat dom flat
  have h3 := D.y_flat dom flat
  omega

/-- Differences of scale-one hives lie in the span of `v`. -/
theorem base_span (z : Fiber rank (boundaryHeight boundary) 1) :
    InSpan [D.v.increment] (fun p => z.val p - D.x.val p) := by
  rcases D.cover z with rfl | rfl
  · exact inSpan_congr (fun p => by
      show (0 : Int) = D.x.val p - D.x.val p
      omega) (inSpan_zero _)
  · exact inSpan_congr (fun p => by
      show D.v.increment p = D.y.val p - D.x.val p
      have := D.step p
      omega) (inSpan_mem (List.mem_singleton.mpr rfl))

/-- A cycle in the rational span of `v` is preserving at `x` or at `y`. -/
theorem visible_of_span {c : Cycle rank} (span : InSpan [D.v.increment] c.increment) :
    Preserving D.x.val c ∨ Preserving D.y.val c := by
  obtain ⟨m, hm, k, hk⟩ := span
  have rel : ∀ p, m * c.increment p = k 0 * D.v.increment p := by
    intro p
    have h : m * c.increment p = k 0 * D.v.increment p + 0 := hk p
    omega
  obtain ⟨r, hr⟩ := line_coeff D.v hm rel
  have rc : ∀ e, rh c.increment e = r * rh D.v.increment e := by
    intro e
    have same : c.increment = fun p => r * D.v.increment p := funext hr
    rw [same]
    simp only [rh, slack, Int.mul_sub, Int.mul_add] <;> omega
  by_cases sign : 0 ≤ r
  · left
    intro e dom flat
    rw [rc]
    exact Int.mul_nonneg sign (secure_preserving D.v_secure e dom flat)
  · right
    intro e dom flat
    rw [rc]
    have pres := secure_preserving D.rev_secure e dom flat
    rw [D.v.increment_rev, rh_neg] at pres
    have prod := Int.mul_nonneg (show 0 ≤ -r by omega) pres
    rw [Int.neg_mul_neg] at prod
    exact prod

/-- **Tangent criterion at the midpoint.** -/
theorem preserving_criterion : (∀ scale, signedStretch boundary scale = scale + 1) ↔
    ∀ c : Cycle rank, Preserving (sumHive D.x D.y).val c →
      InSpan [D.v.increment] c.increment := by
  constructor
  · intro law c pres
    apply Classical.byContradiction
    intro bad
    obtain ⟨d, short⟩ := shortestNew_exists c pres bad
    have sec : Secure (sumHive D.x D.y).val d :=
      shortestNew_secure D.v_flat short (sumHive D.x D.y).property.1 (fun _ _ flat => flat) short.1
    apply short.2.1
    rcases D.midpoint_of_law law d sec with rfl | rfl
    · exact inSpan_mem (List.mem_singleton.mpr rfl)
    · exact inSpan_congr (fun p => (rev_at D.v p).symm)
        (inSpan_neg (inSpan_mem (List.mem_singleton.mpr rfl)))
  · intro span
    apply D.visible_criterion.mpr
    intro c sec
    exact D.visible_of_span (span c (secure_preserving sec))

/-- **Shortest obstruction for `c = 2`.** -/
theorem shortest_obstruction (fails : ¬ ∀ scale, signedStretch boundary scale = scale + 1) :
    ∃ c : Cycle rank, ShortestNew (sumHive D.x D.y).val [D.v.increment] c ∧
      Secure (sumHive D.x D.y).val c ∧ ¬ Preserving D.x.val c ∧ ¬ Preserving D.y.val c ∧
      ∀ (s : Nat) (u : Fiber rank (boundaryHeight boundary) s),
        (∀ e, DomainRhombus (Inside rank) e → rh (sumHive D.x D.y).val e = 0 → rh u.val e = 0) →
        Preserving u.val c → Secure u.val c := by
  have notall := mt D.preserving_criterion.mpr fails
  obtain ⟨c0, pres0, bad0⟩ : ∃ c : Cycle rank, Preserving (sumHive D.x D.y).val c ∧
      ¬ InSpan [D.v.increment] c.increment := by
    apply Classical.byContradiction
    intro none
    apply notall
    intro c pres
    apply Classical.byContradiction
    intro bad
    exact none ⟨c, pres, bad⟩
  obtain ⟨c, short⟩ := shortestNew_exists c0 pres0 bad0
  refine ⟨c, short, ?_, ?_, ?_, fun s u flats pres => ?_⟩
  · exact shortestNew_secure D.v_flat short (sumHive D.x D.y).property.1
      (fun _ _ flat => flat) short.1
  · exact shortestNew_invisible D.v_flat short D.x D.base_span D.x
      (fun e dom flat => D.x_flat dom flat)
  · exact shortestNew_invisible D.v_flat short D.x D.base_span D.y
      (fun e dom flat => D.y_flat dom flat)
  · exact shortestNew_secure D.v_flat short u.property.1 flats pres

/-! ## Two-sided rhombus witnesses of an obstruction -/

/-- A cycle secure at `x + y` but preserving at neither base hive decreases on a rhombus flat
at `x` where `v` increases, and on a rhombus flat at `y` where `v` decreases. -/
theorem obstruction_rhombi {c : Cycle rank} (sec : Secure (sumHive D.x D.y).val c)
    (nx : ¬ Preserving D.x.val c) (ny : ¬ Preserving D.y.val c) :
    (∃ e, DomainRhombus (Inside rank) e ∧ rh D.x.val e = 0 ∧ rh c.increment e < 0 ∧
        0 < rh D.v.increment e ∧ - rh c.increment e ≤ rh D.y.val e) ∧
      (∃ e, DomainRhombus (Inside rank) e ∧ rh D.y.val e = 0 ∧ rh c.increment e < 0 ∧
        rh D.v.increment e < 0 ∧ - rh c.increment e ≤ rh D.x.val e) := by
  have witness : ∀ h : Height, ¬ Preserving h c →
      ∃ e, DomainRhombus (Inside rank) e ∧ rh h e = 0 ∧ rh c.increment e < 0 := by
    intro h np
    apply Classical.byContradiction
    intro none
    apply np
    intro e dom flat
    apply Classical.byContradiction
    intro neg
    exact none ⟨e, dom, flat, by omega⟩
  obtain ⟨e₁, d₁, f₁, n₁⟩ := witness D.x.val nx
  obtain ⟨e₂, d₂, f₂, n₂⟩ := witness D.y.val ny
  have s₁ : 0 ≤ rh (sumHive D.x D.y).val e₁ + rh c.increment e₁ := sec e₁ d₁
  have s₂ : 0 ≤ rh (sumHive D.x D.y).val e₂ + rh c.increment e₂ := sec e₂ d₂
  have m₁ := D.rh_mid e₁
  have m₂ := D.rh_mid e₂
  have v₁ := D.rh_v e₁
  have v₂ := D.rh_v e₂
  exact ⟨⟨e₁, d₁, f₁, n₁, by omega, by omega⟩, ⟨e₂, d₂, f₂, n₂, by omega, by omega⟩⟩

/-! ## Under the law: the line, the relative interior, base visibility -/

theorem line_inj {s a c : Nat}
    (eq : pairCoord D.x.val (fun p => (sumHive D.x D.x).val p - 2 * D.x.val p) D.v.increment
        s 0 a =
      pairCoord D.x.val (fun p => (sumHive D.x D.x).val p - 2 * D.x.val p) D.v.increment
        s 0 c) :
    a = c := by
  obtain ⟨q, hq⟩ := cycle_nonzero D.v
  have h : (s : Int) * D.x.val q +
        ((0 : Nat) : Int) * ((sumHive D.x D.x).val q - 2 * D.x.val q) +
        (a : Int) * D.v.increment q =
      (s : Int) * D.x.val q +
        ((0 : Nat) : Int) * ((sumHive D.x D.x).val q - 2 * D.x.val q) +
        (c : Int) * D.v.increment q := congrFun eq q
  have h2 : ((a : Int) - c) * D.v.increment q = 0 := by
    rw [Int.sub_mul]
    omega
  rcases Int.mul_eq_zero.mp h2 with h3 | h3
  · omega
  · exact absurd h3 hq

/-- **Under the law every integral hive lies on the segment**: `z = s·x + b·v`, `0 ≤ b ≤ s`. -/
theorem line_of_law (law : ∀ scale, signedStretch boundary scale = scale + 1) (s : Nat)
    (z : Fiber rank (boundaryHeight boundary) s) :
    ∃ b, b ≤ s ∧ ∀ p, z.val p = (s : Int) * D.x.val p + (b : Int) * D.v.increment p := by
  classical
  have nd : (pairLine D.x.val (fun p => (sumHive D.x D.x).val p - 2 * D.x.val p)
      D.v.increment s).Nodup :=
    List.pairwise_map.mpr (List.nodup_range.imp (fun ne eq => ne (D.line_inj eq)))
  by_cases mem : z.val ∈ pairLine D.x.val (fun p => (sumHive D.x D.x).val p - 2 * D.x.val p)
      D.v.increment s
  · obtain ⟨b, hb, eq⟩ := mem_pairLine mem
    refine ⟨b, hb, fun p => ?_⟩
    have h : z.val p = (s : Int) * D.x.val p +
        ((0 : Nat) : Int) * ((sumHive D.x D.x).val p - 2 * D.x.val p) +
        (b : Int) * D.v.increment p := congrFun eq p
    have z0 : ((0 : Nat) : Int) = 0 := rfl
    rw [z0] at h
    omega
  · exfalso
    have nd' := List.nodup_cons.mpr ⟨mem, nd⟩
    have le := count_le boundary s _ nd' (fun h hmem => by
      rcases List.mem_cons.mp hmem with rfl | hl
      · exact ⟨z, rfl⟩
      · obtain ⟨b, hb, rfl⟩ := mem_pairLine hl
        exact D.realize (sumHive D.x D.x) (by omega))
    rw [List.length_cons, pairLine_length, law s] at le
    omega

/-- **Under the law the midpoint hive `x + y` is relatively interior.** -/
theorem relInterior_of_law (law : ∀ scale, signedStretch boundary scale = scale + 1) :
    RelInterior boundary (sumHive D.x D.y) := by
  intro e dom flat s z
  obtain ⟨b, _, hz⟩ := D.line_of_law law s z
  have hx := D.x_flat dom flat
  have hv0 : rh D.v.increment e = 0 := by
    have h1 := D.rh_v e
    have h2 := D.y_flat dom flat
    omega
  have same : z.val = fun p => (s : Int) * D.x.val p + (b : Int) * D.v.increment p :=
    funext hz
  have lin := rh_lin (s : Int) (b : Int) D.x.val D.v.increment e
  rw [same, lin, hx, hv0] <;> omega

include D in
theorem baseVisible_of_law (law : ∀ scale, signedStretch boundary scale = scale + 1) :
    BaseVisible boundary := by
  refine ⟨⟨D.x⟩, 2, sumHive D.x D.y, D.relInterior_of_law law, fun c pres => ?_⟩
  rcases D.visible_of_span (D.preserving_criterion.mp law c pres) with px | py
  · exact ⟨D.x, px⟩
  · exact ⟨D.y, py⟩

include D in
theorem law_of_baseVisible (vis : BaseVisible boundary) :
    ∀ scale, signedStretch boundary scale = scale + 1 := by
  obtain ⟨_, t, R, inner, visible⟩ := vis
  have flatW : ∀ w ∈ [D.v.increment], FlatOn rank R.val w := by
    intro w mem e dom flat
    rw [List.mem_singleton.mp mem]
    have h1 := D.rh_v e
    have h2 := inner e dom flat 1 D.x
    have h3 := inner e dom flat 1 D.y
    omega
  rcases chain_dichotomy R inner D.x [D.v.increment] flatW D.base_span with
    spans | ⟨c, short, _, _, invisible, _⟩
  · apply D.visible_criterion.mpr
    intro c sec
    obtain ⟨z, hz⟩ := (secure_iff_fiber_neighbor (sumHive D.x D.y) c).mp sec
    apply D.visible_of_span
    refine inSpan_congr (fun p => ?_)
      (inSpan_sub (spans 2 z) (inSpan_mem (List.mem_singleton.mpr rfl)))
    have h1 : z.val p = D.x.val p + D.y.val p + c.increment p := congrFun hz p
    have h2 := D.step p
    show z.val p - ((2 : Nat) : Int) * D.x.val p - D.v.increment p = c.increment p
    omega
  · obtain ⟨x, px⟩ := visible c short.1
    exact absurd px (invisible x)

include D in
/-- **For `c = 2` the law is base visibility.** -/
theorem law_iff_baseVisible :
    (∀ scale, signedStretch boundary scale = scale + 1) ↔ BaseVisible boundary :=
  ⟨D.baseVisible_of_law, D.law_of_baseVisible⟩

end FlatsPair.PairData

namespace FlatsMid

/-- **Shortest obstruction for `c = 2`, every rank.** If the law fails, the two integral
hives `x, y` of `P₁` (with `y = x + v`) carry a cycle `c`, shortest among the cycles
preserving at `x + y` off the line, that is secure at `x + y` and at every integral hive whose
flats contain those of `x + y` where it is preserving, and preserving at neither `x` nor `y`. -/
theorem c2_shortest_obstruction {rank : Nat} (boundary : PartitionBoundary rank)
    (two : signedMultiplicity boundary = 2)
    (fails : ¬ ∀ scale, signedStretch boundary scale = scale + 1) :
    ∃ x y : Fiber rank (boundaryHeight boundary) 1, ∃ v c : Cycle rank,
      (∀ base, base = x ∨ base = y) ∧ x ≠ y ∧ (∀ p, y.val p = x.val p + v.increment p) ∧
      ShortestNew (sumHive x y).val [v.increment] c ∧
      Secure (sumHive x y).val c ∧ ¬ Preserving x.val c ∧ ¬ Preserving y.val c ∧
      ∀ (s : Nat) (u : Fiber rank (boundaryHeight boundary) s),
        (∀ e, DomainRhombus (Inside rank) e → rh (sumHive x y).val e = 0 → rh u.val e = 0) →
        Preserving u.val c → Secure u.val c := by
  obtain ⟨D⟩ := pair_data boundary two
  obtain ⟨c, short, sec, nx, ny, lemmaA⟩ := D.shortest_obstruction fails
  exact ⟨D.x, D.y, D.v, c, D.cover, D.ne, D.step, short, sec, nx, ny, lemmaA⟩

/-- **Two-sided rhombus witnesses of a `c = 2` obstruction, every rank.** If the law fails,
some cycle `c` secure at `x + y` decreases on a rhombus flat at `x` (where `v` increases and
`y` has slack at least `-Δc`) and on a rhombus flat at `y` (where `v` decreases and `x` has
slack at least `-Δc`). -/
theorem c2_obstruction_rhombi {rank : Nat} (boundary : PartitionBoundary rank)
    (two : signedMultiplicity boundary = 2)
    (fails : ¬ ∀ scale, signedStretch boundary scale = scale + 1) :
    ∃ x y : Fiber rank (boundaryHeight boundary) 1, ∃ v c : Cycle rank,
      (∀ base, base = x ∨ base = y) ∧ x ≠ y ∧ (∀ p, y.val p = x.val p + v.increment p) ∧
      Secure (sumHive x y).val c ∧
      (∃ e, DomainRhombus (Inside rank) e ∧ rh x.val e = 0 ∧ rh c.increment e < 0 ∧
        0 < rh v.increment e ∧ - rh c.increment e ≤ rh y.val e) ∧
      (∃ e, DomainRhombus (Inside rank) e ∧ rh y.val e = 0 ∧ rh c.increment e < 0 ∧
        rh v.increment e < 0 ∧ - rh c.increment e ≤ rh x.val e) := by
  obtain ⟨D⟩ := pair_data boundary two
  obtain ⟨c, _, sec, nx, ny, _⟩ := D.shortest_obstruction fails
  exact ⟨D.x, D.y, D.v, c, D.cover, D.ne, D.step, sec, D.obstruction_rhombi sec nx ny⟩

/-- **`c = 2` is exactly base visibility, every rank.** For `c(λ,μ,ν) = 2` the law
`f t = t + 1` holds iff `FlatsCode.BaseVisible` holds, the hypothesis of the general degree
bound `FlatsCode.degree_bound_baseVisible`. -/
theorem c2_law_iff_baseVisible {rank : Nat} (boundary : PartitionBoundary rank)
    (two : signedMultiplicity boundary = 2) :
    (∀ scale, signedStretch boundary scale = scale + 1) ↔ BaseVisible boundary := by
  obtain ⟨D⟩ := pair_data boundary two
  exact D.law_iff_baseVisible

end FlatsMid

#check @FlatsPair.PairData.preserving_criterion
#print axioms FlatsPair.PairData.preserving_criterion
#check @FlatsMid.c2_shortest_obstruction
#print axioms FlatsMid.c2_shortest_obstruction
#check @FlatsMid.c2_obstruction_rhombi
#print axioms FlatsMid.c2_obstruction_rhombi
#check @FlatsMid.c2_law_iff_baseVisible
#print axioms FlatsMid.c2_law_iff_baseVisible
#check @FlatsPair.PairData.relInterior_of_law
#print axioms FlatsPair.PairData.relInterior_of_law
