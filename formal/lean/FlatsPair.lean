import PairLaw

/-!
# Day 12 / flats — the pair case `c = 2` at every rank

Everything here is unconditional and holds at every rank, for the ordinary LR boundary
`boundaryHeight boundary` with `signedMultiplicity boundary = 2`
(`f t = EhrhartCells.signedStretch boundary t`).

* `pair_data`: the two integral hives `x, y` of `P₁` differ by one cycle `v`
  (BI connectivity at scale one).
* `PairData.secure_left/right`, `PairData.preserving_left/right`: at `x` the only
  preserving (so the only secure) cycle is `v`; at `y` it is `v.rev`.
* `PairData.line_nonneg`, `PairData.line_le`, `line_coeff`: an integral hive `z` at scale `t`
  with `m (z − t x) = k v`, `m ≠ 0`, equals `t x + r v` for an integer `0 ≤ r ≤ t`.
* `c2_gap`, `c2_gap_quadratic`: either the KTT law `f t = t + 1` holds at every scale, or
  `f t ≥ ⌊(t+2)²/4⌋` at every scale.
* `c2_any_scale`: the law holds iff `f t < ⌊(t+2)²/4⌋` at one single scale `t`.
* `PairData.midpoint_criterion`, `PairData.visible_criterion`, `c2_obstruction`: the law
  holds iff every cycle secure at the midpoint hive `x + y` is `± v`, iff every such cycle is
  preserving at `x` or at `y`. A failure is witnessed by a cycle that is secure at `x + y`
  but invisible (not preserving) at both base hives.
-/

namespace FlatsPair
open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR EhrhartCells HiveLRArrays AllCPositivity

/-! ## Rhombus values of combinations -/

theorem rh_lin (a b : Int) (g h : Height) (e : Segment) :
    rh (fun p => a * g p + b * h p) e = a * rh g e + b * rh h e := by
  simp only [rh, slack, Int.mul_sub, Int.mul_add]
  omega

theorem rh_three (a b c : Int) (f g h : Height) (e : Segment) :
    rh (fun p => a * f p + b * g p + c * h p) e = a * rh f e + b * rh g e + c * rh h e := by
  simp only [rh, slack, Int.mul_sub, Int.mul_add]
  omega

theorem rh_neg (g : Height) (e : Segment) : rh (fun p => - g p) e = - rh g e := by
  simp only [rh, slack]
  omega

theorem rev_at {n : Nat} (c : Cycle n) (p : Pt) : c.rev.increment p = - c.increment p :=
  congrFun c.increment_rev p

theorem cycle_nonzero {n : Nat} (c : Cycle n) : ∃ p, c.increment p ≠ 0 := by
  obtain ⟨e, _, _, jump⟩ := c.increment_primitive
  by_cases zero : c.increment e.src = 0
  · refine ⟨e.dst, ?_⟩
    rcases jump with jump | jump <;> omega
  · exact ⟨e.src, zero⟩

theorem nonpos_of_neg_mul {r a : Int} (neg : r < 0) (h : 0 ≤ r * a) : a ≤ 0 := by
  apply Classical.byContradiction
  intro pos
  have bound := Int.mul_le_mul_of_nonneg_right (show r ≤ -1 by omega) (show 0 ≤ a by omega)
  omega

/-- If `t·h + r·c` is feasible with `r < 0`, then `c.rev` is preserving at `h`. -/
theorem preserving_rev_of_neg {n : Nat} {h : Height} {c : Cycle n} {t : Nat} {r : Int}
    (feas : Feasible n (fun p => (t : Int) * h p + r * c.increment p)) (neg : r < 0) :
    Preserving h c.rev := by
  intro e dom flat
  have hz := feas e dom
  rw [rh_lin (t : Int) r h c.increment e, flat, Int.mul_zero, Int.zero_add] at hz
  rw [c.increment_rev, rh_neg]
  have := nonpos_of_neg_mul neg hz
  omega

/-- A cycle secure at `2h` is preserving at `h`. -/
theorem preserving_of_double {n : Nat} {h : Height} {c : Cycle n}
    (sec : Secure (fun p => h p + h p) c) : Preserving h c := by
  intro e dom flat
  have := sec e dom
  have twice : rh (fun p => h p + h p) e = rh h e + rh h e := by
    simp only [rh, slack]
    omega
  rw [twice, flat] at this
  omega

/-- Integrality on the line of a primitive cycle. -/
theorem line_coeff {n : Nat} (c : Cycle n) {u : Height} {m k : Int} (hm : m ≠ 0)
    (hu : ∀ p, m * u p = k * c.increment p) : ∃ r : Int, ∀ p, u p = r * c.increment p := by
  obtain ⟨e, _, _, jump⟩ := c.increment_primitive
  have hs := hu e.src
  have hd := hu e.dst
  rcases jump with jump | jump
  · have hk : m * (u e.dst - u e.src) = k := by
      rw [Int.mul_sub, hd, hs, ← Int.mul_sub, jump, Int.mul_one]
    refine ⟨u e.dst - u e.src, fun p => ?_⟩
    apply Int.eq_of_mul_eq_mul_left hm
    rw [hu p, ← Int.mul_assoc, hk]
  · have flip : c.increment e.src - c.increment e.dst = 1 := by omega
    have hk : m * (u e.src - u e.dst) = k := by
      rw [Int.mul_sub, hs, hd, ← Int.mul_sub, flip, Int.mul_one]
    refine ⟨u e.src - u e.dst, fun p => ?_⟩
    apply Int.eq_of_mul_eq_mul_left hm
    rw [hu p, ← Int.mul_assoc, hk]

/-! ## Counting through the LR hive count -/

theorem count_le {rank : Nat} (boundary : PartitionBoundary rank) (t : Nat) (hs : List Height)
    (nd : hs.Nodup)
    (real : ∀ h ∈ hs, ∃ z : Fiber rank (boundaryHeight boundary) t, z.val = h) :
    hs.length ≤ signedStretch boundary t := by
  classical
  obtain ⟨points, _, cover, len⟩ :=
    (littlewood_richardson_hives (boundaryHeight_rim boundary)).hiveCount t
  change points.length = signedStretch boundary t at len
  have le := nodup_length_le_cover hs (points.map Subtype.val) nd (fun h mem => by
    obtain ⟨z, hz⟩ := real h mem
    exact List.mem_map.mpr ⟨z, cover z, hz⟩)
  rw [List.length_map] at le
  omega

theorem count_ge {rank : Nat} (boundary : PartitionBoundary rank) (t : Nat) (hs : List Height)
    (inside : ∀ z : Fiber rank (boundaryHeight boundary) t, z.val ∈ hs) :
    signedStretch boundary t ≤ hs.length := by
  classical
  obtain ⟨points, distinct, _, len⟩ :=
    (littlewood_richardson_hives (boundaryHeight_rim boundary)).hiveCount t
  change points.length = signedStretch boundary t at len
  have nd : (points.map Subtype.val).Nodup :=
    List.pairwise_map.mpr (distinct.imp (fun ne eq => ne (Subtype.ext eq)))
  have le := nodup_length_le_cover (points.map Subtype.val) hs nd (fun h mem => by
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp mem
    exact inside z)
  rw [List.length_map] at le
  omega

/-! ## The two base hives -/

/-- The data of the case `c = 2`: `P₁ = {x, y}` and `y = x + v`. -/
structure PairData {rank : Nat} (boundary : PartitionBoundary rank) where
  two : signedMultiplicity boundary = 2
  x : Fiber rank (boundaryHeight boundary) 1
  y : Fiber rank (boundaryHeight boundary) 1
  v : Cycle rank
  ne : x ≠ y
  cover : ∀ base : Fiber rank (boundaryHeight boundary) 1, base = x ∨ base = y
  step : ∀ p, y.val p = x.val p + v.increment p

theorem pair_data {rank : Nat} (boundary : PartitionBoundary rank)
    (two : signedMultiplicity boundary = 2) : Nonempty (PairData boundary) := by
  obtain ⟨x, y, ne, cover⟩ := PairLaw.base_pair boundary two
  obtain ⟨walk⟩ := fullConnected_all_scales_of_BI HiveAlgorithm3.biConnected
    (boundaryHeight_rim boundary) 1 x y
  by_cases joined : ∃ v : Cycle rank, ∀ p, y.val p = x.val p + v.increment p
  · obtain ⟨v, step⟩ := joined
    exact ⟨⟨two, x, y, v, ne, cover, step⟩⟩
  · exfalso
    have stay : y = x := GrowthBary.walk_closed walk (P := fun z => z = x) (by
      intro a b hab ha
      have ha' : a = x := ha
      obtain ⟨c, hc⟩ := hab
      rcases cover b with hb | hb
      · exact hb
      · exfalso
        apply joined
        refine ⟨c, fun p => ?_⟩
        have hcp : b.val p = a.val p + c.increment p := congrFun hc p
        rw [hb, ha'] at hcp
        exact hcp) rfl
    exact ne stay.symm

/-! ## Stacks of lattice points in a plane -/

/-- `t·X + k·D + b·V`. -/
def pairCoord (X Dd V : Height) (t k b : Nat) : Height :=
  fun p => (t : Int) * X p + (k : Int) * Dd p + (b : Int) * V p

/-- The points `t·X + b·V`, `0 ≤ b ≤ t`. -/
def pairLine (X Dd V : Height) (t : Nat) : List Height :=
  (List.range (t + 1)).map (pairCoord X Dd V t 0)

/-- The points `t·X + k·D + b·V` with `2k + b ≤ t`. -/
def pairStackList (X Dd V : Height) : Nat → List Height
  | 0 => pairLine X Dd V 0
  | 1 => pairLine X Dd V 1
  | t + 2 => pairLine X Dd V (t + 2) ++
      (pairStackList X Dd V t).map (fun z p => 2 * X p + Dd p + z p)

/-- `⌊(t+2)²/4⌋`. -/
def pairStack : Nat → Nat
  | 0 => 1
  | 1 => 2
  | t + 2 => (t + 3) + pairStack t

theorem pairStack_closed : ∀ t, 4 * pairStack t + t % 2 = (t + 2) * (t + 2)
  | 0 => rfl
  | 1 => rfl
  | t + 2 => by
    have ih := pairStack_closed t
    have unfold : pairStack (t + 2) = t + 3 + pairStack t := rfl
    have sq : (t + 2 + 2) * (t + 2 + 2) = (t + 2) * (t + 2) + 4 * t + 12 := by
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    rw [unfold, sq]
    omega

theorem pairLine_length (X Dd V : Height) (t : Nat) : (pairLine X Dd V t).length = t + 1 := by
  simp only [pairLine, List.length_map, List.length_range]

theorem pairStackList_length (X Dd V : Height) :
    ∀ t, (pairStackList X Dd V t).length = pairStack t
  | 0 => by simp only [pairStackList, pairLine_length, pairStack]
  | 1 => by simp only [pairStackList, pairLine_length, pairStack]
  | t + 2 => by
    simp only [pairStackList, List.length_append, List.length_map, pairLine_length, pairStack,
      pairStackList_length X Dd V t] <;> omega

theorem pairCoord_inj {X Dd V : Height}
    (indep : ∀ i j : Int, (∀ p, i * Dd p = j * V p) → i = 0 ∧ j = 0)
    {t k b k' b' : Nat} (eq : pairCoord X Dd V t k b = pairCoord X Dd V t k' b') :
    k = k' ∧ b = b' := by
  have rel : ∀ p, ((k : Int) - k') * Dd p = ((b' : Int) - b) * V p := by
    intro p
    have h : (t : Int) * X p + (k : Int) * Dd p + (b : Int) * V p =
        (t : Int) * X p + (k' : Int) * Dd p + (b' : Int) * V p := congrFun eq p
    rw [Int.sub_mul, Int.sub_mul]
    omega
  have both := indep _ _ rel
  exact ⟨by omega, by omega⟩

theorem pairLine_nodup {X Dd V : Height}
    (indep : ∀ i j : Int, (∀ p, i * Dd p = j * V p) → i = 0 ∧ j = 0) (t : Nat) :
    (pairLine X Dd V t).Nodup :=
  List.pairwise_map.mpr (List.nodup_range.imp (fun ne eq => ne (pairCoord_inj indep eq).2))

theorem mem_pairLine {X Dd V : Height} {t : Nat} {z : Height} (mem : z ∈ pairLine X Dd V t) :
    ∃ b, b ≤ t ∧ z = pairCoord X Dd V t 0 b := by
  obtain ⟨b, hb, eq⟩ := List.mem_map.mp mem
  exact ⟨b, by have := List.mem_range.mp hb; omega, eq.symm⟩

theorem mem_pairStackList {X Dd V : Height} :
    ∀ (t : Nat) (z : Height), z ∈ pairStackList X Dd V t →
      ∃ k b, 2 * k + b ≤ t ∧ z = pairCoord X Dd V t k b
  | 0, z, mem => by
    simp only [pairStackList] at mem
    obtain ⟨b, hb, eq⟩ := mem_pairLine mem
    exact ⟨0, b, by omega, eq⟩
  | 1, z, mem => by
    simp only [pairStackList] at mem
    obtain ⟨b, hb, eq⟩ := mem_pairLine mem
    exact ⟨0, b, by omega, eq⟩
  | t + 2, z, mem => by
    simp only [pairStackList] at mem
    rcases List.mem_append.mp mem with inLine | inShift
    · obtain ⟨b, hb, eq⟩ := mem_pairLine inLine
      exact ⟨0, b, by omega, eq⟩
    · obtain ⟨z', hz', eq⟩ := List.mem_map.mp inShift
      obtain ⟨k, b, hkb, rfl⟩ := mem_pairStackList t z' hz'
      refine ⟨k + 1, b, by omega, ?_⟩
      rw [← eq]
      funext p
      simp only [pairCoord]
      push_cast
      simp only [Int.add_mul, Int.one_mul]
      omega

theorem pairStackList_nodup {X Dd V : Height}
    (indep : ∀ i j : Int, (∀ p, i * Dd p = j * V p) → i = 0 ∧ j = 0) :
    ∀ t, (pairStackList X Dd V t).Nodup
  | 0 => by
    simp only [pairStackList]
    exact pairLine_nodup indep 0
  | 1 => by
    simp only [pairStackList]
    exact pairLine_nodup indep 1
  | t + 2 => by
    simp only [pairStackList]
    apply List.pairwise_append.mpr
    refine ⟨pairLine_nodup indep (t + 2), ?_, ?_⟩
    · apply List.pairwise_map.mpr
      apply (pairStackList_nodup indep t).imp
      intro a b ne eq
      apply ne
      funext p
      have h : 2 * X p + Dd p + a p = 2 * X p + Dd p + b p := congrFun eq p
      omega
    · intro a inLine b inShift eq
      obtain ⟨j, _, rfl⟩ := mem_pairLine inLine
      obtain ⟨z', hz', rfl⟩ := List.mem_map.mp inShift
      obtain ⟨k, c, _, rfl⟩ := mem_pairStackList t z' hz'
      have same : pairCoord X Dd V (t + 2) 0 j = pairCoord X Dd V (t + 2) (k + 1) c := by
        rw [eq]
        funext p
        simp only [pairCoord]
        push_cast
        simp only [Int.add_mul, Int.one_mul]
        omega
      have := (pairCoord_inj indep same).1
      omega

theorem comb_nonneg {T K B RX RW RY : Int} (hK : 0 ≤ K) (hB : 0 ≤ B) (hT : 2 * K + B ≤ T)
    (hX : 0 ≤ RX) (hW : 0 ≤ RW) (hY : 0 ≤ RY) :
    0 ≤ T * RX + K * (RW - 2 * RX) + B * (RY - RX) := by
  have n1 := Int.mul_nonneg hK hW
  have n2 := Int.mul_nonneg (show 0 ≤ T - 2 * K - B by omega) hX
  have n3 := Int.mul_nonneg hB hY
  have e1 : K * (RW - 2 * RX) = K * RW - 2 * (K * RX) := by
    rw [Int.mul_sub, Int.mul_left_comm]
  have e2 : B * (RY - RX) = B * RY - B * RX := by
    rw [Int.mul_sub]
  have e3 : (T - 2 * K - B) * RX = T * RX - 2 * (K * RX) - B * RX := by
    rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc]
  rw [e1, e2]
  rw [e3] at n2
  omega

namespace PairData
variable {rank : Nat} {boundary : PartitionBoundary rank} (D : PairData boundary)

theorem v_secure : Secure D.x.val D.v :=
  (secure_iff_fiber_neighbor D.x D.v).mpr ⟨D.y, funext D.step⟩

theorem rev_secure : Secure D.y.val D.v.rev :=
  (secure_iff_fiber_neighbor D.y D.v.rev).mpr ⟨D.x, funext fun p => by
    show D.x.val p = D.y.val p + D.v.rev.increment p
    have := D.step p
    have := rev_at D.v p
    omega⟩

theorem secure_left {c : Cycle rank} (sec : Secure D.x.val c) : c = D.v := by
  obtain ⟨z, hz⟩ := (secure_iff_fiber_neighbor D.x c).mp sec
  rcases D.cover z with h | h
  · exfalso
    obtain ⟨p, hp⟩ := cycle_nonzero c
    have hzp : z.val p = D.x.val p + c.increment p := congrFun hz p
    rw [h] at hzp
    omega
  · apply Cycle.increment_injective
    funext p
    have hzp : z.val p = D.x.val p + c.increment p := congrFun hz p
    rw [h] at hzp
    have := D.step p
    omega

theorem secure_right {c : Cycle rank} (sec : Secure D.y.val c) : c = D.v.rev := by
  obtain ⟨z, hz⟩ := (secure_iff_fiber_neighbor D.y c).mp sec
  rcases D.cover z with h | h
  · apply Cycle.increment_injective
    funext p
    have hzp : z.val p = D.y.val p + c.increment p := congrFun hz p
    rw [h] at hzp
    have := D.step p
    have := rev_at D.v p
    omega
  · exfalso
    obtain ⟨p, hp⟩ := cycle_nonzero c
    have hzp : z.val p = D.y.val p + c.increment p := congrFun hz p
    rw [h] at hzp
    omega

/-- At `x` the only preserving cycle is `v`. -/
theorem preserving_left {c : Cycle rank} (pres : Preserving D.x.val c) : c = D.v :=
  D.secure_left (preserving_secure D.x.property.1
    (fun _ _ sa sb => Or.inl ((D.secure_left sa).trans (D.secure_left sb).symm)) pres)

/-- At `y` the only preserving cycle is `v.rev`. -/
theorem preserving_right {c : Cycle rank} (pres : Preserving D.y.val c) : c = D.v.rev :=
  D.secure_right (preserving_secure D.y.property.1
    (fun _ _ sa sb => Or.inl ((D.secure_right sa).trans (D.secure_right sb).symm)) pres)

/-! ## The line through `x` and `y` -/

theorem line_nonneg {t : Nat} {r : Int} (z : Fiber rank (boundaryHeight boundary) t)
    (hz : ∀ p, z.val p = (t : Int) * D.x.val p + r * D.v.increment p) : 0 ≤ r := by
  apply Classical.byContradiction
  intro neg
  have feas : Feasible rank (fun p => (t : Int) * D.x.val p + r * D.v.increment p) := by
    have good := z.property.1
    rwa [show z.val = (fun p => (t : Int) * D.x.val p + r * D.v.increment p) from funext hz]
      at good
  exact D.v.rev_ne (D.preserving_left (preserving_rev_of_neg feas (by omega)))

theorem line_le {t : Nat} {r : Int} (z : Fiber rank (boundaryHeight boundary) t)
    (hz : ∀ p, z.val p = (t : Int) * D.x.val p + r * D.v.increment p) : r ≤ t := by
  apply Classical.byContradiction
  intro big
  have feas : Feasible rank
      (fun p => (t : Int) * D.y.val p + ((t : Int) - r) * D.v.rev.increment p) := by
    have good := z.property.1
    have same : z.val =
        fun p => (t : Int) * D.y.val p + ((t : Int) - r) * D.v.rev.increment p := by
      funext p
      rw [hz p, D.step p, rev_at D.v p, Int.mul_add, Int.sub_mul, Int.mul_neg, Int.mul_neg]
      omega
    rwa [same] at good
  have pres := preserving_rev_of_neg feas (by omega)
  rw [Cycle.rev_rev] at pres
  exact D.v.rev_ne (D.preserving_right pres).symm

/-! ## A point off the line, and the quadratic stack -/

theorem off_segment (fails : ¬ ∀ scale, signedStretch boundary scale = scale + 1) :
    ∃ w : Fiber rank (boundaryHeight boundary) 2,
      w.val ≠ (fun p => 2 * D.x.val p) ∧ w.val ≠ (fun p => D.x.val p + D.y.val p) ∧
        w.val ≠ (fun p => 2 * D.y.val p) := by
  apply Classical.byContradiction
  intro none
  apply fails
  apply (PairLaw.pair_criterion boundary D.two).mpr
  have le := count_ge boundary 2
    [fun p => 2 * D.x.val p, fun p => D.x.val p + D.y.val p, fun p => 2 * D.y.val p]
    (fun z => by
      apply Classical.byContradiction
      intro out
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
      exact none ⟨z, out.1, out.2.1, out.2.2⟩)
  simp only [List.length_cons, List.length_nil] at le
  omega

theorem independent (w : Fiber rank (boundaryHeight boundary) 2)
    (off : w.val ≠ (fun p => 2 * D.x.val p) ∧ w.val ≠ (fun p => D.x.val p + D.y.val p) ∧
      w.val ≠ (fun p => 2 * D.y.val p))
    (i j : Int) (rel : ∀ p, i * (w.val p - 2 * D.x.val p) = j * D.v.increment p) :
    i = 0 ∧ j = 0 := by
  by_cases hi : i = 0
  · refine ⟨hi, ?_⟩
    obtain ⟨e, _, _, jump⟩ := D.v.increment_primitive
    have hs := rel e.src
    have hd := rel e.dst
    rw [hi, Int.zero_mul] at hs hd
    have diff : j * (D.v.increment e.dst - D.v.increment e.src) = 0 := by
      rw [Int.mul_sub]
      omega
    rcases jump with jump | jump <;> rw [jump] at diff <;> omega
  · exfalso
    obtain ⟨r, hr⟩ := line_coeff D.v hi rel
    have h2 : ∀ p, w.val p = 2 * D.x.val p + r * D.v.increment p := fun p => by
      have h1 : w.val p - 2 * D.x.val p = r * D.v.increment p := hr p
      omega
    have hw : ∀ p, w.val p = ((2 : Nat) : Int) * D.x.val p + r * D.v.increment p := h2
    have lo := D.line_nonneg w hw
    have up := D.line_le w hw
    have cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · exact off.1 (funext fun p => by
        show w.val p = 2 * D.x.val p
        have := h2 p
        omega)
    · exact off.2.1 (funext fun p => by
        show w.val p = D.x.val p + D.y.val p
        have := h2 p
        have := D.step p
        omega)
    · exact off.2.2 (funext fun p => by
        show w.val p = 2 * D.y.val p
        have := h2 p
        have := D.step p
        omega)

theorem realize (w : Fiber rank (boundaryHeight boundary) 2) {t k b : Nat}
    (le : 2 * k + b ≤ t) :
    ∃ z : Fiber rank (boundaryHeight boundary) t,
      z.val = pairCoord D.x.val (fun p => w.val p - 2 * D.x.val p) D.v.increment t k b := by
  refine ⟨⟨pairCoord D.x.val (fun p => w.val p - 2 * D.x.val p) D.v.increment t k b,
    ?_, ?_⟩, rfl⟩
  · intro e dom
    have rd : rh (fun p => w.val p - 2 * D.x.val p) e = rh w.val e - 2 * rh D.x.val e := by
      simp only [rh, slack]
      omega
    have rv : rh D.v.increment e = rh D.y.val e - rh D.x.val e := by
      simp only [rh, slack, D.step]
      omega
    have expand := rh_three (t : Int) (k : Int) (b : Int) D.x.val
      (fun p => w.val p - 2 * D.x.val p) D.v.increment e
    rw [rd, rv] at expand
    have goal : 0 ≤ (t : Int) * rh D.x.val e + (k : Int) * (rh w.val e - 2 * rh D.x.val e) +
        (b : Int) * (rh D.y.val e - rh D.x.val e) :=
      comb_nonneg (by omega) (by omega) (by omega) (D.x.property.1 e dom)
        (w.property.1 e dom) (D.y.property.1 e dom)
    rw [← expand] at goal
    exact goal
  · intro p out
    have ex := D.x.property.2 p out
    have ew := w.property.2 p out
    have zero := D.v.increment_boundary out
    simp only [scaled] at ex ew
    show (t : Int) * D.x.val p + (k : Int) * (w.val p - 2 * D.x.val p) +
      (b : Int) * D.v.increment p = scaled t (boundaryHeight boundary) p
    simp only [scaled]
    rw [ex, ew, zero]
    simp

theorem stack_le (w : Fiber rank (boundaryHeight boundary) 2)
    (indep : ∀ i j : Int, (∀ p, i * (w.val p - 2 * D.x.val p) = j * D.v.increment p) →
      i = 0 ∧ j = 0) (t : Nat) :
    pairStack t ≤ signedStretch boundary t := by
  have nd := pairStackList_nodup (X := D.x.val) (Dd := fun p => w.val p - 2 * D.x.val p)
    (V := D.v.increment) indep t
  have le := count_le boundary t _ nd (fun h mem => by
    obtain ⟨k, b, hkb, rfl⟩ := mem_pairStackList t h mem
    exact D.realize w hkb)
  rw [pairStackList_length] at le
  exact le

/-! ## The midpoint hive `x + y` -/

/-- The three hives `2x`, `x + y`, `2y` at scale two (as heights). -/
def OnSegment (z : Fiber rank (boundaryHeight boundary) 2) : Prop :=
  z.val = (fun p => D.x.val p + D.x.val p) ∨ z.val = (fun p => D.x.val p + D.y.val p) ∨
    z.val = (fun p => D.y.val p + D.y.val p)

theorem midpoint_of_law (law : ∀ scale, signedStretch boundary scale = scale + 1) :
    ∀ c : Cycle rank, Secure (sumHive D.x D.y).val c → c = D.v ∨ c = D.v.rev := by
  intro c sec
  obtain ⟨z, hz⟩ := (secure_iff_fiber_neighbor (sumHive D.x D.y) c).mp sec
  have three : D.OnSegment z := by
    apply Classical.byContradiction
    intro out
    simp only [OnSegment, not_or] at out
    have d3 : ([sumHive D.x D.x, sumHive D.x D.y, sumHive D.y D.y].map Subtype.val).Nodup :=
      List.pairwise_map.mpr ((PairLaw.sums_distinct D.ne).imp (fun ne eq => ne (Subtype.ext eq)))
    have nd : [z.val, (fun p => D.x.val p + D.x.val p), (fun p => D.x.val p + D.y.val p),
        (fun p => D.y.val p + D.y.val p)].Nodup := by
      refine List.nodup_cons.mpr ⟨?_, d3⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      intro h
      rcases h with h | h | h
      · exact out.1 h
      · exact out.2.1 h
      · exact out.2.2 h
    have le := count_le boundary 2 _ nd (fun h mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact ⟨z, rfl⟩
      · exact ⟨sumHive D.x D.x, rfl⟩
      · exact ⟨sumHive D.x D.y, rfl⟩
      · exact ⟨sumHive D.y D.y, rfl⟩)
    rw [law 2] at le
    simp only [List.length_cons, List.length_nil] at le
    omega
  rcases three with h | h | h
  · right
    apply Cycle.increment_injective
    funext p
    have h1 : z.val p = D.x.val p + D.y.val p + c.increment p := congrFun hz p
    have h2 : z.val p = D.x.val p + D.x.val p := congrFun h p
    have := D.step p
    have := rev_at D.v p
    omega
  · exfalso
    obtain ⟨p, hp⟩ := cycle_nonzero c
    have h1 : z.val p = D.x.val p + D.y.val p + c.increment p := congrFun hz p
    have h2 : z.val p = D.x.val p + D.y.val p := congrFun h p
    omega
  · left
    apply Cycle.increment_injective
    funext p
    have h1 : z.val p = D.x.val p + D.y.val p + c.increment p := congrFun hz p
    have h2 : z.val p = D.y.val p + D.y.val p := congrFun h p
    have := D.step p
    omega

theorem law_of_midpoint
    (only : ∀ c : Cycle rank, Secure (sumHive D.x D.y).val c → c = D.v ∨ c = D.v.rev) :
    ∀ scale, signedStretch boundary scale = scale + 1 := by
  apply (PairLaw.pair_criterion boundary D.two).mpr
  have closed : ∀ {a b : Fiber rank (boundaryHeight boundary) 2},
      SecureStep a b → D.OnSegment a → D.OnSegment b := by
    intro a b hab ha
    obtain ⟨c, hc⟩ := hab
    have sec : Secure a.val c := (secure_iff_fiber_neighbor a c).mpr ⟨b, hc⟩
    rcases ha with ha | ha | ha
    · have pres : Preserving D.x.val c := preserving_of_double (h := D.x.val) (by
        rw [← ha]
        exact sec)
      have cv := D.preserving_left pres
      apply Or.inr
      apply Or.inl
      funext p
      have h1 : b.val p = a.val p + c.increment p := congrFun hc p
      have h2 : a.val p = D.x.val p + D.x.val p := congrFun ha p
      rw [cv] at h1
      have := D.step p
      omega
    · have sec' : Secure (sumHive D.x D.y).val c := by
        show Secure (fun p => D.x.val p + D.y.val p) c
        rw [← ha]
        exact sec
      rcases only c sec' with cv | cv
      · apply Or.inr
        apply Or.inr
        funext p
        have h1 : b.val p = a.val p + c.increment p := congrFun hc p
        have h2 : a.val p = D.x.val p + D.y.val p := congrFun ha p
        rw [cv] at h1
        have := D.step p
        omega
      · apply Or.inl
        funext p
        have h1 : b.val p = a.val p + c.increment p := congrFun hc p
        have h2 : a.val p = D.x.val p + D.y.val p := congrFun ha p
        rw [cv] at h1
        have := D.step p
        have := rev_at D.v p
        omega
    · have pres : Preserving D.y.val c := preserving_of_double (h := D.y.val) (by
        rw [← ha]
        exact sec)
      have cv := D.preserving_right pres
      apply Or.inr
      apply Or.inl
      funext p
      have h1 : b.val p = a.val p + c.increment p := congrFun hc p
      have h2 : a.val p = D.y.val p + D.y.val p := congrFun ha p
      rw [cv] at h1
      have := D.step p
      have := rev_at D.v p
      omega
  have all : ∀ z : Fiber rank (boundaryHeight boundary) 2, D.OnSegment z := by
    intro z
    obtain ⟨walk⟩ := fullConnected_all_scales_of_BI HiveAlgorithm3.biConnected
      (boundaryHeight_rim boundary) 2 (sumHive D.x D.y) z
    exact GrowthBary.walk_closed walk closed (Or.inr (Or.inl rfl))
  have le := count_ge boundary 2
    [fun p => D.x.val p + D.x.val p, fun p => D.x.val p + D.y.val p,
      fun p => D.y.val p + D.y.val p]
    (fun z => by
      rcases all z with h | h | h <;> simp [h])
  simp only [List.length_cons, List.length_nil] at le
  omega

/-- **Midpoint criterion.** For `c = 2` the KTT law holds iff the midpoint hive `x + y`
has no secure cycle other than `± v`. -/
theorem midpoint_criterion : (∀ scale, signedStretch boundary scale = scale + 1) ↔
    ∀ c : Cycle rank, Secure (sumHive D.x D.y).val c → c = D.v ∨ c = D.v.rev :=
  ⟨D.midpoint_of_law, D.law_of_midpoint⟩

/-- **Visibility criterion.** The law holds iff every cycle secure at `x + y` is preserving
at one of the two base hives. -/
theorem visible_criterion : (∀ scale, signedStretch boundary scale = scale + 1) ↔
    ∀ c : Cycle rank, Secure (sumHive D.x D.y).val c →
      Preserving D.x.val c ∨ Preserving D.y.val c := by
  rw [D.midpoint_criterion]
  constructor
  · intro only c sec
    rcases only c sec with rfl | rfl
    · exact Or.inl (secure_preserving D.v_secure)
    · exact Or.inr (secure_preserving D.rev_secure)
  · intro vis c sec
    rcases vis c sec with pres | pres
    · exact Or.inl (D.preserving_left pres)
    · exact Or.inr (D.preserving_right pres)

end PairData

/-! ## Endpoints -/

/-- **Gap theorem for `c = 2`, every rank.** Either `f t = t + 1` at every scale, or
`f t ≥ ⌊(t+2)²/4⌋` at every scale. -/
theorem c2_gap {rank : Nat} (boundary : PartitionBoundary rank)
    (two : signedMultiplicity boundary = 2) :
    (∀ scale, signedStretch boundary scale = scale + 1) ∨
      ∀ scale, pairStack scale ≤ signedStretch boundary scale := by
  obtain ⟨D⟩ := pair_data boundary two
  by_cases law : ∀ scale, signedStretch boundary scale = scale + 1
  · exact Or.inl law
  · obtain ⟨w, off⟩ := D.off_segment law
    exact Or.inr (D.stack_le w (D.independent w off))

theorem c2_gap_quadratic {rank : Nat} (boundary : PartitionBoundary rank)
    (two : signedMultiplicity boundary = 2) :
    (∀ scale, signedStretch boundary scale = scale + 1) ∨
      ∀ scale, (scale + 2) * (scale + 2) ≤ 4 * signedStretch boundary scale + 1 := by
  rcases c2_gap boundary two with law | big
  · exact Or.inl law
  · refine Or.inr fun scale => ?_
    have h1 := big scale
    have h2 := pairStack_closed scale
    have h3 : scale % 2 ≤ 1 := by omega
    omega

/-- **Any single scale decides `c = 2`.** -/
theorem c2_any_scale {rank : Nat} (boundary : PartitionBoundary rank)
    (two : signedMultiplicity boundary = 2) :
    (∀ scale, signedStretch boundary scale = scale + 1) ↔
      ∃ scale, signedStretch boundary scale < pairStack scale := by
  constructor
  · intro law
    refine ⟨2, ?_⟩
    rw [law]
    decide
  · rintro ⟨scale, small⟩
    rcases c2_gap boundary two with law | big
    · exact law
    · exact absurd (big scale) (by omega)

/-- **The obstruction for `c = 2`.** If the law fails, some cycle is secure at the midpoint
hive `x + y` but preserving at neither base hive. -/
theorem c2_obstruction {rank : Nat} (boundary : PartitionBoundary rank)
    (two : signedMultiplicity boundary = 2)
    (fails : ¬ ∀ scale, signedStretch boundary scale = scale + 1) :
    ∃ x y : Fiber rank (boundaryHeight boundary) 1, ∃ v c : Cycle rank,
      (∀ base, base = x ∨ base = y) ∧ x ≠ y ∧ (∀ p, y.val p = x.val p + v.increment p) ∧
      Secure (sumHive x y).val c ∧ ¬ Preserving x.val c ∧ ¬ Preserving y.val c := by
  obtain ⟨D⟩ := pair_data boundary two
  apply Classical.byContradiction
  intro none
  apply fails
  apply D.visible_criterion.mpr
  intro c sec
  apply Classical.byContradiction
  intro inv
  simp only [not_or] at inv
  exact none ⟨D.x, D.y, D.v, c, D.cover, D.ne, D.step, sec, inv.1, inv.2⟩

end FlatsPair

#check @FlatsPair.c2_gap
#print axioms FlatsPair.c2_gap
#check @FlatsPair.c2_gap_quadratic
#print axioms FlatsPair.c2_gap_quadratic
#check @FlatsPair.c2_any_scale
#print axioms FlatsPair.c2_any_scale
#check @FlatsPair.c2_obstruction
#print axioms FlatsPair.c2_obstruction
#check @FlatsPair.PairData.visible_criterion
#print axioms FlatsPair.PairData.visible_criterion
