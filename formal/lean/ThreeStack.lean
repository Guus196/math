import PlaneThree

/-!
# Multiplicity three: one edge at scale three, and the stacked lower bound

Write `f t = EhrhartCells.signedStretch b t` and `T t = triangleCount t = (t+1)(t+2)/2`.
For every rank and every partition boundary with `signedMultiplicity b = 3`:

* `c3_two_laws_iff_no_edge_three`: the two laws hold **iff** there is no LR-graph edge at
  scale three from the centroid `x + y + z` of a noncollinear triple of scale-one integral
  hives to an integral hive off their plane. This is the scale-three form of the earlier
  scale-six edge criterion (`LeanPlane.c3_two_laws_iff_no_edge`).
* `c3_gap`: either the line law, or the triangle law, or `f t ≥ stackCount t` for every
  `t`, where `stackCount t = Σ_{k ≤ t/3} T (t - 3k)` (values 1, 3, 6, 11, 18, 27, 39, …).
* `c3_two_laws_iff_some_scale_three`: the two laws hold iff `f t ≤ T t` at one `t ≥ 3`.
* `c3_failure_cubic`: if the two laws fail then `t³ ≤ 18 f t` for every `t`.

The proofs use the one-sided split and the fixed-flat theorem of `PlaneThree`
(`secure_sums_of_fixed_flats`): if every secure step at the centroid stays in the plane,
each fixes the flat rhombi of the centroid, so every preserving cycle there is a sum of
parallel secure cycles. Nothing here assumes `f 3 ≤ 10`, a plane or growth bound,
polynomiality, or normality.
-/

namespace ThreeStack

open LeanPlane HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR EhrhartCells

/-! ## A step between two hives of the plane is parallel to it -/

theorem parallel_of_plane_step {x y z u w c : Height} {s : Nat}
    (hu : RatPlane x y z s u) (hw : RatPlane x y z s w) (eq : ∀ r, w r = u r + c r) :
    RatParallel x y z c := by
  obtain ⟨m, i, j, k, hm, sum, e⟩ := hw
  obtain ⟨m', i', j', k', hm', sum', e'⟩ := hu
  refine ⟨m * m', m' * j - m * j', m' * k - m * k', Int.mul_ne_zero hm hm', fun r => ?_⟩
  have e1 := e r
  have e2 := e' r
  rw [eq r] at e1
  have total : i = m * (s : Int) - j - k := by omega
  have total' : i' = m' * (s : Int) - j' - k' := by omega
  subst total total'
  have f1 := congrArg (m' * ·) e1
  have f2 := congrArg (m * ·) e2
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm] at f1 f2 ⊢
  omega

/-! ## The scale-three edge criterion -/

/-- The centroid `x + y + z` as an integral hive at scale three. -/
def centroidFiber {n h} (x y z : Fiber n h 1) : Fiber n h 3 := fiberAdd (fiberAdd x y) z

/-- An LR-graph edge at scale three from the centroid of a noncollinear triple of
scale-one integral hives to an integral hive off their rational plane. -/
def CentroidEdgeOffThree (n : Nat) (h : Height) : Prop :=
  ∃ (x y z : Fiber n h 1) (p q : Pt) (w : Fiber n h 3),
    determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0 ∧
    SecureStep (centroidFiber x y z) w ∧ ¬ RatPlane x.val y.val z.val 3 w.val

/-- Without such an edge every cycle secure at the centroid is parallel. -/
theorem secure_parallel_of_no_edge {n h} (none : ¬ CentroidEdgeOffThree n h)
    (x y z : Fiber n h 1) {p q : Pt}
    (nz : determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0)
    {move : Cycle n} (sec : Secure (centroidHeight x.val y.val z.val) move) :
    RatParallel x.val y.val z.val move.increment := by
  obtain ⟨w, eq⟩ := (secure_iff_fiber_neighbor (centroidFiber x y z) move).mp sec
  have plane : RatPlane x.val y.val z.val 3 w.val := by
    apply Classical.byContradiction
    intro off
    exact none ⟨x, y, z, p, q, w, nz, ⟨move, eq⟩, off⟩
  exact parallel_of_plane_step (centroid_plane x y z) plane (fun r => congrFun eq r)

/-- **Tangency from the scale-three edge condition.** If no secure step at the centroid
leaves the plane, every preserving cycle at the centroid is parallel. The proof goes
through the fixed-flat theorem: parallel secure steps fix the flat rhombi of the
centroid, so every preserving cycle is a sum of them. -/
theorem tangent_of_no_edge_three {n h} (none : ¬ CentroidEdgeOffThree n h) :
    CentroidTangent n h := by
  intro x y z p q nz c pres
  have fixed : ∀ move : Cycle n, Secure (centroidHeight x.val y.val z.val) move →
      FixesFlats (centroidHeight x.val y.val z.val) move := by
    intro move secure seg dom flat
    have parallel := secure_parallel_of_no_edge none x y z nz secure
    have plane := plane_add_parallel (centroid_plane x y z) parallel
    have tight := tight_of_plane x.property.1 y.property.1 z.property.1 plane dom flat
    change rh (fun site => centroidHeight x.val y.val z.val site + move.increment site) seg = 0
      at tight
    simp only [rh, slack] at flat tight ⊢
    omega
  obtain ⟨_, steps, good, sum⟩ :=
    secure_sums_of_fixed_flats (centroid_feasible x y z) fixed c pres
  have all : ∀ a ∈ steps, RatParallel x.val y.val z.val a.increment := fun a mem =>
    secure_parallel_of_no_edge none x y z nz (good a mem)
  have same : c.increment = fun r => (steps.map fun a => a.increment r).sum := funext sum
  rw [same]
  exact parallel_list steps all

/-- An edge off the plane at scale three is an eleventh hive at scale three. -/
theorem edge_three_count {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (edge : CentroidEdgeOffThree n h) :
    10 < signedStretch b 3 := by
  obtain ⟨x, y, z, p, q, w, nz, _, off⟩ := edge
  have lt := off_plane_count rim x y z nz w off
  have ten : triangleCount 3 = 10 := by decide
  omega

/-- **Scale-three edge criterion**, arbitrary rank. -/
theorem c3_two_laws_iff_no_edge_three {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3) :
    ((∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t)) ↔
      ¬ CentroidEdgeOffThree n (HiveLRArrays.boundaryHeight b) := by
  constructor
  · intro laws edge
    have big := edge_three_count (HiveLRArrays.boundaryHeight_rim b) edge
    have small := (c3_two_laws_iff_three b three).mp laws
    omega
  · intro none
    exact c3_two_laws_of_tangent b three (tangent_of_no_edge_three none)

/-! ## The stacked lattice points -/

/-- `stackCount t = Σ_{k ≤ t/3} T (t - 3k)`. -/
def stackCount : Nat → Nat
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | t + 3 => triangleCount (t + 3) + stackCount t

/-- Index set `(k, i, j, l)` with `3k + i + j + l = t`. -/
abbrev Stack (t : Nat) :=
  { v : Nat × Nat × Nat × Nat // 3 * v.1 + v.2.1 + v.2.2.1 + v.2.2.2 = t }

theorem sum_count {α β : Type} {a b : Nat} (ca : HasCount α a) (cb : HasCount β b) :
    HasCount (α ⊕ β) (a + b) := by
  obtain ⟨xs, xd, xa, xl⟩ := ca
  obtain ⟨ys, yd, ya, yl⟩ := cb
  refine ⟨xs.map Sum.inl ++ ys.map Sum.inr, ?_, ?_, ?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (xd.imp (fun ne eq => ne (Sum.inl.inj eq))),
      List.pairwise_map.mpr (yd.imp (fun ne eq => ne (Sum.inr.inj eq))), ?_⟩
    intro u hu v hv eq
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv
    cases eq
  · intro s
    cases s with
    | inl x => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x, xa x, rfl⟩))
    | inr y => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨y, ya y, rfl⟩))
  · simp only [List.length_append, List.length_map, xl, yl]

/-- The bottom layer `k = 0`. -/
def layerBottom {t : Nat} (s : Triple t) : Stack t :=
  ⟨(0, s.val), by
    show 3 * 0 + s.val.1 + s.val.2.1 + s.val.2.2 = t
    have := s.property
    omega⟩

/-- One layer up. -/
def layerUp {t : Nat} (v : Stack t) : Stack (t + 3) :=
  ⟨(v.val.1 + 1, v.val.2), by
    show 3 * (v.val.1 + 1) + v.val.2.1 + v.val.2.2.1 + v.val.2.2.2 = t + 3
    have := v.property
    omega⟩

theorem low_stack_count {t : Nat} (low : t < 3) : HasCount (Stack t) (triangleCount t) := by
  apply count_of_bijection layerBottom
  · intro s s' eq
    exact Subtype.ext (Prod.mk.inj (congrArg Subtype.val eq)).2
  · intro u
    obtain ⟨⟨k, ijl⟩, prop⟩ := u
    have prop' : 3 * k + ijl.1 + ijl.2.1 + ijl.2.2 = t := prop
    have zero : k = 0 := by omega
    subst zero
    exact ⟨⟨ijl, by omega⟩, rfl⟩
  · exact triple_count t

def stackSplit {t : Nat} : Triple (t + 3) ⊕ Stack t → Stack (t + 3)
  | Sum.inl s => layerBottom s
  | Sum.inr v => layerUp v

theorem stack_count : ∀ t, HasCount (Stack t) (stackCount t)
  | 0 => low_stack_count (by decide)
  | 1 => low_stack_count (by decide)
  | 2 => low_stack_count (by decide)
  | t + 3 => by
    show HasCount (Stack (t + 3)) (triangleCount (t + 3) + stackCount t)
    apply count_of_bijection stackSplit
    · intro a a' eq
      cases a with
      | inl s =>
        cases a' with
        | inl s' =>
          exact congrArg Sum.inl (Subtype.ext (Prod.mk.inj (congrArg Subtype.val eq)).2)
        | inr v' =>
          have first := (Prod.mk.inj (congrArg Subtype.val eq)).1
          change 0 = v'.val.1 + 1 at first
          omega
      | inr v =>
        cases a' with
        | inl s' =>
          have first := (Prod.mk.inj (congrArg Subtype.val eq)).1
          change v.val.1 + 1 = 0 at first
          omega
        | inr v' =>
          have pair := Prod.mk.inj (congrArg Subtype.val eq)
          have first : v.val.1 + 1 = v'.val.1 + 1 := pair.1
          have rest : v.val.2 = v'.val.2 := pair.2
          have same : v.val.1 = v'.val.1 := by omega
          exact congrArg Sum.inr (Subtype.ext (Prod.ext same rest))
    · intro u
      obtain ⟨⟨k, ijl⟩, prop⟩ := u
      have prop' : 3 * k + ijl.1 + ijl.2.1 + ijl.2.2 = t + 3 := prop
      cases k with
      | zero => exact ⟨Sum.inl ⟨ijl, by omega⟩, rfl⟩
      | succ k => exact ⟨Sum.inr ⟨(k, ijl), by
          show 3 * k + ijl.1 + ijl.2.1 + ijl.2.2 = t
          omega⟩, rfl⟩
    · exact sum_count (triple_count (t + 3)) (stack_count t)

/-! ## Stacked hives -/

theorem rh_stack (x y z w : Height) (a b c d : Int) (e : Segment) :
    rh (fun p => a * x p + b * y p + c * z p + d * w p) e =
      a * rh x e + b * rh y e + c * rh z e + d * rh w e := by
  simp only [rh, slack, Int.mul_sub, Int.mul_add]
  omega

/-- The hive `i x + j y + l z + k w` for `(k, i, j, l)`. -/
def stackHeight (x y z w : Height) (v : Nat × Nat × Nat × Nat) : Height :=
  fun p => (v.2.1 : Int) * x p + (v.2.2.1 : Int) * y p + (v.2.2.2 : Int) * z p + (v.1 : Int) * w p

def stackPoint {n h t} (x y z : Fiber n h 1) (w : Fiber n h 3) (v : Stack t) : Fiber n h t :=
  ⟨stackHeight x.val y.val z.val w.val v.val, by
    intro e dom
    unfold stackHeight
    rw [rh_stack]
    have := Int.mul_nonneg (Int.ofNat_nonneg v.val.2.1) (x.property.1 e dom)
    have := Int.mul_nonneg (Int.ofNat_nonneg v.val.2.2.1) (y.property.1 e dom)
    have := Int.mul_nonneg (Int.ofNat_nonneg v.val.2.2.2) (z.property.1 e dom)
    have := Int.mul_nonneg (Int.ofNat_nonneg v.val.1) (w.property.1 e dom)
    omega, by
    intro p rim
    have ex := x.property.2 p rim
    have ey := y.property.2 p rim
    have ez := z.property.2 p rim
    have ew := w.property.2 p rim
    simp only [scaled] at ex ey ez ew ⊢
    unfold stackHeight
    rw [ex, ey, ez, ew]
    have total : (t : Int) = v.val.2.1 + v.val.2.2.1 + v.val.2.2.2 + 3 * v.val.1 := by
      have := v.property
      omega
    rw [total]
    simp only [Int.add_mul, Int.natCast_one, Int.one_mul]
    rw [Int.mul_left_comm (v.val.1 : Int) ((3 : Nat) : Int) (h p), Int.mul_assoc]
    omega⟩

theorem stack_injective {n h t} {x y z : Fiber n h 1} {w : Fiber n h 3} {p q : Pt}
    (nz : determinant (difference y.val x.val) (difference z.val x.val) p q ≠ 0)
    (off : ¬ RatPlane x.val y.val z.val 3 w.val) :
    ∀ ⦃v v' : Stack t⦄, stackPoint x y z w v = stackPoint x y z w v' → v = v' := by
  intro v v' eq
  obtain ⟨⟨k, i, j, l⟩, hv⟩ := v
  obtain ⟨⟨k', i', j', l'⟩, hv'⟩ := v'
  have pt (r : Pt) : (i : Int) * x.val r + j * y.val r + l * z.val r + k * w.val r =
      (i' : Int) * x.val r + j' * y.val r + l' * z.val r + k' * w.val r :=
    congrFun (congrArg Subtype.val eq) r
  have hv1 : 3 * k + i + j + l = t := hv
  have hv2 : 3 * k' + i' + j' + l' = t := hv'
  by_cases hk : k = k'
  · subst hk
    have same : combination (difference y.val x.val) (difference z.val x.val) j l =
        combination (difference y.val x.val) (difference z.val x.val) j' l' := by
      funext r
      have e := pt r
      have hi : (i : Int) = i' + j' + l' - j - l := by omega
      simp only [combination, difference, Int.mul_sub]
      rw [hi] at e
      simp only [Int.add_mul, Int.sub_mul] at e
      omega
    obtain ⟨hj, hl⟩ := independent_of_minor nz same
    have hj' : j = j' := by omega
    have hl' : l = l' := by omega
    have hi' : i = i' := by omega
    subst hj' hl' hi'
    rfl
  · exfalso
    apply off
    refine ⟨(k : Int) - k', (i' : Int) - i, (j' : Int) - j, (l' : Int) - l, by omega, by omega,
      fun r => ?_⟩
    have e := pt r
    simp only [Int.sub_mul]
    omega

/-- **Stacked lower bound.** One integral hive off the plane at scale three gives
`stackCount t` distinct integral hives at every scale `t`. -/
theorem stack_lower {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (edge : CentroidEdgeOffThree n h) (t : Nat) :
    stackCount t ≤ signedStretch b t := by
  obtain ⟨x, y, z, p, q, w, nz, _, off⟩ := edge
  exact count_le_of_injection (stackPoint x y z w (t := t)) (stack_injective nz off)
    (stack_count t) ((littlewood_richardson_hives rim).hiveCount t)

/-! ## Consequences at multiplicity three -/

/-- **Gap theorem.** The line law, the triangle law, or the stacked lower bound at
every scale. -/
theorem c3_gap {n : Nat} (b : PartitionBoundary n) (three : signedMultiplicity b = 3) :
    (∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t) ∨
      ∀ t, stackCount t ≤ signedStretch b t := by
  by_cases laws : (∀ t, signedStretch b t = lineCount t) ∨
      (∀ t, signedStretch b t = triangleCount t)
  · rcases laws with l | r
    · exact Or.inl l
    · exact Or.inr (Or.inl r)
  · right
    right
    have edge : CentroidEdgeOffThree n (HiveLRArrays.boundaryHeight b) := by
      apply Classical.byContradiction
      intro none
      exact laws ((c3_two_laws_iff_no_edge_three b three).mpr none)
    exact stack_lower (HiveLRArrays.boundaryHeight_rim b) edge

theorem stack_pos : ∀ t, 1 ≤ stackCount t
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | t + 3 => by
    show 1 ≤ triangleCount (t + 3) + stackCount t
    have := stack_pos t
    omega

theorem triangle_lt_stack {t : Nat} (le : 3 ≤ t) : triangleCount t < stackCount t := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm 3 s]
  show triangleCount (s + 3) < triangleCount (s + 3) + stackCount s
  have := stack_pos s
  omega

theorem stack_values :
    stackCount 3 = 11 ∧ stackCount 4 = 18 ∧ stackCount 5 = 27 ∧ stackCount 6 = 39 := by
  decide

/-- One scale `t ≥ 3` with at most `T t` hives decides the two laws. -/
theorem c3_two_laws_iff_some_scale_three {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3) :
    ((∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t)) ↔
      ∃ t, 3 ≤ t ∧ signedStretch b t ≤ triangleCount t := by
  constructor
  · rintro (l | r)
    · refine ⟨3, by decide, ?_⟩
      rw [l 3]
      decide
    · exact ⟨3, by decide, by rw [r 3]; exact Nat.le_refl _⟩
  · rintro ⟨t, le, small⟩
    rcases c3_gap b three with l | r | stack
    · exact Or.inl l
    · exact Or.inr r
    · have := stack t
      have := triangle_lt_stack le
      omega

theorem stack_cubic : ∀ t, t * t * t ≤ 18 * stackCount t
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | t + 3 => by
    show (t + 3) * (t + 3) * (t + 3) ≤ 18 * (triangleCount (t + 3) + stackCount t)
    have ih := stack_cubic t
    have tri := twice_triangle_count (t + 3)
    have s1 : (t + 3) * (t + 3) = t * t + 6 * t + 9 := by
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    have s2 : (t * t + 6 * t + 9) * (t + 3) = t * t * t + 9 * (t * t) + 27 * t + 27 := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_assoc 6 t t,
        Nat.mul_assoc 6 t 3, Nat.mul_comm (t * t) 3]
      omega
    have e1 : (t + 3) * (t + 3) * (t + 3) = t * t * t + 9 * (t * t) + 27 * t + 27 := by
      rw [s1, s2]
    have e2 : (t + 3 + 1) * (t + 3 + 2) = t * t + 9 * t + 20 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm]
      omega
    omega

/-- If the two laws fail, the stretched coefficient grows at least cubically. -/
theorem c3_failure_cubic {n : Nat} (b : PartitionBoundary n) (three : signedMultiplicity b = 3)
    (fails : ¬ ((∀ t, signedStretch b t = lineCount t) ∨
      (∀ t, signedStretch b t = triangleCount t))) (t : Nat) :
    t * t * t ≤ 18 * signedStretch b t := by
  rcases c3_gap b three with l | r | stack
  · exact absurd (Or.inl l) fails
  · exact absurd (Or.inr r) fails
  · have := stack t
    have := stack_cubic t
    omega

end ThreeStack

#print axioms ThreeStack.parallel_of_plane_step
#print axioms ThreeStack.tangent_of_no_edge_three
#print axioms ThreeStack.c3_two_laws_iff_no_edge_three
#print axioms ThreeStack.stack_count
#print axioms ThreeStack.stack_injective
#print axioms ThreeStack.stack_lower
#print axioms ThreeStack.c3_gap
#print axioms ThreeStack.c3_two_laws_iff_some_scale_three
#print axioms ThreeStack.c3_failure_cubic
#print ThreeStack.stackCount
#print ThreeStack.CentroidEdgeOffThree
#print EhrhartCells.signedStretch
#print GeneralLR.signedMultiplicity
#check @ThreeStack.c3_two_laws_iff_no_edge_three
#check @ThreeStack.c3_gap
#check @ThreeStack.c3_two_laws_iff_some_scale_three
#check @ThreeStack.c3_failure_cubic
#check @ThreeStack.stack_lower
