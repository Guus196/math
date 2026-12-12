import LRIntegration

/-!
# Arbitrary-rank Schur stretching as a bounded integer pattern

For a partition boundary `b` of arbitrary rank `n` let `f t = signedStretch b t`, the
Littlewood–Richardson coefficient of the `t`-fold stretched triple, identified with the
integral hives with rim `t · boundaryHeight b` by the all-rank library.

Fix a base hive `h₀` at scale one (it exists when `f 1 ≥ 1`) and a list `v₁, …, v_m` of
honeycomb cycles that contains every cycle used by a secure step at any scale.

* `represent` (connectivity). Every hive at scale `t` is `t h₀ + Σ x_j v_j` with `x ∈ ℤ^m`.
* `latticeHive` (converse). `t h₀ + Σ x_j v_j` is a hive at scale `t` as soon as every
  rhombus inequality `A_e · x ≤ t · rh h₀ e` holds, where `A_e = (-rh v_j e)_j`.
* `fiber_rigid`, `fiber_ext` (rigidity from a finite fibre). A height with zero rim and zero
  rhombi vanishes, so a hive is determined by its rhombus values. No geometric input is
  used: otherwise `h₀ + k d` would give infinitely many hives at scale one.
* `increment_rh_small`. Every rhombus value of a cycle increment lies in `[-2, 2]`.
* `patternOf`, `pattern_count`. Rows are compressed to the distinct vectors `a ∈ {-2,…,2}^m`
  that occur, each with the tightest bound `b_a = min rh h₀ e` over its rhombi. At every
  scale the hives correspond bijectively to the distinct attained vectors `(a · x)_a` of
  feasible `x`, so they are counted without multiplicity.
* `schur_stretch_pattern`. The main bridge: for every `b` with `f 1 ≥ 1` and every list of
  cycles closed under steps there is a pattern with `m` columns, at most `5^m` rows, all rows
  in `{-2,…,2}^m`, whose attained-vector count is `f t` at every scale `t`.
-/

namespace LeanCycles

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays

/-! ## Integer vectors as lists -/

/-- `vdot a x = Σ a_j x_j`, truncated to the shorter list. -/
def vdot : List Int → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, x :: xs => a * x + vdot as xs

theorem vdot_replicate_zero : ∀ (as : List Int) (m : Nat), vdot as (List.replicate m 0) = 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: as, m + 1 => by
      simp only [List.replicate_succ, vdot, vdot_replicate_zero as m, Int.mul_zero, Int.add_zero]

/-- The integer combination `Σ x_j v_j` of heights, pointwise. -/
def vcombo (vs : List Height) (xs : List Int) : Height := fun p => vdot (vs.map fun v => v p) xs

theorem vcombo_cons (v : Height) (vs : List Height) (x : Int) (xs : List Int) (p : Pt) :
    vcombo (v :: vs) (x :: xs) p = v p * x + vcombo vs xs p := rfl

theorem vcombo_zero (vs : List Height) (p : Pt) :
    vcombo vs (List.replicate vs.length 0) p = 0 :=
  vdot_replicate_zero _ _

theorem vcombo_vanish : ∀ (vs : List Height) (xs : List Int) (p : Pt),
    (∀ v ∈ vs, v p = 0) → vcombo vs xs p = 0
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | v :: vs, x :: xs, p, zero => by
      rw [vcombo_cons, zero v (by simp), vcombo_vanish vs xs p (fun w hw => zero w (by simp [hw]))]
      simp

/-- Adding a listed height to a combination is again a combination. -/
theorem vcombo_add_mem {v : Height} : ∀ {vs : List Height} {xs : List Int}, v ∈ vs →
    xs.length = vs.length →
    ∃ ys : List Int, ys.length = vs.length ∧ ∀ p, vcombo vs ys p = vcombo vs xs p + v p
  | [], _, mem, _ => by simp at mem
  | _ :: _, [], _, len => by simp at len
  | w :: ws, x :: xs, mem, len => by
      rcases List.mem_cons.mp mem with rfl | mem'
      · refine ⟨(x + 1) :: xs, by simpa using len, fun p => ?_⟩
        rw [vcombo_cons, vcombo_cons, Int.mul_add, Int.mul_one]
        omega
      · obtain ⟨ys, hl, hy⟩ := vcombo_add_mem mem' (by simpa using len)
        refine ⟨x :: ys, by simpa using hl, fun p => ?_⟩
        rw [vcombo_cons, vcombo_cons, hy p]
        omega

/-! ## Rhombus values are linear -/

theorem rh_lin (a b : Int) (g k : Height) (e : Segment) :
    rh (fun p => a * g p + b * k p) e = a * rh g e + b * rh k e := by
  simp only [rh, slack, Int.mul_sub, Int.mul_add]
  omega

theorem rh_sub (g k : Height) (e : Segment) :
    rh (fun p => g p - k p) e = rh g e - rh k e := by
  simp only [rh, slack]
  omega

theorem rh_scaled_eq (t : Nat) (g : Height) (e : Segment) :
    rh (scaled t g) e = (t : Int) * rh g e := by
  have lin := rh_lin (t : Int) 0 g g e
  simp only [Int.zero_mul, Int.add_zero] at lin
  exact lin

theorem rh_vcombo : ∀ (vs : List Height) (xs : List Int) (e : Segment),
    rh (vcombo vs xs) e = vdot (vs.map fun v => rh v e) xs
  | [], _, _ => by simp [rh, slack, vcombo, vdot]
  | _ :: _, [], _ => by simp [rh, slack, vcombo, vdot]
  | v :: vs, x :: xs, e => by
      have ih := rh_vcombo vs xs e
      show rh (vcombo (v :: vs) (x :: xs)) e = rh v e * x + vdot (vs.map fun v => rh v e) xs
      rw [← ih]
      simp only [rh, slack, vcombo_cons, Int.sub_mul, Int.add_mul]
      omega

/-- The row of a rhombus: `A_e = (-rh v_j e)_j`. -/
def rhRow (vs : List Height) (e : Segment) : List Int := vs.map fun v => - rh v e

theorem vdot_neg_map : ∀ (vs : List Height) (xs : List Int) (e : Segment),
    vdot (vs.map fun v => - rh v e) xs = - vdot (vs.map fun v => rh v e) xs
  | [], _, _ => by simp [vdot]
  | _ :: _, [], _ => by simp [vdot]
  | v :: vs, x :: xs, e => by
      show -rh v e * x + vdot (vs.map fun v => - rh v e) xs =
        -(rh v e * x + vdot (vs.map fun v => rh v e) xs)
      rw [vdot_neg_map vs xs e, Int.neg_mul]
      omega

/-- The lattice point `t h₀ + Σ x_j v_j`. -/
def latticePoint (t : Nat) (base : Height) (vs : List Height) (xs : List Int) : Height :=
  fun p => (t : Int) * base p + vcombo vs xs p

theorem rh_latticePoint (t : Nat) (base : Height) (vs : List Height) (xs : List Int)
    (e : Segment) :
    rh (latticePoint t base vs xs) e = (t : Int) * rh base e - vdot (rhRow vs e) xs := by
  have lin := rh_lin (t : Int) 1 base (vcombo vs xs) e
  simp only [Int.one_mul] at lin
  have neg := vdot_neg_map vs xs e
  have comb := rh_vcombo vs xs e
  show rh (fun p => (t : Int) * base p + vcombo vs xs p) e = _
  rw [lin, comb]
  show _ = _ - vdot (vs.map fun v => - rh v e) xs
  rw [neg]
  omega

/-! ## Hives as lattice points -/

/-- The scaled base hive `t h₀`. -/
def scaledBase {n : Nat} {h : Height} (t : Nat) (h0 : Fiber n h 1) : Fiber n h t :=
  ⟨scaled t h0.val, fun e dom => by
      rw [rh_scaled_eq]
      exact Int.mul_nonneg (by omega) (h0.property.1 e dom),
    fun p out => by
      have r := h0.property.2 p out
      simp only [scaled] at r ⊢
      rw [r]
      simp⟩

/-- Converse direction: a combination satisfying every rhombus inequality is a hive. -/
def latticeHive {n : Nat} {h : Height} {t : Nat} (h0 : Fiber n h 1) (vs : List Height)
    (xs : List Int) (rim : ∀ v ∈ vs, ∀ p, ¬ Interior n p → v p = 0)
    (feas : ∀ e, DomainRhombus (Inside n) e → vdot (rhRow vs e) xs ≤ (t : Int) * rh h0.val e) :
    Fiber n h t :=
  ⟨latticePoint t h0.val vs xs, fun e dom => by
      rw [rh_latticePoint]
      have := feas e dom
      omega,
    fun p out => by
      have z := vcombo_vanish vs xs p (fun v hv => rim v hv p out)
      have r := (scaledBase t h0).property.2 p out
      simp only [latticePoint, z, Int.add_zero]
      exact r⟩

theorem walk_preserves {V : Type} {R : V → V → Prop} {x y : V} (walk : Walk R x y)
    {P : V → Prop} (closed : ∀ {a b}, R a b → P a → P b) (start : P x) : P y := by
  induction walk with
  | nil => exact start
  | cons edge _ ih => exact ih (closed edge start)

/-- Connectivity: every hive at scale `t` is `t h₀ + Σ x_j v_j`, provided the list
contains the increment of every secure step at that scale. -/
theorem represent {n : Nat} {h : Height} {t : Nat} (h0 : Fiber n h 1) (vs : List Height)
    (connected : FullConnected n h t)
    (closed : ∀ (x y : Fiber n h t) (c : Cycle n),
      y.val = (fun p => x.val p + c.increment p) → c.increment ∈ vs)
    (y : Fiber n h t) :
    ∃ xs : List Int, xs.length = vs.length ∧ y.val = latticePoint t h0.val vs xs := by
  obtain ⟨walk⟩ := connected (scaledBase t h0) y
  refine walk_preserves walk
    (P := fun z => ∃ xs : List Int, xs.length = vs.length ∧ z.val = latticePoint t h0.val vs xs)
    ?_ ?_
  · intro a b step hyp
    obtain ⟨xs, len, eq⟩ := hyp
    obtain ⟨c, hc⟩ := step
    obtain ⟨ys, ylen, hy⟩ := vcombo_add_mem (closed a b c hc) len
    refine ⟨ys, ylen, funext fun p => ?_⟩
    have ep := congrFun eq p
    have cp := congrFun hc p
    simp only [latticePoint] at ep ⊢
    rw [cp, ep, hy p]
    omega
  · refine ⟨List.replicate vs.length 0, by simp, funext fun p => ?_⟩
    show (t : Int) * h0.val p = (t : Int) * h0.val p + vcombo vs (List.replicate vs.length 0) p
    rw [vcombo_zero, Int.add_zero]

/-! ## Rigidity from a finite fibre -/

theorem length_le_of_nodup_subset {α : Type} [DecidableEq α]
    {xs ys : List α} (distinct : xs.Nodup) (subset : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    have present : x ∈ ys := subset (by simp)
    have rest : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (subset (List.mem_cons_of_mem _ hy))
    have less := ih tail rest
    have shorter := List.length_erase_of_mem present
    have positive : 0 < ys.length := List.length_pos_of_mem present
    simp only [List.length_cons]
    omega

/-- A height with zero rim and zero rhombus values vanishes, as soon as the fibre at scale
one is finite and nonempty: otherwise `h₀ + k d`, `k ∈ ℕ`, are infinitely many hives. -/
theorem fiber_rigid {n : Nat} {h : Height} {c : Nat} (count : HasCount (Fiber n h 1) c)
    (h0 : Fiber n h 1) {d : Height} (rim : ∀ p, ¬ Interior n p → d p = 0)
    (flat : ∀ e, DomainRhombus (Inside n) e → rh d e = 0) (p : Pt) : d p = 0 := by
  classical
  apply Classical.byContradiction
  intro nz
  let F : Nat → Fiber n h 1 := fun k =>
    ⟨fun q => 1 * h0.val q + (k : Int) * d q,
     fun e dom => by
       rw [rh_lin, flat e dom]
       have := h0.property.1 e dom
       omega,
     fun q out => by
       show 1 * h0.val q + (k : Int) * d q = scaled 1 h q
       rw [rim q out, Int.mul_zero, Int.add_zero, Int.one_mul]
       exact h0.property.2 q out⟩
  have inj : ∀ ⦃a b : Nat⦄, F a = F b → a = b := by
    intro a b eq
    have pt : 1 * h0.val p + (a : Int) * d p = 1 * h0.val p + (b : Int) * d p :=
      congrFun (congrArg Subtype.val eq) p
    have diff : ((a : Int) - b) * d p = 0 := by
      rw [Int.sub_mul]
      omega
    rcases Int.mul_eq_zero.mp diff with z | z
    · omega
    · exact absurd z nz
  obtain ⟨xs, _, all, len⟩ := count
  have range : (List.range (c + 1)).Nodup := List.nodup_range
  have nodup : ((List.range (c + 1)).map F).Nodup :=
    List.pairwise_map.mpr (range.imp (fun ne eq => ne (inj eq)))
  have le := length_le_of_nodup_subset nodup (fun z _ => all z)
  simp only [List.length_map, List.length_range] at le
  omega

/-- A hive is determined by its rhombus values. -/
theorem fiber_ext {n : Nat} {h : Height} {c t : Nat} (count : HasCount (Fiber n h 1) c)
    (h0 : Fiber n h 1) {y z : Fiber n h t}
    (same : ∀ e, DomainRhombus (Inside n) e → rh y.val e = rh z.val e) : y = z := by
  apply Subtype.ext
  funext p
  have zero : y.val p - z.val p = 0 := fiber_rigid count h0 (d := fun q => y.val q - z.val q)
    (fun q out => by
      show y.val q - z.val q = 0
      rw [y.property.2 q out, z.property.2 q out, Int.sub_self])
    (fun e dom => by rw [rh_sub, same e dom, Int.sub_self]) p
  omega

/-! ## Rhombus values of cycle increments lie in `[-2, 2]` -/

theorem increment_jump {n : Nat} (c : Cycle n) (e : Segment) :
    -1 ≤ c.increment e.dst - c.increment e.src ∧ c.increment e.dst - c.increment e.src ≤ 1 := by
  refine Quotient.inductionOn c ?_
  intro A
  have flow : LocalThroughputs n A.val A.val.subdivide.increment := by
    intro e src dst
    rw [← A.val.suppress_subdivide, A.val.subdivide.suppression_flux]
    exact A.val.subdivide.canonical_throughputs n e src dst
  have real := finite_extension A.property flow e
  have bound : -1 ≤ A.val.flux e ∧ A.val.flux e ≤ 1 := by
    by_cases h1 : A.val.seen (minusFace e) (plusFace e) <;>
      by_cases h2 : A.val.seen (plusFace e) (minusFace e) <;>
      simp [ProjectedCycle.flux, h1, h2]
  show -1 ≤ (extendHeight n A.val.subdivide.increment e.dst - A.val.subdivide.increment (0,0)) -
        (extendHeight n A.val.subdivide.increment e.src - A.val.subdivide.increment (0,0)) ∧
      (extendHeight n A.val.subdivide.increment e.dst - A.val.subdivide.increment (0,0)) -
        (extendHeight n A.val.subdivide.increment e.src - A.val.subdivide.increment (0,0)) ≤ 1
  omega

theorem increment_rh_small {n : Nat} (c : Cycle n) (e : Segment) :
    -2 ≤ rh c.increment e ∧ rh c.increment e ≤ 2 := by
  obtain ⟨⟨i, j⟩, a⟩ := e
  cases a
  · have h1 := increment_jump c ⟨(i, j), Axis.north⟩
    have h2 := increment_jump c ⟨(i + 1, j - 1), Axis.north⟩
    simp only [rh, slack, Segment.src, Segment.dst, Segment.tips, neighbor,
      Int.sub_add_cancel] at h1 h2 ⊢
    omega
  · have h1 := increment_jump c ⟨(i, j), Axis.east⟩
    have h2 := increment_jump c ⟨(i - 1, j + 1), Axis.east⟩
    simp only [rh, slack, Segment.src, Segment.dst, Segment.tips, neighbor,
      Int.sub_add_cancel] at h1 h2 ⊢
    omega
  · have h1 := increment_jump c ⟨(i, j), Axis.east⟩
    have h2 := increment_jump c ⟨(i, j + 1), Axis.east⟩
    simp only [rh, slack, Segment.src, Segment.dst, Segment.tips, neighbor,
      Int.sub_add_cancel] at h1 h2 ⊢
    omega

/-! ## Bounded patterns -/

/-- All integer lists of length `m` with entries in `[-2, 2]`. -/
def signBox : Nat → List (List Int)
  | 0 => [[]]
  | m + 1 =>
    (signBox m).map ((-2) :: ·) ++ (signBox m).map ((-1) :: ·) ++ (signBox m).map (0 :: ·) ++
      (signBox m).map (1 :: ·) ++ (signBox m).map (2 :: ·)

theorem signBox_length : ∀ m, (signBox m).length = 5 ^ m
  | 0 => rfl
  | m + 1 => by
      simp only [signBox, List.length_append, List.length_map, signBox_length m, Nat.pow_succ]
      omega

theorem mem_signBox : ∀ {m : Nat} {a : List Int}, a.length = m →
    (∀ z ∈ a, -2 ≤ z ∧ z ≤ 2) → a ∈ signBox m
  | 0, [], _, _ => by simp [signBox]
  | 0, _ :: _, len, _ => by simp at len
  | _ + 1, [], len, _ => by simp at len
  | m + 1, z :: a, len, bd => by
      have ha : a ∈ signBox m :=
        mem_signBox (by simpa using len) (fun w hw => bd w (by simp [hw]))
      have hz := bd z (by simp)
      have cases : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by omega
      simp only [signBox, List.mem_append, List.mem_map]
      rcases cases with rfl | rfl | rfl | rfl | rfl <;> simp [ha]

/-- A bounded pattern: `dim` columns and rows `(a, b_a)`, read as `a · x ≤ t b_a`. -/
structure Pattern where
  dim : Nat
  rows : List (List Int × Nat)

def Pattern.Feasible (P : Pattern) (t : Nat) (xs : List Int) : Prop :=
  ∀ r ∈ P.rows, vdot r.1 xs ≤ (t : Int) * (r.2 : Int)

/-- Distinct attained vectors `(a · x)_a` over feasible integer points `x` at scale `t`. -/
def Pattern.Values (P : Pattern) (t : Nat) : Type :=
  { w : List Int // ∃ xs : List Int, xs.length = P.dim ∧ P.Feasible t xs ∧
      w = P.rows.map fun r => vdot r.1 xs }

theorem exists_least : ∀ (N : Nat) {Q : Nat → Prop} (k : Nat), k ≤ N → Q k →
    ∃ m, Q m ∧ ∀ j, Q j → m ≤ j
  | 0, _, k, hk, qk => ⟨k, qk, fun _ _ => by omega⟩
  | N + 1, Q, k, hk, qk => by
      classical
      by_cases lower : ∃ j, j < k ∧ Q j
      · obtain ⟨j, hj, qj⟩ := lower
        exact exists_least N j (by omega) qj
      · exact ⟨k, qk, fun j qj => Nat.le_of_not_lt (fun lt => lower ⟨j, lt, qj⟩)⟩

/-- Some rhombus `e` has row `a` and base slack `k = rh h₀ e`. -/
def RowSlack (n : Nat) (base : Height) (vs : List Height) (a : List Int) (k : Nat) : Prop :=
  ∃ e, DomainRhombus (Inside n) e ∧ rhRow vs e = a ∧ rh base e = (k : Int)

/-- The tightest bound of a row. -/
noncomputable def tightest (n : Nat) (base : Height) (vs : List Height) (a : List Int) : Nat := by
  classical
  exact if hk : ∃ k, RowSlack n base vs a k then
    Classical.choose (exists_least (Classical.choose hk) (Q := RowSlack n base vs a)
      (Classical.choose hk) (Nat.le_refl _) (Classical.choose_spec hk))
  else 0

theorem tightest_spec {n : Nat} {base : Height} {vs : List Height} {a : List Int}
    (hk : ∃ k, RowSlack n base vs a k) :
    RowSlack n base vs a (tightest n base vs a) ∧
      ∀ j, RowSlack n base vs a j → tightest n base vs a ≤ j := by
  classical
  unfold tightest
  rw [dif_pos hk]
  exact Classical.choose_spec (exists_least (Classical.choose hk) (Q := RowSlack n base vs a)
    (Classical.choose hk) (Nat.le_refl _) (Classical.choose_spec hk))

/-- The pattern of a base hive and a list of heights: the distinct rows that occur, each
with its tightest bound. -/
noncomputable def patternOf (n : Nat) (base : Height) (vs : List Height) : Pattern := by
  classical
  exact { dim := vs.length
          rows := ((signBox vs.length).filter fun a => decide (∃ k, RowSlack n base vs a k)).map
            fun a => (a, tightest n base vs a) }

theorem pattern_row_attained {n : Nat} {base : Height} {vs : List Height}
    {r : List Int × Nat} (mem : r ∈ (patternOf n base vs).rows) : RowSlack n base vs r.1 r.2 := by
  classical
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
  exact (tightest_spec (of_decide_eq_true (List.mem_filter.mp ha).2)).1

theorem pattern_rows_in_box {n : Nat} {base : Height} {vs : List Height}
    {r : List Int × Nat} (mem : r ∈ (patternOf n base vs).rows) : r.1 ∈ signBox vs.length := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
  exact (List.mem_filter.mp ha).1

theorem pattern_dim (n : Nat) (base : Height) (vs : List Height) :
    (patternOf n base vs).dim = vs.length := rfl

theorem pattern_size (n : Nat) (base : Height) (vs : List Height) :
    (patternOf n base vs).rows.length ≤ 5 ^ vs.length := by
  classical
  show (List.map _ (List.filter _ (signBox vs.length))).length ≤ _
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (signBox_length _))

theorem pattern_row_covers {n : Nat} {base : Height} {vs : List Height}
    (feasible : Feasible n base)
    (small : ∀ v ∈ vs, ∀ e, DomainRhombus (Inside n) e → -2 ≤ rh v e ∧ rh v e ≤ 2)
    {e : Segment} (dom : DomainRhombus (Inside n) e) :
    ∃ r ∈ (patternOf n base vs).rows, r.1 = rhRow vs e ∧ (r.2 : Int) ≤ rh base e := by
  classical
  have nonneg := feasible e dom
  have slackE : RowSlack n base vs (rhRow vs e) (rh base e).toNat :=
    ⟨e, dom, rfl, by omega⟩
  have inBox : rhRow vs e ∈ signBox vs.length := by
    apply mem_signBox (by simp [rhRow])
    intro z hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
    have := small v hv e dom
    omega
  refine ⟨(rhRow vs e, tightest n base vs (rhRow vs e)), ?_, rfl, ?_⟩
  · exact List.mem_map.mpr ⟨rhRow vs e,
      List.mem_filter.mpr ⟨inBox, decide_eq_true ⟨_, slackE⟩⟩, rfl⟩
  · have le := (tightest_spec ⟨_, slackE⟩).2 _ slackE
    show ((tightest n base vs (rhRow vs e) : Nat) : Int) ≤ rh base e
    omega

theorem map_eq_at {α β : Type} {f g : α → β} : ∀ {l : List α}, l.map f = l.map g →
    ∀ {x : α}, x ∈ l → f x = g x
  | [], _, _, mem => by simp at mem
  | _ :: _, eq, _, mem => by
      simp only [List.map_cons, List.cons.injEq] at eq
      rcases List.mem_cons.mp mem with rfl | mem'
      · exact eq.1
      · exact map_eq_at eq.2 mem'

theorem map_congr_at {α β : Type} {f g : α → β} : ∀ {l : List α},
    (∀ x ∈ l, f x = g x) → l.map f = l.map g
  | [], _ => rfl
  | a :: l, same => by
      have head := same a (by simp)
      have tail : l.map f = l.map g :=
        map_congr_at (fun x hx => same x (List.mem_cons_of_mem _ hx))
      rw [List.map_cons, List.map_cons, head, tail]

/-- At every scale the hives correspond bijectively to the distinct attained vectors of the
compressed pattern. -/
theorem pattern_count {n : Nat} {h : Height} {c t N : Nat}
    (count1 : HasCount (Fiber n h 1) c) (h0 : Fiber n h 1) (vs : List Height)
    (connected : FullConnected n h t)
    (closed : ∀ (x y : Fiber n h t) (c : Cycle n),
      y.val = (fun p => x.val p + c.increment p) → c.increment ∈ vs)
    (rim : ∀ v ∈ vs, ∀ p, ¬ Interior n p → v p = 0)
    (small : ∀ v ∈ vs, ∀ e, DomainRhombus (Inside n) e → -2 ≤ rh v e ∧ rh v e ≤ 2)
    (countT : HasCount (Fiber n h t) N) :
    HasCount ((patternOf n h0.val vs).Values t) N := by
  classical
  have rep := represent h0 vs connected closed
  let coords : Fiber n h t → List Int := fun y => Classical.choose (rep y)
  have coordsSpec (y : Fiber n h t) :
      (coords y).length = vs.length ∧ y.val = latticePoint t h0.val vs (coords y) :=
    Classical.choose_spec (rep y)
  have rowValue (y : Fiber n h t) (e : Segment) :
      vdot (rhRow vs e) (coords y) = (t : Int) * rh h0.val e - rh y.val e := by
    have := rh_latticePoint t h0.val vs (coords y) e
    rw [← (coordsSpec y).2] at this
    omega
  have feasP (y : Fiber n h t) : (patternOf n h0.val vs).Feasible t (coords y) := by
    intro r mem
    obtain ⟨e, dom, hrow, hslack⟩ := pattern_row_attained mem
    rw [← hrow, rowValue, ← hslack]
    have := y.property.1 e dom
    omega
  let f : Fiber n h t → (patternOf n h0.val vs).Values t := fun y =>
    ⟨(patternOf n h0.val vs).rows.map fun r => vdot r.1 (coords y),
      coords y, (coordsSpec y).1, feasP y, rfl⟩
  refine count_of_bijection f ?_ ?_ countT
  · intro y z eq
    have lists : (patternOf n h0.val vs).rows.map (fun r => vdot r.1 (coords y)) =
        (patternOf n h0.val vs).rows.map (fun r => vdot r.1 (coords z)) :=
      congrArg Subtype.val eq
    apply fiber_ext count1 h0
    intro e dom
    obtain ⟨r, mem, hrow, _⟩ := pattern_row_covers h0.property.1 small dom
    have same : vdot r.1 (coords y) = vdot r.1 (coords z) := map_eq_at lists mem
    rw [hrow, rowValue, rowValue] at same
    omega
  · intro w
    obtain ⟨w, xs, _, feas, rfl⟩ := w
    have rhFeas : ∀ e, DomainRhombus (Inside n) e →
        vdot (rhRow vs e) xs ≤ (t : Int) * rh h0.val e := by
      intro e dom
      obtain ⟨r, mem, hrow, hle⟩ := pattern_row_covers h0.property.1 small dom
      have rowBound := feas r mem
      rw [hrow] at rowBound
      have scaledLe := Int.mul_le_mul_of_nonneg_left hle (show (0 : Int) ≤ t by omega)
      omega
    let y : Fiber n h t := latticeHive h0 vs xs rim rhFeas
    refine ⟨y, Subtype.ext ?_⟩
    show (patternOf n h0.val vs).rows.map (fun r => vdot r.1 (coords y)) =
      (patternOf n h0.val vs).rows.map (fun r => vdot r.1 xs)
    apply map_congr_at
    intro r mem
    obtain ⟨e, _, hrow, _⟩ := pattern_row_attained mem
    show vdot r.1 (coords y) = vdot r.1 xs
    rw [← hrow, rowValue]
    have := rh_latticePoint t h0.val vs xs e
    show (t : Int) * rh h0.val e - rh (latticePoint t h0.val vs xs) e = vdot (rhRow vs e) xs
    omega

/-! ## The bridge for actual Schur stretching -/

theorem base_hive {n : Nat} {h : Height} {c : Nat} (count : HasCount (Fiber n h 1) c)
    (pos : 1 ≤ c) : Nonempty (Fiber n h 1) := by
  obtain ⟨xs, _, _, len⟩ := count
  cases xs with
  | nil => simp at len; omega
  | cons x _ => exact ⟨x⟩

/-- **Bridge.** Let `b` be a partition boundary of arbitrary rank with `f 1 ≥ 1`, and let
`vs` be any list of honeycomb cycles containing every cycle of a secure step at every
scale. There is a pattern with `vs.length` columns, at most `5 ^ vs.length` rows, every row
in `{-2,…,2}^m`, whose number of distinct attained vectors at scale `t` is `f t` for every
`t`. -/
theorem schur_stretch_pattern {n : Nat} (b : PartitionBoundary n)
    (base : 1 ≤ signedStretch b 1) (vs : List (Cycle n))
    (closed : ∀ (t : Nat) (x y : Fiber n (boundaryHeight b) t) (c : Cycle n),
      y.val = (fun p => x.val p + c.increment p) → c ∈ vs) :
    ∃ P : Pattern, P.dim = vs.length ∧ P.rows.length ≤ 5 ^ P.dim ∧
      (∀ r ∈ P.rows, r.1 ∈ signBox P.dim) ∧
      ∀ t : Nat, HasCount (P.Values t) (signedStretch b t) := by
  classical
  have rim := boundaryHeight_rim b
  have model := littlewood_richardson_hives rim
  have count1 : HasCount (Fiber n (boundaryHeight b) 1) (signedStretch b 1) := model.hiveCount 1
  obtain ⟨h0⟩ := base_hive count1 base
  have conn := fullConnected_all_scales_of_BI HiveAlgorithm3.biConnected rim
  have dimEq : (patternOf n h0.val (vs.map Cycle.increment)).dim = vs.length := by
    rw [pattern_dim, List.length_map]
  refine ⟨patternOf n h0.val (vs.map Cycle.increment), dimEq, ?_, ?_, ?_⟩
  · rw [dimEq]
    have := pattern_size n h0.val (vs.map Cycle.increment)
    rw [List.length_map] at this
    exact this
  · intro r mem
    have := pattern_rows_in_box mem
    rw [List.length_map] at this
    rw [dimEq]
    exact this
  · intro t
    have countT : HasCount (Fiber n (boundaryHeight b) t) (signedStretch b t) := model.hiveCount t
    exact pattern_count count1 h0 (vs.map Cycle.increment) (conn t)
      (fun x y c hc => List.mem_map.mpr ⟨c, closed t x y c hc, rfl⟩)
      (fun v hv p out => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
        exact c.increment_boundary out)
      (fun v hv e _ => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
        exact increment_rh_small c e)
      countT

/-! ## Finitely many cycles, hence an unconditional bridge -/

/-- Segments with base in `[0, n]²`; every rhombus of the triangle is among them. -/
def gridSegments (n : Nat) : List Segment :=
  (List.range (n + 1)).flatMap fun (i : Nat) => (List.range (n + 1)).flatMap fun (j : Nat) =>
    [⟨((i : Int), (j : Int)), Axis.east⟩, ⟨((i : Int), (j : Int)), Axis.north⟩,
      ⟨((i : Int), (j : Int)), Axis.diag⟩]

theorem domain_in_grid {n : Nat} {e : Segment} (dom : DomainRhombus (Inside n) e) :
    e ∈ gridSegments n := by
  obtain ⟨⟨i, j⟩, a⟩ := e
  have bounds : 0 ≤ i ∧ i ≤ n ∧ 0 ≤ j ∧ j ≤ n := by
    cases a <;>
      simp only [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at dom <;>
      omega
  obtain ⟨i0, iN, j0, jN⟩ := bounds
  simp only [gridSegments, List.mem_flatMap, List.mem_range]
  refine ⟨i.toNat, by omega, j.toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg i0, Int.toNat_of_nonneg j0]
  cases a <;> simp

/-- Rhombus values on the grid. -/
def signature (n : Nat) (v : Height) : List Int := (gridSegments n).map fun e => rh v e

theorem signature_mem_box {n : Nat} (c : Cycle n) :
    signature n c.increment ∈ signBox (gridSegments n).length := by
  apply mem_signBox (by simp [signature])
  intro z hz
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hz
  exact increment_rh_small c e

/-- Two cycles with the same rhombus values coincide (rigidity from a finite fibre). -/
theorem cycle_of_signature {n : Nat} {h : Height} {k : Nat} (count : HasCount (Fiber n h 1) k)
    (h0 : Fiber n h 1) {a b : Cycle n} (same : signature n a.increment = signature n b.increment) :
    a = b := by
  apply Cycle.increment_injective
  funext p
  have lists : (gridSegments n).map (fun e => rh a.increment e) =
      (gridSegments n).map (fun e => rh b.increment e) := same
  have zero : a.increment p - b.increment p = 0 :=
    fiber_rigid count h0 (d := fun q => a.increment q - b.increment q)
      (fun q out => by
        show a.increment q - b.increment q = 0
        rw [a.increment_boundary out, b.increment_boundary out, Int.sub_self])
      (fun e dom => by
        rw [rh_sub]
        have eq : rh a.increment e = rh b.increment e := map_eq_at lists (domain_in_grid dom)
        omega) p
  omega

/-- One representative cycle per attained signature. -/
noncomputable def allCycles (n : Nat) : List (Cycle n) := by
  classical
  exact (signBox (gridSegments n).length).filterMap fun s =>
    if found : ∃ c : Cycle n, signature n c.increment = s then some (Classical.choose found)
    else none

theorem mem_allCycles {n : Nat} {h : Height} {k : Nat} (count : HasCount (Fiber n h 1) k)
    (h0 : Fiber n h 1) (c : Cycle n) : c ∈ allCycles n := by
  classical
  unfold allCycles
  apply List.mem_filterMap.mpr
  refine ⟨signature n c.increment, signature_mem_box c, ?_⟩
  dsimp only
  split
  · next found => rw [cycle_of_signature count h0 (Classical.choose_spec found)]
  · next missing => exact absurd ⟨c, rfl⟩ missing

/-- Duplicate-free copy of a list. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ dedup xs then dedup xs else x :: dedup xs

theorem mem_dedup {α : Type} [DecidableEq α] {x : α} : ∀ {l : List α}, x ∈ dedup l ↔ x ∈ l
  | [] => by simp [dedup]
  | y :: ys => by
      have ih : x ∈ dedup ys ↔ x ∈ ys := mem_dedup
      by_cases hy : y ∈ dedup ys
      · simp only [dedup, if_pos hy, ih, List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (rfl | mem)
          · exact ih.mp hy
          · exact mem
      · simp only [dedup, if_neg hy, List.mem_cons, ih]

theorem nodup_dedup {α : Type} [DecidableEq α] : ∀ (l : List α), (dedup l).Nodup
  | [] => List.nodup_nil
  | y :: ys => by
      by_cases hy : y ∈ dedup ys
      · simp only [dedup, if_pos hy]
        exact nodup_dedup ys
      · simp only [dedup, if_neg hy]
        exact List.nodup_cons.mpr ⟨hy, nodup_dedup ys⟩

/-- A cycle occurs if it is the increment of a secure step at some scale. -/
def StepCycle {n : Nat} (h : Height) (c : Cycle n) : Prop :=
  ∃ (t : Nat) (x y : Fiber n h t), y.val = fun p => x.val p + c.increment p

/-- The distinct cycles that occur in secure steps at any scale. -/
noncomputable def stepCycles (n : Nat) (h : Height) : List (Cycle n) := by
  classical
  exact dedup ((allCycles n).filter fun c => decide (StepCycle h c))

theorem stepCycles_spec {n : Nat} {h : Height} {k : Nat} (count : HasCount (Fiber n h 1) k)
    (h0 : Fiber n h 1) : (stepCycles n h).Nodup ∧ ∀ c, c ∈ stepCycles n h ↔ StepCycle h c := by
  classical
  refine ⟨nodup_dedup _, fun c => ?_⟩
  unfold stepCycles
  rw [mem_dedup, List.mem_filter]
  constructor
  · intro mem
    exact of_decide_eq_true mem.2
  · intro step
    exact ⟨mem_allCycles count h0 c, decide_eq_true step⟩

/-- **Unconditional bridge.** For every partition boundary `b` of arbitrary rank with
`f 1 ≥ 1` let `v₁, …, v_m` be the distinct cycles occurring in secure steps at any scale.
This list is finite, and there is a pattern with `m` columns, at most `5^m` rows in
`{-2,…,2}^m`, whose number of distinct attained vectors at scale `t` is
`f t = c^{tν}_{tλ,tμ}` for every `t`. -/
theorem schur_stretch_pattern_steps {n : Nat} (b : PartitionBoundary n)
    (base : 1 ≤ signedStretch b 1) :
    ∃ vs : List (Cycle n), vs.Nodup ∧ (∀ c, c ∈ vs ↔ StepCycle (boundaryHeight b) c) ∧
      ∃ P : Pattern, P.dim = vs.length ∧ P.rows.length ≤ 5 ^ P.dim ∧
        (∀ r ∈ P.rows, r.1 ∈ signBox P.dim) ∧
        ∀ t : Nat, HasCount (P.Values t) (signedStretch b t) := by
  have rim := boundaryHeight_rim b
  have model := littlewood_richardson_hives rim
  have count1 : HasCount (Fiber n (boundaryHeight b) 1) (signedStretch b 1) := model.hiveCount 1
  obtain ⟨h0⟩ := base_hive count1 base
  obtain ⟨nodup, spec⟩ := stepCycles_spec count1 h0
  refine ⟨stepCycles n (boundaryHeight b), nodup, spec, ?_⟩
  exact schur_stretch_pattern b base _ (fun t x y c hc => (spec c).mpr ⟨t, x, y, hc⟩)

/-! ## Adapter to the lean-dickson endpoint shape

`overnight/lean-dickson/interface.md` (module `LatticeLaws`, draft of 11 December) counts the
distinct vectors `y = A x` with `y ≤ t b` for an `r × m` integer matrix `A`. The definitions
below copy its statement shapes. `dot` is `Σ_j a_j x_j` over `Fin m`, written by recursion on
`m`; joining the two modules needs only that this agrees with `LatticeLaws.dot`. -/

namespace DicksonShape

abbrev Vec (r : Nat) := Fin r → Int

def CountOf {α : Type} (P : α → Prop) (k : Nat) : Prop :=
  ∃ l : List α, l.Nodup ∧ (∀ x, P x ↔ x ∈ l) ∧ l.length = k

def Feas {r : Nat} (L : Vec r → Prop) (b : Fin r → Nat) (t : Nat) (y : Vec r) : Prop :=
  L y ∧ ∀ i, y i ≤ ((t * b i : Nat) : Int)

def dotN : (m : Nat) → (Fin m → Int) → (Fin m → Int) → Int
  | 0, _, _ => 0
  | m + 1, a, x => a 0 * x 0 + dotN m (fun j => a j.succ) (fun j => x j.succ)

def dot {m : Nat} (a x : Fin m → Int) : Int := dotN m a x

def image {m r : Nat} (A : Fin r → Fin m → Int) (y : Vec r) : Prop :=
  ∃ x : Fin m → Int, ∀ i, y i = dot (A i) x

end DicksonShape

def listOf : (m : Nat) → (Fin m → Int) → List Int
  | 0, _ => []
  | m + 1, x => x 0 :: listOf m (fun j => x j.succ)

theorem listOf_length : ∀ (m : Nat) (x : Fin m → Int), (listOf m x).length = m
  | 0, _ => rfl
  | m + 1, x => by simp [listOf, listOf_length m]

theorem dotN_eq_vdot : ∀ (m : Nat) (a x : Fin m → Int),
    DicksonShape.dotN m a x = vdot (listOf m a) (listOf m x)
  | 0, _, _ => rfl
  | m + 1, a, x => by
      simp only [DicksonShape.dotN, listOf, vdot, dotN_eq_vdot m]

def vecOf (m : Nat) (a : List Int) : Fin m → Int := fun j => a.getD j 0

theorem listOf_vecOf : ∀ (m : Nat) (a : List Int), a.length = m → listOf m (vecOf m a) = a
  | 0, [], _ => rfl
  | 0, _ :: _, len => by simp at len
  | _ + 1, [], len => by simp at len
  | m + 1, a0 :: as, len => by
      have ih := listOf_vecOf m as (by simpa using len)
      exact congrArg (a0 :: ·) ih

private theorem cons_ok {m : Nat} {z : Int} {b : List Int} (hz : -2 ≤ z ∧ z ≤ 2)
    (hb : b.length = m ∧ ∀ w ∈ b, -2 ≤ w ∧ w ≤ 2) :
    (z :: b).length = m + 1 ∧ ∀ w ∈ z :: b, -2 ≤ w ∧ w ≤ 2 := by
  refine ⟨by simp [hb.1], fun w hw => ?_⟩
  rcases List.mem_cons.mp hw with rfl | hw'
  · exact hz
  · exact hb.2 w hw'

theorem of_mem_signBox : ∀ {m : Nat} {a : List Int}, a ∈ signBox m →
    a.length = m ∧ ∀ z ∈ a, -2 ≤ z ∧ z ≤ 2
  | 0, a, mem => by
      simp only [signBox, List.mem_singleton] at mem
      subst mem
      simp
  | m + 1, _, mem => by
      simp only [signBox, List.mem_append, List.mem_map] at mem
      rcases mem with ((((⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩) |
        ⟨b, hb, rfl⟩)
      · exact cons_ok (by omega) (of_mem_signBox hb)
      · exact cons_ok (by omega) (of_mem_signBox hb)
      · exact cons_ok (by omega) (of_mem_signBox hb)
      · exact cons_ok (by omega) (of_mem_signBox hb)
      · exact cons_ok (by omega) (of_mem_signBox hb)

theorem getD_small : ∀ (l : List Int), (∀ z ∈ l, -2 ≤ z ∧ z ≤ 2) →
    ∀ j : Nat, -2 ≤ l.getD j 0 ∧ l.getD j 0 ≤ 2
  | [], _, _ => by simp
  | z :: _, bd, 0 => by
      rw [List.getD_cons_zero]
      exact bd z (by simp)
  | _ :: l, bd, j + 1 => by
      rw [List.getD_cons_succ]
      exact getD_small l (fun w hw => bd w (by simp [hw])) j

/-- The matrix and bound vector of a pattern. -/
def Pattern.matrix (P : Pattern) : Fin P.rows.length → Fin P.dim → Int :=
  fun i => vecOf P.dim (P.rows[i]).1

def Pattern.bound (P : Pattern) : Fin P.rows.length → Nat := fun i => (P.rows[i]).2

/-- Counting distinct attained vectors of a pattern is counting in the lean-dickson shape. -/
theorem pattern_countOf (P : Pattern) (wf : ∀ r ∈ P.rows, r.1.length = P.dim) {t k : Nat}
    (count : HasCount (P.Values t) k) :
    DicksonShape.CountOf (DicksonShape.Feas (DicksonShape.image P.matrix) P.bound t) k := by
  classical
  obtain ⟨ws, nodup, all, len⟩ := count
  let xsOf : P.Values t → List Int := fun w => Classical.choose w.property
  have xsSpec (w : P.Values t) : (xsOf w).length = P.dim ∧ P.Feasible t (xsOf w) ∧
      w.val = P.rows.map (fun r => vdot r.1 (xsOf w)) := Classical.choose_spec w.property
  let toVec : P.Values t → DicksonShape.Vec P.rows.length :=
    fun w i => vdot (P.rows[i]).1 (xsOf w)
  have rowLen (i : Fin P.rows.length) : (P.rows[i]).1.length = P.dim :=
    wf _ (List.getElem_mem i.isLt)
  have rowDot (i : Fin P.rows.length) (xs : List Int) (lx : xs.length = P.dim) :
      DicksonShape.dot (P.matrix i) (vecOf P.dim xs) = vdot (P.rows[i]).1 xs := by
    show DicksonShape.dotN P.dim (vecOf P.dim (P.rows[i]).1) (vecOf P.dim xs) = _
    rw [dotN_eq_vdot, listOf_vecOf _ _ (rowLen i), listOf_vecOf _ _ lx]
  refine ⟨ws.map toVec, ?_, ?_, by simp [len]⟩
  · apply List.pairwise_map.mpr
    apply nodup.imp
    intro w1 w2 ne eq
    apply ne
    apply Subtype.ext
    rw [(xsSpec w1).2.2, (xsSpec w2).2.2]
    apply map_congr_at
    intro r mem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    exact congrFun eq ⟨i, hi⟩
  · intro y
    constructor
    · rintro ⟨⟨x, hx⟩, bound⟩
      have lx : (listOf P.dim x).length = P.dim := listOf_length _ _
      have val (i : Fin P.rows.length) : y i = vdot (P.rows[i]).1 (listOf P.dim x) := by
        rw [hx i]
        show DicksonShape.dotN P.dim (vecOf P.dim (P.rows[i]).1) x = _
        rw [dotN_eq_vdot, listOf_vecOf _ _ (rowLen i)]
      have feas : P.Feasible t (listOf P.dim x) := by
        intro r mem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
        have := bound ⟨i, hi⟩
        rw [val ⟨i, hi⟩, Int.natCast_mul] at this
        exact this
      let w : P.Values t :=
        ⟨P.rows.map fun r => vdot r.1 (listOf P.dim x), listOf P.dim x, lx, feas, rfl⟩
      refine List.mem_map.mpr ⟨w, all w, funext fun i => ?_⟩
      show vdot (P.rows[i]).1 (xsOf w) = y i
      rw [val i]
      have same : P.rows.map (fun r => vdot r.1 (listOf P.dim x)) =
          P.rows.map (fun r => vdot r.1 (xsOf w)) := (xsSpec w).2.2
      exact (map_eq_at same (List.getElem_mem i.isLt)).symm
    · intro mem
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp mem
      refine ⟨⟨vecOf P.dim (xsOf w), fun i => (rowDot i _ (xsSpec w).1).symm⟩, fun i => ?_⟩
      have := (xsSpec w).2.1 _ (List.getElem_mem i.isLt)
      rw [Int.natCast_mul]
      exact this

/-- **Bridge in the lean-dickson endpoint shape.** For every partition boundary `b` of
arbitrary rank with `f 1 ≥ 1` let `vs` be the distinct cycles occurring in secure steps at
any scale, `m = |vs|`. There are `r ≤ 5^m`, an `r × m` matrix `A` with entries in `[-2, 2]`
and `bd : Fin r → ℕ` such that at every scale `t` exactly `f t = c^{tν}_{tλ,tμ}` distinct
vectors `y = A x` (`x ∈ ℤ^m`) satisfy `y ≤ t · bd`. -/
theorem schur_stretch_matrix {n : Nat} (b : PartitionBoundary n)
    (base : 1 ≤ signedStretch b 1) :
    ∃ (vs : List (Cycle n)) (m r : Nat) (A : Fin r → Fin m → Int) (bd : Fin r → Nat),
      vs.Nodup ∧ (∀ c, c ∈ vs ↔ StepCycle (boundaryHeight b) c) ∧ m = vs.length ∧
      r ≤ 5 ^ m ∧ (∀ i j, -2 ≤ A i j ∧ A i j ≤ 2) ∧
      ∀ t : Nat, DicksonShape.CountOf (DicksonShape.Feas (DicksonShape.image A) bd t)
        (signedStretch b t) := by
  obtain ⟨vs, nodup, spec, P, dimEq, size, inBox, counts⟩ := schur_stretch_pattern_steps b base
  have wf : ∀ r ∈ P.rows, r.1.length = P.dim := fun r mem => (of_mem_signBox (inBox r mem)).1
  refine ⟨vs, P.dim, P.rows.length, P.matrix, P.bound, nodup, spec, dimEq, size, ?_,
    fun t => pattern_countOf P wf (counts t)⟩
  intro i j
  exact getD_small _ (of_mem_signBox (inBox _ (List.getElem_mem i.isLt))).2 j

end LeanCycles

#print axioms LeanCycles.represent
#print axioms LeanCycles.latticeHive
#print axioms LeanCycles.fiber_rigid
#print axioms LeanCycles.fiber_ext
#print axioms LeanCycles.increment_rh_small
#print axioms LeanCycles.pattern_count
#print axioms LeanCycles.schur_stretch_pattern
#print axioms LeanCycles.cycle_of_signature
#print axioms LeanCycles.stepCycles_spec
#print axioms LeanCycles.schur_stretch_pattern_steps
#print axioms LeanCycles.pattern_countOf
#print axioms LeanCycles.schur_stretch_matrix
