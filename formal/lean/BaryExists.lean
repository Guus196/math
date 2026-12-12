import BaryFlat

/-!
# Every boundary has a relatively interior integral hive; the codegree (Lean 4.19.0)

For every domain rhombus that is not flat on all integral hives (of all scales) choose one
integral hive on which it is not flat. The sum of these hives and one scale-one hive is an
integral hive whose flat rhombi are flat on every integral hive, i.e. it is relatively interior
(`exists_relInterior`). Hence every boundary with `c = c^ν_{λμ} ≥ 1` has flat fixing at some
positive scale, and there is a least such scale `t`, the codegree of the hive polytope
(`codegree_exists`). At the codegree every integral hive of every scale lies in the rational
affine span of the integral hives at scale `t`, and there are at most `5^(f(t) - 1)` step
cycles. KTT 3.3 follows from a bound on `f` at the codegree in terms of `c`
(`ktt33_of_codegree_bound`).
-/

namespace GrowthBary

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays

/-- The sum of two integral hives is an integral hive at the sum of the scales. -/
def addFiber {n : Nat} {h : Height} {s t : Nat} (x : Fiber n h s) (y : Fiber n h t) :
    Fiber n h (s + t) :=
  ⟨fun p => x.val p + y.val p,
    fun e dom => by
      rw [rh_add]
      have h1 := x.property.1 e dom
      have h2 := y.property.1 e dom
      omega,
    fun p out => by
      have e1 : x.val p = (s : Int) * h p := x.property.2 p out
      have e2 : y.val p = (t : Int) * h p := y.property.2 p out
      show x.val p + y.val p = ((s + t : Nat) : Int) * h p
      rw [e1, e2, Int.natCast_add, Int.add_mul]⟩

/-- For any list of segments: one integral hive at a positive scale that is not flat on any
listed domain rhombus which is not flat on some integral hive. -/
theorem exists_open_hive {n : Nat} {b : PartitionBoundary n}
    (h₁ : Fiber n (boundaryHeight b) 1) :
    ∀ l : List Segment, ∃ (T : Nat) (Z : Fiber n (boundaryHeight b) T), 1 ≤ T ∧
      ∀ e ∈ l, DomainRhombus (Inside n) e →
        (∃ (s : Nat) (z : Fiber n (boundaryHeight b) s), rh z.val e ≠ 0) → rh Z.val e ≠ 0
  | [] => ⟨1, h₁, Nat.le_refl 1, fun _ h => absurd h List.not_mem_nil⟩
  | e :: l => by
      obtain ⟨T, Z, hT, good⟩ := exists_open_hive h₁ l
      by_cases opened : DomainRhombus (Inside n) e ∧
          ∃ (s : Nat) (z : Fiber n (boundaryHeight b) s), rh z.val e ≠ 0
      · obtain ⟨_, s, z, hz⟩ := opened
        refine ⟨T + s, addFiber Z z, by omega, ?_⟩
        intro e' he' dom' some'
        have zpos := z.property.1 e' dom'
        have Zpos := Z.property.1 e' dom'
        show rh (fun p => Z.val p + z.val p) e' ≠ 0
        rw [rh_add]
        rcases List.mem_cons.mp he' with h | h
        · rw [h] at zpos Zpos ⊢
          omega
        · have := good e' h dom' some'
          omega
      · refine ⟨T, Z, hT, ?_⟩
        intro e' he' dom' some'
        rcases List.mem_cons.mp he' with h | h
        · rw [h] at dom' some'
          exact absurd ⟨dom', some'⟩ opened
        · exact good e' h dom' some'

/-- **Existence of a relatively interior integral hive** at some positive scale. -/
theorem exists_relInterior {n : Nat} (b : PartitionBoundary n)
    (h₁ : Fiber n (boundaryHeight b) 1) :
    ∃ (t : Nat) (S : Fiber n (boundaryHeight b) t), 1 ≤ t ∧ RelInterior b S := by
  obtain ⟨T, Z, hT, good⟩ := exists_open_hive h₁ (LeanCycles.gridSegments n)
  refine ⟨T, Z, hT, fun e dom flat s z => ?_⟩
  apply Classical.byContradiction
  intro nz
  exact good e (LeanCycles.domain_in_grid dom) dom ⟨s, z, nz⟩ flat

theorem exists_flatFixing {n : Nat} (b : PartitionBoundary n) (pos : 1 ≤ signedStretch b 1) :
    ∃ t, 1 ≤ t ∧ FlatFixing b t := by
  have counted : HasCount (Fiber n (boundaryHeight b) 1) (signedStretch b 1) :=
    (littlewood_richardson_hives (boundaryHeight_rim b)).hiveCount 1
  obtain ⟨h₁⟩ := LeanCycles.base_hive counted pos
  obtain ⟨t, _, ht, inner⟩ := exists_relInterior b h₁
  exact ⟨t, ht, flatFixing_of_relInterior inner h₁⟩

theorem exists_least {P : Nat → Prop} (some : ∃ t, P t) : ∃ t, P t ∧ ∀ u, P u → t ≤ u := by
  apply Classical.byContradiction
  intro none
  have below : ∀ k, ∀ u, u ≤ k → ¬ P u := by
    intro k
    induction k with
    | zero =>
      intro u hu pu
      apply none
      exact ⟨u, pu, fun v _ => by omega⟩
    | succ k ih =>
      intro u hu pu
      apply none
      refine ⟨u, pu, fun v pv => ?_⟩
      apply Classical.byContradiction
      intro lt
      exact ih v (by omega) pv
  obtain ⟨t, ht⟩ := some
  exact below t t (Nat.le_refl t) ht

/-- **The codegree.** Every boundary with `c ≥ 1` has a least positive scale `t` with flat
fixing (a relatively interior integral hive). At that scale every integral hive of every scale
lies in the rational affine span of the integral hives at scale `t`
(`flat_fixing_span`), and there are at most `5^(f(t) - 1)` step cycles. -/
theorem codegree_exists {n : Nat} (b : PartitionBoundary n) (pos : 1 ≤ signedStretch b 1) :
    ∃ t, 1 ≤ t ∧ FlatFixing b t ∧ (∀ u, 1 ≤ u → FlatFixing b u → t ≤ u) ∧
      ∀ m, LeanCycles.StepCount b m → m ≤ 5 ^ (signedStretch b t - 1) := by
  obtain ⟨t, ⟨ht, fix⟩, least⟩ := exists_least (P := fun t => 1 ≤ t ∧ FlatFixing b t)
    (exists_flatFixing b pos)
  exact ⟨t, ht, fix, fun u hu fu => least u ⟨hu, fu⟩,
    fun m steps => stepCount_le_of_flatFixing b fix steps⟩

/-- **KTT 3.3 from a bound at the codegree.** If, for every boundary with `c ≥ 1`, the value
`c^{tν}_{tλ,tμ}` at its codegree `t` (least positive scale with a relatively interior integral
hive) is at most `B(c)`, then for every `c ≥ 1` only finitely many stretching functions
occur. -/
theorem ktt33_of_codegree_bound (B : Nat → Nat)
    (bound : ∀ (n : Nat) (b : PartitionBoundary n) (t : Nat), 1 ≤ signedStretch b 1 → 1 ≤ t →
      FlatFixing b t → (∀ u, 1 ≤ u → FlatFixing b u → t ≤ u) →
        signedStretch b t ≤ B (signedStretch b 1))
    (c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c → ∃ F ∈ laws, ∀ t : Nat, signedStretch b t = F t := by
  refine ktt33_of_interior_bound B (fun n b pos => ?_) c hc
  obtain ⟨t, ht, fix, least, _⟩ := codegree_exists b pos
  exact ⟨t, fix, bound n b t pos ht fix least⟩

/-- Adding a scale-one hive keeps a hive relatively interior. -/
theorem relInterior_add {n : Nat} {b : PartitionBoundary n} {t : Nat}
    {S : Fiber n (boundaryHeight b) t} (inner : RelInterior b S)
    (h₁ : Fiber n (boundaryHeight b) 1) : RelInterior b (addFiber S h₁) := by
  intro e dom flat s z
  have hS := S.property.1 e dom
  have hh := h₁.property.1 e dom
  have sum : rh (addFiber S h₁).val e = rh S.val e + rh h₁.val e := rh_add S.val h₁.val e
  exact inner e dom (by omega) s z

/-- Flat fixing is monotone in the scale: it holds at every scale from the codegree on. -/
theorem flatFixing_succ {n : Nat} {b : PartitionBoundary n} {t : Nat} (fix : FlatFixing b t) :
    FlatFixing b (t + 1) := by
  obtain ⟨S, inner⟩ := relInterior_of_flatFixing fix
  obtain ⟨_, h₁, _, _⟩ := fix
  exact flatFixing_of_relInterior (relInterior_add inner h₁) h₁

/-- **Exact local criterion** (the test used by `interior_check.py`): at a scale `t ≥ 1`, flat
fixing holds if and only if some integral hive at scale `t` has all its flat rhombi flat on
every integral hive at the same scale `t`. So the codegree is decided by one fibre. -/
theorem flatFixing_iff_fiber {n : Nat} {b : PartitionBoundary n} {t : Nat} (ht : 1 ≤ t)
    (h₁ : Fiber n (boundaryHeight b) 1) :
    FlatFixing b t ↔ ∃ S : Fiber n (boundaryHeight b) t,
      ∀ y : Fiber n (boundaryHeight b) t, FlatOn n S.val y.val := by
  constructor
  · intro fix
    obtain ⟨S, inner⟩ := relInterior_of_flatFixing fix
    exact ⟨S, fun y e dom flat => inner e dom flat t y⟩
  · rintro ⟨S, all⟩
    refine ⟨S, h₁, ?_, ?_⟩
    · intro e dom flat
      have scaled : rh (fun p => (t : Int) * h₁.val p) e = 0 := all (scaleHive t h₁) e dom flat
      rw [rh_smul] at scaled
      rcases Int.mul_eq_zero.mp scaled with h | h
      · omega
      · exact h
    · intro c sec e dom flat
      obtain ⟨w, hw⟩ := (secure_iff_fiber_neighbor S c).mp sec
      have we := all w e dom flat
      rw [hw, rh_add, flat, Int.zero_add] at we
      exact we

/-- **Scale-one flats.** Suppose every rhombus that is flat on all integral hives at scale one is
flat on all integral hives of all scales (a rhombus that opens at some scale already opens at
scale one). Then the sum of all scale-one hives is relatively interior, so flat fixing holds at
scale `c = f(1)` and the codegree is at most `c`. -/
theorem flatFixing_of_scaleOne_flats {n : Nat} (b : PartitionBoundary n)
    (pos : 1 ≤ signedStretch b 1)
    (flats : ∀ e, DomainRhombus (Inside n) e →
      (∀ x : Fiber n (boundaryHeight b) 1, rh x.val e = 0) →
        ∀ (s : Nat) (z : Fiber n (boundaryHeight b) s), rh z.val e = 0) :
    FlatFixing b (signedStretch b 1) := by
  have counted : HasCount (Fiber n (boundaryHeight b) 1) (signedStretch b 1) :=
    (littlewood_richardson_hives (boundaryHeight_rim b)).hiveCount 1
  obtain ⟨h₁⟩ := LeanCycles.base_hive counted pos
  obtain ⟨xs, _, all, len⟩ := counted
  rw [← len]
  have feasXs : ∀ y ∈ xs.map Subtype.val, Feasible n y := fun y hy => by
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    exact z.property.1
  have inner : RelInterior b (sumFiberOne xs) := by
    intro e dom flat s z
    have flat' : rh (sumHeight (xs.map Subtype.val)) e = 0 := flat
    exact flats e dom (fun x => flat_of_sum_flat feasXs dom flat' x.val
      (List.mem_map.mpr ⟨x, all x, rfl⟩)) s z
  exact flatFixing_of_relInterior inner h₁

/-- Under the scale-one flat condition: codegree at most `c`, at most `5^(f(c) - 1)` step
cycles, and every integral hive of every scale in the rational affine span of the scale-`c`
hives (by `flat_fixing_span`). -/
theorem stepCount_le_of_scaleOne_flats {n : Nat} (b : PartitionBoundary n)
    (pos : 1 ≤ signedStretch b 1)
    (flats : ∀ e, DomainRhombus (Inside n) e →
      (∀ x : Fiber n (boundaryHeight b) 1, rh x.val e = 0) →
        ∀ (s : Nat) (z : Fiber n (boundaryHeight b) s), rh z.val e = 0)
    {m : Nat} (steps : LeanCycles.StepCount b m) :
    m ≤ 5 ^ (signedStretch b (signedStretch b 1) - 1) :=
  stepCount_le_of_flatFixing b (flatFixing_of_scaleOne_flats b pos flats) steps

end GrowthBary

#print axioms GrowthBary.exists_relInterior
#print axioms GrowthBary.exists_flatFixing
#print axioms GrowthBary.codegree_exists
#print axioms GrowthBary.ktt33_of_codegree_bound
#print axioms GrowthBary.relInterior_add
#print axioms GrowthBary.flatFixing_succ
#print axioms GrowthBary.flatFixing_iff_fiber
#print axioms GrowthBary.flatFixing_of_scaleOne_flats
#print axioms GrowthBary.stepCount_le_of_scaleOne_flats
