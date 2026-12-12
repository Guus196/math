import InteriorResidues

/-! A rational basis of reversible unit steps and a matching set of
    separating site evaluations. The integral lattice may be larger. -/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

open GrowthBary (InSpan comb inSpan_sub inSpan_congr Tri)
open LeanCycles (Witness incCombo Independent)

theorem combination_map {h : Height} (ws : List (Witness n h)) (c : Nat → Int) (p : Pt) :
    incCombo ws c p = comb (ws.map Witness.inc) c p := by
  induction ws generalizing c with
  | nil => rfl
  | cons w ws ih =>
    simp only [incCombo, List.map_cons, comb, ih]

theorem extend_independent {h : Height} {ws : List (Witness n h)}
    (indep : Independent ws) {w : Witness n h} (outside : ¬InSpan (ws.map Witness.inc) w.inc) :
    Independent (w :: ws) := by
  intro c zero j hj
  have eq (p : Pt) : c 0 * w.inc p + incCombo ws (fun i => c (i + 1)) p = 0 := zero p
  have first : c 0 = 0 := by
    apply Classical.byContradiction
    intro ne
    apply outside
    refine ⟨-c 0, by omega, fun i => c (i + 1), fun p => ?_⟩
    rw [Int.neg_mul, ← combination_map]
    have := eq p
    omega
  cases j with
  | zero => exact first
  | succ j =>
    apply indep (fun i => c (i + 1)) _ j (by simpa using hj)
    intro p
    have := eq p
    rwa [first, Int.zero_mul, Int.zero_add] at this

/-- All scales are controlled by at most d cycle increments, chosen
    reversible at a single relatively interior hive. -/
theorem small_basis (pos : 1 ≤ signedStretch b 1)
    (growth : GrowthDegree (signedStretch b) d) (X : Fiber n (boundaryHeight b) 1) :
    ∃ vs : List Height, vs.length ≤ d ∧
      (∀ v ∈ vs, ∃ a : Cycle n, v = a.increment) ∧
      ∀ (t : Nat) (Y : Fiber n (boundaryHeight b) t),
        InSpan vs (fun p => Y.val p - (t : Int) * X.val p) := by
  obtain ⟨S, inner⟩ := GrowthBary.relInterior_of_flatFixing (interior_at_degree pos growth)
  obtain ⟨C, M, growth⟩ := growth
  let Good (w : Witness n (boundaryHeight b)) :=
    ∃ a : Cycle n, w.inc = a.increment ∧ Secure S.val a ∧ Secure S.val a.rev
  obtain ⟨k, ⟨ws, indep, good, size⟩, largest⟩ := LeanCycles.exists_largest
    (Q := fun k => ∃ ws : List (Witness n (boundaryHeight b)),
      Independent ws ∧ (∀ w ∈ ws, Good w) ∧ ws.length = k) d
    ⟨[], fun _ _ _ j => absurd j (Nat.not_lt_zero _), fun _ h => absurd h List.not_mem_nil, rfl⟩
    (fun _ ⟨ws, i, _, len⟩ => len ▸ LeanCycles.lr_independent_steps_le_degree b ws i growth)
  let vs := ws.map Witness.inc
  have length : vs.length ≤ d := by
    rw [show vs.length = ws.length by simp [vs]]
    exact LeanCycles.lr_independent_steps_le_degree b ws indep growth
  have from_cycle : ∀ v ∈ vs, ∃ a : Cycle n, v = a.increment ∧ Secure S.val a := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨a, eq, f, _⟩ := good w hw
    exact ⟨a, eq, f⟩
  refine ⟨vs, length, ?_, span_reversible inner X vs ?_ ?_⟩
  · intro v hv
    obtain ⟨a, eq, _⟩ := from_cycle v hv
    exact ⟨a, eq⟩
  · intro v hv
    obtain ⟨a, rfl, f⟩ := from_cycle v hv
    exact GrowthBary.fix_of_relInterior inner a f
  · intro a f r
    obtain ⟨Y, eq⟩ := (secure_iff_fiber_neighbor S a).mp f
    let w := LeanCycles.witnessOf S Y a eq
    apply Classical.byContradiction
    intro no
    have extend := extend_independent indep (w := w) no
    have bigger := largest (k+1) ⟨w :: ws, extend, ?_, by simp [size]⟩
    · omega
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | m
      · exact ⟨a, rfl, f, r⟩
      · exact good u m

/-- Pick actual sites. Every displacement is recovered from the labels at
    these sites, even if the original ambient rank is arbitrarily large. -/
theorem separating_sites (vs : List Height) :
    ∃ ps : List Pt, ps.length ≤ vs.length ∧
      ∀ v, InSpan vs v → (∀ p ∈ ps, v p = 0) → ∀ p, v p = 0 := by
  obtain ⟨k, ⟨chain, tri, span, len⟩, largest⟩ := LeanCycles.exists_largest
    (Q := fun k => ∃ chain : List (Pt × Height), Tri chain ∧
      (∀ z ∈ chain, InSpan vs z.2) ∧ chain.length = k) vs.length
    ⟨[], trivial, fun _ mem => absurd mem List.not_mem_nil, rfl⟩
    (fun _ ⟨xs, tx, sx, hx⟩ => hx ▸ GrowthBary.tri_length_le xs vs tx sx)
  refine ⟨chain.map Prod.fst, ?_, fun v hv zero p => ?_⟩
  · rw [List.length_map]
    exact GrowthBary.tri_length_le chain vs tri span
  · apply Classical.byContradiction
    intro nz
    have extend : Tri ((p, v) :: chain) :=
      ⟨tri, nz, fun r m => zero _ (List.mem_map.mpr ⟨r, m, rfl⟩)⟩
    have bigger := largest (k+1) ⟨(p, v) :: chain, extend, ?_, by simp [len]⟩
    · omega
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | m
      · exact hv
      · exact span z m

theorem fiber_sites (pos : 1 ≤ signedStretch b 1)
    (growth : GrowthDegree (signedStretch b) d) :
    ∃ ps : List Pt, ps.length ≤ d ∧
      ∀ (t : Nat) (Y Z : Fiber n (boundaryHeight b) t),
        (∀ p ∈ ps, Y.val p = Z.val p) → Y = Z := by
  obtain ⟨X⟩ := LeanCycles.base_hive (count_fiber b 1) pos
  obtain ⟨vs, size, _, span⟩ := small_basis pos growth X
  obtain ⟨ps, len, unique⟩ := separating_sites vs
  refine ⟨ps, Nat.le_trans len size, fun t Y Z agree => ?_⟩
  have disp : InSpan vs (fun p => Y.val p - Z.val p) := by
    refine inSpan_congr (fun p => ?_) (inSpan_sub (span t Y) (span t Z))
    dsimp only
    omega
  have same := unique _ disp (fun p hp => Int.sub_eq_zero.mpr (agree p hp))
  exact Subtype.ext (funext fun p => Int.sub_eq_zero.mp (same p))

end InteriorLR

#print axioms InteriorLR.small_basis
#print axioms InteriorLR.fiber_sites
