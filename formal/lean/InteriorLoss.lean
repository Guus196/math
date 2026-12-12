import InteriorMotion

/-!
A quantitative comparison applies even in the absence of a strict
support margin. Only independent newly tight rhombus equations cost
degree. All directions here are realized differences of integral hives.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Shift
open GrowthBary (InSpan inSpan_mem inSpan_congr inSpan_mono inSpan_smul inSpan_add rhVec Tri)
variable {b' : PartitionBoundary n} {s : Nat} {es : List Segment}

/-- Vanishing on the selected rows suffices to specialize a displacement. -/
def Controls (b b' : PartitionBoundary n) (es : List Segment) : Prop :=
  ∀ v, Displacement b v → (∀ e ∈ es, rh v e = 0) → Displacement b' v

theorem controls_of_flats (W : Fiber n (boundaryHeight b') s)
    (cover : ∀ e, DomainRhombus (Inside n) e → rh W.val e = 0 →
      e ∈ es ∨ ∀ v, Displacement b v → rh v e = 0) : Controls b b' es := by
  intro v hv zero
  apply move_at W hv.rim
  intro e dom flat
  exact (cover e dom flat).elim (zero e) (fun h => h v hv)

/-- Eliminate a direction at one selected rhombus at a time. -/
theorem span_mod_rows (ws : List Height) (es : List Segment) (P : Height → Prop)
    (add : ∀ {v w}, P v → P w → P (fun p => v p + w p))
    (mul : ∀ {v}, P v → ∀ a : Int, P (fun p => a * v p))
    (kernel : ∀ v, P v → (∀ e ∈ es, rh v e = 0) → InSpan ws v) :
    ∃ vs : List Height, vs.length ≤ ws.length + es.length ∧ ∀ v, P v → InSpan vs v := by
  induction es generalizing P with
  | nil => exact ⟨ws, Nat.le_refl _, fun v h => kernel v h (fun _ m => absurd m List.not_mem_nil)⟩
  | cons e es ih =>
    let Q (v : Height) := P v ∧ rh v e = 0
    obtain ⟨vs, len, span⟩ := ih Q
      (fun h g => ⟨add h.1 g.1, by rw [GrowthBary.rh_add, h.2, g.2, Int.add_zero]⟩)
      (fun h a => ⟨mul h.1 a, by rw [GrowthBary.rh_smul, h.2, Int.mul_zero]⟩)
      (fun v h zero => kernel v h.1 (fun q m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact h.2
        · exact zero _ m))
    by_cases nonzero : ∃ w, P w ∧ rh w e ≠ 0
    · obtain ⟨w, hw, nz⟩ := nonzero
      refine ⟨w :: vs, Nat.succ_le_succ len, fun v hv => ?_⟩
      have proj : Q (fun q => rh w e * v q + -(rh v e) * w q) := by
        refine ⟨add (mul hv (rh w e)) (mul hw (-(rh v e))), ?_⟩
        rw [GrowthBary.rh_add, GrowthBary.rh_smul, GrowthBary.rh_smul, Int.neg_mul, Int.mul_comm]
        omega
      have first : InSpan (w :: vs) (fun q => rh w e * v q + -(rh v e) * w q) :=
        inSpan_mono (fun _ m => inSpan_mem (List.mem_cons_of_mem _ m)) (span _ proj)
      have second : InSpan (w :: vs) (fun q => rh v e * w q) :=
        inSpan_smul _ (inSpan_mem List.mem_cons_self)
      apply unscale_span (a := rh w e) nz
      refine inSpan_congr (fun q => ?_) (inSpan_add first second)
      dsimp only
      rw [Int.neg_mul]
      omega
    · exact ⟨vs, Nat.le_succ_of_le len, fun v h => span v
        ⟨h, Classical.byContradiction fun ne => nonzero ⟨v, h, ne⟩⟩⟩

theorem degree_mod_rows (pos : 1 ≤ signedStretch b 1) (ws : List Height)
    (kernel : ∀ v, Displacement b v → (∀ e ∈ es, rh v e = 0) → InSpan ws v) :
    GrowthDegree (signedStretch b) (ws.length + es.length) := by
  obtain ⟨vs, len, span⟩ := span_mod_rows ws es (Displacement b)
    Displacement.add Displacement.mul kernel
  obtain ⟨X⟩ := LeanCycles.base_hive (count_fiber b 1) pos
  apply LeanCycles.growth_mono len
  apply degree_of_span pos vs X.val
  intro t Y
  exact span _ ⟨t, Y, GrowthBary.scaleHive t X, fun _ => rfl⟩

theorem degree_loss (pos : 1 ≤ signedStretch b 1) (pos' : 1 ≤ signedStretch b' 1)
    (ctrl : Controls b b' es) (growth : GrowthDegree (signedStretch b') j) :
    GrowthDegree (signedStretch b) (j + es.length) := by
  obtain ⟨ws, len, span⟩ := displacement_basis pos' growth
  apply LeanCycles.growth_mono (Nat.add_le_add_right len _)
  exact degree_mod_rows pos ws (fun v hv zero => span v (ctrl v hv zero))

/-- The selected equations may simply list all rhombi newly tight at
    any single witness for the smaller boundary. -/
theorem degree_of_new_flats (pos : 1 ≤ signedStretch b 1) (pos' : 1 ≤ signedStretch b' 1)
    {t : Nat} {S : Fiber n (boundaryHeight b) t} (inner : RelInterior b S)
    (W : Fiber n (boundaryHeight b') s)
    (cover : ∀ e, DomainRhombus (Inside n) e → rh W.val e = 0 → rh S.val e ≠ 0 → e ∈ es)
    (growth : GrowthDegree (signedStretch b') j) :
    GrowthDegree (signedStretch b) (j + es.length) := by
  refine degree_loss pos pos' (controls_of_flats W ?_) growth
  intro e dom flat
  by_cases h : rh S.val e = 0
  · exact Or.inr (fun _ hv => hv.flat inner e dom h)
  · exact Or.inl (cover _ dom flat h)

abbrev RowChain := List (Segment × (Segment → Int))

def Realized (b : PartitionBoundary n) (ls : RowChain) : Prop :=
  ∀ r ∈ ls, ∃ v, Displacement b v ∧ r.2 = rhVec v

theorem row_rank (pos : 1 ≤ signedStretch b 1)
    (growth : GrowthDegree (signedStretch b) d) {ls : RowChain}
    (tri : Tri ls) (real : Realized b ls) : ls.length ≤ d := by
  obtain ⟨vs, len, span⟩ := displacement_basis pos growth
  have bound : ls.length ≤ (vs.map rhVec).length := by
    apply GrowthBary.tri_length_le ls _ tri
    intro r hr
    obtain ⟨v, hv, eq⟩ := real r hr
    rw [eq]
    exact GrowthBary.inSpan_rh (span v hv)
  rw [List.length_map] at bound
  exact Nat.le_trans bound len

/-- Select a maximal triangular family from a specified set of rows. -/
theorem pick_rows (pos : 1 ≤ signedStretch b 1) (growth : GrowthDegree (signedStretch b) d)
    (E : Segment → Prop) :
    ∃ ls : RowChain, Tri ls ∧ Realized b ls ∧ (∀ r ∈ ls, E r.1) ∧
      ∀ v, Displacement b v → (∀ e ∈ ls.map Prod.fst, rh v e = 0) → ∀ e, E e → rh v e = 0 := by
  obtain ⟨k, ⟨ls, tri, real, rows, len⟩, largest⟩ := LeanCycles.exists_largest
    (Q := fun k => ∃ ls : RowChain, Tri ls ∧ Realized b ls ∧
      (∀ r ∈ ls, E r.1) ∧ ls.length = k) d
    ⟨[], trivial, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, rfl⟩
    (fun _ ⟨ls, tri, real, _, len⟩ => len ▸ row_rank pos growth tri real)
  refine ⟨ls, tri, real, rows, ?_⟩
  intro v hv zero e he
  apply Classical.byContradiction
  intro nz
  have bigger := largest (k+1) ⟨(e, rhVec v) :: ls,
    ⟨tri, nz, fun q m => zero _ (List.mem_map.mpr ⟨q, m, rfl⟩)⟩, ?_, ?_, by simp [len]⟩
  · omega
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | m
    · exact ⟨v, hv, rfl⟩
    · exact real r m
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | m
    · exact he
    · exact rows r m

theorem full_rows (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d) :
    ∃ ls : RowChain, Tri ls ∧ Realized b ls ∧ ls.length = d := by
  obtain ⟨ls, tri, real, _, force⟩ := pick_rows pos degree.1 (DomainRhombus (Inside n))
  obtain ⟨X⟩ := LeanCycles.base_hive (count_fiber b 1) pos
  refine ⟨ls, tri, real, Nat.le_antisymm (row_rank pos degree.1 tri real) ?_⟩
  have bound := degree.2 _ (degree_mod_rows (es := ls.map Prod.fst) pos [] (by
    intro v hv zero
    have eq := LeanCycles.fiber_rigid (count_fiber b 1) X hv.rim (force v hv zero)
    rw [funext eq]
    exact GrowthBary.inSpan_zero _))
  simpa only [List.length_nil, Nat.zero_add, List.length_map] using bound

end Shift
end InteriorLR

#print axioms InteriorLR.Shift.degree_loss
#print axioms InteriorLR.Shift.degree_of_new_flats
#print axioms InteriorLR.Shift.row_rank
#print axioms InteriorLR.Shift.full_rows
