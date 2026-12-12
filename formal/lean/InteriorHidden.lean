import InteriorObstruction

/-! A common subhive of every base hive in a terminal family predicts a
    specific rhombus measurement which varies at the first interior
    scale but is invisible at scale one. -/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Shift
open GrowthBary (InSpan rhVec)
variable {A : Height} {t : Nat}

theorem fixed_at_scale (fix : FlatFixing b t) {e : Segment}
    (constant : ∀ X Y : Fiber n (boundaryHeight b) t, rh X.val e = rh Y.val e) :
    ∀ v, Displacement b v → rh v e = 0 := by
  obtain ⟨S, X, flat, secure⟩ := fix
  obtain ⟨xs, _, all, _⟩ := count_fiber b t
  let ws := GrowthBary.gens t X.val (xs.map Subtype.val)
  have gen : ∀ w ∈ ws.map rhVec, w e = 0 := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
    obtain ⟨Z, _, rfl⟩ := List.mem_map.mp hz
    unfold rhVec
    rw [GrowthBary.rh_sub, constant Z (GrowthBary.scaleHive t X)]
    exact Int.sub_self _
  intro v hv
  obtain ⟨s, Y, Z, eq⟩ := hv
  have sp := GrowthBary.flat_fixing_span S X flat secure xs all s
  have diff : InSpan ws v := by
    refine GrowthBary.inSpan_congr (fun p => ?_) (GrowthBary.inSpan_sub (sp Y) (sp Z))
    dsimp only
    rw [eq]
    omega
  obtain ⟨m, nz, c, hc⟩ := GrowthBary.inSpan_rh diff
  have zero := (hc e).trans (GrowthBary.comb_vanish_at _ c e gen)
  exact (Int.mul_eq_zero.mp zero).resolve_left nz

/-- A new tight row is constant at every surviving hive but detected at
    every interior scale even when no points are lost at scale one. -/
theorem Terminal.detect (term : Terminal b d) (degree : ExactDegree b d)
    (ok : Feasible n A) (nz : Nontrivial n A)
    (X : Fiber n (boundaryHeight b) 1) (above : Holds (n := n) A 1 X.val) :
    ∃ e, DomainRhombus (Inside n) e ∧
      (∀ s, ∀ Y : Fiber n (boundaryHeight b) s,
        Holds (n := n) A s Y.val → rh Y.val e = (s : Int)*rh A e) ∧
      (∀ t, FlatFixing b t → ∃ Y : Fiber n (boundaryHeight b) t, rh Y.val e ≠ (t : Int)*rh A e) := by
  have pos := GrowthBary.pos_of_fiber X
  obtain ⟨B, a, j, same, rim, good, _, deg, lt⟩ := term.raw_loss degree ok nz X above
  have feas : Feasible n B := fun e dom => by rw [same]; exact ok e dom
  obtain ⟨S, inner⟩ := GrowthBary.relInterior_of_flatFixing (interior_at_degree pos degree.1)
  obtain ⟨W, inner'⟩ := GrowthBary.relInterior_of_flatFixing (interior_at_degree good deg.1)
  obtain ⟨⟨ls, tri, real, rows, _, len⟩, _⟩ :=
    codimension pos good degree deg (fun _ => nested feas rim inner') inner inner'
  cases ls with
  | nil => simp at len; omega
  | cons r rs =>
    obtain ⟨v, hv, eq⟩ := real r List.mem_cons_self
    obtain ⟨dom, flat, _⟩ := rows r List.mem_cons_self
    have nonzero : rh v r.1 ≠ 0 := by
      have h := tri.2.1
      rw [eq] at h
      exact h
    refine ⟨r.1, dom, ?_, ?_⟩
    · intro s Y hy
      obtain ⟨U⟩ := LeanCycles.base_hive (count_fiber a 1) good
      let V := GrowthBary.scaleHive s U
      have held : Holds (n := n) B s Y.val := fun e h => by rw [same]; exact hy e h
      have kept : Holds (n := n) B s (liftHive feas rim V).val := by
        intro e h
        rw [lift_rh feas rim V h]
        have := V.property.1 e h
        omega
      have zero := (section_diff feas rim held kept).flat inner' _ dom flat
      rw [GrowthBary.rh_sub, lift_rh feas rim V dom, same, inner' _ dom flat s V] at zero
      omega
    · intro t fix
      apply Classical.byContradiction
      intro none
      have const (Y : Fiber n (boundaryHeight b) t) : rh Y.val r.1 = (t : Int)*rh A r.1 :=
        Classical.byContradiction fun ne => none ⟨Y,ne⟩
      exact nonzero (fixed_at_scale fix (fun Y Z => (const Y).trans (const Z).symm) v hv)

/-- A terminal family in which every constant base slack stays constant
    at the first interior scale has no nonzero common subhive. -/
theorem Terminal.no_common (term : Terminal b d) (degree : ExactDegree b d)
    (pos : 1 ≤ signedStretch b 1) (fix : FlatFixing b t)
    (visible : ∀ e, DomainRhombus (Inside n) e → ∀ z : Int,
      (∀ X : Fiber n (boundaryHeight b) 1, rh X.val e = z) →
      ∀ Y : Fiber n (boundaryHeight b) t, rh Y.val e = (t : Int)*z)
    (ok : Feasible n A) (nz : Nontrivial n A) :
    ∃ X : Fiber n (boundaryHeight b) 1, ¬Holds (n := n) A 1 X.val := by
  apply Classical.byContradiction
  intro no
  have all (X : Fiber n (boundaryHeight b) 1) : Holds (n := n) A 1 X.val :=
    Classical.byContradiction fun ne => no ⟨X,ne⟩
  obtain ⟨X⟩ := LeanCycles.base_hive (count_fiber b 1) pos
  obtain ⟨e, dom, held, detect⟩ := term.detect degree ok nz X (all X)
  obtain ⟨Y, changed⟩ := detect t fix
  exact changed (visible e dom (rh A e) (fun Z => by simpa using held 1 Z (all Z)) Y)

end Shift
end InteriorLR

#print axioms InteriorLR.Shift.fixed_at_scale
#print axioms InteriorLR.Shift.Terminal.detect
#print axioms InteriorLR.Shift.Terminal.no_common
