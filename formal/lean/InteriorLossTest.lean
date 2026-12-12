import InteriorAlternative

/-! A rank test on the first interior fibre, using *only* rows tight
    at every retained point of that same fibre. This strengthens the
    count obstruction, which can occur already at small degree. -/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Shift
open GrowthBary (InSpan inSpan_mem inSpan_congr inSpan_mono rhVec Tri)
variable {A : Height} {t : Nat} {b' : PartitionBoundary n}

def Tight (b : PartitionBoundary n) (A : Height) (t : Nat) (e : Segment) : Prop :=
  DomainRhombus (Inside n) e ∧ ∀ X : Fiber n (boundaryHeight b) t,
    Holds (n := n) A t X.val → rh X.val e = (t : Int)*rh A e

open Classical in
noncomputable def mask (Q : Segment → Prop) (v : Segment → Int) (e : Segment) : Int :=
  if Q e then v e else 0

def SpansTight (b : PartitionBoundary n) (A : Height) (t : Nat) (ws : List (Segment → Int)) : Prop :=
  ∀ X Y : Fiber n (boundaryHeight b) t,
    InSpan ws (mask (Tight b A t) (rhVec (fun p => X.val p - Y.val p)))

theorem mask_tri (Q : Segment → Prop) (ls : RowChain) (tri : Tri ls) (all : ∀ r ∈ ls, Q r.1) :
    Tri (ls.map fun r => (r.1, mask Q r.2)) := by
  induction ls with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨prior,nz,old⟩ := tri
    refine ⟨ih prior (fun y m => all _ (List.mem_cons_of_mem _ m)), ?_, ?_⟩
    · change mask Q r.2 r.1 ≠ 0
      rwa [mask, if_pos (all r List.mem_cons_self)]
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      change mask Q r.2 y.1 = 0
      rw [mask, if_pos (all y (List.mem_cons_of_mem _ hy)), old y hy]

theorem mask_span (Q : Segment → Prop) {vs : List (Segment → Int)} {v : Segment → Int}
    (span : InSpan vs v) : InSpan (vs.map (mask Q)) (mask Q v) := by
  obtain ⟨m, hm, c, eq⟩ := span
  refine ⟨m, hm, c, fun e => ?_⟩
  by_cases h : Q e
  · rw [mask, if_pos h, eq]
    clear eq
    induction vs generalizing c with
    | nil => rfl
    | cons w vs ih =>
      rw [GrowthBary.comb, List.map_cons, GrowthBary.comb, mask, if_pos h, ih]
  · rw [mask, if_neg h, Int.mul_zero]
    symm
    apply GrowthBary.comb_vanish_at
    intro w hw
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
    rw [mask, if_neg h]

theorem tight_span {ws : List (Segment → Int)} (fix : FlatFixing b t)
    (span : SpansTight b A t ws) {v : Height} (hv : Displacement b v) :
    InSpan ws (mask (Tight b A t) (rhVec v)) := by
  obtain ⟨S, X, flat, secure⟩ := fix
  obtain ⟨xs, _, all, _⟩ := count_fiber b t
  let vs := GrowthBary.gens t X.val (xs.map Subtype.val)
  obtain ⟨s, Y, Z, eq⟩ := hv
  have sp := GrowthBary.flat_fixing_span S X flat secure xs all s
  have diff : InSpan vs v := by
    refine inSpan_congr (fun p => ?_) (GrowthBary.inSpan_sub (sp Y) (sp Z))
    dsimp only
    rw [eq]
    omega
  apply inSpan_mono _ (mask_span (Tight b A t) (GrowthBary.inSpan_rh diff))
  intro w hw
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hf
  obtain ⟨V, _, rfl⟩ := List.mem_map.mp hz
  exact span V (GrowthBary.scaleHive t X)

/-- The rank of tight-row measurements in the original fibre at any
    interior scale bounds the degree loss. No information at a larger
    scale or polynomial for the section is needed to evaluate this rank. -/
theorem tight_loss (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    (pos' : 1 ≤ signedStretch b' 1) (degree : ExactDegree b d) (degree' : ExactDegree b' j)
    (fix : FlatFixing b t) {ws : List (Segment → Int)} (span : SpansTight b A t ws) :
    d ≤ j + ws.length := by
  have pos := Nat.le_trans pos' (subcount ok rim 1)
  obtain ⟨S, inner⟩ := GrowthBary.relInterior_of_flatFixing fix
  obtain ⟨W, inner'⟩ := GrowthBary.relInterior_of_flatFixing (interior_at_degree pos' degree'.1)
  obtain ⟨⟨ls, tri, real, rows, _, len⟩, _⟩ :=
    codimension pos pos' degree degree' (fun _ => nested ok rim inner') inner inner'
  have all : ∀ r ∈ ls, Tight b A t r.1 := by
    intro r hr
    obtain ⟨dom, flat, _⟩ := rows r hr
    refine ⟨dom, fun Y hy => ?_⟩
    obtain ⟨U⟩ := LeanCycles.base_hive (count_fiber b' 1) pos'
    let V := GrowthBary.scaleHive t U
    have kept : Holds (n := n) A t (liftHive ok rim V).val := by
      intro e h
      rw [lift_rh ok rim V h]
      have := V.property.1 e h
      omega
    have zero := (section_diff ok rim hy kept).flat inner' _ dom flat
    rw [GrowthBary.rh_sub, lift_rh ok rim V dom, inner' _ dom flat t V] at zero
    omega
  have tr := mask_tri _ ls tri all
  have le := GrowthBary.tri_length_le _ ws tr (by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    obtain ⟨v, hv, eq⟩ := real r hr
    dsimp only
    rw [eq]
    exact tight_span fix span hv)
  rw [List.length_map] at le
  omega

end Shift
end InteriorLR

#print axioms InteriorLR.Shift.tight_span
#print axioms InteriorLR.Shift.tight_loss
