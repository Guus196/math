import PlaneSum

namespace LeanPlane

open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR EhrhartCells

private theorem complementary_bits {n h u x y} (data : HiveData n h u)
    (whole : BoundaryTrace Plane u) (edge : BadEdge (Inside n) h u x y)
    {site : Pt} (inside : Inside n site) :
    bit (cut (Inside n) u x y site) + bit (cut (Inside n) u y x site) = 1 + bit (u site) := by
  cases color : u site with
  | true => rw [cut_one color, cut_one color]; decide
  | false =>
    have origin : Inside n x := by
      obtain ⟨dir, rfl, bad⟩ := edge
      rcases incident_at x dir with src | dst
      · exact src ▸ bad.1.1
      · exact dst ▸ bad.1.2.1
    have path := hive_bit_classes_connected whole data.boundary false origin inside
      (bad_edge_zero edge).2.1 color
    have eitherSide : cut (Inside n) u x y site = false ∨ cut (Inside n) u y x site = false := by
      rcases partition_after_removal (R := ZeroIn (Inside n) u) x y path with left | other
      · exact Or.inl (cut_false.mpr ⟨color, left⟩)
      · obtain ⟨right⟩ := other
        exact Or.inr (cut_false.mpr ⟨color, ⟨right.map (fun step =>
          ⟨step.1, fun hit => step.2 (Or.symm hit)⟩)⟩⟩)
    have disjoint : cut (Inside n) u x y site = false → cut (Inside n) u y x site ≠ false := by
      intro left right
      obtain ⟨_, ⟨forward⟩⟩ := cut_false.mp left
      obtain ⟨_, ⟨back⟩⟩ := cut_false.mp right
      obtain ⟨backward⟩ := back.reverse (fun step => ⟨⟨step.1.2.1, step.1.1, zero_symm step.1.2.2⟩, by
        rintro (⟨fst, snd⟩ | ⟨fst, snd⟩)
        · exact step.2 (Or.inr ⟨snd, fst⟩)
        · exact step.2 (Or.inl ⟨snd, fst⟩)⟩)
      exact (zero_bridge_of_bad data.trace edge).2 ⟨(forward.map (fun step =>
        ⟨step.1.2.2, step.2⟩)).append (backward.map (fun step =>
          ⟨step.1.2.2, fun hit => step.2 (Or.symm hit)⟩))⟩
    cases first : cut (Inside n) u x y site <;> cases second : cut (Inside n) u y x site <;>
      simp_all only [Bool.true_eq_false, not_true_eq_false, or_self, bit, ↓reduceIte] <;> decide

private theorem board_flow {n} (board : BoardCycle n) :
    board.val.Realizes (Cycle.ofBoard board).increment := by
  have localFlow : LocalThroughputs n board.val board.val.subdivide.increment := by
    intro seg src dst
    rw [← board.val.suppress_subdivide, board.val.subdivide.suppression_flux]
    exact board.val.subdivide.canonical_throughputs n seg src dst
  intro seg
  have flow := finite_extension board.property localFlow seg
  let ext := extendHeight n board.val.subdivide.increment
  let base := board.val.subdivide.increment (0,0)
  change ext seg.dst - base - (ext seg.src - base) = board.val.flux seg
  change ext seg.dst - ext seg.src = board.val.flux seg at flow
  omega

private theorem shortcut_increment {n parent child seg bits} (board : BoardCycle n)
    (eq : board.val = child) (short : Shortcut n parent child seg bits)
    {site : Pt} (inside : Inside n site) :
    (Cycle.ofBoard board).increment site = bit (bits site) - bit (bits (0,0)) := by
  subst child
  let height := bit ∘ extendBits n bits
  have normalized (point : Pt) : (Cycle.ofBoard board).increment point = height point - height (0,0) := by
    apply plane_spread (fun site => (Cycle.ofBoard board).increment site = height site - height (0,0))
      (0,0) (by rw [Cycle.increment_boundary _ (by simp [Interior]), Int.sub_self]) _ point
    rintro src dst ⟨dir,rfl⟩ known
    have flow := board_flow board (incident src dir)
    have other : height (incident src dir).dst - height (incident src dir).src = _ :=
      short.flow (incident src dir)
    rcases incident_endpoints src dir with ends | ends <;>
      rw [← ends.1, ← ends.2] at flow other <;> omega
  have origin : Inside n (0,0) := by simp [Inside]
  simpa only [height, Function.comp_apply, extension_inside inside, extension_inside origin] using normalized site

private theorem shortcut_board {n parent child seg bits} (board : InHive n parent)
    (short : Shortcut n parent child seg bits) : InHive n child := by
  intro idx site corner
  obtain ⟨parentIdx, same⟩ := short.facesFromParent idx
  exact board parentIdx site (same ▸ corner)

theorem split_preserving_left {n h} (feasible : Feasible n h) (parent : Cycle n)
    (pres : Preserving h parent) (insecure : ¬ Secure h parent) :
    ∃ left right : Cycle n, left.length < parent.length ∧ right.length < parent.length ∧
      Preserving h left ∧ ∀ site, parent.increment site = left.increment site + right.increment site := by
  induction parent using Quotient.inductionOn with
  | _ board =>
    have flow := board_flow board
    obtain ⟨offset, bits, norm, whole, data⟩ := normalized_hive_data board.val
      (in_hive_proper board.property) flow feasible pres
    have failure : ∃ seg, DomainRhombus (Inside n) seg ∧
        rh h seg + rh (Cycle.ofBoard board).increment seg < 0 := by
      apply Classical.byContradiction
      exact fun none => insecure (fun seg dom => Int.le_of_not_gt (fun bad => none ⟨seg,dom,bad⟩))
    obtain ⟨seg, dom, neg⟩ := failure
    rw [normalized_rh norm] at neg
    obtain ⟨one, src, dst, top, bot⟩ := (insecure_iff_bad (rh h seg) (feasible seg dom)
      (bits seg.src) (bits seg.dst) (bits seg.tips.1) (bits seg.tips.2) (data.preserving seg dom)).mp neg
    have bad : OriginalBad (Inside n) h bits seg :=
      ⟨dom, one, (extreme_bits _ _ _ _).mpr ⟨src,dst,top,bot⟩⟩
    obtain ⟨dir, hd, he⟩ := source_direction seg
    have seed : BadEdge (Inside n) h bits seg.src seg.dst := ⟨dir, hd, he.symm ▸ bad⟩
    obtain ⟨_, _, walk⟩ := hive_terminal_cut data seed
    obtain ⟨fromPt, toPt, edge, stop, _⟩ := walk.terminal_side (bad_forest data.trace)
      (fun step => step_sound step) seed
    obtain ⟨_, _, first, cutA⟩ := directed_cut_realization board.val flow norm data (bad_edge_symmetric edge)
    obtain ⟨_, _, second, cutB⟩ := directed_cut_realization board.val flow norm data edge
    let left : BoardCycle n := ⟨first, shortcut_board board.property cutA⟩
    let right : BoardCycle n := ⟨second, shortcut_board board.property cutB⟩
    refine ⟨Cycle.ofBoard left, Cycle.ofBoard right, cutA.shorter, cutB.shorter, ?_, ?_⟩
    · intro test valid
      have change : rh (Cycle.ofBoard left).increment test =
          rh (bit ∘ cut (Inside n) bits toPt fromPt) test := by
        simp only [rh, slack, Function.comp_apply, shortcut_increment left rfl cutA valid.1,
          shortcut_increment left rfl cutA valid.2.1, shortcut_increment left rfl cutA valid.2.2.1,
          shortcut_increment left rfl cutA valid.2.2.2]
        omega
      rw [change]
      exact stop test valid
    · intro site
      by_cases inside : Inside n site
      · have origin : Inside n (0,0) := by simp [Inside]
        have base := norm (0,0)
        rw [Cycle.increment_boundary _ (by simp [Interior])] at base
        have here := complementary_bits data whole edge inside
        have there := complementary_bits data whole edge origin
        change (Cycle.ofBoard board).increment site = _
        rw [shortcut_increment left rfl cutA inside, shortcut_increment right rfl cutB inside, norm site]
        omega
      · have rim : ¬ Interior n site := by unfold Interior Inside at *; omega
        rw [Cycle.increment_boundary _ rim, Cycle.increment_boundary _ rim, Cycle.increment_boundary _ rim]
        decide

def FixesFlats {n} (height : Height) (move : Cycle n) : Prop :=
  ∀ seg, DomainRhombus (Inside n) seg → rh height seg = 0 → rh move.increment seg = 0

theorem secure_sums_of_fixed_flats {n h} (feasible : Feasible n h)
    (fixed : ∀ move : Cycle n, Secure h move → FixesFlats h move)
    (parent : Cycle n) (pres : Preserving h parent) :
    FixesFlats h parent ∧ ∃ steps : List (Cycle n), (∀ step ∈ steps, Secure h step) ∧
      ∀ site, parent.increment site = (steps.map fun step => step.increment site).sum := by
  by_cases secure : Secure h parent
  · exact ⟨fixed parent secure, [parent], by simpa using secure, by simp⟩
  obtain ⟨left, right, shorterL, shorterR, presL, total⟩ := split_preserving_left feasible parent pres secure
  obtain ⟨fixL, stepsL, goodL, sumL⟩ := secure_sums_of_fixed_flats feasible fixed left presL
  have linear (seg : Segment) : rh parent.increment seg = rh left.increment seg + rh right.increment seg := by
    simp only [rh, slack, total]
    omega
  have presR : Preserving h right := by
    intro seg dom flat
    have nonneg := pres seg dom flat
    rwa [linear, fixL seg dom flat, Int.zero_add] at nonneg
  obtain ⟨fixR, stepsR, goodR, sumR⟩ := secure_sums_of_fixed_flats feasible fixed right presR
  refine ⟨?_, stepsL ++ stepsR, ?_, ?_⟩
  · intro seg dom flat
    rw [linear, fixL seg dom flat, fixR seg dom flat, Int.zero_add]
  · intro step member
    exact (List.mem_append.mp member).elim (goodL step) (goodR step)
  · intro site
    rw [total, sumL, sumR, List.map_append, EhrhartCells.TypeA.Kostant.sum_append]
termination_by parent.length

theorem centroid_sums_of_three {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (small : signedStretch b 3 ≤ 10) : CentroidSums n h := by
  intro x y z p q nonzero parent pres
  refine (secure_sums_of_fixed_flats (centroid_feasible x y z) ?_ parent pres).2
  intro move secure seg dom flat
  have parallel := secure_parallel_of_value rim x y z nonzero (fiberAdd (fiberAdd x y) z)
    (centroid_plane x y z) small secure
  have plane := plane_add_parallel (centroid_plane x y z) parallel
  have tight := tight_of_plane x.property.1 y.property.1 z.property.1 plane dom flat
  change rh (fun site => centroidHeight x.val y.val z.val site + move.increment site) seg = 0 at tight
  simp only [rh, slack] at flat tight ⊢
  omega

theorem c3_two_laws_iff_three {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3) :
    ((∀ t, signedStretch b t = lineCount t) ∨ (∀ t, signedStretch b t = triangleCount t)) ↔
      signedStretch b 3 ≤ 10 := by
  constructor
  · rintro (line | triangle)
    · rw [line 3]; decide
    · rw [triangle 3]; decide
  · intro small
    exact (c3_two_laws_iff_three_of_sums b three
      (centroid_sums_of_three (HiveLRArrays.boundaryHeight_rim b) small)).mpr small

theorem c3_scale_three_decides {n : Nat} (b : PartitionBoundary n)
    (three : signedMultiplicity b = 3) :
    (signedStretch b 3 = 7 ↔ ∀ t, signedStretch b t = lineCount t) ∧
    (signedStretch b 3 = 10 ↔ ∀ t, signedStretch b t = triangleCount t) := by
  have lineVal : lineCount 3 = 7 := by decide
  have triangleVal : triangleCount 3 = 10 := by decide
  constructor
  · refine ⟨fun value => ?_, fun law => (law 3).trans lineVal⟩
    exact ((c3_two_laws_iff_three b three).mpr (by omega)).resolve_right
      (fun law => by have := law 3; omega)
  · refine ⟨fun value => ?_, fun law => (law 3).trans triangleVal⟩
    exact ((c3_two_laws_iff_three b three).mpr (by omega)).resolve_left
      (fun law => by have := law 3; omega)

#print axioms split_preserving_left
#print axioms secure_sums_of_fixed_flats
#print axioms centroid_sums_of_three
#print axioms c3_two_laws_iff_three
#print axioms c3_scale_three_decides

end LeanPlane
