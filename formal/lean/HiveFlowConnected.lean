import HiveFlowTransport

namespace HiveFlowConnected

open HiveLocal HiveFlowTransport
open HiveRigidity (Height)

private theorem boardSide_coords (n : Nat) (i j : Int) (axis : Axis) :
    BoardSide n ⟨(i,j),axis⟩ ↔ 0 ≤ i ∧ 0 ≤ j ∧ i+j+1 ≤ (n : Int) := by
  cases axis <;> simp [BoardSide, Inside, Segment.src, Segment.dst, neighbor] <;> omega

private def distinct [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => let tail := distinct as; if a ∈ tail then tail else a :: tail

private theorem mem_distinct [DecidableEq α] (a : α) (l : List α) :
    a ∈ distinct l ↔ a ∈ l := by
  induction l generalizing a with
  | nil => simp [distinct]
  | cons b l ih =>
    simp only [distinct]
    split
    · rename_i present
      simp only [ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun eq => eq.symm ▸ (ih b).mp present) id⟩
    · simp [ih]

private theorem nodup_distinct [DecidableEq α] (l : List α) : (distinct l).Nodup := by
  induction l with
  | nil => simp [distinct]
  | cons a l ih =>
    simp only [distinct]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption, ih⟩

/-- Each possible lower coordinate occurs in the side-(n-1) triangle. -/
def boardSides (n : Nat) : List Segment :=
  if n = 0 then [] else
    distinct ((hiveSites (n-1)).flatMap fun p => [⟨p,.east⟩,⟨p,.north⟩,⟨p,.diag⟩])

theorem mem_boardSides {n : Nat} {e : Segment} : e ∈ boardSides n ↔ BoardSide n e := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  rw [boardSide_coords]
  by_cases zero : n = 0
  · simp [boardSides, zero]
    omega
  rw [boardSides, if_neg zero, mem_distinct, List.mem_flatMap]
  constructor
  · rintro ⟨p,hp,atP⟩
    have eq : p = (i,j) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at atP
      rcases atP with h | h | h <;> exact (congrArg Segment.base h).symm
    subst p
    simp only [hiveSites, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at hp
    obtain ⟨a,ha,b,hb,hi,hj⟩ := hp
    omega
  · intro h
    have loc : Inside (n-1) (i,j) := by simp only [Inside, Prod.fst, Prod.snd]; omega
    refine ⟨(i,j),mem_hiveSites loc,?_⟩
    cases axis <;> simp

theorem boardSides_nodup (n : Nat) : (boardSides n).Nodup := by
  unfold boardSides
  split
  · simp
  · exact nodup_distinct _

/-- The L1 norm of the throughput difference. The sign convention on a
side is immaterial to its norm. -/
def closedDistance {n} (x y : ClosedFlow n) : Nat :=
  ((boardSides n).map (fun e => (y.value e - x.value e).natAbs)).sum

def dist {n b} (x y : IntegralHiveFlow n b) : Nat := closedDistance x.current y.current

private theorem all_zero_of_sum_zero {α} (l : List α) (f : α → Nat)
    (zero : (l.map f).sum = 0) : ∀ a ∈ l, f a = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at zero
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact ih (by omega) b hb

theorem dist_zero_iff {n b} {x y : IntegralHiveFlow n b} : dist x y = 0 ↔ x = y := by
  constructor
  · intro zero
    apply IntegralHiveFlow.ext
    apply ClosedFlow.ext
    intro e he
    have eq := all_zero_of_sum_zero _ _ zero e (mem_boardSides.mpr he)
    omega
  · rintro rfl
    simp [dist, closedDistance, List.map_const']

/-- The given difference has positive net flow in the crossing direction. -/
def Agrees (d unit : Int) : Prop := (0 < d ∧ unit = 1) ∨ (d < 0 ∧ unit = -1)

instance (d unit : Int) : Decidable (Agrees d unit) :=
  inferInstanceAs (Decidable ((0 < d ∧ unit = 1) ∨ (d < 0 ∧ unit = -1)))

private theorem signed_cases (O : OrdinaryCycle) (e : Segment) :
    O.signed e = -1 ∨ O.signed e = 0 ∨ O.signed e = 1 := by
  classical
  unfold OrdinaryCycle.signed
  split <;> split <;> decide

noncomputable def supportCount (l : List Segment) (d : Segment → Int) (O : OrdinaryCycle) : Nat :=
  (l.filter fun e => decide (Agrees (d e) (O.signed e))).length

noncomputable def otherCount (l : List Segment) (d : Segment → Int) (O : OrdinaryCycle) : Nat :=
  (l.filter fun e => decide (O.signed e ≠ 0 ∧ ¬ Agrees (d e) (O.signed e))).length

private theorem single_gain (d u : Int) (unit : u = -1 ∨ u = 0 ∨ u = 1) :
    d.natAbs + (if u ≠ 0 ∧ ¬ Agrees d u then 1 else 0) =
    (d-u).natAbs + (if Agrees d u then 1 else 0) := by
  rcases unit with rfl | rfl | rfl <;>
    by_cases pos : 0 < d <;> by_cases neg : d < 0 <;>
    simp [Agrees, pos, neg] <;> omega

private theorem length_filter_cons (P : α → Prop) [DecidablePred P] (e : α) (l : List α) :
    ((e :: l).filter fun a => decide (P a)).length =
      (l.filter fun a => decide (P a)).length + (if P e then 1 else 0) := by
  by_cases h : P e <;> simp [h]

/-- The exact gain is one per agreeing crossing, minus one per remaining
crossing. Edges not visited by the cycle contribute zero. -/
theorem distance_gain {n} {x z y : ClosedFlow n} {O : OrdinaryCycle}
    (step : CycleDifference x z O) :
    closedDistance x y + otherCount (boardSides n) (fun e => y.value e - x.value e) O =
    closedDistance z y + supportCount (boardSides n) (fun e => y.value e - x.value e) O := by
  let d := fun e => y.value e - x.value e
  let after := fun e => y.value e - z.value e
  have sumGain (l : List Segment) (onBoard : ∀ e ∈ l, BoardSide n e) :
      (l.map fun e => (d e).natAbs).sum + otherCount l d O =
        (l.map fun e => (after e).natAbs).sum + supportCount l d O := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have tail := ih (fun s hs => onBoard s (List.mem_cons_of_mem _ hs))
      have changeAtEdge := cycleDifference_iff.mp step e (onBoard e (by simp))
      have residual : after e = d e - O.signed e := by dsimp [after,d]; omega
      have one := single_gain (d e) (O.signed e) (signed_cases O e)
      rw [← residual] at one
      simp only [supportCount, otherCount, List.map_cons, List.sum_cons, length_filter_cons] at tail ⊢
      omega
  exact sumGain _ (fun _ => mem_boardSides.mp)

/-- Lemma 8.2 for the actual drawn ordinary cycle and the actual step. -/
theorem lemma82 {n b} {x z y : IntegralHiveFlow n b} {O : OrdinaryCycle}
    (onBoard : InHive n O.suppress) (step : CycleDifference x.current z.current O)
    (majority : otherCount (boardSides n) (fun e => y.current.value e - x.current.value e) O <
      supportCount (boardSides n) (fun e => y.current.value e - x.current.value e) O) :
    SourceStep x z ∧ dist z y < dist x y := by
  have gain := distance_gain (y := y.current) step
  exact ⟨⟨O,onBoard,step⟩, by unfold dist; omega⟩

/-- Proposition 8.1 on the same integral graph as Theorem 3.12. A witness
is a feasible unit augmentation by an ordinary cycle, with strict descent. -/
def Proposition81 : Prop :=
  ∀ n : Nat, 0 < n → ∀ b : PartitionBoundary n, ∀ x y : IntegralHiveFlow n b.flux,
    x ≠ y → ∃ z, SourceStep x z ∧ dist z y < dist x y

theorem decreasing_walk_of_descent {n b}
    (step : ∀ x y : IntegralHiveFlow n b, x ≠ y → ∃ z, SourceStep x z ∧ dist z y < dist x y) :
    ∀ x y : IntegralHiveFlow n b,
      Nonempty (Walk (fun a z => SourceStep a z ∧ dist z y < dist a y) x y) := by
  intro x y
  have reach (m : Nat) : ∀ a : IntegralHiveFlow n b, dist a y = m →
      Nonempty (Walk (fun a z => SourceStep a z ∧ dist z y < dist a y) a y) := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro a hm
      by_cases same : a = y
      · subst a
        exact ⟨Walk.nil y⟩
      · obtain ⟨z,edge,progress⟩ := step a y same
        have below : dist z y < m := by simpa only [hm] using progress
        obtain ⟨tail⟩ := ih (dist z y) below z rfl
        exact ⟨Walk.cons ⟨edge,progress⟩ tail⟩
  exact reach (dist x y) x rfl

theorem flowConnected_of_descent {n b}
    (step : ∀ x y : IntegralHiveFlow n b, x ≠ y → ∃ z, SourceStep x z ∧ dist z y < dist x y) :
    FlowConnected n b := by
  intro x y
  obtain ⟨walk⟩ := decreasing_walk_of_descent step x y
  exact ⟨walk.map (fun h => h.1)⟩

theorem biConnected_of_proposition81 (localStep : Proposition81) : BIConnected := by
  intro n positive b
  exact flowConnected_of_descent (localStep n positive b)

/-! Ordinary passages, drawn support and unit augmentation. -/

private theorem signed_pos_iff (O : OrdinaryCycle) (e : Segment) :
    O.signed e = 1 ↔ O.startsAt e (minusFace e) := by
  classical
  rw [← O.suppression_flux]
  have forward := O.passage_iff e (Or.inr ⟨rfl,rfl⟩)
  by_cases visit : O.suppress.seen (minusFace e) (plusFace e)
  · simp [ProjectedCycle.flux, visit, O.suppress.no_reverse visit, forward.mp visit]
  · rw [← forward]
    by_cases reverse : O.suppress.seen (plusFace e) (minusFace e) <;>
      simp [ProjectedCycle.flux, visit, reverse]

private theorem signed_neg_iff (O : OrdinaryCycle) (e : Segment) :
    O.signed e = -1 ↔ O.startsAt e (plusFace e) := by
  classical
  rw [← O.suppression_flux]
  have backward := O.passage_iff e (Or.inl ⟨rfl,rfl⟩)
  by_cases visit : O.suppress.seen (plusFace e) (minusFace e)
  · simp [ProjectedCycle.flux, visit, O.suppress.no_reverse visit, backward.mp visit]
  · rw [← backward]
    by_cases reverse : O.suppress.seen (minusFace e) (plusFace e) <;>
      simp [ProjectedCycle.flux, visit, reverse]

theorem signed_nonzero_iff_white (O : OrdinaryCycle) (e : Segment) :
    O.signed e ≠ 0 ↔ ∃ i, O.white i = e := by
  constructor
  · intro nonzero
    rcases signed_cases O e with neg | zero | pos
    · obtain ⟨i,hi,_⟩ := (signed_neg_iff O e).mp neg
      exact ⟨i,hi⟩
    · exact (nonzero zero).elim
    · obtain ⟨i,hi,_⟩ := (signed_pos_iff O e).mp pos
      exact ⟨i,hi⟩
  · rintro ⟨i,rfl⟩
    rcases O.passage i with h | h
    · rw [(signed_neg_iff O _).mpr ⟨i,rfl,h.1⟩]
      decide
    · rw [(signed_pos_iff O _).mpr ⟨i,rfl,h.1⟩]
      decide

private def alongStored {n} (a : HalfArc n) : Bool :=
  match a.side with
  | .plus => a.fromWhite
  | .minus => !a.fromWhite

private theorem half_net {n} (x : ClosedFlow n) (a : HalfArc n) :
    x.halves.net a = if alongStored a then x.value a.edge else -x.value a.edge := by
  obtain ⟨e,he,side,dir⟩ := a
  cases side <;> cases dir <;> simp [alongStored, HalfFlow.net, ClosedFlow.halves, oriented]

private theorem oriented_cycle_net {n} (O : OrdinaryCycle) (a : HalfArc n) :
    cycleNet O a = if alongStored a then O.signed a.edge else -O.signed a.edge := by
  obtain ⟨e,he,side,dir⟩ := a
  cases side <;> cases dir
  · change cycleNet O (HalfArc.reverse ⟨e,he,.plus,true⟩) = -O.signed e
    rw [cycleNet_reverse, cycleNet_plus]
  · exact cycleNet_plus O e he
  · change cycleNet O (HalfArc.reverse ⟨e,he,.minus,true⟩) = O.signed e
    rw [cycleNet_reverse, cycleNet_minus, Int.neg_neg]
  · exact cycleNet_minus O e he

/-- Positive support on each directed half-arc actually followed by the
cycle is equivalent to conformity on its crossed primal side. -/
theorem drawn_arc_positive_iff {n} (x y : ClosedFlow n) (O : OrdinaryCycle) (a : HalfArc n)
    (used : cycleNet O a = 1) :
    (0 < y.halves.net a - x.halves.net a) ↔ Agrees (y.value a.edge - x.value a.edge) (O.signed a.edge) := by
  rw [half_net, half_net]
  rw [oriented_cycle_net] at used
  cases direction : alongStored a <;> simp only [direction, Bool.false_eq_true, ↓reduceIte] at used ⊢
  · have sign : O.signed a.edge = -1 := by omega
    simp [Agrees,sign]
    omega
  · simp [Agrees,used]

theorem agrees_iff_drawn_support {n} (x y : ClosedFlow n) (O : OrdinaryCycle)
    (e : Segment) (he : BoardSide n e) (crossed : O.signed e ≠ 0) :
    Agrees (y.value e - x.value e) (O.signed e) ↔
      ∀ a : HalfArc n, a.edge = e → cycleNet O a = 1 →
        0 < y.halves.net a - x.halves.net a := by
  constructor
  · intro agrees a eq used
    exact (drawn_arc_positive_iff x y O a used).mpr (by simpa only [eq] using agrees)
  · intro support
    rcases signed_cases O e with sign | sign | sign
    · let a : HalfArc n := ⟨e,he,.minus,true⟩
      have used : cycleNet O a = 1 := by rw [cycleNet_minus,sign]; decide
      exact (drawn_arc_positive_iff x y O a used).mp (support a rfl used)
    · exact (crossed sign).elim
    · let a : HalfArc n := ⟨e,he,.plus,true⟩
      have used := (cycleNet_plus O e he).trans sign
      exact (drawn_arc_positive_iff x y O a used).mp (support a rfl used)

private theorem list_length_eq_of_same_mem {α : Type} [DecidableEq α] {l k : List α}
    (hl : l.Nodup) (hk : k.Nodup) (mem : ∀ a, a ∈ l ↔ a ∈ k) : l.length = k.length := by
  apply Nat.le_antisymm
  · exact @nodup_length_le_cover α _ l k hl (fun a h => (mem a).mp h)
  · exact @nodup_length_le_cover α _ k l hk (fun a h => (mem a).mpr h)

private theorem nodup_ofFn {α} {k} (f : Fin k → α)
    (inj : ∀ {i j}, f i = f j → i = j) : (List.ofFn f).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj lt eq
  simp only [List.getElem_ofFn] at eq
  have h := congrArg Fin.val (inj eq)
  exact (Nat.ne_of_lt lt) h

theorem count_crossed {n} (O : OrdinaryCycle) (board : InHive n O.suppress) :
    ((boardSides n).filter fun e => decide (O.signed e ≠ 0)).length = O.count := by
  rw [← List.length_ofFn (f := O.white)]
  apply list_length_eq_of_same_mem
  · exact List.filter_sublist.nodup (boardSides_nodup n)
  · exact nodup_ofFn _ O.whiteSimple
  · intro e
    rw [List.mem_filter, decide_eq_true_eq, List.mem_ofFn, signed_nonzero_iff_white]
    exact ⟨And.right, fun hit => ⟨mem_boardSides.mpr (by
      obtain ⟨i,rfl⟩ := hit
      exact (cycle_uses_internal_midpoint O board i).1),hit⟩⟩

theorem signed_counts_partition (l : List Segment) (d : Segment → Int) (O : OrdinaryCycle) :
    supportCount l d O + otherCount l d O =
      (l.filter fun e => decide (O.signed e ≠ 0)).length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [supportCount, otherCount, length_filter_cons] at ih ⊢
    by_cases active : O.signed e ≠ 0
    · by_cases agree : Agrees (d e) (O.signed e)
      · have bad : ¬ (O.signed e ≠ 0 ∧ ¬ Agrees (d e) (O.signed e)) := fun h => h.2 agree
        rw [if_pos active, if_pos agree, if_neg bad]
        omega
      · rw [if_pos active, if_neg agree, if_pos (And.intro active agree)]
        omega
    · have disagree : ¬ Agrees (d e) (O.signed e) := by
        have zero := Classical.byContradiction active
        simp [Agrees, zero]
      have bad : ¬ (O.signed e ≠ 0 ∧ ¬ Agrees (d e) (O.signed e)) := fun h => active h.1
      simpa only [if_neg disagree, if_neg active, if_neg bad, Nat.add_zero] using ih

/-- Both traveled half-arcs over a crossed side have the same conformity.
Thus a strict majority of the `2 * O.count` traveled half-arcs is exactly
a strict majority of the crossed sides counted here. -/
theorem lemma82_majority {n b} {x z y : IntegralHiveFlow n b} {O : OrdinaryCycle}
    (board : InHive n O.suppress) (step : CycleDifference x.current z.current O)
    (majority : O.count < 2 * supportCount (boardSides n)
      (fun e => y.current.value e - x.current.value e) O) :
    SourceStep x z ∧ dist z y < dist x y := by
  have partition := signed_counts_partition (boardSides n) (fun e => y.current.value e - x.current.value e) O
  rw [count_crossed O board] at partition
  exact lemma82 board step (by omega)

private noncomputable def arcsAt (n : Nat) (e : Segment) : List (HalfArc n) := by
  classical
  exact if he : BoardSide n e then
    [⟨e,he,.plus,true⟩,⟨e,he,.plus,false⟩,⟨e,he,.minus,true⟩,⟨e,he,.minus,false⟩]
  else []

/-- All directed half-arcs with unit net passage in the actual cycle. -/
noncomputable def drawnArcs (n : Nat) (O : OrdinaryCycle) : List (HalfArc n) :=
  ((boardSides n).flatMap (arcsAt n)).filter fun a => decide (cycleNet O a = 1)

noncomputable def supportedArcs {n} (O : OrdinaryCycle) (x y : ClosedFlow n) : List (HalfArc n) :=
  (drawnArcs n O).filter fun a => decide (0 < y.halves.net a - x.halves.net a)

private theorem drawn_at_side {n} (O : OrdinaryCycle) (e : Segment) (he : BoardSide n e) :
    ((arcsAt n e).filter fun a => decide (cycleNet O a = 1)).length =
      if O.signed e ≠ 0 then 2 else 0 := by
  rcases signed_cases O e with sign | sign | sign <;>
    simp [arcsAt, he, oriented_cycle_net, alongStored, sign]

private theorem arc_at_side {n e} {a : HalfArc n} (mem : a ∈ arcsAt n e) : a.edge = e := by
  classical
  unfold arcsAt at mem
  split at mem
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> rfl
  · simp at mem

private theorem mem_arcsAt {n} (a : HalfArc n) : a ∈ arcsAt n a.edge := by
  obtain ⟨e,he,side,dir⟩ := a
  cases side <;> cases dir <;> simp [arcsAt,he]

private theorem arcsAt_nodup (n : Nat) (e : Segment) : (arcsAt n e).Nodup := by
  classical
  unfold arcsAt
  split
  · simp [List.nodup_cons]
  · simp

theorem drawnArcs_nodup (n : Nat) (O : OrdinaryCycle) : (drawnArcs n O).Nodup := by
  apply List.filter_sublist.nodup
  rw [List.Nodup, List.pairwise_flatMap]
  constructor
  · intro e _
    exact arcsAt_nodup n e
  · apply (boardSides_nodup n).imp
    intro e t different a ha b hb eq
    have same := congrArg HalfArc.edge eq
    rw [arc_at_side ha, arc_at_side hb] at same
    exact different same

theorem mem_drawnArcs {n} (O : OrdinaryCycle) (a : HalfArc n) : a ∈ drawnArcs n O ↔ cycleNet O a = 1 := by
  rw [drawnArcs, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right,fun used => ⟨List.mem_flatMap.mpr ⟨a.edge,mem_boardSides.mpr a.onBoard,mem_arcsAt a⟩,used⟩⟩

private theorem supported_at_side {n} (x y : ClosedFlow n) (O : OrdinaryCycle) (e : Segment)
    (he : BoardSide n e) :
    (((arcsAt n e).filter fun a => decide (cycleNet O a = 1)).filter fun a =>
      decide (0 < y.halves.net a - x.halves.net a)).length =
      if Agrees (y.value e - x.value e) (O.signed e) then 2 else 0 := by
  let l := (arcsAt n e).filter fun a => decide (cycleNet O a = 1)
  let d := y.value e - x.value e
  have equivalent (a : HalfArc n) (mem : a ∈ l) :
      (0 < y.halves.net a - x.halves.net a) ↔ Agrees d (O.signed e) := by
    obtain ⟨atSide,used⟩ := List.mem_filter.mp mem
    simpa only [arc_at_side atSide] using drawn_arc_positive_iff x y O a (of_decide_eq_true used)
  change (l.filter _).length = if Agrees d (O.signed e) then 2 else 0
  by_cases agree : Agrees d (O.signed e)
  · rw [if_pos agree, List.length_filter_eq_length_iff.mpr (fun a ha => decide_eq_true ((equivalent a ha).mpr agree))]
    have nonzero : O.signed e ≠ 0 := by rcases agree with ⟨_,sign⟩ | ⟨_,sign⟩ <;> omega
    simpa only [if_pos nonzero] using drawn_at_side O e he
  · rw [if_neg agree]
    have empty : (l.filter fun a => decide (0 < y.halves.net a - x.halves.net a)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨mem,positive⟩ := List.mem_filter.mp ha
      exact agree ((equivalent a mem).mp (of_decide_eq_true positive))
    rw [empty]
    rfl

private theorem length_flatMap_two {n} (l : List Segment) (perSide : Segment → List (HalfArc n))
    (P : Segment → Prop) [DecidablePred P]
    (atSide : ∀ e ∈ l, (perSide e).length = if P e then 2 else 0) :
    (l.flatMap perSide).length = 2 * (l.filter fun e => decide (P e)).length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.flatMap_cons, List.length_append, length_filter_cons]
    rw [ih (fun s hs => atSide s (List.mem_cons_of_mem _ hs)), atSide e (by simp)]
    split <;> omega

theorem drawn_arc_counts {n} (x y : ClosedFlow n) (O : OrdinaryCycle) (board : InHive n O.suppress) :
    (drawnArcs n O).length = 2 * O.count ∧
    (supportedArcs O x y).length = 2 * supportCount (boardSides n) (fun e => y.value e - x.value e) O := by
  constructor
  · rw [drawnArcs, List.filter_flatMap, ← count_crossed O board]
    exact length_flatMap_two _ _ (fun e => O.signed e ≠ 0)
      (fun e he => drawn_at_side O e (mem_boardSides.mp he))
  · rw [supportedArcs, drawnArcs, List.filter_flatMap, List.filter_flatMap]
    exact length_flatMap_two _ _ (fun e => Agrees (y.value e - x.value e) (O.signed e))
      (fun e he => supported_at_side x y O e (mem_boardSides.mp he))

theorem lemma82_half_arcs {n b} {x z y : IntegralHiveFlow n b} {O : OrdinaryCycle}
    (board : InHive n O.suppress) (step : CycleDifference x.current z.current O)
    (majority : (drawnArcs n O).length < 2 * (supportedArcs O x.current y.current).length) :
    SourceStep x z ∧ dist z y < dist x y := by
  obtain ⟨total,supported⟩ := drawn_arc_counts x.current y.current O board
  exact lemma82_majority board step (by omega)

private def ClosedFlow.plus {n} (x y : ClosedFlow n) : ClosedFlow n where
  value e := x.value e + y.value e
  offBoard e he := by rw [x.offBoard e he, y.offBoard e he]; rfl
  upright i j hi hj hn := by
    have a := x.upright i j hi hj hn
    have b := y.upright i j hi hj hn
    omega
  inverted i j hi hj hn := by
    have a := x.inverted i j hi hj hn
    have b := y.inverted i j hi hj hn
    omega

def difference {n} (x y : ClosedFlow n) : ClosedFlow n where
  value e := y.value e - x.value e
  offBoard e he := by rw [x.offBoard e he, y.offBoard e he]; rfl
  upright i j hi hj hn := by
    have a := x.upright i j hi hj hn
    have b := y.upright i j hi hj hn
    omega
  inverted i j hi hj hn := by
    have a := x.inverted i j hi hj hn
    have b := y.inverted i j hi hj hn
    omega

theorem difference_half_net {n} (x y : ClosedFlow n) (a : HalfArc n) :
    (difference x y).halves.net a = y.halves.net a - x.halves.net a := by
  simp only [half_net, difference]
  split <;> omega

theorem mem_supportedArcs {n} (O : OrdinaryCycle) (x y : ClosedFlow n) (a : HalfArc n) :
    a ∈ supportedArcs O x y ↔ cycleNet O a = 1 ∧ 0 < (difference x y).halves.reduced a := by
  rw [supportedArcs, List.mem_filter, decide_eq_true_eq, mem_drawnArcs, ← difference_half_net]
  have align : 0 < (difference x y).halves.net a ↔ 0 < (difference x y).halves.reduced a := by
    unfold HalfFlow.reduced
    by_cases nonnegative : 0 ≤ (difference x y).halves.net a
    · rw [Int.max_eq_left nonnegative]
    · rw [Int.max_eq_right (by omega)]
      omega
  rw [align]

def ZeroRim {n} (d : ClosedFlow n) : Prop := ∀ e, RimSegment n e → d.value e = 0

theorem difference_zeroRim {n b} (x y : IntegralHiveFlow n b) :
    ZeroRim (difference x.current y.current) := by
  intro e he
  change y.current.value e - x.current.value e = 0
  rw [x.rim e he, y.rim e he, Int.sub_self]

noncomputable def cycleFlow (n : Nat) (O : OrdinaryCycle) : ClosedFlow n := gradient n O.increment

theorem cycleFlow_value {n} (O : OrdinaryCycle) {e : Segment} (he : BoardSide n e) :
    (cycleFlow n O).value e = O.signed e :=
  (gradient_value he).trans (O.signed_primitive e)

theorem cycleFlow_zeroRim {n} (O : OrdinaryCycle) (board : InHive n O.suppress) : ZeroRim (cycleFlow n O) := by
  intro e he
  rw [cycleFlow_value O ⟨he.1,he.2.1⟩, ← O.suppression_flux]
  have inactive := in_hive_proper board e he
  simp [ProjectedCycle.flux, inactive.1, inactive.2]

def slackSides (e : Segment) : Segment × Segment :=
  let (i,j) := e.base
  match e.axis with
  | .east => (northSide (i+1) (j-1), northSide i j)
  | .north => (eastSide (i-1) (j+1), eastSide i j)
  | .diag => (eastSide i j, eastSide i (j+1))

theorem slack_eq_terms (v : Segment → Int) (e : Segment) :
    flowSlack v e = v (slackSides e).1 - v (slackSides e).2 := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  cases axis <;> rfl

theorem slackSides_on_board {n e} (he : DomainRhombus (Inside n) e) :
    BoardSide n (slackSides e).1 ∧ BoardSide n (slackSides e).2 := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  rcases he with ⟨src,dst,plus,minus⟩
  cases axis
  · exact ⟨⟨minus, by simpa [slackSides, northSide, Segment.dst, neighbor, Int.sub_add_cancel] using dst⟩,⟨src,plus⟩⟩
  · exact ⟨⟨plus, by simpa [slackSides, eastSide, Segment.dst, neighbor, Int.sub_add_cancel] using dst⟩,⟨src,minus⟩⟩
  · exact ⟨⟨plus,src⟩,⟨dst,minus⟩⟩

def SlackSafe {n} (x : ClosedFlow n) (O : OrdinaryCycle) : Prop :=
  ∀ e, DomainRhombus (Inside n) e → 0 ≤ flowSlack x.value e + flowSlack O.signed e

/-- A secure cycle has a unique feasible augmentation by that very cycle. -/
theorem slackSafe_iff_augment {n b} (x : IntegralHiveFlow n b) (O : OrdinaryCycle)
    (board : InHive n O.suppress) :
    SlackSafe x.current O ↔ ∃ z : IntegralHiveFlow n b, CycleDifference x.current z.current O := by
  constructor
  · intro safe
    let c := cycleFlow n O
    let a := ClosedFlow.plus x.current c
    have zero := cycleFlow_zeroRim O board
    let z : IntegralHiveFlow n b := ⟨a,by
      intro e he
      have hs := slackSides_on_board he
      have h := safe e he
      simp only [slack_eq_terms] at h ⊢
      simp only [a, ClosedFlow.plus, c, cycleFlow_value O hs.1, cycleFlow_value O hs.2]
      omega,
      fun e he => by
        change x.current.value e + c.value e = b e he
        rw [zero e he, Int.add_zero, x.rim e he]⟩
    refine ⟨z,cycleDifference_iff.mpr (fun e he => ?_)⟩
    change x.current.value e + c.value e - x.current.value e = O.signed e
    rw [cycleFlow_value O he]
    omega
  · rintro ⟨z,step⟩ e he
    have hs := slackSides_on_board he
    have p := cycleDifference_iff.mp step _ hs.1
    have q := cycleDifference_iff.mp step _ hs.2
    have feasible := z.feasible e he
    simp only [slack_eq_terms] at feasible ⊢
    omega

theorem augmentation_unique {n b} {x z w : IntegralHiveFlow n b} {O : OrdinaryCycle}
    (stepZ : CycleDifference x.current z.current O) (stepW : CycleDifference x.current w.current O) : z = w := by
  apply IntegralHiveFlow.ext
  apply ClosedFlow.ext
  intro e he
  have h := (cycleDifference_iff.mp stepZ e he).trans (cycleDifference_iff.mp stepW e he).symm
  omega

theorem proposition81_iff_secure_cycle : Proposition81 ↔
    ∀ n : Nat, 0 < n → ∀ b : PartitionBoundary n, ∀ x y : IntegralHiveFlow n b.flux,
      x ≠ y → ∃ (O : OrdinaryCycle) (z : IntegralHiveFlow n b.flux),
        InHive n O.suppress ∧ SlackSafe x.current O ∧ CycleDifference x.current z.current O ∧
        dist z y < dist x y := by
  constructor
  · intro h n hn b x y ne
    obtain ⟨z,⟨O,board,step⟩,decrease⟩ := h n hn b x y ne
    exact ⟨O,z,board,(slackSafe_iff_augment x O board).mpr ⟨z,step⟩,step,decrease⟩
  · intro h n hn b x y ne
    obtain ⟨O,z,board,_,step,decrease⟩ := h n hn b x y ne
    exact ⟨z,⟨O,board,step⟩,decrease⟩

/-! Extract a conforming cycle from a nonzero circulation. -/

def Supported (v : Segment → Int) (e : Segment) (f g : Face) : Prop :=
  (f = minusFace e ∧ g = plusFace e ∧ 0 < v e) ∨
  (f = plusFace e ∧ g = minusFace e ∧ v e < 0)

private theorem Supported.adjacent {v e f g} (h : Supported v e f g) :
    SameEdge (plusFace e) (minusFace e) f g := by
  rcases h with p | q
  · exact Or.inr ⟨p.1,p.2.1⟩
  · exact Or.inl ⟨q.1,q.2.1⟩

private theorem Supported.start_unique {v e f g f' g'} (h : Supported v e f g)
    (h' : Supported v e f' g') : f = f' := by
  rcases h with ⟨a,_,s⟩ | ⟨a,_,s⟩ <;> rcases h' with ⟨b,_,t⟩ | ⟨b,_,t⟩
  · exact a.trans b.symm
  · omega
  · omega
  · exact a.trans b.symm

private theorem boardFace_coords (n : Nat) (i j : Int) (upper : Bool) :
    BoardFace n ⟨i,j,upper⟩ ↔ 0 ≤ i ∧ 0 ≤ j ∧ i+j+(if upper then 2 else 1) ≤ (n : Int) := by
  cases upper <;> simp [BoardFace, Corners, Inside] <;> omega

private theorem Supported.on_board {n} {d : ClosedFlow n} (rim : ZeroRim d) {e f g}
    (h : Supported d.value e f g) : BoardFace n f ∧ BoardFace n g := by
  have nonzero : d.value e ≠ 0 := by rcases h with ⟨_,_,p⟩ | ⟨_,_,p⟩ <;> omega
  have onSide : BoardSide n e := Classical.byContradiction (fun h => nonzero (d.offBoard e h))
  have noRim : ¬ RimSegment n e := fun h => nonzero (rim e h)
  have upright := upright_face_on_board onSide
  have inverted : BoardFace n ((invertedSide e).face e) :=
    Classical.byContradiction fun h => noRim ((inverted_face_off_board_iff onSide).mp h)
  have sides : BoardFace n (plusFace e) ∧ BoardFace n (minusFace e) := by
    obtain ⟨p,axis⟩ := e
    cases axis
    · exact ⟨upright,inverted⟩
    · exact ⟨inverted,upright⟩
    · exact ⟨upright,inverted⟩
  rcases h with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
  · exact sides.symm
  · exact sides

private theorem upright_incoming {v e f i j} (h : Supported v e f ⟨i,j,false⟩) :
    0 < v (eastSide i j) ∨ 0 < v (diagonal i j) ∨ v (northSide i j) < 0 := by
  obtain ⟨⟨a,b⟩,axis⟩ := e
  rcases h with ⟨_,finish,sign⟩ | ⟨_,finish,sign⟩ <;> cases axis <;>
    simp only [plusFace, minusFace, Face.mk.injEq, Bool.false_eq_true, and_false, and_true] at finish
  · obtain ⟨rfl,rfl⟩ := finish
    exact Or.inl sign
  · obtain ⟨rfl,rfl⟩ := finish
    exact Or.inr (Or.inl sign)
  · obtain ⟨rfl,rfl⟩ := finish
    exact Or.inr (Or.inr sign)

private theorem inverted_incoming {v e f i j} (h : Supported v e f ⟨i,j,true⟩) :
    0 < v (northSide (i+1) j) ∨ v (eastSide i (j+1)) < 0 ∨ v (diagonal i j) < 0 := by
  obtain ⟨⟨a,b⟩,axis⟩ := e
  rcases h with ⟨_,finish,sign⟩ | ⟨_,finish,sign⟩ <;> cases axis <;>
    simp only [plusFace, minusFace, Face.mk.injEq, Bool.true_eq_false, and_false, and_true] at finish
  · have eq : a = i+1 := by omega
    obtain ⟨_,rfl⟩ := finish
    exact Or.inl (eq ▸ sign)
  · have eq : b = j+1 := by omega
    obtain ⟨rfl,_⟩ := finish
    exact Or.inr (Or.inl (eq ▸ sign))
  · obtain ⟨rfl,rfl⟩ := finish
    exact Or.inr (Or.inr sign)

private theorem exit_of_incoming {n} {d : ClosedFlow n} (rim : ZeroRim d) {e f g}
    (incoming : Supported d.value e f g) : ∃ t h, Supported d.value t g h := by
  have onBoard := (incoming.on_board rim).2
  obtain ⟨i,j,upper⟩ := g
  have coords := (boardFace_coords n i j upper).mp onBoard
  cases upper
  · have balanced := d.upright i j coords.1 coords.2.1 coords.2.2
    have input := upright_incoming incoming
    have output : d.value (eastSide i j) < 0 ∨ d.value (diagonal i j) < 0 ∨
        0 < d.value (northSide i j) := by omega
    rcases output with a | b | c
    · exact ⟨eastSide i j,_,Or.inr ⟨rfl,rfl,a⟩⟩
    · exact ⟨diagonal i j,_,Or.inr ⟨rfl,rfl,b⟩⟩
    · exact ⟨northSide i j,_,Or.inl ⟨rfl,rfl,c⟩⟩
  · have balanced := d.inverted i j coords.1 coords.2.1 coords.2.2
    have input := inverted_incoming incoming
    have output : d.value (northSide (i+1) j) < 0 ∨ 0 < d.value (eastSide i (j+1)) ∨
        0 < d.value (diagonal i j) := by omega
    rcases output with a | b | c
    · refine ⟨northSide (i+1) j,_,Or.inr ⟨?_,rfl,a⟩⟩
      simp [northSide, plusFace, Int.add_sub_cancel]
    · refine ⟨eastSide i (j+1),_,Or.inl ⟨?_,rfl,b⟩⟩
      simp [eastSide, minusFace, Int.add_sub_cancel]
    · exact ⟨diagonal i j,_,Or.inl ⟨rfl,rfl,c⟩⟩

private def faceCover (n : Nat) : List Face :=
  (hiveSites (n-1)).flatMap fun (i,j) => [⟨i,j,false⟩, ⟨i,j,true⟩]

private theorem mem_faceCover {n f} (h : BoardFace n f) : f ∈ faceCover n := by
  obtain ⟨i,j,upper⟩ := f
  have coords := (boardFace_coords n i j upper).mp h
  have loc : Inside (n-1) (i,j) := by
    simp only [Inside, Prod.fst, Prod.snd]
    split at coords <;> omega
  apply List.mem_flatMap.mpr
  refine ⟨(i,j),mem_hiveSites loc,?_⟩
  cases upper <;> simp

private theorem earliest {P : Nat → Prop} (m : Nat) (h : P m) :
    ∃ j, P j ∧ ∀ i, i < j → ¬ P i := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases earlier : ∃ i, i < m ∧ P i
    · obtain ⟨i,lt,hit⟩ := earlier
      exact ih i lt hit
    · exact ⟨m,h,fun i lt hit => earlier ⟨i,lt,hit⟩⟩

private theorem cyclic_word_of_finite {α : Type} [DecidableEq α] {R : α → α → Prop}
    (cover : List α) (f : Nat → α) (finite : ∀ i, f i ∈ cover)
    (walk : ∀ i, R (f i) (f (i+1))) :
    ∃ (k : Nat) (word : Fin k → α), 0 < k ∧
      (∀ i j, word i = word j → i = j) ∧ ∀ i, R (word i) (word (cyclicNext i)) := by
  classical
  let P (j : Nat) := ∃ i, i < j ∧ f i = f j
  have collision : ∃ j, P j := by
    apply Classical.byContradiction
    intro none
    let sample : Fin (cover.length+1) → α := fun i => f i
    have unique {i j : Fin (cover.length+1)} (eq : sample i = sample j) : i = j := by
      apply Fin.ext
      by_cases h : i.val < j.val
      · exact (none ⟨j, i, h, eq⟩).elim
      · by_cases h' : j.val < i.val
        · exact (none ⟨i, j, h', eq.symm⟩).elim
        · omega
    have len := nodup_length_le_cover (List.ofFn sample) cover (nodup_ofFn _ unique) (by
      intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact finite i)
    simp only [List.length_ofFn] at len
    omega
  obtain ⟨b,hb⟩ := collision
  obtain ⟨j,⟨i,lt,close⟩,first⟩ := earliest b hb
  let word : Fin (j-i) → α := fun t => f (i+t.val)
  refine ⟨j-i,word,by omega,?_,?_⟩
  · intro a b eq
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    by_cases h : a.val < b.val
    · exact (first (i+b.val) (by omega) ⟨i+a.val,by omega,eq⟩).elim
    · by_cases h' : b.val < a.val
      · exact (first (i+a.val) (by omega) ⟨i+b.val,by omega,eq.symm⟩).elim
      · omega
  · intro a
    have ha := a.isLt
    change R (f (i+a.val)) (f (i+(cyclicNext a).val))
    unfold cyclicNext
    split
    · simpa only [Nat.add_assoc] using walk (i+a.val)
    · have eq : i+a.val+1 = j := by omega
      have h := walk (i+a.val)
      rw [eq] at h
      simpa only [Nat.add_zero, close] using h

/-- Every crossing of the cycle points in the direction of the circulation. -/
def Conforms {n} (d : ClosedFlow n) (O : OrdinaryCycle) : Prop :=
  ∀ e, O.signed e ≠ 0 → Agrees (d.value e) (O.signed e)

/-- Kirchhoff and zero rim flux suffice to extract a genuine conforming
ordinary cycle. No rhombus-slack inequalities enter this extraction. -/
theorem extract_conforming_cycle {n} (d : ClosedFlow n) (rim : ZeroRim d)
    (nonzero : ∃ e, d.value e ≠ 0) : ∃ O : OrdinaryCycle, InHive n O.suppress ∧ Conforms d O := by
  classical
  let Active := {g : Face // ∃ f e, Supported d.value e f g}
  obtain ⟨e,he⟩ := nonzero
  have seed : Nonempty Active := by
    by_cases pos : 0 < d.value e
    · exact ⟨⟨plusFace e,minusFace e,e,Or.inl ⟨rfl,rfl,pos⟩⟩⟩
    · exact ⟨⟨minusFace e,plusFace e,e,Or.inr ⟨rfl,rfl,by omega⟩⟩⟩
  have successor (f : Active) : ∃ g : Active, ∃ e, Supported d.value e f.val g.val := by
    obtain ⟨prior,e,incoming⟩ := f.property
    obtain ⟨t,g,outgoing⟩ := exit_of_incoming rim incoming
    exact ⟨⟨g,f.val,t,outgoing⟩,t,outgoing⟩
  let trace : Nat → Active := Nat.rec (Classical.choice seed) (fun _ f => Classical.choose (successor f))
  have walk (i : Nat) : ∃ e, Supported d.value e (trace i).val (trace (i+1)).val :=
    Classical.choose_spec (successor (trace i))
  have finite (i : Nat) : (trace i).val ∈ faceCover n := by
    obtain ⟨f,e,h⟩ := (trace i).property
    exact mem_faceCover (h.on_board rim).2
  obtain ⟨k,black,positive,simple,joined⟩ := cyclic_word_of_finite
    (R := fun f g => ∃ e, Supported d.value e f g) (faceCover n) (fun i => (trace i).val) finite walk
  let white (i : Fin k) := Classical.choose (joined i)
  have drawn (i : Fin k) : Supported d.value (white i) (black i) (black (cyclicNext i)) :=
    Classical.choose_spec (joined i)
  let O : OrdinaryCycle := ⟨k,positive,black,white,fun h => simple _ _ h,by
    intro i j eq
    have h := drawn i
    rw [eq] at h
    exact simple _ _ (h.start_unique (drawn j)),fun i => (drawn i).adjacent⟩
  refine ⟨O,fun i => ((drawn i).on_board rim).1,?_⟩
  intro t active
  obtain ⟨i,rfl⟩ := (signed_nonzero_iff_white O t).mp active
  rcases drawn i with ⟨p,_,pos⟩ | ⟨p,_,neg⟩
  · exact Or.inl ⟨pos,(signed_pos_iff O _).mpr ⟨i,rfl,p⟩⟩
  · exact Or.inr ⟨neg,(signed_neg_iff O _).mpr ⟨i,rfl,p⟩⟩

private theorem otherCount_zero {n} {d : ClosedFlow n} {O : OrdinaryCycle}
    (conform : Conforms d O) (l : List Segment) : otherCount l d.value O = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have good : ¬ (O.signed e ≠ 0 ∧ ¬ Agrees (d.value e) (O.signed e)) := fun h => h.2 (conform e h.1)
    simpa only [otherCount, length_filter_cons, if_neg good, Nat.add_zero] using ih

theorem conforming_distance {n} {x z y : ClosedFlow n} {O : OrdinaryCycle}
    (board : InHive n O.suppress) (step : CycleDifference x z O) (conform : Conforms (difference x y) O) :
    closedDistance x y = closedDistance z y + O.count := by
  have gain := distance_gain (y := y) step
  change closedDistance x y + otherCount (boardSides n) (difference x y).value O =
    closedDistance z y + supportCount (boardSides n) (difference x y).value O at gain
  have counts := signed_counts_partition (boardSides n) (difference x y).value O
  rw [count_crossed O board, otherCount_zero conform, Nat.add_zero] at counts
  rw [otherCount_zero conform, Nat.add_zero, counts] at gain
  exact gain

private theorem cycleFlow_all_values {n} {O : OrdinaryCycle} (board : InHive n O.suppress)
    (e : Segment) : (cycleFlow n O).value e = O.signed e := by
  by_cases onSide : BoardSide n e
  · exact cycleFlow_value O onSide
  · rw [(cycleFlow n O).offBoard e onSide]
    apply Eq.symm
    apply Classical.byContradiction
    intro active
    obtain ⟨i,rfl⟩ := (signed_nonzero_iff_white O e).mp active
    exact onSide (cycle_uses_internal_midpoint O board i).1

private def zeroFlow (n : Nat) : ClosedFlow n where
  value _ := 0
  offBoard _ _ := rfl
  upright _ _ _ _ _ := rfl
  inverted _ _ _ _ _ := rfl

private def mass {n} (d : ClosedFlow n) : Nat := closedDistance (zeroFlow n) d

private theorem residual_mass {n} {d : ClosedFlow n} {O : OrdinaryCycle}
    (board : InHive n O.suppress) (conform : Conforms d O) :
    mass d = mass (difference (cycleFlow n O) d) + O.count := by
  have step : CycleDifference (zeroFlow n) (cycleFlow n O) O := cycleDifference_iff.mpr (by
    intro e he
    change (cycleFlow n O).value e - 0 = O.signed e
    rw [Int.sub_zero, cycleFlow_value O he])
  have equivalent : difference (zeroFlow n) d = d := by
    apply ClosedFlow.ext
    intro e _
    exact Int.sub_zero (d.value e)
  have gain := conforming_distance (y := d) board step (equivalent.symm ▸ conform)
  unfold mass closedDistance at gain ⊢
  simpa only [difference, zeroFlow, Int.sub_zero] using gain

private theorem residual_sign {n} {d : ClosedFlow n} {O : OrdinaryCycle}
    (board : InHive n O.suppress) (conform : Conforms d O) (e : Segment) :
    let r := difference (cycleFlow n O) d
    (0 < r.value e → 0 < d.value e) ∧ (r.value e < 0 → d.value e < 0) := by
  have v := cycleFlow_all_values board e
  change (0 < d.value e - (cycleFlow n O).value e → 0 < d.value e) ∧
    (d.value e - (cycleFlow n O).value e < 0 → d.value e < 0)
  rw [v]
  rcases signed_cases O e with sign | sign | sign
  · have neg : d.value e < 0 := by simpa [Agrees, sign] using conform e (by rw [sign]; decide)
    omega
  · omega
  · have pos : 0 < d.value e := by simpa [Agrees, sign] using conform e (by rw [sign]; decide)
    omega

/-- Decompose every integer zero-rim circulation into a list of unit
ordinary cycles. Each summand conforms to the original circulation. -/
theorem conforming_decomposition {n} (d : ClosedFlow n) (rim : ZeroRim d) :
    ∃ cs : List OrdinaryCycle,
      (∀ O ∈ cs, InHive n O.suppress ∧ Conforms d O) ∧
      ∀ e, d.value e = (cs.map fun O => O.signed e).sum := by
  classical
  have decompose (m : Nat) (d : ClosedFlow n) (rim : ZeroRim d) (measure : mass d = m) :
      ∃ cs : List OrdinaryCycle,
        (∀ O ∈ cs, InHive n O.suppress ∧ Conforms d O) ∧
        ∀ e, d.value e = (cs.map fun O => O.signed e).sum := by
    induction m using Nat.strongRecOn generalizing d with
    | ind m ih =>
      by_cases active : ∃ e, d.value e ≠ 0
      · obtain ⟨O,board,conform⟩ := extract_conforming_cycle d rim active
        let r := difference (cycleFlow n O) d
        have rRim : ZeroRim r := by
          intro e he
          change d.value e - (cycleFlow n O).value e = 0
          rw [rim e he, cycleFlow_zeroRim O board e he, Int.sub_zero]
        have gain : mass d = mass r + O.count := residual_mass board conform
        have below : mass r < m := by have positive := O.nonempty; omega
        obtain ⟨cs,valid,sum⟩ := ih (mass r) below r rRim rfl
        refine ⟨O :: cs,?_,?_⟩
        · intro C hC
          rcases List.mem_cons.mp hC with rfl | inTail
          · exact ⟨board,conform⟩
          · obtain ⟨inside,same⟩ := valid C inTail
            refine ⟨inside,fun e seen => ?_⟩
            have signs := residual_sign board conform e
            rcases same e seen with ⟨pos,dir⟩ | ⟨neg,dir⟩
            · exact Or.inl ⟨signs.1 pos,dir⟩
            · exact Or.inr ⟨signs.2 neg,dir⟩
        · intro e
          have tail := sum e
          change d.value e - (cycleFlow n O).value e = _ at tail
          rw [cycleFlow_all_values board e] at tail
          simp only [List.map_cons, List.sum_cons]
          omega
      · refine ⟨[],by simp,fun e => ?_⟩
        exact Classical.byContradiction (fun h => active ⟨e,h⟩)
  exact decompose (mass d) d rim rfl

theorem difference_nonzero {n b} {x y : IntegralHiveFlow n b} (ne : x ≠ y) :
    ∃ e, (difference x.current y.current).value e ≠ 0 := by
  apply Classical.byContradiction
  intro allZero
  apply ne
  apply IntegralHiveFlow.ext
  apply ClosedFlow.ext
  intro e _
  have atEdge : y.current.value e - x.current.value e = 0 :=
    Classical.byContradiction (fun h => allZero ⟨e,h⟩)
  omega

theorem difference_conforming_decomposition {n b} (x y : IntegralHiveFlow n b) (ne : x ≠ y) :
    ∃ cs : List OrdinaryCycle, cs ≠ [] ∧
      (∀ O ∈ cs, InHive n O.suppress ∧ Conforms (difference x.current y.current) O) ∧
      ∀ e, y.current.value e - x.current.value e = (cs.map fun O => O.signed e).sum := by
  obtain ⟨cs,valid,sum⟩ := conforming_decomposition _ (difference_zeroRim x y)
  obtain ⟨e,he⟩ := difference_nonzero ne
  exact ⟨cs,fun nil => he (by simpa only [nil, List.map_nil, List.sum_nil] using sum e),valid,sum⟩

/-! Slack conditions for taking one of the conforming cycles. -/

def SlackPreserving {n} (x : ClosedFlow n) (O : OrdinaryCycle) : Prop :=
  ∀ e, DomainRhombus (Inside n) e → flowSlack x.value e = 0 → 0 ≤ flowSlack O.signed e

def NearFlatSafe {n} (x : ClosedFlow n) (O : OrdinaryCycle) : Prop :=
  ∀ e, DomainRhombus (Inside n) e → flowSlack x.value e = 1 → flowSlack O.signed e ≠ -2

theorem signed_slack_bounds (O : OrdinaryCycle) (e : Segment) :
    -2 ≤ flowSlack O.signed e ∧ flowSlack O.signed e ≤ 2 := by
  rw [slack_eq_terms]
  have a := signed_cases O (slackSides e).1
  have b := signed_cases O (slackSides e).2
  omega

theorem slackSafe_iff_local {n b} (x : IntegralHiveFlow n b) (O : OrdinaryCycle) :
    SlackSafe x.current O ↔ SlackPreserving x.current O ∧ NearFlatSafe x.current O := by
  constructor
  · intro safe
    constructor
    · intro e he flat
      have h := safe e he
      omega
    · intro e he near
      have h := safe e he
      omega
  · rintro ⟨flat,near⟩ e he
    have a := flat e he
    have b := near e he
    have bounds := signed_slack_bounds O e
    have nonneg := x.feasible e he
    omega

theorem difference_slack {n} (x y : ClosedFlow n) (e : Segment) :
    flowSlack (difference x y).value e = flowSlack y.value e - flowSlack x.value e := by
  simp only [slack_eq_terms, difference]
  omega

theorem supported_double_loss {n} (d : ClosedFlow n) (O : OrdinaryCycle) (e : Segment)
    (drop : flowSlack O.signed e = -2)
    (left : Agrees (d.value (slackSides e).1) (O.signed (slackSides e).1))
    (right : Agrees (d.value (slackSides e).2) (O.signed (slackSides e).2)) :
    flowSlack d.value e ≤ -2 := by
  rw [slack_eq_terms] at drop ⊢
  have a := signed_cases O (slackSides e).1
  have b := signed_cases O (slackSides e).2
  have neg : O.signed (slackSides e).1 = -1 := by omega
  have pos : O.signed (slackSides e).2 = 1 := by omega
  have l : d.value (slackSides e).1 < 0 := by simpa [Agrees, neg] using left
  have r : 0 < d.value (slackSides e).2 := by simpa [Agrees, pos] using right
  omega

theorem nearFlatSafe_of_difference {n b} (x y : IntegralHiveFlow n b) (O : OrdinaryCycle)
    (doubleLoss : ∀ e, DomainRhombus (Inside n) e → flowSlack O.signed e = -2 →
      flowSlack (difference x.current y.current).value e ≤ -2) : NearFlatSafe x.current O := by
  intro e he near loss
  have changeAtRhombus := doubleLoss e he loss
  rw [difference_slack] at changeAtRhombus
  have feasible := y.feasible e he
  omega

theorem conforming_nearFlatSafe {n b} (x y : IntegralHiveFlow n b) (O : OrdinaryCycle)
    (conform : Conforms (difference x.current y.current) O) : NearFlatSafe x.current O := by
  apply nearFlatSafe_of_difference x y O
  intro e _ loss
  have a := signed_cases O (slackSides e).1
  have b := signed_cases O (slackSides e).2
  have drop := (slack_eq_terms O.signed e).symm.trans loss
  exact supported_double_loss _ O e loss
    (conform _ (by omega)) (conform _ (by omega))

theorem step_of_conforming_preserving {n b} (x y : IntegralHiveFlow n b) (O : OrdinaryCycle)
    (board : InHive n O.suppress) (conform : Conforms (difference x.current y.current) O)
    (pres : SlackPreserving x.current O) :
    ∃ z, CycleDifference x.current z.current O ∧ SourceStep x z ∧ dist z y + O.count = dist x y := by
  have safe := (slackSafe_iff_local x O).mpr ⟨pres,conforming_nearFlatSafe x y O conform⟩
  obtain ⟨z,step⟩ := (slackSafe_iff_augment x O board).mp safe
  exact ⟨z,step,⟨O,board,step⟩,(conforming_distance board step conform).symm⟩

/-- A flat rhombus can obstruct a conforming cycle only when at least one
of its two slack terms can change in the adverse direction. -/
def AdverseFlat {n b} (x y : IntegralHiveFlow n b) (e : Segment) : Prop :=
  DomainRhombus (Inside n) e ∧ flowSlack x.current.value e = 0 ∧
    ((difference x.current y.current).value (slackSides e).1 < 0 ∨
      0 < (difference x.current y.current).value (slackSides e).2)

def AtMostOneAdverseFlat {n b} (x y : IntegralHiveFlow n b) : Prop :=
  ∀ e f, AdverseFlat x y e → AdverseFlat x y f → e = f

theorem adverseFlat_of_negative {n b} {x y : IntegralHiveFlow n b} {O : OrdinaryCycle}
    (conform : Conforms (difference x.current y.current) O) {e : Segment}
    (dom : DomainRhombus (Inside n) e) (flat : flowSlack x.current.value e = 0)
    (negative : flowSlack O.signed e < 0) : AdverseFlat x y e := by
  refine ⟨dom,flat,?_⟩
  rw [slack_eq_terms] at negative
  have a := signed_cases O (slackSides e).1
  have b := signed_cases O (slackSides e).2
  by_cases left : O.signed (slackSides e).1 = -1
  · have h := conform (slackSides e).1 (by rw [left]; decide)
    rw [left] at h
    exact Or.inl (by simpa [Agrees] using h)
  · have right : O.signed (slackSides e).2 = 1 := by omega
    have h := conform (slackSides e).2 (by rw [right]; decide)
    rw [right] at h
    exact Or.inr (by simpa [Agrees] using h)

private theorem sum_slacks (cs : List OrdinaryCycle) (e : Segment) :
    flowSlack (fun s => (cs.map fun O => O.signed s).sum) e =
      (cs.map fun O => flowSlack O.signed e).sum := by
  simp only [slack_eq_terms]
  induction cs with
  | nil => rfl
  | cons O cs ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem some_nonnegative {α : Type} (l : List α) (f : α → Int) (nonempty : l ≠ [])
    (sum : 0 ≤ (l.map f).sum) : ∃ a ∈ l, 0 ≤ f a := by
  induction l with
  | nil => exact (nonempty rfl).elim
  | cons a l ih =>
    by_cases good : 0 ≤ f a
    · exact ⟨a,by simp,good⟩
    · have tail : 0 < (l.map f).sum := by simp only [List.map_cons,List.sum_cons] at sum; omega
      have nonemptyTail : l ≠ [] := by rintro rfl; simp at tail
      obtain ⟨b,hb,h⟩ := ih nonemptyTail (by omega)
      exact ⟨b,List.mem_cons_of_mem _ hb,h⟩

/-- For at most one potentially adverse flat rhombus, a constituent of the
conforming decomposition preserves all flats and yields a secure step. -/
theorem step_of_atMostOneAdverseFlat {n b} (x y : IntegralHiveFlow n b)
    (ne : x ≠ y) (unique : AtMostOneAdverseFlat x y) :
    ∃ (O : OrdinaryCycle) (z : IntegralHiveFlow n b), InHive n O.suppress ∧
      Conforms (difference x.current y.current) O ∧ CycleDifference x.current z.current O ∧
      SourceStep x z ∧ dist z y < dist x y := by
  obtain ⟨cs,nonempty,valid,sum⟩ := difference_conforming_decomposition x y ne
  have selected : ∃ O ∈ cs, SlackPreserving x.current O := by
    by_cases any : ∃ e, AdverseFlat x y e
    · obtain ⟨critical,adverse⟩ := any
      have total : 0 ≤ (cs.map fun O => flowSlack O.signed critical).sum := by
        rw [← sum_slacks]
        have repr : (difference x.current y.current).value =
            fun e => (cs.map fun O => O.signed e).sum := funext sum
        rw [← repr, difference_slack, adverse.2.1, Int.sub_zero]
        exact y.feasible critical adverse.1
      obtain ⟨O,mem,good⟩ := some_nonnegative cs _ nonempty total
      refine ⟨O,mem,fun e he flat => ?_⟩
      apply Int.le_of_not_gt
      intro negative
      have eq := unique e critical (adverseFlat_of_negative (valid O mem).2 he flat negative) adverse
      rw [eq] at negative
      omega
    · cases cs with
      | nil => exact (nonempty rfl).elim
      | cons O tail =>
        have mem : O ∈ O :: tail := by simp
        refine ⟨O,mem,fun e he flat => Int.le_of_not_gt (fun negative => ?_)⟩
        exact any ⟨e,adverseFlat_of_negative (valid O mem).2 he flat negative⟩
  obtain ⟨O,mem,pres⟩ := selected
  obtain ⟨board,conform⟩ := valid O mem
  obtain ⟨z,step,source,gain⟩ := step_of_conforming_preserving x y O board conform pres
  exact ⟨O,z,board,conform,step,source,by have positive := O.nonempty; omega⟩

theorem step_of_positive_slacks {n b} (x y : IntegralHiveFlow n b)
    (ne : x ≠ y) (positive : ∀ e, DomainRhombus (Inside n) e → 0 < flowSlack x.current.value e) :
    ∃ (O : OrdinaryCycle) (z : IntegralHiveFlow n b), InHive n O.suppress ∧
      Conforms (difference x.current y.current) O ∧ CycleDifference x.current z.current O ∧
      SourceStep x z ∧ dist z y < dist x y := by
  apply step_of_atMostOneAdverseFlat x y ne
  intro e _ adverse _
  have pos := positive e adverse.1
  have zero := adverse.2.1
  omega

/-! The two situations of BI §8 in the signed finite board. -/

theorem domain_iff_board_faces {n e} : DomainRhombus (Inside n) e ↔
    BoardFace n (plusFace e) ∧ BoardFace n (minusFace e) := by
  constructor
  · obtain ⟨⟨i,j⟩,axis⟩ := e
    cases axis <;>
      simp [DomainRhombus, BoardFace, Corners, plusFace, minusFace, Segment.src,
        Segment.dst, Segment.tips, neighbor, Inside] <;> omega
  · rintro ⟨plus,minus⟩
    have shared := common_corners e
    have tips := tip_corners e
    exact ⟨plus _ shared.1.1,plus _ shared.2.1,plus _ tips.1,minus _ tips.2⟩

/-- The two coefficients of the affine interpolation on a face are the
stored east and north throughputs along its horizontal and vertical sides. -/
def faceSlope {n} (x : ClosedFlow n) (f : Face) : Int × Int :=
  if f.upper then (x.value (eastSide f.i (f.j+1)), x.value (northSide (f.i+1) f.j))
  else (x.value (eastSide f.i f.j), x.value (northSide f.i f.j))

theorem slack_zero_iff_slope_eq {n} (x : ClosedFlow n) {e : Segment}
    (he : DomainRhombus (Inside n) e) :
    flowSlack x.value e = 0 ↔ faceSlope x (plusFace e) = faceSlope x (minusFace e) := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  cases axis
  · simp [flowSlack, faceSlope, plusFace, minusFace, Int.sub_add_cancel, Int.sub_eq_zero]
    exact eq_comm
  · simp [flowSlack, faceSlope, plusFace, minusFace, Int.sub_add_cancel, Int.sub_eq_zero]
  · have faces := domain_iff_board_faces.mp he
    have lo := (boardFace_coords n i j false).mp faces.1
    have hi := (boardFace_coords n i j true).mp faces.2
    have balanceLo := x.upright i j lo.1 lo.2.1 lo.2.2
    have balanceHi := x.inverted i j hi.1 hi.2.1 hi.2.2
    simp [flowSlack, faceSlope, plusFace, minusFace, Int.sub_eq_zero]
    omega

def FlatAdjacent {n} (x : ClosedFlow n) (f g : Face) : Prop :=
  ∃ e, DomainRhombus (Inside n) e ∧ flowSlack x.value e = 0 ∧
    SameEdge (plusFace e) (minusFace e) f g

/-- The connected components of the graph of flat adjacencies, as in §4.2. -/
def SameFlatspace {n} (x : ClosedFlow n) (f g : Face) : Prop := Nonempty (Walk (FlatAdjacent x) f g)

theorem sameFlatspace_slope_eq {n} {x : ClosedFlow n} {f g : Face}
    (same : SameFlatspace x f g) : faceSlope x f = faceSlope x g := by
  obtain ⟨walk⟩ := same
  apply walk.constant_on (faceSlope x)
  rintro a b ⟨e,he,flat,ends⟩
  have slope := (slack_zero_iff_slope_eq x he).mp flat
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact slope
  · exact slope.symm

namespace SameFlatspace

theorem refl {n} (x : ClosedFlow n) (f : Face) : SameFlatspace x f f := ⟨Walk.nil f⟩

theorem trans {n} {x : ClosedFlow n} {f g h : Face} (a : SameFlatspace x f g)
    (b : SameFlatspace x g h) : SameFlatspace x f h := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  exact ⟨a.append b⟩

theorem symm {n} {x : ClosedFlow n} {f g : Face} (a : SameFlatspace x f g) : SameFlatspace x g f := by
  obtain ⟨a⟩ := a
  induction a with
  | nil f => exact refl x f
  | cons edge _ reverse =>
    obtain ⟨e,he,flat,ends⟩ := edge
    exact reverse.trans ⟨Walk.cons ⟨e,he,flat,swap_endpoints ends⟩ (Walk.nil _)⟩

end SameFlatspace

def straightNext (e : Segment) : Segment :=
  let (i,j) := e.base
  match e.axis with
  | .east => eastSide (i+1) j
  | .north => northSide i (j+1)
  | .diag => diagonal (i-1) (j+1)

/-- The two rhombi between the faces touching consecutive collinear sides,
on one chosen side of their supporting line. -/
def sideRhombi (side : HiveFlowTransport.Side) (e : Segment) : Segment × Segment :=
  let (i,j) := e.base
  match side,e.axis with
  | .plus,.east => (diagonal i j, northSide (i+1) j)
  | .minus,.east => (northSide (i+1) (j-1), diagonal (i+1) (j-1))
  | .plus,.north => (eastSide (i-1) (j+1), diagonal (i-1) (j+1))
  | .minus,.north => (diagonal i j, eastSide i (j+1))
  | .plus,.diag => (northSide i j, eastSide (i-1) (j+1))
  | .minus,.diag => (eastSide i (j+1), northSide i (j+1))

theorem sideRhombi_on_board {n} {side : HiveFlowTransport.Side} {e : Segment} (a : BoardFace n (side.face e))
    (b : BoardFace n (side.face (straightNext e))) :
    DomainRhombus (Inside n) (sideRhombi side e).1 ∧ DomainRhombus (Inside n) (sideRhombi side e).2 := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  cases side <;> cases axis <;>
    simp [domain_iff_board_faces, sideRhombi, straightNext, HiveFlowTransport.Side.face, plusFace, minusFace,
      eastSide, northSide, diagonal, boardFace_coords] at a b ⊢ <;> omega

private theorem diag_slack_north {n} (d : ClosedFlow n) (i j : Int)
    (dom : DomainRhombus (Inside n) (diagonal i j)) :
    flowSlack d.value (diagonal i j) = d.value (northSide i j) - d.value (northSide (i+1) j) := by
  obtain ⟨plus,minus⟩ := domain_iff_board_faces.mp dom
  have up := (boardFace_coords n i j false).mp plus
  have down := (boardFace_coords n i j true).mp minus
  have a := d.upright i j up.1 up.2.1 up.2.2
  have b := d.inverted i j down.1 down.2.1 down.2.2
  change d.value (eastSide i j) - d.value (eastSide i (j+1)) = _
  omega

theorem side_slack_sum {n} (d : ClosedFlow n) {side : HiveFlowTransport.Side} {e : Segment} (a : BoardFace n (side.face e))
    (b : BoardFace n (side.face (straightNext e))) :
    flowSlack d.value (sideRhombi side e).1 + flowSlack d.value (sideRhombi side e).2 =
      d.value e - d.value (straightNext e) := by
  have dom := sideRhombi_on_board a b
  obtain ⟨⟨i,j⟩,axis⟩ := e
  cases side <;> cases axis
  · change d.value (eastSide i j) - d.value (eastSide i (j+1)) +
      (d.value (eastSide (i+1-1) (j+1)) - d.value (eastSide (i+1) j)) =
      d.value (eastSide i j) - d.value (eastSide (i+1) j)
    rw [Int.add_sub_cancel]
    omega
  · change d.value (northSide (i-1+1) (j+1-1)) - d.value (northSide (i-1) (j+1)) +
      flowSlack d.value (diagonal (i-1) (j+1)) = d.value (northSide i j) - d.value (northSide i (j+1))
    rw [diag_slack_north d _ _ dom.2, Int.sub_add_cancel, Int.add_sub_cancel]
    omega
  · have coordsA := (boardFace_coords n i j false).mp a
    have coordsB := (boardFace_coords n (i-1) (j+1) false).mp b
    have balA := d.upright i j coordsA.1 coordsA.2.1 coordsA.2.2
    have balB := d.upright (i-1) (j+1) coordsB.1 coordsB.2.1 coordsB.2.2
    change d.value (eastSide (i-1) (j+1)) - d.value (eastSide i j) +
      (d.value (northSide (i-1+1) (j+1-1)) - d.value (northSide (i-1) (j+1))) =
      d.value (diagonal i j) - d.value (diagonal (i-1) (j+1))
    rw [Int.sub_add_cancel, Int.add_sub_cancel]
    omega
  · change d.value (eastSide (i+1-1) (j-1+1)) - d.value (eastSide (i+1) (j-1)) +
      (d.value (eastSide (i+1) (j-1)) - d.value (eastSide (i+1) (j-1+1))) =
      d.value (eastSide i j) - d.value (eastSide (i+1) j)
    rw [Int.add_sub_cancel, Int.sub_add_cancel]
    omega
  · change flowSlack d.value (diagonal i j) +
      (d.value (northSide (i+1) (j+1-1)) - d.value (northSide i (j+1))) =
      d.value (northSide i j) - d.value (northSide i (j+1))
    rw [diag_slack_north d _ _ dom.1, Int.add_sub_cancel]
    omega
  · have coordsA := (boardFace_coords n i j true).mp a
    have coordsB := (boardFace_coords n (i-1) (j+1) true).mp b
    have balA := d.inverted i j coordsA.1 coordsA.2.1 coordsA.2.2
    have balB := d.inverted (i-1) (j+1) coordsB.1 coordsB.2.1 coordsB.2.2
    change d.value (northSide (i+1) (j+1-1)) - d.value (northSide i (j+1)) +
      (d.value (eastSide (i-1) (j+1+1)) - d.value (eastSide i (j+1))) =
      d.value (diagonal i j) - d.value (diagonal (i-1) (j+1))
    rw [Int.add_sub_cancel]
    rw [Int.sub_add_cancel] at balB
    omega

/-- BI equation (3.1). The two trapezoids of the hexagon give the same
difference of collinear throughputs. -/
theorem hexagon_slack_eq {n} (d : ClosedFlow n) (e : Segment)
    (plus : BoardFace n (plusFace e) ∧ BoardFace n (plusFace (straightNext e)))
    (minus : BoardFace n (minusFace e) ∧ BoardFace n (minusFace (straightNext e))) :
    flowSlack d.value (sideRhombi .plus e).1 + flowSlack d.value (sideRhombi .plus e).2 =
      flowSlack d.value (sideRhombi .minus e).1 + flowSlack d.value (sideRhombi .minus e).2 :=
  (side_slack_sum d (side := .plus) plus.1 plus.2).trans
    (side_slack_sum d (side := .minus) minus.1 minus.2).symm

theorem opposite_trapezoid_flat {n b} (x : IntegralHiveFlow n b) (e : Segment)
    (plus : BoardFace n (plusFace e) ∧ BoardFace n (plusFace (straightNext e)))
    (minus : BoardFace n (minusFace e) ∧ BoardFace n (minusFace (straightNext e))) :
    (flowSlack x.current.value (sideRhombi .plus e).1 = 0 ∧
      flowSlack x.current.value (sideRhombi .plus e).2 = 0) ↔
    (flowSlack x.current.value (sideRhombi .minus e).1 = 0 ∧
      flowSlack x.current.value (sideRhombi .minus e).2 = 0) := by
  have pairP := sideRhombi_on_board (side := .plus) plus.1 plus.2
  have pairM := sideRhombi_on_board (side := .minus) minus.1 minus.2
  have eq := hexagon_slack_eq x.current e plus minus
  have a := x.feasible _ pairP.1
  have b := x.feasible _ pairP.2
  have c := x.feasible _ pairM.1
  have d := x.feasible _ pairM.2
  omega

private theorem side_value_eq_from_slope {n} (x : ClosedFlow n) {side : HiveFlowTransport.Side} {e : Segment}
    (a : BoardFace n (side.face e)) (b : BoardFace n (side.face (straightNext e)))
    (same : faceSlope x (side.face e) = faceSlope x (side.face (straightNext e))) :
    x.value e = x.value (straightNext e) := by
  have horizontal := congrArg Prod.fst same
  have vertical := congrArg Prod.snd same
  obtain ⟨⟨i,j⟩,axis⟩ := e
  cases side <;> cases axis
  · exact horizontal
  · simpa [faceSlope, HiveFlowTransport.Side.face, straightNext, plusFace, northSide, Int.sub_add_cancel] using vertical
  · have coordsA := (boardFace_coords n i j false).mp a
    have coordsB := (boardFace_coords n (i-1) (j+1) false).mp b
    have balA := x.upright i j coordsA.1 coordsA.2.1 coordsA.2.2
    have balB := x.upright (i-1) (j+1) coordsB.1 coordsB.2.1 coordsB.2.2
    change x.value (eastSide i j) = x.value (eastSide (i-1) (j+1)) at horizontal
    change x.value (northSide i j) = x.value (northSide (i-1) (j+1)) at vertical
    change x.value (diagonal i j) = x.value (diagonal (i-1) (j+1))
    omega
  · simpa [faceSlope, HiveFlowTransport.Side.face, straightNext, minusFace, eastSide, Int.sub_add_cancel] using horizontal
  · exact vertical
  · have coordsA := (boardFace_coords n i j true).mp a
    have coordsB := (boardFace_coords n (i-1) (j+1) true).mp b
    have balA := x.inverted i j coordsA.1 coordsA.2.1 coordsA.2.2
    have balB := x.inverted (i-1) (j+1) coordsB.1 coordsB.2.1 coordsB.2.2
    change x.value (eastSide i (j+1)) = x.value (eastSide (i-1) (j+1+1)) at horizontal
    change x.value (northSide (i+1) j) = x.value (northSide (i-1+1) (j+1)) at vertical
    change x.value (diagonal i j) = x.value (diagonal (i-1) (j+1))
    omega

/-- The two-rhombus inequality in BI Lemma 4.13. It applies to any
direction nonnegative on the flat rhombi of the start flow. -/
theorem flat_side_pair {n b} (x : IntegralHiveFlow n b) (d : ClosedFlow n) {side : HiveFlowTransport.Side} {e : Segment}
    (a : BoardFace n (side.face e)) (z : BoardFace n (side.face (straightNext e)))
    (same : SameFlatspace x.current (side.face e) (side.face (straightNext e)))
    (pres : ∀ s, DomainRhombus (Inside n) s → flowSlack x.current.value s = 0 → 0 ≤ flowSlack d.value s) :
    x.current.value e = x.current.value (straightNext e) ∧ d.value (straightNext e) ≤ d.value e := by
  have eq := side_value_eq_from_slope x.current a z (sameFlatspace_slope_eq same)
  refine ⟨eq,?_⟩
  obtain ⟨domA,domB⟩ := sideRhombi_on_board a z
  have base := side_slack_sum x.current a z
  have nonnegA := x.feasible _ domA
  have nonnegB := x.feasible _ domB
  have preserveA := pres _ domA (by omega)
  have preserveB := pres _ domB (by omega)
  have sum := side_slack_sum d a z
  omega

def enteringFlux {n} (d : ClosedFlow n) (side : HiveFlowTransport.Side) (e : Segment) : Int :=
  match side with
  | .plus => d.value e
  | .minus => -d.value e

def ClockwiseNext (side : HiveFlowTransport.Side) (e t : Segment) : Prop :=
  match side with
  | .plus => straightNext e = t
  | .minus => straightNext t = e

private theorem clockwise_pair_monotone {n b} (x : IntegralHiveFlow n b) (d : ClosedFlow n)
    {side : HiveFlowTransport.Side} {e t : Segment}
    (a : BoardFace n (side.face e)) (z : BoardFace n (side.face t))
    (same : SameFlatspace x.current (side.face e) (side.face t)) (join : ClockwiseNext side e t)
    (pres : ∀ s, DomainRhombus (Inside n) s → flowSlack x.current.value s = 0 → 0 ≤ flowSlack d.value s) :
    enteringFlux x.current side t = enteringFlux x.current side e ∧
    enteringFlux d side t ≤ enteringFlux d side e := by
  cases side
  · change straightNext e = t at join
    have pair := flat_side_pair x d a (by rwa [join]) (by rwa [join]) pres
    rw [join] at pair
    exact ⟨pair.1.symm,pair.2⟩
  · change straightNext t = e at join
    have pair := flat_side_pair x d z (by rwa [join]) (by rw [join]; exact same.symm) pres
    rw [join] at pair
    simp only [enteringFlux]
    omega

/-- A clockwise run of collinear sides whose incident inside triangles
lie in one flat component. The plus face is clockwise of the stored
primal direction in the BI drawing. -/
structure ClockwiseFlatSide {n} (x : ClosedFlow n) where
  length : Nat
  side : HiveFlowTransport.Side
  edge : Nat → Segment
  onBoard : ∀ i, i < length → BoardFace n (side.face (edge i))
  same : ∀ i, i+1 < length → SameFlatspace x (side.face (edge i)) (side.face (edge (i+1)))
  joined : ∀ i, i+1 < length → ClockwiseNext side (edge i) (edge (i+1))

theorem clockwise_flat_side_monotone {n b} (x : IntegralHiveFlow n b) (d : ClosedFlow n)
    (s : ClockwiseFlatSide x.current)
    (pres : ∀ e, DomainRhombus (Inside n) e → flowSlack x.current.value e = 0 → 0 ≤ flowSlack d.value e)
    {i : Nat} (hi : i < s.length) :
    enteringFlux x.current s.side (s.edge i) = enteringFlux x.current s.side (s.edge 0) ∧
    enteringFlux d s.side (s.edge i) ≤ enteringFlux d s.side (s.edge 0) := by
  induction i with
  | zero => exact ⟨rfl,Int.le_refl _⟩
  | succ i ih =>
    have prev := ih (by omega)
    have a := s.onBoard i (by omega)
    have z := s.onBoard (i+1) hi
    have same := s.same i hi
    have join := s.joined i hi
    have pair := clockwise_pair_monotone x d a z same join pres
    exact ⟨pair.1.trans prev.1, Int.le_trans pair.2 prev.2⟩

theorem positive_entrance_of_positive_side_flux {n b} (x y : IntegralHiveFlow n b)
    (s : ClockwiseFlatSide x.current) {i : Nat} (hi : i < s.length)
    (positive : 0 < enteringFlux (difference x.current y.current) s.side (s.edge i)) :
    0 < enteringFlux (difference x.current y.current) s.side (s.edge 0) := by
  have monotone := clockwise_flat_side_monotone x (difference x.current y.current) s (by
    intro e he flat
    rw [difference_slack, flat, Int.sub_zero]
    exact y.feasible e he) hi
  omega

/-- Situation 1: the difference does not cross a nonflat interior diagonal. -/
def StaysInFlatspaces {n b} (x y : IntegralHiveFlow n b) : Prop :=
  ∀ e, DomainRhombus (Inside n) e → flowSlack x.current.value e ≠ 0 →
    (difference x.current y.current).value e = 0

private theorem domain_coords (n : Nat) (i j : Int) (axis : Axis) :
    DomainRhombus (Inside n) ⟨(i,j),axis⟩ ↔
      match axis with
      | .east => 0 ≤ i ∧ 1 ≤ j ∧ i+j+1 ≤ (n : Int)
      | .north => 1 ≤ i ∧ 0 ≤ j ∧ i+j+1 ≤ (n : Int)
      | .diag => 0 ≤ i ∧ 0 ≤ j ∧ i+j+2 ≤ (n : Int) := by
  rw [domain_iff_board_faces]
  cases axis <;> simp [plusFace,minusFace,boardFace_coords] <;> omega

private structure FlatDirection {n} (x d : ClosedFlow n) : Prop where
  internal : ∀ e, d.value e ≠ 0 → DomainRhombus (Inside n) e
  flat : ∀ e, d.value e ≠ 0 → flowSlack x.value e = 0
  preserving : ∀ e, DomainRhombus (Inside n) e → flowSlack x.value e = 0 → 0 ≤ flowSlack d.value e

private theorem FlatDirection.nonnegative_at_active {n} {x d : ClosedFlow n}
    (rules : FlatDirection x d) {e : Segment} (active : d.value e ≠ 0) : 0 ≤ flowSlack d.value e :=
  rules.preserving e (rules.internal e active) (rules.flat e active)

private theorem flatDirection_of_stays {n b} {x y : IntegralHiveFlow n b} (stays : StaysInFlatspaces x y) :
    FlatDirection x.current (difference x.current y.current) := by
  let d := difference x.current y.current
  have internal (e : Segment) (active : d.value e ≠ 0) : DomainRhombus (Inside n) e := by
    have crossing : ∃ f g, Supported d.value e f g := by
      by_cases pos : 0 < d.value e
      · exact ⟨_,_,Or.inl ⟨rfl,rfl,pos⟩⟩
      · exact ⟨_,_,Or.inr ⟨rfl,rfl,by omega⟩⟩
    obtain ⟨f,g,go⟩ := crossing
    obtain ⟨a,b⟩ := go.on_board (difference_zeroRim x y)
    apply domain_iff_board_faces.mpr
    rcases go.adjacent with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨a,b⟩
    · exact ⟨b,a⟩
  refine ⟨internal,fun e active => Classical.byContradiction (fun h => active (stays e (internal e active) h)),?_⟩
  intro e he flat
  change 0 ≤ flowSlack (difference x.current y.current).value e
  rw [difference_slack, flat, Int.sub_zero]
  exact y.feasible e he

def DiagClockwiseUp {n} (d : ClosedFlow n) (i j : Int) : Prop :=
  0 < d.value (diagonal i j) ∧ d.value (eastSide i j) < 0 ∧ 0 < d.value (northSide (i+1) j)

def DiagClockwiseDown {n} (d : ClosedFlow n) (i j : Int) : Prop :=
  d.value (diagonal i j) < 0 ∧ 0 < d.value (eastSide i (j+1)) ∧ d.value (northSide i j) < 0

/-- Propagate the upward clockwise pair one step towards an edge of the
finite triangle. The two Kirchhoff equations give the diagonal flux. -/
private theorem propagate_diag_up {n} {x d : ClosedFlow n} (rules : FlatDirection x d) {i j : Int}
    (bad : DiagClockwiseUp d i j) : DiagClockwiseUp d (i+1) (j-1) := by
  obtain ⟨center,bottom,right⟩ := bad
  have dom := rules.internal _ (by omega : d.value (diagonal i j) ≠ 0)
  have eastOrder := rules.nonnegative_at_active (by omega : d.value (diagonal i j) ≠ 0)
  have northOrder := eastOrder
  change 0 ≤ d.value (eastSide i j) - d.value (eastSide i (j+1)) at eastOrder
  rw [diag_slack_north d i j dom] at northOrder
  have bottomSlack := rules.nonnegative_at_active (by omega : d.value (eastSide i j) ≠ 0)
  change 0 ≤ d.value (northSide (i+1) (j-1)) - d.value (northSide i j) at bottomSlack
  have innerNorth : 0 < d.value (northSide (i+1) (j-1)) := by omega
  have innerSlack := rules.nonnegative_at_active (by omega : d.value (northSide (i+1) (j-1)) ≠ 0)
  change 0 ≤ d.value (eastSide (i+1-1) (j-1+1)) - d.value (eastSide (i+1) (j-1)) at innerSlack
  rw [Int.add_sub_cancel, Int.sub_add_cancel] at innerSlack
  have innerEast : d.value (eastSide (i+1) (j-1)) < 0 := by omega
  have rightSlack := rules.nonnegative_at_active (by omega : d.value (northSide (i+1) j) ≠ 0)
  change 0 ≤ d.value (eastSide (i+1-1) (j+1)) - d.value (eastSide (i+1) j) at rightSlack
  rw [Int.add_sub_cancel] at rightSlack
  have outerEast : d.value (eastSide (i+1) j) < 0 := by omega
  have outerSlack := rules.nonnegative_at_active (by omega : d.value (eastSide (i+1) j) ≠ 0)
  change 0 ≤ d.value (northSide (i+1+1) (j-1)) - d.value (northSide (i+1) j) at outerSlack
  have innerDom := rules.internal _ (by omega : d.value (eastSide (i+1) (j-1)) ≠ 0)
  have h := (domain_coords n (i+1) (j-1) .east).mp innerDom
  have conservation := d.upright (i+1) (j-1) h.1 (by omega) h.2.2
  exact ⟨by omega,innerEast,by omega⟩

private theorem propagate_diag_down {n} {x d : ClosedFlow n} (rules : FlatDirection x d) {i j : Int}
    (bad : DiagClockwiseDown d i j) : DiagClockwiseDown d (i-1) (j+1) := by
  obtain ⟨center,top,left⟩ := bad
  have dom := rules.internal _ (by omega : d.value (diagonal i j) ≠ 0)
  have eastOrder := rules.nonnegative_at_active (by omega : d.value (diagonal i j) ≠ 0)
  have northOrder := eastOrder
  change 0 ≤ d.value (eastSide i j) - d.value (eastSide i (j+1)) at eastOrder
  rw [diag_slack_north d i j dom] at northOrder
  have leftSlack := rules.nonnegative_at_active (by omega : d.value (northSide i j) ≠ 0)
  change 0 ≤ d.value (eastSide (i-1) (j+1)) - d.value (eastSide i j) at leftSlack
  have innerEast : 0 < d.value (eastSide (i-1) (j+1)) := by omega
  have topSlack := rules.nonnegative_at_active (by omega : d.value (eastSide i (j+1)) ≠ 0)
  change 0 ≤ d.value (northSide (i+1) (j+1-1)) - d.value (northSide i (j+1)) at topSlack
  rw [Int.add_sub_cancel] at topSlack
  have outerNorth : d.value (northSide i (j+1)) < 0 := by omega
  have outerSlack := rules.nonnegative_at_active (by omega : d.value (northSide i (j+1)) ≠ 0)
  change 0 ≤ d.value (eastSide (i-1) (j+1+1)) - d.value (eastSide i (j+1)) at outerSlack
  have innerSlack := rules.nonnegative_at_active (by omega : d.value (eastSide (i-1) (j+1)) ≠ 0)
  change 0 ≤ d.value (northSide (i-1+1) (j+1-1)) - d.value (northSide (i-1) (j+1)) at innerSlack
  rw [Int.sub_add_cancel, Int.add_sub_cancel] at innerSlack
  have innerDom := rules.internal _ (by omega : d.value (eastSide (i-1) (j+1)) ≠ 0)
  have h := (domain_coords n (i-1) (j+1) .east).mp innerDom
  have conservation := d.upright (i-1) (j+1) h.1 (by omega) h.2.2
  exact ⟨by omega,by omega,by omega⟩

private theorem no_diag_up {n} {x d : ClosedFlow n} (rules : FlatDirection x d) (i j : Int) :
    ¬ DiagClockwiseUp d i j := by
  have exclude (m : Nat) : ∀ a b : Int, b.toNat = m → ¬ DiagClockwiseUp d a b := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro a b hb bad
      have after := propagate_diag_up rules bad
      have active : d.value (diagonal (a+1) (b-1)) ≠ 0 := by have p := after.1; omega
      have dom := (domain_coords n (a+1) (b-1) .diag).mp (rules.internal _ active)
      have below : (b-1).toNat < m := by have positive := dom.2.1; omega
      exact ih _ below _ _ rfl after
  exact exclude j.toNat i j rfl

private theorem no_diag_down {n} {x d : ClosedFlow n} (rules : FlatDirection x d) (i j : Int) :
    ¬ DiagClockwiseDown d i j := by
  have exclude (m : Nat) : ∀ a b : Int, a.toNat = m → ¬ DiagClockwiseDown d a b := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro a b ha bad
      have after := propagate_diag_down rules bad
      have active : d.value (diagonal (a-1) (b+1)) ≠ 0 := by have p := after.1; omega
      have dom := (domain_coords n (a-1) (b+1) .diag).mp (rules.internal _ active)
      have below : (a-1).toNat < m := by have positive := dom.1; omega
      exact ih _ below _ _ rfl after
  exact exclude i.toNat i j rfl

theorem no_double_clockwise_diagonal {n b} {x y : IntegralHiveFlow n b}
    (stays : StaysInFlatspaces x y) (i j : Int) :
    ¬ (DiagClockwiseUp (difference x.current y.current) i j ∨
      DiagClockwiseDown (difference x.current y.current) i j) := by
  intro bad
  have rules := flatDirection_of_stays stays
  exact bad.elim (no_diag_up rules i j) (no_diag_down rules i j)

private def rotateSide (n : Nat) (e : Segment) : Segment :=
  let (i,j) := e.base
  let k := (n : Int)-i-j-1
  match e.axis with
  | .east => northSide j k
  | .north => diagonal j k
  | .diag => eastSide j k

private theorem rotateSide_board (n : Nat) (e : Segment) : BoardSide n (rotateSide n e) ↔ BoardSide n e := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  cases axis <;> simp [rotateSide, eastSide, northSide, diagonal, boardSide_coords] <;> omega

private theorem rotateSide_domain (n : Nat) (e : Segment) :
    DomainRhombus (Inside n) (rotateSide n e) ↔ DomainRhombus (Inside n) e := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  cases axis <;> simp [rotateSide, eastSide, northSide, diagonal, domain_coords] <;> omega

private def rotateValue {n} (d : ClosedFlow n) (e : Segment) : Int :=
  match e.axis with
  | .east | .north => -d.value (rotateSide n e)
  | .diag => d.value (rotateSide n e)

/-- Pull back a flow by the cyclic permutation of the three barycentric
coordinates. East and north derivatives reverse their stored direction. -/
private def rotateFlow {n} (d : ClosedFlow n) : ClosedFlow n where
  value := rotateValue d
  offBoard e he := by
    have off := d.offBoard (rotateSide n e) (fun onBoard => he ((rotateSide_board n e).mp onBoard))
    obtain ⟨p,axis⟩ := e
    cases axis <;> simp [rotateValue, off]
  upright i j hi hj hn := by
    let k : Int := (n : Int)-i-j-1
    have balance := d.upright j k hj (by dsimp [k]; omega) (by dsimp [k]; omega)
    change -d.value (northSide j k) + d.value (eastSide j k) - (-d.value (diagonal j k)) = 0
    omega
  inverted i j hi hj hn := by
    let k : Int := (n : Int)-i-j-1
    have atRight : (n : Int)-(i+1)-j-1 = k-1 := by dsimp [k]; omega
    have atTop : (n : Int)-i-(j+1)-1 = k-1 := by dsimp [k]; omega
    have balance := d.inverted j (k-1) hj (by dsimp [k]; omega) (by dsimp [k]; omega)
    change -d.value (diagonal j ((n : Int)-(i+1)-j-1)) -
      (-d.value (northSide (j+1) ((n : Int)-i-(j+1)-1))) - d.value (eastSide j k) = 0
    rw [atRight,atTop,Int.sub_add_cancel] at *
    omega

private theorem rotate_active {n} (d : ClosedFlow n) (e : Segment) :
    (rotateFlow d).value e ≠ 0 ↔ d.value (rotateSide n e) ≠ 0 := by
  obtain ⟨p,axis⟩ := e
  cases axis <;> simp [rotateFlow, rotateValue]

private theorem rotate_slack {n} (d : ClosedFlow n) {e : Segment}
    (dom : DomainRhombus (Inside n) e) :
    flowSlack (rotateFlow d).value e = flowSlack d.value (rotateSide n e) := by
  have domRot := (rotateSide_domain n e).mpr dom
  obtain ⟨⟨i,j⟩,axis⟩ := e
  let k : Int := (n : Int)-i-j-1
  cases axis
  · have coords := (domain_coords n j k .north).mp domRot
    have balanceA := d.upright j k (by omega) coords.2.1 coords.2.2
    have balanceB := d.inverted (j-1) k (by omega) coords.2.1 (by omega)
    change -d.value (diagonal (j-1) ((n : Int)-(i+1)-(j-1)-1)) -
      (-d.value (diagonal j k)) = d.value (eastSide (j-1) (k+1)) - d.value (eastSide j k)
    have atRight : (n : Int)-(i+1)-(j-1)-1 = k := by dsimp [k]; omega
    rw [atRight]
    rw [Int.sub_add_cancel] at balanceB
    omega
  · change -d.value (northSide (j+1) ((n : Int)-(i-1)-(j+1)-1)) -
      (-d.value (northSide j k)) = flowSlack d.value (diagonal j k)
    have atTop : (n : Int)-(i-1)-(j+1)-1 = k := by dsimp [k]; omega
    rw [atTop, diag_slack_north d j k domRot]
    omega
  · have atTop : (n : Int)-i-(j+1)-1 = k-1 := by dsimp [k]; omega
    change -d.value (northSide j k) - (-d.value (northSide (j+1) ((n : Int)-i-(j+1)-1))) =
      d.value (northSide (j+1) (k-1)) - d.value (northSide j k)
    rw [atTop]
    omega

private theorem rotate_flatDirection {n} {x d : ClosedFlow n} (rules : FlatDirection x d) :
    FlatDirection (rotateFlow x) (rotateFlow d) := by
  have internal (e : Segment) (active : (rotateFlow d).value e ≠ 0) : DomainRhombus (Inside n) e :=
    (rotateSide_domain n e).mp (rules.internal _ ((rotate_active d e).mp active))
  refine ⟨internal,fun e active => ?_,fun e dom flat => ?_⟩
  · rw [rotate_slack x (internal e active)]
    exact rules.flat _ ((rotate_active d e).mp active)
  · rw [rotate_slack d dom]
    rw [rotate_slack x dom] at flat
    exact rules.preserving _ ((rotateSide_domain n e).mpr dom) flat

/-- The two sign patterns of a supported clockwise-clockwise passage
through the diagonal of a rhombus, with both directions listed for each
of the three lattice axes. -/
def DoubleClockwise {n} (d : ClosedFlow n) (e : Segment) : Prop :=
  let (i,j) := e.base
  match e.axis with
  | .diag => DiagClockwiseUp d i j ∨ DiagClockwiseDown d i j
  | .east =>
    (0 < d.value (eastSide i j) ∧ 0 < d.value (northSide i j) ∧ d.value (diagonal i (j-1)) < 0) ∨
    (d.value (eastSide i j) < 0 ∧ d.value (northSide (i+1) (j-1)) < 0 ∧ 0 < d.value (diagonal i j))
  | .north =>
    (0 < d.value (northSide i j) ∧ 0 < d.value (diagonal (i-1) j) ∧ 0 < d.value (eastSide i j)) ∨
    (d.value (northSide i j) < 0 ∧ d.value (diagonal i j) < 0 ∧ d.value (eastSide (i-1) (j+1)) < 0)

private theorem rotate_doubleClockwise {n} (d : ClosedFlow n) (e : Segment) :
    DoubleClockwise (rotateFlow d) e ↔ DoubleClockwise d (rotateSide n e) := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  have right : (n : Int)-(i+1)-j-1 = (n : Int)-i-j-1-1 := by omega
  have up : (n : Int)-i-(j+1)-1 = (n : Int)-i-j-1-1 := by omega
  have down : (n : Int)-i-(j-1)-1 = (n : Int)-i-j-1+1 := by omega
  have left : (n : Int)-(i-1)-j-1 = (n : Int)-i-j-1+1 := by omega
  have rightDown : (n : Int)-(i+1)-(j-1)-1 = (n : Int)-i-j-1 := by omega
  have leftUp : (n : Int)-(i-1)-(j+1)-1 = (n : Int)-i-j-1 := by omega
  cases axis <;> simp [DoubleClockwise, DiagClockwiseUp, DiagClockwiseDown, rotateFlow, rotateValue,
    rotateSide, eastSide, northSide, diagonal, right, up, down, left, rightDown, leftUp] <;> omega

private theorem no_double_clockwise_of_rules {n} {x d : ClosedFlow n} (rules : FlatDirection x d)
    (e : Segment) : ¬ DoubleClockwise d e := by
  have diagonalCase (i j : Int) : ¬ DoubleClockwise d (diagonal i j) := by
    intro bad
    exact bad.elim (no_diag_up rules i j) (no_diag_down rules i j)
  have eastCase (i j : Int) (a c : ClosedFlow n) (h : FlatDirection a c) :
      ¬ DoubleClockwise c (eastSide i j) := by
    let q : Int := (n : Int)-i-j-1
    have rotated := rotate_flatDirection h
    have direction : rotateSide n (diagonal q i) = eastSide i j := by
      simp [rotateSide, diagonal, eastSide, q]
      omega
    intro bad
    have back := (rotate_doubleClockwise c (diagonal q i)).mpr (direction.symm ▸ bad)
    exact back.elim (no_diag_up rotated q i) (no_diag_down rotated q i)
  obtain ⟨⟨i,j⟩,axis⟩ := e
  cases axis
  · exact eastCase i j x d rules
  · let q : Int := (n : Int)-i-j-1
    have direction : rotateSide n (eastSide q i) = northSide i j := by
      simp [rotateSide, eastSide, northSide, q]
      omega
    intro bad
    have back := (rotate_doubleClockwise d (eastSide q i)).mpr (direction.symm ▸ bad)
    exact eastCase q i (rotateFlow x) (rotateFlow d) (rotate_flatDirection rules) back
  · exact diagonalCase i j

/-- BI Claim 8.3 on all three axes and in both directions. -/
theorem no_double_clockwise {n b} {x y : IntegralHiveFlow n b}
    (stays : StaysInFlatspaces x y) (e : Segment) :
    ¬ DoubleClockwise (difference x.current y.current) e :=
  no_double_clockwise_of_rules (flatDirection_of_stays stays) e

private theorem destination_sides (e : Segment) :
    (∃ s : Segment, SameEdge e.dst e.tips.1 s.src s.dst) ∧
    (∃ s : Segment, SameEdge e.dst e.tips.2 s.src s.dst) := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  cases axis
  · refine ⟨⟨diagonal i j,?_⟩,⟨northSide (i+1) (j-1),?_⟩⟩ <;>
      simp [SameEdge, diagonal, northSide, Segment.src, Segment.dst, Segment.tips, neighbor]
  · refine ⟨⟨eastSide (i-1) (j+1),?_⟩,⟨diagonal i j,?_⟩⟩ <;>
      simp [SameEdge, diagonal, eastSide, Segment.src, Segment.dst, Segment.tips, neighbor]
  · refine ⟨⟨northSide i j,?_⟩,⟨eastSide i (j+1),?_⟩⟩ <;>
      simp [SameEdge, northSide, eastSide, Segment.src, Segment.dst, Segment.tips, neighbor]

private theorem side_on_board_of_ends {n p q s} (hp : Inside n p) (hq : Inside n q)
    (ends : SameEdge p q s.src s.dst) : BoardSide n s := by
  rcases ends with ⟨h,k⟩ | ⟨h,k⟩
  · exact ⟨h.symm ▸ hp,k.symm ▸ hq⟩
  · exact ⟨h.symm ▸ hq,k.symm ▸ hp⟩

/-- A clockwise-clockwise passage occurs exactly when the label at one
obtuse vertex is strictly smaller than the labels at the other three. -/
theorem doubleClockwise_iff_strict_min {n} (d : ClosedFlow n) (h : Height) {e : Segment}
    (values : ∀ s, BoardSide n s → d.value s = diff h s) (dom : DomainRhombus (Inside n) e) :
    DoubleClockwise d e ↔
      (h e.src < h e.dst ∧ h e.src < h e.tips.1 ∧ h e.src < h e.tips.2) ∨
      (h e.dst < h e.src ∧ h e.dst < h e.tips.1 ∧ h e.dst < h e.tips.2) := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  obtain ⟨src,dst,plus,minus⟩ := dom
  cases axis
  · have a := values (eastSide i j) ⟨src,dst⟩
    have b := values (northSide i j) ⟨src,plus⟩
    have c := values (diagonal i (j-1)) ⟨minus,by simpa [diagonal, Segment.dst, neighbor] using src⟩
    have d := values (northSide (i+1) (j-1)) ⟨minus,by simpa [northSide, Segment.dst, neighbor] using dst⟩
    have f := values (diagonal i j) ⟨dst,plus⟩
    simp only [DoubleClockwise]
    rw [a,b,c,d,f]
    simp only [diff,eastSide,northSide,diagonal,Segment.src,Segment.dst,Segment.tips,neighbor,Int.sub_add_cancel]
    omega
  · have a := values (northSide i j) ⟨src,dst⟩
    have b := values (diagonal (i-1) j) ⟨by simpa [diagonal, Segment.src, neighbor] using src,plus⟩
    have c := values (eastSide i j) ⟨src,minus⟩
    have d := values (diagonal i j) ⟨minus,dst⟩
    have f := values (eastSide (i-1) (j+1)) ⟨plus,by simpa [eastSide, Segment.dst, neighbor] using dst⟩
    simp only [DoubleClockwise]
    rw [a,b,c,d,f]
    simp only [diff,eastSide,northSide,diagonal,Segment.src,Segment.dst,Segment.tips,neighbor,Int.sub_add_cancel]
    omega
  · have a := values (diagonal i j) ⟨src,dst⟩
    have b := values (eastSide i j) ⟨plus,src⟩
    have c := values (northSide (i+1) j) ⟨src,minus⟩
    have d := values (eastSide i (j+1)) ⟨dst,minus⟩
    have f := values (northSide i j) ⟨plus,dst⟩
    simp only [DoubleClockwise,DiagClockwiseUp,DiagClockwiseDown]
    rw [a,b,c,d,f]
    simp only [diff,eastSide,northSide,diagonal,Segment.src,Segment.dst,Segment.tips,neighbor]
    omega

private def above (m : Int) (h : Height) (p : Pt) : Int := if m < h p then 1 else 0

private theorem above_binary (m : Int) (h : Height) (p : Pt) : above m h p = 0 ∨ above m h p = 1 := by
  unfold above
  split <;> simp

private theorem above_slack (m : Int) (h : Height) (e : Segment)
    (src : m ≤ h e.src) (dst : m ≤ h e.dst) (plus : m ≤ h e.tips.1) (minus : m ≤ h e.tips.2)
    (pres : 0 ≤ rh h e)
    (noLow : ¬ ((h e.src < h e.dst ∧ h e.src < h e.tips.1 ∧ h e.src < h e.tips.2) ∨
      (h e.dst < h e.src ∧ h e.dst < h e.tips.1 ∧ h e.dst < h e.tips.2))) :
    0 ≤ rh (above m h) e := by
  simp only [rh, slack] at pres
  simp only [rh, slack, above]
  split <;> split <;> split <;> split <;> omega

private theorem restrict_gradient_of_binary {n} (h : Height) (binary : ∀ p, h p = 0 ∨ h p = 1)
    {O : OrdinaryCycle} (conform : Conforms (gradient n h) O) {s : Segment} (hs : BoardSide n s) :
    O.signed s = 0 ∨ O.signed s = diff h s := by
  by_cases used : O.signed s = 0
  · exact Or.inl used
  · have agree := conform s used
    rw [gradient_value hs] at agree
    have src := binary s.src
    have dst := binary s.dst
    unfold Agrees diff at agree
    unfold diff
    omega

private theorem restrict_on_perimeter {n} (h : Height) (binary : ∀ p, h p = 0 ∨ h p = 1)
    {O : OrdinaryCycle} (conform : Conforms (gradient n h) O) {p q : Pt}
    (hp : Inside n p) (hq : Inside n q) (side : ∃ s : Segment, SameEdge p q s.src s.dst) :
    O.increment q - O.increment p = 0 ∨ O.increment q - O.increment p = h q - h p := by
  obtain ⟨s,ends⟩ := side
  have jump := restrict_gradient_of_binary h binary conform (side_on_board_of_ends hp hq ends)
  rw [← O.signed_primitive s] at jump
  unfold diff at jump
  rcases ends with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] at jump <;> omega

/-- For binary labels, every conforming constituent preserves each
rhombus on which the binary increment preserves slack. The four exterior
sides already suffice to prove the local assertion. -/
theorem binary_cycle_preserves {n} (h : Height) (binary : ∀ p, h p = 0 ∨ h p = 1)
    {O : OrdinaryCycle} (conform : Conforms (gradient n h) O) {e : Segment}
    (dom : DomainRhombus (Inside n) e) (pres : 0 ≤ rh h e) : 0 ≤ flowSlack O.signed e := by
  have same (s : Segment) (_ : BoardSide n s) : O.signed s = diff O.increment s := (O.signed_primitive s).symm
  rw [flowSlack_eq_rh same dom]
  obtain ⟨src,dst,plus,minus⟩ := dom
  obtain ⟨⟨s,a,_⟩,⟨t,b,_⟩⟩ := incident_sides e
  obtain ⟨fromDstPlus,fromDstMinus⟩ := destination_sides e
  have wa := restrict_on_perimeter h binary conform src plus ⟨s,a⟩
  have wb := restrict_on_perimeter h binary conform src minus ⟨t,b⟩
  have wc := restrict_on_perimeter h binary conform dst plus fromDstPlus
  have wd := restrict_on_perimeter h binary conform dst minus fromDstMinus
  have ba := binary e.src
  have bb := binary e.dst
  have bc := binary e.tips.1
  have bd := binary e.tips.2
  simp only [rh,slack] at pres ⊢
  omega

private theorem board_of_mem_hiveSites {n : Nat} {p : Pt} (h : p ∈ hiveSites n) : Inside n p := by
  obtain ⟨i,j⟩ := p
  simp only [hiveSites, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨a,ha,b,hb,hi,hj⟩ := h
  simp only [Inside, Prod.fst, Prod.snd]
  omega

private theorem minimum_on_list {α : Type} (h : α → Int) (l : List α) (nonempty : l ≠ []) :
    ∃ a ∈ l, ∀ b ∈ l, h a ≤ h b := by
  induction l with
  | nil => exact (nonempty rfl).elim
  | cons a l ih =>
    by_cases empty : l = []
    · subst l
      exact ⟨a,by simp,by simp⟩
    · obtain ⟨m,hm,min⟩ := ih empty
      by_cases first : h a ≤ h m
      · refine ⟨a,by simp,fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | inTail
        · omega
        · exact Int.le_trans first (min b inTail)
      · refine ⟨m,List.mem_cons_of_mem _ hm,fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | inTail
        · omega
        · exact min b inTail

private theorem above_agrees {m : Int} {h : Height} {s : Segment} {unit : Int}
    (onCut : Agrees (diff (above m h) s) unit) : Agrees (diff h s) unit := by
  by_cases hi : m < h s.dst <;> by_cases lo : m < h s.src <;>
    simp [above,diff,Agrees,hi,lo] at onCut ⊢ <;> omega

/-- Situation 1 without a polygon construction. Cut above the global
minimum of the integrated difference and extract a constituent of that
binary circulation. The forbidden clockwise pairs exclude its only
possible additional negative slack. -/
theorem situation1_conforming_preserving {n b} (x y : IntegralHiveFlow n b) (ne : x ≠ y)
    (stays : StaysInFlatspaces x y) :
    ∃ O : OrdinaryCycle, InHive n O.suppress ∧ Conforms (difference x.current y.current) O ∧
      SlackPreserving x.current O := by
  let d := difference x.current y.current
  let h := integrate d 0
  have values (s : Segment) (loc : BoardSide n s) : d.value s = diff h s :=
    (integrate_realizes d 0 s loc).symm
  have origin : Inside n (0,0) := by simp [Inside]
  obtain ⟨p,hp,atMin⟩ := minimum_on_list h (hiveSites n) (List.ne_nil_of_mem (mem_hiveSites origin))
  let m := h p
  let cut := above m h
  have lower (q : Pt) (loc : Inside n q) : m ≤ h q := atMin q (mem_hiveSites loc)
  let c := gradient n cut
  have zeroRim : ZeroRim c := by
    intro e he
    have eq := difference_zeroRim x y e he
    change d.value e = 0 at eq
    rw [values e ⟨he.1,he.2.1⟩] at eq
    have flat : h e.dst = h e.src := by unfold diff at eq; omega
    rw [gradient_value ⟨he.1,he.2.1⟩]
    simp [cut, above, diff, flat]
  have activeCut : ∃ e, c.value e ≠ 0 := by
    apply Classical.byContradiction
    intro none
    obtain ⟨e,he⟩ := difference_nonzero ne
    change d.value e ≠ 0 at he
    have loc := (flatDirection_of_stays stays).internal _ he
    have unequal := he
    rw [values e ⟨loc.1,loc.2.1⟩] at unequal
    have hot : ∃ q, Inside n q ∧ m < h q := by
      have a := lower e.src loc.1
      have b := lower e.dst loc.2.1
      by_cases high : m < h e.src
      · exact ⟨e.src,loc.1,high⟩
      · have go : m < h e.dst := by unfold diff at unequal; omega
        exact ⟨e.dst,loc.2.1,go⟩
    obtain ⟨q,hq,high⟩ := hot
    have fixed (v : Pt) (hv : Inside n v) : cut v = cut (0,0) := by
      apply board_height_unique (n := n) (h := cut) (k := fun _ => cut (0,0)) rfl _ v hv
      intro s hs
      have zero : c.value s = 0 := Classical.byContradiction (fun h => none ⟨s,h⟩)
      rw [gradient_value hs] at zero
      exact zero.trans (Int.sub_self _).symm
    have eq := (fixed p (board_of_mem_hiveSites hp)).trans (fixed q hq).symm
    simp [cut,m,above] at high eq ⊢
    omega
  obtain ⟨O,board,alongCut⟩ := extract_conforming_cycle c zeroRim activeCut
  refine ⟨O,board,?_,?_⟩
  · intro s visited
    obtain ⟨i,hi⟩ := (signed_nonzero_iff_white O s).mp visited
    have loc := hi ▸ (cycle_uses_internal_midpoint O board i).1
    have sign := alongCut s visited
    rw [gradient_value loc] at sign
    rw [values s loc]
    exact above_agrees sign
  · intro e dom flat
    apply binary_cycle_preserves cut (above_binary m h) alongCut dom
    have noClockwise := no_double_clockwise stays e
    rw [doubleClockwise_iff_strict_min d h values dom] at noClockwise
    have changeAtRhombus := (flatDirection_of_stays stays).preserving e dom flat
    rw [flowSlack_eq_rh values dom] at changeAtRhombus
    exact above_slack m h e (lower _ dom.1) (lower _ dom.2.1) (lower _ dom.2.2.1)
      (lower _ dom.2.2.2) changeAtRhombus noClockwise

theorem conforming_cycle_in_flatspace {n b} {x y : IntegralHiveFlow n b}
    (stays : StaysInFlatspaces x y) {O : OrdinaryCycle} (board : InHive n O.suppress)
    (conform : Conforms (difference x.current y.current) O) :
    ∀ i, SameFlatspace x.current (O.black ⟨0,O.nonempty⟩) (O.black i) := by
  have edge (i : Fin O.count) : FlatAdjacent x.current (O.black i) (O.black (cyclicNext i)) := by
    have hs := cycle_uses_internal_midpoint O board i
    have dom := domain_iff_board_faces.mpr hs.2
    have sign := conform (O.white i) ((signed_nonzero_iff_white O _).mpr ⟨i,rfl⟩)
    have flat : flowSlack x.current.value (O.white i) = 0 := by
      apply Classical.byContradiction
      intro notFlat
      have zero := stays (O.white i) dom notFlat
      rw [zero] at sign
      simp [Agrees] at sign
    exact ⟨O.white i,dom,flat,O.passage i⟩
  have toIndex (k : Nat) (hk : k < O.count) :
      SameFlatspace x.current (O.black ⟨0,O.nonempty⟩) (O.black ⟨k,hk⟩) := by
    induction k with
    | zero => exact ⟨Walk.nil _⟩
    | succ k ih =>
      let prior : Fin O.count := ⟨k,by omega⟩
      have next : cyclicNext prior = ⟨k+1,hk⟩ := by
        apply Fin.ext
        simp [cyclicNext,prior,hk]
      obtain ⟨path⟩ := ih prior.isLt
      have last := edge prior
      rw [next] at last
      exact ⟨path.append (.cons last (.nil _))⟩
  exact fun i => toIndex i i.isLt

/-- Situation 2 starts with an actual supported crossing into another flat
component, and an outgoing crossing giving a supported turn there. This is
at the level of a board segment. The monotonicity on a whole flatspace side
from BI Lemma 4.13 is a separate geometric statement. -/
theorem supported_turn_between_flatspaces {n b} {x y : IntegralHiveFlow n b}
    (crosses : ¬ StaysInFlatspaces x y) :
    ∃ (e t : Segment) (f g h : Face),
      DomainRhombus (Inside n) e ∧ flowSlack x.current.value e ≠ 0 ∧
      Supported (difference x.current y.current).value e f g ∧
      ¬ SameFlatspace x.current f g ∧
      Supported (difference x.current y.current).value t g h ∧ t ≠ e := by
  classical
  have existsCrossing : ∃ e, DomainRhombus (Inside n) e ∧ flowSlack x.current.value e ≠ 0 ∧
      (difference x.current y.current).value e ≠ 0 := by
    apply Classical.byContradiction
    intro none
    exact crosses (fun e he nonflat => Classical.byContradiction (fun active => none ⟨e,he,nonflat,active⟩))
  obtain ⟨e,dom,nonflat,nonzero⟩ := existsCrossing
  let d := difference x.current y.current
  have oriented : ∃ f g, Supported d.value e f g := by
    by_cases sign : 0 < d.value e
    · exact ⟨_,_,Or.inl ⟨rfl,rfl,sign⟩⟩
    · change d.value e ≠ 0 at nonzero
      exact ⟨_,_,Or.inr ⟨rfl,rfl,by omega⟩⟩
  obtain ⟨f,g,enter⟩ := oriented
  have separated : ¬ SameFlatspace x.current f g := by
    intro same
    have slope := sameFlatspace_slope_eq same
    apply nonflat
    apply (slack_zero_iff_slope_eq x.current dom).mpr
    rcases enter.adjacent with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact slope
    · exact slope.symm
  obtain ⟨t,h,leave⟩ := exit_of_incoming (difference_zeroRim x y) enter
  refine ⟨e,t,f,g,h,dom,nonflat,enter,separated,leave,?_⟩
  rintro rfl
  have same := leave.start_unique enter
  apply separated
  subst g
  exact ⟨Walk.nil f⟩

def oppositeSide : HiveFlowTransport.Side → HiveFlowTransport.Side
  | .plus => .minus
  | .minus => .plus

private def straightPrev (e : Segment) : Segment :=
  let (i,j) := e.base
  match e.axis with
  | .east => eastSide (i-1) j
  | .north => northSide i (j-1)
  | .diag => diagonal (i+1) (j-1)

def clockwisePrev (side : HiveFlowTransport.Side) (e : Segment) : Segment :=
  match side with
  | .plus => straightPrev e
  | .minus => straightNext e

private theorem clockwisePrev_link (side : HiveFlowTransport.Side) (e : Segment) :
    ClockwiseNext side (clockwisePrev side e) e := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  cases side <;> cases axis <;>
    simp [ClockwiseNext,clockwisePrev,straightPrev,straightNext,eastSide,northSide,diagonal,Int.sub_add_cancel,Int.add_sub_cancel]

private def clockwiseCoord (n : Nat) (side : HiveFlowTransport.Side) (e : Segment) : Int :=
  let (i,j) := e.base
  match side,e.axis with
  | .plus,.east => i
  | .plus,.north | .plus,.diag => j
  | .minus,.east => (n : Int)-i
  | .minus,.north | .minus,.diag => (n : Int)-j

private theorem clockwiseCoord_on_board {n side e} (he : BoardSide n e) : 0 ≤ clockwiseCoord n side e := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  have coords := (boardSide_coords n i j axis).mp he
  cases side <;> cases axis <;> simp [clockwiseCoord] <;> omega

private theorem clockwiseCoord_prev (n : Nat) (side : HiveFlowTransport.Side) (e : Segment) :
    clockwiseCoord n side (clockwisePrev side e) = clockwiseCoord n side e - 1 := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  cases side <;> cases axis <;>
    simp [clockwiseCoord,clockwisePrev,straightPrev,straightNext,eastSide,northSide,diagonal] <;> omega

def FlatspaceBoundary {n} (x : ClosedFlow n) (root : Face) (side : HiveFlowTransport.Side) (e : Segment) : Prop :=
  DomainRhombus (Inside n) e ∧ SameFlatspace x root (side.face e) ∧
    ¬ SameFlatspace x root ((oppositeSide side).face e)

private theorem flatspaceBoundary_face {n} {x : ClosedFlow n} {root side e}
    (h : FlatspaceBoundary x root side e) : BoardFace n (side.face e) := by
  have both := domain_iff_board_faces.mp h.1
  cases side
  · exact both.1
  · exact both.2

private theorem flatspaceBoundary_nonflat {n} {x : ClosedFlow n} {root side e}
    (h : FlatspaceBoundary x root side e) : flowSlack x.value e ≠ 0 := by
  intro flat
  apply h.2.2
  refine h.2.1.trans ⟨Walk.cons ⟨e,h.1,flat,?_⟩ (Walk.nil _)⟩
  cases side
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

private theorem entrance_on_clockwise_run {n b} (x y : IntegralHiveFlow n b)
    (root : Face) (side : HiveFlowTransport.Side) (e : Segment)
    (edge : FlatspaceBoundary x.current root side e)
    (positive : 0 < enteringFlux (difference x.current y.current) side e) :
    ∃ k, FlatspaceBoundary x.current root side k ∧
      0 < enteringFlux (difference x.current y.current) side k ∧
      ¬ FlatspaceBoundary x.current root side (clockwisePrev side k) := by
  let d := difference x.current y.current
  have pres (s : Segment) (dom : DomainRhombus (Inside n) s) (flat : flowSlack x.current.value s = 0) :
      0 ≤ flowSlack d.value s := by
    change 0 ≤ flowSlack (difference x.current y.current).value s
    rw [difference_slack,flat,Int.sub_zero]
    exact y.feasible s dom
  have find (m : Nat) : ∀ t, (clockwiseCoord n side t).toNat = m →
      FlatspaceBoundary x.current root side t → 0 < enteringFlux d side t →
      ∃ k, FlatspaceBoundary x.current root side k ∧ 0 < enteringFlux d side k ∧
        ¬ FlatspaceBoundary x.current root side (clockwisePrev side k) := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro t ht boundary pos
      let prev := clockwisePrev side t
      by_cases boundaryPrev : FlatspaceBoundary x.current root side prev
      · have comp := boundaryPrev.2.1.symm.trans boundary.2.1
        have mono := (clockwise_pair_monotone x d (flatspaceBoundary_face boundaryPrev)
          (flatspaceBoundary_face boundary) comp (clockwisePrev_link side t) pres).2
        have prevNonnegative := clockwiseCoord_on_board (side := side) ⟨boundaryPrev.1.1,boundaryPrev.1.2.1⟩
        have dec : clockwiseCoord n side prev = clockwiseCoord n side t - 1 := clockwiseCoord_prev n side t
        have below : (clockwiseCoord n side prev).toNat < m := by omega
        exact ih _ below _ rfl boundaryPrev (by omega)
      · exact ⟨t,boundary,pos,boundaryPrev⟩
  exact find _ e rfl edge positive

/-- Choose the first edge of the clockwise boundary run and a supported
turn starting there, as in the input to BI Algorithm 3. -/
theorem supported_turn_at_entrance {n b} {x y : IntegralHiveFlow n b}
    (crosses : ¬ StaysInFlatspaces x y) :
    ∃ (root : Face) (side : HiveFlowTransport.Side) (k t : Segment) (h : Face),
      FlatspaceBoundary x.current root side k ∧ flowSlack x.current.value k ≠ 0 ∧
      ¬ FlatspaceBoundary x.current root side (clockwisePrev side k) ∧
      Supported (difference x.current y.current).value k ((oppositeSide side).face k) (side.face k) ∧
      Supported (difference x.current y.current).value t (side.face k) h ∧ t ≠ k := by
  let d := difference x.current y.current
  obtain ⟨e,_,u,v,_,dom,_,inflow,separated,_,_⟩ := supported_turn_between_flatspaces crosses
  have selection : ∃ side, FlatspaceBoundary x.current v side e ∧ 0 < enteringFlux d side e := by
    rcases inflow with ⟨rfl,rfl,pos⟩ | ⟨rfl,rfl,neg⟩
    · exact ⟨.plus,⟨dom, SameFlatspace.refl _ _,fun same => separated same.symm⟩,pos⟩
    · exact ⟨.minus,⟨dom, SameFlatspace.refl _ _,fun same => separated same.symm⟩,by
        change 0 < -d.value e
        change d.value e < 0 at neg
        omega⟩
  obtain ⟨side,entry,pos⟩ := selection
  obtain ⟨k,boundary,positive,first⟩ := entrance_on_clockwise_run x y v side e entry pos
  have arrives : Supported d.value k ((oppositeSide side).face k) (side.face k) := by
    cases side
    · exact Or.inl ⟨rfl,rfl,positive⟩
    · change 0 < -d.value k at positive
      exact Or.inr ⟨rfl,rfl,by omega⟩
  obtain ⟨t,h,leaves⟩ := exit_of_incoming (difference_zeroRim x y) arrives
  refine ⟨v,side,k,t,h,boundary,flatspaceBoundary_nonflat boundary,first,arrives,leaves,?_⟩
  rintro rfl
  have same := leaves.start_unique arrives
  apply boundary.2.2
  exact same ▸ boundary.2.1

def MajoritySupport {n} (d : ClosedFlow n) (O : OrdinaryCycle) : Prop :=
  O.count < 2 * supportCount (boardSides n) d.value O

def CrossingSupported {n} (d : ClosedFlow n) (O : OrdinaryCycle) (i : Fin O.count) : Prop :=
  Agrees (d.value (O.white i)) (O.signed (O.white i))

noncomputable instance {n} (d : ClosedFlow n) (O : OrdinaryCycle) (i : Fin O.count) : Decidable (CrossingSupported d O i) :=
  inferInstanceAs (Decidable (Agrees (d.value (O.white i)) (O.signed (O.white i))))

private theorem cyclicNext_inj {m : Nat} {i j : Fin m} (same : cyclicNext i = cyclicNext j) : i = j := by
  have val := congrArg Fin.val same
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  have formula (a : Fin m) : (cyclicNext a).val = (if a.val+1 < m then a.val+1 else 0) := by
    unfold cyclicNext
    split <;> rfl
  rw [formula i,formula j] at val
  by_cases a : i.val+1 < m <;> by_cases b : j.val+1 < m <;> simp [a,b] at val <;> omega

private theorem cardinality_good_crossings {n} (d : ClosedFlow n) (O : OrdinaryCycle)
    (board : InHive n O.suppress) :
    ((List.finRange O.count).filter fun i => decide (CrossingSupported d O i)).length =
      supportCount (boardSides n) d.value O := by
  let indices := (List.finRange O.count).filter fun i => decide (CrossingSupported d O i)
  change indices.length = _
  have lengthMap : (indices.map O.white).length = indices.length := by simp
  rw [← lengthMap]
  apply list_length_eq_of_same_mem
  · have nodup : indices.Nodup := List.filter_sublist.nodup (nodup_ofFn _ (fun h => h))
    rw [List.Nodup, List.pairwise_map]
    exact nodup.imp (fun ne eq => ne (O.whiteSimple eq))
  · exact List.filter_sublist.nodup (boardSides_nodup n)
  · intro e
    constructor
    · intro seen
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp seen
      exact List.mem_filter.mpr ⟨mem_boardSides.mpr (cycle_uses_internal_midpoint O board i).1,
        (List.mem_filter.mp hi).2⟩
    · intro yes
      obtain ⟨_,h⟩ := List.mem_filter.mp yes
      have agree := of_decide_eq_true h
      have nonzero : O.signed e ≠ 0 := by rcases agree with ⟨_,sign⟩ | ⟨_,sign⟩ <;> omega
      obtain ⟨i,rfl⟩ := (signed_nonzero_iff_white O e).mp nonzero
      exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩,rfl⟩

private theorem filter_partition_lengths {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] :
    (l.filter fun a => decide (P a)).length + (l.filter fun a => decide (¬ P a)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [length_filter_cons,List.length_cons]
    by_cases active : P a
    · rw [if_pos active, if_neg (fun h => h active)]
      omega
    · rw [if_neg active, if_pos active]
      omega

/-- Pair each unsupported crossing with its supported successor. A pair
of consecutive supported crossings gives a supported crossing outside
that pairing, so the majority is strict. -/
theorem majority_of_isolated_gaps {n} (d : ClosedFlow n) (O : OrdinaryCycle)
    (board : InHive n O.suppress)
    (isolated : ∀ i, ¬ CrossingSupported d O i → CrossingSupported d O (cyclicNext i))
    (extra : ∃ i, CrossingSupported d O i ∧ CrossingSupported d O (cyclicNext i)) : MajoritySupport d O := by
  let good := (List.finRange O.count).filter fun i => decide (CrossingSupported d O i)
  let bad := (List.finRange O.count).filter fun i => decide (¬ CrossingSupported d O i)
  obtain ⟨i,supported,extraGood⟩ := extra
  let pair := bad.map cyclicNext
  have badNodup : bad.Nodup := List.filter_sublist.nodup (nodup_ofFn _ (fun h => h))
  have pairNodup : pair.Nodup := by
    change (bad.map cyclicNext).Nodup
    rw [List.Nodup, List.pairwise_map]
    exact badNodup.imp (fun ne eq => ne (cyclicNext_inj eq))
  have outside : cyclicNext i ∉ pair := by
    intro hit
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp hit
    have same := cyclicNext_inj eq
    subst j
    exact (of_decide_eq_true (List.mem_filter.mp hj).2) supported
  have cover (j) (mem : j ∈ cyclicNext i :: pair) : j ∈ good := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_ofFn.mpr ⟨j,rfl⟩,decide_eq_true ?_⟩
    rcases List.mem_cons.mp mem with rfl | inPair
    · exact extraGood
    · obtain ⟨k,inBad,rfl⟩ := List.mem_map.mp inPair
      exact isolated k (of_decide_eq_true (List.mem_filter.mp inBad).2)
  have len := nodup_length_le_cover _ good (List.nodup_cons.mpr ⟨outside,pairNodup⟩) cover
  have partition := filter_partition_lengths (List.finRange O.count) (CrossingSupported d O)
  change good.length + bad.length = (List.finRange O.count).length at partition
  simp only [List.length_finRange] at partition
  have used := cardinality_good_crossings d O board
  change good.length = _ at used
  change (cyclicNext i :: bad.map cyclicNext).length ≤ good.length at len
  simp only [List.length_cons,List.length_map] at len
  unfold MajoritySupport
  omega

/-- On each acute turn, choose the exterior side carrying its outgoing
half-arc. For north-oriented rhombi this is the other parallel pair than
the one used in `flowSlack`. -/
def outgoingSlackSides (e : Segment) : Segment × Segment :=
  let (i,j) := e.base
  match e.axis with
  | .east | .diag => slackSides e
  | .north => (diagonal i j,diagonal (i-1) j)

theorem slack_eq_outgoing_terms {n} (d : ClosedFlow n) {e : Segment} (dom : DomainRhombus (Inside n) e) :
    flowSlack d.value e = d.value (outgoingSlackSides e).1 - d.value (outgoingSlackSides e).2 := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  cases axis
  · rfl
  · have coords := (domain_coords n i j .north).mp dom
    have upright := d.upright i j (by omega) coords.2.1 coords.2.2
    have inverted := d.inverted (i-1) j (by omega) coords.2.1 (by omega)
    rw [Int.sub_add_cancel] at inverted
    change d.value (eastSide (i-1) (j+1)) - d.value (eastSide i j) =
      d.value (diagonal i j) - d.value (diagonal (i-1) j)
    omega
  · rfl

theorem supported_outgoing_double_loss {n} (d : ClosedFlow n) (O : OrdinaryCycle)
    (board : InHive n O.suppress) {e : Segment} (dom : DomainRhombus (Inside n) e)
    (loss : flowSlack O.signed e = -2)
    (first : Agrees (d.value (outgoingSlackSides e).1) (O.signed (outgoingSlackSides e).1))
    (second : Agrees (d.value (outgoingSlackSides e).2) (O.signed (outgoingSlackSides e).2)) :
    flowSlack d.value e ≤ -2 := by
  have values : (cycleFlow n O).value = O.signed := funext (cycleFlow_all_values board)
  have terms := slack_eq_outgoing_terms (cycleFlow n O) dom
  rw [values,loss] at terms
  have a := signed_cases O (outgoingSlackSides e).1
  have b := signed_cases O (outgoingSlackSides e).2
  have neg : O.signed (outgoingSlackSides e).1 = -1 := by omega
  have pos : O.signed (outgoingSlackSides e).2 = 1 := by omega
  rw [slack_eq_outgoing_terms d dom]
  rw [neg] at first
  rw [pos] at second
  simp [Agrees] at first second
  omega

/-- Inflows on the four outer sides of a rhombus. The `plusSlack` and
`minusSlack` sides are those leaving the acute counterclockwise turns.
The diagonal is directed from the minus face to the plus face. -/
structure RhombusPorts where
  plusSlack : Int
  plusOther : Int
  minusSlack : Int
  minusOther : Int
  diagonalFlux : Int

def rhombusPorts {n} (d : ClosedFlow n) (e : Segment) : RhombusPorts :=
  let (i,j) := e.base
  match e.axis with
  | .east => ⟨-d.value (northSide i j), d.value (diagonal i j),
    d.value (northSide (i+1) (j-1)), -d.value (diagonal i (j-1)), d.value e⟩
  | .north => ⟨-d.value (diagonal (i-1) j), -d.value (eastSide (i-1) (j+1)),
    d.value (diagonal i j), d.value (eastSide i j), d.value e⟩
  | .diag => ⟨d.value (eastSide i j), -d.value (northSide i j),
    -d.value (eastSide i (j+1)), d.value (northSide (i+1) j), d.value e⟩

theorem rhombus_ports_balance {n} (d : ClosedFlow n) {e : Segment} (dom : DomainRhombus (Inside n) e) :
    let p := rhombusPorts d e
    p.plusSlack + p.plusOther + p.diagonalFlux = 0 ∧
    p.minusSlack + p.minusOther - p.diagonalFlux = 0 ∧
    flowSlack d.value e = p.plusSlack + p.minusSlack := by
  have slackTerms := slack_eq_outgoing_terms d dom
  obtain ⟨⟨i,j⟩,axis⟩ := e
  have coords := (domain_coords n i j axis).mp dom
  cases axis
  · have a := d.upright i j coords.1 (by omega) coords.2.2
    have b := d.inverted i (j-1) coords.1 (by omega) (by omega)
    rw [Int.sub_add_cancel] at b
    change -d.value (northSide i j) + d.value (diagonal i j) + d.value (eastSide i j) = 0 ∧
      d.value (northSide (i+1) (j-1)) + -d.value (diagonal i (j-1)) - d.value (eastSide i j) = 0 ∧ _
    change flowSlack d.value (eastSide i j) = d.value (northSide (i+1) (j-1)) - d.value (northSide i j) at slackTerms
    change _ ∧ _ ∧ flowSlack d.value (eastSide i j) = -d.value (northSide i j) + d.value (northSide (i+1) (j-1))
    omega
  · have a := d.inverted (i-1) j (by omega) coords.2.1 (by omega)
    have b := d.upright i j (by omega) coords.2.1 coords.2.2
    rw [Int.sub_add_cancel] at a
    change flowSlack d.value (northSide i j) = d.value (diagonal i j) - d.value (diagonal (i-1) j) at slackTerms
    change -d.value (diagonal (i-1) j) + -d.value (eastSide (i-1) (j+1)) + d.value (northSide i j) = 0 ∧
      d.value (diagonal i j) + d.value (eastSide i j) - d.value (northSide i j) = 0 ∧
      flowSlack d.value (northSide i j) = -d.value (diagonal (i-1) j) + d.value (diagonal i j)
    omega
  · have a := d.upright i j coords.1 coords.2.1 (by omega)
    have b := d.inverted i j coords.1 coords.2.1 coords.2.2
    change flowSlack d.value (diagonal i j) = d.value (eastSide i j) - d.value (eastSide i (j+1)) at slackTerms
    change d.value (eastSide i j) + -d.value (northSide i j) + d.value (diagonal i j) = 0 ∧
      -d.value (eastSide i (j+1)) + d.value (northSide (i+1) j) - d.value (diagonal i j) = 0 ∧
      flowSlack d.value (diagonal i j) = d.value (eastSide i j) + -d.value (eastSide i (j+1))
    omega

theorem doubleClockwise_iff_portSigns {n} (d : ClosedFlow n) (e : Segment) :
    DoubleClockwise d e ↔
      ((let p := rhombusPorts d e; 0 < p.diagonalFlux ∧ p.plusSlack < 0 ∧ 0 < p.minusOther) ∨
       (let p := rhombusPorts d e; p.diagonalFlux < 0 ∧ p.minusSlack < 0 ∧ 0 < p.plusOther)) := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  cases axis <;> simp [DoubleClockwise, DiagClockwiseUp, DiagClockwiseDown, rhombusPorts,
    eastSide, northSide, diagonal] <;> omega

/-- BI Lemma 3.4 in the four port-sign patterns (acute turns first,
then the two orientations of a clockwise pair). The antipodal pair
reverses the turn and interchanges its two faces. -/
theorem antipodal_support {n} (d : ClosedFlow n) {e : Segment}
    (dom : DomainRhombus (Inside n) e) (nonnegative : 0 ≤ flowSlack d.value e) :
    let p := rhombusPorts d e
    ((p.plusSlack < 0 ∧ 0 < p.plusOther) → 0 < p.minusSlack ∧ p.minusOther < 0) ∧
    ((p.minusSlack < 0 ∧ 0 < p.minusOther) → 0 < p.plusSlack ∧ p.plusOther < 0) ∧
    ((0 < p.diagonalFlux ∧ p.plusSlack < 0 ∧ 0 < p.minusOther) → 0 < p.minusSlack ∧ p.plusOther < 0) ∧
    ((p.diagonalFlux < 0 ∧ p.minusSlack < 0 ∧ 0 < p.plusOther) → 0 < p.plusSlack ∧ p.minusOther < 0) := by
  have balance := rhombus_ports_balance d dom
  dsimp only at balance ⊢
  omega

theorem decrease_iff_majority {n b} {x z y : IntegralHiveFlow n b} {O : OrdinaryCycle}
    (board : InHive n O.suppress) (step : CycleDifference x.current z.current O) :
    dist z y < dist x y ↔ MajoritySupport (difference x.current y.current) O := by
  have gain := distance_gain (y := y.current) step
  have partition := signed_counts_partition (boardSides n) (difference x.current y.current).value O
  rw [count_crossed O board] at partition
  change dist x y + otherCount (boardSides n) (difference x.current y.current).value O =
    dist z y + supportCount (boardSides n) (difference x.current y.current).value O at gain
  unfold MajoritySupport
  omega

theorem situation1_step {n b} (x y : IntegralHiveFlow n b) (ne : x ≠ y)
    (stays : StaysInFlatspaces x y) : ∃ z, SourceStep x z ∧ dist z y < dist x y := by
  obtain ⟨O,board,conform,pres⟩ := situation1_conforming_preserving x y ne stays
  obtain ⟨z,_,step,mass⟩ := step_of_conforming_preserving x y O board conform pres
  exact ⟨z,step,by have positive := O.nonempty; omega⟩

/-- Finish the step from the local output checks for Algorithm 3. The
checks use outgoing acute-turn support and the combinatorics of the
crossings, including the turn created when the path is closed. -/
theorem step_of_algorithm3_checks {n b} (x y : IntegralHiveFlow n b) (O : OrdinaryCycle)
    (board : InHive n O.suppress) (pres : SlackPreserving x.current O)
    (outgoing : ∀ e, DomainRhombus (Inside n) e → flowSlack O.signed e = -2 →
      Agrees ((difference x.current y.current).value (outgoingSlackSides e).1) (O.signed (outgoingSlackSides e).1) ∧
      Agrees ((difference x.current y.current).value (outgoingSlackSides e).2) (O.signed (outgoingSlackSides e).2))
    (isolated : ∀ i, ¬ CrossingSupported (difference x.current y.current) O i →
      CrossingSupported (difference x.current y.current) O (cyclicNext i))
    (extra : ∃ i, CrossingSupported (difference x.current y.current) O i ∧
      CrossingSupported (difference x.current y.current) O (cyclicNext i)) :
    ∃ z, CycleDifference x.current z.current O ∧ SourceStep x z ∧ dist z y < dist x y := by
  let d := difference x.current y.current
  have near := nearFlatSafe_of_difference x y O (by
    intro e dom loss
    obtain ⟨a,b⟩ := outgoing e dom loss
    exact supported_outgoing_double_loss d O board dom loss a b)
  have majority := majority_of_isolated_gaps d O board isolated extra
  obtain ⟨z,step⟩ := (slackSafe_iff_augment x O board).mp ((slackSafe_iff_local x O).mpr ⟨pres,near⟩)
  exact ⟨z,step,⟨O,board,step⟩,(decrease_iff_majority board step).mpr majority⟩

/-- The exact remaining local certificate. Situation 1 is proved. In
Situation 2 only pairs with at least two adverse flat rhombi remain. -/
def Remaining81 : Prop :=
  ∀ n : Nat, 0 < n → ∀ b : PartitionBoundary n, ∀ x y : IntegralHiveFlow n b.flux,
    x ≠ y → ¬ StaysInFlatspaces x y → ¬ AtMostOneAdverseFlat x y → ∃ O : OrdinaryCycle,
      InHive n O.suppress ∧ SlackPreserving x.current O ∧ NearFlatSafe x.current O ∧
        MajoritySupport (difference x.current y.current) O

theorem proposition81_iff_remaining : Proposition81 ↔ Remaining81 := by
  constructor
  · intro step n hn b x y ne _ _
    obtain ⟨z,⟨O,board,changeAtArcs⟩,decrease⟩ := step n hn b x y ne
    have safe := (slackSafe_iff_augment x O board).mpr ⟨z,changeAtArcs⟩
    obtain ⟨pres,near⟩ := (slackSafe_iff_local x O).mp safe
    exact ⟨O,board,pres,near,(decrease_iff_majority board changeAtArcs).mp decrease⟩
  · intro remaining n hn b x y ne
    by_cases stays : StaysInFlatspaces x y
    · exact situation1_step x y ne stays
    · by_cases small : AtMostOneAdverseFlat x y
      · obtain ⟨_,z,_,_,_,edge,decrease⟩ := step_of_atMostOneAdverseFlat x y ne small
        exact ⟨z,edge,decrease⟩
      · obtain ⟨O,board,pres,near,majority⟩ := remaining n hn b x y ne stays small
        have safe := (slackSafe_iff_local x O).mpr ⟨pres,near⟩
        obtain ⟨z,changeAtArcs⟩ := (slackSafe_iff_augment x O board).mp safe
        exact ⟨z,⟨O,board,changeAtArcs⟩,(decrease_iff_majority board changeAtArcs).mpr majority⟩

theorem biConnected_of_remaining81 (remaining : Remaining81) : BIConnected :=
  biConnected_of_proposition81 (proposition81_iff_remaining.mpr remaining)

theorem positive_scales_indexed_of_remaining81 {n m d} {b : PartitionBoundary n}
    (remaining : Remaining81) (boundary : HasPartitionBoundary m b)
    (feasible : HiveRigidity.Feasible n m) (plus : HiveRigidity.Feasible n (fun p => m p + d p))
    (minus : HiveRigidity.Feasible n (fun p => m p - d p))
    (rim : ∀ p, ¬ Interior n p → d p = 0) (nonzero : d ≠ fun _ => 0)
    (three : HiveRigidity.ThreeHivesAtOne n m d) (t : Nat) (positive : 0 < t) :
    ∃ point : Fin (2 * t + 1) → HiveRigidity.Fiber n m t,
      (∀ i, (point i).val = HiveRigidity.affineHeight t m d ((i.val : Int) - t)) ∧
      (∀ i j, point i = point j → i = j) ∧ ∀ y, ∃ i, point i = y :=
  positive_scales_indexed_of_BI (biConnected_of_remaining81 remaining) boundary feasible plus minus rim nonzero three t positive

end HiveFlowConnected

#print axioms HiveFlowConnected.boardSides_nodup
#print axioms HiveFlowConnected.dist_zero_iff
#print axioms HiveFlowConnected.distance_gain
#print axioms HiveFlowConnected.lemma82
#print axioms HiveFlowConnected.decreasing_walk_of_descent
#print axioms HiveFlowConnected.biConnected_of_proposition81
#print axioms HiveFlowConnected.agrees_iff_drawn_support
#print axioms HiveFlowConnected.drawn_arc_positive_iff
#print axioms HiveFlowConnected.count_crossed
#print axioms HiveFlowConnected.lemma82_majority
#print axioms HiveFlowConnected.drawnArcs_nodup
#print axioms HiveFlowConnected.mem_drawnArcs
#print axioms HiveFlowConnected.drawn_arc_counts
#print axioms HiveFlowConnected.lemma82_half_arcs
#print axioms HiveFlowConnected.mem_supportedArcs
#print axioms HiveFlowConnected.slackSafe_iff_augment
#print axioms HiveFlowConnected.augmentation_unique
#print axioms HiveFlowConnected.proposition81_iff_secure_cycle
#print axioms HiveFlowConnected.extract_conforming_cycle
#print axioms HiveFlowConnected.conforming_distance
#print axioms HiveFlowConnected.conforming_decomposition
#print axioms HiveFlowConnected.difference_conforming_decomposition
#print axioms HiveFlowConnected.slackSafe_iff_local
#print axioms HiveFlowConnected.supported_double_loss
#print axioms HiveFlowConnected.conforming_nearFlatSafe
#print axioms HiveFlowConnected.step_of_conforming_preserving
#print axioms HiveFlowConnected.step_of_atMostOneAdverseFlat
#print axioms HiveFlowConnected.step_of_positive_slacks
#print axioms HiveFlowConnected.domain_iff_board_faces
#print axioms HiveFlowConnected.slack_zero_iff_slope_eq
#print axioms HiveFlowConnected.sideRhombi_on_board
#print axioms HiveFlowConnected.side_slack_sum
#print axioms HiveFlowConnected.hexagon_slack_eq
#print axioms HiveFlowConnected.opposite_trapezoid_flat
#print axioms HiveFlowConnected.flat_side_pair
#print axioms HiveFlowConnected.clockwise_flat_side_monotone
#print axioms HiveFlowConnected.positive_entrance_of_positive_side_flux
#print axioms HiveFlowConnected.no_double_clockwise_diagonal
#print axioms HiveFlowConnected.no_double_clockwise
#print axioms HiveFlowConnected.doubleClockwise_iff_strict_min
#print axioms HiveFlowConnected.doubleClockwise_iff_portSigns
#print axioms HiveFlowConnected.antipodal_support
#print axioms HiveFlowConnected.binary_cycle_preserves
#print axioms HiveFlowConnected.situation1_conforming_preserving
#print axioms HiveFlowConnected.situation1_step
#print axioms HiveFlowConnected.conforming_cycle_in_flatspace
#print axioms HiveFlowConnected.supported_turn_between_flatspaces
#print axioms HiveFlowConnected.supported_turn_at_entrance
#print axioms HiveFlowConnected.majority_of_isolated_gaps
#print axioms HiveFlowConnected.slack_eq_outgoing_terms
#print axioms HiveFlowConnected.supported_outgoing_double_loss
#print axioms HiveFlowConnected.step_of_algorithm3_checks
#print axioms HiveFlowConnected.decrease_iff_majority
#print axioms HiveFlowConnected.proposition81_iff_remaining
#print axioms HiveFlowConnected.biConnected_of_remaining81
#print axioms HiveFlowConnected.positive_scales_indexed_of_remaining81
