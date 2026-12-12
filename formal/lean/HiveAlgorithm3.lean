import HiveFlowConnected

namespace HiveAlgorithm3

open HiveLocal HiveFlowTransport HiveFlowConnected

/-- A crossing of a white midpoint, oriented towards one black face. -/
structure Crossing where
  edge : Segment
  into : HiveFlowTransport.Side
  deriving DecidableEq

namespace Crossing

def target (a : Crossing) : Face := a.into.face a.edge
def source (a : Crossing) : Face := (oppositeSide a.into).face a.edge
def reverse (a : Crossing) : Crossing := ⟨a.edge, oppositeSide a.into⟩

def flux {n} (d : ClosedFlow n) (a : Crossing) : Int := enteringFlux d a.into a.edge
def Supported {n} (d : ClosedFlow n) (a : Crossing) : Prop := 0 < a.flux d
def OnBoard (n : Nat) (a : Crossing) : Prop := DomainRhombus (Inside n) a.edge

theorem ends (a : Crossing) : SameEdge (plusFace a.edge) (minusFace a.edge) a.source a.target := by
  cases a with
  | mk e s => cases s <;> first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩

theorem board_iff {n} {a : Crossing} :
    a.OnBoard n ↔ BoardFace n a.source ∧ BoardFace n a.target := by
  unfold OnBoard
  rw [domain_iff_board_faces]
  cases a with
  | mk e s => cases s <;> first | exact Iff.rfl | exact and_comm

theorem source_ne_target (a : Crossing) : a.source ≠ a.target := by
  rcases a.ends with ⟨h,k⟩ | ⟨h,k⟩ <;> rw [h,k]
  · exact different_faces a.edge
  · exact Ne.symm (different_faces a.edge)

theorem support_iff {n} (d : ClosedFlow n) (a : Crossing) :
    a.Supported d ↔ HiveFlowConnected.Supported d.value a.edge a.source a.target := by
  obtain ⟨e,s⟩ := a
  cases s <;> simp only [Supported, flux, enteringFlux, source, target, oppositeSide,
    HiveFlowTransport.Side.face, HiveFlowConnected.Supported, different_faces, Ne.symm (different_faces e),
    false_and, true_and, true_or, or_false, false_or] <;> omega

theorem support_on_board {n} {d : ClosedFlow n} (rim : ZeroRim d) {a : Crossing}
    (good : a.Supported d) : a.OnBoard n := by
  have nz : d.value a.edge ≠ 0 := by
    intro zero
    have pos := good
    obtain ⟨e,s⟩ := a
    cases s <;> simp [Supported, flux, enteringFlux, zero] at pos zero ⊢
  have side : BoardSide n a.edge := Classical.byContradiction fun h => nz (d.offBoard _ h)
  have upright := upright_face_on_board side
  have inverted : BoardFace n ((invertedSide a.edge).face a.edge) := by
    exact Classical.byContradiction fun off => nz (rim _ ((inverted_face_off_board_iff side).mp off))
  change DomainRhombus (Inside n) a.edge
  rw [domain_iff_board_faces]
  obtain ⟨⟨p,axis⟩,s⟩ := a
  cases axis
  · exact ⟨upright,inverted⟩
  · exact ⟨inverted,upright⟩
  · exact ⟨upright,inverted⟩

theorem reverse_flux {n} (d : ClosedFlow n) (a : Crossing) : a.reverse.flux d = -a.flux d := by
  obtain ⟨e,s⟩ := a
  cases s <;> simp [reverse,flux,enteringFlux,oppositeSide]

end Crossing

inductive Turn where
  | cw | ccw
  deriving DecidableEq

/-- On either kind of face, the clockwise port order is east, north, diagonal. -/
def Turn.outAxis : Turn → Axis → Axis
  | .cw, .east => .north
  | .cw, .north => .diag
  | .cw, .diag => .east
  | .ccw, .east => .diag
  | .ccw, .north => .east
  | .ccw, .diag => .north

/-- The oriented crossing leaving a black face through the specified axis. -/
def exit (f : Face) (axis : Axis) : Crossing :=
  match f.upper, axis with
  | false, .east => ⟨eastSide f.i f.j, .minus⟩
  | false, .north => ⟨northSide f.i f.j, .plus⟩
  | false, .diag => ⟨diagonal f.i f.j, .minus⟩
  | true, .east => ⟨eastSide f.i (f.j + 1), .plus⟩
  | true, .north => ⟨northSide (f.i + 1) f.j, .minus⟩
  | true, .diag => ⟨diagonal f.i f.j, .plus⟩

@[simp] theorem exit_source (f : Face) (axis : Axis) : (exit f axis).source = f := by
  obtain ⟨i,j,u⟩ := f
  cases u <;> cases axis <;> simp [exit,Crossing.source,oppositeSide,HiveFlowTransport.Side.face,plusFace,minusFace,
    eastSide,northSide,diagonal,Int.add_sub_cancel]

@[simp] theorem exit_axis (f : Face) (axis : Axis) : (exit f axis).edge.axis = axis := by
  obtain ⟨i,j,u⟩ := f
  cases u <;> cases axis <;> rfl

theorem exit_reverses (a : Crossing) : exit a.target a.edge.axis = a.reverse := by
  obtain ⟨⟨⟨i,j⟩,axis⟩,s⟩ := a
  cases s <;> cases axis <;> simp [exit,Crossing.target,Crossing.reverse,oppositeSide,HiveFlowTransport.Side.face,
    plusFace,minusFace,eastSide,northSide,diagonal,Int.sub_add_cancel]

def Crossing.turn (a : Crossing) (t : Turn) : Crossing :=
  exit a.target (t.outAxis a.edge.axis)

@[simp] theorem turn_source (a : Crossing) (t : Turn) : (a.turn t).source = a.target :=
  exit_source _ _

theorem turn_ne_edge (a : Crossing) (t : Turn) : (a.turn t).edge ≠ a.edge := by
  intro eq
  have bad := congrArg Segment.axis eq
  simp only [Crossing.turn,exit_axis] at bad
  cases t <;> cases h : a.edge.axis <;> simp [h,Turn.outAxis] at bad

private theorem boardFace_coords (n : Nat) (i j : Int) (upper : Bool) :
    BoardFace n ⟨i,j,upper⟩ ↔ 0 ≤ i ∧ 0 ≤ j ∧ i+j+(if upper then 2 else 1) ≤ (n : Int) := by
  cases upper <;> simp [BoardFace,Corners,Inside] <;> omega

theorem exit_flux_balance {n} (d : ClosedFlow n) (f : Face) (board : BoardFace n f) :
    (exit f .east).flux d + (exit f .north).flux d + (exit f .diag).flux d = 0 := by
  obtain ⟨i,j,upper⟩ := f
  have c := (boardFace_coords n i j upper).mp board
  cases upper
  · have eq := d.upright i j c.1 c.2.1 c.2.2
    change -d.value (eastSide i j) + d.value (northSide i j) + -d.value (diagonal i j) = 0
    omega
  · have eq := d.inverted i j c.1 c.2.1 c.2.2
    change d.value (eastSide i (j+1)) + -d.value (northSide (i+1) j) + d.value (diagonal i j) = 0
    omega

theorem turn_flux_balance {n} (d : ClosedFlow n) (a : Crossing) (board : BoardFace n a.target) :
    (a.turn .cw).flux d + (a.turn .ccw).flux d = a.flux d := by
  have eq := exit_flux_balance d a.target board
  have rev := exit_reverses a
  have neg := a.reverse_flux d
  cases h : a.edge.axis <;>
    simp only [h, Crossing.turn, Turn.outAxis] at rev ⊢ <;> rw [rev,neg] at eq <;> omega

theorem supported_turn_exists {n} {d : ClosedFlow n} {a : Crossing} (rim : ZeroRim d)
    (incoming : a.Supported d) : (a.turn .cw).Supported d ∨ (a.turn .ccw).Supported d := by
  have eq := turn_flux_balance d a (Crossing.board_iff.mp (a.support_on_board rim incoming)).2
  change 0 < a.flux d at incoming
  change 0 < (a.turn .cw).flux d ∨ 0 < (a.turn .ccw).flux d
  omega

/-- The only diagonal for which a counterclockwise turn is the negative
acute corner is the third side of the triangle. -/
def acuteDiagonal (a : Crossing) : Segment := (a.turn .cw).edge

def Flat {n} (x : ClosedFlow n) (e : Segment) : Prop :=
  DomainRhombus (Inside n) e ∧ flowSlack x.value e = 0

def TurnSafe {n} (x : ClosedFlow n) (a : Crossing) (t : Turn) : Prop :=
  t = .ccw → ¬ Flat x (acuteDiagonal a)

/-- Two consecutive clockwise turns are negative exactly at the
rhombus whose diagonal is the crossing shared by the turns. -/
def JoinSafe {n} (x : ClosedFlow n) (prev : Option Turn) (a : Crossing) (next : Turn) : Prop :=
  prev = some .cw → next = .cw → ¬ Flat x a.edge

def Admissible {n} (x d : ClosedFlow n) (prev : Option Turn) (a : Crossing) (t : Turn) : Prop :=
  (a.turn t).Supported d ∧ TurnSafe x a t ∧ JoinSafe x prev a t

def preferred {n} (x : ClosedFlow n) (a : Crossing) : Turn :=
  if flowSlack x.value a.edge = 0 then .ccw else .cw

def Turn.other : Turn → Turn
  | .cw => .ccw
  | .ccw => .cw

theorem preferred_other (t : Turn) (p : Turn) : t = p ∨ t = p.other := by
  cases t <;> cases p <;> decide

/-- Selection tries the published priority first, then the other supported
safe turn. A failed selection is the trigger for a swerve. -/
noncomputable def selectTurn {n} (x d : ClosedFlow n) (prev : Option Turn) (a : Crossing) : Option Turn := by
  classical
  exact if Admissible x d prev a (preferred x a) then some (preferred x a)
    else if Admissible x d prev a (preferred x a).other then some (preferred x a).other else none

theorem selectTurn_sound {n} {x d : ClosedFlow n} {prev a t}
    (chosen : selectTurn x d prev a = some t) : Admissible x d prev a t := by
  classical
  unfold selectTurn at chosen
  split at chosen
  · cases chosen
    assumption
  · split at chosen
    · cases chosen
      assumption
    · contradiction

theorem selectTurn_none {n} {x d : ClosedFlow n} {prev a} :
    selectTurn x d prev a = none ↔ ∀ t, ¬ Admissible x d prev a t := by
  classical
  unfold selectTurn
  split
  · exact ⟨by simp,fun h => False.elim (h _ (by assumption))⟩
  · split
    · exact ⟨by simp,fun h => False.elim (h _ (by assumption))⟩
    · constructor
      · intro _ t
        rcases preferred_other t (preferred x a) with rfl | rfl <;> assumption
      · intro _
        rfl

/-- The swerve uses the clockwise exit, then the counterclockwise exit;
its middle crossing is the diagonal of the swerve rhombus. -/
def Crossing.swerve (a : Crossing) : Crossing := (a.turn .cw).turn .ccw

@[simp] theorem Crossing.reverse_reverse (a : Crossing) : a.reverse.reverse = a := by
  obtain ⟨e,s⟩ := a
  cases s <;> rfl

@[simp] theorem Crossing.reverse_target (a : Crossing) : a.reverse.target = a.source := rfl

@[simp] theorem Crossing.reverse_source (a : Crossing) : a.reverse.source = a.target := by
  obtain ⟨e,s⟩ := a
  cases s <;> rfl

def Crossing.back (a : Crossing) (t : Turn) : Crossing :=
  (a.reverse.turn t.other).reverse

@[simp] theorem turn_back (a : Crossing) (t : Turn) : (a.turn t).back t = a := by
  obtain ⟨⟨⟨i,j⟩,axis⟩,s⟩ := a
  cases t <;> cases s <;> cases axis <;>
    simp [Crossing.back,Crossing.reverse,Crossing.turn,Crossing.target,Turn.other,Turn.outAxis,
      exit,oppositeSide,HiveFlowTransport.Side.face,plusFace,minusFace,
      eastSide,northSide,diagonal,Int.sub_add_cancel,Int.add_sub_cancel]

theorem turn_complete {a b : Crossing} (link : a.target = b.source) (dist : a.edge ≠ b.edge) :
    ∃ t, a.turn t = b := by
  have eb : exit b.source b.edge.axis = b := by
    simpa only [Crossing.reverse_target, Crossing.reverse_reverse] using exit_reverses b.reverse
  have neq : b.edge.axis ≠ a.edge.axis := by
    intro eq
    rw [← link,eq,exit_reverses] at eb
    have eq' := congrArg (fun c : Crossing => c.edge) eb
    exact dist eq'
  have opts : b.edge.axis = Turn.cw.outAxis a.edge.axis ∨
      b.edge.axis = Turn.ccw.outAxis a.edge.axis := by
    cases ha : a.edge.axis <;> cases hb : b.edge.axis <;> simp_all [Turn.outAxis]
  rcases opts with ax | ax
  · exact ⟨.cw,by simpa only [← ax,link,Crossing.turn] using eb⟩
  · exact ⟨.ccw,by simpa only [← ax,link,Crossing.turn] using eb⟩

theorem swerve_supported {n} (d : ClosedFlow n) (a : Crossing)
    (board : (a.turn .cw).OnBoard n)
    (slack : 0 ≤ flowSlack d.value (acuteDiagonal a))
    (input : a.Supported d) (counter : (a.turn .ccw).Supported d) :
    a.swerve.Supported d := by
  have anti := antipodal_support d board slack
  obtain ⟨⟨⟨i,j⟩,axis⟩,s⟩ := a
  cases s <;> cases axis <;>
    simp [Crossing.swerve,Crossing.Supported,Crossing.flux,Crossing.turn,Crossing.target,
      Turn.outAxis,exit,oppositeSide,HiveFlowTransport.Side.face,plusFace,minusFace,enteringFlux,
      eastSide,northSide,diagonal,rhombusPorts,Int.sub_add_cancel,Int.add_sub_cancel] at anti input counter ⊢ <;>
    omega


@[simp] theorem back_turn (a : Crossing) (t : Turn) : (a.back t).turn t = a := by
  obtain ⟨⟨⟨i,j⟩,axis⟩,s⟩ := a
  cases t <;> cases s <;> cases axis <;> simp [Crossing.back,Crossing.reverse,Crossing.flux,Crossing.turn,Crossing.target,
      Turn.other,Turn.outAxis,exit,oppositeSide,HiveFlowTransport.Side.face,plusFace,minusFace,
      enteringFlux,eastSide,northSide,diagonal,rhombusPorts,Int.sub_add_cancel,Int.add_sub_cancel]

/-- Around a crossed diagonal, the two complementary exits differ by
the slack. This is the signed version of the clockwise antipodal rule. -/
theorem clockwise_alternative_flux {n} (d : ClosedFlow n) (p : Crossing)
    (dom : (p.turn .cw).OnBoard n) :
    ((p.turn .cw).turn .ccw).flux d = p.flux d + flowSlack d.value (p.turn .cw).edge := by
  have bal := rhombus_ports_balance d dom
  obtain ⟨⟨⟨i,j⟩,axis⟩,s⟩ := p
  cases s <;> cases axis <;> simp [Crossing.back,Crossing.reverse,Crossing.flux,Crossing.turn,Crossing.target,
      Turn.other,Turn.outAxis,exit,oppositeSide,HiveFlowTransport.Side.face,plusFace,minusFace,
      enteringFlux,eastSide,northSide,diagonal,rhombusPorts,Int.sub_add_cancel,Int.add_sub_cancel] at bal ⊢ <;> omega

theorem incoming_counterclockwise_flux {n} (d : ClosedFlow n) (a : Crossing)
    (dom : a.OnBoard n) :
    (a.back .ccw).flux d = (a.turn .cw).flux d + flowSlack d.value a.edge := by
  have bal := rhombus_ports_balance d dom
  obtain ⟨⟨⟨i,j⟩,axis⟩,s⟩ := a
  cases s <;> cases axis <;> simp [Crossing.back,Crossing.reverse,Crossing.flux,Crossing.turn,Crossing.target,
      Turn.other,Turn.outAxis,exit,oppositeSide,HiveFlowTransport.Side.face,plusFace,minusFace,
      enteringFlux,eastSide,northSide,diagonal,rhombusPorts,Int.sub_add_cancel,Int.add_sub_cancel] at bal ⊢ <;> omega

/-- The selected entrance is first in clockwise order along its side of
the flatspace. The side immediately before it is excluded by the seed. -/
def Entrance {n} (x : ClosedFlow n) (a : Crossing) : Prop :=
  ∃ root, FlatspaceBoundary x root a.into a.edge ∧
    ¬ FlatspaceBoundary x root a.into (clockwisePrev a.into a.edge)

theorem entrance_on_board {n} {x : ClosedFlow n} {a : Crossing} (h : Entrance x a) :
    a.OnBoard n := by
  obtain ⟨_,boundary,_⟩ := h
  exact boundary.1

theorem Flat.connects {n} {x : ClosedFlow n} {e : Segment} (h : Flat x e) :
    SameFlatspace x (plusFace e) (minusFace e) :=
  ⟨Walk.cons ⟨e,h.1,h.2,Or.inl ⟨rfl,rfl⟩⟩ (Walk.nil _)⟩

theorem entrance_nonflat {n} {x : ClosedFlow n} {a : Crossing} (h : Entrance x a) :
    ¬ Flat x a.edge := by
  obtain ⟨e,side⟩ := a
  obtain ⟨root,boundary,_⟩ := h
  intro flat
  apply boundary.2.2
  have adj := flat.connects
  cases side with
  | plus => exact boundary.2.1.trans adj
  | minus => exact boundary.2.1.trans adj.symm

theorem entrance_exists {n b} {x y : IntegralHiveFlow n b} (crosses : ¬ StaysInFlatspaces x y) :
    ∃ a : Crossing, Entrance x.current a ∧ a.Supported (difference x.current y.current) := by
  obtain ⟨root,side,e,_,_,bound,_,first,input,_,_⟩ := supported_turn_at_entrance crosses
  let a : Crossing := ⟨e,side⟩
  exact ⟨a,⟨root,bound,first⟩,(a.support_iff _).mpr input⟩

/-- History is indexed by the last crossing and the actual preceding turn.
The start keeps the entrance geometry since later flatness tests use it. -/
inductive SafeHistory {n} (x : ClosedFlow n) : Crossing → Option Turn → Prop
  | start {a} : Entrance x a → SafeHistory x a none
  | append {a prev t} : SafeHistory x a prev → (a.turn t).OnBoard n →
      TurnSafe x a t → JoinSafe x prev a t → SafeHistory x (a.turn t) (some t)

theorem SafeHistory.on_board {n} {x : ClosedFlow n} {a prev} (h : SafeHistory x a prev) :
    a.OnBoard n := by
  cases h with
  | start h => exact entrance_on_board h
  | append _ b _ _ => exact b

/-- Two flat rhombi along a straight pair of sides connect the incident
triangles on that side of the supporting line. -/
theorem flat_along_pair {n} {x : ClosedFlow n} (e : Segment) (s : HiveFlowTransport.Side)
    (a : Flat x (sideRhombi s e).1) (b : Flat x (sideRhombi s e).2) :
    SameFlatspace x (s.face e) (s.face (straightNext e)) := by
  have linkA := a.connects
  have linkB := b.connects
  obtain ⟨⟨i,j⟩,axis⟩ := e
  cases s <;> cases axis <;>
    simp [sideRhombi,straightNext,HiveFlowTransport.Side.face,plusFace,minusFace,
      eastSide,northSide,diagonal,Int.sub_add_cancel,Int.add_sub_cancel] at linkA linkB ⊢
  all_goals first
    | exact linkA.trans linkB
    | exact linkA.symm.trans linkB
    | exact linkA.trans linkB.symm
    | exact linkA.symm.trans linkB.symm

theorem flat_across_pair {n b} (x : IntegralHiveFlow n b) (e : Segment)
    (s : HiveFlowTransport.Side) (here : DomainRhombus (Inside n) e)
    (there : DomainRhombus (Inside n) (straightNext e))
    (a : Flat x.current (sideRhombi s e).1) (b : Flat x.current (sideRhombi s e).2) :
    Flat x.current (sideRhombi (oppositeSide s) e).1 ∧
      Flat x.current (sideRhombi (oppositeSide s) e).2 := by
  have h := domain_iff_board_faces.mp here
  have t := domain_iff_board_faces.mp there
  have opp := opposite_trapezoid_flat x e ⟨h.1,t.1⟩ ⟨h.2,t.2⟩
  cases s with
  | plus =>
    obtain ⟨m,k⟩ := sideRhombi_on_board (side := .minus) h.2 t.2
    obtain ⟨r,q⟩ := opp.mp ⟨a.2,b.2⟩
    exact ⟨⟨m,r⟩,⟨k,q⟩⟩
  | minus =>
    obtain ⟨m,k⟩ := sideRhombi_on_board (side := .plus) h.1 t.1
    obtain ⟨r,q⟩ := opp.mpr ⟨a.2,b.2⟩
    exact ⟨⟨m,r⟩,⟨k,q⟩⟩


private def prevOnLine (e : Segment) : Segment :=
  let (i,j) := e.base
  match e.axis with
  | .east => eastSide (i-1) j
  | .north => northSide i (j-1)
  | .diag => diagonal (i+1) (j-1)

private theorem clockwisePrev_eq (p : Crossing) :
    clockwisePrev p.into p.edge = if p.into = .plus then prevOnLine p.edge else straightNext p.edge := by
  obtain ⟨⟨⟨i,j⟩,axis⟩,s⟩ := p
  cases s <;> cases axis <;> rfl

private def lineStart (p : Crossing) : Segment :=
  match p.into with
  | .plus => prevOnLine p.edge
  | .minus => p.edge

private theorem line_endpoints (p : Crossing) :
    SameEdge (lineStart p) (straightNext (lineStart p)) (clockwisePrev p.into p.edge) p.edge := by
  rw [clockwisePrev_eq]
  obtain ⟨⟨⟨i,j⟩,axis⟩,s⟩ := p
  cases s <;> cases axis <;>
    simp [SameEdge,lineStart,prevOnLine,straightNext,eastSide,northSide,diagonal,
      Int.sub_add_cancel,Int.add_sub_cancel]

private theorem acute_back_ccw (a : Crossing) :
    acuteDiagonal (a.back .ccw) = (a.back .cw).edge := by
  obtain ⟨⟨⟨i,j⟩,axis⟩,s⟩ := a
  cases s <;> cases axis <;> simp [acuteDiagonal,Crossing.back,Crossing.reverse,Crossing.turn,Crossing.target,Turn.other,Turn.outAxis,
      exit,oppositeSide,HiveFlowTransport.Side.face,plusFace,minusFace,
      eastSide,northSide,diagonal,Int.sub_add_cancel,Int.add_sub_cancel]

private theorem front_pair_layout (a : Crossing) :
    let p := a.back .cw
    let e := lineStart p
    let front := sideRhombi p.into e
    let back := sideRhombi (oppositeSide p.into) e
    SameEdge front.1 front.2 a.edge (acuteDiagonal a) ∧
      SameEdge back.1 back.2 (p.back .cw).edge (acuteDiagonal ((p.back .cw).back .ccw)) := by
  obtain ⟨⟨⟨i,j⟩,axis⟩,s⟩ := a
  cases s <;> cases axis <;> simp [SameEdge,sideRhombi,straightNext,lineStart,prevOnLine,acuteDiagonal,Crossing.back,Crossing.reverse,Crossing.turn,Crossing.target,Turn.other,Turn.outAxis,
      exit,oppositeSide,HiveFlowTransport.Side.face,plusFace,minusFace,
      eastSide,northSide,diagonal,Int.sub_add_cancel,Int.add_sub_cancel]

private theorem front_pair_on_board {n} {a : Crossing} (aBoard : a.OnBoard n)
    (bBoard : (a.turn .cw).OnBoard n) (pBoard : (a.back .cw).OnBoard n) :
    let e := lineStart (a.back .cw)
    DomainRhombus (Inside n) e ∧ DomainRhombus (Inside n) (straightNext e) := by
  simp only [Crossing.OnBoard,domain_iff_board_faces] at aBoard bBoard pBoard ⊢
  obtain ⟨⟨⟨i,j⟩,axis⟩,s⟩ := a
  cases s <;> cases axis <;>
    simp [boardFace_coords,sideRhombi,straightNext,lineStart,prevOnLine,acuteDiagonal,Crossing.back,Crossing.reverse,Crossing.turn,Crossing.target,Turn.other,Turn.outAxis,
      exit,oppositeSide,HiveFlowTransport.Side.face,plusFace,minusFace,
      eastSide,northSide,diagonal,Int.sub_add_cancel,Int.add_sub_cancel] at aBoard bBoard pBoard ⊢ <;> omega

private theorem side_pair_layout (a : Crossing) :
    let e := lineStart a
    let front := sideRhombi a.into e
    let back := sideRhombi (oppositeSide a.into) e
    SameEdge front.1 front.2 (acuteDiagonal a) (acuteDiagonal (a.turn .cw)) ∧
      SameEdge back.1 back.2 (a.back .cw).edge (acuteDiagonal ((a.back .cw).back .ccw)) := by
  obtain ⟨⟨⟨i,j⟩,axis⟩,s⟩ := a
  cases s <;> cases axis <;> simp [SameEdge,sideRhombi,straightNext,lineStart,prevOnLine,acuteDiagonal,Crossing.back,Crossing.reverse,Crossing.turn,Crossing.target,Turn.other,Turn.outAxis,
      exit,oppositeSide,HiveFlowTransport.Side.face,plusFace,minusFace,
      eastSide,northSide,diagonal,Int.sub_add_cancel,Int.add_sub_cancel]

private theorem side_pair_on_board {n} {a : Crossing} (aBoard : a.OnBoard n)
    (bBoard : (a.turn .cw).OnBoard n) (cBoard : ((a.turn .cw).turn .cw).OnBoard n) :
    DomainRhombus (Inside n) (lineStart a) ∧ DomainRhombus (Inside n) (straightNext (lineStart a)) := by
  simp only [Crossing.OnBoard,domain_iff_board_faces] at aBoard bBoard cBoard ⊢
  obtain ⟨⟨⟨i,j⟩,axis⟩,s⟩ := a
  cases s <;> cases axis <;>
    simp [boardFace_coords,sideRhombi,straightNext,lineStart,prevOnLine,acuteDiagonal,Crossing.back,Crossing.reverse,Crossing.turn,Crossing.target,Turn.other,Turn.outAxis,
      exit,oppositeSide,HiveFlowTransport.Side.face,plusFace,minusFace,
      eastSide,northSide,diagonal,Int.sub_add_cancel,Int.add_sub_cancel] at aBoard bBoard cBoard ⊢ <;> omega

private theorem flats_from_pair {n} {x : ClosedFlow n} {u v e f : Segment}
    (which : SameEdge u v e f) (a : Flat x e) (b : Flat x f) :
    Flat x u ∧ Flat x v := by
  rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨a,b⟩
  · exact ⟨b,a⟩

private theorem entrance_blocks_pair {n} {x : ClosedFlow n} {p : Crossing}
    (entrance : Entrance x p)
    (dom : DomainRhombus (Inside n) (lineStart p))
    (next : DomainRhombus (Inside n) (straightNext (lineStart p)))
    (front : SameFlatspace x (p.into.face (lineStart p)) (p.into.face (straightNext (lineStart p))))
    (back : SameFlatspace x ((oppositeSide p.into).face (lineStart p))
      ((oppositeSide p.into).face (straightNext (lineStart p)))) : False := by
  obtain ⟨root,boundary,first⟩ := entrance
  obtain ⟨pre,current⟩ | ⟨pre,current⟩ := line_endpoints p
  · rw [← current,← pre] at front back
    apply first
    exact ⟨pre ▸ dom,boundary.2.1.trans front.symm,fun same => boundary.2.2 (same.trans back)⟩
  · rw [← pre,← current] at front back
    apply first
    exact ⟨pre ▸ next,boundary.2.1.trans front,fun same => boundary.2.2 (same.trans back.symm)⟩


private theorem history_before_cw {n} {x : ClosedFlow n} {q : Crossing} {prior}
    (h : SafeHistory x q prior) (join : JoinSafe x prior q .cw) (flat : Flat x q.edge)
    (acute : Flat x (acuteDiagonal (q.back .ccw))) : False := by
  cases h with
  | start entrance => exact entrance_nonflat entrance flat
  | @append r earlier t history onBoard safe joinBefore =>
    cases t with
    | cw => exact join rfl rfl flat
    | ccw => exact safe rfl (by simpa only [turn_back] using acute)

private theorem lemma85_for_pair {n b} (x : IntegralHiveFlow n b)
    {p : Crossing} {prior} (h : SafeHistory x.current p prior)
    (dom : DomainRhombus (Inside n) (lineStart p))
    (next : DomainRhombus (Inside n) (straightNext (lineStart p)))
    (f1 : Flat x.current (sideRhombi p.into (lineStart p)).1)
    (f2 : Flat x.current (sideRhombi p.into (lineStart p)).2)
    (backLayout : SameEdge (sideRhombi (oppositeSide p.into) (lineStart p)).1
      (sideRhombi (oppositeSide p.into) (lineStart p)).2
      (p.back .cw).edge (acuteDiagonal ((p.back .cw).back .ccw))) : False := by
  obtain ⟨b1,b2⟩ := flat_across_pair x (lineStart p) p.into dom next f1 f2
  obtain ⟨qFlat,qAcute⟩ := flats_from_pair (same_edge_inverse backLayout) b1 b2
  cases h with
  | start entrance =>
    exact entrance_blocks_pair entrance dom next (flat_along_pair _ _ f1 f2) (flat_along_pair _ _ b1 b2)
  | @append q earlier t history board safe join =>
    cases t with
    | cw =>
      simp only [turn_back] at qFlat qAcute
      exact history_before_cw history join qFlat qAcute
    | ccw =>
      rw [← acute_back_ccw,turn_back] at qFlat
      exact safe rfl qFlat

/-- Lemma 8.5 for the pair that could obstruct the initial clockwise
turn of a swerve, and for the alternative in Claim 8.4(a). -/
theorem front_flat_exclusion {n b} (x : IntegralHiveFlow n b) {a : Crossing}
    (h : SafeHistory x.current a (some .cw)) (flat : Flat x.current a.edge) :
    ¬ Flat x.current (acuteDiagonal a) := by
  intro second
  cases h with
  | @append p prior t history board safe join =>
    have geometry := front_pair_layout (p.turn .cw)
    have onBoard := front_pair_on_board board second.1 (by simpa only [turn_back] using history.on_board)
    simp only [turn_back] at geometry onBoard
    obtain ⟨first,second⟩ := flats_from_pair geometry.1 flat second
    exact lemma85_for_pair x history onBoard.1 onBoard.2 first second geometry.2

/-- Lemma 8.5 for the pair that could obstruct a swerve's second turn. -/
theorem side_flat_exclusion {n b} (x : IntegralHiveFlow n b) {a : Crossing} {prior}
    (h : SafeHistory x.current a prior) (flat : Flat x.current (acuteDiagonal a)) :
    ¬ Flat x.current (acuteDiagonal (a.turn .cw)) := by
  intro second
  have onBoard := side_pair_on_board h.on_board flat.1 second.1
  have geometry := side_pair_layout a
  obtain ⟨first,second⟩ := flats_from_pair geometry.1 flat second
  exact lemma85_for_pair x h onBoard.1 onBoard.2 first second geometry.2

theorem difference_nonnegative_at_flat {n b} (x y : IntegralHiveFlow n b)
    {e : Segment} (flat : Flat x.current e) :
    0 ≤ flowSlack (difference x.current y.current).value e := by
  rw [difference_slack,flat.2,Int.sub_zero]
  exact y.feasible e flat.1

/-- If no single turn is selected, the forced swerve stays in the board,
uses a flat middle diagonal, preserves both local safety tests, and ends
in the difference support. Its middle crossing is unsupported. -/
theorem claim84_swerve {n b} (x y : IntegralHiveFlow n b) {a : Crossing} {prior}
    (history : SafeHistory x.current a prior)
    (input : a.Supported (difference x.current y.current))
    (prevInput : prior = some .cw → (a.back .cw).Supported (difference x.current y.current))
    (none : selectTurn x.current (difference x.current y.current) prior a = none) :
    Flat x.current (acuteDiagonal a) ∧
      ¬ (a.turn .cw).Supported (difference x.current y.current) ∧
      a.swerve.Supported (difference x.current y.current) ∧
      SafeHistory x.current a.swerve (some .ccw) := by
  let d := difference x.current y.current
  have rim := difference_zeroRim x y
  have invalid := selectTurn_none.mp none
  have notCW : ¬ (a.turn .cw).Supported d := by
    intro cw
    have forbidden : ¬ JoinSafe x.current prior a .cw :=
      fun safe => invalid .cw ⟨cw,by simp [TurnSafe],safe⟩
    have bad : prior = some .cw ∧ Flat x.current a.edge := by
      simpa [JoinSafe,not_imp] using forbidden
    have older := prevInput bad.1
    have flux := clockwise_alternative_flux d (a.back .cw) (by simpa only [back_turn] using history.on_board)
    rw [back_turn] at flux
    have nonnegative : 0 ≤ flowSlack d.value a.edge := difference_nonnegative_at_flat x y bad.2
    have ccw : (a.turn .ccw).Supported d := by
      change 0 < (a.back .cw).flux d at older
      change 0 < (a.turn .ccw).flux d
      omega
    exact invalid .ccw ⟨ccw,fun _ => front_flat_exclusion x (bad.1 ▸ history) bad.2,by simp [JoinSafe]⟩
  have ccw := (supported_turn_exists rim input).resolve_left notCW
  have flat : Flat x.current (acuteDiagonal a) :=
    Classical.byContradiction fun nonflat => invalid .ccw ⟨ccw,fun _ => nonflat,by simp [JoinSafe]⟩
  have output := swerve_supported d a flat.1 (difference_nonnegative_at_flat x y flat) input ccw
  have history' : SafeHistory x.current (a.turn .cw) (some .cw) :=
    .append history flat.1 (by simp [TurnSafe]) (fun prev _ dia =>
      front_flat_exclusion x (prev ▸ history) dia flat)
  have history'' : SafeHistory x.current a.swerve (some .ccw) :=
    .append history' (a.swerve.support_on_board rim output)
      (fun _ => side_flat_exclusion x history flat) (by simp [JoinSafe])
  exact ⟨flat,notCW,output,history''⟩


theorem selectTurn_prefers {n} {x d : ClosedFlow n} {prior a}
    (legal : Admissible x d prior a (preferred x a)) :
    selectTurn x d prior a = some (preferred x a) := by
  classical
  simp [selectTurn,legal]

/-- The list holds the entrance crossing and all subsequent crossings up
to, but excluding, the current endpoint. Its targets are visited black
vertices. A block always extends a prefix whose visited targets are distinct. -/
inductive Trace {n b} (x y : IntegralHiveFlow n b) :
    List Crossing → Crossing → Option Turn → Prop
  | start {a} : Entrance x.current a → a.Supported (difference x.current y.current) →
      Trace x y [] a none
  | single {past a prior t} : Trace x y past a prior →
      (past.map Crossing.target).Nodup →
      selectTurn x.current (difference x.current y.current) prior a = some t →
      Trace x y (past ++ [a]) (a.turn t) (some t)
  | swerve {past a prior} : Trace x y past a prior →
      (past.map Crossing.target).Nodup →
      selectTurn x.current (difference x.current y.current) prior a = none →
      Trace x y (past ++ [a,a.turn .cw]) a.swerve (some .ccw)

theorem Trace.state {n b} {x y : IntegralHiveFlow n b} {past a prior} (h : Trace x y past a prior) :
    SafeHistory x.current a prior ∧ a.Supported (difference x.current y.current) ∧
      (prior = some .cw → (a.back .cw).Supported (difference x.current y.current)) := by
  induction h with
  | start entrance supported => exact ⟨.start entrance,supported,by simp⟩
  | @single past a prior t _ _ chosen ih =>
    obtain ⟨supported,safe,join⟩ := selectTurn_sound chosen
    have board := (a.turn t).support_on_board (difference_zeroRim x y) supported
    refine ⟨.append ih.1 board safe join,supported,?_⟩
    intro cw
    simp only [Option.some.injEq] at cw
    subst t
    simpa only [turn_back] using ih.2.1
  | swerve _ _ chosen ih =>
    obtain ⟨_,_,supported,history⟩ := claim84_swerve x y ih.1 ih.2.1 ih.2.2 chosen
    exact ⟨history,supported,by simp⟩

theorem Trace.on_board {n b} {x y : IntegralHiveFlow n b} {past a prior} (h : Trace x y past a prior) :
    ∀ c ∈ past ++ [a], c.OnBoard n := by
  induction h with
  | start entrance supported =>
    intro c mem
    simp only [List.nil_append,List.mem_singleton] at mem
    subst c
    exact entrance_on_board entrance
  | @single past a prior t h _ chosen ih =>
    intro c mem
    rw [List.append_assoc,List.mem_append] at mem
    rcases mem with mem | mem
    · exact ih c (List.mem_append_left _ mem)
    · simp only [List.cons_append,List.nil_append,List.mem_cons,List.mem_nil_iff,or_false] at mem
      rcases mem with rfl | rfl
      · exact h.state.1.on_board
      · exact (a.turn t).support_on_board (difference_zeroRim x y) (selectTurn_sound chosen).1
  | @swerve past a prior h _ chosen ih =>
    intro c mem
    rw [List.append_assoc,List.mem_append] at mem
    rcases mem with mem | mem
    · exact ih c (List.mem_append_left _ mem)
    · simp only [List.cons_append,List.nil_append,List.mem_cons,List.mem_nil_iff,or_false] at mem
      obtain ⟨middle,_,_,last⟩ := claim84_swerve x y h.state.1 h.state.2.1 h.state.2.2 chosen
      rcases mem with rfl | rfl | rfl
      · exact h.state.1.on_board
      · exact middle.1
      · exact last.on_board

theorem Trace.advance {n b} {x y : IntegralHiveFlow n b} {past a prior}
    (h : Trace x y past a prior) (simple : (past.map Crossing.target).Nodup) :
    ∃ past' a' prior', Trace x y past' a' prior' ∧
      (past' = past ++ [a] ∨ past' = past ++ [a,a.turn .cw]) := by
  cases chosen : selectTurn x.current (difference x.current y.current) prior a with
  | none => exact ⟨_,_,_,.swerve h simple chosen,Or.inr rfl⟩
  | some t => exact ⟨_,_,_,.single h simple chosen,Or.inl rfl⟩

private def boardFaces (n : Nat) : List Face :=
  (hiveSites (n-1)).flatMap fun (i,j) => [⟨i,j,false⟩,⟨i,j,true⟩]

private theorem mem_boardFaces {n f} (board : BoardFace n f) : f ∈ boardFaces n := by
  obtain ⟨i,j,upper⟩ := f
  have c := (boardFace_coords n i j upper).mp board
  have loc : Inside (n-1) (i,j) := by
    simp only [Inside,Prod.fst,Prod.snd]
    split at c <;> omega
  apply List.mem_flatMap.mpr
  refine ⟨(i,j),mem_hiveSites loc,?_⟩
  cases upper <;> simp

theorem Trace.length_le_board {n b} {x y : IntegralHiveFlow n b} {past a prior}
    (h : Trace x y past a prior) (simple : (past.map Crossing.target).Nodup) :
    past.length ≤ (boardFaces n).length := by
  have covered : ∀ f ∈ past.map Crossing.target, f ∈ boardFaces n := by
    intro f m
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp m
    exact mem_boardFaces (Crossing.board_iff.mp (h.on_board c (List.mem_append_left _ hc))).2
  simpa only [List.length_map] using nodup_length_le_cover _ _ simple covered

/-- While the trace has no repeat, the number of unvisited entries in a
finite board cover strictly decreases whenever the next trace is simple.
A trace with a repeat stops, including a repeat within a two-turn block. -/
theorem Trace.reaches_repeat {n b} {x y : IntegralHiveFlow n b} {past a prior}
    (h : Trace x y past a prior) :
    ∃ all tail hand, Trace x y all tail hand ∧ ¬ (all.map Crossing.target).Nodup := by
  let bound := (boardFaces n).length
  suffices repeat_of_rank : ∀ m : Nat, ∀ {p z t}, bound - p.length = m →
      Trace x y p z t → ∃ all tail hand, Trace x y all tail hand ∧ ¬ (all.map Crossing.target).Nodup by
    exact repeat_of_rank _ rfl h
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro p z t rank trace
    by_cases simple : (p.map Crossing.target).Nodup
    · obtain ⟨p',z',t',next,expanded⟩ := trace.advance simple
      by_cases simple' : (p'.map Crossing.target).Nodup
      · have cover : p'.length ≤ bound := next.length_le_board simple'
        have grows : p.length < p'.length := by
          rcases expanded with rfl | rfl <;> simp
        have smaller : bound - p'.length < m := by omega
        exact ih _ smaller rfl next
      · exact ⟨p',z',t',next,simple'⟩
    · exact ⟨p,z,t,trace,simple⟩

theorem algorithm3_reaches_repeat {n b} {x y : IntegralHiveFlow n b}
    (crosses : ¬ StaysInFlatspaces x y) :
    ∃ all tail hand, Trace x y all tail hand ∧ ¬ (all.map Crossing.target).Nodup := by
  obtain ⟨a,entrance,supported⟩ := entrance_exists crosses
  exact (Trace.start entrance supported).reaches_repeat



/-- The provenance of a turn: the selected single turn, the initial
clockwise half of a swerve, or its terminal counterclockwise half. -/
inductive Visit {n b} (x y : IntegralHiveFlow n b) : Crossing → Turn → Prop
  | single {past a prior t} : Trace x y past a prior →
      selectTurn x.current (difference x.current y.current) prior a = some t → Visit x y a t
  | first {past a prior} : Trace x y past a prior →
      selectTurn x.current (difference x.current y.current) prior a = none → Visit x y a .cw
  | second {past a prior} : Trace x y past a prior →
      selectTurn x.current (difference x.current y.current) prior a = none →
      Visit x y (a.turn .cw) .ccw

theorem Visit.good {n b} {x y : IntegralHiveFlow n b} {a t} (v : Visit x y a t) :
    TurnSafe x.current a t ∧
      (t = .ccw → (a.turn t).Supported (difference x.current y.current)) ∧
      (t = .cw → a.Supported (difference x.current y.current)) := by
  cases v with
  | single h chosen =>
    obtain ⟨support,safe,_⟩ := selectTurn_sound chosen
    exact ⟨safe,fun _ => support,fun _ => h.state.2.1⟩
  | first h _ => exact ⟨by simp [TurnSafe],by simp,fun _ => h.state.2.1⟩
  | second h chosen =>
    obtain ⟨flat,_,support,_⟩ := claim84_swerve x y h.state.1 h.state.2.1 h.state.2.2 chosen
    exact ⟨fun _ => side_flat_exclusion x h.state.1 flat,fun _ => support,by simp⟩

theorem Visit.unsupported_input {n b} {x y : IntegralHiveFlow n b} {a t} (v : Visit x y a t)
    (bad : ¬ a.Supported (difference x.current y.current)) :
    Flat x.current a.edge ∧ ¬ Flat x.current (acuteDiagonal a) := by
  cases v with
  | single h _ => exact (bad h.state.2.1).elim
  | first h _ => exact (bad h.state.2.1).elim
  | second h chosen =>
    obtain ⟨flat,_,_,_⟩ := claim84_swerve x y h.state.1 h.state.2.1 h.state.2.2 chosen
    exact ⟨flat,side_flat_exclusion x h.state.1 flat⟩

theorem Visit.unsupported_output {n b} {x y : IntegralHiveFlow n b} {a t} (v : Visit x y a t)
    (bad : ¬ (a.turn t).Supported (difference x.current y.current)) :
    Flat x.current (acuteDiagonal a) ∧ (a.turn .ccw).Supported (difference x.current y.current) ∧
      ¬ Flat x.current (acuteDiagonal (a.turn .cw)) := by
  cases v with
  | single _ chosen => exact (bad (selectTurn_sound chosen).1).elim
  | first h chosen =>
    obtain ⟨flat,notCW,_,_⟩ := claim84_swerve x y h.state.1 h.state.2.1 h.state.2.2 chosen
    exact ⟨flat,(supported_turn_exists (difference_zeroRim x y) h.state.2.1).resolve_left notCW,
      side_flat_exclusion x h.state.1 flat⟩
  | second h chosen =>
    exact (bad (claim84_swerve x y h.state.1 h.state.2.1 h.state.2.2 chosen).2.2.1).elim

theorem Trace.arrived_ccw {n b} {x y : IntegralHiveFlow n b} {past a}
    (h : Trace x y past a (some .ccw)) : Visit x y (a.back .ccw) .ccw := by
  cases h with
  | single h _ chosen => simpa only [turn_back] using Visit.single h chosen
  | swerve h _ chosen =>
    change Visit x y (((_ : Crossing).turn .ccw).back .ccw) .ccw
    simpa only [turn_back] using Visit.second h chosen

theorem Visit.counterclockwise_priority {n b} {x y : IntegralHiveFlow n b} {a t} (v : Visit x y a t)
    (flat : Flat x.current a.edge) (safe : TurnSafe x.current a .ccw)
    (support : (a.turn .ccw).Supported (difference x.current y.current)) : t = .ccw := by
  have rank : preferred x.current a = .ccw := by simp [preferred,flat.2]
  have pick (prior) : selectTurn x.current (difference x.current y.current) prior a = some .ccw := by
    have good : Admissible x.current (difference x.current y.current) prior a .ccw :=
      ⟨support,safe,by simp [JoinSafe]⟩
    rw [← rank] at good
    simpa only [rank] using selectTurn_prefers good
  cases v with
  | single _ chosen => rw [pick] at chosen; exact (Option.some.inj chosen).symm
  | first _ chosen => rw [pick] at chosen; contradiction
  | second _ _ => rfl

theorem Visit.clockwise_priority {n b} {x y : IntegralHiveFlow n b} {a t} (v : Visit x y a t)
    (nonflat : ¬ Flat x.current a.edge)
    (support : (a.turn .cw).Supported (difference x.current y.current)) : t = .cw := by
  have pick {past prior} (h : Trace x y past a prior) :
      selectTurn x.current (difference x.current y.current) prior a = some .cw := by
    have nz : flowSlack x.current.value a.edge ≠ 0 :=
      fun z => nonflat ⟨h.state.1.on_board,z⟩
    have rank : preferred x.current a = .cw := by simp [preferred,nz]
    have good : Admissible x.current (difference x.current y.current) prior a .cw :=
      ⟨support,by simp [TurnSafe],fun _ _ => nonflat⟩
    rw [← rank] at good
    simpa only [rank] using selectTurn_prefers good
  cases v with
  | single h chosen => rw [pick h] at chosen; exact (Option.some.inj chosen).symm
  | first h chosen => rw [pick h] at chosen
  | second h chosen =>
    exact (nonflat (claim84_swerve x y h.state.1 h.state.2.1 h.state.2.2 chosen).1).elim

/-- Two clockwise visits cannot be joined over a flat diagonal, even
when the visits were recorded at different occurrences of that crossing. -/
theorem Visit.no_flat_clockwise_pair {n b} {x y : IntegralHiveFlow n b} {a}
    (first : Visit x y a .cw) (second : Visit x y (a.turn .cw) .cw) :
    ¬ Flat x.current (a.turn .cw).edge := by
  intro flat
  let d := difference x.current y.current
  have input := first.good.2.2 rfl
  have middle := second.good.2.2 rfl
  have gain := clockwise_alternative_flux d a flat.1
  have nonneg : 0 ≤ flowSlack d.value (a.turn .cw).edge := difference_nonnegative_at_flat x y flat
  have alternate : ((a.turn .cw).turn .ccw).Supported d := by
    change 0 < a.flux d at input
    change 0 < ((a.turn .cw).turn .ccw).flux d
    omega
  have history : SafeHistory x.current (a.turn .cw) (some .cw) := by
    cases first with
    | single h chosen =>
      obtain ⟨_,safe,join⟩ := selectTurn_sound chosen
      exact .append h.state.1 flat.1 safe join
    | first h chosen =>
      exact ((claim84_swerve x y h.state.1 h.state.2.1 h.state.2.2 chosen).2.1 middle).elim
  have harmless : TurnSafe x.current (a.turn .cw) .ccw :=
    fun _ => front_flat_exclusion x history flat
  have hand := second.counterclockwise_priority flat harmless alternate
  contradiction

private theorem Visit.prior_counterclockwise {n b} {x y : IntegralHiveFlow n b} {a}
    (v : Visit x y a .cw) (flat : Flat x.current a.edge)
    (output : (a.turn .cw).Supported (difference x.current y.current)) :
    Visit x y (a.back .ccw) .ccw := by
  cases v with
  | @single past input prior t h chosen =>
    have join := (selectTurn_sound chosen).2.2
    have notCW : prior ≠ some .cw := fun cw => join cw rfl flat
    cases prior with
    | none =>
      cases h with
      | start ent _ => exact (entrance_nonflat ent flat).elim
    | some prev =>
      cases prev with
      | cw => exact (notCW rfl).elim
      | ccw => exact h.arrived_ccw
  | first h chosen =>
    exact ((claim84_swerve x y h.state.1 h.state.2.1 h.state.2.2 chosen).2.1 output).elim

/-- A consecutive pair retains the chosen hand, its local flat test,
support at counterclockwise exits, and isolation of unsupported crossings. -/
def GoodPair {n} (x d : ClosedFlow n) (a c : Crossing) : Prop :=
  ∃ t, a.turn t = c ∧ TurnSafe x a t ∧
    (t = .ccw → c.Supported d) ∧ (t = .cw → a.Supported d)

def Along {α : Type} (P : α → α → Prop) (xs : List α) : Prop :=
  ∀ (i : Nat) (a b : α), xs[i]? = some a → xs[i+1]? = some b → P a b

private theorem Along.extend {α : Type} {P : α → α → Prop} {xs : List α} {a b : α}
    (h : Along P (xs ++ [a])) (join : P a b) : Along P ((xs ++ [a]) ++ [b]) := by
  intro i u v hu hv
  have within := (List.getElem?_eq_some_iff.mp hv).1
  simp only [List.length_append,List.length_singleton] at within
  rw [List.getElem?_append_left (by simp; omega)] at hu
  by_cases earlier : i+1 < (xs ++ [a]).length
  · rw [List.getElem?_append_left earlier] at hv
    exact h i u v hu hv
  · have eq : i = xs.length := by simp at earlier; omega
    subst i
    rw [List.getElem?_append_right (by omega)] at hu
    rw [List.getElem?_append_right (by simp)] at hv
    simp at hu hv
    subst u
    subst v
    exact join

theorem Trace.visits {n b} {x y : IntegralHiveFlow n b} {past a prior} (h : Trace x y past a prior) :
    Along (fun u v => ∃ t, u.turn t = v ∧ Visit x y u t) (past ++ [a]) := by
  induction h with
  | start entrance supported =>
    intro i u v hu hv
    have within := (List.getElem?_eq_some_iff.mp hv).1
    simp at within
  | @single past a prior t h _ chosen ih =>
    exact ih.extend ⟨t,rfl,.single h chosen⟩
  | @swerve past a prior h _ chosen ih =>
    have first := ih.extend (b := a.turn .cw) ⟨.cw,rfl,.first h chosen⟩
    have complete := first.extend (b := a.swerve) ⟨.ccw,rfl,.second h chosen⟩
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using complete

theorem Trace.visit_at {n b} {x y : IntegralHiveFlow n b} {past a prior}
    (h : Trace x y past a prior) (i : Nat) (hi : i < past.length) :
    ∃ t, ((past ++ [a])[i]'(by simp; omega)).turn t = (past ++ [a])[i+1]'(by simp; omega) ∧
      Visit x y ((past ++ [a])[i]'(by simp; omega)) t :=
  h.visits i _ _
    (by rw [List.getElem?_eq_getElem (by simp; omega)])
    (by rw [List.getElem?_eq_getElem (by simp; omega)])

theorem Trace.pairs {n b} {x y : IntegralHiveFlow n b} {past a prior} (h : Trace x y past a prior) :
    Along (GoodPair x.current (difference x.current y.current)) (past ++ [a]) := by
  intro i u v hu hv
  obtain ⟨t,rfl,visit⟩ := h.visits i u v hu hv
  exact ⟨t,rfl,visit.good⟩

theorem Trace.pair_at {n b} {x y : IntegralHiveFlow n b} {past a prior}
    (h : Trace x y past a prior) (i : Nat) (hi : i+1 < past.length) :
    GoodPair x.current (difference x.current y.current) past[i] past[i+1] :=
  h.pairs i _ _
    (by rw [List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)])
    (by rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi])

private theorem first_nat_hit {P : Nat → Prop} (j : Nat) (h : P j) :
    ∃ k, P k ∧ ∀ i, i < k → ¬ P i := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases earlier : ∃ i, i < j ∧ P i
    · obtain ⟨i,lt,hit⟩ := earlier
      exact ih i lt hit
    · exact ⟨j,h,fun i lt hit => earlier ⟨i,lt,hit⟩⟩


theorem Crossing.directions {a b : Crossing} (same : a.edge = b.edge) : a = b ∨ a.reverse = b := by
  obtain ⟨e,s⟩ := a
  obtain ⟨f,t⟩ := b
  change e = f at same
  subst f
  cases s <;> cases t <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem third_port_exits (a : Crossing) (t : Turn) :
    let c := (a.turn t.other).reverse
    c.turn t = a.reverse ∧ c.turn t.other = a.turn t := by
  obtain ⟨⟨⟨i,j⟩,axis⟩,s⟩ := a
  cases t <;> cases s <;> cases axis <;> simp [Crossing.reverse,Crossing.turn,Crossing.target,Turn.other,Turn.outAxis,
      exit,oppositeSide,HiveFlowTransport.Side.face,plusFace,minusFace,
      eastSide,northSide,diagonal,Int.sub_add_cancel,Int.add_sub_cancel]

private theorem impossible_swerve_splice {n b} {x y : IntegralHiveFlow n b} {a}
    (old : Visit x y a .cw) (ret : Visit x y (a.turn .ccw).reverse .cw) : False := by
  let d := difference x.current y.current
  let c := (a.turn .ccw).reverse
  have third := (third_port_exits a .cw).1
  change c.turn .cw = a.reverse at third
  have cross := (third_port_exits a .cw).2
  change c.turn .ccw = a.turn .cw at cross
  have input := old.good.2.2 rfl
  have returnInput := ret.good.2.2 rfl
  have oppositeSign : ¬ (c.turn .cw).Supported d := by
    rw [third]
    change ¬ 0 < a.reverse.flux d
    rw [Crossing.reverse_flux]
    change 0 < a.flux d at input
    omega
  obtain ⟨flat,output,nonflat⟩ := ret.unsupported_output oppositeSign
  change Flat x.current (c.turn .cw).edge at flat
  rw [third] at flat
  change Flat x.current a.edge at flat
  rw [cross] at output
  have earlier := old.prior_counterclockwise flat output
  change ¬ Flat x.current (acuteDiagonal (c.turn .cw)) at nonflat
  rw [third] at nonflat
  have prevNonflat : ¬ Flat x.current (a.back .ccw).edge := nonflat
  have around := incoming_counterclockwise_flux d a flat.1
  have atA := turn_flux_balance d a (Crossing.board_iff.mp flat.1).2
  have prevBoard : BoardFace n (a.back .ccw).target := by
    have link := turn_source (a.back .ccw) .ccw
    rw [back_turn] at link
    exact link ▸ (Crossing.board_iff.mp flat.1).1
  have atP := turn_flux_balance d (a.back .ccw) prevBoard
  rw [back_turn] at atP
  have slack : 0 ≤ flowSlack d.value a.edge := difference_nonnegative_at_flat x y flat
  have sign : 0 < c.flux d := returnInput
  change 0 < (a.turn .ccw).reverse.flux d at sign
  rw [Crossing.reverse_flux] at sign
  have supported : ((a.back .ccw).turn .cw).Supported d := by
    change 0 < ((a.back .ccw).turn .cw).flux d
    omega
  have hand := earlier.clockwise_priority prevNonflat supported
  contradiction

/-- A cyclic turn is an original visit, or the new fully supported
clockwise turn between two nonflat diagonals. -/
def SplicedTurn {n b} (x y : IntegralHiveFlow n b) (a : Crossing) (t : Turn) : Prop :=
  Visit x y a t ∨
    (t = .cw ∧ a.Supported (difference x.current y.current) ∧
      (a.turn t).Supported (difference x.current y.current) ∧
      ¬ Flat x.current a.edge ∧ ¬ Flat x.current (a.turn t).edge)

theorem SplicedTurn.conditions {n b} {x y : IntegralHiveFlow n b} {a t} (h : SplicedTurn x y a t) :
    TurnSafe x.current a t ∧
      (t = .ccw → (a.turn t).Supported (difference x.current y.current)) ∧
      (t = .cw → a.Supported (difference x.current y.current)) := by
  rcases h with visited | ⟨rfl,aGood,_,_,_⟩
  · exact visited.good
  · exact ⟨by simp [TurnSafe],by simp,fun _ => aGood⟩

theorem SplicedTurn.no_flat_clockwise_pair {n b} {x y : IntegralHiveFlow n b} {a}
    (h : SplicedTurn x y a .cw) (k : SplicedTurn x y (a.turn .cw) .cw) :
    ¬ Flat x.current (a.turn .cw).edge := by
  rcases h with h | ⟨_,_,_,_,guard⟩
  · rcases k with k | ⟨_,_,_,guard,_⟩
    · exact h.no_flat_clockwise_pair k
    · exact guard
  · exact guard

/-- The only new turn at the splice satisfies Claim 8.6's two support
checks and has nonflat diagonals before and after the turn. -/
theorem splice_at_repeat {n b} {x y : IntegralHiveFlow n b} {a c : Crossing} {oldHand retHand}
    (old : Visit x y a oldHand) (ret : Visit x y c retHand)
    (same : c.target = a.target) (notBack : c.edge ≠ (a.turn oldHand).edge) :
    ∃ t, c.turn t = a.turn oldHand ∧ SplicedTurn x y c t := by
  by_cases eq : c = a
  · subst c
    exact ⟨oldHand,rfl,Or.inl old⟩
  have diff : c.edge ≠ a.edge := by
    intro edges
    rcases Crossing.directions edges with identity | reverse
    · exact eq identity
    · have h := same
      rw [← reverse,Crossing.reverse_target] at h
      exact c.source_ne_target h.symm
  have path : a.target = c.reverse.source := by rw [Crossing.reverse_source,same]
  obtain ⟨hand,port⟩ := turn_complete path (Ne.symm diff)
  have handOther : hand = oldHand.other := by
    rcases preferred_other hand oldHand with sameHand | other
    · rw [sameHand] at port
      have edges := congrArg (fun u : Crossing => u.edge) port.symm
      exact (notBack edges).elim
    · exact other
  subst hand
  have cEq : c = (a.turn oldHand.other).reverse := by rw [port,Crossing.reverse_reverse]
  subst c
  have geometry := third_port_exits a oldHand
  have exits := geometry.2
  rcases preferred_other retHand oldHand with sameHand | handOpp
  · subst retHand
    cases oldHand with
    | cw => exact (impossible_swerve_splice old ret).elim
    | ccw =>
      let d := difference x.current y.current
      let c := (a.turn .cw).reverse
      have retLeaves := ret.good.2.1 rfl
      have reverseExit := geometry.1
      change c.turn .ccw = a.reverse at reverseExit
      change (c.turn .ccw).Supported d at retLeaves
      rw [reverseExit] at retLeaves
      have minusA : 0 < a.reverse.flux d := retLeaves
      rw [Crossing.reverse_flux] at minusA
      have aBad : ¬ a.Supported d := by change ¬ 0 < a.flux d; omega
      obtain ⟨flat,aGuard⟩ := old.unsupported_input aBad
      have bGood := old.good.2.1 rfl
      have bal := turn_flux_balance d a (Crossing.board_iff.mp flat.1).2
      have cGood : c.Supported d := by
        change 0 < (a.turn .cw).reverse.flux d
        rw [Crossing.reverse_flux]
        change 0 < (a.turn .ccw).flux d at bGood
        omega
      have bGuard := ret.good.1 rfl
      change c.turn .cw = a.turn .ccw at exits
      change ¬ Flat x.current (c.turn .cw).edge at bGuard
      exact ⟨.cw,exits,Or.inr ⟨rfl,cGood,(show (c.turn .cw).Supported d from by rw [exits]; exact bGood),aGuard,bGuard⟩⟩
  · subst retHand
    exact ⟨_,exits,Or.inl ret⟩

/-- Cut at the first return to a previously visited black triangle.
The start crossing is incoming at the older occurrence and is discarded.
The stop crossing is incoming at the repeated occurrence and is retained. -/
structure FirstRepeat (past : List Crossing) where
  start : Nat
  stop : Nat
  stop_on_path : stop < past.length
  proper : start < stop
  returns : (past[start]'(by omega)).target = past[stop].target
  earlier_distinct : ∀ (i j : Nat) (hi : i < stop) (hj : j < stop), i < j →
    (past[i]'(by omega)).target ≠ (past[j]'(by omega)).target

theorem first_repeat_exists {past : List Crossing} (repeats : ¬ (past.map Crossing.target).Nodup) :
    Nonempty (FirstRepeat past) := by
  let hit (j : Nat) := ∃ (hj : j < past.length) (i : Nat) (hi : i < j),
    (past[i]'(by omega)).target = past[j].target
  have existsHit : ∃ j, hit j := by
    apply Classical.byContradiction
    intro no
    apply repeats
    rw [List.Nodup,List.pairwise_iff_getElem]
    intro i j hi hj lt eq
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at eq
    exact no ⟨j,hj,i,lt,eq⟩
  obtain ⟨j,hj⟩ := existsHit
  obtain ⟨k,⟨hk,i,lt,same⟩,first⟩ := first_nat_hit j hj
  refine ⟨⟨i,k,hk,lt,same,?_⟩⟩
  intro u v hu hv order equal
  exact first v hv ⟨by omega,u,order,equal⟩


theorem GoodPair.connect {n} {x d : ClosedFlow n} {a b : Crossing} (h : GoodPair x d a b) :
    a.target = b.source ∧ a.edge ≠ b.edge := by
  obtain ⟨t,rfl,_,_,_⟩ := h
  exact ⟨(turn_source a t).symm,Ne.symm (turn_ne_edge a t)⟩

private theorem next_val {k} (i : Fin k) :
    (cyclicNext i).val = (if i.val+1 < k then i.val+1 else 0) := by
  unfold cyclicNext
  split <;> rfl

private theorem next_ne {k} (large : 2 ≤ k) (i : Fin k) : cyclicNext i ≠ i := by
  intro hit
  have eq := congrArg Fin.val hit
  have bound := i.isLt
  rw [next_val] at eq
  split at eq <;> omega

private theorem next_twice_ne {k} (large : 3 ≤ k) (i : Fin k) : cyclicNext (cyclicNext i) ≠ i := by
  intro hit
  have eq := congrArg Fin.val hit
  have bound := i.isLt
  rw [next_val,next_val] at eq
  split at eq <;> split at eq <;> omega

theorem Crossing.edge_eq_of_opposite {a b : Crossing}
    (s : a.source = b.target) (t : a.target = b.source) : a.edge = b.edge := by
  have e := b.ends
  rw [← s,← t] at e
  exact (dual_edge_unique _ _ (same_edge_trans (swap_endpoints a.ends) (same_edge_inverse e))).symm

/-- A black-simple directed cycle of at least three crossings. The white
midpoints are then simple as well, because a reversal would give a
cycle of length two. -/
structure ClosedCrossings (n : Nat) where
  count : Nat
  large : 3 ≤ count
  cross : Fin count → Crossing
  simple : ∀ {i j}, (cross i).source = (cross j).source → i = j
  joined : ∀ i, (cross i).target = (cross (cyclicNext i)).source
  board : ∀ i, (cross i).OnBoard n

theorem ClosedCrossings.white_simple {n} (w : ClosedCrossings n) {i j : Fin w.count}
    (same : (w.cross i).edge = (w.cross j).edge) : i = j := by
  rcases Crossing.directions same with eq | rev
  · exact w.simple (congrArg Crossing.source eq)
  · have a : cyclicNext i = j := w.simple ((w.joined i).symm.trans (by
      rw [← rev,Crossing.reverse_source]))
    have b : cyclicNext j = i := w.simple ((w.joined j).symm.trans (by
      rw [← rev,Crossing.reverse_target]))
    exact (next_twice_ne w.large i (a ▸ b)).elim

def ClosedCrossings.ordinary {n} (w : ClosedCrossings n) : OrdinaryCycle :=
  ⟨w.count,by have nonzero := w.large; omega, fun i => (w.cross i).source,
    fun i => (w.cross i).edge,w.simple,w.white_simple,fun i => by
      change SameEdge (plusFace (w.cross i).edge) (minusFace (w.cross i).edge)
        (w.cross i).source (w.cross (cyclicNext i)).source
      rw [← w.joined i]
      exact (w.cross i).ends⟩

theorem ClosedCrossings.in_hive {n} (w : ClosedCrossings n) : InHive n w.ordinary.suppress :=
  fun i => (Crossing.board_iff.mp (w.board i)).1

def FirstRepeat.cross {past} (c : FirstRepeat past) (i : Fin (c.stop-c.start)) : Crossing :=
  past[c.start+i.val+1]'(by have inside := i.isLt; have proper := c.proper; have stop := c.stop_on_path; omega)

private theorem FirstRepeat.source {n b} {x y : IntegralHiveFlow n b} {past z prior}
    (trace : Trace x y past z prior) (c : FirstRepeat past) (i : Fin (c.stop-c.start)) :
    (c.cross i).source = (past[c.start+i.val]'(by
      have inside := i.isLt; have stop := c.stop_on_path; omega)).target := by
  have bound : c.start+i.val+1 < past.length := by have hi := i.isLt; have stop := c.stop_on_path; omega
  exact (trace.pair_at (c.start+i.val) bound).connect.1.symm

private theorem FirstRepeat.joined {n b} {x y : IntegralHiveFlow n b} {past z prior}
    (trace : Trace x y past z prior) (c : FirstRepeat past) (i : Fin (c.stop-c.start)) :
    (c.cross i).target = (c.cross (cyclicNext i)).source := by
  rw [c.source trace]
  unfold FirstRepeat.cross
  have hi := i.isLt
  have lt := c.proper
  have stop := c.stop_on_path
  by_cases more : i.val+1 < c.stop-c.start
  · congr 2
    rw [next_val,if_pos more,Nat.add_assoc]
  · have last : c.start+i.val+1 = c.stop := by omega
    have wrap : c.start + (cyclicNext i).val = c.start := by simp [next_val,more]
    simpa only [last,wrap] using c.returns.symm

private theorem FirstRepeat.large {n b} {x y : IntegralHiveFlow n b} {past z prior}
    (trace : Trace x y past z prior) (c : FirstRepeat past) : 3 ≤ c.stop-c.start := by
  have lt := c.proper
  have stop := c.stop_on_path
  apply Classical.byContradiction
  intro small
  have pos : 0 < c.stop-c.start := by omega
  let i : Fin (c.stop-c.start) := ⟨0,pos⟩
  have joined := c.joined trace i
  by_cases one : c.stop-c.start = 1
  · have nextI : cyclicNext i = i := by apply Fin.ext; simp [next_val,i,one]
    rw [nextI] at joined
    exact (c.cross i).source_ne_target joined.symm
  · have two : c.stop-c.start = 2 := by omega
    let j : Fin (c.stop-c.start) := ⟨1,by omega⟩
    have nextI : cyclicNext i = j := by apply Fin.ext; simp [next_val,i,j,two]
    have nextJ : cyclicNext j = i := by apply Fin.ext; simp [next_val,i,j,two]
    have other := c.joined trace j
    rw [nextI] at joined
    rw [nextJ] at other
    have same := Crossing.edge_eq_of_opposite other.symm joined
    have proper := (trace.pair_at (c.start+1) (by omega)).connect.2
    exact proper same

/-- The selected window constructs the ordinary cycle of Algorithm 3,
using its original crossings without changing their directions. -/
def FirstRepeat.closed {n b} {x y : IntegralHiveFlow n b} {past z prior}
    (trace : Trace x y past z prior) (c : FirstRepeat past) : ClosedCrossings n where
  count := c.stop-c.start
  large := c.large trace
  cross := c.cross
  simple := by
    intro i j eq
    rw [c.source trace,c.source trace] at eq
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    by_cases ij : i.val < j.val
    · exact (c.earlier_distinct _ _ (by omega) (by omega) (by omega) eq).elim
    · by_cases ji : j.val < i.val
      · exact (c.earlier_distinct _ _ (by omega) (by omega) (by omega) eq.symm).elim
      · omega
  joined := c.joined trace
  board := by
    intro i
    apply trace.on_board
    apply List.mem_append_left
    exact List.getElem_mem _

theorem algorithm3_cuts_cycle {n b} {x y : IntegralHiveFlow n b}
    (crosses : ¬ StaysInFlatspaces x y) :
    ∃ (past : List Crossing) (a : Crossing) (prior : Option Turn) (trace : Trace x y past a prior)
      (cut : FirstRepeat past), InHive n (cut.closed trace).ordinary.suppress := by
  obtain ⟨past,a,prior,trace,repeats⟩ := algorithm3_reaches_repeat crosses
  obtain ⟨cut⟩ := first_repeat_exists repeats
  exact ⟨past,a,prior,trace,cut,(cut.closed trace).in_hive⟩


theorem Trace.past_visit {n b} {x y : IntegralHiveFlow n b} {past a prior}
    (h : Trace x y past a prior) (i : Nat) (hi : i+1 < past.length) :
    ∃ t, past[i].turn t = past[i+1] ∧ Visit x y past[i] t := by
  obtain ⟨t,edge,visit⟩ := h.visit_at i (by omega)
  rw [List.getElem_append_left (by omega),List.getElem_append_left hi] at edge
  rw [List.getElem_append_left (by omega)] at visit
  exact ⟨t,edge,visit⟩

/-- Every turn of the cut cycle is a recorded visit or the checked
splice. In particular this covers a repeat at either half of a swerve. -/
theorem FirstRepeat.spliced {n b} {x y : IntegralHiveFlow n b} {past z prior}
    (trace : Trace x y past z prior) (cut : FirstRepeat past) :
    ∀ i : Fin (cut.stop-cut.start), ∃ t,
      (cut.cross i).turn t = cut.cross (cyclicNext i) ∧ SplicedTurn x y (cut.cross i) t := by
  intro i
  have large := cut.large trace
  have bound := i.isLt
  have stop := cut.stop_on_path
  by_cases more : i.val+1 < cut.stop-cut.start
  · have step : cut.start+i.val+1+1 < past.length := by omega
    obtain ⟨t,edge,visit⟩ := trace.past_visit (cut.start+i.val+1) step
    refine ⟨t,?_,Or.inl visit⟩
    have index : cut.start + (cyclicNext i).val + 1 = cut.start+i.val+1+1 := by
      simp only [next_val,if_pos more]
      omega
    simpa only [FirstRepeat.cross,index] using edge
  · have last : cut.start+i.val+1 = cut.stop := by omega
    have wrap : cut.start + (cyclicNext i).val + 1 = cut.start+1 := by simp [next_val,more]
    obtain ⟨t,firstEdge,firstVisit⟩ := trace.past_visit cut.start (by omega)
    obtain ⟨u,_,returnVisit⟩ := trace.visit_at cut.stop stop
    rw [List.getElem_append_left stop] at returnVisit
    have differentEdges : past[cut.stop].edge ≠ ((past[cut.start]'(by omega)).turn t).edge := by
      intro shared
      rw [firstEdge] at shared
      have crosses : (cut.cross i).edge = (cut.cross (cyclicNext i)).edge := by
        simpa only [FirstRepeat.cross,last,wrap] using shared
      have index := (cut.closed trace).white_simple crosses
      exact next_ne (by omega) i index.symm
    obtain ⟨hand,link,visit⟩ := splice_at_repeat firstVisit returnVisit cut.returns.symm differentEdges
    rw [firstEdge] at link
    exact ⟨hand,by simpa only [FirstRepeat.cross,last,wrap] using link,
      by simpa only [FirstRepeat.cross,last] using visit⟩


theorem turn_injective (a : Crossing) {t u : Turn} (e : a.turn t = a.turn u) : t = u := by
  have same := congrArg (fun c : Crossing => c.edge.axis) e
  simp only [Crossing.turn,exit_axis] at same
  cases h : a.edge.axis <;> cases t <;> cases u <;> simp [h,Turn.outAxis] at same ⊢

theorem ClosedCrossings.starts_iff {n} (w : ClosedCrossings n) (i : Fin w.count) (f : Face) :
    w.ordinary.startsAt (w.cross i).edge f ↔ (w.cross i).source = f := by
  constructor
  · rintro ⟨j,edge,source⟩
    exact (w.white_simple edge) ▸ source
  · exact fun source => ⟨i,rfl,source⟩

theorem ClosedCrossings.signed_at {n} (w : ClosedCrossings n) (i : Fin w.count) :
    w.ordinary.signed (w.cross i).edge = (if (w.cross i).into = .plus then 1 else -1) := by
  unfold OrdinaryCycle.signed
  simp only [w.starts_iff]
  cases h : (w.cross i).into <;>
    simp [Crossing.source,h,oppositeSide,HiveFlowTransport.Side.face,
      different_faces,Ne.symm (different_faces (w.cross i).edge)]

theorem ClosedCrossings.support_iff {n} (w : ClosedCrossings n) (d : ClosedFlow n) (i : Fin w.count) :
    CrossingSupported d w.ordinary i ↔ (w.cross i).Supported d := by
  change Agrees (d.value (w.cross i).edge) (w.ordinary.signed (w.cross i).edge) ↔
    (w.cross i).Supported d
  rw [w.signed_at i]
  cases h : (w.cross i).into <;> simp [h,Agrees,Crossing.Supported,Crossing.flux,enteringFlux] <;> omega

private theorem signed_bounds (O : OrdinaryCycle) (e : Segment) : -1 ≤ O.signed e ∧ O.signed e ≤ 1 := by
  unfold OrdinaryCycle.signed
  split <;> split <;> omega

theorem ClosedCrossings.unit_flux {n} (w : ClosedCrossings n) (a : Crossing) :
    -1 ≤ a.flux (cycleFlow n w.ordinary) ∧ a.flux (cycleFlow n w.ordinary) ≤ 1 := by
  let f := cycleFlow n w.ordinary
  have bound : -1 ≤ f.value a.edge ∧ f.value a.edge ≤ 1 := by
    by_cases side : BoardSide n a.edge
    · exact (cycleFlow_value w.ordinary side).symm ▸ signed_bounds w.ordinary a.edge
    · rw [f.offBoard _ side]
      omega
  change -1 ≤ enteringFlux f a.into a.edge ∧ enteringFlux f a.into a.edge ≤ 1
  cases a.into <;> simp [enteringFlux] <;> omega

theorem ClosedCrossings.used_of_positive {n} (w : ClosedCrossings n) (a : Crossing)
    (pos : a.Supported (cycleFlow n w.ordinary)) : ∃ i, w.cross i = a := by
  let f := cycleFlow n w.ordinary
  have on := a.support_on_board (cycleFlow_zeroRim w.ordinary w.in_hive) pos
  have values : f.value a.edge = w.ordinary.signed a.edge := cycleFlow_value w.ordinary ⟨on.1,on.2.1⟩
  have starts : w.ordinary.startsAt a.edge a.source := by
    change 0 < enteringFlux f a.into a.edge at pos
    cases hs : a.into with
    | plus =>
      simp only [hs,enteringFlux,values] at pos
      change w.ordinary.startsAt a.edge ((oppositeSide a.into).face a.edge)
      rw [hs]
      change w.ordinary.startsAt a.edge (minusFace a.edge)
      apply Classical.byContradiction
      intro absent
      unfold OrdinaryCycle.signed at pos
      rw [if_neg absent] at pos
      split at pos <;> omega
    | minus =>
      simp only [hs,enteringFlux,values] at pos
      change w.ordinary.startsAt a.edge ((oppositeSide a.into).face a.edge)
      rw [hs]
      change w.ordinary.startsAt a.edge (plusFace a.edge)
      apply Classical.byContradiction
      intro absent
      unfold OrdinaryCycle.signed at pos
      rw [if_neg absent] at pos
      split at pos <;> omega
  obtain ⟨i,edge,src⟩ := starts
  rcases Crossing.directions edge with eq | rev
  · exact ⟨i,eq⟩
  · change (w.cross i).source = a.source at src
    rw [← rev,Crossing.reverse_source] at src
    exact ((w.cross i).source_ne_target src).elim

theorem ClosedCrossings.slack_agrees {n} (w : ClosedCrossings n) {e : Segment}
    (dom : DomainRhombus (Inside n) e) :
    flowSlack (cycleFlow n w.ordinary).value e = flowSlack w.ordinary.signed e := by
  obtain ⟨left,right⟩ := slackSides_on_board dom
  rw [slack_eq_terms,slack_eq_terms,cycleFlow_value _ left,cycleFlow_value _ right]

/-- Every cyclic turn comes from the trace or the verified splice. -/
def SpliceRules {n b} (x y : IntegralHiveFlow n b) (w : ClosedCrossings n) : Prop :=
  ∀ i : Fin w.count, ∃ t, (w.cross i).turn t = w.cross (cyclicNext i) ∧ SplicedTurn x y (w.cross i) t

theorem SpliceRules.turn_of_positive {n b} {x y : IntegralHiveFlow n b} {w : ClosedCrossings n}
    (rules : SpliceRules x y w) {a : Crossing} {t : Turn}
    (enter : a.Supported (cycleFlow n w.ordinary))
    (leave : (a.turn t).Supported (cycleFlow n w.ordinary)) : SplicedTurn x y a t := by
  obtain ⟨i,entry⟩ := w.used_of_positive _ enter
  obtain ⟨j,exit⟩ := w.used_of_positive _ leave
  have meet : (w.cross i).target = (w.cross j).source := by rw [entry,exit,turn_source]
  have next : cyclicNext i = j := w.simple ((w.joined i).symm.trans meet)
  obtain ⟨hand,move,legal⟩ := rules i
  rw [next,entry,exit] at move
  have eq := turn_injective a move
  simpa only [entry,eq] using legal

theorem rhombus_slack_exits {n} (d : ClosedFlow n) (a : Crossing) (dom : a.OnBoard n) :
    flowSlack d.value a.edge = -((a.turn .cw).flux d + (a.reverse.turn .cw).flux d) := by
  have slack := slack_eq_outgoing_terms d dom
  obtain ⟨⟨⟨i,j⟩,axis⟩,side⟩ := a
  cases side <;> cases axis <;>
    simp [outgoingSlackSides,slackSides,Crossing.flux,Crossing.reverse,Crossing.turn,Crossing.target,Turn.other,Turn.outAxis,
      exit,oppositeSide,HiveFlowTransport.Side.face,plusFace,minusFace,
      eastSide,northSide,diagonal,Int.sub_add_cancel,Int.add_sub_cancel,enteringFlux] at slack ⊢ <;> omega

/-- The non-slack outer port of a side of the rhombus, directed inwards. -/
def Crossing.otherIn (a : Crossing) : Crossing := (a.turn .ccw).reverse

theorem otherIn_counterclockwise (a : Crossing) :
    a.otherIn.turn .ccw = a.turn .cw := (third_port_exits a .cw).2

theorem otherIn_acute (a : Crossing) : acuteDiagonal a.otherIn = a.edge := by
  have e := congrArg (fun c : Crossing => c.edge) (third_port_exits a .cw).1
  exact e

theorem opposite_otherIn_clockwise (a : Crossing) :
    a.reverse.otherIn.turn .cw = a := back_turn a .cw

theorem Crossing.otherIn_balance {n} (d : ClosedFlow n) (a : Crossing) (onBoard : a.OnBoard n) :
    (a.turn .cw).flux d = a.flux d + a.otherIn.flux d := by
  have bal := turn_flux_balance d a (Crossing.board_iff.mp onBoard).2
  rw [Crossing.otherIn,Crossing.reverse_flux]
  omega


private theorem SpliceRules.no_negative_rhombus {n b} {x y : IntegralHiveFlow n b} {w : ClosedCrossings n}
    (rules : SpliceRules x y w) {a : Crossing} (flat : Flat x.current a.edge)
    (outPositive : 0 < (a.turn .cw).flux (cycleFlow n w.ordinary))
    (totalPositive : 0 < (a.turn .cw).flux (cycleFlow n w.ordinary) +
      (a.reverse.turn .cw).flux (cycleFlow n w.ordinary)) : False := by
  let f := cycleFlow n w.ordinary
  by_cases acute : 0 < a.otherIn.flux f
  · have leave : (a.otherIn.turn .ccw).Supported f := by
      rw [otherIn_counterclockwise]
      exact outPositive
    have visit := rules.turn_of_positive (t := .ccw) acute leave
    exact visit.conditions.1 rfl (by rw [otherIn_acute]; exact flat)
  · have forward := a.otherIn_balance f flat.1
    have backwards := a.reverse.otherIn_balance f flat.1
    rw [Crossing.reverse_flux] at backwards
    have diag := w.unit_flux a
    have out := w.unit_flux (a.turn .cw)
    have other := w.unit_flux a.reverse.otherIn
    have through : a.Supported f := by
      change 0 < a.flux f
      change 0 < (a.turn .cw).flux f at outPositive
      omega
    have otherIn : a.reverse.otherIn.Supported f := by
      change 0 < a.reverse.otherIn.flux f
      change 0 < (a.turn .cw).flux f + (a.reverse.turn .cw).flux f at totalPositive
      omega
    have pass : (a.reverse.otherIn.turn .cw).Supported f := by
      rwa [opposite_otherIn_clockwise]
    have first := rules.turn_of_positive (t := .cw) otherIn pass
    have second := rules.turn_of_positive (t := .cw) through outPositive
    exact first.no_flat_clockwise_pair (by rwa [opposite_otherIn_clockwise])
      (by rw [opposite_otherIn_clockwise]; exact flat)

/-- The cyclic local turn tests imply nonnegative slack on every flat
rhombus. A loss would force either a negative acute turn or two
clockwise turns across the diagonal. -/
theorem claim86_preserving {n b} {x y : IntegralHiveFlow n b} {w : ClosedCrossings n}
    (rules : SpliceRules x y w) : SlackPreserving x.current w.ordinary := by
  intro e dom zero
  let a : Crossing := ⟨e,.plus⟩
  let f := cycleFlow n w.ordinary
  have flat : Flat x.current a.edge := ⟨dom,zero⟩
  have expression := (w.slack_agrees dom).symm.trans (rhombus_slack_exits f a dom)
  apply Classical.byContradiction
  intro loss
  have total : 0 < (a.turn .cw).flux f + (a.reverse.turn .cw).flux f := by omega
  by_cases forward : 0 < (a.turn .cw).flux f
  · exact rules.no_negative_rhombus (a := a) flat forward total
  · have back : 0 < (a.reverse.turn .cw).flux f := by omega
    exact rules.no_negative_rhombus (a := a.reverse) flat back (by
      simp only [Crossing.reverse_reverse]
      dsimp only [f] at total ⊢
      omega)

private theorem outgoing_ports (e : Segment) :
    let a : Crossing := ⟨e,.plus⟩
    SameEdge (a.turn .cw).edge (a.reverse.turn .cw).edge
      (outgoingSlackSides e).1 (outgoingSlackSides e).2 := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  cases axis <;> simp [SameEdge,outgoingSlackSides,slackSides,Crossing.reverse,Crossing.turn,
    Crossing.target,Turn.outAxis,exit,oppositeSide,HiveFlowTransport.Side.face,
    plusFace,minusFace,eastSide,northSide,diagonal,Int.sub_add_cancel,Int.add_sub_cancel]

private theorem ClosedCrossings.agrees_of_positive {n} (w : ClosedCrossings n) (d : ClosedFlow n) {a : Crossing}
    (cycle : a.Supported (cycleFlow n w.ordinary)) (difference : a.Supported d) :
    Agrees (d.value a.edge) (w.ordinary.signed a.edge) := by
  obtain ⟨i,rfl⟩ := w.used_of_positive a cycle
  exact (w.support_iff d i).mpr difference

/-- At a double slack loss both acute exits are used. Their turns are
counterclockwise and hence their outgoing crossings are supported. -/
theorem algorithm3_double_loss_support {n b} {x y : IntegralHiveFlow n b} {w : ClosedCrossings n}
    (rules : SpliceRules x y w) (e : Segment) (dom : DomainRhombus (Inside n) e)
    (loss : flowSlack w.ordinary.signed e = -2) :
    Agrees ((difference x.current y.current).value (outgoingSlackSides e).1)
        (w.ordinary.signed (outgoingSlackSides e).1) ∧
      Agrees ((difference x.current y.current).value (outgoingSlackSides e).2)
        (w.ordinary.signed (outgoingSlackSides e).2) := by
  let a : Crossing := ⟨e,.plus⟩
  let f := cycleFlow n w.ordinary
  have expression := (w.slack_agrees dom).symm.trans (rhombus_slack_exits f a dom)
  have out : -1 ≤ (a.turn .cw).flux f ∧ (a.turn .cw).flux f ≤ 1 := w.unit_flux (a.turn .cw)
  have outBack : -1 ≤ (a.reverse.turn .cw).flux f ∧ (a.reverse.turn .cw).flux f ≤ 1 :=
    w.unit_flux (a.reverse.turn .cw)
  rw [loss] at expression
  have outOne : (a.turn .cw).flux f = 1 := by omega
  have outBackOne : (a.reverse.turn .cw).flux f = 1 := by omega
  have balance := a.otherIn_balance f dom
  have balanceBack := a.reverse.otherIn_balance f dom
  rw [Crossing.reverse_flux] at balanceBack
  have range : -1 ≤ a.otherIn.flux f ∧ a.otherIn.flux f ≤ 1 := w.unit_flux a.otherIn
  have rangeBack : -1 ≤ a.reverse.otherIn.flux f ∧ a.reverse.otherIn.flux f ≤ 1 :=
    w.unit_flux a.reverse.otherIn
  have inPos : a.otherIn.Supported f := by
    change 0 < a.otherIn.flux f
    omega
  have inBackPos : a.reverse.otherIn.Supported f := by
    change 0 < a.reverse.otherIn.flux f
    omega
  have outPos : (a.turn .cw).Supported f := by change 0 < (a.turn .cw).flux f; omega
  have outBackPos : (a.reverse.turn .cw).Supported f := by
    change 0 < (a.reverse.turn .cw).flux f
    omega
  have first := rules.turn_of_positive (t := .ccw) inPos (by rwa [otherIn_counterclockwise])
  have second := rules.turn_of_positive (t := .ccw) inBackPos (by rwa [otherIn_counterclockwise])
  have goodFirst := first.conditions.2.1 rfl
  have goodSecond := second.conditions.2.1 rfl
  rw [otherIn_counterclockwise] at goodFirst goodSecond
  have agreesFirst := w.agrees_of_positive _ outPos goodFirst
  have agreesSecond := w.agrees_of_positive _ outBackPos goodSecond
  rcases outgoing_ports e with ⟨left,right⟩ | ⟨left,right⟩
  · exact ⟨left ▸ agreesFirst,right ▸ agreesSecond⟩
  · exact ⟨left ▸ agreesSecond,right ▸ agreesFirst⟩


theorem algorithm3_isolated_gaps {n b} {x y : IntegralHiveFlow n b} {w : ClosedCrossings n}
    (rules : SpliceRules x y w) :
    ∀ i, ¬ CrossingSupported (difference x.current y.current) w.ordinary i →
      CrossingSupported (difference x.current y.current) w.ordinary (cyclicNext i) := by
  intro i bad
  let d := difference x.current y.current
  obtain ⟨t,move,legal⟩ := rules i
  have sign := legal.conditions
  cases t with
  | cw => exact (bad ((w.support_iff d i).mpr (sign.2.2 rfl))).elim
  | ccw =>
    have output := sign.2.1 rfl
    rw [move] at output
    exact (w.support_iff d _).mpr output

/-- Two-turn swerves travel in a fixed lattice direction. This integer
coordinate increases by one under each swerve, including all rotations
and both possible orientations of the crossing. -/
def Crossing.swerveCoordinate (a : Crossing) : Int :=
  let v := if a.edge.axis = .diag then a.edge.base.2 else a.edge.base.1
  if a.into = .plus then -v else v

theorem swerve_increases (a : Crossing) : a.swerve.swerveCoordinate = a.swerveCoordinate + 1 := by
  obtain ⟨⟨⟨i,j⟩,axis⟩,s⟩ := a
  cases s <;> cases axis <;> simp [Crossing.swerveCoordinate,Crossing.swerve,Crossing.reverse,Crossing.turn,Crossing.target,Turn.other,Turn.outAxis,
      exit,oppositeSide,HiveFlowTransport.Side.face,plusFace,minusFace,
      eastSide,northSide,diagonal,Int.sub_add_cancel,Int.add_sub_cancel] <;> omega

private theorem max_on_list {α : Type} (value : α → Int) (xs : List α) (nonempty : xs ≠ []) :
    ∃ a ∈ xs, ∀ b ∈ xs, value b ≤ value a := by
  induction xs with
  | nil => exact (nonempty rfl).elim
  | cons a xs ih =>
    by_cases h : xs = []
    · subst xs
      exact ⟨a,by simp,fun b hb => (List.mem_singleton.mp hb) ▸ Int.le_refl _⟩
    · obtain ⟨m,hm,dominates⟩ := ih h
      by_cases comparison : value a ≤ value m
      · refine ⟨m,List.mem_cons_of_mem _ hm,fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | inTail
        · exact comparison
        · exact dominates b inTail
      · refine ⟨a,List.mem_cons_self,fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | inTail
        · exact Int.le_refl _
        · have bound := dominates b inTail
          omega

/-- If every pair of consecutive crossings had exactly one supported
member, its turns would alternate clockwise and counterclockwise, so a
supported crossing of maximal swerve coordinate would grow. -/
theorem algorithm3_consecutive_support {n b} {x y : IntegralHiveFlow n b} {w : ClosedCrossings n}
    (rules : SpliceRules x y w) :
    ∃ i, CrossingSupported (difference x.current y.current) w.ordinary i ∧
      CrossingSupported (difference x.current y.current) w.ordinary (cyclicNext i) := by
  classical
  let d := difference x.current y.current
  let good := (List.finRange w.count).filter (fun i => decide ((w.cross i).Supported d))
  have memGood (i : Fin w.count) : i ∈ good ↔ (w.cross i).Supported d := by
    have inRange : i ∈ List.finRange w.count := List.mem_ofFn.mpr ⟨i,rfl⟩
    simp [good,inRange]
  have goodExists : ∃ i, i ∈ good := by
    let i : Fin w.count := ⟨0,by have big := w.large; omega⟩
    obtain ⟨turn,move,legal⟩ := rules i
    have checks := legal.conditions
    cases turn with
    | cw => exact ⟨i,(memGood i).mpr (checks.2.2 rfl)⟩
    | ccw =>
      have next := checks.2.1 rfl
      rw [move] at next
      exact ⟨_,(memGood _).mpr next⟩
  have nonempty : good ≠ [] := by
    obtain ⟨i,hi⟩ := goodExists
    intro eq
    rw [eq] at hi
    contradiction
  obtain ⟨i,hi,best⟩ := max_on_list (fun k => (w.cross k).swerveCoordinate) good nonempty
  have input := (memGood i).mp hi
  by_cases next : (w.cross (cyclicNext i)).Supported d
  · exact ⟨i,(w.support_iff d i).mpr input,(w.support_iff d _).mpr next⟩
  obtain ⟨first,moveFirst,legalFirst⟩ := rules i
  have cw : first = .cw := by
    cases first with
    | cw => rfl
    | ccw =>
      have out := legalFirst.conditions.2.1 rfl
      rw [moveFirst] at out
      exact (next out).elim
  obtain ⟨second,moveSecond,legalSecond⟩ := rules (cyclicNext i)
  have ccw : second = .ccw := by
    cases second with
    | ccw => rfl
    | cw => exact (next (legalSecond.conditions.2.2 rfl)).elim
  subst first
  subst second
  have output := legalSecond.conditions.2.1 rfl
  rw [moveSecond] at output
  have limit := best _ ((memGood _).mpr output)
  have swerveEq : (w.cross i).swerve = w.cross (cyclicNext (cyclicNext i)) := by
    unfold Crossing.swerve
    rw [moveFirst,moveSecond]
  rw [← swerveEq,swerve_increases] at limit
  omega

/-- Situation 2 of Proposition 8.1. The hypotheses here are just those
of the published case split, including pairs with several adverse flats. -/
theorem situation2_step {n b} (x y : IntegralHiveFlow n b) (crosses : ¬ StaysInFlatspaces x y) :
    ∃ z, SourceStep x z ∧ dist z y < dist x y := by
  obtain ⟨past,a,prior,trace,cut,_⟩ := algorithm3_cuts_cycle crosses
  let w := cut.closed trace
  have rules : SpliceRules x y w := cut.spliced trace
  obtain ⟨z,_,step,decrease⟩ := step_of_algorithm3_checks x y w.ordinary w.in_hive
    (claim86_preserving rules) (algorithm3_double_loss_support rules)
    (algorithm3_isolated_gaps rules) (algorithm3_consecutive_support rules)
  exact ⟨z,step,decrease⟩

theorem proposition81 : Proposition81 := by
  intro n hn b x y distinct
  by_cases stays : StaysInFlatspaces x y
  · exact situation1_step x y distinct stays
  · exact situation2_step x y stays

theorem remaining81 : Remaining81 := proposition81_iff_remaining.mp proposition81

theorem biConnected : BIConnected := biConnected_of_remaining81 remaining81

#print axioms HiveAlgorithm3.Crossing.support_on_board
#print axioms HiveAlgorithm3.turn_flux_balance
#print axioms HiveAlgorithm3.supported_turn_exists
#print axioms HiveAlgorithm3.selectTurn_sound
#print axioms HiveAlgorithm3.selectTurn_none

#print axioms HiveAlgorithm3.turn_complete
#print axioms HiveAlgorithm3.swerve_supported
#print axioms HiveAlgorithm3.clockwise_alternative_flux

#print axioms HiveAlgorithm3.entrance_exists
#print axioms HiveAlgorithm3.front_flat_exclusion
#print axioms HiveAlgorithm3.side_flat_exclusion
#print axioms HiveAlgorithm3.claim84_swerve

#print axioms HiveAlgorithm3.selectTurn_prefers
#print axioms HiveAlgorithm3.Trace.state
#print axioms HiveAlgorithm3.Trace.on_board
#print axioms HiveAlgorithm3.Trace.advance
#print axioms HiveAlgorithm3.Trace.length_le_board
#print axioms HiveAlgorithm3.Trace.reaches_repeat
#print axioms HiveAlgorithm3.algorithm3_reaches_repeat

#print axioms HiveAlgorithm3.Trace.pairs
#print axioms HiveAlgorithm3.first_repeat_exists

#print axioms HiveAlgorithm3.ClosedCrossings.white_simple
#print axioms HiveAlgorithm3.FirstRepeat.closed
#print axioms HiveAlgorithm3.algorithm3_cuts_cycle

#print axioms HiveAlgorithm3.Visit.no_flat_clockwise_pair
#print axioms HiveAlgorithm3.Trace.visits

#print axioms HiveAlgorithm3.splice_at_repeat
#print axioms HiveAlgorithm3.SplicedTurn.no_flat_clockwise_pair

#print axioms HiveAlgorithm3.FirstRepeat.spliced

#print axioms HiveAlgorithm3.ClosedCrossings.support_iff
#print axioms HiveAlgorithm3.ClosedCrossings.used_of_positive
#print axioms HiveAlgorithm3.SpliceRules.turn_of_positive
#print axioms HiveAlgorithm3.rhombus_slack_exits

#print axioms HiveAlgorithm3.claim86_preserving
#print axioms HiveAlgorithm3.algorithm3_double_loss_support

#print axioms HiveAlgorithm3.algorithm3_isolated_gaps
#print axioms HiveAlgorithm3.swerve_increases
#print axioms HiveAlgorithm3.algorithm3_consecutive_support
#print axioms HiveAlgorithm3.situation2_step
#print axioms HiveAlgorithm3.proposition81
#print axioms HiveAlgorithm3.remaining81
#print axioms HiveAlgorithm3.biConnected

end HiveAlgorithm3

