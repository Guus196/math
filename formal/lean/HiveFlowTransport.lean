import HiveRigidity

/-! Integral reduced honeycomb flows and transport to the rigidity fibre. -/
namespace HiveFlowTransport

open HiveLocal HiveRigidity

def eastSide (i j : Int) : Segment := ⟨(i,j), .east⟩
def northSide (i j : Int) : Segment := ⟨(i,j), .north⟩
def diagonal (i j : Int) : Segment := ⟨(i,j), .diag⟩

def BoardSide (n : Nat) (e : Segment) : Prop :=
  Inside n e.src ∧ Inside n e.dst

/-- In coordinates (i,j), the lower-left triangle is upright. -/
def BoardFace (n : Nat) (f : Face) : Prop :=
  ∀ p, Corners f p → Inside n p

private theorem boardFace_iff (n : Nat) (i j : Int) (upper : Bool) :
    BoardFace n ⟨i,j,upper⟩ ↔
      0 ≤ i ∧ 0 ≤ j ∧ i + j + (if upper then 2 else 1) ≤ (n : Int) := by
  cases upper <;> simp [BoardFace, Corners, Inside] <;> omega

private theorem boardSide_iff (n : Nat) (i j : Int) (axis : Axis) :
    BoardSide n ⟨(i,j),axis⟩ ↔ 0 ≤ i ∧ 0 ≤ j ∧ i+j+1 ≤ (n : Int) := by
  cases axis <;> simp [BoardSide, Inside, Segment.src, Segment.dst, neighbor] <;> omega

def diff (h : Height) (e : Segment) : Int := h e.dst - h e.src

/-- The stored value points from the minus side to the plus side. Values
outside the finite board are set to zero. The two equations are the net
inflows at the two kinds of black vertex. -/
structure ClosedFlow (n : Nat) where
  value : Segment → Int
  offBoard : ∀ e, ¬ BoardSide n e → value e = 0
  upright : ∀ i j : Int, 0 ≤ i → 0 ≤ j → i+j+1 ≤ (n : Int) →
    value (eastSide i j) + value (diagonal i j) - value (northSide i j) = 0
  inverted : ∀ i j : Int, 0 ≤ i → 0 ≤ j → i+j+2 ≤ (n : Int) →
    value (northSide (i+1) j) - value (eastSide i (j+1)) - value (diagonal i j) = 0

theorem ClosedFlow.ext {n} {f g : ClosedFlow n}
    (same : ∀ e, BoardSide n e → f.value e = g.value e) : f = g := by
  have eq : f.value = g.value := funext fun e => by
    by_cases h : BoardSide n e
    · exact same e h
    · rw [f.offBoard e h, g.offBoard e h]
  cases f
  cases g
  cases eq
  rfl

/-- The upright triangle is the plus face for east and diagonal sides,
and the minus face for north sides. -/
def intoUpright (v : Segment → Int) (e : Segment) : Int :=
  match e.axis with
  | .east | .diag => v e
  | .north => -v e

/-- Slack written as two signed side throughputs. -/
def flowSlack (v : Segment → Int) (e : Segment) : Int :=
  let (i,j) := e.base
  match e.axis with
  | .east => v (northSide (i+1) (j-1)) - v (northSide i j)
  | .north => v (eastSide (i-1) (j+1)) - v (eastSide i j)
  | .diag => v (eastSide i j) - v (eastSide i (j+1))

theorem flowSlack_eq_rh {n : Nat} {v : Segment → Int} {h : Height} {e : Segment}
    (same : ∀ s, BoardSide n s → v s = diff h s)
    (dom : DomainRhombus (Inside n) e) : flowSlack v e = rh h e := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  rcases dom with ⟨src,dst,plus,minus⟩
  cases axis
  · have a := same (northSide (i+1) (j-1)) ⟨minus, by
      simpa [northSide, Segment.dst, neighbor, Int.sub_add_cancel] using dst⟩
    have b := same (northSide i j) ⟨src,plus⟩
    simp only [flowSlack, a, b]
    simp [diff, rh, slack, northSide, Segment.src, Segment.dst, Segment.tips, neighbor]
    omega
  · have a := same (eastSide (i-1) (j+1)) ⟨plus, by
      simpa [eastSide, Segment.dst, neighbor, Int.sub_add_cancel] using dst⟩
    have b := same (eastSide i j) ⟨src,minus⟩
    simp only [flowSlack, a, b]
    simp [diff, rh, slack, eastSide, Segment.src, Segment.dst, Segment.tips, neighbor]
    omega
  · have a := same (eastSide i j) ⟨plus,src⟩
    have b := same (eastSide i (j+1)) ⟨dst,minus⟩
    simp only [flowSlack, a, b]
    simp [diff, rh, slack, eastSide, Segment.src, Segment.dst, Segment.tips, neighbor]
    omega

noncomputable def gradient (n : Nat) (h : Height) : ClosedFlow n := by
  classical
  let v : Segment → Int := fun e => if BoardSide n e then diff h e else 0
  have value (i j : Int) (a : Axis) (hi : 0 ≤ i) (hj : 0 ≤ j)
      (hs : i+j+1 ≤ (n : Int)) :
      v ⟨(i,j),a⟩ = diff h ⟨(i,j),a⟩ :=
    if_pos ((boardSide_iff n i j a).mpr ⟨hi,hj,hs⟩)
  refine ⟨v, fun e he => if_neg he, ?_, ?_⟩
  · intro i j hi hj hs
    change v ⟨(i,j),.east⟩ + v ⟨(i,j),.diag⟩ - v ⟨(i,j),.north⟩ = 0
    rw [value i j .east hi hj hs, value i j .diag hi hj hs, value i j .north hi hj hs]
    simp [diff, Segment.src, Segment.dst, neighbor]
    omega
  · intro i j hi hj hs
    change v ⟨(i+1,j),.north⟩ - v ⟨(i,j+1),.east⟩ - v ⟨(i,j),.diag⟩ = 0
    rw [value (i+1) j .north (by omega) hj (by omega),
      value i (j+1) .east hi (by omega) (by omega), value i j .diag hi hj (by omega)]
    simp [diff, Segment.src, Segment.dst, neighbor]
    omega

theorem gradient_value {n h e} (he : BoardSide n e) :
    (gradient n h).value e = diff h e := by
  unfold gradient
  exact if_pos he

/-- A fixed path from the top corner, first along the right rim j=0 and
then along north-oriented sides at the fixed coordinate i. -/
def pathHeight (f : ClosedFlow n) (anchor : Int) (i j : Nat) : Int :=
  anchor + Primitive.total i (fun k => f.value (eastSide k 0)) +
    Primitive.total j (fun k => f.value (northSide i k))

private theorem pathHeight_north (f : ClosedFlow n) (anchor : Int) (i j : Nat) :
    pathHeight f anchor i (j+1) - pathHeight f anchor i j =
      f.value (northSide i j) := by
  simp only [pathHeight, Primitive.total]
  omega

private theorem pathHeight_east (f : ClosedFlow n) (anchor : Int) (i j : Nat)
    (hs : i+j+1 ≤ n) :
    pathHeight f anchor (i+1) j - pathHeight f anchor i j =
      f.value (eastSide i j) := by
  induction j with
  | zero =>
    simp only [pathHeight, Primitive.total, Int.ofNat_zero]
    omega
  | succ j ih =>
    have old := ih (by omega)
    have right := pathHeight_north f anchor (i+1) j
    have left := pathHeight_north f anchor i j
    have up := f.upright i j (by omega) (by omega) (by omega)
    have down := f.inverted i j (by omega) (by omega) (by omega)
    push_cast at right up down ⊢
    omega

def integrate (f : ClosedFlow n) (anchor : Int) (p : Pt) : Int :=
  pathHeight f anchor p.1.toNat p.2.toNat

theorem integrate_origin (f : ClosedFlow n) (anchor : Int) :
    integrate f anchor (0,0) = anchor := by
  simp [integrate, pathHeight, Primitive.total]

theorem integrate_realizes (f : ClosedFlow n) (anchor : Int) (e : Segment)
    (he : BoardSide n e) : diff (integrate f anchor) e = f.value e := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  obtain ⟨hi,hj,hs⟩ := (boardSide_iff n i j axis).mp he
  let a := i.toNat
  let b := j.toNat
  have ia : (a : Int) = i := Int.toNat_of_nonneg hi
  have jb : (b : Int) = j := Int.toNat_of_nonneg hj
  have ai : (i+1).toNat = a+1 := by omega
  have bj : (j+1).toNat = b+1 := by omega
  have east := pathHeight_east f anchor a b (by omega)
  have north := pathHeight_north f anchor a b
  rw [ia,jb] at east north
  cases axis
  · simpa only [diff, integrate, Segment.src, Segment.dst, neighbor, a, b, ai, eastSide] using east
  · simpa only [diff, integrate, Segment.src, Segment.dst, neighbor, a, b, bj, northSide] using north
  · have closed := f.upright i j hi hj hs
    change pathHeight f anchor a (j+1).toNat - pathHeight f anchor (i+1).toNat b =
      f.value (diagonal i j)
    rw [ai,bj]
    omega

/-- The anchor and board-side differences determine all board labels. -/
theorem board_height_unique {n : Nat} {h k : Height} (anchor : h (0,0) = k (0,0))
    (same : ∀ e, BoardSide n e → diff h e = diff k e) :
    ∀ p, Inside n p → h p = k p := by
  have horizontal (i : Nat) (hi : i ≤ n) : h (i,0) = k (i,0) := by
    induction i with
    | zero => exact anchor
    | succ i ih =>
      have old := ih (by omega)
      have step := same (eastSide i 0) ((boardSide_iff n i 0 .east).mpr ⟨by omega,by omega,by omega⟩)
      simp [diff, eastSide, Segment.src, Segment.dst, neighbor, Int.ofNat_succ] at step ⊢
      omega
  have vertical (i j : Nat) (hij : i+j ≤ n) : h (i,j) = k (i,j) := by
    induction j with
    | zero => exact horizontal i (by omega)
    | succ j ih =>
      have old := ih (by omega)
      have step := same (northSide i j) ((boardSide_iff n i j .north).mpr ⟨by omega,by omega,by omega⟩)
      simp [diff, northSide, Segment.src, Segment.dst, neighbor, Int.ofNat_succ] at step ⊢
      omega
  rintro ⟨i,j⟩ ⟨hi,hj,hij⟩
  have eq := vertical i.toNat j.toNat (by omega)
  simpa only [Int.toNat_of_nonneg hi, Int.toNat_of_nonneg hj] using eq

/-- The boundary datum is a signed flux on each rim side. -/
abbrev BoundaryFlux (n : Nat) := (e : Segment) → RimSegment n e → Int

def boundaryOf (n : Nat) (h : Height) : BoundaryFlux n := fun e _ => diff h e

/-- Capacity-achieving integral hive flows with prescribed rim flux.
The slack inequalities are evaluated directly on flow data. -/
structure IntegralHiveFlow (n : Nat) (b : BoundaryFlux n) where
  current : ClosedFlow n
  feasible : ∀ e, DomainRhombus (Inside n) e → 0 ≤ flowSlack current.value e
  rim : ∀ e (he : RimSegment n e), current.value e = b e he

theorem IntegralHiveFlow.ext {n b} {x y : IntegralHiveFlow n b} (same : x.current = y.current) :
    x = y := by
  cases x
  cases y
  cases same
  rfl

abbrev FlowFiber (n : Nat) (m : Height) (t : Nat) :=
  IntegralHiveFlow n (boundaryOf n (scaled t m))

noncomputable def labelsOf {n m t} (f : FlowFiber n m t) (p : Pt) : Int := by
  classical
  exact if Inside n p then integrate f.current (scaled t m (0,0)) p else scaled t m p

theorem labelsOf_diff {n m t} (f : FlowFiber n m t) (e : Segment) (he : BoardSide n e) :
    diff (labelsOf f) e = f.current.value e := by
  simp only [diff, labelsOf, if_pos he.1, if_pos he.2]
  exact integrate_realizes _ _ e he

theorem labelsOf_boundary {n m t} (f : FlowFiber n m t) (p : Pt) (hp : ¬ Interior n p) :
    labelsOf f p = scaled t m p := by
  by_cases inside : Inside n p
  · let displacement (q : Pt) := labelsOf f q - scaled t m q
    have origin : Inside n (0,0) := by simp [Inside]
    have atOrigin : displacement (0,0) = 0 := by
      simp [displacement, labelsOf, origin, integrate_origin]
    have constant := constant_on_rim displacement (fun e he => by
      have measured := labelsOf_diff f e ⟨he.1, he.2.1⟩
      rw [f.rim e he] at measured
      dsimp [displacement, boundaryOf, diff] at measured ⊢
      omega) inside hp
    rw [atOrigin] at constant
    dsimp [displacement] at constant
    omega
  · simp [labelsOf, inside]

noncomputable def toFiber {n m t} (f : FlowFiber n m t) : Fiber n m t :=
  ⟨labelsOf f, fun e he => by
    rw [← flowSlack_eq_rh (fun s hs => (labelsOf_diff f s hs).symm) he]
    exact f.feasible e he, fun p hp => labelsOf_boundary f p hp⟩

noncomputable def ofFiber {n m t} (h : Fiber n m t) : FlowFiber n m t where
  current := gradient n h.val
  feasible e he := by
    rw [flowSlack_eq_rh (fun _ hs => gradient_value hs) he]
    exact h.property.1 e he
  rim e he := by
    have ends := rim_endpoints he
    rw [gradient_value ⟨he.1, he.2.1⟩]
    change h.val e.dst - h.val e.src = scaled t m e.dst - scaled t m e.src
    rw [h.property.2 e.dst ends.2, h.property.2 e.src ends.1]

theorem ofFiber_toFiber {n m t} (f : FlowFiber n m t) : ofFiber (toFiber f) = f := by
  apply IntegralHiveFlow.ext
  apply ClosedFlow.ext
  intro e he
  exact (gradient_value he).trans (labelsOf_diff f e he)

theorem toFiber_ofFiber {n m t} (h : Fiber n m t) : toFiber (ofFiber h) = h := by
  apply Subtype.ext
  apply funext
  intro p
  by_cases hp : Inside n p
  · apply board_height_unique (n := n) (h := labelsOf (ofFiber h)) (k := h.val) _ _ p hp
    · have rim : ¬ Interior n (0,0) := by simp [Interior]
      exact (labelsOf_boundary (ofFiber h) _ rim).trans (h.property.2 _ rim).symm
    · intro e he
      exact (labelsOf_diff (ofFiber h) e he).trans (gradient_value he)
  · have rim : ¬ Interior n p := by
      simp only [Inside, Interior] at hp ⊢
      omega
    exact (labelsOf_boundary (ofFiber h) p rim).trans (h.property.2 p rim).symm

theorem toFiber_bijective (n : Nat) (m : Height) (t : Nat) :
    (∀ x y : FlowFiber n m t, toFiber x = toFiber y → x = y) ∧
      ∀ h : Fiber n m t, ∃ f : FlowFiber n m t, toFiber f = h := by
  constructor
  · intro x y eq
    rw [← ofFiber_toFiber x, ← ofFiber_toFiber y, eq]
  · intro h
    exact ⟨ofFiber h, toFiber_ofFiber h⟩

inductive Side where
  | plus
  | minus
  deriving DecidableEq

def Side.face (side : Side) (e : Segment) : Face :=
  match side with
  | .plus => plusFace e
  | .minus => minusFace e

def uprightSide (e : Segment) : Side :=
  match e.axis with
  | .east | .diag => .plus
  | .north => .minus

def invertedSide (e : Segment) : Side :=
  match e.axis with
  | .east | .diag => .minus
  | .north => .plus

theorem upright_face_on_board {n e} (he : BoardSide n e) :
    BoardFace n ((uprightSide e).face e) := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  have dom := (boardSide_iff n i j axis).mp he
  cases axis <;> simpa [uprightSide, Side.face, plusFace, minusFace, boardFace_iff] using dom

theorem inverted_face_off_board_iff {n e} (he : BoardSide n e) :
    ¬ BoardFace n ((invertedSide e).face e) ↔ RimSegment n e := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  have dom := (boardSide_iff n i j axis).mp he
  cases axis <;>
    simp [invertedSide, Side.face, plusFace, minusFace, boardFace_iff,
      RimSegment, Inside, Segment.src, Segment.dst, neighbor] <;> omega

inductive Vertex (n : Nat) where
  | black (f : Face) (located : BoardFace n f)
  | white (e : Segment) (located : BoardSide n e)
  | source
  | target

/-- In the BI graph a missing exterior triangle is replaced by the source
on the right and bottom, and the target on the left. -/
noncomputable def attachment (n : Nat) (e : Segment) (side : Side) : Vertex n := by
  classical
  exact if h : BoardFace n (side.face e) then .black (side.face e) h
    else match e.axis with
    | .east | .diag => .source
    | .north => .target

structure HalfArc (n : Nat) where
  edge : Segment
  onBoard : BoardSide n edge
  side : Side
  fromWhite : Bool

def HalfArc.reverse {n} (a : HalfArc n) : HalfArc n :=
  { a with fromWhite := !a.fromWhite }

noncomputable def HalfArc.src {n} (a : HalfArc n) : Vertex n :=
  if a.fromWhite then .white a.edge a.onBoard else attachment n a.edge a.side

noncomputable def HalfArc.dst {n} (a : HalfArc n) : Vertex n :=
  if a.fromWhite then attachment n a.edge a.side else .white a.edge a.onBoard

theorem HalfArc.reverse_endpoints {n} (a : HalfArc n) :
    a.reverse.src = a.dst ∧ a.reverse.dst = a.src := by
  obtain ⟨e,he,s,d⟩ := a
  cases d <;> exact ⟨rfl,rfl⟩

/-- An independent description by the two white-to-black or
white-to-terminal net values on each board side. Reverse arcs carry their
negatives. The proof fields are the conservation equations at the white
midpoints and at every black triangle. -/
structure HalfFlow (n : Nat) where
  intoPlus : Segment → Int
  intoMinus : Segment → Int
  offBoard : ∀ e, ¬ BoardSide n e → intoPlus e = 0 ∧ intoMinus e = 0
  white : ∀ e, intoPlus e + intoMinus e = 0
  upright : ∀ i j : Int, BoardFace n ⟨i,j,false⟩ →
    intoPlus (eastSide i j) + intoPlus (diagonal i j) + intoMinus (northSide i j) = 0
  inverted : ∀ i j : Int, BoardFace n ⟨i,j,true⟩ →
    intoPlus (northSide (i+1) j) + intoMinus (eastSide i (j+1)) + intoMinus (diagonal i j) = 0

def oriented (fromWhite : Bool) (outOfWhite : Int) : Int :=
  if fromWhite then outOfWhite else -outOfWhite

def HalfFlow.net {n} (f : HalfFlow n) (a : HalfArc n) : Int :=
  oriented a.fromWhite (match a.side with
    | .plus => f.intoPlus a.edge
    | .minus => f.intoMinus a.edge)

theorem HalfFlow.net_reverse {n} (f : HalfFlow n) (a : HalfArc n) :
    f.net a.reverse = -f.net a := by
  obtain ⟨e,he,s,d⟩ := a
  cases d <;> simp [HalfFlow.net, HalfArc.reverse, oriented]

/-- The nonnegative reduced representative assigns zero to at least one
orientation of each edge, as in BI §2.1. -/
def HalfFlow.reduced {n} (f : HalfFlow n) (a : HalfArc n) : Int :=
  max (f.net a) 0

theorem HalfFlow.reduced_recovers_net {n} (f : HalfFlow n) (a : HalfArc n) :
    0 ≤ f.reduced a ∧ (f.reduced a = 0 ∨ f.reduced a.reverse = 0) ∧
      f.reduced a - f.reduced a.reverse = f.net a := by
  unfold HalfFlow.reduced
  rw [HalfFlow.net_reverse]
  by_cases positive : 0 ≤ f.net a
  · rw [Int.max_eq_left positive, Int.max_eq_right (by omega : -f.net a ≤ 0)]
    exact ⟨positive,Or.inr rfl,Int.sub_zero _⟩
  · rw [Int.max_eq_right (by omega : f.net a ≤ 0), Int.max_eq_left (by omega : 0 ≤ -f.net a)]
    exact ⟨Int.le_refl _,Or.inl rfl,by omega⟩

theorem HalfFlow.reduced_unique {n} (f : HalfFlow n) (counts : HalfArc n → Int)
    (nonnegative : ∀ a, 0 ≤ counts a)
    (reduced : ∀ a, counts a = 0 ∨ counts a.reverse = 0)
    (represents : ∀ a, counts a - counts a.reverse = f.net a) :
    counts = f.reduced := by
  funext a
  have forward := nonnegative a
  have backward := nonnegative a.reverse
  have net := represents a
  unfold HalfFlow.reduced
  rcases reduced a with zero | zero
  · rw [zero,Int.max_eq_right (by omega : f.net a ≤ 0)]
  · rw [Int.max_eq_left (by omega : 0 ≤ f.net a)]
    omega

def ClosedFlow.halves {n} (f : ClosedFlow n) : HalfFlow n where
  intoPlus := f.value
  intoMinus e := -f.value e
  offBoard e he := by simp [f.offBoard e he]
  white e := by omega
  upright i j he := by
    have ⟨hi,hj,hs⟩ := (boardFace_iff n i j false).mp he
    exact f.upright i j hi hj hs
  inverted i j he := by
    have ⟨hi,hj,hs⟩ := (boardFace_iff n i j true).mp he
    have h := f.inverted i j hi hj hs
    omega

def HalfFlow.compress {n} (f : HalfFlow n) : ClosedFlow n where
  value := f.intoPlus
  offBoard e he := (f.offBoard e he).1
  upright i j hi hj hs := by
    have h := f.upright i j ((boardFace_iff n i j false).mpr ⟨hi,hj,hs⟩)
    have w := f.white (northSide i j)
    omega
  inverted i j hi hj hs := by
    have h := f.inverted i j ((boardFace_iff n i j true).mpr ⟨hi,hj,hs⟩)
    have w₁ := f.white (eastSide i (j+1))
    have w₂ := f.white (diagonal i j)
    omega

theorem ClosedFlow.compress_halves {n} (f : ClosedFlow n) : f.halves.compress = f := by
  cases f
  rfl

theorem HalfFlow.halves_compress {n} (f : HalfFlow n) : f.compress.halves = f := by
  have eq : (fun e => -f.intoPlus e) = f.intoMinus := funext fun e => by
    have w := f.white e
    omega
  cases f with
  | mk plus minus _ _ _ _ =>
    change (fun e => -plus e) = minus at eq
    subst minus
    rfl

def HalfHiveFlow (n : Nat) (b : BoundaryFlux n) :=
  { f : HalfFlow n // (∀ e, DomainRhombus (Inside n) e → 0 ≤ flowSlack f.intoPlus e) ∧
    ∀ e (he : RimSegment n e), f.intoPlus e = b e he }

def HalfHiveFlow.toFlow {n b} (f : HalfHiveFlow n b) : IntegralHiveFlow n b :=
  ⟨f.val.compress,f.property.1,f.property.2⟩

def IntegralHiveFlow.toHalfHive {n b} (f : IntegralHiveFlow n b) : HalfHiveFlow n b :=
  ⟨f.current.halves,f.feasible,f.rim⟩

theorem HalfHiveFlow.toHalfHive_toFlow {n b} (f : HalfHiveFlow n b) :
    f.toFlow.toHalfHive = f :=
  Subtype.ext f.val.halves_compress

theorem IntegralHiveFlow.toFlow_toHalfHive {n b} (f : IntegralHiveFlow n b) :
    f.toHalfHive.toFlow = f :=
  IntegralHiveFlow.ext f.current.compress_halves

noncomputable def halfHiveToFiber {n m t}
    (f : HalfHiveFlow n (boundaryOf n (scaled t m))) : Fiber n m t :=
  toFiber f.toFlow

theorem halfHiveToFiber_bijective (n : Nat) (m : Height) (t : Nat) :
    (∀ x y : HalfHiveFlow n (boundaryOf n (scaled t m)), halfHiveToFiber x = halfHiveToFiber y → x = y) ∧
      ∀ h : Fiber n m t, ∃ f : HalfHiveFlow n (boundaryOf n (scaled t m)), halfHiveToFiber f = h := by
  constructor
  · intro x y eq
    have same := (toFiber_bijective n m t).1 x.toFlow y.toFlow eq
    rw [← x.toHalfHive_toFlow, ← y.toHalfHive_toFlow, same]
  · intro h
    refine ⟨(ofFiber h).toHalfHive,?_⟩
    rw [halfHiveToFiber, IntegralHiveFlow.toFlow_toHalfHive, toFiber_ofFiber]

/-- BI's throughput is the value of the arc towards the upright black
vertex. In the stored orientation the north direction has opposite sign. -/
theorem ClosedFlow.intoUpright_eq_net {n} (f : ClosedFlow n) (e : Segment) (he : BoardSide n e) :
    intoUpright f.value e = f.halves.net ⟨e,he,uprightSide e,true⟩ := by
  obtain ⟨base,axis⟩ := e
  cases axis <;> rfl

theorem ClosedFlow.exterior_eq_neg_upright {n} (f : ClosedFlow n) (e : Segment) (he : RimSegment n e) :
    f.halves.net ⟨e,⟨he.1,he.2.1⟩,invertedSide e,true⟩ = -intoUpright f.value e := by
  obtain ⟨base,axis⟩ := e
  cases axis <;> simp [intoUpright, HalfFlow.net, ClosedFlow.halves, invertedSide, oriented]

theorem attachment_upright {n e} (he : BoardSide n e) :
    attachment n e (uprightSide e) = .black _ (upright_face_on_board he) := by
  simp [attachment, upright_face_on_board he]

theorem attachment_rim {n e} (he : RimSegment n e) :
    attachment n e (invertedSide e) =
      (match e.axis with | .north => .target | .east | .diag => .source) := by
  simp [attachment, (inverted_face_off_board_iff ⟨he.1,he.2.1⟩).mpr he]
  cases e.axis <;> rfl

private def arrivesAt (O : OrdinaryCycle) (e : Segment) (f : Face) : Prop :=
  ∃ i, O.white i = e ∧ O.black (cyclicNext i) = f

private theorem arrives_iff_starts (O : OrdinaryCycle) {e f g}
    (ends : SameEdge (plusFace e) (minusFace e) f g) :
    arrivesAt O e g ↔ O.startsAt e f := by
  constructor
  · rintro ⟨i,hi,hg⟩
    have passage := O.passage i
    rw [hi,hg] at passage
    exact ⟨i,hi,same_edge_fixed (swap_endpoints passage) (swap_endpoints ends)⟩
  · rintro ⟨i,hi,hf⟩
    have passage := O.passage i
    rw [hi,hf] at passage
    exact ⟨i,hi,same_edge_fixed passage ends⟩

/-- The net incidence of the alternating directed word on an actual arc:
a forward occurrence contributes one and a reverse occurrence minus one. -/
noncomputable def cycleNet {n} (O : OrdinaryCycle) (a : HalfArc n) : Int := by
  classical
  exact oriented a.fromWhite
    ((if arrivesAt O a.edge (a.side.face a.edge) then 1 else 0) -
      (if O.startsAt a.edge (a.side.face a.edge) then 1 else 0))

theorem cycleNet_plus {n} (O : OrdinaryCycle) (e : Segment) (he : BoardSide n e) :
    cycleNet O ⟨e,he,.plus,true⟩ = O.signed e := by
  classical
  have iff := arrives_iff_starts O (e := e) (Or.inr ⟨rfl,rfl⟩)
  simp [cycleNet, oriented, Side.face, OrdinaryCycle.signed, iff]

theorem cycleNet_minus {n} (O : OrdinaryCycle) (e : Segment) (he : BoardSide n e) :
    cycleNet O ⟨e,he,.minus,true⟩ = -O.signed e := by
  classical
  have iff := arrives_iff_starts O (e := e) (Or.inl ⟨rfl,rfl⟩)
  simp [cycleNet, oriented, Side.face, OrdinaryCycle.signed, iff]
  omega

theorem cycleNet_reverse {n} (O : OrdinaryCycle) (a : HalfArc n) :
    cycleNet O a.reverse = -cycleNet O a := by
  obtain ⟨e,he,s,d⟩ := a
  cases d <;> simp [cycleNet, HalfArc.reverse, oriented]

theorem cycle_uses_internal_midpoint {n} (O : OrdinaryCycle) (board : InHive n O.suppress)
    (i : Fin O.count) :
    BoardSide n (O.white i) ∧ BoardFace n (plusFace (O.white i)) ∧
      BoardFace n (minusFace (O.white i)) := by
  have onBlack (i : Fin O.count) : BoardFace n (O.black i) := board i
  have faces : BoardFace n (plusFace (O.white i)) ∧ BoardFace n (minusFace (O.white i)) := by
    rcases O.passage i with ⟨h,k⟩ | ⟨h,k⟩
    · exact ⟨h.symm ▸ onBlack i, k.symm ▸ onBlack (cyclicNext i)⟩
    · exact ⟨k.symm ▸ onBlack (cyclicNext i), h.symm ▸ onBlack i⟩
  have common := common_corners (O.white i)
  exact ⟨⟨faces.1 _ common.1.1, faces.1 _ common.2.1⟩,faces⟩

private theorem signed_at_index (O : OrdinaryCycle) (i : Fin O.count) :
    (O.black i = plusFace (O.white i) → O.signed (O.white i) = -1) ∧
      (O.black i = minusFace (O.white i) → O.signed (O.white i) = 1) := by
  classical
  have starts (f : Face) : O.startsAt (O.white i) f ↔ O.black i = f := by
    constructor
    · rintro ⟨j,hj,hf⟩
      have eq := O.whiteSimple hj
      simpa only [eq] using hf
    · exact fun h => ⟨i,rfl,h⟩
  constructor <;> intro h
  · simp [OrdinaryCycle.signed,starts,h,different_faces]
  · simp [OrdinaryCycle.signed,starts,h,Ne.symm (different_faces (O.white i))]

/-- Every consecutive triple in the word gives the two actual directed
arcs black i → white i → black (i+1), each with unit net occurrence. -/
theorem cycle_half_arcs {n} (O : OrdinaryCycle) (board : InHive n O.suppress)
    (i : Fin O.count) :
    let mid : Vertex n := .white (O.white i) (cycle_uses_internal_midpoint O board i).1
    ∃ a b : HalfArc n, a.src = .black (O.black i) (board i) ∧ a.dst = mid ∧
      b.src = mid ∧ b.dst = .black (O.black (cyclicNext i)) (board (cyclicNext i)) ∧
      cycleNet O a = 1 ∧ cycleNet O b = 1 := by
  let e := O.white i
  obtain ⟨onBoard,onPlus,onMinus⟩ := cycle_uses_internal_midpoint O board i
  let plus : HalfArc n := ⟨e,onBoard,.plus,true⟩
  let minus : HalfArc n := ⟨e,onBoard,.minus,true⟩
  have atPlus : plus.dst = .black (plusFace e) onPlus := by
    simp [plus, HalfArc.dst, attachment, Side.face, e, onPlus]
  have atMinus : minus.dst = .black (minusFace e) onMinus := by
    simp [minus, HalfArc.dst, attachment, Side.face, e, onMinus]
  have black_eq {f g : Face} (hf : BoardFace n f) (hg : BoardFace n g) (eq : f = g) :
      Vertex.black f hf = Vertex.black g hg := by
    subst g
    rfl
  have plusNet : cycleNet O plus = O.signed e := cycleNet_plus O e onBoard
  have minusNet : cycleNet O minus = -O.signed e := cycleNet_minus O e onBoard
  rcases O.passage i with ⟨h,k⟩ | ⟨h,k⟩
  · have sign := (signed_at_index O i).1 h
    refine ⟨plus.reverse,minus,?_,rfl,rfl,?_,?_,?_⟩
    · rw [plus.reverse_endpoints.1, atPlus]
      exact black_eq onPlus (board i) h.symm
    · rw [atMinus]
      exact black_eq onMinus (board (cyclicNext i)) k.symm
    · rw [cycleNet_reverse, plusNet, sign]
      decide
    · rw [minusNet, sign]
      decide
  · have sign := (signed_at_index O i).2 h
    refine ⟨minus.reverse,plus,?_,rfl,rfl,?_,?_,?_⟩
    · rw [minus.reverse_endpoints.1, atMinus]
      exact black_eq onMinus (board i) h.symm
    · rw [atPlus]
      exact black_eq onPlus (board (cyclicNext i)) k.symm
    · rw [cycleNet_reverse, minusNet, sign]
      decide
    · exact plusNet.trans sign

theorem cycleNet_nonzero {n} (O : OrdinaryCycle) (board : InHive n O.suppress) :
    ∃ a : HalfArc n, cycleNet O a ≠ 0 := by
  obtain ⟨a,_,_,_,_,_,unit,_⟩ := cycle_half_arcs O board ⟨0,O.nonempty⟩
  exact ⟨a, by rw [unit]; decide⟩

def CycleDifference {n} (x y : ClosedFlow n) (O : OrdinaryCycle) : Prop :=
  ∀ a : HalfArc n, y.halves.net a - x.halves.net a = cycleNet O a

/-- An edge of the integral flow graph is a difference of two feasible flows
equal to the reduced incidence of an internal ordinary directed cycle. -/
def SourceStep {n b} (x y : IntegralHiveFlow n b) : Prop :=
  ∃ O : OrdinaryCycle, InHive n O.suppress ∧ CycleDifference x.current y.current O

theorem sourceStep_ne {n b} {x y : IntegralHiveFlow n b} (step : SourceStep x y) : x ≠ y := by
  rintro rfl
  obtain ⟨O,board,difference⟩ := step
  obtain ⟨a,active⟩ := cycleNet_nonzero O board
  exact active ((difference a).symm.trans (Int.sub_self _))

theorem exterior_difference_zero {n b} (x y : IntegralHiveFlow n b) (e : Segment)
    (he : RimSegment n e) (direction : Bool) :
    let a : HalfArc n := ⟨e,⟨he.1,he.2.1⟩,invertedSide e,direction⟩
    y.current.halves.net a - x.current.halves.net a = 0 := by
  have same := (y.rim e he).trans (x.rim e he).symm
  let a : HalfArc n := ⟨e,⟨he.1,he.2.1⟩,invertedSide e,true⟩
  have agree : y.current.halves.net a = x.current.halves.net a := by
    dsimp only [a]
    rw [y.current.exterior_eq_neg_upright e he, x.current.exterior_eq_neg_upright e he]
    cases e.axis <;> simp [intoUpright, *]
  cases direction
  · change y.current.halves.net a.reverse - x.current.halves.net a.reverse = 0
    rw [HalfFlow.net_reverse, HalfFlow.net_reverse, agree, Int.sub_self]
  · change y.current.halves.net a - x.current.halves.net a = 0
    rw [agree, Int.sub_self]

theorem cycleDifference_iff {n} {x y : ClosedFlow n} {O : OrdinaryCycle} :
    CycleDifference x y O ↔
      ∀ e, BoardSide n e → y.value e - x.value e = O.signed e := by
  constructor
  · intro step e he
    have h := step ⟨e,he,.plus,true⟩
    rwa [cycleNet_plus O e he] at h
  · intro step a
    have plus (e) (he : BoardSide n e) :
        y.halves.net ⟨e,he,.plus,true⟩ - x.halves.net ⟨e,he,.plus,true⟩ =
          cycleNet O ⟨e,he,.plus,true⟩ := by
      rw [cycleNet_plus]
      exact step e he
    have minus (e) (he : BoardSide n e) :
        y.halves.net ⟨e,he,.minus,true⟩ - x.halves.net ⟨e,he,.minus,true⟩ =
          cycleNet O ⟨e,he,.minus,true⟩ := by
      rw [cycleNet_minus]
      have h := step e he
      change -y.value e - -x.value e = -O.signed e
      omega
    have forward (e) (he : BoardSide n e) (s : Side) :
        y.halves.net ⟨e,he,s,true⟩ - x.halves.net ⟨e,he,s,true⟩ =
          cycleNet O ⟨e,he,s,true⟩ := by
      cases s
      · exact plus e he
      · exact minus e he
    obtain ⟨e,he,s,d⟩ := a
    cases d
    · let b : HalfArc n := ⟨e,he,s,true⟩
      change y.halves.net b.reverse - x.halves.net b.reverse = cycleNet O b.reverse
      rw [HalfFlow.net_reverse, HalfFlow.net_reverse, cycleNet_reverse]
      have h := forward e he s
      change y.halves.net b - x.halves.net b = cycleNet O b at h
      omega
    · exact forward e he s

theorem cycleDifference_throughputs {n m t} {x y : FlowFiber n m t} (O : OrdinaryCycle)
    (step : CycleDifference x.current y.current O) :
    O.Throughputs n (fun p => (toFiber y).val p - (toFiber x).val p) := by
  intro e src dst
  have dx := labelsOf_diff x e ⟨src,dst⟩
  have dy := labelsOf_diff y e ⟨src,dst⟩
  have changeAtEdge := cycleDifference_iff.mp step e ⟨src,dst⟩
  change (labelsOf y e.dst - labelsOf x e.dst) -
    (labelsOf y e.src - labelsOf x e.src) = O.signed e
  unfold diff at dx dy
  omega

theorem cycleDifference_label_step {n m t} {x y : FlowFiber n m t} (O : OrdinaryCycle)
    (board : InHive n O.suppress) (step : CycleDifference x.current y.current O) :
    (toFiber y).val = fun p => (toFiber x).val p + (Cycle.ofBoard ⟨O.suppress,board⟩).increment p := by
  let c := Cycle.ofBoard ⟨O.suppress,board⟩
  have origin : ¬ Interior n (0,0) := by simp [Interior]
  have anchor : labelsOf y (0,0) - labelsOf x (0,0) = 0 := by
    rw [labelsOf_boundary y _ origin, labelsOf_boundary x _ origin, Int.sub_self]
  have same := (manuscript_increment_iff O board _ anchor).mp (cycleDifference_throughputs O step)
  funext p
  change labelsOf y p = labelsOf x p + c.increment p
  by_cases hp : Inside n p
  · have eq := same p hp
    change labelsOf y p - labelsOf x p = c.increment p at eq
    omega
  · have rim : ¬ Interior n p := by
      simp only [Inside, Interior] at hp ⊢
      omega
    rw [labelsOf_boundary y _ rim, labelsOf_boundary x _ rim, c.increment_boundary rim, Int.add_zero]

theorem cycleDifference_secure {n m t} {x y : FlowFiber n m t} (O : OrdinaryCycle)
    (board : InHive n O.suppress) (step : CycleDifference x.current y.current O) :
    Secure (toFiber x).val (Cycle.ofBoard ⟨O.suppress,board⟩) :=
  (secure_iff_fiber_neighbor (toFiber x) _).mpr ⟨toFiber y, cycleDifference_label_step O board step⟩

/-- The edge bridge stated directly on the antisymmetric half-arc model. -/
theorem halfArc_cycle_transport {n m t}
    {x y : HalfHiveFlow n (boundaryOf n (scaled t m))} (O : OrdinaryCycle)
    (board : InHive n O.suppress)
    (step : ∀ a : HalfArc n, y.val.net a - x.val.net a = cycleNet O a) :
    O.Throughputs n (fun p => (halfHiveToFiber y).val p - (halfHiveToFiber x).val p) ∧
      (halfHiveToFiber y).val = (fun p => (halfHiveToFiber x).val p +
        (Cycle.ofBoard ⟨O.suppress,board⟩).increment p) ∧
      Secure (halfHiveToFiber x).val (Cycle.ofBoard ⟨O.suppress,board⟩) := by
  have difference : CycleDifference x.toFlow.current y.toFlow.current O := by
    intro a
    change y.val.compress.halves.net a - x.val.compress.halves.net a = cycleNet O a
    rw [HalfFlow.halves_compress, HalfFlow.halves_compress]
    exact step a
  exact ⟨cycleDifference_throughputs O difference, cycleDifference_label_step O board difference,
    cycleDifference_secure O board difference⟩

theorem sourceStep_secure {n m t} {x y : FlowFiber n m t} (step : SourceStep x y) :
    SecureStep (toFiber x) (toFiber y) := by
  obtain ⟨O, board, difference⟩ := step
  exact ⟨Cycle.ofBoard ⟨O.suppress,board⟩, cycleDifference_label_step O board difference⟩

theorem secureStep_source {n m t} {x y : FlowFiber n m t}
    (step : SecureStep (toFiber x) (toFiber y)) : SourceStep x y := by
  obtain ⟨c, eq⟩ := step
  revert eq
  refine Quotient.inductionOn c ?_
  intro A eq
  let O := A.val.subdivide
  have board : InHive n O.suppress := by
    rw [ProjectedCycle.suppress_subdivide]
    exact A.property
  have sameCycle : Cycle.ofBoard ⟨O.suppress,board⟩ = Cycle.ofBoard A := by
    apply congrArg Cycle.ofBoard
    exact Subtype.ext A.val.suppress_subdivide
  let g : Height := fun p => (toFiber y).val p - (toFiber x).val p
  have origin : ¬ Interior n (0,0) := by simp [Interior]
  have anchor : g (0,0) = 0 := by
    change labelsOf y (0,0) - labelsOf x (0,0) = 0
    rw [labelsOf_boundary y _ origin, labelsOf_boundary x _ origin, Int.sub_self]
  have through := (manuscript_increment_iff O board g anchor).mpr (by
    intro p _
    change g p = (Cycle.ofBoard ⟨O.suppress,board⟩).increment p
    rw [sameCycle]
    have atPoint := congrFun eq p
    change labelsOf y p = labelsOf x p + (Cycle.ofBoard A).increment p at atPoint
    change labelsOf y p - labelsOf x p = (Cycle.ofBoard A).increment p
    omega)
  refine ⟨O,board,cycleDifference_iff.mpr (fun e he => ?_)⟩
  have dx := labelsOf_diff x e he
  have dy := labelsOf_diff y e he
  have jump := through e he.1 he.2
  change (labelsOf y e.dst - labelsOf x e.dst) -
    (labelsOf y e.src - labelsOf x e.src) = O.signed e at jump
  unfold diff at dx dy
  omega

theorem sourceStep_iff_secureStep {n m t} {x y : FlowFiber n m t} :
    SourceStep x y ↔ SecureStep (toFiber x) (toFiber y) :=
  ⟨sourceStep_secure, secureStep_source⟩

/-- This is the concrete connectedness proposition suitable for importing
BI Theorem 3.12 with partition data. -/
def FlowConnected (n : Nat) (b : BoundaryFlux n) : Prop :=
  ∀ x y : IntegralHiveFlow n b, Nonempty (Walk SourceStep x y)

theorem flowConnected_zero (b : BoundaryFlux 0) : FlowConnected 0 b := by
  intro x y
  have same : x = y := by
    apply IntegralHiveFlow.ext
    apply ClosedFlow.ext
    rintro ⟨⟨i,j⟩,axis⟩ he
    obtain ⟨hi,hj,hs⟩ := (boardSide_iff 0 i j axis).mp he
    omega
  subst y
  exact ⟨Walk.nil x⟩

theorem fullConnected_of_flowConnected {n m t}
    (connected : FlowConnected n (boundaryOf n (scaled t m))) :
    FullConnected n m t := by
  apply fullConnected_of_source toFiber (toFiber_bijective n m t).2 connected
  intro x y step
  obtain ⟨O,board,difference⟩ := step
  exact ⟨O,board,cycleDifference_throughputs O difference⟩

/-! Boundary convention for the capacity-achieving graph in BI §2.3. -/

def rightRimSide {n : Nat} (k : Fin n) : Segment := eastSide k.val 0
def leftRimSide {n : Nat} (k : Fin n) : Segment := northSide 0 k.val
def bottomRimSide {n : Nat} (k : Fin n) : Segment := diagonal ((n : Int) - k.val - 1) k.val

theorem rightRimSide_on_rim {n : Nat} (k : Fin n) : RimSegment n (rightRimSide k) := by
  have lt := k.isLt
  simp [RimSegment, Inside, rightRimSide, eastSide, Segment.src, Segment.dst, neighbor]
  omega

theorem leftRimSide_on_rim {n : Nat} (k : Fin n) : RimSegment n (leftRimSide k) := by
  have lt := k.isLt
  simp [RimSegment, Inside, leftRimSide, northSide, Segment.src, Segment.dst, neighbor]
  omega

theorem bottomRimSide_on_rim {n : Nat} (k : Fin n) : RimSegment n (bottomRimSide k) := by
  have lt := k.isLt
  simp [RimSegment, Inside, bottomRimSide, diagonal, Segment.src, Segment.dst, neighbor]
  omega

theorem rimSide_cases {n : Nat} {e : Segment} (he : RimSegment n e) :
    (∃ k : Fin n, e = rightRimSide k) ∨
      (∃ k : Fin n, e = bottomRimSide k) ∨ (∃ k : Fin n, e = leftRimSide k) := by
  obtain ⟨⟨i,j⟩,axis⟩ := e
  have ⟨hi,hj,hs⟩ := (boardSide_iff n i j axis).mp ⟨he.1,he.2.1⟩
  cases axis
  · have eq : j = 0 := by
      simp [RimSegment, Segment.src, Segment.dst, neighbor] at he
      omega
    subst j
    exact Or.inl ⟨⟨i.toNat,by omega⟩, by simp [rightRimSide,eastSide,Int.toNat_of_nonneg hi]⟩
  · have eq : i = 0 := by
      simp [RimSegment, Segment.src, Segment.dst, neighbor] at he
      omega
    subst i
    exact Or.inr (Or.inr ⟨⟨j.toNat,by omega⟩, by simp [leftRimSide,northSide,Int.toNat_of_nonneg hj]⟩)
  · have eq : i = (n : Int)-j-1 := by
      simp [RimSegment, Segment.src, Segment.dst, neighbor] at he
      omega
    exact Or.inr (Or.inl ⟨⟨j.toNat,by omega⟩, by
      simp [bottomRimSide,diagonal,Int.toNat_of_nonneg hj]
      exact eq⟩)

theorem ClosedFlow.rim_balance {n : Nat} (f : ClosedFlow n) :
    Primitive.total n (fun k => f.value (northSide 0 k)) =
      Primitive.total n (fun k => f.value (eastSide k 0)) +
      Primitive.total n (fun k => f.value (diagonal ((n : Int)-k-1) k)) := by
  let h := integrate f 0
  have path (p : Nat → Pt) (s : Nat → Segment)
      (step : ∀ k, k < n → BoardSide n (s k) ∧ (s k).src = p k ∧ (s k).dst = p (k+1)) :
      Primitive.total n (fun k => f.value (s k)) = h (p n) - h (p 0) := by
    rw [← Primitive.telescope n (fun k => h (p k))]
    apply Primitive.total_congr
    intro k hk
    obtain ⟨onBoard, source, target⟩ := step k hk
    have same := integrate_realizes f 0 (s k) onBoard
    change h (s k).dst - h (s k).src = f.value (s k) at same
    rw [source,target] at same
    exact same.symm
  have left := path (fun k => (0,k)) (fun k => northSide 0 k) (fun k hk =>
    let rim := leftRimSide_on_rim (⟨k,hk⟩ : Fin n)
    ⟨⟨rim.1,rim.2.1⟩,rfl,rfl⟩)
  have right := path (fun k => (k,0)) (fun k => eastSide k 0) (fun k hk =>
    let rim := rightRimSide_on_rim (⟨k,hk⟩ : Fin n)
    ⟨⟨rim.1,rim.2.1⟩,rfl,rfl⟩)
  have bottom := path (fun k => ((n : Int)-k,k)) (fun k => diagonal ((n : Int)-k-1) k)
    (fun k hk => by
      have rim := bottomRimSide_on_rim (⟨k,hk⟩ : Fin n)
      refine ⟨⟨rim.1,rim.2.1⟩,?_,?_⟩ <;>
        simp [diagonal, Segment.src, Segment.dst, neighbor, Int.natCast_succ] <;> omega)
  simp only [Int.ofNat_zero, Int.sub_zero, Int.sub_self] at left right bottom
  rw [left,right,bottom]
  omega

structure Partition (n : Nat) where
  part : Fin n → Nat
  decreasing : ∀ i j : Fin n, i ≤ j → part j ≤ part i

def Partition.atIndex {n : Nat} (p : Partition n) (k : Nat) : Int :=
  if h : k < n then p.part ⟨k,h⟩ else 0

def Partition.size {n : Nat} (p : Partition n) : Int :=
  Primitive.total n p.atIndex

structure PartitionBoundary (n : Nat) where
  lambda : Partition n
  mu : Partition n
  nu : Partition n
  balance : nu.size = lambda.size + mu.size

def Partition.scale {n : Nat} (t : Nat) (p : Partition n) : Partition n where
  part k := t * p.part k
  decreasing i j order := Nat.mul_le_mul_left t (p.decreasing i j order)

theorem Partition.atIndex_scale {n : Nat} (t : Nat) (p : Partition n) (k : Nat) :
    (p.scale t).atIndex k = (t : Int) * p.atIndex k := by
  unfold Partition.atIndex
  by_cases hk : k < n <;> simp [hk, Partition.scale, Int.natCast_mul]

private theorem total_mul_left (t : Int) (n : Nat) (f : Nat → Int) :
    Primitive.total n (fun k => t * f k) = t * Primitive.total n f := by
  induction n with
  | zero => simp [Primitive.total]
  | succ n ih => simp only [Primitive.total, ih, Int.mul_add]

theorem Partition.size_scale {n : Nat} (t : Nat) (p : Partition n) :
    (p.scale t).size = (t : Int) * p.size := by
  unfold Partition.size
  rw [← total_mul_left]
  exact Primitive.total_congr n _ _ (fun k _ => p.atIndex_scale t k)

def PartitionBoundary.scale {n : Nat} (t : Nat) (b : PartitionBoundary n) : PartitionBoundary n where
  lambda := b.lambda.scale t
  mu := b.mu.scale t
  nu := b.nu.scale t
  balance := by simp only [Partition.size_scale, b.balance, Int.mul_add]

/-- In the stored orientation the three boundary directions are O→P,
P→Q and O→Q. The north side is *out* of the upright black triangle. -/
def PartitionBoundary.flux {n : Nat} (b : PartitionBoundary n) : BoundaryFlux n :=
  fun e _ => match e.axis with
    | .east => b.lambda.atIndex e.base.1.toNat
    | .diag => b.mu.atIndex e.base.2.toNat
    | .north => b.nu.atIndex e.base.2.toNat

theorem PartitionBoundary.flux_on_sides {n : Nat} (b : PartitionBoundary n) (k : Fin n) :
    b.flux (rightRimSide k) (rightRimSide_on_rim k) = b.lambda.part k ∧
    b.flux (bottomRimSide k) (bottomRimSide_on_rim k) = b.mu.part k ∧
    b.flux (leftRimSide k) (leftRimSide_on_rim k) = b.nu.part k := by
  simp [PartitionBoundary.flux, rightRimSide, bottomRimSide, leftRimSide,
    eastSide, diagonal, northSide, Partition.atIndex, k.isLt]

/-- These are exactly the saturated rim capacities of BI Definition 2.6. -/
theorem partition_capacity_iff {n : Nat} (b : PartitionBoundary n) (v : Segment → Int) :
    (∀ e (he : RimSegment n e), v e = b.flux e he) ↔
      ∀ k : Fin n,
        intoUpright v (rightRimSide k) = b.lambda.part k ∧
        intoUpright v (bottomRimSide k) = b.mu.part k ∧
        -intoUpright v (leftRimSide k) = b.nu.part k := by
  have signs (k : Fin n) :
      intoUpright v (rightRimSide k) = v (rightRimSide k) ∧
      intoUpright v (bottomRimSide k) = v (bottomRimSide k) ∧
      -intoUpright v (leftRimSide k) = v (leftRimSide k) := by
    exact ⟨rfl,rfl,Int.neg_neg _⟩
  constructor
  · intro rim k
    obtain ⟨hr,hb,hl⟩ := signs k
    obtain ⟨br,bb,bl⟩ := b.flux_on_sides k
    exact ⟨hr.trans ((rim _ _).trans br), hb.trans ((rim _ _).trans bb),
      hl.trans ((rim _ _).trans bl)⟩
  · intro caps e he
    rcases rimSide_cases he with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact ((signs k).1.symm.trans (caps k).1).trans (b.flux_on_sides k).1.symm
    · exact ((signs k).2.1.symm.trans (caps k).2.1).trans (b.flux_on_sides k).2.1.symm
    · exact ((signs k).2.2.symm.trans (caps k).2.2).trans (b.flux_on_sides k).2.2.symm

/-- The manuscript reads these differences O→P, P→Q, O→Q. -/
def HasPartitionBoundary {n : Nat} (h : Height) (b : PartitionBoundary n) : Prop :=
  ∀ k : Fin n, diff h (rightRimSide k) = b.lambda.part k ∧
    diff h (bottomRimSide k) = b.mu.part k ∧ diff h (leftRimSide k) = b.nu.part k

theorem hasPartitionBoundary_iff {n : Nat} {h : Height} {b : PartitionBoundary n} :
    HasPartitionBoundary h b ↔ boundaryOf n h = b.flux := by
  constructor
  · intro boundary
    funext e he
    rcases rimSide_cases he with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact (boundary k).1.trans (b.flux_on_sides k).1.symm
    · exact (boundary k).2.1.trans (b.flux_on_sides k).2.1.symm
    · exact (boundary k).2.2.trans (b.flux_on_sides k).2.2.symm
  · intro eq k
    have right := (b.flux_on_sides k).1
    have bottom := (b.flux_on_sides k).2.1
    have left := (b.flux_on_sides k).2.2
    rw [← eq] at right bottom left
    exact ⟨right,bottom,left⟩

theorem HasPartitionBoundary.scale {n : Nat} {h : Height} {b : PartitionBoundary n}
    (boundary : HasPartitionBoundary h b) (t : Nat) :
    HasPartitionBoundary (scaled t h) (b.scale t) := by
  intro k
  have onSide (e : Segment) : diff (scaled t h) e = (t : Int) * diff h e := by
    simp only [diff, scaled, Int.mul_sub]
  obtain ⟨right,bottom,left⟩ := boundary k
  simp [onSide, right, bottom, left, PartitionBoundary.scale, Partition.scale, Int.natCast_mul]

/-- The published connectedness claim is used only for the concrete,
capacity-achieving flow graph with partition boundary. -/
def BIConnected : Prop :=
  ∀ n : Nat, 0 < n → ∀ b : PartitionBoundary n, FlowConnected n b.flux

theorem fullConnected_of_BI {n m t} {b : PartitionBoundary n}
    (published : BIConnected) (boundary : HasPartitionBoundary (scaled t m) b) :
    FullConnected n m t := by
  apply fullConnected_of_flowConnected
  cases n with
  | zero => exact flowConnected_zero _
  | succ n =>
    rw [hasPartitionBoundary_iff.mp boundary]
    exact published _ (Nat.zero_lt_succ n) b

theorem fullConnected_all_scales_of_BI {n m} {b : PartitionBoundary n}
    (published : BIConnected) (boundary : HasPartitionBoundary m b) :
    ∀ t : Nat, FullConnected n m t :=
  fun t => fullConnected_of_BI published (boundary.scale t)

theorem positive_scales_indexed_of_BI {n m d} {b : PartitionBoundary n}
    (published : BIConnected) (boundary : HasPartitionBoundary m b)
    (feasible : Feasible n m) (plus : Feasible n (fun p => m p + d p))
    (minus : Feasible n (fun p => m p - d p))
    (rim : ∀ p, ¬ Interior n p → d p = 0) (nonzero : d ≠ fun _ => 0)
    (three : ThreeHivesAtOne n m d) (t : Nat) (positive : 0 < t) :
    ∃ point : Fin (2 * t + 1) → Fiber n m t,
      (∀ i, (point i).val = affineHeight t m d ((i.val : Int) - t)) ∧
      (∀ i j, point i = point j → i = j) ∧ ∀ y, ∃ i, point i = y :=
  positive_scales_indexed feasible plus minus rim nonzero three
    (fun s _ => fullConnected_all_scales_of_BI published boundary s) t positive

end HiveFlowTransport

#print axioms HiveFlowTransport.ClosedFlow.ext
#print axioms HiveFlowTransport.flowSlack_eq_rh
#print axioms HiveFlowTransport.gradient_value
#print axioms HiveFlowTransport.integrate_origin
#print axioms HiveFlowTransport.integrate_realizes
#print axioms HiveFlowTransport.board_height_unique
#print axioms HiveFlowTransport.IntegralHiveFlow.ext
#print axioms HiveFlowTransport.labelsOf_diff
#print axioms HiveFlowTransport.labelsOf_boundary
#print axioms HiveFlowTransport.ofFiber_toFiber
#print axioms HiveFlowTransport.toFiber_ofFiber
#print axioms HiveFlowTransport.toFiber_bijective
#print axioms HiveFlowTransport.upright_face_on_board
#print axioms HiveFlowTransport.inverted_face_off_board_iff
#print axioms HiveFlowTransport.HalfArc.reverse_endpoints
#print axioms HiveFlowTransport.HalfFlow.net_reverse
#print axioms HiveFlowTransport.HalfFlow.reduced_recovers_net
#print axioms HiveFlowTransport.HalfFlow.reduced_unique
#print axioms HiveFlowTransport.ClosedFlow.compress_halves
#print axioms HiveFlowTransport.HalfFlow.halves_compress
#print axioms HiveFlowTransport.HalfHiveFlow.toHalfHive_toFlow
#print axioms HiveFlowTransport.IntegralHiveFlow.toFlow_toHalfHive
#print axioms HiveFlowTransport.halfHiveToFiber_bijective
#print axioms HiveFlowTransport.ClosedFlow.intoUpright_eq_net
#print axioms HiveFlowTransport.ClosedFlow.exterior_eq_neg_upright
#print axioms HiveFlowTransport.attachment_upright
#print axioms HiveFlowTransport.attachment_rim
#print axioms HiveFlowTransport.cycleNet_plus
#print axioms HiveFlowTransport.cycleNet_minus
#print axioms HiveFlowTransport.cycleNet_reverse
#print axioms HiveFlowTransport.cycle_uses_internal_midpoint
#print axioms HiveFlowTransport.cycle_half_arcs
#print axioms HiveFlowTransport.cycleNet_nonzero
#print axioms HiveFlowTransport.sourceStep_ne
#print axioms HiveFlowTransport.exterior_difference_zero
#print axioms HiveFlowTransport.cycleDifference_iff
#print axioms HiveFlowTransport.cycleDifference_throughputs
#print axioms HiveFlowTransport.cycleDifference_label_step
#print axioms HiveFlowTransport.cycleDifference_secure
#print axioms HiveFlowTransport.halfArc_cycle_transport
#print axioms HiveFlowTransport.sourceStep_secure
#print axioms HiveFlowTransport.secureStep_source
#print axioms HiveFlowTransport.sourceStep_iff_secureStep
#print axioms HiveFlowTransport.flowConnected_zero
#print axioms HiveFlowTransport.fullConnected_of_flowConnected
#print axioms HiveFlowTransport.rightRimSide_on_rim
#print axioms HiveFlowTransport.leftRimSide_on_rim
#print axioms HiveFlowTransport.bottomRimSide_on_rim
#print axioms HiveFlowTransport.rimSide_cases
#print axioms HiveFlowTransport.ClosedFlow.rim_balance
#print axioms HiveFlowTransport.Partition.atIndex_scale
#print axioms HiveFlowTransport.Partition.size_scale
#print axioms HiveFlowTransport.PartitionBoundary.flux_on_sides
#print axioms HiveFlowTransport.partition_capacity_iff
#print axioms HiveFlowTransport.hasPartitionBoundary_iff
#print axioms HiveFlowTransport.HasPartitionBoundary.scale
#print axioms HiveFlowTransport.fullConnected_of_BI
#print axioms HiveFlowTransport.fullConnected_all_scales_of_BI
#print axioms HiveFlowTransport.positive_scales_indexed_of_BI
#print axioms HiveFlowTransport.gradient
#print axioms HiveFlowTransport.integrate
#print axioms HiveFlowTransport.toFiber
#print axioms HiveFlowTransport.ofFiber
#print axioms HiveFlowTransport.HalfFlow.net
#print axioms HiveFlowTransport.HalfFlow.reduced
#print axioms HiveFlowTransport.IntegralHiveFlow
#print axioms HiveFlowTransport.HalfHiveFlow
#print axioms HiveFlowTransport.HalfHiveFlow.toFlow
#print axioms HiveFlowTransport.IntegralHiveFlow.toHalfHive
#print axioms HiveFlowTransport.halfHiveToFiber
#print axioms HiveFlowTransport.cycleNet
#print axioms HiveFlowTransport.SourceStep
#print axioms HiveFlowTransport.FlowConnected
#print axioms HiveFlowTransport.PartitionBoundary.flux
#print axioms HiveFlowTransport.BIConnected
