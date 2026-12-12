import Std

/-! Local shortening certificate. All coordinates and all slacks are integral.
The original snapshot's Shortening.lean is checked separately by reproductie.ps1. -/
namespace HiveLocal

inductive Dir where
  | d0 | d1 | d2 | d3 | d4 | d5
  deriving DecidableEq, Repr
open Dir

def next : Dir → Dir
  | d0 => d1 | d1 => d2 | d2 => d3 | d3 => d4 | d4 => d5 | d5 => d0

def prev : Dir → Dir
  | d0 => d5 | d1 => d0 | d2 => d1 | d3 => d2 | d4 => d3 | d5 => d4

def mirror : Dir → Dir
  | d0 => d0 | d1 => d5 | d2 => d4 | d3 => d3 | d4 => d2 | d5 => d1

def bit (a : Bool) : Int := if a then 1 else 0

def slack (x y t b : Int) := x + y - t - b

def radial (x : Int) (v : Dir → Int) (i : Dir) :=
  slack x (v i) (v (prev i)) (v (next i))

theorem radial_identity (x : Int) (v : Dir → Int) :
    radial x v d0 + radial x v d1 = radial x v d3 + radial x v d4 := by
  simp [radial, slack, next, prev]
  omega

theorem radial_mirror (x : Int) (v : Dir → Int) (i : Dir) :
    radial x (v ∘ mirror) i = radial x v (mirror i) := by
  cases i <;> simp [radial, slack, prev, next, mirror] <;> omega

/-- At a feasible hive, a direction preserves the inequality for some
positive step iff it is nonnegative on a flat rhombus. -/
def Pres (s change : Int) : Prop := s = 0 → 0 ≤ change
def Bad (s change : Int) : Prop := s = 1 ∧ change = -2

/-- Multiplying H + u/2 by two avoids rational arithmetic. The same step
works on every bit rhombus of an integral hive. -/
theorem preserving_half_step (s : Int) (hs : 0 ≤ s) (x y t b : Bool) :
    Pres s (slack (bit x) (bit y) (bit t) (bit b)) ↔
      0 ≤ 2*s + slack (bit x) (bit y) (bit t) (bit b) := by
  cases x <;> cases y <;> cases t <;> cases b <;> simp [Pres, slack, bit] <;> omega

theorem insecure_iff_bad (s : Int) (hs : 0 ≤ s) (x y t b : Bool)
    (hp : Pres s (slack (bit x) (bit y) (bit t) (bit b))) :
    s + slack (bit x) (bit y) (bit t) (bit b) < 0 ↔
      s = 1 ∧ x = false ∧ y = false ∧ t = true ∧ b = true := by
  cases x <;> cases y <;> cases t <;> cases b <;> simp_all [Pres, slack, bit] <;> omega

/-- The kept side is based at X. Only the bit of Y (direction 0)
changes among the six neighbors. -/
def ring (y a b c : Bool) : Dir → Int
  | d0 => bit y | d1 => 1 | d2 => bit a | d3 => bit b | d4 => bit c | d5 => 1

def oldChange (a b c : Bool) := radial 0 (ring false a b c)
def cutChange (a b c : Bool) := radial 0 (ring true a b c)

def Top (s : Dir → Int) (a : Bool) := s d1 = 0 ∧ a = true
def Bottom (s : Dir → Int) (c : Bool) := s d5 = 0 ∧ c = true

/-- Across YT and YB both obtuse labels are one. The tips are arbitrary bits. -/
theorem both_obtuse_one (s : Int) (t b : Bool) : Pres s (slack 1 1 (bit t) (bit b)) := by
  cases t <;> cases b <;> simp [Pres, slack, bit]

/-- All five exceptional rhombi: XY, XT, XB, YT, YB. -/
theorem five_rhombi_obstruction (s : Dir → Int) (h0 : s d0 = 1) (a b c : Bool)
    (sYT sYB : Int) (t₁ b₁ t₂ b₂ : Bool) :
    ¬ (Pres (s d0) (cutChange a b c d0) ∧ Pres (s d1) (cutChange a b c d1) ∧
       Pres (s d5) (cutChange a b c d5) ∧ Pres sYT (slack 1 1 (bit t₁) (bit b₁)) ∧
       Pres sYB (slack 1 1 (bit t₂) (bit b₂))) ↔ Top s a ∨ Bottom s c := by
  simp only [both_obtuse_one, and_true]
  cases a <;> cases c <;> simp [Pres, Top, Bottom, cutChange, radial, slack,
    ring, next, prev, bit, h0] <;> omega

/-- The four rows, keeping the impossible equal-bit cases visible. -/
def Table (s₃ s₄ δ₃ δ₄ : Int) (b c : Bool) : Prop :=
  match b,c with
  | false,false | true,true => False
  | false,true => δ₃ = -2 ∧ δ₄ = 0 ∧ Bad s₃ δ₃ ∧ s₄ = 0
  | true,false => δ₃ = 0 ∧ δ₄ = -2 ∧ s₃ = 0 ∧ Bad s₄ δ₄

theorem top_table (x : Int) (v : Dir → Int) (a b c : Bool)
    (h0 : radial x v d0 = 1) (ht : Top (radial x v) a)
    (hs : ∀ i, 0 ≤ radial x v i)
    (hp : ∀ i, Pres (radial x v i) (oldChange a b c i)) :
    Table (radial x v d3) (radial x v d4) (oldChange a b c d3) (oldChange a b c d4) b c := by
  obtain ⟨h1,rfl⟩ := ht
  have hid := radial_identity x v
  have h3 := hp d3
  have h4 := hp d4
  have n3 := hs d3
  have n4 := hs d4
  cases b <;> cases c <;>
    simp [Table, Bad, Pres, oldChange, radial, slack, ring, prev, next, bit] at h3 h4 ⊢ <;>
    simp [radial, slack, prev, next] at hid h0 h1 n3 n4 <;> omega

theorem old_mirror (a b c : Bool) (i : Dir) :
    oldChange c b a i = oldChange a b c (mirror i) := by
  cases i <;> simp [oldChange, radial, slack, mirror, ring, prev, next] <;> omega

theorem bottom_table (x : Int) (v : Dir → Int) (a b c : Bool)
    (h0 : radial x v d0 = 1) (hb : Bottom (radial x v) c)
    (hs : ∀ i, 0 ≤ radial x v i)
    (hp : ∀ i, Pres (radial x v i) (oldChange a b c i)) :
    Table (radial x v d3) (radial x v d2) (oldChange a b c d3) (oldChange a b c d2) b a := by
  have th := top_table x (v ∘ mirror) c b a
  simpa only [radial_mirror, old_mirror a b c d3, old_mirror a b c d4, mirror] using
    th (by simpa only [radial_mirror, mirror] using h0)
       ⟨by simpa only [radial_mirror, mirror] using hb.1, hb.2⟩
       (fun i => by simpa only [radial_mirror] using hs (mirror i))
       (fun i => by rw [radial_mirror, old_mirror]; exact hp (mirror i))

theorem certified_successor (x : Int) (v : Dir → Int) (a b c : Bool)
    (h0 : radial x v d0 = 1) (blocked : Top (radial x v) a ∨ Bottom (radial x v) c)
    (hs : ∀ i, 0 ≤ radial x v i)
    (hp : ∀ i, Pres (radial x v i) (oldChange a b c i)) :
    ∃ i, (i = d2 ∨ i = d3 ∨ i = d4) ∧ i ≠ d0 ∧ Bad (radial x v i) (oldChange a b c i) := by
  rcases blocked with ht | hb
  · have h := top_table x v a b c h0 ht hs hp
    cases b <;> cases c <;> simp [Table] at h
    · exact ⟨d3, by decide, by decide, h.2.2.1⟩
    · exact ⟨d4, by decide, by decide, h.2.2.2⟩
  · have h := bottom_table x v a b c h0 hb hs hp
    cases b <;> cases a <;> simp [Table] at h
    · exact ⟨d3, by decide, by decide, h.2.2.1⟩
    · exact ⟨d2, by decide, by decide, h.2.2.2⟩


/-! Walks, triangular coordinates and a discrete planar separation proof. -/
inductive Walk {V : Type} (R : V → V → Prop) : V → V → Type where
  | nil (p) : Walk R p p
  | cons {p q z} (edge : R p q) (tail : Walk R q z) : Walk R p z

namespace Walk
variable {V : Type} {R S : V → V → Prop} {p q z : V}

def map (f : ∀ {i j}, R i j → S i j) : {p q : V} → Walk R p q → Walk S p q
  | _, _, .nil _ => .nil _
  | _, _, .cons e w => .cons (f e) (w.map f)

def append : {p q : V} → Walk R p q → Walk R q z → Walk R p z
  | _, _, .nil _, w => w
  | _, _, .cons e w, v => .cons e (w.append v)

def sum (f : V → V → Int) : {p q : V} → Walk R p q → Int
  | _, _, .nil _ => 0
  | _, _, .cons (p := a) (q := b) _ w => f a b + w.sum f

theorem sum_zero (f : V → V → Int) (w : Walk R p q)
    (h : ∀ {a b}, R a b → f a b = 0) : w.sum f = 0 := by
  induction w with
  | nil => rfl
  | cons e _ ih => simp [sum, h e, ih]

theorem constant_on {β : Sort _} (f : V → β) (w : Walk R p q)
    (h : ∀ {a b}, R a b → f a = f b) : f p = f q := by
  induction w with
  | nil => rfl
  | cons e _ ih => exact (h e).trans ih

end Walk

def SameEdge {V : Type} (x y p q : V) := (p = x ∧ q = y) ∨ (p = y ∧ q = x)
def Deleted {V : Type} (R : V → V → Prop) (x y p q : V) := R p q ∧ ¬ SameEdge x y p q
def Bridge {V : Type} (R : V → V → Prop) (x y : V) :=
  R x y ∧ ¬ Nonempty (Walk (Deleted R x y) x y)

abbrev Pt := Int × Int

def neighbor (p : Pt) : Dir → Pt
  | d0 => (p.1+1,p.2) | d1 => (p.1,p.2+1) | d2 => (p.1-1,p.2+1)
  | d3 => (p.1-1,p.2) | d4 => (p.1,p.2-1) | d5 => (p.1+1,p.2-1)

def Adj (p q : Pt) := ∃ i, q = neighbor p i
def Colored (u : Pt → Bool) (color : Bool) (p q : Pt) :=
  Adj p q ∧ u p = color ∧ u q = color

inductive Axis where | east | north | diag deriving DecidableEq, Repr
open Axis

/-- East and north start at the square's lower left corner. Its diagonal
runs from lower right to upper left. -/
structure Segment where
  base : Pt
  axis : Axis
  deriving DecidableEq, Repr

namespace Segment
def src (e : Segment) : Pt :=
  match e.axis with
  | east | north => e.base
  | diag => neighbor e.base d0
def dst (e : Segment) : Pt :=
  match e.axis with
  | east => neighbor e.base d0
  | north | diag => neighbor e.base d1

/-- Tip in the plus face and tip in the minus face, respectively. -/
def tips (e : Segment) : Pt × Pt :=
  let (i,j) := e.base
  match e.axis with
  | east => ((i,j+1),(i+1,j-1))
  | north => ((i-1,j+1),(i+1,j))
  | diag => ((i,j),(i+1,j+1))

theorem adjacent (e : Segment) : Adj e.src e.dst := by
  obtain ⟨⟨i,j⟩,k⟩ := e
  cases k
  · exact ⟨d0, rfl⟩
  · exact ⟨d1, rfl⟩
  · exact ⟨d2, by simp [src, dst, neighbor]⟩

theorem distinct (e : Segment) : e.src ≠ e.dst := by
  obtain ⟨⟨i,j⟩,k⟩ := e
  cases k <;> simp [src, dst, neighbor] <;> omega

end Segment

/-- A face is the lower-left or upper-right triangle in a lattice square. -/
structure Face where
  i : Int
  j : Int
  upper : Bool
  deriving DecidableEq

def plusFace (e : Segment) : Face :=
  let (i,j) := e.base
  match e.axis with
  | east | diag => ⟨i,j,false⟩
  | north => ⟨i-1,j,true⟩

def minusFace (e : Segment) : Face :=
  let (i,j) := e.base
  match e.axis with
  | east => ⟨i,j-1,true⟩
  | north => ⟨i,j,false⟩
  | diag => ⟨i,j,true⟩

/-- An upward step crosses the rightward ray through this triangle exactly
when its lower (lower-left triangle) or upper (upper-right triangle) end
has x-coordinate strictly larger than the square's left coordinate. -/
def upCross (f : Face) (p q : Pt) : Int :=
  if p.2 = f.j ∧ q.2 = f.j + 1 ∧ f.i < (if f.upper then q.1 else p.1) then 1 else 0

def crossing (f : Face) (p q : Pt) := upCross f p q - upCross f q p

def traversal (e : Segment) (p q : Pt) : Int :=
  (if p = e.src ∧ q = e.dst then 1 else 0) -
  (if q = e.src ∧ p = e.dst then 1 else 0)

def rowTerm (e : Segment) (p : Pt) : Int :=
  if e.axis = east ∧ p.2 = e.base.2 ∧ e.base.1 < p.1 then 1 else 0

/-- Discrete crossing identity. Only the horizontal edge contributes the
endpoint correction; it telescopes on a closed walk. -/
theorem crossing_difference (e : Segment) (p q : Pt) (ha : Adj p q) :
    crossing (plusFace e) p q - crossing (minusFace e) p q =
      traversal e p q + rowTerm e p - rowTerm e q := by
  obtain ⟨⟨i,j⟩,k⟩ := e
  obtain ⟨s,t⟩ := p
  obtain ⟨d,rfl⟩ := ha
  cases k <;> cases d <;>
    simp (disch := omega) [plusFace, minusFace, crossing, upCross, traversal, rowTerm,
      Segment.src, Segment.dst, neighbor, Prod.mk.injEq, if_pos, if_neg] <;>
    (repeat' split) <;> omega


def winding {R : Pt → Pt → Prop} {p q : Pt} (w : Walk R p q) (f : Face) :=
  w.sum (crossing f)

theorem walk_jump {R : Pt → Pt → Prop} (ha : ∀ {p q}, R p q → Adj p q)
    {p q : Pt} (w : Walk R p q) (e : Segment) :
    winding w (plusFace e) - winding w (minusFace e) =
      w.sum (traversal e) + rowTerm e p - rowTerm e q := by
  induction w with
  | nil => simp [winding, Walk.sum]
  | cons h w ih =>
    have step := crossing_difference e _ _ (ha h)
    simp only [winding, Walk.sum] at ih ⊢
    omega

theorem traversal_avoids (e : Segment) {p q : Pt} (h : ¬ SameEdge e.src e.dst p q) :
    traversal e p q = 0 := by
  have h₁ : ¬ (p = e.src ∧ q = e.dst) := fun h' => h (Or.inl h')
  have h₂ : ¬ (q = e.src ∧ p = e.dst) := fun h' => h (Or.inr ⟨h'.2,h'.1⟩)
  simp [traversal,h₁,h₂]

def incident (p : Pt) : Dir → Segment
  | d0 => ⟨p,east⟩ | d1 => ⟨p,north⟩
  | d2 => ⟨(p.1-1,p.2),diag⟩ | d3 => ⟨(p.1-1,p.2),east⟩
  | d4 => ⟨(p.1,p.2-1),north⟩ | d5 => ⟨(p.1,p.2-1),diag⟩

/-- The triangle between direction d and its cyclic successor. -/
def sector (p : Pt) : Dir → Face
  | d0 => ⟨p.1,p.2,false⟩ | d1 => ⟨p.1-1,p.2,true⟩
  | d2 => ⟨p.1-1,p.2,false⟩ | d3 => ⟨p.1-1,p.2-1,true⟩
  | d4 => ⟨p.1,p.2-1,false⟩ | d5 => ⟨p.1,p.2-1,true⟩

theorem incident_at (p : Pt) (d : Dir) :
    (incident p d).src = p ∨ (incident p d).dst = p := by
  obtain ⟨i,j⟩ := p
  cases d <;> simp [incident, Segment.src, Segment.dst, neighbor]

theorem sectors_agree {F : Face → Int} (p : Pt)
    (h : ∀ d, F (plusFace (incident p d)) = F (minusFace (incident p d))) (d : Dir) :
    F (sector p d) = F (sector p d0) := by
  have h₀ := h d0
  have h₁ := h d1
  have h₂ := h d2
  have h₃ := h d3
  have h₄ := h d4
  cases d <;> simp [plusFace, minusFace, sector, incident] at * <;> omega

theorem shared_sector (p : Pt) (d : Dir) :
    sector p d = sector (neighbor p d) (next (next d)) := by
  cases d <;> simp [sector, neighbor, next]

theorem tip_sectors (e : Segment) :
    (∃ i, plusFace e = sector e.tips.1 i) ∧ (∃ j, minusFace e = sector e.tips.2 j) := by
  obtain ⟨⟨i,j⟩,k⟩ := e
  cases k
  · exact ⟨⟨d4, by simp [plusFace, Segment.tips, sector]⟩,
           ⟨d1, by simp [minusFace, Segment.tips, sector]⟩⟩
  · exact ⟨⟨d5, by simp [plusFace, Segment.tips, sector]⟩,
           ⟨d2, by simp [minusFace, Segment.tips, sector]⟩⟩
  · exact ⟨⟨d0, rfl⟩, ⟨d3, by simp [minusFace, Segment.tips, sector]⟩⟩

/-- A closed zero walk has constant winding on all faces incident to a one. -/
theorem one_star {u : Pt → Bool} {z : Pt} (w : Walk (Colored u false) z z)
    (p : Pt) (hp : u p = true) (d : Dir) : winding w (sector p d) = winding w (sector p d0) := by
  apply sectors_agree
  intro i
  let e := incident p i
  have h := walk_jump (R := Colored u false) (fun h => h.1) w e
  have hz : w.sum (traversal e) = 0 := by
    apply Walk.sum_zero
    intro a b hab
    apply traversal_avoids
    intro hit
    rcases incident_at p i with he | he <;>
      rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp_all [e, Colored]
  change winding w (plusFace e) = winding w (minusFace e)
  omega

theorem one_path_equal {u : Pt → Bool} {z t b : Pt} (w : Walk (Colored u false) z z)
    (ones : Walk (Colored u true) t b) :
    winding w (sector t d0) = winding w (sector b d0) := by
  apply ones.constant_on (fun p => winding w (sector p d0))
  intro p q hpq
  obtain ⟨⟨i,rfl⟩,hp,hq⟩ := hpq
  exact (one_star w p hp i).symm.trans
    ((congrArg (winding w) (shared_sector p i)).trans (one_star w _ hq _))

theorem Walk.sum_map {V : Type} {R S : V → V → Prop} {p q : V}
    (f : ∀ {a b}, R a b → S a b) (w : Walk R p q) (g : V → V → Int) :
    (w.map f).sum g = w.sum g := by
  induction w with
  | nil => rfl
  | cons h w ih => simp [Walk.map, Walk.sum, ih]

/-- A bypass plus the reversed edge would have net traversal minus one. -/
theorem bridge_of_equal_windings (u : Pt → Bool) (e : Segment)
    (hx : u e.src = false) (hy : u e.dst = false)
    (equal_faces : ∀ {z} (w : Walk (Colored u false) z z),
      winding w (plusFace e) = winding w (minusFace e)) :
    Bridge (Colored u false) e.src e.dst := by
  refine ⟨⟨e.adjacent,hx,hy⟩, ?_⟩
  rintro ⟨bypass⟩
  let embed : ∀ {a b}, Deleted (Colored u false) e.src e.dst a b → Colored u false a b :=
    fun h => h.1
  have back : Adj e.dst e.src := by
    obtain ⟨⟨i,j⟩,k⟩ := e
    cases k
    · exact ⟨d3, by simp [Segment.src, Segment.dst, neighbor]⟩
    · exact ⟨d4, by simp [Segment.src, Segment.dst, neighbor]⟩
    · exact ⟨d5, by simp [Segment.src, Segment.dst, neighbor]⟩
  let loop : Walk (Colored u false) e.dst e.dst :=
    .cons ⟨back,hy,hx⟩ (bypass.map embed)
  have noHit : bypass.sum (traversal e) = 0 := Walk.sum_zero _ _ (fun h => traversal_avoids e h.2)
  have net : loop.sum (traversal e) = -1 := by
    simp [loop, Walk.sum, Walk.sum_map, noHit, traversal, Ne.symm e.distinct, e.distinct]
  have equal := equal_faces loop
  have jump := walk_jump (R := Colored u false) (fun h => h.1) loop e
  omega

/-- Concrete triangular-lattice bridge. Only a one path between these two
tips is needed. No Jordan theorem, acyclicity or bridge enters as input. -/
theorem tips_force_bridge (u : Pt → Bool) (e : Segment)
    (hx : u e.src = false) (hy : u e.dst = false)
    (ht : u e.tips.1 = true) (hb : u e.tips.2 = true)
    (ones : Nonempty (Walk (Colored u true) e.tips.1 e.tips.2)) :
    Bridge (Colored u false) e.src e.dst := by
  apply bridge_of_equal_windings u e hx hy
  intro z loop
  obtain ⟨oneWalk⟩ := ones
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := tip_sectors e
  have equal := (one_star loop _ ht i).trans ((one_path_equal loop oneWalk).trans
    (one_star loop _ hb j).symm)
  simpa only [hi,hj] using equal


namespace Walk
variable {V : Type} {R S : V → V → Prop} {p q z : V}

def nodes : {p q : V} → Walk R p q → List V
  | p, _, .nil _ => [p]
  | p, _, .cons _ w => p :: w.nodes

@[simp] theorem start_mem (w : Walk R p q) : p ∈ w.nodes := by
  cases w <;> simp [nodes]

theorem nodes_map (f : ∀ {a b}, R a b → S a b) (w : Walk R p q) :
    (w.map f).nodes = w.nodes := by
  induction w with
  | nil => rfl
  | cons h w ih => simp [Walk.map, nodes, ih]


theorem reach_member (w : Walk R p q) {t : V} (ht : t ∈ w.nodes) : Nonempty (Walk R p t) := by
  induction w with
  | nil => simp [nodes] at ht; subst t; exact ⟨.nil _⟩
  | cons e w ih =>
    rcases List.mem_cons.mp ht with rfl | h
    · exact ⟨.nil _⟩
    · obtain ⟨v⟩ := ih h
      exact ⟨.cons e v⟩

/-- Build a prefix with an edge restriction using only endpoints on the given walk. -/
theorem reach_member_within (w : Walk R p q) {t : V} (ht : t ∈ w.nodes)
    (f : ∀ {a b}, a ∈ w.nodes → b ∈ w.nodes → R a b → S a b) : Nonempty (Walk S p t) := by
  induction w with
  | nil => simp [nodes] at ht; subst t; exact ⟨.nil _⟩
  | cons e w ih =>
    rcases List.mem_cons.mp ht with rfl | h
    · exact ⟨.nil _⟩
    · obtain ⟨v⟩ := ih h (fun a b g => f (List.mem_cons_of_mem _ a) (List.mem_cons_of_mem _ b) g)
      exact ⟨.cons (f (by simp [nodes]) (by simp [nodes, w.start_mem]) e) v⟩

def Nonback (prior : V) : {p q : V} → Walk R p q → Prop
  | _, _, .nil _ => True
  | p, _, .cons (q := b) _ w => b ≠ prior ∧ w.Nonback p

end Walk

theorem Bridge.ne {V : Type} {R : V → V → Prop} {p q : V} (h : Bridge R p q) : p ≠ q := by
  rintro rfl
  exact h.2 ⟨.nil _⟩

/-- An undirected forest, using the equivalent deletion-of-each-edge criterion. -/
structure Forest {V : Type} (R : V → V → Prop) : Prop where
  symm : ∀ {p q}, R p q → R q p
  bridge : ∀ {p q}, R p q → Bridge R p q

theorem nonback_avoids_prior {V : Type} {R : V → V → Prop} (forest : Forest R)
    {p q prior : V} (w : Walk R p q) (incoming : R prior p) (nb : w.Nonback prior) :
    prior ∉ w.nodes := by
  induction w generalizing prior with
  | nil =>
    simp [Walk.nodes, (forest.bridge incoming).ne]
  | @cons p b z edge tail ih =>
    obtain ⟨different, nbt⟩ := nb
    have old := forest.bridge (forest.symm incoming)
    have avoids : p ∉ tail.nodes := ih edge nbt
    intro hm
    rcases List.mem_cons.mp hm with h | h
    · exact old.ne h.symm
    · obtain ⟨bypass⟩ := tail.reach_member_within (S := Deleted R p prior) h (by
        intro a b ha hb e
        refine ⟨e, ?_⟩
        rintro (⟨rfl,_⟩ | ⟨_,rfl⟩)
        · exact avoids ha
        · exact avoids hb)
      apply old.2
      refine ⟨.cons ⟨edge, ?_⟩ bypass⟩
      rintro (⟨_,h⟩ | ⟨h,_⟩)
      · exact different h
      · exact old.ne h

theorem nonback_nodup {V : Type} {R : V → V → Prop} (forest : Forest R)
    {p q prior : V} (w : Walk R p q) (incoming : R prior p) (nb : w.Nonback prior) :
    (prior :: w.nodes).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨nonback_avoids_prior forest w incoming nb, ?_⟩
  induction w generalizing prior with
  | nil => simp [Walk.nodes]
  | cons e tail ih =>
    exact List.nodup_cons.mpr ⟨nonback_avoids_prior forest tail e nb.2, ih e nb.2⟩

theorem nodup_length_le_cover {V : Type} [DecidableEq V] (l cover : List V) (hd : l.Nodup)
    (hc : ∀ a ∈ l, a ∈ cover) : l.length ≤ cover.length := by
  induction l generalizing cover with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hd
    have atCover := hc a (by simp)
    have h := ih (cover.erase a) ht (by
      intro b hb
      have ne : b ≠ a := fun e => ha (e ▸ hb)
      simpa [List.mem_erase_of_ne ne] using hc b (List.mem_cons_of_mem _ hb))
    have len := List.length_erase_of_mem atCover
    have pos : 0 < cover.length := List.length_pos_of_mem atCover
    simp only [List.length_cons]
    omega

/-- Every node counted here is in the supplied finite list; duplicates in the
cover are harmless. The first, incoming edge is included in the bound. -/
theorem finite_walk_bound {V : Type} [DecidableEq V] {R : V → V → Prop} (forest : Forest R)
    (sites : List V) (inside : ∀ {a b}, R a b → a ∈ sites ∧ b ∈ sites)
    {p q prior : V} (w : Walk R p q) (incoming : R prior p) (nb : w.Nonback prior) :
    1 + w.nodes.length ≤ sites.length := by
  have hn := nonback_nodup forest w incoming nb
  have allNodes : ∀ {a b}, (v : Walk R a b) → a ∈ sites → ∀ t ∈ v.nodes, t ∈ sites := by
    intro a b v
    induction v with
    | nil => simp [Walk.nodes]
    | cons h t ih =>
      intro h₁ s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact h₁
      · exact ih (inside h).2 s hs
  have h := nodup_length_le_cover (prior :: w.nodes) sites hn (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (inside incoming).1
    · exact allNodes w (inside incoming).2 a ha)
  simpa [Nat.add_comm] using h

/-- A terminal trace lists its actual certified transitions and the final cut. -/
inductive Ends {V : Type} (step : V → V → V → Prop) (stop : V → V → Prop) :
    V → V → Nat → Prop where
  | done {x y} : stop x y → Ends step stop x y 0
  | more {x y z n} : step x y z → Ends step stop y z n → Ends step stop x y (n+1)

theorem terminal_or_long {V : Type} {R : V → V → Prop} {step : V → V → V → Prop}
    {stop : V → V → Prop} (sound : ∀ {x y z}, step x y z → R y z ∧ z ≠ x)
    (advance : ∀ {x y}, R x y → ¬ stop x y → ∃ z, step x y z)
    (fuel : Nat) {x y : V} (e : R x y) :
    (∃ n, n ≤ fuel ∧ Ends step stop x y n) ∨
    (∃ z, ∃ w : Walk R y z, w.Nonback x ∧ w.nodes.length = fuel+2) := by
  induction fuel generalizing x y with
  | zero =>
    by_cases h : stop x y
    · exact Or.inl ⟨0, Nat.le_refl _, .done h⟩
    · obtain ⟨z,s⟩ := advance e h
      exact Or.inr ⟨z, .cons (sound s).1 (.nil _), ⟨(sound s).2, trivial⟩, rfl⟩
  | succ n ih =>
    by_cases h : stop x y
    · exact Or.inl ⟨0, Nat.zero_le _, .done h⟩
    · obtain ⟨z,s⟩ := advance e h
      rcases ih (sound s).1 with ⟨m,hm,route⟩ | ⟨t,w,nb,len⟩
      · exact Or.inl ⟨m+1,Nat.succ_le_succ hm,.more s route⟩
      · exact Or.inr ⟨t,.cons (sound s).1 w,⟨(sound s).2,nb⟩,by simp [Walk.nodes,len]⟩

theorem finite_propagation {V : Type} [DecidableEq V] {R : V → V → Prop} (forest : Forest R)
    (sites : List V) (inside : ∀ {a b}, R a b → a ∈ sites ∧ b ∈ sites)
    {step : V → V → V → Prop} {stop : V → V → Prop}
    (sound : ∀ {x y z}, step x y z → R y z ∧ z ≠ x)
    (advance : ∀ {x y}, R x y → ¬ stop x y → ∃ z, step x y z)
    {x y : V} (e : R x y) : ∃ n, n + 2 ≤ sites.length ∧ Ends step stop x y n := by
  have pos := (inside e).1
  have ne := (forest.bridge e).ne
  have two := nodup_length_le_cover [x,y] sites (by simp [ne]) (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact pos
    · simp at ha
      exact ha ▸ (inside e).2)
  simp at two
  rcases terminal_or_long (R := R) (step := step) (stop := stop) (fun s => sound s) (fun h => advance h) (sites.length-2) e with ⟨n,hn,route⟩ | ⟨z,w,nb,len⟩
  · exact ⟨n, by omega, route⟩
  · have h := finite_walk_bound forest sites inside w e nb
    omega


/-! Alternate bridge input: the actual connected trace of the bit boundary in
the planar dual. This route dispenses with the same-bit path hypothesis. -/
def BoundaryStep {Label : Type} (u : Pt → Label) (f g : Face) :=
  ∃ e : Segment, u e.src ≠ u e.dst ∧ SameEdge (plusFace e) (minusFace e) f g

def BoundaryTrace {Label : Type} (D : Pt → Prop) (u : Pt → Label) : Prop :=
  ∃ f, ∃ w : Walk (BoundaryStep u) f f, ∀ e : Segment,
    D e.src → D e.dst → u e.src ≠ u e.dst → plusFace e ∈ w.nodes ∧ minusFace e ∈ w.nodes

theorem winding_boundary_step {u : Pt → Bool} {z : Pt} (w : Walk (Colored u false) z z)
    {f g : Face} (h : BoundaryStep u f g) : winding w f = winding w g := by
  obtain ⟨e,he,hfg⟩ := h
  have noHit : w.sum (traversal e) = 0 := by
    apply Walk.sum_zero
    intro a b hab
    apply traversal_avoids
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact he (hab.2.1.trans hab.2.2.symm)
    · exact he (hab.2.2.trans hab.2.1.symm)
  have jump := walk_jump (R := Colored u false) (fun h => h.1) w e
  rcases hfg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

/-- Each triangle incident to e has a side joining e.src to its own tip. -/
theorem incident_sides (e : Segment) :
    (∃ s : Segment, SameEdge e.src e.tips.1 s.src s.dst ∧
                   (plusFace e = plusFace s ∨ plusFace e = minusFace s)) ∧
    (∃ s : Segment, SameEdge e.src e.tips.2 s.src s.dst ∧
                   (minusFace e = plusFace s ∨ minusFace e = minusFace s)) := by
  obtain ⟨⟨i,j⟩,k⟩ := e
  cases k
  · refine ⟨⟨⟨(i,j),north⟩, ?_⟩, ⟨⟨(i,j-1),diag⟩, ?_⟩⟩ <;>
      simp [SameEdge, Segment.src, Segment.dst, Segment.tips, neighbor, plusFace, minusFace]
  · refine ⟨⟨⟨(i-1,j),diag⟩, ?_⟩, ⟨⟨(i,j),east⟩, ?_⟩⟩ <;>
      simp [SameEdge, Segment.src, Segment.dst, Segment.tips, neighbor, plusFace, minusFace]
  · refine ⟨⟨⟨(i,j),east⟩, ?_⟩, ⟨⟨(i+1,j),north⟩, ?_⟩⟩ <;>
      simp [SameEdge, Segment.src, Segment.dst, Segment.tips, neighbor, plusFace, minusFace]

theorem trace_force_bridge {D : Pt → Prop} {u : Pt → Bool} (trace : BoundaryTrace D u)
    (e : Segment) (dx : D e.src) (dt : D e.tips.1) (db : D e.tips.2)
    (hx : u e.src = false) (hy : u e.dst = false)
    (ht : u e.tips.1 = true) (hb : u e.tips.2 = true) : Bridge (Colored u false) e.src e.dst := by
  obtain ⟨base,cycle,cover⟩ := trace
  apply bridge_of_equal_windings u e hx hy
  intro z w
  have atSide (tip : Pt) (dtip : D tip) (one : u tip = true)
      (f : Face) (s : Segment) (ends : SameEdge e.src tip s.src s.dst)
      (touch : f = plusFace s ∨ f = minusFace s) : winding w base = winding w f := by
    have both : D s.src ∧ D s.dst ∧ u s.src ≠ u s.dst := by
      rcases ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp_all
    have mem := cover s both.1 both.2.1 both.2.2
    have hf : f ∈ cycle.nodes := touch.elim (fun h => h ▸ mem.1) (fun h => h ▸ mem.2)
    obtain ⟨walk⟩ := cycle.reach_member hf
    exact walk.constant_on _ (fun h => winding_boundary_step w h)
  obtain ⟨⟨s,hs,fs⟩,⟨t,htt,ft⟩⟩ := incident_sides e
  exact (atSide _ dt ht _ s hs fs).symm.trans (atSide _ db hb _ t htt ft)

/-! Actual finite triangular hives, in any of the six incoming directions. -/
def Inside (n : Nat) (p : Pt) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ (n : Int)
def Interior (n : Nat) (p : Pt) : Prop := 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < (n : Int)

def DomainRhombus (D : Pt → Prop) (e : Segment) :=
  D e.src ∧ D e.dst ∧ D e.tips.1 ∧ D e.tips.2

def rh (h : Pt → Int) (e : Segment) := slack (h e.src) (h e.dst) (h e.tips.1) (h e.tips.2)
def OriginalBad (D : Pt → Prop) (h : Pt → Int) (u : Pt → Bool) (e : Segment) :=
  DomainRhombus D e ∧ Bad (rh h e) (rh (bit ∘ u) e)

theorem extreme_bits (a b c d : Bool) :
    slack (bit a) (bit b) (bit c) (bit d) = -2 ↔
      a = false ∧ b = false ∧ c = true ∧ d = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem bad_colors {D h u e} (bad : OriginalBad D h u e) :
    u e.src = false ∧ u e.dst = false ∧ u e.tips.1 = true ∧ u e.tips.2 = true :=
  (extreme_bits _ _ _ _).mp bad.2.2

def BoundaryConstant (n : Nat) (u : Pt → Bool) := ∃ k, ∀ p, Inside n p → ¬ Interior n p → u p = k

theorem bad_is_interior {n h u e} (bd : BoundaryConstant n u)
    (bad : OriginalBad (Inside n) h u e) : Interior n e.src ∧ Interior n e.dst := by
  obtain ⟨k,constant⟩ := bd
  obtain ⟨hx,hy,ht,hb⟩ := bad_colors bad
  obtain ⟨dx,dy,dt,db⟩ := bad.1
  cases k with
  | true =>
    exact ⟨Classical.byContradiction (fun hn => by have := constant _ dx hn; simp_all),
           Classical.byContradiction (fun hn => by have := constant _ dy hn; simp_all)⟩
  | false =>
    have top : Interior n e.tips.1 := Classical.byContradiction
      (fun hn => by have := constant _ dt hn; simp_all)
    have bot : Interior n e.tips.2 := Classical.byContradiction
      (fun hn => by have := constant _ db hn; simp_all)
    obtain ⟨⟨i,j⟩,k⟩ := e
    cases k <;> simp [Interior, Segment.tips, Segment.src, Segment.dst, neighbor] at top bot ⊢ <;> omega

def opposite : Dir → Dir
  | d0 => d3 | d1 => d4 | d2 => d5 | d3 => d0 | d4 => d1 | d5 => d2

theorem back_neighbor (p : Pt) (d : Dir) : neighbor (neighbor p d) (opposite d) = p := by
  obtain ⟨i,j⟩ := p
  cases d <;> simp [neighbor,opposite]

theorem back_incident (p : Pt) (d : Dir) : incident (neighbor p d) (opposite d) = incident p d := by
  obtain ⟨i,j⟩ := p
  cases d <;> simp [neighbor,opposite,incident]

theorem incident_endpoints (p : Pt) (d : Dir) :
    SameEdge (incident p d).src (incident p d).dst p (neighbor p d) := by
  obtain ⟨i,j⟩ := p
  cases d <;> simp [SameEdge, neighbor, incident, Segment.src, Segment.dst]

theorem interior_star {n : Nat} {p : Pt} (hp : Interior n p) (d : Dir) :
    DomainRhombus (Inside n) (incident p d) := by
  obtain ⟨i,j⟩ := p
  cases d <;> simp [Interior, DomainRhombus, Inside, incident,
    Segment.src, Segment.dst, Segment.tips, neighbor] at hp ⊢ <;> omega

def turn (k : Dir) : Dir → Dir
  | d0 => k | d1 => next k | d2 => next (next k) | d3 => opposite k
  | d4 => prev (prev k) | d5 => prev k

def frame (p : Pt) (k d : Dir) := neighbor p (turn k d)

theorem radial_realize (h : Pt → Int) (p : Pt) (k d : Dir) :
    radial (h p) (h ∘ frame p k) d = rh h (incident p (turn k d)) := by
  obtain ⟨i,j⟩ := p
  cases k <;> cases d <;> simp [radial, slack, frame, turn, next, prev, opposite,
    incident, neighbor, rh, Segment.src, Segment.dst, Segment.tips] <;> omega

theorem frame_injective (p : Pt) (k : Dir) {d e : Dir} (h : frame p k d = frame p k e) : d = e := by
  cases k <;> cases d <;> cases e <;> first | rfl |
    (simp [frame, turn, next, prev, opposite, neighbor] at h; omega)

def BadEdge (D : Pt → Prop) (h : Pt → Int) (u : Pt → Bool) (p q : Pt) :=
  ∃ d, q = neighbor p d ∧ OriginalBad D h u (incident p d)

theorem bad_edge_symmetric {D h u p q} (b : BadEdge D h u p q) : BadEdge D h u q p := by
  obtain ⟨d,rfl,hb⟩ := b
  exact ⟨opposite d, (back_neighbor p d).symm, by rwa [back_incident]⟩

theorem bad_edge_zero {D h u p q} (b : BadEdge D h u p q) : Colored u false p q := by
  obtain ⟨d,rfl,hb⟩ := b
  obtain ⟨hx,hy,_⟩ := bad_colors hb
  refine ⟨⟨d,rfl⟩,?_⟩
  rcases incident_endpoints p d with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨(congrArg u h₁).trans hx,(congrArg u h₂).trans hy⟩
  · exact ⟨(congrArg u h₁).trans hy,(congrArg u h₂).trans hx⟩

theorem Walk.reverse {V : Type} {R : V → V → Prop} {p q : V}
    (symm : ∀ {a b}, R a b → R b a) (w : Walk R p q) : Nonempty (Walk R q p) := by
  induction w with
  | nil => exact ⟨.nil _⟩
  | cons h t ih =>
    obtain ⟨v⟩ := ih
    exact ⟨v.append (.cons (symm h) (.nil _))⟩

theorem zero_symm {u p q} (e : Colored u false p q) : Colored u false q p := by
  obtain ⟨⟨d,rfl⟩,hp,hq⟩ := e
  exact ⟨⟨opposite d,(back_neighbor p d).symm⟩,hq,hp⟩

theorem bridge_swap {V : Type} {R : V → V → Prop} (symm : ∀ {a b}, R a b → R b a)
    {p q : V} (br : Bridge R p q) : Bridge R q p := by
  refine ⟨symm br.1, ?_⟩
  rintro ⟨w⟩
  obtain ⟨v⟩ := w.reverse (fun e => ⟨symm e.1, by
    rintro (⟨a,b⟩ | ⟨a,b⟩)
    · exact e.2 (Or.inr ⟨b,a⟩)
    · exact e.2 (Or.inl ⟨b,a⟩)⟩)
  exact br.2 ⟨v.map (fun h => ⟨h.1, fun hit => h.2 (Or.symm hit)⟩)⟩

theorem zero_bridge_of_bad {D h u} (trace : BoundaryTrace D u) {p q}
    (b : BadEdge D h u p q) : Bridge (Colored u false) p q := by
  obtain ⟨d,rfl,hb⟩ := b
  obtain ⟨hx,hy,ht,hb'⟩ := bad_colors hb
  have br := trace_force_bridge trace _ hb.1.1 hb.1.2.2.1 hb.1.2.2.2 hx hy ht hb'
  have orient {x y a b : Pt} (hs : SameEdge x y a b) (br : Bridge (Colored u false) x y) :
      Bridge (Colored u false) a b := by
    rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact br
    · exact bridge_swap zero_symm br
  exact orient (incident_endpoints p d) br

theorem bad_forest {D h u} (trace : BoundaryTrace D u) : Forest (BadEdge D h u) := by
  refine ⟨bad_edge_symmetric, fun b => ⟨b, ?_⟩⟩
  rintro ⟨w⟩
  exact (zero_bridge_of_bad trace b).2 ⟨w.map (fun h => ⟨bad_edge_zero h.1,h.2⟩)⟩


/-! The retained component and all rhombi away from the five exceptional ones. -/
def ZeroIn (D : Pt → Prop) (u : Pt → Bool) (p q : Pt) :=
  D p ∧ D q ∧ Colored u false p q

def Kept (D : Pt → Prop) (u : Pt → Bool) (x y p : Pt) :=
  u p = false ∧ Nonempty (Walk (Deleted (ZeroIn D u) x y) x p)

noncomputable def cut (D : Pt → Prop) (u : Pt → Bool) (x y p : Pt) : Bool := by
  classical
  exact if Kept D u x y p then false else true

theorem cut_false {D u x y p} : cut D u x y p = false ↔ Kept D u x y p := by
  classical
  by_cases h : Kept D u x y p <;> simp [cut,h]

theorem cut_one {D u x y p} (h : u p = true) : cut D u x y p = true := by
  classical
  simp [cut, Kept,h]

theorem cut_base {D u x y} (hx : u x = false) : cut D u x y x = false :=
  cut_false.mpr ⟨hx,⟨.nil _⟩⟩

theorem cut_across {D u x y} (br : Bridge (Colored u false) x y) : cut D u x y y = true := by
  classical
  have hn : ¬ Kept D u x y y := by
    rintro ⟨_,⟨w⟩⟩
    exact br.2 ⟨w.map (fun h => ⟨h.1.2.2,h.2⟩)⟩
  simp [cut,hn]

theorem cut_neighbor {D u x y p q} (dp : D p) (dq : D q) (adj : Adj p q)
    (kp : cut D u x y p = false) (excluded : ¬ SameEdge x y p q) :
    cut D u x y q = u q := by
  obtain ⟨up,⟨w⟩⟩ := cut_false.mp kp
  cases hq : u q with
  | true => exact cut_one hq
  | false =>
    apply cut_false.mpr
    exact ⟨hq, ⟨w.append (.cons ⟨⟨dp,dq,adj,up,hq⟩,excluded⟩ (.nil _))⟩⟩

def Contact (x y : Pt) (s : Segment) :=
  SameEdge x y s.src s.dst ∨ SameEdge x y s.src s.tips.1 ∨ SameEdge x y s.src s.tips.2 ∨
    SameEdge x y s.dst s.tips.1 ∨ SameEdge x y s.dst s.tips.2

theorem adj_symm {p q} (h : Adj p q) : Adj q p := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨opposite i,(back_neighbor p i).symm⟩

theorem rhombus_neighbors (s : Segment) :
    Adj s.src s.tips.1 ∧ Adj s.src s.tips.2 ∧ Adj s.dst s.tips.1 ∧ Adj s.dst s.tips.2 := by
  obtain ⟨⟨i,j⟩,k⟩ := s
  cases k
  · exact ⟨⟨d1,rfl⟩,⟨d5,rfl⟩,⟨d2,by simp [Segment.dst, Segment.tips, neighbor]⟩,⟨d4,rfl⟩⟩
  · exact ⟨⟨d2,rfl⟩,⟨d0,rfl⟩,⟨d3,rfl⟩,⟨d5,by simp [Segment.dst, Segment.tips, neighbor]⟩⟩
  · exact ⟨⟨d3,by simp [Segment.src, Segment.tips, neighbor]⟩,⟨d1,rfl⟩,
           ⟨d4,by simp [Segment.dst, Segment.tips, neighbor]⟩,⟨d0,rfl⟩⟩

/-- If either obtuse vertex is retained, all four bits coincide with the old
ones off the cut edge. With neither retained the two obtuse bits are one. -/
theorem off_contact_preserves {D h u x y} (s : Segment) (ds : DomainRhombus D s)
    (hp : Pres (rh h s) (rh (bit ∘ u) s)) (off : ¬ Contact x y s) :
    Pres (rh h s) (rh (bit ∘ cut D u x y) s) := by
  obtain ⟨dp,dq,dt,db⟩ := ds
  obtain ⟨a,b,c,d⟩ := rhombus_neighbors s
  have hpq : ¬ SameEdge x y s.src s.dst := fun h => off (Or.inl h)
  by_cases cp : cut D u x y s.src = false
  · have eqp := (cut_false.mp cp).1
    have eqq := cut_neighbor dp dq s.adjacent cp hpq
    have eqt := cut_neighbor dp dt a cp (fun h => off (.inr (.inl h)))
    have eqb := cut_neighbor dp db b cp (fun h => off (.inr (.inr (.inl h))))
    simpa only [rh,Function.comp_apply,cp,eqp,eqq,eqt,eqb] using hp
  · by_cases cq : cut D u x y s.dst = false
    · have eqq := (cut_false.mp cq).1
      have eqp := cut_neighbor dq dp (adj_symm s.adjacent) cq (by
        rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
        · exact hpq (.inr ⟨h₂,h₁⟩)
        · exact hpq (.inl ⟨h₂,h₁⟩))
      have eqt := cut_neighbor dq dt c cq (fun h => off (.inr (.inr (.inr (.inl h)))))
      have eqb := cut_neighbor dq db d cq (fun h => off (.inr (.inr (.inr (.inr h)))))
      simpa only [rh,Function.comp_apply,cq,eqq,eqp,eqt,eqb] using hp
    · have p₁ : cut D u x y s.src = true := by cases h : cut D u x y s.src <;> simp_all
      have q₁ : cut D u x y s.dst = true := by cases h : cut D u x y s.dst <;> simp_all
      unfold rh
      simp only [Function.comp_apply,p₁,q₁]
      exact both_obtuse_one _ _ _

/-- All orientations and translations. The last two pairs are YT and YB. -/
theorem contact_five (p : Pt) (k : Dir) (s : Segment) (hit : Contact p (frame p k d0) s) :
    s = incident p k ∨ s = incident p (turn k d1) ∨ s = incident p (turn k d5) ∨
    s = incident (frame p k d0) (turn k d2) ∨ s = incident (frame p k d0) (turn k d4) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨⟨m,n⟩,axis⟩ := s
  rcases hit with (h|h)|(h|h)|(h|h)|(h|h)|(h|h) <;>
    cases k <;> cases axis <;>
    simp [frame, turn, incident, next, prev, Segment.src, Segment.dst, Segment.tips,
      neighbor, Segment.mk.injEq] at h ⊢ <;> omega

def LocalSlacks (h : Pt → Int) (p : Pt) (k : Dir) := radial (h p) (h ∘ frame p k)

/-- All inequalities of the actual finite cut, including the boundary. -/
def Preserves (D : Pt → Prop) (h : Pt → Int) (v : Pt → Bool) :=
  ∀ s, DomainRhombus D s → Pres (rh h s) (rh (bit ∘ v) s)

structure HiveData (n : Nat) (h : Pt → Int) (u : Pt → Bool) : Prop where
  feasible : ∀ s, DomainRhombus (Inside n) s → 0 ≤ rh h s
  preserving : Preserves (Inside n) h u
  boundary : BoundaryConstant n u
  trace : BoundaryTrace (Inside n) u

/-- The two ring formulas are established for the reachability-defined cut. -/
theorem frames_of_bad {n h u p k} (H : HiveData n h u) (bad : OriginalBad (Inside n) h u (incident p k)) :
    let f := frame p k
    let a := u (f d2)
    let b := u (f d3)
    let c := u (f d4)
    let v := cut (Inside n) u p (f d0)
    Interior n p ∧ LocalSlacks h p k d0 = 1 ∧ u p = false ∧ v p = false ∧
    (bit ∘ u ∘ f) = ring false a b c ∧ (bit ∘ v ∘ f) = ring true a b c := by
  dsimp only
  let f := frame p k
  let y := f d0
  let v := cut (Inside n) u p y
  have bEdge : BadEdge (Inside n) h u p y := ⟨k,rfl,bad⟩
  have br := zero_bridge_of_bad H.trace bEdge
  have hi := bad_is_interior H.boundary bad
  have ip : Interior n p := by
    rcases incident_at p k with hs | hs
    · exact hs ▸ hi.1
    · exact hs ▸ hi.2
  have dp : Inside n p := by
    unfold Interior at ip
    unfold Inside
    omega
  have centr : LocalSlacks h p k d0 = 1 := (radial_realize h p k d0).trans bad.2.1
  have delta := (radial_realize (bit ∘ u) p k d0).trans bad.2.2
  change slack (bit (u p)) (bit (u (f d0))) (bit (u (f d5))) (bit (u (f d1))) = -2 at delta
  obtain ⟨ux,uy,ub,ut⟩ := (extreme_bits _ _ _ _).mp delta
  have vx : v p = false := cut_base ux
  have vy : v (f d0) = true := cut_across br
  have near (d : Dir) (hd : d ≠ d0) : v (f d) = u (f d) := by
    have ds := interior_star ip (turn k d)
    have dq : Inside n (f d) := by
      change Inside n (neighbor p (turn k d))
      rcases incident_endpoints p (turn k d) with ⟨_,he⟩ | ⟨_,he⟩
      · exact he.symm ▸ ds.2.1
      · exact he.symm ▸ ds.1
    apply cut_neighbor dp dq ⟨turn k d,rfl⟩ vx
    rintro (⟨_,hh⟩ | ⟨hh,_⟩)
    · exact hd (frame_injective p k hh)
    · exact br.ne hh
  refine ⟨ip,centr,ux,vx,?_,?_⟩
  · funext d
    change bit (u (f d)) = ring false (u (f d2)) (u (f d3)) (u (f d4)) d
    cases d <;> simp [ring,uy,ut,ub,bit]
  · funext d
    change bit (v (f d)) = ring true (u (f d2)) (u (f d3)) (u (f d4)) d
    cases d <;> simp [ring,vy,near _ (by decide : d1 ≠ d0),near _ (by decide : d2 ≠ d0),
      near _ (by decide : d3 ≠ d0),near _ (by decide : d4 ≠ d0),near _ (by decide : d5 ≠ d0),
      ut,ub,bit]


theorem far_endpoints (p : Pt) (k : Dir) :
    let f := frame p k
    let s := incident (f d0) (turn k d2)
    let t := incident (f d0) (turn k d4)
    SameEdge (f d0) (f d1) s.src s.dst ∧ SameEdge (f d0) (f d5) t.src t.dst := by
  obtain ⟨i,j⟩ := p
  cases k <;> simp [SameEdge, frame, turn, incident, next, prev, Segment.src, Segment.dst, neighbor]

theorem data_at_star {n h u p k} (H : HiveData n h u) (bad : OriginalBad (Inside n) h u (incident p k)) :
    let f := frame p k
    let a := u (f d2)
    let b := u (f d3)
    let c := u (f d4)
    let v := cut (Inside n) u p (f d0)
    ∀ d, 0 ≤ LocalSlacks h p k d ∧ Pres (LocalSlacks h p k d) (oldChange a b c d) ∧
      rh (bit ∘ u) (incident p (turn k d)) = oldChange a b c d ∧
      rh (bit ∘ v) (incident p (turn k d)) = cutChange a b c d := by
  dsimp only
  intro d
  obtain ⟨ip,_,ux,vx,old,cutRing⟩ := frames_of_bad H bad
  let f := frame p k
  let v := cut (Inside n) u p (f d0)
  have oldEq := (radial_realize (bit ∘ u) p k d).symm
  change rh (bit ∘ u) _ = radial (bit (u p)) (bit ∘ u ∘ f) d at oldEq
  rw [ux,old] at oldEq
  have cutEq := (radial_realize (bit ∘ v) p k d).symm
  change rh (bit ∘ v) _ = radial (bit (v p)) (bit ∘ v ∘ f) d at cutEq
  change v p = false at vx
  change (bit ∘ v ∘ f) = _ at cutRing
  rw [vx,cutRing] at cutEq
  have dom := interior_star ip (turn k d)
  have orig := H.preserving _ dom
  rw [oldEq] at orig
  rw [LocalSlacks,radial_realize]
  exact ⟨H.feasible _ dom, orig, oldEq, cutEq⟩

def BlockedAt (h : Pt → Int) (u : Pt → Bool) (p : Pt) (k : Dir) :=
  Top (LocalSlacks h p k) (u (frame p k d2)) ∨ Bottom (LocalSlacks h p k) (u (frame p k d4))

/-- The obstruction iff for *every* rhombus of the component cut. -/
theorem whole_cut_obstruction {n h u p k} (H : HiveData n h u)
    (bad : OriginalBad (Inside n) h u (incident p k)) :
    ¬ Preserves (Inside n) h (cut (Inside n) u p (frame p k d0)) ↔ BlockedAt h u p k := by
  let f := frame p k
  let v := cut (Inside n) u p (f d0)
  let s := LocalSlacks h p k
  let δ := cutChange (u (f d2)) (u (f d3)) (u (f d4))
  obtain ⟨ip,h₀,_,_,_,cutRing⟩ := frames_of_bad H bad
  have trans (d : Dir) : Pres (rh h (incident p (turn k d))) (rh (bit ∘ v) (incident p (turn k d))) ↔
      Pres (s d) (δ d) := by
    rw [← radial_realize h p k d, (data_at_star H bad d).2.2.2]
    rfl
  have equiv : Preserves (Inside n) h v ↔
      Pres (s d0) (δ d0) ∧ Pres (s d1) (δ d1) ∧ Pres (s d5) (δ d5) := by
    constructor
    · intro all
      have each (d : Dir) := (trans d).mp (all _ (interior_star ip (turn k d)))
      exact ⟨each d0,each d1,each d5⟩
    · rintro ⟨central,top,bot⟩ t dt
      have oneY : bit (v (f d0)) = 1 := congrFun cutRing d0
      have far {d : Dir} (oneTip : bit (v (f d)) = 1) (seg : Segment)
          (ends : SameEdge (f d0) (f d) seg.src seg.dst) : Pres (rh h seg) (rh (bit ∘ v) seg) := by
        have both : bit (v seg.src) = 1 ∧ bit (v seg.dst) = 1 := by
          rcases ends with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩ <;> rw [e₁,e₂] <;> exact ⟨by assumption,by assumption⟩
        unfold rh
        simp only [Function.comp_apply,both.1,both.2]
        exact both_obtuse_one _ _ _
      by_cases hit : Contact p (f d0) t
      · rcases contact_five p k t hit with rfl | rfl | rfl | rfl | rfl
        · exact (trans d0).mpr central
        · exact (trans d1).mpr top
        · exact (trans d5).mpr bot
        · exact far (d := d1) (congrFun cutRing d1) _ (far_endpoints p k).1
        · exact far (d := d5) (congrFun cutRing d5) _ (far_endpoints p k).2
      · exact off_contact_preserves t dt (H.preserving t dt) hit
  rw [show Preserves (Inside n) h (cut (Inside n) u p (frame p k d0)) ↔ _ from equiv]
  simpa only [both_obtuse_one,and_true] using
    five_rhombi_obstruction s h₀ (u (f d2)) (u (f d3)) (u (f d4)) 0 0 false false false false

/-- Directions 2,3,4 from the incoming neighbor. The next cut will retain z. -/
def CertifiedStep (n : Nat) (h : Pt → Int) (u : Pt → Bool) (y x z : Pt) :=
  ∃ k d, y = frame x k d0 ∧ z = frame x k d ∧ (d = d2 ∨ d = d3 ∨ d = d4) ∧
    BadEdge (Inside n) h u x z ∧ ¬ Preserves (Inside n) h (cut (Inside n) u x y)

def PreservingEnd (n : Nat) (h : Pt → Int) (u : Pt → Bool) (y x : Pt) :=
  Preserves (Inside n) h (cut (Inside n) u x y)

theorem step_sound {n h u x y z} (hs : CertifiedStep n h u y x z) :
    BadEdge (Inside n) h u x z ∧ z ≠ y := by
  obtain ⟨k,d,rfl,rfl,hd,bad,_⟩ := hs
  refine ⟨bad,fun eq => ?_⟩
  have e := frame_injective x k eq
  rcases hd with rfl | rfl | rfl <;> contradiction

theorem advance_cut {n h u} (H : HiveData n h u) {x y}
    (incoming : BadEdge (Inside n) h u y x) (blocked : ¬ PreservingEnd n h u y x) :
    ∃ z, CertifiedStep n h u y x z := by
  obtain ⟨k,rfl,bad⟩ := bad_edge_symmetric incoming
  let f := frame x k
  have hblock := (whole_cut_obstruction H bad).mp blocked
  have data := data_at_star H bad
  obtain ⟨ip,h₀,_⟩ := frames_of_bad H bad
  obtain ⟨d,pos,_,bd⟩ := certified_successor (h x) (h ∘ f)
    (u (f d2)) (u (f d3)) (u (f d4)) h₀ hblock (fun i => (data i).1) (fun i => (data i).2.1)
  have hslack := (radial_realize h x k d).symm.trans bd.1
  have hdelta := (data d).2.2.1.trans bd.2
  exact ⟨f d,k,d,rfl,rfl,pos,⟨turn k d,rfl,interior_star ip _,hslack,hdelta⟩,blocked⟩

/-- Explicit enumeration of just the sites of the finite triangular hive. -/
def hiveSites (n : Nat) : List Pt :=
  (List.range (n+1)).flatMap (fun i => (List.range (n-i+1)).map (fun (j : Nat) => ((i : Int),(j : Int))))

theorem mem_hiveSites {n : Nat} {p : Pt} (hp : Inside n p) : p ∈ hiveSites n := by
  obtain ⟨i,j⟩ := p
  simp only [Inside] at hp
  simp only [hiveSites,List.mem_flatMap,List.mem_range,List.mem_map]
  exact ⟨i.toNat,by omega,j.toNat,by omega,by congr 1 <;> omega⟩

theorem inside_bad_edge {n h u p q} (b : BadEdge (Inside n) h u p q) :
    p ∈ hiveSites n ∧ q ∈ hiveSites n := by
  obtain ⟨k,rfl,bad⟩ := b
  obtain ⟨hp,hq,_⟩ := bad.1
  have lift {a b x y : Pt} (hs : SameEdge a b x y) (ha : Inside n a) (hb : Inside n b) :
      x ∈ hiveSites n ∧ y ∈ hiveSites n := by
    rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨mem_hiveSites (by assumption),mem_hiveSites (by assumption)⟩
  exact lift (incident_endpoints p k) hp hq

/-- For either orientation of an actual bad edge, a preserving component cut
is reached after at most the number of sites minus two certified moves. -/
theorem hive_terminal_cut {n h u} (H : HiveData n h u) {y x}
    (incoming : BadEdge (Inside n) h u y x) :
    ∃ moves, moves + 2 ≤ (hiveSites n).length ∧
      Ends (CertifiedStep n h u) (PreservingEnd n h u) y x moves :=
  finite_propagation (bad_forest H.trace) (hiveSites n) (fun b => inside_bad_edge b)
    (step := CertifiedStep n h u) (stop := PreservingEnd n h u)
    (fun s => step_sound s) (fun e => advance_cut H e) incoming


namespace Regression

/-- Two simultaneous obstructions may certify the very same successor. -/
def doubleProfile : Dir → Int
  | d4 | d5 => -1
  | _ => 0

theorem simultaneous :
    let s := radial 0 doubleProfile
    s d0 = 1 ∧ Top s true ∧ Bottom s true ∧
    (∀ i, 0 ≤ s i ∧ Pres (s i) (oldChange true false true i)) ∧
    (∀ i, Bad (s i) (oldChange true false true i) ↔ i = d0 ∨ i = d3) := by
  refine ⟨rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,?_,?_⟩ <;> intro i <;> cases i <;>
    simp [Top, Bottom, Pres, Bad, radial, doubleProfile, prev, next, oldChange, ring, slack, bit]

/-- A side-seven hive with two isolated one tips. Its bad horizontal edge
has a five-step zero bypass around the upper tip. -/
def testBits (p : Pt) : Bool := decide (p = (2,3) ∨ p = (3,1))
def testHeight (p : Pt) := -(p.1*p.1 + p.1*p.2 + p.2*p.2)
def testEdge : Segment := ⟨(2,2),east⟩

theorem unit_slacks (s : Segment) : rh testHeight s = 1 := by
  obtain ⟨⟨i,j⟩,k⟩ := s
  cases k <;> simp [rh, testHeight, Segment.src, Segment.dst, Segment.tips, neighbor,
    slack, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub] <;> omega

theorem fixture_bad : OriginalBad (Inside 7) testHeight testBits testEdge := by
  refine ⟨?_,unit_slacks _,?_⟩
  · exact ⟨⟨by decide,by decide,by decide⟩,⟨by decide,by decide,by decide⟩,
           ⟨by decide,by decide,by decide⟩,⟨by decide,by decide,by decide⟩⟩
  · rfl

theorem fixture_preserves : Preserves (Inside 7) testHeight testBits := by
  intro s _
  rw [unit_slacks]
  intro nope
  contradiction

theorem zero_bypass : Nonempty (Walk (Deleted (ZeroIn (Inside 7) testBits)
    testEdge.src testEdge.dst) testEdge.src testEdge.dst) := by
  let R := Deleted (ZeroIn (Inside 7) testBits) testEdge.src testEdge.dst
  have step (p q : Pt) (d : Dir) (hq : q = neighbor p d) (hp : Inside 7 p)
      (hq' : Inside 7 q) (u₁ : testBits p = false) (u₂ : testBits q = false)
      (different : ¬ SameEdge testEdge.src testEdge.dst p q) : R p q :=
    ⟨⟨hp,hq',⟨d,hq⟩,u₁,u₂⟩,different⟩
  refine ⟨.cons (step (2,2) (1,3) d2 rfl ?_ ?_ rfl rfl ?_) <|
    .cons (step (1,3) (1,4) d1 rfl ?_ ?_ rfl rfl ?_) <|
    .cons (step (1,4) (2,4) d0 rfl ?_ ?_ rfl rfl ?_) <|
    .cons (step (2,4) (3,3) d5 rfl ?_ ?_ rfl rfl ?_) <|
    .cons (step (3,3) (3,2) d4 rfl ?_ ?_ rfl rfl ?_) (.nil _)⟩ <;>
    first | (unfold Inside; decide) | (unfold SameEdge; decide)

theorem disconnected_tips :
    ¬ Bridge (Colored testBits false) testEdge.src testEdge.dst ∧
    ¬ Nonempty (Walk (Colored testBits true) testEdge.tips.1 testEdge.tips.2) := by
  obtain ⟨w⟩ := zero_bypass
  have noBridge : ¬ Bridge (Colored testBits false) testEdge.src testEdge.dst :=
    fun h => h.2 ⟨w.map (fun he => ⟨he.1.2.2,he.2⟩)⟩
  exact ⟨noBridge,fun h => noBridge (tips_force_bridge testBits testEdge rfl rfl rfl rfl h)⟩

end Regression


/-! Bit normalization from a signed integral increment. The surrounding
plane is available for the constant extension of a proper hive cycle. -/
def Plane (_ : Pt) : Prop := True

def UnitDifferences (g : Pt → Int) :=
  ∀ {p q}, Adj p q → -1 ≤ g q - g p ∧ g q - g p ≤ 1

/-- Minimum of the three primal labels surrounding a dual vertex. -/
def faceFloor (g : Pt → Int) (f : Face) :=
  min (g (if f.upper then (f.i+1,f.j+1) else (f.i,f.j)))
    (min (g (f.i+1,f.j)) (g (f.i,f.j+1)))

theorem face_floor_attained (g : Pt → Int) (f : Face) : ∃ p, g p = faceFloor g f := by
  unfold faceFloor
  simp only [Int.min_def]
  (repeat' split) <;> exact ⟨_,rfl⟩

theorem floor_formula (g : Pt → Int) (e : Segment) :
    faceFloor g (plusFace e) = min (g e.src) (min (g e.dst) (g e.tips.1)) ∧
    faceFloor g (minusFace e) = min (g e.src) (min (g e.dst) (g e.tips.2)) := by
  obtain ⟨⟨i,j⟩,k⟩ := e
  cases k <;> simp [faceFloor, plusFace, minusFace, Segment.src, Segment.dst, Segment.tips, neighbor] <;> omega

theorem floor_active {g : Pt → Int} (unit : UnitDifferences g) (e : Segment) (h : g e.src ≠ g e.dst) :
    faceFloor g (plusFace e) = min (g e.src) (g e.dst) ∧
    faceFloor g (minusFace e) = min (g e.src) (g e.dst) := by
  obtain ⟨t₁,b₁,t₂,b₂⟩ := rhombus_neighbors e
  have a := unit t₁
  have b := unit t₂
  have c := unit b₁
  have d := unit b₂
  rw [(floor_formula g e).1,(floor_formula g e).2]
  omega

theorem int_spread (P : Int → Prop) (i : Int) (base : P i)
    (up : ∀ t, P t → P (t+1)) (down : ∀ t, P t → P (t-1)) (j : Int) : P j := by
  have forward (k : Nat) : P (i + (k : Int)) := by
    induction k with
    | zero => simpa using base
    | succ k ih => simpa [Int.add_assoc] using up _ ih
  have backward (k : Nat) : P (i - (k : Int)) := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      have hh := down _ ih
      rw [show i - ((k+1 : Nat) : Int) = i - (k : Int) - 1 by omega]
      exact hh
  by_cases h : i ≤ j
  · have eq : i + ((j-i).toNat : Int) = j := by omega
    exact eq ▸ forward (j-i).toNat
  · have eq : i - ((i-j).toNat : Int) = j := by omega
    exact eq ▸ backward (i-j).toNat

theorem plane_spread (P : Pt → Prop) (seed : Pt) (base : P seed)
    (step : ∀ {p q}, Adj p q → P p → P q) (q : Pt) : P q := by
  have row := int_spread (fun i => P (i,seed.2)) seed.1 base
    (fun _ hp => step ⟨d0,rfl⟩ hp) (fun _ hp => step ⟨d3,rfl⟩ hp) q.1
  exact int_spread (fun j => P (q.1,j)) seed.2 row
    (fun _ hp => step ⟨d1,rfl⟩ hp) (fun _ hp => step ⟨d4,rfl⟩ hp) q.2

theorem normalize_trace (g : Pt → Int) (unit : UnitDifferences g) (trace : BoundaryTrace Plane g) :
    ∃ m u, (∀ p, g p = m + bit (u p)) ∧ BoundaryTrace Plane u := by
  obtain ⟨base,cycle,cover⟩ := trace
  let m := faceFloor g base
  have floor_step {f k} (edge : BoundaryStep g f k) : faceFloor g f = faceFloor g k := by
    obtain ⟨e,he,hfg⟩ := edge
    have hh := floor_active unit e he
    rcases hfg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  have range_edge (e : Segment) (ne : g e.src ≠ g e.dst) :
      (g e.src = m ∨ g e.src = m+1) ∧ (g e.dst = m ∨ g e.dst = m+1) := by
    obtain ⟨path⟩ := cycle.reach_member (cover e trivial trivial ne).1
    have hm : m = faceFloor g (plusFace e) := path.constant_on _ (fun h => floor_step h)
    have ht := floor_active unit e ne
    have hu := unit e.adjacent
    omega
  obtain ⟨p,hp⟩ := face_floor_attained g base
  have values := plane_spread (fun q => g q = m ∨ g q = m+1) p (Or.inl hp) (by
    intro a b hab ha
    by_cases same : g a = g b
    · simpa only [← same] using ha
    · obtain ⟨k,rfl⟩ := hab
      let e := incident a k
      obtain h | h := incident_endpoints a k
      · have diff : g e.src ≠ g e.dst := fun h' => same
          ((congrArg g h.1).trans (h'.trans (congrArg g h.2).symm))
        exact h.2.symm ▸ (range_edge e diff).2
      · have diff : g e.src ≠ g e.dst := fun h' => same
          ((congrArg g h.1).trans (h'.symm.trans (congrArg g h.2).symm))
        exact h.2.symm ▸ (range_edge e diff).1)
  let u := fun p => decide (g p = m+1)
  have normalized (p : Pt) : g p = m + bit (u p) := by
    rcases values p with ha | ha <;> simp [u,bit,ha,show m ≠ m+1 by omega]
  have change (p q : Pt) : g p = g q ↔ u p = u q := by
    constructor
    · intro h
      simp only [u,h]
    · intro h
      rw [normalized p,normalized q,h]
  have convertStep {f k} : BoundaryStep g f k → BoundaryStep u f k := by
    rintro ⟨e,ne,h⟩
    exact ⟨e,fun eq => ne ((change _ _).mpr eq),h⟩
  refine ⟨m,u,normalized,base,cycle.map (fun h => convertStep h),?_⟩
  intro e dx dy ne
  rw [Walk.nodes_map]
  exact cover e dx dy (fun eq => ne ((change _ _).mp eq))

/-! A simple directed cycle of the suppressed honeycomb, exactly as a finite
cyclic sequence of distinct triangular faces. The sign convention counts a
crossing from the minus face to the plus face positively. -/
def cyclicNext {m : Nat} (i : Fin m) : Fin m :=
  if h : i.val+1 < m then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

def DualAdjacent (f g : Face) := ∃ e : Segment, SameEdge (plusFace e) (minusFace e) f g

structure ProjectedCycle where
  length : Nat
  three : 3 ≤ length
  face : Fin length → Face
  simple : ∀ {i j}, face i = face j → i = j
  joined : ∀ i, DualAdjacent (face i) (face (cyclicNext i))

namespace ProjectedCycle
def seen (C : ProjectedCycle) (f g : Face) := ∃ i, f = C.face i ∧ g = C.face (cyclicNext i)

theorem no_reverse (C : ProjectedCycle) {f g : Face} (fg : C.seen f g) : ¬ C.seen g f := by
  obtain ⟨i,rfl,rfl⟩ := fg
  rintro ⟨j,h₁,h₂⟩
  have e₁ := congrArg Fin.val (C.simple h₁)
  have e₂ := congrArg Fin.val (C.simple h₂)
  have three := C.three
  have ilt := i.isLt
  have jlt := j.isLt
  simp only [cyclicNext] at e₁ e₂
  split at e₁ <;> split at e₂ <;> simp only at e₁ e₂ <;> omega

instance decidableSeen (C : ProjectedCycle) (f g : Face) : Decidable (C.seen f g) :=
  decidable_of_iff (∃ j : Nat, ∃ h : j < C.length, f = C.face ⟨j,h⟩ ∧ g = C.face (cyclicNext ⟨j,h⟩))
    ⟨fun ⟨j,h,hits⟩ => ⟨⟨j,h⟩,hits⟩,fun ⟨i,hits⟩ => ⟨i.val,i.isLt,hits⟩⟩

def flux (C : ProjectedCycle) (e : Segment) : Int :=
  (if C.seen (minusFace e) (plusFace e) then 1 else 0) -
  (if C.seen (plusFace e) (minusFace e) then 1 else 0)

/-- Primal lattice differences are the signed throughputs of the projected cycle. -/
def Realizes (C : ProjectedCycle) (g : Pt → Int) := ∀ e : Segment, g e.dst - g e.src = C.flux e

theorem active_iff (C : ProjectedCycle) {g : Pt → Int} (flow : C.Realizes g) (e : Segment) :
    g e.src ≠ g e.dst ↔ C.seen (minusFace e) (plusFace e) ∨ C.seen (plusFace e) (minusFace e) := by
  classical
  have h := flow e
  by_cases h₁ : C.seen (minusFace e) (plusFace e)
  · have h₂ := C.no_reverse h₁
    simp [flux,h₁,h₂] at h ⊢
    omega
  · by_cases h₂ : C.seen (plusFace e) (minusFace e) <;> simp [flux,h₁,h₂] at h ⊢ <;> omega

theorem unit (C : ProjectedCycle) {g : Pt → Int} (flow : C.Realizes g) : UnitDifferences g := by
  classical
  rintro p q ⟨d,rfl⟩
  let e := incident p d
  have lim : -1 ≤ g e.dst - g e.src ∧ g e.dst - g e.src ≤ 1 := by
    rw [flow]
    unfold flux
    (repeat' split) <;> decide
  rcases incident_endpoints p d with h | h
  · change p = e.src ∧ neighbor p d = e.dst at h
    rw [h.2,h.1]
    exact lim
  · change p = e.dst ∧ neighbor p d = e.src at h
    obtain ⟨h₁,h₂⟩ := h
    rw [h₂,h₁]
    omega

/-- A linear indexing of the cyclic word, with index length returning to zero. -/
def point (C : ProjectedCycle) (j : Nat) : Face :=
  if h : j < C.length then C.face ⟨j,h⟩ else C.face ⟨0,by have := C.three; omega⟩

theorem point_next (C : ProjectedCycle) (i : Fin C.length) : C.point (i.val+1) = C.face (cyclicNext i) := by
  simp only [point,cyclicNext]
  split <;> rfl

theorem covering_walk {V : Type} {R : V → V → Prop} (f : Nat → V) (k n : Nat)
    (edges : ∀ j, j < n → R (f (k+j)) (f (k+j+1))) :
    ∃ w : Walk R (f k) (f (k+n)), ∀ j, j ≤ n → f (k+j) ∈ w.nodes := by
  induction n generalizing k with
  | zero =>
    refine ⟨.nil _,?_⟩
    intro j hj
    have eq : j = 0 := by omega
    simp [eq,Walk.nodes]
  | succ n ih =>
    have rest := ih (k+1) (by
      intro j hj
      simpa only [Nat.add_assoc,Nat.add_comm 1 j] using edges (j+1) (by omega))
    have endEq : k+1+n = k+(n+1) := by omega
    rw [endEq] at rest
    obtain ⟨w,mem⟩ := rest
    refine ⟨.cons (by simpa using edges 0 (by omega)) w,?_⟩
    intro j hj
    cases j with
    | zero => simp [Walk.nodes]
    | succ j =>
      apply List.mem_cons_of_mem
      have hh := mem j (by omega)
      simpa only [Nat.add_assoc,Nat.add_comm 1 j] using hh

theorem trace (C : ProjectedCycle) {g : Pt → Int} (flow : C.Realizes g) : BoundaryTrace Plane g := by
  have edge (i : Fin C.length) : BoundaryStep g (C.face i) (C.face (cyclicNext i)) := by
    obtain ⟨e,hs⟩ := C.joined i
    refine ⟨e,(C.active_iff flow e).mpr ?_,hs⟩
    rcases hs with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inr ⟨i,h₁.symm,h₂.symm⟩
    · exact Or.inl ⟨i,h₁.symm,h₂.symm⟩
  have ret : C.point C.length = C.point 0 := by have := C.three; simp [point,show 0 < C.length by omega]
  have cover := covering_walk (R := BoundaryStep g) C.point 0 C.length (by
    intro j hj
    simp only [Nat.zero_add]
    let i : Fin C.length := ⟨j,hj⟩
    have h₀ : C.point j = C.face i := by simp [point,hj,i]
    rw [h₀,C.point_next i]
    exact edge i)
  rw [Nat.zero_add,ret] at cover
  obtain ⟨w,mem⟩ := cover
  have allFaces (i : Fin C.length) : C.face i ∈ w.nodes := by
    simpa [point,i.isLt] using mem i.val (Nat.le_of_lt i.isLt)
  refine ⟨_,w,?_⟩
  intro e _ _ ne
  rcases (C.active_iff flow e).mp ne with ⟨i,h₁,h₂⟩ | ⟨i,h₁,h₂⟩ <;>
    rw [h₁,h₂] <;> exact ⟨allFaces _,allFaces _⟩

theorem normalized_bits (C : ProjectedCycle) {g : Pt → Int} (flow : C.Realizes g) :
    ∃ m u, (∀ p, g p = m + bit (u p)) ∧ BoundaryTrace Plane u :=
  normalize_trace g (C.unit flow) (C.trace flow)

end ProjectedCycle


def RimSegment (n : Nat) (e : Segment) := Inside n e.src ∧ Inside n e.dst ∧
  ((e.src.1 = 0 ∧ e.dst.1 = 0) ∨ (e.src.2 = 0 ∧ e.dst.2 = 0) ∨
   (e.src.1 + e.src.2 = (n : Int) ∧ e.dst.1 + e.dst.2 = (n : Int)))

/-- A proper projected cycle crosses no primal boundary edge. -/
def Proper (n : Nat) (C : ProjectedCycle) :=
  ∀ e, RimSegment n e → ¬ C.seen (minusFace e) (plusFace e) ∧ ¬ C.seen (plusFace e) (minusFace e)

theorem constant_on_rim {n : Nat} {Label : Type} (g : Pt → Label)
    (edges : ∀ e, RimSegment n e → g e.src = g e.dst) {p : Pt}
    (inside : Inside n p) (rim : ¬ Interior n p) : g p = g (0,0) := by
  have axes (k : Nat) (hk : k ≤ n) : g ((k : Int),0) = g (0,0) ∧ g (0,(k : Int)) = g (0,0) := by
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      have old := ih (by omega)
      have eastEdge := edges ⟨((k : Int),0),east⟩ (by
        simp [RimSegment, Inside, Segment.src, Segment.dst, neighbor]; omega)
      have northEdge := edges ⟨(0,(k : Int)),north⟩ (by
        simp [RimSegment, Inside, Segment.src, Segment.dst, neighbor]; omega)
      exact ⟨eastEdge.symm.trans old.1,northEdge.symm.trans old.2⟩
  have sloping (k : Nat) (hk : k ≤ n) : g ((n : Int) - k,(k : Int)) = g (0,0) := by
    induction k with
    | zero => simpa using (axes n (by omega)).1
    | succ k ih =>
      have old := ih (by omega)
      have he := edges ⟨((n : Int)-k-1,(k : Int)),diag⟩ (by
        simp [RimSegment, Inside, Segment.src, Segment.dst, neighbor]; omega)
      simp [Segment.src, Segment.dst, neighbor] at he
      rw [show (n : Int)-((k+1 : Nat) : Int) = (n : Int)-k-1 by omega]
      exact he.symm.trans old
  obtain ⟨i,j⟩ := p
  simp [Inside,Interior] at inside rim
  have boundary : i = 0 ∨ j = 0 ∨ i + j = (n : Int) := by omega
  rcases boundary with rfl | rfl | sum
  · have eq : (j.toNat : Int) = j := by omega
    simpa [eq] using (axes j.toNat (by omega)).2
  · have eq : (i.toNat : Int) = i := by omega
    simpa [eq] using (axes i.toNat (by omega)).1
  · have jEq : (j.toNat : Int) = j := by omega
    have iEq : (n : Int) - j = i := by omega
    simpa only [jEq,iEq] using sloping j.toNat (by omega)

theorem normalized_rh {g u m} (norm : ∀ p : Pt, g p = m + bit (u p)) (e : Segment) :
    rh g e = rh (bit ∘ u) e := by
  simp only [rh,slack,Function.comp_apply,norm]
  omega

theorem bit_injective {a b : Bool} (eq : bit a = bit b) : a = b := by
  cases a <;> cases b <;> simp_all [bit]

theorem normalized_hive_data {n h g} (C : ProjectedCycle) (proper : Proper n C) (flow : C.Realizes g)
    (feasible : ∀ e, DomainRhombus (Inside n) e → 0 ≤ rh h e)
    (pres : ∀ e, DomainRhombus (Inside n) e → Pres (rh h e) (rh g e)) :
    ∃ m u, (∀ p : Pt, g p = m + bit (u p)) ∧ BoundaryTrace Plane u ∧ HiveData n h u := by
  obtain ⟨m,u,norm,base,w,cover⟩ := C.normalized_bits flow
  refine ⟨m,u,norm,⟨base,w,cover⟩,feasible,?_,?_,⟨base,w,fun e _ _ => cover e trivial trivial⟩⟩
  · intro s ds
    rw [← normalized_rh norm]
    exact pres s ds
  · refine ⟨u (0,0),?_⟩
    intro p dp bp
    apply bit_injective
    have eq := constant_on_rim g (fun e he => Classical.byContradiction (fun diff =>
      ((C.active_iff flow e).mp diff).elim (proper e he).1 (proper e he).2)) dp bp
    rw [norm p,norm (0,0)] at eq
    omega

theorem source_direction (e : Segment) :
    ∃ d, e.dst = neighbor e.src d ∧ incident e.src d = e := by
  obtain ⟨⟨i,j⟩,s⟩ := e
  cases s
  · exact ⟨d0,rfl,rfl⟩
  · exact ⟨d1,rfl,rfl⟩
  · exact ⟨d2,by simp [Segment.src, Segment.dst, neighbor],
              by simp [Segment.src, incident, neighbor]⟩

/-- Main theorem from explicit projected-cycle input. The original slack and
increment are read at every actual rhombus. Both endpoint searches use C's
original labels, independently of all earlier failed cuts. -/
theorem projected_cycle_terminal_cuts {n h g} (C : ProjectedCycle) (proper : Proper n C)
    (flow : C.Realizes g) (feasible : ∀ e, DomainRhombus (Inside n) e → 0 ≤ rh h e)
    (pres : ∀ e, DomainRhombus (Inside n) e → Pres (rh h e) (rh g e))
    (e : Segment) (dom : DomainRhombus (Inside n) e) (insecure : rh h e + rh g e < 0) :
    ∃ m u, (∀ p : Pt, g p = m + bit (u p)) ∧ HiveData n h u ∧
      OriginalBad (Inside n) h u e ∧ Bridge (Colored u false) e.src e.dst ∧
      (∀ y x, SameEdge e.src e.dst y x →
        ∃ moves, moves + 2 ≤ (hiveSites n).length ∧
          Ends (CertifiedStep n h u) (PreservingEnd n h u) y x moves) := by
  obtain ⟨m,u,norm,_,H⟩ := normalized_hive_data C proper flow feasible pres
  rw [normalized_rh norm] at insecure
  obtain ⟨one,x,y,t,b⟩ := (insecure_iff_bad (rh h e) (feasible e dom)
    (u e.src) (u e.dst) (u e.tips.1) (u e.tips.2) (H.preserving e dom)).mp insecure
  have bd : OriginalBad (Inside n) h u e := ⟨dom,one,(extreme_bits _ _ _ _).mpr ⟨x,y,t,b⟩⟩
  obtain ⟨d,hd,he⟩ := source_direction e
  have step : BadEdge (Inside n) h u e.src e.dst := ⟨d,hd,he.symm ▸ bd⟩
  refine ⟨m,u,norm,H,bd,zero_bridge_of_bad H.trace step,?_⟩
  rintro a b (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact hive_terminal_cut H step
  · exact hive_terminal_cut H (bad_edge_symmetric step)


/-! On every primal edge except the chord the directed increment either
vanishes or agrees with C in its original orientation. -/
theorem cut_agrees_or_constant {D u x y p q} (dp : D p) (dq : D q)
    (adj : Adj p q) (other : ¬ SameEdge x y p q) :
    cut D u x y p = cut D u x y q ∨ (cut D u x y p = u p ∧ cut D u x y q = u q) := by
  by_cases hp : cut D u x y p = false
  · exact Or.inr ⟨hp.trans (cut_false.mp hp).1.symm,cut_neighbor dp dq adj hp other⟩
  · by_cases hq : cut D u x y q = false
    · have off : ¬ SameEdge x y q p := by
        rintro (⟨a,b⟩ | ⟨a,b⟩)
        · exact other (.inr ⟨b,a⟩)
        · exact other (.inl ⟨b,a⟩)
      exact Or.inr ⟨cut_neighbor dq dp (adj_symm adj) hq off,hq.trans (cut_false.mp hq).1.symm⟩
    · exact Or.inl (by cases a : cut D u x y p <;> cases b : cut D u x y q <;> simp_all)

theorem rim_endpoints {n e} (h : RimSegment n e) :
    ¬ Interior n e.src ∧ ¬ Interior n e.dst := by
  obtain ⟨_,_,a | a | a⟩ := h <;> simp only [Interior] <;> omega

theorem cut_boundary_constant {n h u x y} (H : HiveData n h u) (edge : BadEdge (Inside n) h u x y) :
    BoundaryConstant n (cut (Inside n) u x y) := by
  obtain ⟨d,rfl,b⟩ := edge
  obtain ⟨ip,_,_,_,_,_⟩ := frames_of_bad H b
  let v := cut (Inside n) u x (neighbor x d)
  obtain ⟨k,bd⟩ := H.boundary
  refine ⟨v (0,0),fun p dp bp => constant_on_rim v (fun e he => ?_) dp bp⟩
  have ends := rim_endpoints he
  have off : ¬ SameEdge x (neighbor x d) e.src e.dst := by
    rintro (⟨a,_⟩ | ⟨_,a⟩)
    · exact ends.1 (a.symm ▸ ip)
    · exact ends.2 (a.symm ▸ ip)
  rcases cut_agrees_or_constant he.1 he.2.1 e.adjacent off with same | ⟨old₁,old₂⟩
  · exact same
  · exact old₁.trans (((bd _ he.1 ends.1).trans (bd _ he.2.1 ends.2).symm).trans old₂.symm)

abbrev Reach {V : Type} (R : V → V → Prop) (p q : V) := Nonempty (Walk R p q)

theorem Reach.extend {V : Type} {R : V → V → Prop} {p q z : V}
    (h : Reach R p q) (e : R q z) : Reach R p z := by
  obtain ⟨w⟩ := h
  exact ⟨w.append (.cons e (.nil _))⟩

theorem Reach.trans {V : Type} {R : V → V → Prop} {p q z : V}
    (h : Reach R p q) (t : Reach R q z) : Reach R p z := by
  obtain ⟨w⟩ := h
  obtain ⟨v⟩ := t
  exact ⟨w.append v⟩

theorem colored_symm {u color p q} (e : Colored u color p q) : Colored u color q p :=
  ⟨adj_symm e.1,e.2.2,e.2.1⟩

theorem reach_color {u color p q} (hp : u p = color) (h : Reach (Colored u color) p q) : u q = color := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hp
  | cons e _ ih => exact ih e.2.2

def Corners (f : Face) (p : Pt) :=
  p = (f.i+1,f.j) ∨ p = (f.i,f.j+1) ∨ p = (if f.upper then (f.i+1,f.j+1) else (f.i,f.j))

theorem common_corners (e : Segment) :
    (Corners (plusFace e) e.src ∧ Corners (minusFace e) e.src) ∧
    (Corners (plusFace e) e.dst ∧ Corners (minusFace e) e.dst) := by
  obtain ⟨⟨i,j⟩,k⟩ := e
  cases k <;> simp [Corners,plusFace,minusFace,Segment.src,Segment.dst,neighbor]

theorem corner_neighbors {f a b} (ha : Corners f a) (hb : Corners f b) : a = b ∨ Adj a b := by
  obtain ⟨i,j,upper⟩ := f
  cases upper <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact Or.inl rfl |
      (right; first
        | (refine ⟨d0,?_⟩; simp [neighbor] <;> omega)
        | (refine ⟨d1,?_⟩; simp [neighbor] <;> omega)
        | (refine ⟨d2,?_⟩; simp [neighbor] <;> omega)
        | (refine ⟨d3,?_⟩; simp [neighbor] <;> omega)
        | (refine ⟨d4,?_⟩; simp [neighbor] <;> omega)
        | (refine ⟨d5,?_⟩; simp [neighbor] <;> omega))

def TouchesComponent (u : Pt → Bool) (k : Bool) (p : Pt) (f : Face) :=
  ∃ a, Corners f a ∧ Reach (Colored u k) p a

theorem reaches_corner {u k p f} (hp : u p = k) (touch : TouchesComponent u k p f)
    {b} (hb : Corners f b) (ub : u b = k) : Reach (Colored u k) p b := by
  obtain ⟨a,ha,w⟩ := touch
  rcases corner_neighbors ha hb with rfl | adj
  · exact w
  · exact w.extend ⟨adj,reach_color hp w,ub⟩

theorem component_across {u k p f t} (hp : u p = k) (h : BoundaryStep u f t) :
    TouchesComponent u k p f ↔ TouchesComponent u k p t := by
  obtain ⟨e,ne,ori⟩ := h
  have shared : ∃ b, Corners (plusFace e) b ∧ Corners (minusFace e) b ∧ u b = k := by
    have common := common_corners e
    by_cases h₁ : u e.src = k
    · exact ⟨e.src,common.1.1,common.1.2,h₁⟩
    · exact ⟨e.dst,common.2.1,common.2.2,by cases k <;> cases h₂ : u e.src <;> cases h₃ : u e.dst <;> simp_all⟩
  obtain ⟨b,h₁,h₂,ub⟩ := shared
  have fw : TouchesComponent u k p (plusFace e) ↔ TouchesComponent u k p (minusFace e) :=
    ⟨fun z => ⟨b,h₂,reaches_corner hp z h₁ ub⟩,fun z => ⟨b,h₁,reaches_corner hp z h₂ ub⟩⟩
  rcases ori with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact fw
  · exact fw.symm

/-- If a color component does not occupy the whole lattice, it meets a
bichromatic edge. The witness is a reached vertex, not an assumed separator. -/
theorem component_frontier {u k p q} (hp : u p = k) (outside : ¬ Reach (Colored u k) p q) :
    ∃ e : Segment, u e.src ≠ u e.dst ∧ TouchesComponent u k p (plusFace e) := by
  apply Classical.byContradiction
  intro none
  apply outside
  apply plane_spread (fun b => Reach (Colored u k) p b) p ⟨.nil _⟩ _ q
  intro a b adj ra
  have ua := reach_color hp ra
  by_cases ub : u b = k
  · exact ra.extend ⟨adj,ua,ub⟩
  · exfalso
    apply none
    obtain ⟨d,rfl⟩ := adj
    let e := incident a d
    have common := common_corners e
    rcases incident_endpoints a d with h | h
    · change a = e.src ∧ neighbor a d = e.dst at h
      exact ⟨e,fun eq => ub ((congrArg u h.2).trans (eq.symm.trans ((congrArg u h.1).symm.trans ua))),
        a,h.1.symm ▸ common.1.1,ra⟩
    · change a = e.dst ∧ neighbor a d = e.src at h
      exact ⟨e,fun eq => ub ((congrArg u h.2).trans (eq.trans ((congrArg u h.1).symm.trans ua))),
        a,h.1.symm ▸ common.2.1,ra⟩

theorem plane_color_connected {u : Pt → Bool} (trace : BoundaryTrace Plane u) (k : Bool)
    {p q} (hp : u p = k) (hq : u q = k) : Reach (Colored u k) p q := by
  obtain ⟨base,cycle,cover⟩ := trace
  apply Classical.byContradiction
  intro notPQ
  have notQP : ¬ Reach (Colored u k) q p := fun ⟨v⟩ => notPQ (v.reverse colored_symm)
  obtain ⟨s,hs,fromP⟩ := component_frontier hp notPQ
  obtain ⟨t,ht,fromQ⟩ := component_frontier hq notQP
  have atMember {f : Face} (mem : f ∈ cycle.nodes) :
      TouchesComponent u k p base = TouchesComponent u k p f := by
    obtain ⟨w⟩ := cycle.reach_member mem
    exact w.constant_on _ (fun h => propext (component_across hp h))
  have a := atMember (cover s trivial trivial hs).1
  have b := atMember (cover t trivial trivial ht).1
  have p_at_t : TouchesComponent u k p (plusFace t) := (a.symm.trans b) ▸ fromP
  obtain ⟨v,hv,qv⟩ := fromQ
  have pv := reaches_corner hp p_at_t hv (reach_color hq qv)
  obtain ⟨walk⟩ := qv
  exact notPQ (pv.trans (walk.reverse colored_symm))

def ColorIn (n : Nat) (u : Pt → Bool) (k : Bool) (p q : Pt) :=
  Inside n p ∧ Inside n q ∧ Colored u k p q

theorem inner_neighbor_inside {n p q} (hp : Interior n p) (adj : Adj p q) : Inside n q := by
  obtain ⟨k,rfl⟩ := adj
  have dom := interior_star hp k
  rcases incident_endpoints p k with ⟨_,h⟩ | ⟨_,h⟩
  · exact h.symm ▸ dom.2.1
  · exact h.symm ▸ dom.1

/-- Any outside excursion between two sites of the finite triangle can be
replaced by a boundary path, because the whole triangular rim has one bit. -/
theorem restrict_color_path {n u k p q} (bd : BoundaryConstant n u)
    (dp : Inside n p) (dq : Inside n q) (whole : Reach (Colored u k) p q) :
    Reach (ColorIn n u k) p q := by
  obtain ⟨col,uniform⟩ := bd
  let R := ColorIn n u k
  let accessible := fun a => Reach R p a
  have rim (hk : k = col) {a b : Pt} (da : Inside n a) (ba : ¬ Interior n a)
      (db : Inside n b) (bb : ¬ Interior n b) (ra : accessible a) : accessible b := by
    have eqRim (e : Segment) (he : RimSegment n e) : accessible e.src = accessible e.dst := by
      have ends := rim_endpoints he
      have us := (uniform _ he.1 ends.1).trans hk.symm
      have ut := (uniform _ he.2.1 ends.2).trans hk.symm
      exact propext ⟨fun h => h.extend ⟨he.1,he.2.1,e.adjacent,us,ut⟩,
                     fun h => h.extend ⟨he.2.1,he.1,adj_symm e.adjacent,ut,us⟩⟩
    exact ((constant_on_rim accessible eqRim da ba).trans
           (constant_on_rim accessible eqRim db bb).symm) ▸ ra
  let P := fun a => (Inside n a → accessible a) ∧
    (¬ Inside n a → ∃ b, Inside n b ∧ ¬ Interior n b ∧ u b = k ∧ accessible b)
  have carry {a b} (edge : Colored u k a b) (ha : P a) : P b := by
    obtain ⟨adj,ua,ub⟩ := edge
    constructor
    · intro db
      by_cases da : Inside n a
      · exact (ha.1 da).extend ⟨da,db,adj,ua,ub⟩
      · obtain ⟨t,dt,bt,ut,rt⟩ := ha.2 da
        exact rim (ut.symm.trans (uniform _ dt bt)) dt bt db
          (fun ib => da (inner_neighbor_inside ib (adj_symm adj))) rt
    · intro outside
      by_cases da : Inside n a
      · exact ⟨a,da,fun ia => outside (inner_neighbor_inside ia adj),ua,ha.1 da⟩
      · exact ha.2 da
  obtain ⟨w⟩ := whole
  have push {a b} (v : Walk (Colored u k) a b) (h : P a) : P b := by
    induction v with
    | nil => exact h
    | cons e _ ih => exact ih (carry e h)
  exact (push w ⟨fun _ => ⟨.nil _⟩,fun h => False.elim (h dp)⟩).1 dq

theorem hive_bit_classes_connected {n u} (trace : BoundaryTrace Plane u) (bd : BoundaryConstant n u)
    (k : Bool) {p q} (dp : Inside n p) (dq : Inside n q) (hp : u p = k) (hq : u q = k) :
    Reach (ColorIn n u k) p q := restrict_color_path bd dp dq (plane_color_connected trace k hp hq)


theorem partition_after_removal {V : Type} {R : V → V → Prop} (x y : V) {p : V}
    (path : Reach R x p) : Reach (Deleted R x y) x p ∨ Reach (Deleted R x y) y p := by
  let P := fun q => Reach (Deleted R x y) x q ∨ Reach (Deleted R x y) y q
  have move {a b} (e : R a b) (pa : P a) : P b := by
    by_cases hit : SameEdge x y a b
    · rcases hit with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact Or.inr ⟨.nil _⟩
      · exact Or.inl ⟨.nil _⟩
    · exact pa.elim (fun h => Or.inl (h.extend ⟨e,hit⟩)) (fun h => Or.inr (h.extend ⟨e,hit⟩))
  have follow {a b} (v : Walk R a b) (h : P a) : P b := by
    induction v with
    | nil => exact h
    | cons e _ ih => exact ih (move e h)
  obtain ⟨w⟩ := path
  exact follow w (Or.inl ⟨.nil _⟩)

theorem lift_deleted_color {n u x y a b k} (path : Reach (Deleted (ZeroIn (Inside n) u) x y) a b)
    (start : cut (Inside n) u x y a = k) : Reach (ColorIn n (cut (Inside n) u x y) k) a b := by
  obtain ⟨w⟩ := path
  induction w with
  | nil => exact ⟨.nil _⟩
  | cons edge w ih =>
    obtain ⟨⟨da,db,adj,ua,ub⟩,off⟩ := edge
    have eq := cut_agrees_or_constant (u := u) da db adj off
    have nextVal := eq.elim (fun e => e.symm.trans start)
      (fun h => h.2.trans ((ub.trans ua.symm).trans (h.1.symm.trans start)))
    obtain ⟨v⟩ := ih nextVal
    exact ⟨.cons ⟨da,db,adj,start,nextVal⟩ v⟩

/-- Both sides of the actual component cut are nonempty and connected. -/
def IsBond (n : Nat) (v : Pt → Bool) :=
  (∃ p, Inside n p ∧ v p = false) ∧ (∃ q, Inside n q ∧ v q = true) ∧
  ∀ k p q, Inside n p → Inside n q → v p = k → v q = k → Reach (ColorIn n v k) p q

theorem component_cut_is_bond {n h u x y} (H : HiveData n h u) (whole : BoundaryTrace Plane u)
    (bad : BadEdge (Inside n) h u x y) : IsBond n (cut (Inside n) u x y) := by
  obtain ⟨d,rfl,b⟩ := bad
  let e := incident x d
  let y := neighbor x d
  let t := e.tips.1
  let v := cut (Inside n) u x y
  have old : BadEdge (Inside n) h u x y := ⟨d,rfl,b⟩
  have br := zero_bridge_of_bad H.trace old
  obtain ⟨_,ux,uy⟩ := bad_edge_zero old
  have vx : v x = false := cut_base ux
  have vy : v y = true := cut_across br
  have ut : u t = true := (bad_colors b).2.2.1
  have vt : v t = true := cut_one ut
  have dt : Inside n t := b.1.2.2.1
  have ends : Inside n x ∧ Inside n y ∧ Adj t y := by
    have near := rhombus_neighbors e
    rcases incident_endpoints x d with h | h
    · change x = e.src ∧ y = e.dst at h
      exact ⟨h.1.symm ▸ b.1.1,h.2.symm ▸ b.1.2.1,h.2.symm ▸ adj_symm near.2.2.1⟩
    · change x = e.dst ∧ y = e.src at h
      exact ⟨h.1.symm ▸ b.1.2.1,h.2.symm ▸ b.1.1,h.2.symm ▸ adj_symm near.1⟩
  have fromAnchor (k : Bool) (q : Pt) (dq : Inside n q) (vq : v q = k) :
      Reach (ColorIn n v k) (if k then t else x) q := by
    cases k with
    | false => exact lift_deleted_color (cut_false.mp vq).2 vx
    | true =>
      cases uq : u q with
      | true =>
        obtain ⟨w⟩ := hive_bit_classes_connected whole H.boundary true dt dq ut uq
        exact ⟨w.map (fun h => ⟨h.1,h.2.1,h.2.2.1,cut_one h.2.2.2.1,cut_one h.2.2.2.2⟩)⟩
      | false =>
        have w := hive_bit_classes_connected whole H.boundary false ends.1 dq ux uq
        rcases partition_after_removal (R := ZeroIn (Inside n) u) x y w with fromX | fromY
        · have nope := (cut_false (D := Inside n)).mpr ⟨uq,fromX⟩
          change v q = false at nope
          simp_all
        · have r : Reach (ColorIn n v true) t y :=
            ⟨.cons ⟨dt,ends.2.1,ends.2.2,vt,vy⟩ (.nil _)⟩
          exact r.trans (lift_deleted_color fromY vy)
  refine ⟨⟨x,ends.1,vx⟩,⟨y,ends.2.1,vy⟩,?_⟩
  intro k p q dp dq vp vq
  obtain ⟨path⟩ := fromAnchor k p dp vp
  exact Reach.trans (path.reverse (fun e => ⟨e.2.1,e.1,colored_symm e.2.2⟩)) (fromAnchor k q dq vq)


theorem different_faces (e : Segment) : plusFace e ≠ minusFace e := by
  obtain ⟨⟨i,j⟩,k⟩ := e
  cases k <;> simp [plusFace,minusFace]

theorem dual_edge_unique (s t : Segment)
    (same : SameEdge (plusFace s) (minusFace s) (plusFace t) (minusFace t)) : t = s := by
  obtain ⟨⟨i,j⟩,k⟩ := s
  obtain ⟨⟨a,b⟩,d⟩ := t
  rcases same with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> cases k <;> cases d <;>
    simp [plusFace,minusFace,Face.mk.injEq,Segment.mk.injEq] at h₁ h₂ ⊢ <;> omega

/-- The unused chord joins distinct, nonconsecutive vertices of the cycle. -/
theorem chord_positions {D h u g m} (C : ProjectedCycle) (flow : C.Realizes g)
    (norm : ∀ p : Pt, g p = m + bit (u p)) {e} (bad : OriginalBad D h u e) :
    ∃ i j : Fin C.length, C.face i = plusFace e ∧ C.face j = minusFace e ∧
      i ≠ j ∧ cyclicNext i ≠ j ∧ cyclicNext j ≠ i := by
  obtain ⟨x,y,t,b⟩ := bad_colors bad
  have oneSide {tip : Pt} (h₁ : u tip = true) {f : Face} (s : Segment)
      (hs : SameEdge e.src tip s.src s.dst) (hf : f = plusFace s ∨ f = minusFace s) :
      ∃ i, C.face i = f := by
    have ne : g s.src ≠ g s.dst := by
      rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb,norm _,norm _,x,h₁] <;> simp [bit] <;> omega
    rcases (C.active_iff flow s).mp ne with ⟨i,h₁,h₂⟩ | ⟨i,h₁,h₂⟩ <;> rcases hf with rfl | rfl
    · exact ⟨_,h₂.symm⟩
    · exact ⟨_,h₁.symm⟩
    · exact ⟨_,h₁.symm⟩
    · exact ⟨_,h₂.symm⟩
  obtain ⟨⟨s,hs,fs⟩,⟨s',hs',fs'⟩⟩ := incident_sides e
  obtain ⟨i,hi⟩ := oneSide t s hs fs
  obtain ⟨j,hj⟩ := oneSide b s' hs' fs'
  have eq : g e.src = g e.dst := by rw [norm _,norm _,x,y]
  have unused := (C.active_iff flow e).mpr
  refine ⟨i,j,hi,hj,fun ij => different_faces e (hi.symm.trans ((congrArg C.face ij).trans hj)),?_,?_⟩
  · intro hn
    exact unused (Or.inr ⟨i,hi.symm,hj.symm.trans (congrArg C.face hn).symm⟩) eq
  · intro hn
    exact unused (Or.inl ⟨j,hj.symm,hi.symm.trans (congrArg C.face hn).symm⟩) eq

namespace Arc

def distance {m} (i j : Fin m) :=
  if i.val ≤ j.val then j.val-i.val else m-i.val+j.val

def index {m} (i : Fin m) (t : Fin m) : Fin m :=
  if h : i.val+t.val < m then ⟨i.val+t.val,h⟩ else ⟨i.val+t.val-m,by have := i.isLt; have := t.isLt; omega⟩

theorem distance_lt {m} (i j : Fin m) : distance i j < m := by
  have := i.isLt
  have := j.isLt
  unfold distance
  split <;> omega

theorem endpoints {m} (i j : Fin m) :
    index i ⟨0,by have := i.isLt; omega⟩ = i ∧ index i ⟨distance i j,distance_lt i j⟩ = j := by
  constructor
  · apply Fin.ext
    simp [index,i.isLt]
  · apply Fin.ext
    simp only [index,distance]
    (repeat' split) <;> simp only <;> have := i.isLt <;> have := j.isLt <;> omega

theorem index_inj {m} (i : Fin m) {a b : Fin m} (eq : index i a = index i b) : a = b := by
  have he := congrArg Fin.val eq
  have := a.isLt
  have := b.isLt
  apply Fin.ext
  unfold index at he
  (repeat' split at he) <;> simp only at he <;> omega

theorem index_succ {m} (i : Fin m) (a : Nat) (lt : a+1 < m) :
    index i ⟨a+1,lt⟩ = cyclicNext (index i ⟨a,by omega⟩) := by
  apply Fin.ext
  have := i.isLt
  by_cases h : i.val + a < m <;> by_cases s : i.val + (a+1) < m <;>
    simp (disch := omega) [index,cyclicNext,h,s,dif_pos,dif_neg] <;> omega

theorem distance_bounds {m} (i j : Fin m) (diff : i ≠ j)
    (gap₁ : cyclicNext i ≠ j) (gap₂ : cyclicNext j ≠ i) :
    3 ≤ distance i j+1 ∧ distance i j+1 < m := by
  have hi := i.isLt
  have hj := j.isLt
  have ne : i.val ≠ j.val := fun h => diff (Fin.ext h)
  have g₁ : (cyclicNext i).val ≠ j.val := fun h => gap₁ (Fin.ext h)
  have g₂ : (cyclicNext j).val ≠ i.val := fun h => gap₂ (Fin.ext h)
  unfold cyclicNext at g₁ g₂
  unfold distance
  split at g₁ <;> split at g₂ <;> split <;> simp only at g₁ g₂ <;> omega

def vertex {m} (i j : Fin m) (a : Fin (distance i j+1)) : Fin m :=
  index i ⟨a.val,by have := distance_lt i j; omega⟩

theorem vertex_last {m} (i j : Fin m) (a : Fin (distance i j+1)) (h : ¬ a.val+1 < distance i j+1) :
    vertex i j a = j ∧ vertex i j (cyclicNext a) = i := by
  have eq : a.val = distance i j := by omega
  constructor
  · change index i _ = j
    rw [show (⟨a.val,_⟩ : Fin m) = ⟨distance i j,distance_lt i j⟩ from Fin.ext eq]
    exact (endpoints i j).2
  · simpa only [cyclicNext,dif_neg h,vertex] using (endpoints i j).1

theorem vertex_next {m} (i j : Fin m) (a : Fin (distance i j+1)) (lt : a.val+1 < distance i j+1) :
    vertex i j (cyclicNext a) = cyclicNext (vertex i j a) := by
  have hm := distance_lt i j
  simpa only [cyclicNext,dif_pos lt,vertex] using index_succ i a.val (by omega : a.val+1 < m)

def closure (C : ProjectedCycle) (i j : Fin C.length) (diff : i ≠ j)
    (gap₁ : cyclicNext i ≠ j) (gap₂ : cyclicNext j ≠ i) (chord : DualAdjacent (C.face j) (C.face i)) :
    ProjectedCycle where
  length := distance i j+1
  three := (distance_bounds i j diff gap₁ gap₂).1
  face a := C.face (vertex i j a)
  simple := by
    intro a b eq
    exact Fin.ext (congrArg (fun q : Fin C.length => q.val) (index_inj i (C.simple eq)))
  joined := by
    intro a
    by_cases h : a.val+1 < distance i j+1
    · rw [vertex_next i j a h]
      exact C.joined _
    · rw [(vertex_last i j a h).1,(vertex_last i j a h).2]
      exact chord

theorem closure_edges (C : ProjectedCycle) (i j : Fin C.length) (diff : i ≠ j)
    (gap₁ : cyclicNext i ≠ j) (gap₂ : cyclicNext j ≠ i) (chord : DualAdjacent (C.face j) (C.face i)) :
    let A := closure C i j diff gap₁ gap₂ chord
    A.length < C.length ∧ A.seen (C.face j) (C.face i) ∧
      ∀ f g, A.seen f g → C.seen f g ∨ (f = C.face j ∧ g = C.face i) := by
  refine ⟨(distance_bounds i j diff gap₁ gap₂).2,?_,?_⟩
  · let a : Fin (distance i j+1) := ⟨distance i j,by omega⟩
    have last := vertex_last i j a (by simp [a])
    exact ⟨a,(congrArg C.face last.1).symm,(congrArg C.face last.2).symm⟩
  · rintro f g ⟨a,rfl,rfl⟩
    change C.seen (C.face (vertex i j a)) (C.face (vertex i j (cyclicNext a))) ∨ _
    by_cases h : a.val+1 < distance i j+1
    · exact Or.inl ⟨vertex i j a,rfl,congrArg C.face (vertex_next i j a h)⟩
    · have last := vertex_last i j a h
      exact Or.inr ⟨congrArg C.face last.1,congrArg C.face last.2⟩

end Arc


/-! Identification of the component cut with its directed chord closure.
Around a triangular face a bit changes up and down equally often. -/
inductive Side where | a | b | c deriving DecidableEq
def after : Side → Side | .a => .b | .b => .c | .c => .a

def corner (f : Face) : Side → Pt
  | .a => if f.upper then (f.i+1,f.j+1) else (f.i,f.j)
  | .b => if f.upper then (f.i,f.j+1) else (f.i+1,f.j)
  | .c => if f.upper then (f.i+1,f.j) else (f.i,f.j+1)

def across (f : Face) : Side → Face
  | .a => if f.upper then ⟨f.i,f.j+1,false⟩ else ⟨f.i,f.j-1,true⟩
  | .b => ⟨f.i,f.j,!f.upper⟩
  | .c => if f.upper then ⟨f.i+1,f.j,false⟩ else ⟨f.i-1,f.j,true⟩

def Cross (v : Pt → Bool) (f g : Face) := ∃ e : Segment,
  (v e.src = false ∧ v e.dst = true ∧ f = minusFace e ∧ g = plusFace e) ∨
  (v e.src = true ∧ v e.dst = false ∧ f = plusFace e ∧ g = minusFace e)

theorem cross_local (v : Pt → Bool) (f g : Face) : Cross v f g ↔
    ∃ i, v (corner f i) = true ∧ v (corner f (after i)) = false ∧ g = across f i := by
  constructor
  · rintro ⟨⟨⟨x,y⟩,k⟩,h⟩
    rcases h with ⟨u,w,rfl,rfl⟩ | ⟨u,w,rfl,rfl⟩ <;> cases k <;>
      first
      | (refine ⟨.a,?_⟩; solve | simp_all [corner,across,after,minusFace,plusFace,Segment.src,Segment.dst,neighbor])
      | (refine ⟨.b,?_⟩; solve | simp_all [corner,across,after,minusFace,plusFace,Segment.src,Segment.dst,neighbor])
      | (refine ⟨.c,?_⟩; solve | simp_all [corner,across,after,minusFace,plusFace,Segment.src,Segment.dst,neighbor])
  · obtain ⟨x,y,upper⟩ := f
    rintro ⟨i,u,w,rfl⟩
    cases upper <;> cases i
    · exact ⟨⟨(x,y),east⟩,Or.inr ⟨u,w,rfl,rfl⟩⟩
    · exact ⟨⟨(x,y),diag⟩,Or.inr ⟨u,w,rfl,rfl⟩⟩
    · exact ⟨⟨(x,y),north⟩,Or.inl ⟨w,u,rfl,rfl⟩⟩
    · refine ⟨⟨(x,y+1),east⟩,Or.inl ⟨w,u,?_,rfl⟩⟩
      simp [minusFace]
    · exact ⟨⟨(x,y),diag⟩,Or.inl ⟨w,u,rfl,rfl⟩⟩
    · refine ⟨⟨(x+1,y),north⟩,Or.inr ⟨u,w,?_,rfl⟩⟩
      simp [plusFace]

theorem cross_flip {v f g} (h : Cross v f g) : Cross (fun p => !(v p)) g f := by
  obtain ⟨e,h⟩ := h
  rcases h with ⟨u,w,rfl,rfl⟩ | ⟨u,w,rfl,rfl⟩
  · exact ⟨e,Or.inr ⟨by simp [u],by simp [w],rfl,rfl⟩⟩
  · exact ⟨e,Or.inl ⟨by simp [u],by simp [w],rfl,rfl⟩⟩

structure DirectedBoundary (R : Face → Face → Prop) : Prop where
  out_unique : ∀ {a b c}, R a b → R a c → b = c
  in_unique : ∀ {a b c}, R a c → R b c → a = b
  onward : ∀ {a b}, R a b → ∃ c, R b c

theorem fall_unique (bits : Side → Bool) {i j} (a : bits i = true) (b : bits (after i) = false)
    (c : bits j = true) (d : bits (after j) = false) : i = j := by
  cases i <;> cases j <;> simp_all [after]

theorem fall_from_rise (bits : Side → Bool) (i : Side)
    (a : bits i = false) (b : bits (after i) = true) :
    ∃ j, bits j = true ∧ bits (after j) = false := by
  cases i with
  | a =>
    cases h : bits .c
    · exact ⟨.b,b,h⟩
    · exact ⟨.c,h,a⟩
  | b =>
    cases h : bits .a
    · exact ⟨.c,b,h⟩
    · exact ⟨.a,h,a⟩
  | c =>
    cases h : bits .b
    · exact ⟨.a,b,h⟩
    · exact ⟨.b,h,a⟩

theorem bit_boundary (v : Pt → Bool) : DirectedBoundary (Cross v) := by
  have uniq {w : Pt → Bool} {a b c} (ab : Cross w a b) (ac : Cross w a c) : b = c := by
    obtain ⟨i,hi,hi',rfl⟩ := (cross_local w a b).mp ab
    obtain ⟨j,hj,hj',rfl⟩ := (cross_local w a c).mp ac
    exact congrArg (across a) (fall_unique (w ∘ corner a) hi hi' hj hj')
  refine ⟨fun h g => uniq h g,fun h g => uniq (cross_flip h) (cross_flip g),?_⟩
  intro a b edge
  obtain ⟨i,hi,hi',_⟩ := (cross_local _ _ _).mp (cross_flip edge)
  simp at hi hi'
  obtain ⟨j,h₁,h₂⟩ := fall_from_rise (v ∘ corner b) i hi hi'
  exact ⟨across b j,(cross_local _ _ _).mpr ⟨j,h₁,h₂,rfl⟩⟩

namespace ProjectedCycle

theorem out_unique (C : ProjectedCycle) {a b c} (ab : C.seen a b) (ac : C.seen a c) : b = c := by
  obtain ⟨i,rfl,rfl⟩ := ab
  obtain ⟨j,h,rfl⟩ := ac
  exact congrArg (fun z => C.face (cyclicNext z)) (C.simple h)

def hasFace (C : ProjectedCycle) (f : Face) := ∃ i, f = C.face i

theorem has_predecessor (C : ProjectedCycle) {f} (h : C.hasFace f) : ∃ g, C.hasFace g ∧ C.seen g f := by
  obtain ⟨i,rfl⟩ := h
  have lt := i.isLt
  have three := C.three
  let j : Fin C.length := if i.val = 0 then ⟨C.length-1,by omega⟩ else ⟨i.val-1,by omega⟩
  have eq : cyclicNext j = i := by
    apply Fin.ext
    by_cases h : i.val = 0 <;> simp (disch := omega) [j,h,cyclicNext,dif_pos,dif_neg] <;> omega
  exact ⟨C.face j,⟨j,rfl⟩,j,rfl,(congrArg C.face eq).symm⟩

theorem spread (C : ProjectedCycle) (P : Face → Prop) (i : Fin C.length) (start : P (C.face i))
    (step : ∀ {f g}, C.seen f g → P f → P g) (j : Fin C.length) : P (C.face j) := by
  have along (k : Nat) (lt : k < C.length) : P (C.face (Arc.index i ⟨k,lt⟩)) := by
    induction k with
    | zero => simpa only [(Arc.endpoints i j).1] using start
    | succ k ih =>
      rw [Arc.index_succ i k lt]
      exact step ⟨_,rfl,rfl⟩ (ih (by omega))
  simpa only [(Arc.endpoints i j).2] using along (Arc.distance i j) (Arc.distance_lt i j)

end ProjectedCycle

/-- All crossings of the new bit field occur on the indicated arc and chord.
The proof also excludes a second component made of unaltered edges of C. -/
theorem arc_matches (C : ProjectedCycle) (i j : Fin C.length) (diff : i ≠ j)
    (gap₁ : cyclicNext i ≠ j) (gap₂ : cyclicNext j ≠ i) (chord : DualAdjacent (C.face j) (C.face i))
    {R : Face → Face → Prop} (localRule : DirectedBoundary R) (newEdge : R (C.face j) (C.face i))
    (support : ∀ {f g}, R f g → C.seen f g ∨ (f = C.face j ∧ g = C.face i)) :
    let A := Arc.closure C i j diff gap₁ gap₂ chord
    ∀ f g, A.seen f g ↔ R f g := by
  dsimp only
  let A := Arc.closure C i j diff gap₁ gap₂ chord
  let dist := Arc.distance i j
  have last := Arc.endpoints i j
  have enter (k : Nat) (hk : k ≤ dist) :
      ∃ a, R a (C.face (Arc.vertex i j ⟨k,by omega⟩)) := by
    induction k with
    | zero =>
      change ∃ a, R a (C.face (Arc.index i _))
      rw [last.1]
      exact ⟨C.face j,newEdge⟩
    | succ k ih =>
      let a : Fin (dist+1) := ⟨k,by omega⟩
      obtain ⟨p,hp⟩ := ih (by omega)
      obtain ⟨g,e⟩ := localRule.onward hp
      have neq : Arc.vertex i j a ≠ j := by
        intro eq
        have h := Arc.index_inj i (eq.trans last.2.symm)
        have hk' := congrArg (fun q : Fin C.length => q.val) h
        change k = dist at hk'
        omega
      rcases support e with old | h
      · have atNext := C.out_unique old ⟨Arc.vertex i j a,rfl,rfl⟩
        have hnext := Arc.index_succ i k (by have := Arc.distance_lt i j; change k+1 ≤ Arc.distance i j at hk; omega)
        refine ⟨C.face (Arc.vertex i j a),?_⟩
        change R _ (C.face (Arc.index i _))
        rw [hnext]
        exact atNext ▸ e
      · exact False.elim (neq (C.simple h.1))
  have inR {f g} (h : A.seen f g) : R f g := by
    obtain ⟨a,rfl,rfl⟩ := h
    change R (C.face (Arc.vertex i j a)) (C.face (Arc.vertex i j (cyclicNext a)))
    by_cases ha : a.val+1 < dist+1
    · have eq := Arc.vertex_next i j a ha
      rw [eq]
      obtain ⟨p,hp⟩ := enter a.val (by have := a.isLt; omega)
      obtain ⟨g,ed⟩ := localRule.onward hp
      rcases support ed with old | bad
      · exact (C.out_unique old ⟨Arc.vertex i j a,rfl,rfl⟩) ▸ ed
      · have h₂ := Arc.index_inj i ((C.simple bad.1).trans last.2.symm)
        have hv := congrArg (fun z : Fin C.length => z.val) h₂
        change a.val = dist at hv
        omega
    · rw [(Arc.vertex_last i j a ha).1,(Arc.vertex_last i j a ha).2]
      exact newEdge
  have chord_seen : A.seen (C.face j) (C.face i) := (Arc.closure_edges C i j diff gap₁ gap₂ chord).2.1
  obtain ⟨lastIdx,lastFace,_⟩ := chord_seen
  have usedEnd : A.hasFace (C.face j) := ⟨lastIdx,lastFace⟩
  intro f g
  refine ⟨fun h => inR h,fun edge => ?_⟩
  have visited : A.hasFace f := by
    apply Classical.byContradiction
    intro outside
    let P := fun t => (∃ w, R t w) ∧ ¬ A.hasFace t
    have move {t s} (old : C.seen t s) (h : P t) : P s := by
      obtain ⟨⟨z,ed⟩,fresh⟩ := h
      rcases support ed with original | endFace
      · have eq := C.out_unique original old
        subst z
        refine ⟨localRule.onward ed,?_⟩
        intro seenS
        obtain ⟨a,seenA,as'⟩ := A.has_predecessor seenS
        exact fresh ((localRule.in_unique (inR as') ed) ▸ seenA)
      · exact False.elim (fresh (endFace.1.symm ▸ usedEnd))
    rcases support edge with ⟨t,hf,_⟩ | hend
    · have initial : P f := ⟨⟨g,edge⟩,outside⟩
      exact (C.spread P t (hf ▸ initial) (fun h => move h) j).2 usedEnd
    · exact outside (hend.1.symm ▸ usedEnd)
  obtain ⟨a,rfl⟩ := visited
  have own : A.seen (A.face a) (A.face (cyclicNext a)) := ⟨a,rfl,rfl⟩
  exact (localRule.out_unique (inR own) edge) ▸ own


theorem same_edge_trans {V : Type} {a b p q s t : V} (h : SameEdge a b p q) (k : SameEdge p q s t) :
    SameEdge a b s t := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact k
  · exact Or.symm k

theorem primal_edge_unique (s t : Segment) (h : SameEdge s.src s.dst t.src t.dst) : t = s := by
  obtain ⟨⟨i,j⟩,k⟩ := s
  obtain ⟨⟨a,b⟩,d⟩ := t
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> cases k <;> cases d <;>
    simp [Segment.src,Segment.dst,neighbor,Segment.mk.injEq] at h₁ h₂ ⊢ <;> omega

theorem cross_between (v : Pt → Bool) (e : Segment) :
    (Cross v (minusFace e) (plusFace e) ↔ v e.src = false ∧ v e.dst = true) ∧
    (Cross v (plusFace e) (minusFace e) ↔ v e.src = true ∧ v e.dst = false) := by
  constructor
  · constructor
    · rintro ⟨s,h⟩
      rcases h with ⟨u,w,h₁,h₂⟩ | ⟨u,w,h₁,h₂⟩
      · obtain rfl := dual_edge_unique e s (Or.inl ⟨h₂.symm,h₁.symm⟩)
        exact ⟨u,w⟩
      · obtain rfl := dual_edge_unique e s (Or.inr ⟨h₁.symm,h₂.symm⟩)
        exact False.elim (different_faces _ h₂)
    · exact fun ⟨u,w⟩ => ⟨e,Or.inl ⟨u,w,rfl,rfl⟩⟩
  · constructor
    · rintro ⟨s,h⟩
      rcases h with ⟨u,w,h₁,h₂⟩ | ⟨u,w,h₁,h₂⟩
      · obtain rfl := dual_edge_unique e s (Or.inr ⟨h₂.symm,h₁.symm⟩)
        exact False.elim (different_faces _ h₁)
      · obtain rfl := dual_edge_unique e s (Or.inl ⟨h₁.symm,h₂.symm⟩)
        exact ⟨u,w⟩
    · exact fun ⟨u,w⟩ => ⟨e,Or.inr ⟨u,w,rfl,rfl⟩⟩

theorem cycle_signs {g : Pt → Int} {u : Pt → Bool} {m : Int} (C : ProjectedCycle) (flow : C.Realizes g)
    (norm : ∀ p : Pt, g p = m + bit (u p)) (e : Segment) :
    (C.seen (minusFace e) (plusFace e) ↔ u e.src = false ∧ u e.dst = true) ∧
    (C.seen (plusFace e) (minusFace e) ↔ u e.src = true ∧ u e.dst = false) := by
  classical
  have eq := flow e
  have clean := @C.no_reverse (minusFace e) (plusFace e)
  rw [norm _,norm _] at eq
  by_cases a : C.seen (minusFace e) (plusFace e) <;> by_cases b : C.seen (plusFace e) (minusFace e) <;>
    cases q : u e.src <;> cases t : u e.dst <;> simp_all [ProjectedCycle.flux,bit] <;> omega

theorem flux_of_crossings (v : Pt → Bool) (A : ProjectedCycle)
    (matchEdges : ∀ f g, A.seen f g ↔ Cross v f g) : A.Realizes (bit ∘ v) := by
  classical
  intro e
  have h := cross_between v e
  simp only [ProjectedCycle.flux,Function.comp_apply,matchEdges,h.1,h.2]
  cases a : v e.src <;> cases b : v e.dst <;> decide

/-- Extend the finite cut with its boundary value, including when the
retained zero component meets the boundary. -/
noncomputable def extendBits (n : Nat) (v : Pt → Bool) (p : Pt) : Bool := by
  classical
  exact if Inside n p then v p else v (0,0)

theorem extension_inside {n v p} (dp : Inside n p) : extendBits n v p = v p := by
  simp [extendBits,dp]

theorem extension_active {n v} (bd : BoundaryConstant n v) {a b}
    (adj : Adj a b) (ne : extendBits n v a ≠ extendBits n v b) : Inside n a ∧ Inside n b := by
  have bd₀ : ∀ p, Inside n p → ¬ Interior n p → v p = v (0,0) := by
    obtain ⟨k,hk⟩ := bd
    intro p dp bp
    exact (hk p dp bp).trans (hk (0,0) (by simp [Inside]) (by simp [Interior])).symm
  by_cases da : Inside n a <;> by_cases db : Inside n b
  · exact ⟨da,db⟩
  · have rim : ¬ Interior n a := fun h => db (inner_neighbor_inside h adj)
    exact False.elim (ne (by simp [extendBits,da,db,bd₀ _ da rim]))
  · have rim : ¬ Interior n b := fun h => da (inner_neighbor_inside h (adj_symm adj))
    exact False.elim (ne (by simp [extendBits,da,db,bd₀ _ db rim]))
  · exact False.elim (ne (by simp [extendBits,da,db]))

theorem proper_of_cut {n v} (bd : BoundaryConstant n v) (A : ProjectedCycle)
    (flow : A.Realizes (bit ∘ extendBits n v)) : Proper n A := by
  obtain ⟨k,hk⟩ := bd
  intro e he
  have ends := rim_endpoints he
  have eq : (bit ∘ extendBits n v) e.src = (bit ∘ extendBits n v) e.dst := by
    simp [Function.comp_apply,extension_inside he.1,extension_inside he.2.1,hk _ he.1 ends.1,hk _ he.2.1 ends.2]
  exact ⟨fun h => (A.active_iff flow e).mpr (Or.inl h) eq,
         fun h => (A.active_iff flow e).mpr (Or.inr h) eq⟩

theorem cut_support {n h u x y g m} (C : ProjectedCycle) (flow : C.Realizes g)
    (norm : ∀ p : Pt, g p = m + bit (u p)) (H : HiveData n h u) (bad : BadEdge (Inside n) h u x y)
    (e : Segment) (ends : SameEdge e.src e.dst x y) :
    let v := extendBits n (cut (Inside n) u x y)
    ∀ f t, Cross v f t → C.seen f t ∨ SameEdge (plusFace e) (minusFace e) f t := by
  dsimp only
  let v := extendBits n (cut (Inside n) u x y)
  have oldSigns := cycle_signs C flow norm
  have agree (s : Segment) (ne : s ≠ e) (act : v s.src ≠ v s.dst) :
      v s.src = u s.src ∧ v s.dst = u s.dst := by
    have dom := extension_active (cut_boundary_constant H bad) s.adjacent act
    have hs : v s.src = cut (Inside n) u x y s.src := extension_inside dom.1
    have ht : v s.dst = cut (Inside n) u x y s.dst := extension_inside dom.2
    have off : ¬ SameEdge x y s.src s.dst := fun hit => ne (primal_edge_unique e s (same_edge_trans ends hit))
    rcases cut_agrees_or_constant (u := u) dom.1 dom.2 s.adjacent off with same | vals
    · exact False.elim (act (hs.trans (same.trans ht.symm)))
    · exact ⟨hs.trans vals.1,ht.trans vals.2⟩
  rintro f t ⟨s,sign⟩
  by_cases equal : s = e
  · subst s
    exact Or.inr (sign.elim (fun h => Or.inr h.2.2) (fun h => Or.inl h.2.2))
  · rcases sign with ⟨hs,ht,rfl,rfl⟩ | ⟨hs,ht,rfl,rfl⟩
    · have h := agree s equal (by change v s.src = false at hs; change v s.dst = true at ht; simp [hs,ht])
      exact Or.inl ((oldSigns s).1.mpr ⟨h.1.symm.trans hs,h.2.symm.trans ht⟩)
    · have h := agree s equal (by change v s.src = true at hs; change v s.dst = false at ht; simp [hs,ht])
      exact Or.inl ((oldSigns s).2.mpr ⟨h.1.symm.trans hs,h.2.symm.trans ht⟩)

/-- The only new directed dual edge is the oriented chord. Splitting it at
its white midpoint produces exactly its two directed black-white half-edges. -/
structure Shortcut (n : Nat) (C A : ProjectedCycle) (e : Segment) (v : Pt → Bool) : Prop where
  shorter : A.length < C.length
  facesFromParent : ∀ t, C.hasFace (A.face t)
  proper : Proper n A
  flow : A.Realizes (bit ∘ extendBits n v)
  newChord : ∃ f g, SameEdge (plusFace e) (minusFace e) f g ∧
    ∀ a b, (A.seen a b ∧ ¬ C.seen a b) ↔ (a = f ∧ b = g)

theorem directed_cut_realization {n h u x y g m} (C : ProjectedCycle) (flow : C.Realizes g)
    (norm : ∀ p : Pt, g p = m + bit (u p)) (H : HiveData n h u) (incoming : BadEdge (Inside n) h u x y) :
    ∃ e : Segment, SameEdge e.src e.dst x y ∧
      ∃ A : ProjectedCycle, Shortcut n C A e (cut (Inside n) u x y) := by
  obtain ⟨k,rfl,bad⟩ := incoming
  let e := incident x k
  let y := neighbor x k
  let v := cut (Inside n) u x y
  let ext := extendBits n v
  have edge : BadEdge (Inside n) h u x y := ⟨k,rfl,bad⟩
  have ends := incident_endpoints x k
  have bd := cut_boundary_constant H edge
  have br := zero_bridge_of_bad H.trace edge
  have support := cut_support C flow norm H edge e ends
  obtain ⟨i,j,hi,hj,ne,forw,back⟩ := chord_positions C flow norm bad
  have ux := (bad_edge_zero edge).2.1
  have vx : v x = false := cut_base ux
  have vy : v y = true := cut_across br
  have unequal : ext e.src ≠ ext e.dst := by
    have a : ext e.src = v e.src := extension_inside bad.1.1
    have b : ext e.dst = v e.dst := extension_inside bad.1.2.1
    rcases ends with hs | hs
    · change x = e.src ∧ y = e.dst at hs
      rw [a,b,← hs.1,← hs.2,vx,vy]; decide
    · change x = e.dst ∧ y = e.src at hs
      rw [a,b,← hs.1,← hs.2,vx,vy]; decide
  have oldEq : g e.src = g e.dst := by
    obtain ⟨hx,hy,_⟩ := bad_colors bad
    rw [norm _,norm _,hx,hy]
  have unused := (C.active_iff flow e).mpr
  have build (a b : Fin C.length) (distinct : a ≠ b) (gap₁ : cyclicNext a ≠ b) (gap₂ : cyclicNext b ≠ a)
      (orient : SameEdge (plusFace e) (minusFace e) (C.face b) (C.face a))
      (ch : Cross ext (C.face b) (C.face a)) (noBack : ¬ Cross ext (C.face a) (C.face b)) :
      ∃ A : ProjectedCycle, Shortcut n C A e v := by
    have chord : DualAdjacent (C.face b) (C.face a) := ⟨e,orient⟩
    let A := Arc.closure C a b distinct gap₁ gap₂ chord
    have only {f t} (ed : Cross ext f t) : C.seen f t ∨ f = C.face b ∧ t = C.face a := by
      rcases support f t ed with old | geom
      · exact Or.inl old
      · have cases' : SameEdge (C.face b) (C.face a) f t := by
          rcases orient with ⟨r,s⟩ | ⟨r,s⟩ <;> rw [r,s]
          · exact geom
          · exact Or.symm geom
        rcases cases' with ok | ⟨rfl,rfl⟩
        · exact Or.inr ok
        · exact False.elim (noBack ed)
    have matched := arc_matches C a b distinct gap₁ gap₂ chord (bit_boundary ext) ch (fun h => only h)
    have real : A.Realizes (bit ∘ ext) := flux_of_crossings ext A matched
    have pieces := Arc.closure_edges C a b distinct gap₁ gap₂ chord
    have missing : ¬ C.seen (C.face b) (C.face a) := by
      rcases orient with ⟨r,s⟩ | ⟨r,s⟩ <;> rw [r,s]
      · exact fun h => unused (Or.inr h) oldEq
      · exact fun h => unused (Or.inl h) oldEq
    refine ⟨A,pieces.1,(fun t => ⟨Arc.vertex a b t,rfl⟩),proper_of_cut bd A real,real,C.face b,C.face a,orient,?_⟩
    intro f t
    constructor
    · rintro ⟨inA,notC⟩
      exact (pieces.2.2 _ _ inA).resolve_left notC
    · rintro ⟨rfl,rfl⟩
      exact ⟨pieces.2.1,missing⟩
  refine ⟨e,ends,?_⟩
  have pair := cross_between ext e
  cases s : ext e.src <;> cases t : ext e.dst
  · exact False.elim (unequal (s.trans t.symm))
  · apply build i j ne forw back (Or.inr ⟨hj,hi⟩)
    · rw [hj,hi]; exact pair.1.mpr ⟨s,t⟩
    · rw [hi,hj]; exact fun h => by have := (pair.2.mp h).1; simp_all
  · apply build j i (Ne.symm ne) back forw (Or.inl ⟨hi,hj⟩)
    · rw [hi,hj]; exact pair.2.mpr ⟨s,t⟩
    · rw [hj,hi]; exact fun h => by have := (pair.1.mp h).1; simp_all
  · exact False.elim (unequal (s.trans t.symm))


inductive Half where
  | toWhite (black : Face) (white : Segment)
  | fromWhite (white : Segment) (black : Face)
  deriving DecidableEq

def HalfSeen (C : ProjectedCycle) : Half → Prop
  | .toWhite f e => ∃ g, SameEdge (plusFace e) (minusFace e) f g ∧ C.seen f g
  | .fromWhite e g => ∃ f, SameEdge (plusFace e) (minusFace e) f g ∧ C.seen f g

def TwoNewHalves (C A : ProjectedCycle) := ∃ i j : Half, i ≠ j ∧
  ∀ k, (HalfSeen A k ∧ ¬ HalfSeen C k) ↔ (k = i ∨ k = j)

theorem same_edge_inverse {V : Type} {a b p q : V} (h : SameEdge a b p q) : SameEdge p q a b := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

theorem same_edge_fixed {V : Type} {a b p q z : V} (h : SameEdge a b p q)
    (k : SameEdge a b p z) : q = z := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases k with ⟨x,y⟩ | ⟨x,y⟩ <;> simp_all

theorem two_new_half_edges {n C A e v} (h : Shortcut n C A e v) : TwoNewHalves C A := by
  obtain ⟨f,g,ori,only⟩ := h.newChord
  obtain ⟨yes,no⟩ := (only f g).mpr ⟨rfl,rfl⟩
  have eqEdge {s : Segment} (same : SameEdge (plusFace s) (minusFace s) f g) : s = e :=
    dual_edge_unique e s (same_edge_trans ori (same_edge_inverse same))
  have in₁ : HalfSeen A (.toWhite f e) ∧ ¬ HalfSeen C (.toWhite f e) := by
    refine ⟨⟨g,ori,yes⟩,?_⟩
    rintro ⟨t,ot,used⟩
    exact no ((same_edge_fixed ot ori) ▸ used)
  have in₂ : HalfSeen A (.fromWhite e g) ∧ ¬ HalfSeen C (.fromWhite e g) := by
    refine ⟨⟨f,ori,yes⟩,?_⟩
    rintro ⟨t,ot,used⟩
    have swap {a b x y : Face} (h : SameEdge a b x y) : SameEdge a b y x := by
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      · exact Or.inl ⟨rfl,rfl⟩
    exact no ((same_edge_fixed (swap ot) (swap ori)) ▸ used)
  have different : Half.toWhite f e ≠ .fromWhite e g := by
    intro eq
    cases eq
  refine ⟨.toWhite f e,.fromWhite e g,⟨different,?_⟩⟩
  intro half
  constructor
  · rintro ⟨new,old⟩
    cases half with
    | toWhite a s =>
      obtain ⟨b,ends,hA⟩ := new
      obtain ⟨rfl,rfl⟩ := (only a b).mp ⟨hA,fun hc => old ⟨b,ends,hc⟩⟩
      exact Or.inl (congrArg (Half.toWhite _) (eqEdge ends))
    | fromWhite s b =>
      obtain ⟨a,ends,hA⟩ := new
      obtain ⟨rfl,rfl⟩ := (only a b).mp ⟨hA,fun hc => old ⟨a,ends,hc⟩⟩
      exact Or.inr (congrArg (fun s => Half.fromWhite s _) (eqEdge ends))
  · rintro (rfl | rfl)
    · exact in₁
    · exact in₂

theorem Walk.end_mem {V : Type} {R : V → V → Prop} {p q} (w : Walk R p q) : q ∈ w.nodes := by
  induction w with
  | nil => simp [Walk.nodes]
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Ends.endpoint_walk {V : Type} {R : V → V → Prop} {step : V → V → V → Prop}
    {stop : V → V → Prop} (sound : ∀ {x y z}, step x y z → R y z ∧ z ≠ x)
    {x y n} (route : Ends step stop x y n) (incoming : R x y) :
    ∃ a b, R a b ∧ stop a b ∧ ∃ w : Walk R y b, w.Nonback x ∧ w.nodes.length = n+1 := by
  induction route with
  | done yes => exact ⟨_,_,incoming,yes,.nil _,trivial,rfl⟩
  | more nextEdge _ ih =>
    obtain ⟨a,b,ab,good,w,nb,len⟩ := ih (sound nextEdge).1
    exact ⟨a,b,ab,good,.cons (sound nextEdge).1 w,⟨(sound nextEdge).2,nb⟩,by simp [Walk.nodes,len]⟩

theorem Ends.terminal_side {V : Type} {R : V → V → Prop} (forest : Forest R)
    {step : V → V → V → Prop} {stop : V → V → Prop}
    (sound : ∀ {x y z}, step x y z → R y z ∧ z ≠ x) {x y n}
    (route : Ends step stop x y n) (incoming : R x y) :
    ∃ a b, R a b ∧ stop a b ∧ Reach (Deleted R x y) y b := by
  obtain ⟨a,b,e,stopAt,w,nb,_⟩ := route.endpoint_walk (R := R) (fun h => sound h) incoming
  have avoid := nonback_avoids_prior forest w incoming nb
  exact ⟨a,b,e,stopAt,w.reach_member_within w.end_mem (by
    intro p q hp hq he
    refine ⟨he,?_⟩
    rintro (⟨rfl,_⟩ | ⟨_,rfl⟩)
    · exact avoid hp
    · exact avoid hq)⟩

theorem opposite_destinations {V : Type} {R : V → V → Prop} (forest : Forest R) {x y b d}
    (orig : R x y) (left : Reach (Deleted R x y) y b) (right : Reach (Deleted R y x) x d) : b ≠ d := by
  rintro rfl
  obtain ⟨w⟩ := left
  obtain ⟨z⟩ := right
  have back := w.reverse (fun e => ⟨forest.symm e.1,by
    rintro (⟨p,q⟩ | ⟨p,q⟩)
    · exact e.2 (Or.inr ⟨q,p⟩)
    · exact e.2 (Or.inl ⟨q,p⟩)⟩)
  obtain ⟨ret⟩ := back
  exact (forest.bridge orig).2 ⟨(z.map (fun h => ⟨h.1,fun k => h.2 (Or.symm k)⟩)).append ret⟩

/-- A new directed chord determines its retained endpoint, even if neither
search moves and the two closures use opposite directions of the same chord. -/
def Retains (e : Segment) (x : Pt) (f g : Face) :=
  (x = e.src ∧ f = minusFace e ∧ g = plusFace e) ∨ (x = e.dst ∧ f = plusFace e ∧ g = minusFace e)

theorem retained_unique {e s x y f g} (a : Retains e x f g) (b : Retains s y f g) : x = y := by
  rcases a with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    rcases b with ⟨rfl,h₁,h₂⟩ | ⟨rfl,h₁,h₂⟩
  · have ee := dual_edge_unique s e (Or.inl ⟨h₂,h₁⟩)
    exact congrArg Segment.src ee
  · obtain rfl := dual_edge_unique s e (Or.inr ⟨h₂,h₁⟩)
    exact False.elim (different_faces _ h₂)
  · obtain rfl := dual_edge_unique s e (Or.inr ⟨h₁,h₂⟩)
    exact False.elim (different_faces _ h₁)
  · have ee := dual_edge_unique s e (Or.inl ⟨h₁,h₂⟩)
    exact congrArg Segment.dst ee

def CyclePreserves (n : Nat) (h : Pt → Int) (A : ProjectedCycle) :=
  ∃ g, A.Realizes g ∧ ∀ e, DomainRhombus (Inside n) e → Pres (rh h e) (rh g e)

structure ShorterCut (n : Nat) (h : Pt → Int) (C A : ProjectedCycle) : Prop where
  shorter : A.length < C.length
  facesFromParent : ∀ t, C.hasFace (A.face t)
  proper : Proper n A
  preserving : CyclePreserves n h A
  halves : TwoNewHalves C A

theorem terminal_output {n h u x y g m} (C : ProjectedCycle) (flow : C.Realizes g)
    (norm : ∀ p : Pt, g p = m + bit (u p)) (H : HiveData n h u) (edge : BadEdge (Inside n) h u y x)
    (stop : PreservingEnd n h u y x) :
    ∃ A : ProjectedCycle, ShorterCut n h C A ∧ ∃ e f t, Retains e x f t ∧
      ∀ a b, (A.seen a b ∧ ¬ C.seen a b) ↔ (a = f ∧ b = t) := by
  let v := cut (Inside n) u x y
  let ext := extendBits n v
  obtain ⟨e,ends,A,cutA⟩ := directed_cut_realization C flow norm H (bad_edge_symmetric edge)
  have preserves : CyclePreserves n h A := by
    refine ⟨bit ∘ ext,cutA.flow,?_⟩
    intro s ds
    have agreement : rh (bit ∘ ext) s = rh (bit ∘ v) s := by
      simp only [rh,Function.comp_apply,ext,extension_inside ds.1,extension_inside ds.2.1,
        extension_inside ds.2.2.1,extension_inside ds.2.2.2]
    rw [agreement]
    exact stop s ds
  obtain ⟨f,t,orientation,novel⟩ := cutA.newChord
  have used := ((novel f t).mpr ⟨rfl,rfl⟩).1
  have dx : Inside n x := by
    obtain ⟨d,rfl,b⟩ := bad_edge_symmetric edge
    rcases incident_at x d with h | h
    · exact h ▸ b.1.1
    · exact h ▸ b.1.2.1
  have zero : ext x = false := (extension_inside dx).trans (cut_base (bad_edge_zero edge).2.2)
  have signs := cycle_signs A cutA.flow (m := 0) (u := ext) (fun p => by simp [ext,v]) e
  refine ⟨A,⟨cutA.shorter,cutA.facesFromParent,cutA.proper,preserves,two_new_half_edges cutA⟩,e,f,t,?_,novel⟩
  rcases orientation with hh | hh
  · rw [hh.1,hh.2] at used
    have fields := (signs.2).mp used
    rcases ends with hs | hs
    · exact False.elim (by have eq := (congrArg ext hs.1).trans fields.1; simp_all)
    · exact Or.inr ⟨hs.1,hh⟩
  · rw [hh.1,hh.2] at used
    have fields := (signs.1).mp used
    rcases ends with hs | hs
    · exact Or.inl ⟨hs.1,hh⟩
    · exact False.elim (by have eq := (congrArg ext hs.1).trans fields.2; simp_all)

def ReverseOf (A B : ProjectedCycle) := ∀ f g, A.seen f g ↔ B.seen g f

theorem three_starts (A : ProjectedCycle) (f g : Face) : ¬ ∀ i, A.face i = f ∨ A.face i = g := by
  intro two
  have large := A.three
  let a : Fin A.length := ⟨0,by omega⟩
  let b : Fin A.length := ⟨1,by omega⟩
  let c : Fin A.length := ⟨2,by omega⟩
  have split {i j : Fin A.length} (h : i.val ≠ j.val) : A.face i ≠ A.face j :=
    fun eq => h (congrArg Fin.val (A.simple eq))
  have ab := split (i := a) (j := b) (by decide : (0 : Nat) ≠ 1)
  have bc := split (i := b) (j := c) (by decide : (1 : Nat) ≠ 2)
  have ac := split (i := a) (j := c) (by decide : (0 : Nat) ≠ 2)
  rcases two a with ha | ha <;> rcases two b with hb | hb <;> rcases two c with hc | hc <;> simp_all

theorem single_chords_exclude_reversal {A B C : ProjectedCycle} {p q s t : Face}
    (a : ∀ f g, (A.seen f g ∧ ¬ C.seen f g) ↔ f = p ∧ g = q)
    (b : ∀ f g, (B.seen f g ∧ ¬ C.seen f g) ↔ f = s ∧ g = t) : ¬ ReverseOf A B := by
  intro rev
  apply three_starts A p t
  intro i
  have own : A.seen (A.face i) (A.face (cyclicNext i)) := ⟨i,rfl,rfl⟩
  by_cases old : C.seen (A.face i) (A.face (cyclicNext i))
  · exact Or.inr (((b _ _).mp ⟨(rev _ _).mp own,C.no_reverse old⟩).2)
  · exact Or.inl (((a _ _).mp ⟨own,old⟩).1)

/-- Two distinct shorter proper preserving cycles, distinguished by a directed
edge (hence also up to cyclic reindexing), with exactly two new half-edges each. -/
theorem projected_shortening {n h g} (C : ProjectedCycle) (proper : Proper n C) (flow : C.Realizes g)
    (feasible : ∀ e, DomainRhombus (Inside n) e → 0 ≤ rh h e)
    (pres : ∀ e, DomainRhombus (Inside n) e → Pres (rh h e) (rh g e))
    (e : Segment) (dom : DomainRhombus (Inside n) e) (insecure : rh h e + rh g e < 0) :
    ∃ A B, ShorterCut n h C A ∧ ShorterCut n h C B ∧
      (∃ f t, A.seen f t ∧ ¬ B.seen f t) ∧ ¬ ReverseOf A B := by
  obtain ⟨m,u,norm,H,bad,_,both⟩ := projected_cycle_terminal_cuts C proper flow feasible pres e dom insecure
  obtain ⟨d,hd,he⟩ := source_direction e
  have seed : BadEdge (Inside n) h u e.src e.dst := ⟨d,hd,he.symm ▸ bad⟩
  obtain ⟨_,_,first⟩ := both e.src e.dst (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨_,_,second⟩ := both e.dst e.src (Or.inr ⟨rfl,rfl⟩)
  have forest : Forest (BadEdge (Inside n) h u) := bad_forest H.trace
  obtain ⟨a,b,ab,stopA,sideA⟩ := first.terminal_side forest (fun hs => step_sound hs) seed
  obtain ⟨c,d,cd,stopB,sideB⟩ := second.terminal_side forest (fun hs => step_sound hs) (bad_edge_symmetric seed)
  have disjoint := opposite_destinations forest seed sideA sideB
  obtain ⟨A,shortA,ea,f,t,retainA,novelA⟩ := terminal_output C flow norm H ab stopA
  obtain ⟨B,shortB,eb,z,w,retainB,novelB⟩ := terminal_output C flow norm H cd stopB
  have newA := (novelA f t).mpr ⟨rfl,rfl⟩
  refine ⟨A,B,shortA,shortB,⟨f,t,newA.1,?_⟩,single_chords_exclude_reversal novelA novelB⟩
  intro usedB
  obtain ⟨rfl,rfl⟩ := (novelB f t).mp ⟨usedB,newA.2⟩
  exact disjoint (retained_unique retainA retainB)


/-! Finite entry point. In particular no extension or connectivity hypothesis
on the infinite lattice is needed from the caller. -/
def InHive (n : Nat) (C : ProjectedCycle) :=
  ∀ i p, Corners (C.face i) p → Inside n p

def LocalThroughputs (n : Nat) (C : ProjectedCycle) (g : Pt → Int) :=
  ∀ e : Segment, Inside n e.src → Inside n e.dst → g e.dst - g e.src = C.flux e

theorem tip_corners (e : Segment) : Corners (plusFace e) e.tips.1 ∧ Corners (minusFace e) e.tips.2 := by
  obtain ⟨⟨i,j⟩,s⟩ := e
  cases s <;> simp [Corners,plusFace,minusFace,Segment.tips]

theorem rim_lacks_tip {n e} (rim : RimSegment n e) :
    ¬ (Inside n e.tips.1 ∧ Inside n e.tips.2) := by
  obtain ⟨⟨i,j⟩,k⟩ := e
  cases k <;> simp [RimSegment, Inside, Segment.src,Segment.dst,Segment.tips,neighbor] at rim ⊢ <;> omega

theorem in_hive_proper {n C} (inside : InHive n C) : Proper n C := by
  intro e rim
  have no (a b : Fin C.length) (ha : plusFace e = C.face a) (hb : minusFace e = C.face b) : False := by
    have tips := tip_corners e
    exact rim_lacks_tip rim ⟨inside a _ (ha ▸ tips.1),inside b _ (hb ▸ tips.2)⟩
  exact ⟨fun ⟨_,a,b⟩ => no _ _ b a,fun ⟨_,a,b⟩ => no _ _ a b⟩

noncomputable def extendHeight (n : Nat) (g : Pt → Int) (p : Pt) : Int := by
  classical
  exact if Inside n p then g p else g (0,0)

theorem finite_extension {n C g} (inside : InHive n C) (localFlow : LocalThroughputs n C g) :
    C.Realizes (extendHeight n g) := by
  classical
  have proper := in_hive_proper inside
  have rim (e : Segment) (r : RimSegment n e) : g e.src = g e.dst := by
    have flow := localFlow e r.1 r.2.1
    have inactive := proper e r
    simp [ProjectedCycle.flux,inactive.1,inactive.2] at flow
    omega
  have confined (e : Segment) (active : C.seen (minusFace e) (plusFace e) ∨ C.seen (plusFace e) (minusFace e)) :
      Inside n e.src ∧ Inside n e.dst := by
    have common := common_corners e
    rcases active with ⟨i,a,_⟩ | ⟨i,a,_⟩
    · exact ⟨inside i _ (a ▸ common.1.2),inside i _ (a ▸ common.2.2)⟩
    · exact ⟨inside i _ (a ▸ common.1.1),inside i _ (a ▸ common.2.1)⟩
  intro e
  by_cases both : Inside n e.src ∧ Inside n e.dst
  · simpa only [extendHeight,if_pos both.1,if_pos both.2] using localFlow e both.1 both.2
  · have no₁ : ¬ C.seen (minusFace e) (plusFace e) := fun h => both (confined e (.inl h))
    have no₂ : ¬ C.seen (plusFace e) (minusFace e) := fun h => both (confined e (.inr h))
    have flux : C.flux e = 0 := by simp [ProjectedCycle.flux,no₁,no₂]
    rw [flux]
    by_cases ds : Inside n e.src <;> by_cases dt : Inside n e.dst
    · exact False.elim (both ⟨ds,dt⟩)
    · have eq := constant_on_rim g rim ds (fun ip => dt (inner_neighbor_inside ip e.adjacent))
      simp [extendHeight,ds,dt,eq]
    · have eq := constant_on_rim g rim dt (fun ip => ds (inner_neighbor_inside ip (adj_symm e.adjacent)))
      simp [extendHeight,ds,dt,eq]
    · simp [extendHeight,ds,dt]

theorem rh_extended {n g e} (dom : DomainRhombus (Inside n) e) : rh (extendHeight n g) e = rh g e := by
  simp [rh,extendHeight,dom.1,dom.2.1,dom.2.2.1,dom.2.2.2]

/-- End-to-end shortening in the finite projected hive. Input g is read only
inside the given triangle. Face simplicity, primal throughputs, feasibility,
flat preservation and one concrete insecurity are explicit. -/
theorem finite_hive_shortening {n : Nat} {h g : Pt → Int} (C : ProjectedCycle) (inside : InHive n C)
    (throughputs : LocalThroughputs n C g)
    (feasible : ∀ s, DomainRhombus (Inside n) s → 0 ≤ rh h s)
    (pres : ∀ s, DomainRhombus (Inside n) s → Pres (rh h s) (rh g s))
    (e : Segment) (dom : DomainRhombus (Inside n) e) (insecure : rh h e + rh g e < 0) :
    ∃ A B, ShorterCut n h C A ∧ ShorterCut n h C B ∧
      (∃ f t, A.seen f t ∧ ¬ B.seen f t) ∧ ¬ ReverseOf A B := by
  apply projected_shortening C (in_hive_proper inside) (finite_extension inside throughputs) feasible
    (fun s ds => (rh_extended ds).symm ▸ pres s ds) e dom
  rwa [rh_extended dom]


theorem ShorterCut.in_hive {n h C A} (good : ShorterCut n h C A) (inside : InHive n C) : InHive n A := by
  intro i p hp
  obtain ⟨j,hj⟩ := good.facesFromParent i
  exact inside j p (hj ▸ hp)

theorem no_infinite_bad_walk {n h u} (H : HiveData n h u) (f : Nat → Pt)
    (edges : ∀ i, BadEdge (Inside n) h u (f i) (f (i+1))) :
    ¬ ∀ i, f (i+2) ≠ f i := by
  intro noBack
  let R := BadEdge (Inside n) h u
  have prefixWalk (len k : Nat) : ∃ t, ∃ w : Walk R (f (k+1)) t,
      w.Nonback (f k) ∧ w.nodes.length = len+1 := by
    induction len generalizing k with
    | zero => exact ⟨_,.nil _,trivial,rfl⟩
    | succ len ih =>
      obtain ⟨t,w,nb,size⟩ := ih (k+1)
      exact ⟨t,.cons (edges (k+1)) w,⟨noBack k,nb⟩,by simp [Walk.nodes,size]⟩
  obtain ⟨_,w,nb,size⟩ := prefixWalk (hiveSites n).length 0
  have bound := finite_walk_bound (R := R) (bad_forest H.trace) (hiveSites n)
    (fun e => inside_bad_edge e) w (edges 0) nb
  omega

namespace Regression

theorem fixture_boundary : BoundaryConstant 7 testBits := by
  refine ⟨false,?_⟩
  intro p _ rim
  unfold testBits
  simp only [decide_eq_false_iff_not]
  rintro (rfl | rfl) <;> apply rim <;> unfold Interior <;> decide

theorem fixture_has_no_trace : ¬ BoundaryTrace (Inside 7) testBits := by
  intro trace
  have dom := fixture_bad.1
  exact disconnected_tips.1 (trace_force_bridge trace testEdge dom.1 dom.2.2.1 dom.2.2.2 rfl rfl rfl rfl)

/-- A genuine ten-face cycle around precisely two neighboring zeros, one of
them only one step from the boundary of the side-six triangle. -/
def demoFaces : List Face :=
  [⟨1,2,false⟩,⟨1,1,true⟩,⟨2,1,false⟩,⟨2,1,true⟩,⟨3,1,false⟩,
   ⟨3,1,true⟩,⟨3,2,false⟩,⟨2,2,true⟩,⟨2,2,false⟩,⟨1,2,true⟩]

def demoSides : List Segment :=
  [⟨(1,2),east⟩,⟨(2,1),north⟩,⟨(2,1),diag⟩,⟨(3,1),north⟩,⟨(3,1),diag⟩,
   ⟨(3,2),east⟩,⟨(3,2),north⟩,⟨(2,2),diag⟩,⟨(2,2),north⟩,⟨(1,2),diag⟩]

def demoFace (i : Fin 10) : Face := demoFaces[i.val]'i.isLt
def demoSide (i : Fin 10) : Segment := demoSides[i.val]'i.isLt

def demoCycle : ProjectedCycle where
  length := 10
  three := by decide
  face := demoFace
  simple := by
    have distinct : ∀ i j : Fin 10, demoFace i = demoFace j → i = j := by decide
    intro i j h
    exact distinct i j h
  joined := by
    have mapEdges : ∀ i : Fin 10, SameEdge (plusFace (demoSide i)) (minusFace (demoSide i))
        (demoFace i) (demoFace (cyclicNext i)) := by unfold SameEdge; decide
    exact fun i => ⟨demoSide i,mapEdges i⟩

def demoInc (p : Pt) : Int := if p = (2,2) ∨ p = (3,2) then 0 else 1

theorem demo_in_hive : InHive 6 demoCycle := by
  have checked : ∀ i : Fin 10, Inside 6 ((demoFace i).i+1,(demoFace i).j) ∧
      Inside 6 ((demoFace i).i,(demoFace i).j+1) ∧
      Inside 6 (if (demoFace i).upper then ((demoFace i).i+1,(demoFace i).j+1) else ((demoFace i).i,(demoFace i).j)) := by
    unfold Inside
    decide
  intro i p cp
  rcases cp with rfl | rfl | rfl
  · exact (checked i).1
  · exact (checked i).2.1
  · exact (checked i).2.2

theorem demo_throughputs : LocalThroughputs 6 demoCycle demoInc := by
  have table (axis : Axis) : ∀ i j : Fin 7, let s : Segment := ⟨((i.val : Int),(j.val : Int)),axis⟩
      demoInc s.dst - demoInc s.src = demoCycle.flux s := by
    cases axis <;> decide
  rintro ⟨⟨i,j⟩,axis⟩ ds dt
  have bounds : 0 ≤ i ∧ i ≤ 6 ∧ 0 ≤ j ∧ j ≤ 6 := by
    cases axis <;> simp [Inside, Segment.src,Segment.dst,neighbor] at ds dt ⊢ <;> omega
  have eq₁ : (i.toNat : Int) = i := by omega
  have eq₂ : (j.toNat : Int) = j := by omega
  simpa only [eq₁,eq₂] using table axis ⟨i.toNat,by omega⟩ ⟨j.toNat,by omega⟩

theorem demo_shortens :
    ∃ A B, ShorterCut 6 testHeight demoCycle A ∧ ShorterCut 6 testHeight demoCycle B ∧
      (∃ f t, A.seen f t ∧ ¬ B.seen f t) ∧ ¬ ReverseOf A B := by
  apply finite_hive_shortening demoCycle demo_in_hive demo_throughputs
    (fun s _ => by rw [unit_slacks]; decide) (fun s _ => by rw [unit_slacks]; intro h; contradiction) testEdge
  · unfold DomainRhombus Inside
    decide
  · decide

theorem demo_arcs :
    demoFace 8 = plusFace testEdge ∧ demoFace 3 = minusFace testEdge ∧
    Arc.distance (8 : Fin 10) 3 + 1 = 6 ∧ Arc.distance (3 : Fin 10) 8 + 1 = 6 := by decide

end Regression


/-! Restore the original bipartite graph. An ordinary simple cycle is given
by successive black triangles and the distinct white midpoints between them. -/
structure OrdinaryCycle where
  count : Nat
  nonempty : 0 < count
  black : Fin count → Face
  white : Fin count → Segment
  blackSimple : ∀ {i j}, black i = black j → i = j
  whiteSimple : ∀ {i j}, white i = white j → i = j
  passage : ∀ i, SameEdge (plusFace (white i)) (minusFace (white i)) (black i) (black (cyclicNext i))

theorem swap_endpoints {V : Type} {a b x y : V} (h : SameEdge a b x y) : SameEdge a b y x := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

namespace OrdinaryCycle

theorem at_least_three (O : OrdinaryCycle) : 3 ≤ O.count := by
  have pos := O.nonempty
  let i : Fin O.count := ⟨0,pos⟩
  have notOne : O.count ≠ 1 := by
    intro small
    have same : cyclicNext i = i := by apply Fin.ext; simp [cyclicNext,i,small]
    have ends := O.passage i
    rw [same] at ends
    rcases ends with ⟨a,b⟩ | ⟨b,a⟩ <;> exact different_faces _ (a.symm.trans b)
  apply Classical.byContradiction
  intro small
  have two : O.count = 2 := by omega
  let j : Fin O.count := ⟨1,by omega⟩
  have afterI : cyclicNext i = j := by apply Fin.ext; simp [cyclicNext,i,j,two]
  have afterJ : cyclicNext j = i := by apply Fin.ext; simp [cyclicNext,i,j,two]
  have p := O.passage i
  have q := O.passage j
  rw [afterI] at p
  rw [afterJ] at q
  have same := dual_edge_unique _ _ (same_edge_trans p (same_edge_inverse (swap_endpoints q)))
  have eq := congrArg Fin.val (O.whiteSimple same)
  change 1 = (0 : Nat) at eq
  contradiction

def suppress (O : OrdinaryCycle) : ProjectedCycle :=
  ⟨O.count,O.at_least_three,O.black,O.blackSimple,fun i => ⟨O.white i,O.passage i⟩⟩

/-- An actual signed passage through a particular white midpoint. -/
def startsAt (O : OrdinaryCycle) (e : Segment) (f : Face) := ∃ i, O.white i = e ∧ O.black i = f

noncomputable def signed (O : OrdinaryCycle) (e : Segment) : Int := by
  classical
  exact (if O.startsAt e (minusFace e) then 1 else 0) - (if O.startsAt e (plusFace e) then 1 else 0)

def Throughputs (O : OrdinaryCycle) (n : Nat) (g : Pt → Int) :=
  ∀ e : Segment, Inside n e.src → Inside n e.dst → g e.dst - g e.src = O.signed e

theorem passage_iff (O : OrdinaryCycle) (e : Segment) {f g}
    (ends : SameEdge (plusFace e) (minusFace e) f g) :
    O.suppress.seen f g ↔ O.startsAt e f := by
  constructor
  · rintro ⟨i,hi,hj⟩
    change f = O.black i at hi
    change g = O.black (cyclicNext i) at hj
    have common := O.passage i
    rw [← hi,← hj] at common
    exact ⟨i,dual_edge_unique _ _ (same_edge_trans ends (same_edge_inverse common)),hi.symm⟩
  · rintro ⟨i,eq,r⟩
    have common := O.passage i
    rw [eq,r] at common
    exact ⟨i,r.symm,same_edge_fixed ends common⟩

theorem suppression_flux (O : OrdinaryCycle) (e : Segment) : O.suppress.flux e = O.signed e := by
  classical
  simp only [ProjectedCycle.flux,signed,O.passage_iff e (Or.inr ⟨rfl,rfl⟩),O.passage_iff e (Or.inl ⟨rfl,rfl⟩)]

end OrdinaryCycle

noncomputable def ProjectedCycle.subdivide (C : ProjectedCycle) : OrdinaryCycle where
  count := C.length
  nonempty := by have := C.three; omega
  black := C.face
  white i := Classical.choose (C.joined i)
  blackSimple := C.simple
  whiteSimple := by
    intro i j eq
    have h := Classical.choose_spec (C.joined i)
    have k := Classical.choose_spec (C.joined j)
    rw [eq] at h
    rcases same_edge_trans (same_edge_inverse h) k with h | h
    · exact (C.simple h.1).symm
    · have first : C.seen (C.face i) (C.face (cyclicNext i)) := ⟨i,rfl,rfl⟩
      exact False.elim (C.no_reverse first ⟨j,h.1.symm,h.2.symm⟩)
  passage i := Classical.choose_spec (C.joined i)

theorem ProjectedCycle.suppress_subdivide (C : ProjectedCycle) : C.subdivide.suppress = C := by
  cases C
  rfl

/-- Entry point at the degree-two white vertices. The measured signed
throughputs of the supplied increment are the explicit source interface. -/
theorem ordinary_hive_shortening {n : Nat} {h g : Pt → Int} (O : OrdinaryCycle)
    (inside : InHive n O.suppress) (throughputs : O.Throughputs n g)
    (feasible : ∀ s, DomainRhombus (Inside n) s → 0 ≤ rh h s)
    (pres : ∀ s, DomainRhombus (Inside n) s → Pres (rh h s) (rh g s))
    (e : Segment) (dom : DomainRhombus (Inside n) e) (insecure : rh h e + rh g e < 0) :
    ∃ U V : OrdinaryCycle, InHive n U.suppress ∧ InHive n V.suppress ∧
      ShorterCut n h O.suppress U.suppress ∧ ShorterCut n h O.suppress V.suppress ∧
      (∃ f t, U.suppress.seen f t ∧ ¬ V.suppress.seen f t) ∧ ¬ ReverseOf U.suppress V.suppress := by
  have flow : LocalThroughputs n O.suppress g := fun s ds dt =>
    (throughputs s ds dt).trans (O.suppression_flux s).symm
  obtain ⟨A,B,a,b,disjoint,notRev⟩ := finite_hive_shortening O.suppress inside flow feasible pres e dom insecure
  refine ⟨A.subdivide,B.subdivide,?_⟩
  rw [A.suppress_subdivide,B.suppress_subdivide]
  exact ⟨a.in_hive inside,b.in_hive inside,a,b,disjoint,notRev⟩


/-! Construct a global primitive from a closed ordinary cycle. The
discrete crossing identity telescopes once around the dual cycle as well. -/
namespace Primitive

def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_congr (n : Nat) (f g : Nat → Int) (eq : ∀ j, j < n → f j = g j) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih (fun j hj => eq j (by omega)),eq n (by omega)]

theorem total_sub (n : Nat) (f g : Nat → Int) :
    total n (fun j => f j - g j) = total n f - total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

theorem telescope (n : Nat) (f : Nat → Int) :
    total n (fun j => f (j+1) - f j) = f n - f 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih]; omega

theorem single (n k : Nat) (v : Int) :
    total n (fun j => if j = k then v else 0) = if k < n then v else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total,ih]
    (repeat' split) <;> omega

theorem traversal_canonical (e s : Segment) : traversal e s.src s.dst = if e = s then 1 else 0 := by
  by_cases same : e = s
  · subst s
    simp [traversal,e.distinct,Ne.symm e.distinct]
  · have off : ¬ SameEdge e.src e.dst s.src s.dst := fun h => same (primal_edge_unique e s h).symm
    simp [traversal_avoids e off,same]

end Primitive

namespace OrdinaryCycle
open Primitive

def idx (O : OrdinaryCycle) (j : Nat) : Fin O.count :=
  if h : j < O.count then ⟨j,h⟩ else ⟨0,O.nonempty⟩

theorem idx_next (O : OrdinaryCycle) {j : Nat} (hj : j < O.count) :
    O.idx (j+1) = cyclicNext (O.idx j) := by
  unfold idx cyclicNext
  by_cases h : j+1 < O.count <;> simp [h,hj]

def orient (O : OrdinaryCycle) (i : Fin O.count) (z : Int) : Int :=
  if O.black i = minusFace (O.white i) then z else -z

/-- Integrate all signed horizontal crossings to the left on the same row. -/
def increment (O : OrdinaryCycle) (p : Pt) : Int :=
  total O.count (fun j => O.orient (O.idx j) (rowTerm (O.white (O.idx j)) p))

theorem step_integral (O : OrdinaryCycle) (i : Fin O.count) (s : Segment) :
    O.orient i (rowTerm (O.white i) s.dst) - O.orient i (rowTerm (O.white i) s.src) =
      O.orient i (traversal (O.white i) s.src s.dst) -
        (crossing (O.black (cyclicNext i)) s.src s.dst - crossing (O.black i) s.src s.dst) := by
  have jump := crossing_difference (O.white i) s.src s.dst s.adjacent
  rcases O.passage i with ⟨f,g⟩ | ⟨f,g⟩
  · simp [orient,f,g,different_faces] <;> omega
  · simp [orient,f,g] <;> omega

theorem sum_traversals (O : OrdinaryCycle) (s : Segment) :
    total O.count (fun j => O.orient (O.idx j) (traversal (O.white (O.idx j)) s.src s.dst)) =
      O.signed s := by
  classical
  by_cases hit : ∃ i, O.white i = s
  · obtain ⟨i,hi⟩ := hit
    have starts (f) : O.startsAt s f ↔ O.black i = f := by
      constructor
      · rintro ⟨j,hj,b⟩
        exact O.whiteSimple (hj.trans hi.symm) ▸ b
      · exact fun h => ⟨i,hi,h⟩
    have hsum := total_congr O.count (fun j => O.orient (O.idx j) (traversal (O.white (O.idx j)) s.src s.dst))
      (fun j => if j = i.val then O.orient i 1 else 0) (by
        intro j hj
        dsimp only
        rw [traversal_canonical]
        by_cases eq : j = i.val
        · have e : O.idx j = i := by apply Fin.ext; simp [idx,hj,eq]
          rw [e,hi,if_pos rfl,if_pos eq]
        · have ne : O.white (O.idx j) ≠ s := by
            intro hh
            have num := congrArg Fin.val (O.whiteSimple (hh.trans hi.symm))
            exact eq (by simpa [idx,hj] using num)
          simp [ne,eq,orient])
    rw [hsum,single,if_pos i.isLt]
    obtain h | h := O.passage i
    · simp [orient,signed,starts,h.1,hi,different_faces]
    · simp [orient,signed,starts,h.1,hi,Ne.symm (different_faces s)]
  · have empty (f) : ¬ O.startsAt s f := fun ⟨i,eq,_⟩ => hit ⟨i,eq⟩
    have hsum := total_congr O.count (fun j => O.orient (O.idx j) (traversal (O.white (O.idx j)) s.src s.dst))
      (fun j => if j = 0 then (0 : Int) else 0) (by
        intro j _
        have ne : O.white (O.idx j) ≠ s := fun eq => hit ⟨_,eq⟩
        simp [traversal_canonical,ne,orient])
    rw [hsum,single]
    simp [signed,empty]

/-- Every closed directed word in this ordinary-cycle representation has
the advertised signed increment. No integrability assumption is needed. -/
theorem signed_primitive (O : OrdinaryCycle) (s : Segment) : O.increment s.dst - O.increment s.src = O.signed s := by
  let F := fun j => crossing (O.black (O.idx j)) s.src s.dst
  let J := fun j => O.orient (O.idx j) (traversal (O.white (O.idx j)) s.src s.dst)
  have tail : F O.count = F 0 := by simp [F,idx,O.nonempty]
  unfold increment
  rw [← total_sub]
  calc
    _ = total O.count (fun j => J j - (F (j+1) - F j)) := by
      apply total_congr
      intro j hj
      simpa only [J,F,O.idx_next hj] using O.step_integral (O.idx j) s
    _ = total O.count J - (F O.count - F 0) := by rw [total_sub,telescope]
    _ = O.signed s := by rw [tail,Int.sub_self,Int.sub_zero]; exact O.sum_traversals s

theorem canonical_throughputs (O : OrdinaryCycle) (n : Nat) : O.Throughputs n O.increment :=
  fun s _ _ => O.signed_primitive s

end OrdinaryCycle


def topChanges : Bool → Bool → Int × Int
  | false,false | true,true => (-1,-1)
  | false,true => (-2,0)
  | true,false => (0,-2)

theorem table_arithmetic (b c : Bool) :
    (oldChange true b c d3,oldChange true b c d4) = topChanges b c := by
  cases b <;> cases c <;> rfl

theorem reflected_table_arithmetic (b a : Bool) :
    (oldChange a b true d3,oldChange a b true d2) = topChanges b a := by
  cases b <;> cases a <;> rfl

theorem site_count (n : Nat) : 2 * (hiveSites n).length = (n+1)*(n+2) := by
  have asRows (k : Nat) : (hiveSites k).length = ((List.range (k+1)).map (fun i => k-i+1)).sum := by
    simp [hiveSites,List.length_flatMap,Function.comp_def]
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : (hiveSites (n+1)).length = n+2+(hiveSites n).length := by
      rw [asRows (n+1),asRows n,List.range_succ_eq_map (n := n+1)]
      simp [List.map_map,Function.comp_def]
    rw [step,Nat.mul_add,ih]
    simp [Nat.add_mul,Nat.mul_add]
    omega

/-- The measured source increment can instead be constructed from the
cycle itself. All remaining hypotheses of this version are finite hive
inequalities and membership of the black triangles in the finite board. -/
theorem canonical_ordinary_shortening {n : Nat} {h : Pt → Int} (O : OrdinaryCycle)
    (inside : InHive n O.suppress)
    (feasible : ∀ s, DomainRhombus (Inside n) s → 0 ≤ rh h s)
    (pres : ∀ s, DomainRhombus (Inside n) s → Pres (rh h s) (rh O.increment s))
    (e : Segment) (dom : DomainRhombus (Inside n) e) (insecure : rh h e + rh O.increment e < 0) :
    ∃ U V : OrdinaryCycle, InHive n U.suppress ∧ InHive n V.suppress ∧
      ShorterCut n h O.suppress U.suppress ∧ ShorterCut n h O.suppress V.suppress ∧
      (∃ f t, U.suppress.seen f t ∧ ¬ V.suppress.seen f t) ∧ ¬ ReverseOf U.suppress V.suppress :=
  ordinary_hive_shortening O inside (O.canonical_throughputs n) feasible pres e dom insecure

/-- Twice the updated hive at step one half has nonnegative slack. The
increment vanishes on the rim, so it preserves the given boundary labels. -/
theorem ShorterCut.boundary_half_step {n h C A} (good : ShorterCut n h C A)
    (feasible : ∀ s, DomainRhombus (Inside n) s → 0 ≤ rh h s) :
    ∃ delta, A.Realizes delta ∧ (∀ p, Inside n p → ¬ Interior n p → delta p = 0) ∧
      ∀ s, DomainRhombus (Inside n) s → 0 ≤ rh (fun p => 2*h p + delta p) s := by
  obtain ⟨inc,flow,pres⟩ := good.preserving
  obtain ⟨m,u,norm,_,H⟩ := normalized_hive_data A good.proper flow feasible pres
  obtain ⟨col,rim⟩ := H.boundary
  let delta := fun p => inc p - (m + bit col)
  refine ⟨delta,?_,?_,?_⟩
  · intro s
    have hh := flow s
    dsimp [delta]
    omega
  · intro p dp bp
    simp [delta,norm,rim _ dp bp]
  · intro s ds
    have half := (preserving_half_step (rh h s) (feasible s ds) (u s.src) (u s.dst)
      (u s.tips.1) (u s.tips.2)).mp (H.preserving s ds)
    simp only [rh,slack,delta,norm] at half ⊢
    omega

/-- Local signed passages of an independently supplied label increment are
equivalent to equality with the constructed primitive up to one constant. -/
theorem OrdinaryCycle.source_increment_iff {n g} (O : OrdinaryCycle) (board : InHive n O.suppress) :
    O.Throughputs n g ↔ ∃ k : Int, ∀ p, Inside n p → g p = k + O.increment p := by
  constructor
  · intro h
    let G := extendHeight n g
    have flow : O.suppress.Realizes G := finite_extension board
      (fun s a b => (h s a b).trans (O.suppression_flux s).symm)
    let k := G (0,0) - O.increment (0,0)
    have spread := plane_spread (fun p => G p - O.increment p = k) (0,0) rfl (by
      rintro a b ⟨d,rfl⟩ base
      let s := incident a d
      have f₁ := (flow s).trans (O.suppression_flux s)
      have f₂ := O.signed_primitive s
      rcases incident_endpoints a d with hs | hs
      · change a = s.src ∧ neighbor a d = s.dst at hs
        rw [hs.1] at base
        rw [hs.2]
        omega
      · change a = s.dst ∧ neighbor a d = s.src at hs
        rw [hs.1] at base
        rw [hs.2]
        omega)
    refine ⟨k,?_⟩
    intro p dp
    have atP := spread p
    change extendHeight n g p - O.increment p = k at atP
    simp only [extendHeight,if_pos dp] at atP
    omega
  · rintro ⟨k,agree⟩ s ds dt
    rw [agree _ ds,agree _ dt]
    have eq := O.signed_primitive s
    omega

end HiveLocal


/-! Transitive kernel axiom audit for every named theorem in this file. -/
#print axioms HiveLocal.radial_identity
#print axioms HiveLocal.radial_mirror
#print axioms HiveLocal.preserving_half_step
#print axioms HiveLocal.insecure_iff_bad
#print axioms HiveLocal.both_obtuse_one
#print axioms HiveLocal.five_rhombi_obstruction
#print axioms HiveLocal.top_table
#print axioms HiveLocal.old_mirror
#print axioms HiveLocal.bottom_table
#print axioms HiveLocal.certified_successor
#print axioms HiveLocal.Walk.sum_zero
#print axioms HiveLocal.Walk.constant_on
#print axioms HiveLocal.Segment.adjacent
#print axioms HiveLocal.Segment.distinct
#print axioms HiveLocal.crossing_difference
#print axioms HiveLocal.walk_jump
#print axioms HiveLocal.traversal_avoids
#print axioms HiveLocal.incident_at
#print axioms HiveLocal.sectors_agree
#print axioms HiveLocal.shared_sector
#print axioms HiveLocal.tip_sectors
#print axioms HiveLocal.one_star
#print axioms HiveLocal.one_path_equal
#print axioms HiveLocal.Walk.sum_map
#print axioms HiveLocal.bridge_of_equal_windings
#print axioms HiveLocal.tips_force_bridge
#print axioms HiveLocal.Walk.start_mem
#print axioms HiveLocal.Walk.nodes_map
#print axioms HiveLocal.Walk.reach_member
#print axioms HiveLocal.Walk.reach_member_within
#print axioms HiveLocal.Bridge.ne
#print axioms HiveLocal.nonback_avoids_prior
#print axioms HiveLocal.nonback_nodup
#print axioms HiveLocal.nodup_length_le_cover
#print axioms HiveLocal.finite_walk_bound
#print axioms HiveLocal.terminal_or_long
#print axioms HiveLocal.finite_propagation
#print axioms HiveLocal.winding_boundary_step
#print axioms HiveLocal.incident_sides
#print axioms HiveLocal.trace_force_bridge
#print axioms HiveLocal.extreme_bits
#print axioms HiveLocal.bad_colors
#print axioms HiveLocal.bad_is_interior
#print axioms HiveLocal.back_neighbor
#print axioms HiveLocal.back_incident
#print axioms HiveLocal.incident_endpoints
#print axioms HiveLocal.interior_star
#print axioms HiveLocal.radial_realize
#print axioms HiveLocal.frame_injective
#print axioms HiveLocal.bad_edge_symmetric
#print axioms HiveLocal.bad_edge_zero
#print axioms HiveLocal.Walk.reverse
#print axioms HiveLocal.zero_symm
#print axioms HiveLocal.bridge_swap
#print axioms HiveLocal.zero_bridge_of_bad
#print axioms HiveLocal.bad_forest
#print axioms HiveLocal.cut_false
#print axioms HiveLocal.cut_one
#print axioms HiveLocal.cut_base
#print axioms HiveLocal.cut_across
#print axioms HiveLocal.cut_neighbor
#print axioms HiveLocal.adj_symm
#print axioms HiveLocal.rhombus_neighbors
#print axioms HiveLocal.off_contact_preserves
#print axioms HiveLocal.contact_five
#print axioms HiveLocal.frames_of_bad
#print axioms HiveLocal.far_endpoints
#print axioms HiveLocal.data_at_star
#print axioms HiveLocal.whole_cut_obstruction
#print axioms HiveLocal.step_sound
#print axioms HiveLocal.advance_cut
#print axioms HiveLocal.mem_hiveSites
#print axioms HiveLocal.inside_bad_edge
#print axioms HiveLocal.hive_terminal_cut
#print axioms HiveLocal.Regression.simultaneous
#print axioms HiveLocal.Regression.unit_slacks
#print axioms HiveLocal.Regression.fixture_bad
#print axioms HiveLocal.Regression.fixture_preserves
#print axioms HiveLocal.Regression.zero_bypass
#print axioms HiveLocal.Regression.disconnected_tips
#print axioms HiveLocal.face_floor_attained
#print axioms HiveLocal.floor_formula
#print axioms HiveLocal.floor_active
#print axioms HiveLocal.int_spread
#print axioms HiveLocal.plane_spread
#print axioms HiveLocal.normalize_trace
#print axioms HiveLocal.ProjectedCycle.no_reverse
#print axioms HiveLocal.ProjectedCycle.active_iff
#print axioms HiveLocal.ProjectedCycle.unit
#print axioms HiveLocal.ProjectedCycle.point_next
#print axioms HiveLocal.ProjectedCycle.covering_walk
#print axioms HiveLocal.ProjectedCycle.trace
#print axioms HiveLocal.ProjectedCycle.normalized_bits
#print axioms HiveLocal.constant_on_rim
#print axioms HiveLocal.normalized_rh
#print axioms HiveLocal.bit_injective
#print axioms HiveLocal.normalized_hive_data
#print axioms HiveLocal.source_direction
#print axioms HiveLocal.projected_cycle_terminal_cuts
#print axioms HiveLocal.cut_agrees_or_constant
#print axioms HiveLocal.rim_endpoints
#print axioms HiveLocal.cut_boundary_constant
#print axioms HiveLocal.Reach.extend
#print axioms HiveLocal.Reach.trans
#print axioms HiveLocal.colored_symm
#print axioms HiveLocal.reach_color
#print axioms HiveLocal.common_corners
#print axioms HiveLocal.corner_neighbors
#print axioms HiveLocal.reaches_corner
#print axioms HiveLocal.component_across
#print axioms HiveLocal.component_frontier
#print axioms HiveLocal.plane_color_connected
#print axioms HiveLocal.inner_neighbor_inside
#print axioms HiveLocal.restrict_color_path
#print axioms HiveLocal.hive_bit_classes_connected
#print axioms HiveLocal.partition_after_removal
#print axioms HiveLocal.lift_deleted_color
#print axioms HiveLocal.component_cut_is_bond
#print axioms HiveLocal.different_faces
#print axioms HiveLocal.dual_edge_unique
#print axioms HiveLocal.chord_positions
#print axioms HiveLocal.Arc.distance_lt
#print axioms HiveLocal.Arc.endpoints
#print axioms HiveLocal.Arc.index_inj
#print axioms HiveLocal.Arc.index_succ
#print axioms HiveLocal.Arc.distance_bounds
#print axioms HiveLocal.Arc.vertex_last
#print axioms HiveLocal.Arc.vertex_next
#print axioms HiveLocal.Arc.closure_edges
#print axioms HiveLocal.cross_local
#print axioms HiveLocal.cross_flip
#print axioms HiveLocal.fall_unique
#print axioms HiveLocal.fall_from_rise
#print axioms HiveLocal.bit_boundary
#print axioms HiveLocal.ProjectedCycle.out_unique
#print axioms HiveLocal.ProjectedCycle.has_predecessor
#print axioms HiveLocal.ProjectedCycle.spread
#print axioms HiveLocal.arc_matches
#print axioms HiveLocal.same_edge_trans
#print axioms HiveLocal.primal_edge_unique
#print axioms HiveLocal.cross_between
#print axioms HiveLocal.cycle_signs
#print axioms HiveLocal.flux_of_crossings
#print axioms HiveLocal.extension_inside
#print axioms HiveLocal.extension_active
#print axioms HiveLocal.proper_of_cut
#print axioms HiveLocal.cut_support
#print axioms HiveLocal.directed_cut_realization
#print axioms HiveLocal.same_edge_inverse
#print axioms HiveLocal.same_edge_fixed
#print axioms HiveLocal.two_new_half_edges
#print axioms HiveLocal.Walk.end_mem
#print axioms HiveLocal.Ends.endpoint_walk
#print axioms HiveLocal.Ends.terminal_side
#print axioms HiveLocal.opposite_destinations
#print axioms HiveLocal.retained_unique
#print axioms HiveLocal.terminal_output
#print axioms HiveLocal.three_starts
#print axioms HiveLocal.single_chords_exclude_reversal
#print axioms HiveLocal.projected_shortening
#print axioms HiveLocal.tip_corners
#print axioms HiveLocal.rim_lacks_tip
#print axioms HiveLocal.in_hive_proper
#print axioms HiveLocal.finite_extension
#print axioms HiveLocal.rh_extended
#print axioms HiveLocal.finite_hive_shortening
#print axioms HiveLocal.ShorterCut.in_hive
#print axioms HiveLocal.no_infinite_bad_walk
#print axioms HiveLocal.Regression.fixture_boundary
#print axioms HiveLocal.Regression.fixture_has_no_trace
#print axioms HiveLocal.Regression.demo_in_hive
#print axioms HiveLocal.Regression.demo_throughputs
#print axioms HiveLocal.Regression.demo_shortens
#print axioms HiveLocal.Regression.demo_arcs
#print axioms HiveLocal.swap_endpoints
#print axioms HiveLocal.OrdinaryCycle.at_least_three
#print axioms HiveLocal.OrdinaryCycle.passage_iff
#print axioms HiveLocal.OrdinaryCycle.suppression_flux
#print axioms HiveLocal.ProjectedCycle.suppress_subdivide
#print axioms HiveLocal.ordinary_hive_shortening
#print axioms HiveLocal.Primitive.total_congr
#print axioms HiveLocal.Primitive.total_sub
#print axioms HiveLocal.Primitive.telescope
#print axioms HiveLocal.Primitive.single
#print axioms HiveLocal.Primitive.traversal_canonical
#print axioms HiveLocal.OrdinaryCycle.idx_next
#print axioms HiveLocal.OrdinaryCycle.step_integral
#print axioms HiveLocal.OrdinaryCycle.sum_traversals
#print axioms HiveLocal.OrdinaryCycle.signed_primitive
#print axioms HiveLocal.OrdinaryCycle.canonical_throughputs
#print axioms HiveLocal.table_arithmetic
#print axioms HiveLocal.reflected_table_arithmetic
#print axioms HiveLocal.site_count
#print axioms HiveLocal.canonical_ordinary_shortening
#print axioms HiveLocal.ShorterCut.boundary_half_step
#print axioms HiveLocal.OrdinaryCycle.source_increment_iff
