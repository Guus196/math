import HiveLocal
import Shortening

/-! Rigidity for ordinary directed honeycomb cycles on an integral hive. -/
namespace HiveRigidity

open HiveLocal

abbrev Height := Pt → Int

def SameOrientation (A B : ProjectedCycle) : Prop :=
  ∀ f g, A.seen f g ↔ B.seen f g

private theorem index_next {m} (start i : Fin m) :
    Arc.index start (cyclicNext i) = cyclicNext (Arc.index start i) := by
  by_cases h : i.val + 1 < m
  · simpa only [cyclicNext, dif_pos h] using
      (show Arc.index start ⟨i.val + 1, h⟩ = cyclicNext (Arc.index start i) from
        Arc.index_succ start i.val h)
  · have hs := start.isLt
    have hi := i.isLt
    apply Fin.ext
    by_cases w : start.val + i.val < m <;>
      simp [Arc.index, cyclicNext, h, w, hs] <;> split <;> simp only <;> omega

def rotate (A : ProjectedCycle) (start : Fin A.length) : ProjectedCycle where
  length := A.length
  three := A.three
  face i := A.face (Arc.index start i)
  simple eq := Arc.index_inj start (A.simple eq)
  joined i := by
    simpa only [index_next] using A.joined (Arc.index start i)

theorem rotate_support (A : ProjectedCycle) (start : Fin A.length) :
    SameOrientation (rotate A start) A := by
  intro f g
  constructor
  · rintro ⟨i, hf, hg⟩
    exact ⟨Arc.index start i, hf, by simpa only [rotate, index_next] using hg⟩
  · rintro ⟨i, hf, hg⟩
    refine ⟨⟨Arc.distance start i, Arc.distance_lt start i⟩, ?_, ?_⟩
    · simpa only [rotate, (Arc.endpoints start i).2] using hf
    · simpa only [rotate, index_next, (Arc.endpoints start i).2] using hg

private def firstIndex (A : ProjectedCycle) : Fin A.length :=
  ⟨0, by have := A.three; omega⟩

private theorem aligned_faces {A B : ProjectedCycle} (same : SameOrientation A B)
    (first : A.face (firstIndex A) = B.face (firstIndex B)) (j : Nat)
    (ha : j < A.length) (hb : j < B.length) : A.face ⟨j, ha⟩ = B.face ⟨j, hb⟩ := by
  induction j with
  | zero => exact first
  | succ j ih =>
    let a : Fin A.length := ⟨j, by omega⟩
    let b : Fin B.length := ⟨j, by omega⟩
    have eq : A.face a = B.face b := ih a.isLt b.isLt
    have old : A.seen (A.face a) (A.face (cyclicNext a)) := ⟨a, rfl, rfl⟩
    have new : B.seen (B.face b) (A.face (cyclicNext a)) := eq ▸ (same _ _).mp old
    have other : B.seen (B.face b) (B.face (cyclicNext b)) := ⟨b, rfl, rfl⟩
    simpa only [cyclicNext, a, b, dif_pos ha, dif_pos hb] using B.out_unique new other

private theorem aligned_length_le {A B : ProjectedCycle} (same : SameOrientation A B)
    (first : A.face (firstIndex A) = B.face (firstIndex B)) : B.length ≤ A.length := by
  apply Nat.le_of_not_gt
  intro h
  have three := A.three
  let a : Fin A.length := ⟨A.length - 1, by omega⟩
  let b : Fin B.length := ⟨A.length - 1, by omega⟩
  have eq : A.face a = B.face b := aligned_faces same first _ a.isLt b.isLt
  have last : cyclicNext a = firstIndex A := by
    apply Fin.ext
    simp (disch := omega) [cyclicNext, a, firstIndex]
  have old : A.seen (A.face a) (A.face (firstIndex A)) := ⟨a, rfl, congrArg A.face last.symm⟩
  have new : B.seen (B.face b) (B.face (firstIndex B)) := by
    rw [← eq, ← first]
    exact (same _ _).mp old
  have other : B.seen (B.face b) (B.face (cyclicNext b)) := ⟨b, rfl, rfl⟩
  have ix : firstIndex B = cyclicNext b := B.simple (B.out_unique new other)
  have next : cyclicNext b = ⟨A.length, h⟩ := by
    apply Fin.ext
    simp (disch := omega) [b, cyclicNext]
    split <;> simp only <;> omega
  rw [next] at ix
  have val : (0 : Nat) = A.length := congrArg Fin.val ix
  omega

private theorem projected_eq {A B : ProjectedCycle} (len : A.length = B.length)
    (faces : ∀ j (ha : j < A.length) (hb : j < B.length), A.face ⟨j, ha⟩ = B.face ⟨j, hb⟩) :
    A = B := by
  cases A
  cases B
  cases len
  congr
  exact funext fun i => faces i.val i.isLt i.isLt

/-- In the suppressed graph a directed support class is exactly a cyclic
renumbering class. The white midpoint is unique for each pair of faces. -/
theorem sameOrientation_iff_rotate {A B : ProjectedCycle} :
    SameOrientation A B ↔ ∃ start, A = rotate B start := by
  constructor
  · intro same
    let a := firstIndex A
    obtain ⟨b, hb, _⟩ := (same _ _).mp
      (show A.seen (A.face a) (A.face (cyclicNext a)) from ⟨a, rfl, rfl⟩)
    let R := rotate B b
    have sameR : SameOrientation A R := fun f g => (same f g).trans (rotate_support B b f g).symm
    have first : A.face (firstIndex A) = R.face (firstIndex R) := by
      simpa only [R, rotate, firstIndex, (Arc.endpoints b b).1] using hb
    have len : A.length = R.length := Nat.le_antisymm
      (aligned_length_le (fun f g => (sameR f g).symm) first.symm)
      (aligned_length_le sameR first)
    exact ⟨b, projected_eq len (aligned_faces sameR first)⟩
  · rintro ⟨start, rfl⟩
    exact rotate_support B start

def rotateOrdinary (O : OrdinaryCycle) (start : Fin O.count) : OrdinaryCycle where
  count := O.count
  nonempty := O.nonempty
  black i := O.black (Arc.index start i)
  white i := O.white (Arc.index start i)
  blackSimple eq := Arc.index_inj start (O.blackSimple eq)
  whiteSimple eq := Arc.index_inj start (O.whiteSimple eq)
  passage i := by simpa only [index_next] using O.passage (Arc.index start i)

private theorem ordinary_eq_of_suppress_eq {A B : OrdinaryCycle} (same : A.suppress = B.suppress) : A = B := by
  have length : A.count = B.count := congrArg ProjectedCycle.length same
  have point (j : Nat) (ha : j < A.count) (hb : j < B.count) : A.black ⟨j, ha⟩ = B.black ⟨j, hb⟩ := by
    have eq := congrArg (fun C : ProjectedCycle => C.point j) same
    simpa [ProjectedCycle.point, OrdinaryCycle.suppress, ha, hb] using eq
  cases A with
  | mk count _ black white _ _ passage =>
    cases B with
    | mk other _ otherBlack otherWhite _ _ otherPassage =>
      change count = other at length
      subst other
      have blackEq : black = otherBlack := funext (fun i => point i.val i.isLt i.isLt)
      subst otherBlack
      have whiteEq : white = otherWhite := funext (fun i =>
        (dual_edge_unique _ _ (same_edge_trans (passage i) (same_edge_inverse (otherPassage i)))).symm)
      subst otherWhite
      rfl

/-- Cyclic renumbering respects both black faces and white midpoints. -/
theorem ordinary_sameOrientation_iff_rotate {A B : OrdinaryCycle} :
    SameOrientation A.suppress B.suppress ↔ ∃ start, A = rotateOrdinary B start := by
  constructor
  · intro same
    obtain ⟨start, eq⟩ := sameOrientation_iff_rotate.mp same
    exact ⟨start, ordinary_eq_of_suppress_eq eq⟩
  · rintro ⟨start, rfl⟩
    exact rotate_support B.suppress start

private theorem next_rev_next {m} (i : Fin m) :
    cyclicNext (Fin.rev (cyclicNext i)) = Fin.rev i := by
  have hi := i.isLt
  apply Fin.ext
  by_cases h : i.val + 1 < m <;>
    simp [cyclicNext, h] <;> split <;> simp only <;> omega

def reverse (A : ProjectedCycle) : ProjectedCycle where
  length := A.length
  three := A.three
  face i := A.face (Fin.rev i)
  simple eq := Fin.rev_inj.mp (A.simple eq)
  joined i := by
    obtain ⟨e, ends⟩ := A.joined (Fin.rev (cyclicNext i))
    rw [next_rev_next] at ends
    exact ⟨e, swap_endpoints ends⟩

theorem reverse_support (A : ProjectedCycle) (f g : Face) :
    (reverse A).seen f g ↔ A.seen g f := by
  constructor
  · rintro ⟨i, hf, hg⟩
    exact ⟨Fin.rev (cyclicNext i), hg, by simpa only [next_rev_next] using hf⟩
  · rintro ⟨i, hg, hf⟩
    refine ⟨Fin.rev (cyclicNext i), ?_, ?_⟩
    · simpa only [reverse, Fin.rev_rev] using hf
    · simpa only [reverse, next_rev_next, Fin.rev_rev] using hg

def reverseOrdinary (O : OrdinaryCycle) : OrdinaryCycle where
  count := O.count
  nonempty := O.nonempty
  black i := O.black (Fin.rev i)
  white i := O.white (Fin.rev (cyclicNext i))
  blackSimple eq := Fin.rev_inj.mp (O.blackSimple eq)
  whiteSimple eq := by
    have successor := Fin.rev_inj.mp (O.whiteSimple eq)
    have previous := congrArg (fun j => cyclicNext (Fin.rev j)) successor
    simpa only [next_rev_next, Fin.rev_inj] using previous
  passage i := by
    have pass := O.passage (Fin.rev (cyclicNext i))
    rw [next_rev_next] at pass
    exact swap_endpoints pass

theorem ordinary_reverse_iff_rotate {A B : OrdinaryCycle} :
    ReverseOf A.suppress B.suppress ↔ ∃ start, A = rotateOrdinary (reverseOrdinary B) start := by
  rw [← ordinary_sameOrientation_iff_rotate]
  exact ⟨fun h f g => (h f g).trans (reverse_support B.suppress f g).symm,
    fun h f g => (h f g).trans (reverse_support B.suppress f g)⟩

abbrev BoardCycle (n : Nat) := { A : ProjectedCycle // InHive n A }

instance (n : Nat) : Setoid (BoardCycle n) where
  r A B := SameOrientation A.val B.val
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h f g => (h f g).symm,
    fun h k f g => (h f g).trans (k f g)⟩

def Cycle (n : Nat) := Quotient (inferInstance : Setoid (BoardCycle n))

def Cycle.ofBoard {n} (A : BoardCycle n) : Cycle n := Quotient.mk _ A

theorem Cycle.ofBoard_eq_iff {n} {A B : BoardCycle n} :
    Cycle.ofBoard A = Cycle.ofBoard B ↔ SameOrientation A.val B.val := by
  change Quotient.mk _ A = Quotient.mk _ B ↔ A ≈ B
  exact ⟨Quotient.exact, Quotient.sound⟩

def Cycle.length {n} (c : Cycle n) : Nat :=
  Quotient.lift (fun A : BoardCycle n => A.val.length) (by
    intro A B same
    obtain ⟨i, h⟩ := sameOrientation_iff_rotate.mp same
    exact (congrArg ProjectedCycle.length h).trans (show (rotate B.val i).length = B.val.length from rfl)) c

private def reverseBoard {n} (A : BoardCycle n) : BoardCycle n :=
  ⟨reverse A.val, fun i => A.property (Fin.rev i)⟩

def Cycle.rev {n} (c : Cycle n) : Cycle n :=
  Quotient.lift (fun A => Cycle.ofBoard (reverseBoard A)) (by
    intro A B same
    apply Cycle.ofBoard_eq_iff.mpr
    intro f g
    exact (reverse_support A.val f g).trans ((same g f).trans (reverse_support B.val f g).symm)) c

theorem Cycle.rev_rev {n} (c : Cycle n) : c.rev.rev = c := by
  refine Quotient.inductionOn c ?_
  intro A
  apply Cycle.ofBoard_eq_iff.mpr
  exact fun f g => (reverse_support _ f g).trans (reverse_support _ g f)

theorem Cycle.ofBoard_eq_rev_iff {n} {A B : BoardCycle n} :
    Cycle.ofBoard A = (Cycle.ofBoard B).rev ↔ ReverseOf A.val B.val :=
  Cycle.ofBoard_eq_iff.trans ⟨fun h f g => (h f g).trans (reverse_support B.val f g),
    fun h f g => (h f g).trans (reverse_support B.val f g).symm⟩

private theorem primitive_unique {g h : Height} (anchor : g (0,0) = h (0,0))
    (differences : ∀ e : Segment, g e.dst - g e.src = h e.dst - h e.src) : g = h := by
  funext p
  apply plane_spread (fun q => g q = h q) (0,0) anchor _ p
  rintro a b ⟨d,rfl⟩ eq
  have step := differences (incident a d)
  rcases incident_endpoints a d with ends | ends <;> rw [← ends.1, ← ends.2] at step <;> omega

private noncomputable def boardIncrement {n} (A : BoardCycle n) : Height :=
  fun p => extendHeight n A.val.subdivide.increment p - A.val.subdivide.increment (0,0)

private theorem boardIncrement_realizes {n} (A : BoardCycle n) :
    A.val.Realizes (boardIncrement A) := by
  have flow : LocalThroughputs n A.val A.val.subdivide.increment := by
    intro e src dst
    rw [← A.val.suppress_subdivide, A.val.subdivide.suppression_flux]
    exact A.val.subdivide.canonical_throughputs n e src dst
  intro e
  have h := finite_extension A.property flow e
  dsimp only [boardIncrement]
  omega

private theorem boardIncrement_origin {n} (A : BoardCycle n) : boardIncrement A (0,0) = 0 := by
  have inside : Inside n (0,0) := by simp [Inside]
  simp [boardIncrement, extendHeight, inside]

private theorem boardIncrement_boundary {n} (A : BoardCycle n) {p : Pt} (rim : ¬ Interior n p) :
    boardIncrement A p = 0 := by
  by_cases inside : Inside n p
  · have eq := constant_on_rim (boardIncrement A) (fun e he => by
      have h := boardIncrement_realizes A e
      have inactive := in_hive_proper A.property e he
      simp [ProjectedCycle.flux, inactive.1, inactive.2] at h
      omega) inside rim
    exact eq.trans (boardIncrement_origin A)
  · simp [boardIncrement, extendHeight, inside]

noncomputable def Cycle.increment {n} (c : Cycle n) : Height :=
  Quotient.lift boardIncrement (by
    intro A B same
    apply primitive_unique ((boardIncrement_origin A).trans (boardIncrement_origin B).symm)
    intro e
    rw [boardIncrement_realizes A e, boardIncrement_realizes B e]
    change SameOrientation A.val B.val at same
    simp only [ProjectedCycle.flux, same (minusFace e) (plusFace e), same (plusFace e) (minusFace e)]) c

theorem Cycle.increment_boundary {n} (c : Cycle n) {p : Pt} (rim : ¬ Interior n p) :
    c.increment p = 0 :=
  Quotient.inductionOn c fun A => boardIncrement_boundary A rim

theorem Cycle.increment_rev {n} (c : Cycle n) :
    c.rev.increment = fun p => - c.increment p := by
  refine Quotient.inductionOn c ?_
  intro A
  change boardIncrement (reverseBoard A) = fun p => -boardIncrement A p
  apply primitive_unique
  · simp [boardIncrement_origin]
  · intro e
    change boardIncrement (reverseBoard A) e.dst - boardIncrement (reverseBoard A) e.src =
      -boardIncrement A e.dst - -boardIncrement A e.src
    rw [boardIncrement_realizes (reverseBoard A) e]
    have original := boardIncrement_realizes A e
    simp only [ProjectedCycle.flux, reverseBoard, reverse_support] at original ⊢
    omega

def Feasible (n : Nat) (h : Height) : Prop :=
  ∀ e, DomainRhombus (Inside n) e → 0 ≤ rh h e

def Preserving {n} (h : Height) (c : Cycle n) : Prop :=
  ∀ e, DomainRhombus (Inside n) e → Pres (rh h e) (rh c.increment e)

def Secure {n} (h : Height) (c : Cycle n) : Prop :=
  ∀ e, DomainRhombus (Inside n) e → 0 ≤ rh h e + rh c.increment e

theorem secure_preserving {n h} {c : Cycle n} (hs : Secure h c) : Preserving h c := by
  intro e dom flat
  simpa only [flat, Int.zero_add] using hs e dom

private theorem same_rh_of_realizes {A : ProjectedCycle} {g h : Height}
    (hg : A.Realizes g) (hh : A.Realizes h) (e : Segment) : rh g e = rh h e := by
  let k := g (0,0) - h (0,0)
  have eq : g = fun p => k + h p := by
    apply primitive_unique
    · dsimp [k]
      omega
    · intro s
      have fg := hg s
      have fh := hh s
      omega
  simp only [rh, slack, eq]
  omega

private theorem ordinary_rh {n} (O : OrdinaryCycle) (board : InHive n O.suppress) (e : Segment) :
    rh (Cycle.ofBoard ⟨O.suppress, board⟩).increment e = rh O.increment e :=
  same_rh_of_realizes (boardIncrement_realizes _) (fun s =>
    (O.signed_primitive s).trans (O.suppression_flux s).symm) e

private theorem cut_preserving {n h C} {A : BoardCycle n} (cut : ShorterCut n h C A.val) :
    Preserving h (Cycle.ofBoard A) := by
  obtain ⟨g, flow, pres⟩ := cut.preserving
  intro e dom
  change Pres (rh h e) (rh (boardIncrement A) e)
  rw [same_rh_of_realizes (boardIncrement_realizes A) flow e]
  exact pres e dom

/-- The kernel shortening certificate supplies exactly the data required by
the abstract induction, with inequality in the quotient and against reversal. -/
theorem shorten_preserving {n h} (feasible : Feasible n h) (c : Cycle n)
    (pres : Preserving h c) (insecure : ¬ Secure h c) :
    ∃ a b : Cycle n, Preserving h a ∧ Preserving h b ∧
      a.length < c.length ∧ b.length < c.length ∧ a ≠ b ∧ a ≠ b.rev := by
  induction c using Quotient.inductionOn with
  | _ A =>
    let O := A.val.subdivide
    have board : InHive n O.suppress := by simpa only [O, ProjectedCycle.suppress_subdivide] using A.property
    have parent : Cycle.ofBoard ⟨O.suppress, board⟩ = Cycle.ofBoard A := by
      apply Cycle.ofBoard_eq_iff.mpr
      simp [O, ProjectedCycle.suppress_subdivide, SameOrientation]
    have rhParent (e : Segment) : rh (Cycle.ofBoard A).increment e = rh O.increment e :=
      parent ▸ ordinary_rh O board e
    have preserving e (dom : DomainRhombus (Inside n) e) : Pres (rh h e) (rh O.increment e) := by
      rw [← rhParent e]
      exact pres e dom
    have bad : ∃ e, DomainRhombus (Inside n) e ∧ rh h e + rh O.increment e < 0 := by
      apply Classical.byContradiction
      intro none
      apply insecure
      intro e dom
      change 0 ≤ rh h e + rh (Cycle.ofBoard A).increment e
      rw [rhParent e]
      exact Int.le_of_not_gt (fun bad => none ⟨e, dom, bad⟩)
    obtain ⟨e, dom, bad⟩ := bad
    obtain ⟨U, V, hu, hv, cu, cv, ⟨f, t, hit, miss⟩, notReverse⟩ :=
      canonical_ordinary_shortening O board feasible preserving e dom bad
    let a : BoardCycle n := ⟨U.suppress, hu⟩
    let b : BoardCycle n := ⟨V.suppress, hv⟩
    refine ⟨Cycle.ofBoard a, Cycle.ofBoard b, cut_preserving cu, cut_preserving cv, ?_, ?_, ?_, ?_⟩
    · simpa only [Cycle.length, Cycle.ofBoard, a, O, ProjectedCycle.suppress_subdivide] using cu.shorter
    · simpa only [Cycle.length, Cycle.ofBoard, b, O, ProjectedCycle.suppress_subdivide] using cv.shorter
    · exact fun eq => miss ((Cycle.ofBoard_eq_iff.mp eq f t).mp hit)
    · exact fun eq => notReverse (Cycle.ofBoard_eq_rev_iff.mp eq)

abbrev PreservingCycle (n : Nat) (h : Height) := { c : Cycle n // Preserving h c }

/-- Reversal on a preserving subtype is totalized by the identity when the
reverse fails to preserve. The abstract contradiction only uses the two
possibilities displayed by this definition. -/
private noncomputable def preservingReverse {n h} (c : PreservingCycle n h) : PreservingCycle n h := by
  classical
  exact if hp : Preserving h c.val.rev then ⟨c.val.rev, hp⟩ else c

theorem preserving_secure {n h} (feasible : Feasible n h)
    (uniquePair : ∀ a b : Cycle n, Secure h a → Secure h b → a = b ∨ a = b.rev)
    {c : Cycle n} (pres : Preserving h c) : Secure h c := by
  classical
  have all := KTT.Cycles.secure_of_shortening
    (Cycle := PreservingCycle n h) (fun x => x.val.length)
    (fun x => Secure h x.val) preservingReverse
    (by
      intro a b sa sb
      rcases uniquePair a.val b.val sa sb with same | backwards
      · exact Or.inl (Subtype.ext same)
      · have hb : Preserving h b.val.rev := backwards ▸ a.property
        exact Or.inr (Subtype.ext (by simpa only [preservingReverse, dif_pos hb] using backwards)))
    (by
      intro p hp
      obtain ⟨a, b, pa, pb, la, lb, distinct, opposite⟩ :=
        shorten_preserving feasible p.val p.property hp
      refine ⟨⟨a, pa⟩, ⟨b, pb⟩, la, lb, fun eq => distinct (congrArg Subtype.val eq), ?_⟩
      intro eq
      have val := congrArg Subtype.val eq
      by_cases hr : Preserving h b.rev
      · exact opposite (by simpa only [preservingReverse, dif_pos hr] using val)
      · exact distinct (by simpa only [preservingReverse, dif_neg hr] using val))
  exact all ⟨c, pres⟩

def OnlySecurePair {n} (h : Height) (v : Cycle n) : Prop :=
  Secure h v ∧ Secure h v.rev ∧ ∀ c, Secure h c → c = v ∨ c = v.rev

theorem preserving_eq_or_rev {n h} {v c : Cycle n} (feasible : Feasible n h)
    (only : OnlySecurePair h v) (pres : Preserving h c) : c = v ∨ c = v.rev := by
  apply only.2.2 c
  apply preserving_secure feasible _ pres
  intro a b sa sb
  rcases only.2.2 a sa with ha | ha <;> rcases only.2.2 b sb with hb | hb <;> rw [ha, hb]
  · exact Or.inl rfl
  · exact Or.inr (v.rev_rev).symm
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem flux_plus_iff (A : ProjectedCycle) (e : Segment) :
    A.flux e = 1 ↔ A.seen (minusFace e) (plusFace e) := by
  by_cases hp : A.seen (minusFace e) (plusFace e)
  · simp [ProjectedCycle.flux, hp, A.no_reverse hp]
  · by_cases hm : A.seen (plusFace e) (minusFace e) <;> simp [ProjectedCycle.flux, hp, hm]

private theorem flux_minus_iff (A : ProjectedCycle) (e : Segment) :
    A.flux e = -1 ↔ A.seen (plusFace e) (minusFace e) := by
  by_cases hm : A.seen (plusFace e) (minusFace e)
  · simp [ProjectedCycle.flux, hm, A.no_reverse hm]
  · by_cases hp : A.seen (minusFace e) (plusFace e) <;> simp [ProjectedCycle.flux, hp, hm]

private theorem seen_of_same_flux {A B : ProjectedCycle} (flux : ∀ e, A.flux e = B.flux e)
    {f g : Face} (seen : A.seen f g) : B.seen f g := by
  obtain ⟨i, rfl, rfl⟩ := seen
  obtain ⟨e, ends⟩ := A.joined i
  have hit : A.seen (A.face i) (A.face (cyclicNext i)) := ⟨i, rfl, rfl⟩
  rcases ends with ⟨origin, target⟩ | ⟨origin, target⟩
  · rw [origin, target] at hit ⊢
    exact (flux_minus_iff B e).mp ((flux e).symm.trans ((flux_minus_iff A e).mpr hit))
  · rw [origin, target] at hit ⊢
    exact (flux_plus_iff B e).mp ((flux e).symm.trans ((flux_plus_iff A e).mpr hit))

theorem Cycle.increment_injective {n} {a b : Cycle n} (eq : a.increment = b.increment) : a = b := by
  revert eq
  refine Quotient.inductionOn₂ a b ?_
  intro A B eq
  change boardIncrement A = boardIncrement B at eq
  have flux (e : Segment) : A.val.flux e = B.val.flux e := by
    rw [← boardIncrement_realizes A e, ← boardIncrement_realizes B e, eq]
  exact Cycle.ofBoard_eq_iff.mpr (fun _ _ =>
    ⟨seen_of_same_flux flux, seen_of_same_flux (fun e => (flux e).symm)⟩)

theorem Cycle.increment_primitive {n} (c : Cycle n) :
    ∃ e : Segment, Inside n e.src ∧ Inside n e.dst ∧
      (c.increment e.dst - c.increment e.src = 1 ∨ c.increment e.dst - c.increment e.src = -1) := by
  refine Quotient.inductionOn c ?_
  intro A
  let i := firstIndex A.val
  obtain ⟨e, ends⟩ := A.val.joined i
  have hit : A.val.seen (A.val.face i) (A.val.face (cyclicNext i)) := ⟨i, rfl, rfl⟩
  change ∃ e : Segment, Inside n e.src ∧ Inside n e.dst ∧
    (boardIncrement A e.dst - boardIncrement A e.src = 1 ∨ boardIncrement A e.dst - boardIncrement A e.src = -1)
  have corners := common_corners e
  refine ⟨e, ?_, ?_, ?_⟩
  · rcases ends with h | h
    · exact A.property i _ (h.1.symm ▸ corners.1.1)
    · exact A.property i _ (h.1.symm ▸ corners.1.2)
  · rcases ends with h | h
    · exact A.property i _ (h.1.symm ▸ corners.2.1)
    · exact A.property i _ (h.1.symm ▸ corners.2.2)
  · rw [boardIncrement_realizes A e]
    rcases ends with ⟨origin, target⟩ | ⟨origin, target⟩ <;> rw [origin, target] at hit
    · exact Or.inr ((flux_minus_iff A.val e).mpr hit)
    · exact Or.inl ((flux_plus_iff A.val e).mpr hit)

theorem Cycle.increment_ne_double {n} (c : Cycle n) (g : Height) :
    c.increment ≠ fun p => 2 * g p := by
  intro h
  obtain ⟨e, _, _, jump⟩ := c.increment_primitive
  rw [h] at jump
  dsimp only at jump
  rcases jump with jump | jump <;> omega

theorem Cycle.rev_ne {n} (c : Cycle n) : c.rev ≠ c := by
  intro eq
  have neg := c.increment_rev
  rw [eq] at neg
  obtain ⟨e, _, _, jump⟩ := c.increment_primitive
  have source := congrFun neg e.src
  have target := congrFun neg e.dst
  change c.increment e.src = -c.increment e.src at source
  change c.increment e.dst = -c.increment e.dst at target
  rcases jump with jump | jump <;> omega

private theorem rh_affine (a b : Int) (g h : Height) (e : Segment) :
    rh (fun p => a * g p + b * h p) e = a * rh g e + b * rh h e := by
  simp only [rh, slack, Int.mul_sub, Int.mul_add]
  omega

private theorem rh_add (g h : Height) (e : Segment) :
    rh (fun p => g p + h p) e = rh g e + rh h e := by
  simpa using rh_affine 1 1 g h e

private theorem rh_scale (t : Int) (g : Height) (e : Segment) :
    rh (fun p => t * g p) e = t * rh g e := by
  simpa using rh_affine t 0 g g e

private theorem rh_rev {n} (c : Cycle n) (e : Segment) :
    rh c.rev.increment e = -rh c.increment e := by
  rw [c.increment_rev]
  simp only [rh, slack]
  omega

/-- A single half-step works for every rhombus at an integral feasible point. -/
theorem preserving_iff_half_step {n h} (c : Cycle n) (feasible : Feasible n h) :
    Preserving h c ↔ Feasible n (fun p => 2 * h p + c.increment p) := by
  refine Quotient.inductionOn c ?_
  intro A
  obtain ⟨k, u, norm, _⟩ := A.val.normalized_bits (boardIncrement_realizes A)
  constructor
  · intro pres e dom
    change 0 ≤ rh (fun p => 2 * h p + boardIncrement A p) e
    rw [show (fun p => 2 * h p + boardIncrement A p) =
      (fun p => 2 * h p + 1 * boardIncrement A p) from funext (fun p => by simp),
      rh_affine, Int.one_mul, normalized_rh norm]
    have good := pres e dom
    change Pres (rh h e) (rh (boardIncrement A) e) at good
    rw [normalized_rh norm] at good
    exact (preserving_half_step _ (feasible e dom) _ _ _ _).mp good
  · intro half e dom flat
    have good := half e dom
    change 0 ≤ rh (fun p => 2 * h p + boardIncrement A p) e at good
    rw [show (fun p => 2 * h p + boardIncrement A p) =
      (fun p => 2 * h p + 1 * boardIncrement A p) from funext (fun p => by simp),
      rh_affine, Int.one_mul, flat] at good
    simpa using good

private def ordinaryBoard {n} (O : OrdinaryCycle) (board : InHive n O.suppress) : BoardCycle n :=
  ⟨O.suppress, board⟩

/-- The source-model hypothesis is local signed throughput on each board
edge. At the normalized corner it fixes the additive constant. -/
theorem manuscript_increment_iff {n} (O : OrdinaryCycle) (board : InHive n O.suppress)
    (g : Height) (anchor : g (0,0) = 0) :
    O.Throughputs n g ↔ ∀ p, Inside n p →
      g p = (Cycle.ofBoard (ordinaryBoard O board)).increment p := by
  have flow : LocalThroughputs n O.suppress g ↔ O.Throughputs n g := by
    simp only [LocalThroughputs, OrdinaryCycle.Throughputs, O.suppression_flux]
  constructor
  · intro through p dp
    have real := finite_extension board (flow.mpr through)
    let c := ordinaryBoard O board
    have same : extendHeight n g = boardIncrement c := by
      apply primitive_unique
      · have d : Inside n (0,0) := by simp [Inside]
        simp only [extendHeight, if_pos d, anchor, boardIncrement_origin]
      · intro e
        rw [real e, boardIncrement_realizes c e]
        rfl
    calc
      g p = extendHeight n g p := by simp [extendHeight, dp]
      _ = boardIncrement c p := congrFun same p
  · intro same e src dst
    let c := ordinaryBoard O board
    rw [same _ dst, same _ src]
    change boardIncrement c e.dst - boardIncrement c e.src = O.signed e
    rw [boardIncrement_realizes c e]
    exact O.suppression_flux e

def scaled (t : Nat) (m : Height) : Height := fun p => (t : Int) * m p

def affineHeight (t : Nat) (m d : Height) (k : Int) : Height := fun p => (t : Int) * m p + k * d p

private theorem rh_scaled (t : Nat) (m : Height) (e : Segment) : rh (scaled t m) e = t * rh m e :=
  rh_scale t m e

private theorem rh_affineHeight (t : Nat) (m d : Height) (k : Int) (e : Segment) :
    rh (affineHeight t m d k) e = t * rh m e + k * rh d e :=
  rh_affine t k m d e

/-- Every integral hive with the scaled boundary is a vertex. Values outside
the triangle are fixed along with rim values to give unique representatives. -/
def Fiber (n : Nat) (m : Height) (t : Nat) :=
  { y : Height // Feasible n y ∧ ∀ p, ¬ Interior n p → y p = scaled t m p }

def SecureStep {n m t} (x y : Fiber n m t) : Prop :=
  ∃ c : Cycle n, y.val = fun p => x.val p + c.increment p

def FullConnected (n : Nat) (m : Height) (t : Nat) : Prop :=
  ∀ x y : Fiber n m t, Nonempty (Walk SecureStep x y)

theorem secure_iff_fiber_neighbor {n m t} (x : Fiber n m t) (c : Cycle n) :
    Secure x.val c ↔ ∃ y : Fiber n m t, y.val = fun p => x.val p + c.increment p := by
  constructor
  · intro sec
    refine ⟨⟨fun p => x.val p + c.increment p, ?_, ?_⟩, rfl⟩
    · intro e dom
      rw [rh_add]
      exact sec e dom
    · intro p rim
      change x.val p + c.increment p = scaled t m p
      rw [x.property.2 p rim, c.increment_boundary rim, Int.add_zero]
  · rintro ⟨y, eq⟩ e dom
    have good := y.property.1 e dom
    rwa [eq, rh_add] at good

theorem SecureStep.symm {n m t} {x y : Fiber n m t} (step : SecureStep x y) : SecureStep y x := by
  obtain ⟨c, eq⟩ := step
  refine ⟨c.rev, funext (fun p => ?_)⟩
  rw [c.increment_rev, eq]
  dsimp only
  omega

theorem SecureStep.of_throughputs {n m t} {x y : Fiber n m t} (O : OrdinaryCycle)
    (board : InHive n O.suppress) (through : O.Throughputs n (fun p => y.val p - x.val p)) :
    SecureStep x y := by
  have origin : ¬ Interior n (0,0) := by simp [Interior]
  have anchor : y.val (0,0) - x.val (0,0) = 0 := by
    rw [y.property.2 _ origin, x.property.2 _ origin, Int.sub_self]
  let c := Cycle.ofBoard (ordinaryBoard O board)
  have same := (manuscript_increment_iff O board _ anchor).mp through
  refine ⟨c, funext (fun p => ?_)⟩
  by_cases inside : Inside n p
  · have eq := same p inside
    change y.val p - x.val p = c.increment p at eq
    omega
  · have rim : ¬ Interior n p := by
      intro hi
      simp only [Inside, Interior] at hi inside
      omega
    rw [y.property.2 p rim, x.property.2 p rim, c.increment_boundary rim, Int.add_zero]

/-- An imported connected graph transfers if it covers the whole fibre and
every imported edge has the specified ordinary cycle throughputs. -/
theorem fullConnected_of_source {V : Type} {R : V → V → Prop} {n m t}
    (identify : V → Fiber n m t)
    (covers : ∀ y, ∃ x, identify x = y)
    (connected : ∀ x y, Nonempty (Walk R x y))
    (throughputs : ∀ {x y}, R x y → ∃ O : OrdinaryCycle,
      InHive n O.suppress ∧ O.Throughputs n (fun p => (identify y).val p - (identify x).val p)) :
    FullConnected n m t := by
  have transportEdge {x y : V} (edge : R x y) : SecureStep (identify x) (identify y) := by
    obtain ⟨O, board, through⟩ := throughputs edge
    exact SecureStep.of_throughputs O board through
  have transport {x y : V} (w : Walk R x y) : Walk SecureStep (identify x) (identify y) := by
    induction w with
    | nil => exact .nil _
    | cons edge _ ih => exact .cons (transportEdge edge) ih
  intro x y
  obtain ⟨a, rfl⟩ := covers x
  obtain ⟨b, rfl⟩ := covers y
  obtain ⟨w⟩ := connected a b
  exact ⟨transport w⟩

theorem preserving_scaled_iff {n t h} (positive : 0 < t) (c : Cycle n) :
    Preserving (scaled t h) c ↔ Preserving h c := by
  have nonzero : (t : Int) ≠ 0 := by omega
  constructor
  · intro pres e dom flat
    apply pres e dom
    simp only [rh_scaled, flat, Int.mul_zero]
  · intro pres e dom flat
    apply pres e dom
    rw [rh_scaled] at flat
    exact (Int.mul_eq_zero.mp flat).resolve_left nonzero

def OnScaledLine (t : Nat) (m d y : Height) : Prop := ∃ k : Int, y = affineHeight t m d k

/-- Flat rhombi at the midpoint are flat all along the scaled integral line. -/
theorem scaled_line_flat {n m t y} {v : Cycle n} (forward : Secure m v) (backward : Secure m v.rev)
    (onLine : OnScaledLine t m v.increment y) {e : Segment}
    (dom : DomainRhombus (Inside n) e) (flat : rh m e = 0) : rh y e = 0 := by
  have a := forward e dom
  have b := backward e dom
  rw [rh_rev, flat] at b
  rw [flat] at a
  have delta : rh v.increment e = 0 := by omega
  obtain ⟨k, rfl⟩ := onLine
  simp only [rh_affineHeight, flat, delta, Int.mul_zero, Int.add_zero]

theorem secure_on_scaled_line_eq_or_rev {n m t y} {v c : Cycle n} (feasible : Feasible n m)
    (only : OnlySecurePair m v) (onLine : OnScaledLine t m v.increment y) (sec : Secure y c) :
    c = v ∨ c = v.rev :=
  preserving_eq_or_rev feasible only (fun _ dom flat =>
    secure_preserving sec _ dom (scaled_line_flat only.1 only.2.1 onLine dom flat))

theorem secureStep_stays_on_line {n m t} {v : Cycle n} (feasible : Feasible n m)
    (only : OnlySecurePair m v) {x y : Fiber n m t}
    (onLine : OnScaledLine t m v.increment x.val) (step : SecureStep x y) :
    OnScaledLine t m v.increment y.val := by
  obtain ⟨c, eq⟩ := step
  have sec := (secure_iff_fiber_neighbor x c).mpr ⟨y, eq⟩
  obtain ⟨k, hk⟩ := onLine
  rcases secure_on_scaled_line_eq_or_rev feasible only ⟨k, hk⟩ sec with rfl | rfl
  · refine ⟨k + 1, funext (fun p => ?_)⟩
    rw [eq, hk]
    simp [affineHeight, Int.add_mul, Int.add_assoc]
  · refine ⟨k - 1, funext (fun p => ?_)⟩
    rw [eq, hk, v.increment_rev]
    simp only [affineHeight, Int.sub_mul, Int.one_mul]
    omega

private theorem walk_stays {V : Type} {R : V → V → Prop} {x y : V} (walk : Walk R x y)
    {P : V → Prop} (closed : ∀ {a b}, R a b → P a → P b) (start : P x) : P y := by
  induction walk with
  | nil => exact start
  | cons edge _ ih => exact ih (closed edge start)

theorem reachable_stays_on_line {n m t} {v : Cycle n} (feasible : Feasible n m)
    (only : OnlySecurePair m v) {x y : Fiber n m t}
    (start : OnScaledLine t m v.increment x.val) (reachable : Nonempty (Walk SecureStep x y)) :
    OnScaledLine t m v.increment y.val := by
  obtain ⟨walk⟩ := reachable
  exact walk_stays walk (fun edge onLine => secureStep_stays_on_line feasible only onLine edge) start

def scaledMidpoint {n m} (feasible : Feasible n m) (t : Nat) : Fiber n m t :=
  ⟨scaled t m, fun e dom => by
      rw [rh_scaled]
      exact Int.mul_nonneg (by omega) (feasible e dom),
    fun _ _ => rfl⟩

/-- The only global hypothesis here is connectedness of the entire graph
for this scaled integral boundary. -/
theorem all_scaled_hives_on_line {n m t} {v : Cycle n} (feasible : Feasible n m)
    (only : OnlySecurePair m v) (connected : FullConnected n m t) (y : Fiber n m t) :
    OnScaledLine t m v.increment y.val := by
  let x := scaledMidpoint feasible t
  have start : OnScaledLine t m v.increment x.val := ⟨0, by
    funext p
    simp [x, scaledMidpoint, scaled, affineHeight]⟩
  exact reachable_stays_on_line feasible only start (connected x y)

theorem positive_scales_on_line {n m} {v : Cycle n} (feasible : Feasible n m)
    (only : OnlySecurePair m v) (connected : ∀ t : Nat, 0 < t → FullConnected n m t)
    (t : Nat) (positive : 0 < t) (y : Fiber n m t) : OnScaledLine t m v.increment y.val :=
  all_scaled_hives_on_line feasible only (connected t positive) y

/-- Coverage of the scale-one fibre by three prescribed heights. Feasibility
of each height is supplied where the theorem needs it. -/
def ThreeHivesAtOne (n : Nat) (m d : Height) : Prop :=
  ∀ y : Fiber n m 1, y.val = m ∨ y.val = (fun p => m p + d p) ∨ y.val = (fun p => m p - d p)

private theorem baseFiber {n m h} (feasible : Feasible n h)
    (boundary : ∀ p, ¬ Interior n p → h p = m p) : ∃ y : Fiber n m 1, y.val = h :=
  ⟨⟨h, feasible, fun p rim => by simpa [scaled] using boundary p rim⟩, rfl⟩

private theorem center_height {n m} (feasible : Feasible n m) :
    (scaledMidpoint feasible 1).val = m := by
  funext p
  simp [scaledMidpoint, scaled]

private theorem first_step {V : Type} {R : V → V → Prop} {x y : V}
    (walk : Walk R x y) (distinct : x ≠ y) : ∃ z, R x z := by
  cases walk with
  | nil => exact False.elim (distinct rfl)
  | cons edge _ => exact ⟨_, edge⟩

/-- At scale one, connectedness and the three specified heights supply the
cycle direction and the complete secure reversal pair. -/
theorem onlySecurePair_of_three {n m d} (feasible : Feasible n m)
    (plus : Feasible n (fun p => m p + d p)) (minus : Feasible n (fun p => m p - d p))
    (rim : ∀ p, ¬ Interior n p → d p = 0) (nonzero : d ≠ fun _ => 0)
    (three : ThreeHivesAtOne n m d) (connected : FullConnected n m 1) :
    ∃ v : Cycle n, v.increment = d ∧ OnlySecurePair m v := by
  obtain ⟨right, rightEq⟩ := baseFiber (m := m) plus (fun p r => by rw [rim p r, Int.add_zero])
  obtain ⟨left, leftEq⟩ := baseFiber (m := m) minus (fun p r => by rw [rim p r, Int.sub_zero])
  let x := scaledMidpoint feasible 1
  have xEq : x.val = m := center_height feasible
  have classify {a : Cycle n} {y : Fiber n m 1} (step : y.val = fun p => x.val p + a.increment p) :
      a.increment = d ∨ a.increment = fun p => -d p := by
    rw [xEq] at step
    rcases three y with center | forward | backward
    · exfalso
      apply a.increment_ne_double (fun _ => 0)
      funext p
      have atP : m p = m p + a.increment p := congrFun (center.symm.trans step) p
      omega
    · refine Or.inl (funext (fun p => ?_))
      have atP : m p + d p = m p + a.increment p := congrFun (forward.symm.trans step) p
      omega
    · refine Or.inr (funext (fun p => ?_))
      have atP : m p - d p = m p + a.increment p := congrFun (backward.symm.trans step) p
      change a.increment p = -d p
      omega
  have distinct : x ≠ right := by
    intro eq
    apply nonzero
    funext p
    have atP := congrFun (congrArg Subtype.val eq) p
    rw [xEq, rightEq] at atP
    dsimp only at atP
    omega
  obtain ⟨walk⟩ := connected x right
  obtain ⟨_, c, step⟩ := first_step walk distinct
  have direction : ∃ v : Cycle n, v.increment = d := by
    rcases classify step with forward | backward
    · exact ⟨c, forward⟩
    · exact ⟨c.rev, by simp [c.increment_rev, backward]⟩
  obtain ⟨v, hv⟩ := direction
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · rw [← xEq]
    exact (secure_iff_fiber_neighbor x v).mpr ⟨right, by rw [rightEq, xEq, hv]⟩
  · rw [← xEq]
    refine (secure_iff_fiber_neighbor x v.rev).mpr ⟨left, ?_⟩
    rw [leftEq, xEq, v.increment_rev, hv]
    exact funext (fun _ => Int.sub_eq_add_neg)
  · intro a sec
    rw [← xEq] at sec
    obtain ⟨_, step⟩ := (secure_iff_fiber_neighbor x a).mp sec
    rcases classify step with forward | backward
    · exact Or.inl (Cycle.increment_injective (forward.trans hv.symm))
    · exact Or.inr (Cycle.increment_injective (by simpa only [v.increment_rev, hv] using backward))

private theorem three_rev {n m} {v : Cycle n} (three : ThreeHivesAtOne n m v.increment) :
    ThreeHivesAtOne n m v.rev.increment := by
  intro y
  rw [v.increment_rev]
  rcases three y with center | plus | minus
  · exact Or.inl center
  · exact Or.inr (Or.inr (plus.trans (funext (fun p => by simp))))
  · exact Or.inr (Or.inl (minus.trans (funext (fun _ => Int.sub_eq_add_neg))))

private theorem secure_endpoint_eq_rev {n m} {v c : Cycle n} (forward : Secure m v)
    (three : ThreeHivesAtOne n m v.increment) (s : Secure (fun p => m p + v.increment p) c) :
    c = v.rev := by
  obtain ⟨x, hx⟩ := baseFiber (m := m) (h := fun p => m p + v.increment p)
    (fun e dom => by rw [rh_add]; exact forward e dom)
    (fun p rim => by change m p + v.increment p = m p; rw [v.increment_boundary rim, Int.add_zero])
  rw [← hx] at s
  obtain ⟨y, step⟩ := (secure_iff_fiber_neighbor x c).mp s
  rcases three y with center | plus | minus
  · apply Cycle.increment_injective
    rw [v.increment_rev]
    funext p
    have atP := congrFun (center.symm.trans step) p
    rw [hx] at atP
    dsimp only at atP ⊢
    omega
  · exfalso
    apply c.increment_ne_double (fun _ => 0)
    funext p
    have atP := congrFun (plus.symm.trans step) p
    rw [hx] at atP
    dsimp only at atP
    omega
  · exfalso
    apply c.increment_ne_double (fun p => -v.increment p)
    funext p
    have atP := congrFun (minus.symm.trans step) p
    rw [hx] at atP
    dsimp only at atP
    omega

theorem preserving_endpoint_eq_rev {n m} {v c : Cycle n} (forward : Secure m v)
    (three : ThreeHivesAtOne n m v.increment) (p : Preserving (fun p => m p + v.increment p) c) :
    c = v.rev := by
  apply secure_endpoint_eq_rev forward three
  have endpointFeasible : Feasible n (fun p => m p + v.increment p) := by
    intro e dom
    rw [rh_add]
    exact forward e dom
  apply preserving_secure endpointFeasible _ p
  intro a b sa sb
  exact Or.inl ((secure_endpoint_eq_rev forward three sa).trans (secure_endpoint_eq_rev forward three sb).symm)

def OnScaledSegment (t : Nat) (m d y : Height) : Prop :=
  ∃ k : Int, -(t : Int) ≤ k ∧ k ≤ (t : Int) ∧ y = affineHeight t m d k

private theorem outward_not_secure {n m t} {v : Cycle n} (positive : 0 < t)
    (forward : Secure m v) (three : ThreeHivesAtOne n m v.increment) :
    ¬ Secure (scaled t (fun p => m p + v.increment p)) v := by
  intro sec
  have pres := (preserving_scaled_iff positive v).mp (secure_preserving sec)
  exact v.rev_ne (preserving_endpoint_eq_rev forward three pres).symm

theorem secureStep_stays_on_segment {n m t} (positive : 0 < t) {v : Cycle n} (feasible : Feasible n m)
    (only : OnlySecurePair m v) (three : ThreeHivesAtOne n m v.increment)
    {x y : Fiber n m t} (onSegment : OnScaledSegment t m v.increment x.val) (step : SecureStep x y) :
    OnScaledSegment t m v.increment y.val := by
  obtain ⟨c, eq⟩ := step
  have sec := (secure_iff_fiber_neighbor x c).mpr ⟨y, eq⟩
  obtain ⟨k, low, high, hx⟩ := onSegment
  rcases secure_on_scaled_line_eq_or_rev feasible only ⟨k, hx⟩ sec with rfl | rfl
  · have strict : k < (t : Int) := by
      by_cases atEnd : k = (t : Int)
      · exfalso
        have endpoint : x.val = scaled t (fun p => m p + c.increment p) := by
          rw [hx, atEnd]
          funext p
          simp [scaled, affineHeight, Int.mul_add]
        exact outward_not_secure positive only.1 three (endpoint ▸ sec)
      · omega
    refine ⟨k + 1, by omega, by omega, funext (fun p => ?_)⟩
    rw [eq, hx]
    simp [affineHeight, Int.add_mul, Int.add_assoc]
  · have strict : -(t : Int) < k := by
      by_cases atEnd : -(t : Int) = k
      · exfalso
        have endpoint : x.val = scaled t (fun p => m p + v.rev.increment p) := by
          rw [hx, ← atEnd, v.increment_rev]
          funext p
          simp [scaled, affineHeight, Int.mul_add, Int.neg_mul, Int.mul_neg]
        exact outward_not_secure positive only.2.1 (three_rev three) (endpoint ▸ sec)
      · omega
    refine ⟨k - 1, by omega, by omega, funext (fun p => ?_)⟩
    rw [eq, hx, v.increment_rev]
    simp only [affineHeight, Int.sub_mul, Int.one_mul]
    omega

theorem all_scaled_hives_on_segment {n m t} (positive : 0 < t) {v : Cycle n}
    (feasible : Feasible n m) (only : OnlySecurePair m v) (three : ThreeHivesAtOne n m v.increment)
    (connected : FullConnected n m t) (y : Fiber n m t) : OnScaledSegment t m v.increment y.val := by
  let x := scaledMidpoint feasible t
  have start : OnScaledSegment t m v.increment x.val := ⟨0, by omega, by omega, by
    funext p
    simp [x, scaledMidpoint, scaled, affineHeight]⟩
  obtain ⟨walk⟩ := connected x y
  exact walk_stays walk (fun edge onSegment =>
    secureStep_stays_on_segment positive feasible only three onSegment edge) start

theorem scaled_segment_in_fiber {n m t y} {v : Cycle n} (forward : Secure m v) (backward : Secure m v.rev)
    (onSegment : OnScaledSegment t m v.increment y) :
    Feasible n y ∧ ∀ p, ¬ Interior n p → y p = scaled t m p := by
  obtain ⟨k, low, high, rfl⟩ := onSegment
  constructor
  · intro e dom
    rw [rh_affineHeight]
    have a := forward e dom
    have b := backward e dom
    rw [rh_rev] at b
    by_cases nonneg : 0 ≤ rh v.increment e
    · have h₁ := Int.mul_nonneg (by omega : 0 ≤ (t : Int) + k) nonneg
      have h₂ := Int.mul_nonneg (by omega : 0 ≤ (t : Int)) (by omega : 0 ≤ rh m e - rh v.increment e)
      rw [Int.add_mul] at h₁
      rw [Int.mul_sub] at h₂
      omega
    · have h₁ := Int.mul_nonneg (by omega : 0 ≤ (t : Int) - k) (by omega : 0 ≤ -rh v.increment e)
      have h₂ := Int.mul_nonneg (by omega : 0 ≤ (t : Int)) a
      rw [Int.sub_mul, Int.mul_neg, Int.mul_neg] at h₁
      rw [Int.mul_add] at h₂
      omega
  · intro p rim
    simp [affineHeight, scaled, v.increment_boundary rim]

/-- Exact lattice segment at every positive scale, from three specified
scale-one heights and connectedness of the entire graph on each scale. -/
theorem positive_scales_exact_segment {n m d} (feasible : Feasible n m)
    (plus : Feasible n (fun p => m p + d p)) (minus : Feasible n (fun p => m p - d p))
    (rim : ∀ p, ¬ Interior n p → d p = 0) (nonzero : d ≠ fun _ => 0)
    (three : ThreeHivesAtOne n m d) (connected : ∀ t : Nat, 0 < t → FullConnected n m t)
    (t : Nat) (positive : 0 < t) (y : Height) :
    (Feasible n y ∧ ∀ p, ¬ Interior n p → y p = scaled t m p) ↔ OnScaledSegment t m d y := by
  obtain ⟨v, hv, only⟩ := onlySecurePair_of_three feasible plus minus rim nonzero three (connected 1 (by decide))
  rw [← hv] at three ⊢
  exact ⟨fun fiber => all_scaled_hives_on_segment positive feasible only three (connected t positive) ⟨y, fiber⟩,
    scaled_segment_in_fiber only.1 only.2.1⟩

private theorem affineHeight_parameter_injective {n t m k l} (v : Cycle n)
    (eq : affineHeight t m v.increment k = affineHeight t m v.increment l) : k = l := by
  obtain ⟨e, _, _, jump⟩ := v.increment_primitive
  have source := congrFun eq e.src
  have target := congrFun eq e.dst
  simp only [affineHeight] at source target
  have atEdge : k * (v.increment e.dst - v.increment e.src) =
      l * (v.increment e.dst - v.increment e.src) := by
    simp only [Int.mul_sub]
    omega
  rcases jump with jump | jump <;> rw [jump] at atEdge <;> omega

/-- The coordinate k = i - t gives an explicit bijection with 2t + 1 indices. -/
theorem positive_scales_indexed {n m d} (feasible : Feasible n m)
    (plus : Feasible n (fun p => m p + d p)) (minus : Feasible n (fun p => m p - d p))
    (rim : ∀ p, ¬ Interior n p → d p = 0) (nonzero : d ≠ fun _ => 0)
    (three : ThreeHivesAtOne n m d) (connected : ∀ t : Nat, 0 < t → FullConnected n m t)
    (t : Nat) (positive : 0 < t) :
    ∃ point : Fin (2 * t + 1) → Fiber n m t,
      (∀ i, (point i).val = affineHeight t m d ((i.val : Int) - t)) ∧
      (∀ i j, point i = point j → i = j) ∧ ∀ y, ∃ i, point i = y := by
  obtain ⟨v, hv, only⟩ := onlySecurePair_of_three feasible plus minus rim nonzero three (connected 1 (by decide))
  rw [← hv] at three ⊢
  let point (i : Fin (2 * t + 1)) : Fiber n m t :=
    ⟨affineHeight t m v.increment ((i.val : Int) - t),
      scaled_segment_in_fiber only.1 only.2.1 ⟨_, by omega, by have := i.isLt; omega, rfl⟩⟩
  refine ⟨point, fun _ => rfl, ?_, ?_⟩
  · intro i j eq
    apply Fin.ext
    have same := affineHeight_parameter_injective v (congrArg Subtype.val eq)
    omega
  · intro y
    obtain ⟨k, lower, upper, eq⟩ :=
      all_scaled_hives_on_segment positive feasible only three (connected t positive) y
    let i : Fin (2 * t + 1) := ⟨(k + (t : Int)).toNat, by omega⟩
    have index : (i.val : Int) - t = k := by
      dsimp [i]
      omega
    refine ⟨i, Subtype.ext ?_⟩
    change affineHeight t m v.increment ((i.val : Int) - t) = y.val
    rw [index, eq]

/-! A rational triangle separates graph connectedness and slack scaling
from the concrete shortening theorem. Its moves are the four unit axes. -/
namespace Fixture

inductive Direction where
  | east | west | up | down
  deriving DecidableEq

def move (p : Pt) : Direction → Pt
  | .east => (p.1 + 1, p.2)
  | .west => (p.1 - 1, p.2)
  | .up => (p.1, p.2 + 1)
  | .down => (p.1, p.2 - 1)

def opposite : Direction → Direction
  | .east => .west
  | .west => .east
  | .up => .down
  | .down => .up

def InTriangle (t : Nat) (p : Pt) : Prop :=
  0 ≤ p.2 ∧ 0 ≤ (t : Int) - p.1 - 2 * p.2 ∧ 0 ≤ (t : Int) + p.1 - 2 * p.2

inductive Wall where
  | base | right | left

def wallSlack (t : Nat) (p : Pt) : Wall → Int
  | .base => p.2
  | .right => (t : Int) - p.1 - 2 * p.2
  | .left => (t : Int) + p.1 - 2 * p.2

def PreservingMove (t : Nat) (p : Pt) (direction : Direction) : Prop :=
  ∀ wall, wallSlack t p wall = 0 → 0 ≤ wallSlack t (move p direction) wall

def SecureMove (t : Nat) (p : Pt) (direction : Direction) : Prop :=
  InTriangle t (move p direction)

theorem three_at_one (p : Pt) :
    InTriangle 1 p ↔ p = (-1,0) ∨ p = (0,0) ∨ p = (1,0) := by
  obtain ⟨x, y⟩ := p
  simp only [InTriangle, Prod.mk.injEq]
  omega

theorem unique_secure_pair_with_transverse_preserving :
    (∀ d, SecureMove 1 (0,0) d ↔ d = .east ∨ d = opposite .east) ∧
      PreservingMove 1 (0,0) .up ∧ ¬ SecureMove 1 (0,0) .up := by
  refine ⟨?_, ?_, ?_⟩
  · intro d
    cases d <;> unfold SecureMove InTriangle move opposite <;> decide
  · intro wall
    cases wall <;> unfold wallSlack move <;> decide
  · unfold SecureMove InTriangle move
    decide

abbrev Vertex (t : Nat) := { p : Pt // InTriangle t p }

def Step {t} (x y : Vertex t) : Prop := ∃ d, y.val = move x.val d

def center (t : Nat) : Vertex t := ⟨(0,0), by simp [InTriangle]⟩

def above : Vertex 2 := ⟨(0,1), by unfold InTriangle; decide⟩

private theorem step_symm {t} {x y : Vertex t} (edge : Step x y) : Step y x := by
  obtain ⟨d, eq⟩ := edge
  refine ⟨opposite d, ?_⟩
  rw [eq]
  cases d <;> simp [opposite, move] <;> omega

private def distance (p : Pt) : Nat := p.1.natAbs + p.2.toNat

private theorem reaches_center {t} (p : Vertex t) : Nonempty (Walk Step p (center t)) := by
  generalize hk : distance p.val = k
  induction k using Nat.strongRecOn generalizing p with
  | ind k ih =>
    have hp := p.property
    unfold InTriangle at hp
    have extend {q : Vertex t} (edge : Step p q) (decrease : distance q.val < distance p.val) :
        Nonempty (Walk Step p (center t)) := by
      rw [hk] at decrease
      obtain ⟨path⟩ := ih _ decrease q rfl
      exact ⟨.cons edge path⟩
    by_cases up : 0 < p.val.2
    · let q : Vertex t := ⟨move p.val .down, by simp only [move, InTriangle]; omega⟩
      exact extend (q := q) ⟨.down, rfl⟩ (by simp only [q, move, distance]; omega)
    · by_cases right : 0 < p.val.1
      · let q : Vertex t := ⟨move p.val .west, by simp only [move, InTriangle]; omega⟩
        exact extend (q := q) ⟨.west, rfl⟩ (by simp only [q, move, distance]; omega)
      · by_cases left : p.val.1 < 0
        · let q : Vertex t := ⟨move p.val .east, by simp only [move, InTriangle]; omega⟩
          exact extend (q := q) ⟨.east, rfl⟩ (by simp only [q, move, distance]; omega)
        · have zeroX : p.val.1 = 0 := by omega
          have zeroY : p.val.2 = 0 := by omega
          have atCenter : p = center t := Subtype.ext (Prod.ext zeroX zeroY)
          rw [atCenter]
          exact ⟨.nil _⟩

theorem connected (t : Nat) (x y : Vertex t) : Nonempty (Walk Step x y) := by
  obtain ⟨left⟩ := reaches_center x
  obtain ⟨right⟩ := reaches_center y
  obtain ⟨back⟩ := right.reverse (fun edge => step_symm edge)
  exact ⟨left.append back⟩

theorem scaled_escape : Step (center 2) above ∧ above.val.2 ≠ (center 2).val.2 :=
  ⟨⟨.up, rfl⟩, by decide⟩

end Fixture

end HiveRigidity

#print axioms HiveLocal.canonical_ordinary_shortening
#print axioms KTT.Cycles.secure_of_shortening
#print axioms HiveRigidity.ordinary_sameOrientation_iff_rotate
#print axioms HiveRigidity.ordinary_reverse_iff_rotate
#print axioms HiveRigidity.Cycle.ofBoard_eq_rev_iff
#print axioms HiveRigidity.Cycle.increment_injective
#print axioms HiveRigidity.Cycle.increment_primitive
#print axioms HiveRigidity.Cycle.rev_ne
#print axioms HiveRigidity.shorten_preserving
#print axioms HiveRigidity.preserving_secure
#print axioms HiveRigidity.preserving_eq_or_rev
#print axioms HiveRigidity.preserving_iff_half_step
#print axioms HiveRigidity.manuscript_increment_iff
#print axioms HiveRigidity.secure_iff_fiber_neighbor
#print axioms HiveRigidity.SecureStep.of_throughputs
#print axioms HiveRigidity.fullConnected_of_source
#print axioms HiveRigidity.preserving_scaled_iff
#print axioms HiveRigidity.scaled_line_flat
#print axioms HiveRigidity.secureStep_stays_on_line
#print axioms HiveRigidity.reachable_stays_on_line
#print axioms HiveRigidity.positive_scales_on_line
#print axioms HiveRigidity.onlySecurePair_of_three
#print axioms HiveRigidity.preserving_endpoint_eq_rev
#print axioms HiveRigidity.secureStep_stays_on_segment
#print axioms HiveRigidity.positive_scales_exact_segment
#print axioms HiveRigidity.positive_scales_indexed
#print axioms HiveRigidity.Fixture.three_at_one
#print axioms HiveRigidity.Fixture.unique_secure_pair_with_transverse_preserving
#print axioms HiveRigidity.Fixture.connected
#print axioms HiveRigidity.Fixture.scaled_escape
