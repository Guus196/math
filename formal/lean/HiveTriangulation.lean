import HivePerturbation

namespace EhrhartCells

open HiveLocal HiveRigidity HiveEhrhart HiveTriangle HiveDichotomy

theorem exists_uniform_bound {α : Type} (xs : List α) (f : α → Nat) (base : Nat) :
    ∃ k : Nat, base < k ∧ ∀ x ∈ xs, f x < k := by
  induction xs with
  | nil => exact ⟨base + 1, by omega, by simp⟩
  | cons x xs ih =>
    obtain ⟨k, bk, all⟩ := ih
    refine ⟨k + f x + 1, by omega, ?_⟩
    intro y mem
    obtain rfl | tail := List.mem_cons.mp mem
    · omega
    · have := all y tail
      omega

def boardSegments (n : Nat) : List Segment :=
  (hiveSites n).flatMap (fun p => [⟨p, .east⟩, ⟨p, .north⟩, ⟨p, .diag⟩])

theorem mem_boardSegments {n : Nat} {e : Segment}
    (dom : DomainRhombus (Inside n) e) : e ∈ boardSegments n := by
  obtain ⟨p, a⟩ := e
  have inside : Inside n p := by
    cases a
    · exact dom.1
    · exact dom.1
    · exact dom.2.2.1
  refine List.mem_flatMap.mpr ⟨p, mem_hiveSites inside, ?_⟩
  cases a <;> simp

/-- The closed triangles cover the fiber. Their relative interiors are
    pairwise disjoint. The vertices are stored at one integral scale. -/
structure ClosedHiveTriangulation (n : Nat) (h : Height) where
  degree : Nat
  triangles : List (HiveTriangleLift n h degree)
  covered : ∀ t : Nat, 0 < t → ∀ y : Fiber n h t,
    ∃ T ∈ triangles, T.InCell allClosed (t : Int) y.val
  disjoint : triangles.Pairwise (fun T U => ∀ t : Nat, 0 < t → ∀ y : Fiber n h t,
    T.InCell allOpen (t : Int) y.val → U.InCell allOpen (t : Int) y.val → False)

/-- A closed triangulation with a relative interior reference hive off
    every triangle facet line. -/
structure HiveTriangulation (n : Nat) (h : Height) extends ClosedHiveTriangulation n h where
  refScale : Nat
  refScale_pos : 0 < refScale
  reference : Fiber n h refScale
  referenceInterior : RelativeSlack reference
  referenceGeneric : ∀ T ∈ triangles,
    T.InPlane (refScale : Int) reference.val ∧
      nonzeroCoords (T.coordinates (refScale : Int) reference.val)

namespace HiveTriangulation

variable {n : Nat} {h : Height} (tr : HiveTriangulation n h)

def refCoords (T : HiveTriangleLift n h tr.degree) : Row :=
  T.coordinates (tr.refScale : Int) tr.reference.val

def piece (T : HiveTriangleLift n h tr.degree) : Piece :=
  ⟨T.cone, refFacets (tr.refCoords T), T.ref_hasClosed (by have := tr.refScale_pos; omega)⟩

private theorem exists_step :
    ∃ k : Nat, tr.refScale < k ∧
      (∀ T ∈ tr.triangles, (absBound (tr.refCoords T) : Int) < (k : Int)) ∧
      ∀ e, DomainRhombus (Inside n) e → rh tr.reference.val e < (k : Int) := by
  obtain ⟨u, base, triangles⟩ :=
    exists_uniform_bound tr.triangles (fun T => absBound (tr.refCoords T)) tr.refScale
  obtain ⟨k, uk, segments⟩ :=
    exists_uniform_bound (boardSegments n) (fun e => (rh tr.reference.val e).natAbs) u
  refine ⟨k, by omega, ?_, ?_⟩
  · intro T mem
    have := triangles T mem
    omega
  · intro e dom
    have b := segments e (mem_boardSegments dom)
    have abs : rh tr.reference.val e ≤ (rh tr.reference.val e).natAbs := Int.le_natAbs
    omega

theorem toward_cover {t : Nat} (y : Fiber n h t) :
    ∃ T ∈ tr.triangles, T.InCell ((tr.piece T).facetsFor false) (t : Int) y.val := by
  obtain ⟨k, _, large, _⟩ := tr.exists_step
  let moved := towardHive y tr.reference k
  have pos : 0 < k * t + tr.refScale := by have := tr.refScale_pos; omega
  obtain ⟨T, mem, closed⟩ := tr.covered _ pos moved
  obtain ⟨plane, generic⟩ := tr.referenceGeneric T mem
  have hlarge := large T mem
  have stepGeneric := T.generic_after_step (t := (t : Int)) (x := y.val) (b := 1)
    (Or.inl rfl) generic hlarge
  have after : T.InCell allOpen (k * (t : Int) + (tr.refScale : Int)) moved.val := by
    have closed' : T.InCell allClosed (k * (t : Int) + (tr.refScale : Int)) moved.val := by
      simpa only [Int.natCast_add, Int.natCast_mul] using closed
    apply T.strict_of_generic closed'
    simpa only [Int.one_mul] using stepGeneric
  exact ⟨T, mem, (T.toward_iff plane generic hlarge).mpr after⟩

theorem toward_disjoint (t : Nat) :
    tr.triangles.Pairwise (fun T U => ∀ y : Fiber n h t,
      T.InCell ((tr.piece T).facetsFor false) (t : Int) y.val →
        U.InCell ((tr.piece U).facetsFor false) (t : Int) y.val → False) := by
  obtain ⟨k, _, large, _⟩ := tr.exists_step
  apply List.Pairwise.imp_of_mem _ tr.disjoint
  intro T U hm hm' separated y first second
  let moved := towardHive y tr.reference k
  have pos : 0 < k * t + tr.refScale := by have := tr.refScale_pos; omega
  have refT := tr.referenceGeneric T hm
  have refU := tr.referenceGeneric U hm'
  have insideT := (T.toward_iff refT.1 refT.2 (large T hm)).mp first
  have insideU := (U.toward_iff refU.1 refU.2 (large U hm')).mp second
  exact separated _ pos moved
    (by simpa only [Int.natCast_add, Int.natCast_mul] using insideT)
    (by simpa only [Int.natCast_add, Int.natCast_mul] using insideU)

theorem away_cover (y : InteriorLattice n h) :
    ∃ T ∈ tr.triangles, T.InCell ((tr.piece T).facetsFor true) 1 y.val.val := by
  obtain ⟨k, largeSize, large, largeSlack⟩ := tr.exists_step
  have feasible := (away_feasible_iff tr.refScale_pos tr.referenceInterior largeSlack).mpr y.property
  let moved := awayHive y.val tr.reference k (Nat.le_of_lt largeSize) feasible
  have pos : 0 < k - tr.refScale := by omega
  obtain ⟨T, hm, closed⟩ := tr.covered _ pos moved
  obtain ⟨plane, generic⟩ := tr.referenceGeneric T hm
  have stepGeneric := T.generic_after_step (t := 1) (x := y.val.val) (b := -1)
    (Or.inr rfl) generic (large T hm)
  have after : T.InCell allOpen ((k : Int) * 1 - (tr.refScale : Int)) moved.val := by
    have closed' : T.InCell allClosed ((k : Int) * 1 - (tr.refScale : Int)) moved.val := by
      simpa only [Int.ofNat_sub (Nat.le_of_lt largeSize), Int.mul_one] using closed
    apply T.strict_of_generic closed'
    simpa only [Int.neg_mul, Int.one_mul, Int.sub_eq_add_neg] using stepGeneric
  exact ⟨T, hm, (T.away_iff plane generic (large T hm)).mpr after⟩

theorem away_inside {T : HiveTriangleLift n h tr.degree} (mem : T ∈ tr.triangles)
    {y : Fiber n h 1} (inside : T.InCell ((tr.piece T).facetsFor true) 1 y.val) :
    InteriorSlack y := by
  obtain ⟨k, _, large, largeSlack⟩ := tr.exists_step
  obtain ⟨plane, generic⟩ := tr.referenceGeneric T mem
  have after := (T.away_iff plane generic (large T mem)).mp inside
  obtain ⟨m, r, hm, lo, _, eq⟩ := (T.mem_of_rational_weights).mp after
  have pos₁ : 0 < r.1 := lo.1
  have pos₂ : 0 < r.2.1 := lo.2.1
  have pos₃ : 0 < r.2.2 := lo.2.2
  apply (away_feasible_iff tr.refScale_pos tr.referenceInterior largeSlack).mp
  intro e dom
  have nonneg : 0 ≤ m * rh (combination y.val tr.reference.val (k : Int) (-1)) e := by
    rw [T.slack_of_representation eq]
    exact Int.add_nonneg
      (Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt pos₁) (T.a.property.1 e dom))
        (Int.mul_nonneg (Int.le_of_lt pos₂) (T.b.property.1 e dom)))
      (Int.mul_nonneg (Int.le_of_lt pos₃) (T.c.property.1 e dom))
  exact Int.nonneg_of_mul_nonneg_left (by rwa [Int.mul_comm]) hm

theorem away_disjoint :
    tr.triangles.Pairwise (fun T U => ∀ y : Fiber n h 1,
      T.InCell ((tr.piece T).facetsFor true) 1 y.val →
        U.InCell ((tr.piece U).facetsFor true) 1 y.val → False) := by
  obtain ⟨k, ks, large, largeSlack⟩ := tr.exists_step
  apply List.Pairwise.imp_of_mem _ tr.disjoint
  intro T U hm hm' separated y first second
  have refT := tr.referenceGeneric T hm
  have refU := tr.referenceGeneric U hm'
  have insideT := (T.away_iff refT.1 refT.2 (large T hm)).mp first
  have insideU := (U.away_iff refU.1 refU.2 (large U hm')).mp second
  have feasible := (away_feasible_iff tr.refScale_pos tr.referenceInterior largeSlack).mpr
    (tr.away_inside hm first)
  let moved := awayHive y tr.reference k (Nat.le_of_lt ks) feasible
  have pos : 0 < k - tr.refScale := by omega
  exact separated _ pos moved
    (by simpa only [Int.ofNat_sub (Nat.le_of_lt ks), Int.mul_one] using insideT)
    (by simpa only [Int.ofNat_sub (Nat.le_of_lt ks), Int.mul_one] using insideU)

private def merge (complement : Bool) (t : Nat) :
    (ts : List (HiveTriangleLift n h tr.degree)) →
      Pieces complement t (ts.map tr.piece) → Fiber n h t
  | [], x => x.elim
  | T :: _, Sum.inl x => (T.realize x).val
  | _ :: ts, Sum.inr x => merge complement t ts x

private theorem merge_source (complement : Bool) (t : Nat)
    {ts : List (HiveTriangleLift n h tr.degree)}
    (x : Pieces complement t (ts.map tr.piece)) :
    ∃ T ∈ ts, T.InCell ((tr.piece T).facetsFor complement) (t : Int)
      (tr.merge complement t ts x).val := by
  induction ts with
  | nil => exact x.elim
  | cons T ts ih =>
    change Sum ((tr.piece T).cell complement t) (Pieces complement t (ts.map tr.piece)) at x
    cases x with
    | inl x => exact ⟨T, by simp, (T.realize x).property⟩
    | inr x =>
      obtain ⟨U, mem, feasible⟩ := ih x
      exact ⟨U, List.mem_cons_of_mem _ mem, feasible⟩

private theorem merge_image (complement : Bool) (t : Nat)
    {ts : List (HiveTriangleLift n h tr.degree)} {T : HiveTriangleLift n h tr.degree}
    (mem : T ∈ ts) (y : Fiber n h t)
    (inside : T.InCell ((tr.piece T).facetsFor complement) (t : Int) y.val) :
    ∃ x : Pieces complement t (ts.map tr.piece), tr.merge complement t ts x = y := by
  induction ts with
  | nil => simp at mem
  | cons U ts ih =>
    obtain rfl | tail := List.mem_cons.mp mem
    · obtain ⟨x, eq⟩ := T.realize_surjective ⟨y, inside⟩
      exact ⟨Sum.inl x, congrArg Subtype.val eq⟩
    · obtain ⟨x, eq⟩ := ih tail
      exact ⟨Sum.inr x, eq⟩

private theorem merge_injective (complement : Bool) (t : Nat)
    {ts : List (HiveTriangleLift n h tr.degree)}
    (disjoint : ts.Pairwise (fun T U => ∀ y : Fiber n h t,
      T.InCell ((tr.piece T).facetsFor complement) (t : Int) y.val →
      U.InCell ((tr.piece U).facetsFor complement) (t : Int) y.val → False))
    {x y : Pieces complement t (ts.map tr.piece)}
    (eq : tr.merge complement t ts x = tr.merge complement t ts y) : x = y := by
  induction ts with
  | nil => exact x.elim
  | cons T ts ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp disjoint
    change Sum ((tr.piece T).cell complement t) (Pieces complement t (ts.map tr.piece)) at x y
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (T.realize_injective (Subtype.ext eq))
      | inr y =>
        obtain ⟨U, mem, inside⟩ := tr.merge_source complement t y
        have same : (T.realize x).val = tr.merge complement t ts y := eq
        rw [← same] at inside
        exact False.elim (first U mem (T.realize x).val (T.realize x).property inside)
    | inr x =>
      cases y with
      | inl y =>
        obtain ⟨U, mem, inside⟩ := tr.merge_source complement t x
        have same : tr.merge complement t ts x = (T.realize y).val := eq
        rw [same] at inside
        exact False.elim (first U mem (T.realize y).val (T.realize y).property inside)
      | inr y => exact congrArg Sum.inr (ih rest eq)

/-- The perturbation ends at a positive scale even when the starting
    scale is zero. In particular the origin belongs to exactly one piece. -/
def closedCoverAll (t : Nat) :
    Bijection (Pieces false t (tr.triangles.map tr.piece)) (Fiber n h t) where
  map := tr.merge false t tr.triangles
  injective := fun _ _ => tr.merge_injective false t (tr.toward_disjoint t)
  surjective := by
    intro y
    obtain ⟨T, mem, inside⟩ := tr.toward_cover y
    exact tr.merge_image false t mem y inside

/-- Opening each shared facet toward the reference gives a disjoint
    closed-fiber count. Reversing all choices gives exactly K66's
    relative-interior lattice fiber. -/
def partition : HivePartition n h where
  degree := tr.degree
  degree_pos := by
    obtain ⟨T, _, _⟩ := tr.covered tr.refScale tr.refScale_pos tr.reference
    exact T.degree_pos
  pieces := tr.triangles.map tr.piece
  sameDegree := by
    intro p mem
    obtain ⟨T, _, rfl⟩ := List.mem_map.mp mem
    rfl
  closedCover := fun t _ => tr.closedCoverAll t
  interiorCover := {
    map := fun x => ⟨tr.merge true 1 tr.triangles x, by
      obtain ⟨T, mem, inside⟩ := tr.merge_source true 1 x
      exact tr.away_inside mem inside⟩
    injective := fun _ _ eq => tr.merge_injective true 1 tr.away_disjoint (congrArg Subtype.val eq)
    surjective := by
      intro y
      obtain ⟨T, mem, inside⟩ := tr.away_cover y
      obtain ⟨x, eq⟩ := tr.merge_image true 1 mem y.val inside
      exact ⟨x, Subtype.ext eq⟩
  }

theorem reciprocity_at_one (tr : HiveTriangulation n h) {P : Quadratic}
    (law : PolynomialCounts n h P) :
    ReciprocityAtOne n h P :=
  Partition.reciprocity_at_one tr.partition P law.atPositive

end HiveTriangulation

theorem hive_input_of_triangulations {n : Nat} {h : Height}
    (geometric : ∀ v : ThreeBaseHives n h, ThreePointMinor v → Nonempty (HiveTriangulation n h)) :
    HiveDichotomy.LR.HiveReciprocityInput n h := by
  intro v P law minor
  obtain ⟨tr⟩ := geometric v minor
  exact tr.reciprocity_at_one law

end EhrhartCells

#print axioms EhrhartCells.HiveTriangulation.toward_cover
#print axioms EhrhartCells.HiveTriangulation.toward_disjoint
#print axioms EhrhartCells.HiveTriangulation.away_cover
#print axioms EhrhartCells.HiveTriangulation.away_inside
#print axioms EhrhartCells.HiveTriangulation.away_disjoint
#print axioms EhrhartCells.HiveTriangulation.closedCoverAll
#print axioms EhrhartCells.HiveTriangulation.partition
#print axioms EhrhartCells.HiveTriangulation.reciprocity_at_one
#print axioms EhrhartCells.hive_input_of_triangulations

