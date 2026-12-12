import EhrhartResidues
import LRAxes

namespace EhrhartCells

open HiveEhrhart HiveLocal HiveRigidity HiveDichotomy

structure Bijection (α β : Type) where
  map : α → β
  injective : ∀ ⦃x y⦄, map x = map y → x = y
  surjective : ∀ y, ∃ x, map x = y

theorem Bijection.count {α β : Type} (f : Bijection α β) {k : Nat} :
    HasCount α k → HasCount β k :=
  count_of_bijection f.map f.injective f.surjective

private theorem count_sum {α β : Type} {a b : Nat}
    (left : HasCount α a) (right : HasCount β b) : HasCount (Sum α β) (a + b) := by
  obtain ⟨xs, xd, xc, xl⟩ := left
  obtain ⟨ys, yd, yc, yl⟩ := right
  refine ⟨xs.map Sum.inl ++ ys.map Sum.inr, ?_, ?_, by simp [xl, yl]⟩
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (xd.imp (fun ne eq => ne (Sum.inl.inj eq))),
      List.pairwise_map.mpr (yd.imp (fun ne eq => ne (Sum.inr.inj eq))), ?_⟩
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    nofun
  · intro z
    cases z with
    | inl x => exact List.mem_append_left _ (List.mem_map.mpr ⟨x, xc x, rfl⟩)
    | inr y => exact List.mem_append_right _ (List.mem_map.mpr ⟨y, yc y, rfl⟩)

structure Piece where
  cone : Cone
  facets : Facets
  hasClosed : HasClosed facets

def Piece.facetsFor (c : Piece) (complement : Bool) : Facets :=
  if complement then opposite c.facets else c.facets

def Piece.cell (c : Piece) (complement : Bool) (t : Nat) : Type :=
  Cell c.cone (c.facetsFor complement) t

def Pieces (complement : Bool) (t : Nat) : List Piece → Type
  | [] => Empty
  | c :: cs => Sum (c.cell complement t) (Pieces complement t cs)

def closedTotal (t : Nat) (cs : List Piece) : Nat :=
  (cs.map (fun c => (c.cone.cellList c.facets t).length)).sum

def interiorTotal (cs : List Piece) : Nat :=
  (cs.map (fun c => c.cone.boxCount c.facets (3 * c.cone.degree - 1))).sum

theorem count_closed_pieces (t : Nat) (cs : List Piece) :
    HasCount (Pieces false t cs) (closedTotal t cs) := by
  induction cs with
  | nil => exact ⟨[], by simp, fun x => x.elim, rfl⟩
  | cons c cs ih => exact count_sum (cell_count c.cone c.facets t) ih

theorem count_complementary_pieces (cs : List Piece) :
    HasCount (Pieces true 1 cs) (interiorTotal cs) := by
  induction cs with
  | nil => exact ⟨[], by simp, fun x => x.elim, rfl⟩
  | cons c cs ih => exact count_sum (complementary_count_at_one c.cone c.facets c.hasClosed) ih

theorem total_from_samples (d : Nat) (cs : List Piece)
    (sameDegree : ∀ c ∈ cs, c.cone.degree = d) :
    (interiorTotal cs : Int) =
      10 * (closedTotal (sample d 2) cs : Int) - 15 * (closedTotal (sample d 3) cs : Int) +
        6 * (closedTotal (sample d 4) cs : Int) := by
  induction cs with
  | nil => simp [interiorTotal, closedTotal]
  | cons c cs ih =>
    have here := complementary_count_from_samples c.cone c.facets c.hasClosed
    have sample_eq (k : Nat) : sample c.cone.degree k = sample d k :=
      congrArg (fun m => sample m k) (sameDegree c (by simp))
    rw [sample_eq 2, sample_eq 3, sample_eq 4] at here
    have tail := ih (fun p mem => sameDegree p (List.mem_cons_of_mem _ mem))
    simp only [interiorTotal, closedTotal, List.map_cons, List.sum_cons, Int.natCast_add] at tail ⊢
    omega

/-- One common height denominator and two disjoint covers. The second cover
    reverses every facet at scale one, including facets shared by two cells. -/
structure Partition (closed : Nat → Type) (interior : Type) where
  degree : Nat
  degree_pos : 0 < degree
  pieces : List Piece
  sameDegree : ∀ c ∈ pieces, c.cone.degree = degree
  closedCover : ∀ t : Nat, 0 < t → Bijection (Pieces false t pieces) (closed t)
  interiorCover : Bijection (Pieces true 1 pieces) interior

/-- Individual cell counts may have genuine periods. Only their sum is
    required to have one polynomial law. -/
theorem Partition.reciprocity_at_one {closed : Nat → Type} {interior : Type}
    (part : Partition closed interior) (P : Quadratic)
    (law : ∀ t : Nat, 0 < t → ∃ k : Nat, HasCount (closed t) k ∧
      P.numerator t = P.denominator * k) :
    ∃ k : Nat, HasCount interior k ∧ P.numerator (-1) = P.denominator * k := by
  have values (t : Nat) (ht : 0 < t) :
      P.numerator t = P.denominator * (closedTotal t part.pieces : Int) := by
    obtain ⟨k, counted, eval⟩ := law t ht
    rw [count_unique counted ((part.closedCover t ht).count (count_closed_pieces t part.pieces))]
      at eval
    exact eval
  have hd := part.degree_pos
  refine ⟨_, part.interiorCover.count (count_complementary_pieces part.pieces), ?_⟩
  rw [interpolate_at_neg_one P part.degree hd, total_from_samples _ _ part.sameDegree,
    values _ (sample_positive hd (by decide : 0 < 2)), values _ (sample_positive hd (by decide : 0 < 3)),
    values _ (sample_positive hd (by decide : 0 < 4))]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_left_comm P.denominator]

abbrev HivePartition (n : Nat) (h : Height) :=
  Partition (fun t => Fiber n h t) (InteriorLattice n h)

/-- The only geometric input at the K73 interface is now a half-open
    cell partition for the noncollinear branch. -/
theorem hive_input_of_partitions {n : Nat} {h : Height}
    (geometric : ∀ v : ThreeBaseHives n h, ThreePointMinor v → Nonempty (HivePartition n h)) :
    HiveDichotomy.LR.HiveReciprocityInput n h := by
  intro v P law minor
  obtain ⟨partition⟩ := geometric v minor
  exact partition.reciprocity_at_one P law.atPositive

theorem hive_dichotomy_of_partition {n h P} {boundary : HiveFlowTransport.PartitionBoundary n}
    (rim : HiveFlowTransport.HasPartitionBoundary h boundary)
    (v : ThreeBaseHives n h) (law : PolynomialCounts n h P)
    (geometric : ThreePointMinor v → Nonempty (HivePartition n h)) : Dichotomy v P := by
  apply hive_dichotomy rim v law
  intro minor
  obtain ⟨partition⟩ := geometric minor
  exact partition.reciprocity_at_one P law.atPositive

end EhrhartCells

#print axioms EhrhartCells.count_closed_pieces
#print axioms EhrhartCells.count_complementary_pieces
#print axioms EhrhartCells.total_from_samples
#print axioms EhrhartCells.Partition.reciprocity_at_one
#print axioms EhrhartCells.hive_input_of_partitions
#print axioms EhrhartCells.hive_dichotomy_of_partition

