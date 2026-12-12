import FourResidues
import ThreeShortest

namespace FourSplit
open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR EhrhartCells LeanPlane ThreeStack

set_option maxHeartbeats 3000000

def fill (rim : Height) (left upper right : Int) (site : Pt) : Int :=
  if site = (1,1) then left else if site = (1,2) then upper else
    if site = (2,1) then right else rim site

theorem interior_cases (site : Pt) (inside : Interior 4 site) :
    site = (1,1) ∨ site = (1,2) ∨ site = (2,1) := by
  obtain ⟨row, col⟩ := site
  simp [Interior] at inside
  simp only [Prod.mk.injEq]
  omega

theorem fill_rim (rim : Height) (left upper right : Int) (site : Pt)
    (outside : ¬ Interior 4 site) : fill rim left upper right site = rim site := by
  have away : site ≠ (1,1) ∧ site ≠ (1,2) ∧ site ≠ (2,1) := by
    obtain ⟨row, col⟩ := site
    simp [Interior] at outside
    simp only [Ne, Prod.mk.injEq]
    omega
  simp [fill, away.1, away.2.1, away.2.2]

theorem all_edges (edge : Segment) (dom : DomainRhombus (Inside 4) edge) :
    edge = ⟨(0, 1), .east⟩ ∨
    edge = ⟨(0, 2), .east⟩ ∨
    edge = ⟨(0, 3), .east⟩ ∨
    edge = ⟨(1, 1), .east⟩ ∨
    edge = ⟨(1, 2), .east⟩ ∨
    edge = ⟨(2, 1), .east⟩ ∨
    edge = ⟨(1, 0), .north⟩ ∨
    edge = ⟨(1, 1), .north⟩ ∨
    edge = ⟨(1, 2), .north⟩ ∨
    edge = ⟨(2, 0), .north⟩ ∨
    edge = ⟨(2, 1), .north⟩ ∨
    edge = ⟨(3, 0), .north⟩ ∨
    edge = ⟨(0, 0), .diag⟩ ∨
    edge = ⟨(0, 1), .diag⟩ ∨
    edge = ⟨(0, 2), .diag⟩ ∨
    edge = ⟨(1, 0), .diag⟩ ∨
    edge = ⟨(1, 1), .diag⟩ ∨
    edge = ⟨(2, 0), .diag⟩ := by
  obtain ⟨⟨row, col⟩, axis⟩ := edge
  cases axis <;>
    simp [DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor] at dom ⊢ <;>
    omega

theorem feasible_fill (rim : Height) (left upper right : Int) :
    Feasible 4 (fill rim left upper right) ↔ Valid rim left upper right := by
  constructor
  · intro feasible
    exact ⟨feasible ⟨(0, 1), .east⟩ (by unfold DomainRhombus Inside; decide),
      feasible ⟨(0, 2), .east⟩ (by unfold DomainRhombus Inside; decide),
      feasible ⟨(0, 3), .east⟩ (by unfold DomainRhombus Inside; decide),
      feasible ⟨(1, 1), .east⟩ (by unfold DomainRhombus Inside; decide),
      feasible ⟨(1, 2), .east⟩ (by unfold DomainRhombus Inside; decide),
      feasible ⟨(2, 1), .east⟩ (by unfold DomainRhombus Inside; decide),
      feasible ⟨(1, 0), .north⟩ (by unfold DomainRhombus Inside; decide),
      feasible ⟨(1, 1), .north⟩ (by unfold DomainRhombus Inside; decide),
      feasible ⟨(1, 2), .north⟩ (by unfold DomainRhombus Inside; decide),
      feasible ⟨(2, 0), .north⟩ (by unfold DomainRhombus Inside; decide),
      feasible ⟨(2, 1), .north⟩ (by unfold DomainRhombus Inside; decide),
      feasible ⟨(3, 0), .north⟩ (by unfold DomainRhombus Inside; decide),
      feasible ⟨(0, 0), .diag⟩ (by unfold DomainRhombus Inside; decide),
      feasible ⟨(0, 1), .diag⟩ (by unfold DomainRhombus Inside; decide),
      feasible ⟨(0, 2), .diag⟩ (by unfold DomainRhombus Inside; decide),
      feasible ⟨(1, 0), .diag⟩ (by unfold DomainRhombus Inside; decide),
      feasible ⟨(1, 1), .diag⟩ (by unfold DomainRhombus Inside; decide),
      feasible ⟨(2, 0), .diag⟩ (by unfold DomainRhombus Inside; decide)⟩
  · intro valid edge dom
    obtain ⟨bound0, bound1, bound2, bound3, bound4, bound5, bound6, bound7, bound8, bound9, bound10, bound11, bound12, bound13, bound14, bound15, bound16, bound17⟩ := valid
    rcases all_edges edge dom with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bound0
    · exact bound1
    · exact bound2
    · exact bound3
    · exact bound4
    · exact bound5
    · exact bound6
    · exact bound7
    · exact bound8
    · exact bound9
    · exact bound10
    · exact bound11
    · exact bound12
    · exact bound13
    · exact bound14
    · exact bound15
    · exact bound16
    · exact bound17

def asFiber {rim : Height} {left upper right : Int}
    (valid : Valid rim left upper right) : Fiber 4 rim 1 :=
  ⟨fill rim left upper right, (feasible_fill _ _ _ _).mpr valid, fun site outside => by
    rw [fill_rim _ _ _ _ site outside]
    simp [scaled]⟩

theorem split_three {rim : Height} (target : Fiber 4 rim 3) :
    ∃ first second third : Fiber 4 rim 1,
      ∀ site, target.val site = first.val site + second.val site + third.val site := by
  have original : fill (scaled 3 rim) (target.val (1,1)) (target.val (1,2))
      (target.val (2,1)) = target.val := by
    funext site
    by_cases inside : Interior 4 site
    · rcases interior_cases site inside with rfl | rfl | rfl <;> rfl
    · exact (fill_rim _ _ _ _ _ inside).trans (target.property.2 site inside).symm
  have valid := (feasible_fill _ _ _ _).mp (original.symm ▸ target.property.1 :
    Feasible 4 (fill (scaled 3 rim) (target.val (1,1)) (target.val (1,2)) (target.val (2,1))))
  obtain ⟨_, _, _, _, _, _, _, _, _, left, upper, right, one, two, three⟩ :=
    split_valid _ _ _ _ valid
  refine ⟨asFiber one, asFiber two, asFiber three, ?_⟩
  intro site
  by_cases inside : Interior 4 site
  · rcases interior_cases site inside with rfl | rfl | rfl
    · exact left
    · exact upper
    · exact right
  · rw [target.property.2 site inside, (asFiber one).property.2 site inside,
      (asFiber two).property.2 site inside, (asFiber three).property.2 site inside]
    simp only [scaled]
    omega

theorem laws_of_three_split {rank : Nat} (boundary : PartitionBoundary rank)
    (three : signedMultiplicity boundary = 3)
    (decompose : ∀ target : Fiber rank (HiveLRArrays.boundaryHeight boundary) 3,
      ∃ first second third : Fiber rank (HiveLRArrays.boundaryHeight boundary) 1,
        ∀ site, target.val site = first.val site + second.val site + third.val site) :
    (∀ scale, signedStretch boundary scale = lineCount scale) ∨
    (∀ scale, signedStretch boundary scale = triangleCount scale) := by
  apply Classical.byContradiction
  intro fails
  obtain ⟨left, upper, right, _, _, step, exhaustive, _, shortest, secure, _⟩ :=
    c3_shortest_obstruction boundary three fails
  obtain ⟨target, eq⟩ := (secure_iff_fiber_neighbor (centroidFiber left upper right) step).mp secure
  obtain ⟨first, second, third, sum⟩ := decompose target
  have coords (base : Fiber rank (HiveLRArrays.boundaryHeight boundary) 1) :
      ∃ aa bb cc : Int, aa + bb + cc = 1 ∧
        ∀ site, base.val site = aa * left.val site + bb * upper.val site + cc * right.val site := by
    rcases exhaustive base with rfl | rfl | rfl
    · exact ⟨1,0,0,rfl,fun _ => by simp⟩
    · exact ⟨0,1,0,rfl,fun _ => by simp⟩
    · exact ⟨0,0,1,rfl,fun _ => by simp⟩
  obtain ⟨aa, ab, ac, totalA, coordA⟩ := coords first
  obtain ⟨ba, bb, bc, totalB, coordB⟩ := coords second
  obtain ⟨ca, cb, cc, totalC, coordC⟩ := coords third
  have plane : RatPlane left.val upper.val right.val 3 target.val := by
    refine ⟨1, aa+ba+ca, ab+bb+cb, ac+bc+cc, by decide, by omega, ?_⟩
    intro site
    rw [Int.one_mul, sum, coordA, coordB, coordC]
    simp only [Int.add_mul]
    omega
  exact shortest.2.1 (parallel_of_plane_step (centroid_plane left upper right) plane
    (fun site => congrFun eq site))

theorem rank_four_three (boundary : PartitionBoundary 4) (three : signedMultiplicity boundary = 3) :
    (∀ scale, signedStretch boundary scale = lineCount scale) ∨
    (∀ scale, signedStretch boundary scale = triangleCount scale) :=
  laws_of_three_split boundary three split_three

end FourSplit

#check @FourSplit.split_three
#print axioms FourSplit.split_three
#check @FourSplit.laws_of_three_split
#print axioms FourSplit.laws_of_three_split
#check @FourSplit.rank_four_three
#print axioms FourSplit.rank_four_three
