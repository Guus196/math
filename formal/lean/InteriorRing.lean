import InteriorHalf

/-!
A parity obstruction to lowering either rounding at p yields a mobile
neighbor. Around that neighbor three consecutive colors are opposite
to its own. The two obstructions there then cannot coexist.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Half
open HiveLocal.Dir

variable {S : Height} {p : Pt}

theorem centered_end {e : Segment} (atp : EndAt p e) : ∃ i, incident p i = e := by
  obtain ⟨i, dst, inc⟩ := source_direction e
  rcases atp with rfl | rfl
  · exact ⟨i, inc⟩
  · exact ⟨opposite i, by rw [dst, back_incident, inc]⟩

theorem centered_tip {e : Segment} (atp : TipAt p e) :
    ∃ i, SameEdge e.src e.dst (neighbor p i) (neighbor p (next i)) := by
  obtain ⟨⟨a, b⟩, axis⟩ := e
  cases axis <;> rcases atp with rfl | rfl
  · exact ⟨d4, Or.inl (by simp [Segment.src, Segment.dst, Segment.tips, neighbor, next])⟩
  · exact ⟨d1, Or.inr (by simp [Segment.src, Segment.dst, Segment.tips, neighbor, next])⟩
  · exact ⟨d5, Or.inl (by simp [Segment.src, Segment.dst, Segment.tips, neighbor, next])⟩
  · exact ⟨d2, Or.inr (by simp [Segment.src, Segment.dst, Segment.tips, neighbor, next])⟩
  · exact ⟨d0, Or.inl (by simp [Segment.src, Segment.dst, Segment.tips, neighbor, next])⟩
  · exact ⟨d3, Or.inr (by simp [Segment.src, Segment.dst, Segment.tips, neighbor, next])⟩

theorem turn_onto (k i : Dir) : ∃ j, turn k j = i := by
  cases k <;> cases i <;> first | exact ⟨d0, rfl⟩ | exact ⟨d1, rfl⟩ | exact ⟨d2, rfl⟩ | exact ⟨d3, rfl⟩ | exact ⟨d4, rfl⟩ | exact ⟨d5, rfl⟩

theorem turn_next (k i : Dir) : next (turn k i) = turn k (next i) := by
  cases k <;> cases i <;> rfl

theorem isolated (k : Dir) (clear : Clear n S p) (stuck : ¬Mobile n S p) :
    ∃ i, color S (frame p k i) ≠ color S p ∧
      color S (frame p k (prev i)) = color S p ∧
      color S (frame p k (next i)) = color S p := by
  obtain ⟨e, atp, fail⟩ := lower_block clear stuck
  obtain ⟨d, eq⟩ := centered_end atp
  obtain ⟨i, rfl⟩ := turn_onto k d
  rw [← eq, ← radial_realize] at fail
  simp only [radial, slack, Function.comp_apply] at fail
  have := bit_range S (frame p k i)
  have := bit_range S (frame p k (prev i))
  have := bit_range S (frame p k (next i))
  exact ⟨i, by omega⟩

theorem adjacent_pair (k : Dir) (clear : Clear n S p) (stuck : ¬Mobile n S p) :
    ∃ j, color S (frame p k j) = color S p ∧ color S (frame p k (next j)) = color S p := by
  obtain ⟨e, atp, src, dst⟩ := raise_block clear stuck
  obtain ⟨d, ends⟩ := centered_tip atp
  obtain ⟨j, rfl⟩ := turn_onto k d
  rw [turn_next] at ends
  refine ⟨j, ?_⟩
  rcases ends with ⟨a, b⟩ | ⟨a, b⟩
  · rw [← a] at src
    rw [← b] at dst
    exact ⟨src, dst⟩
  · rw [← a] at dst
    rw [← b] at src
    exact ⟨dst, src⟩

theorem ring_obstruction (v : Dir → Int) (a : Int)
    (left : v d5 ≠ a) (center : v d0 ≠ a) (right : v d1 ≠ a)
    (i j : Dir) (single : v i ≠ a) (before : v (prev i) = a) (after : v (next i) = a)
    (first : v j = a) (second : v (next j) = a) : False := by
  cases i <;> simp only [prev, next] at before after <;> try contradiction
  cases j <;> simp only [next] at second <;> contradiction

theorem opposite_run (k : Dir) (clear : Clear n S p)
    (left : color S (frame p k d5) ≠ color S p)
    (center : color S (frame p k d0) ≠ color S p)
    (right : color S (frame p k d1) ≠ color S p) : Mobile n S p := by
  apply Classical.byContradiction
  intro stuck
  obtain ⟨i, a, b, c⟩ := isolated k clear stuck
  obtain ⟨j, x, y⟩ := adjacent_pair k clear stuck
  exact ring_obstruction (fun t => color S (frame p k t)) (color S p)
    left center right i j a b c x y

theorem opposite_frame (p : Pt) (i : Dir) :
    frame (neighbor p i) (opposite i) d5 = frame p d0 (next i) ∧
    frame (neighbor p i) (opposite i) d0 = p ∧
    frame (neighbor p i) (opposite i) d1 = frame p d0 (prev i) := by
  obtain ⟨x, y⟩ := p
  cases i <;> simp [frame, neighbor, turn, opposite, next, prev] <;> omega

/-- At every center with a clear closed neighborhood, one of the two
    half hives can be modified at the center or an immediate neighbor. -/
theorem mobile_near (clear : Clear n S p) (around : ∀ i, Clear n S (neighbor p i)) :
    ∃ q, (q = p ∨ Adj p q) ∧ Mobile n S q := by
  by_cases free : Mobile n S p
  · exact ⟨p, Or.inl rfl, free⟩
  obtain ⟨i, diff, before, after⟩ := isolated d0 clear free
  have eq : frame p d0 i = neighbor p i := by cases i <;> rfl
  rw [eq] at diff
  obtain ⟨a, b, c⟩ := opposite_frame p i
  refine ⟨neighbor p i, Or.inr ⟨i, rfl⟩, opposite_run (opposite i) (around i) ?_ ?_ ?_⟩
  · rw [a, after]; exact Ne.symm diff
  · rw [b]; exact Ne.symm diff
  · rw [c, before]; exact Ne.symm diff

end Half
end InteriorLR

#print axioms InteriorLR.Half.ring_obstruction
#print axioms InteriorLR.Half.mobile_near
