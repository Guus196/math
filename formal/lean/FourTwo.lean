import FourThree

namespace FourSplit
open HiveLocal HiveRigidity

def SplitsTwo (rim : Height) (left upper right : Int) : Prop :=
  ∃ a₁ b₁ c₁ a₂ b₂ c₂ : Int, left = a₁ + a₂ ∧ upper = b₁ + b₂ ∧ right = c₁ + c₂ ∧
    Valid rim a₁ b₁ c₁ ∧ Valid rim a₂ b₂ c₂

set_option maxHeartbeats 3000000

theorem pair000 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 2 rim) (2 * left + 0) (2 * upper + 0) (2 * right + 0)) :
    SplitsTwo rim (2 * left + 0) (2 * upper + 0) (2 * right + 0) := by
  simp only [Valid, scaled] at ok
  refine ⟨(left + 0), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem pair001 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 2 rim) (2 * left + 0) (2 * upper + 0) (2 * right + 1)) :
    SplitsTwo rim (2 * left + 0) (2 * upper + 0) (2 * right + 1) := by
  simp only [Valid, scaled] at ok
  refine ⟨(left + 0), (upper + 0), (right + 1), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem pair010 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 2 rim) (2 * left + 0) (2 * upper + 1) (2 * right + 0)) :
    SplitsTwo rim (2 * left + 0) (2 * upper + 1) (2 * right + 0) := by
  simp only [Valid, scaled] at ok
  refine ⟨(left + 0), (upper + 1), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem pair011 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 2 rim) (2 * left + 0) (2 * upper + 1) (2 * right + 1)) :
    SplitsTwo rim (2 * left + 0) (2 * upper + 1) (2 * right + 1) := by
  simp only [Valid, scaled] at ok
  by_cases adjust : right + upper - left - rim (2, 2) < 0
  · refine ⟨(left + 0), (upper + 1), (right + 0), (left + 0), (upper + 0), (right + 1), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega
  refine ⟨(left + 0), (upper + 1), (right + 1), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem pair100 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 2 rim) (2 * left + 1) (2 * upper + 0) (2 * right + 0)) :
    SplitsTwo rim (2 * left + 1) (2 * upper + 0) (2 * right + 0) := by
  simp only [Valid, scaled] at ok
  refine ⟨(left + 1), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem pair101 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 2 rim) (2 * left + 1) (2 * upper + 0) (2 * right + 1)) :
    SplitsTwo rim (2 * left + 1) (2 * upper + 0) (2 * right + 1) := by
  simp only [Valid, scaled] at ok
  by_cases adjust : left + right - upper - rim (2, 0) < 0
  · refine ⟨(left + 1), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 1), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega
  refine ⟨(left + 1), (upper + 0), (right + 1), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem pair110 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 2 rim) (2 * left + 1) (2 * upper + 1) (2 * right + 0)) :
    SplitsTwo rim (2 * left + 1) (2 * upper + 1) (2 * right + 0) := by
  simp only [Valid, scaled] at ok
  by_cases adjust : left + upper - rim (0, 2) - right < 0
  · refine ⟨(left + 1), (upper + 0), (right + 0), (left + 0), (upper + 1), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega
  refine ⟨(left + 1), (upper + 1), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem pair111 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 2 rim) (2 * left + 1) (2 * upper + 1) (2 * right + 1)) :
    SplitsTwo rim (2 * left + 1) (2 * upper + 1) (2 * right + 1) := by
  simp only [Valid, scaled] at ok
  refine ⟨(left + 1), (upper + 1), (right + 1), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem split_valid_two (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 2 rim) left upper right) : SplitsTwo rim left upper right := by
  have parts (value : Int) : ∃ base : Int, value = 2 * base + 0 ∨ value = 2 * base + 1 :=
    ⟨value / 2, by omega⟩
  obtain ⟨low, lowCase⟩ := parts left
  obtain ⟨mid, midCase⟩ := parts upper
  obtain ⟨high, highCase⟩ := parts right
  rcases lowCase with rfl | rfl <;> rcases midCase with rfl | rfl <;>
    rcases highCase with rfl | rfl
  · exact pair000 rim low mid high ok
  · exact pair001 rim low mid high ok
  · exact pair010 rim low mid high ok
  · exact pair011 rim low mid high ok
  · exact pair100 rim low mid high ok
  · exact pair101 rim low mid high ok
  · exact pair110 rim low mid high ok
  · exact pair111 rim low mid high ok

theorem split_two {rim : Height} (target : Fiber 4 rim 2) :
    ∃ first second : Fiber 4 rim 1,
      ∀ site, target.val site = first.val site + second.val site := by
  have original : fill (scaled 2 rim) (target.val (1,1)) (target.val (1,2))
      (target.val (2,1)) = target.val := by
    funext site
    by_cases inside : Interior 4 site
    · rcases interior_cases site inside with rfl | rfl | rfl <;> rfl
    · exact (fill_rim _ _ _ _ _ inside).trans (target.property.2 site inside).symm
  have valid := (feasible_fill _ _ _ _).mp (original.symm ▸ target.property.1 :
    Feasible 4 (fill (scaled 2 rim) (target.val (1,1)) (target.val (1,2)) (target.val (2,1))))
  obtain ⟨_, _, _, _, _, _, left, upper, right, one, two⟩ :=
    split_valid_two _ _ _ _ valid
  refine ⟨asFiber one, asFiber two, ?_⟩
  intro site
  by_cases inside : Interior 4 site
  · rcases interior_cases site inside with rfl | rfl | rfl
    · exact left
    · exact upper
    · exact right
  · rw [target.property.2 site inside, (asFiber one).property.2 site inside,
      (asFiber two).property.2 site inside]
    simp only [scaled]
    omega

end FourSplit

#check @FourSplit.split_two
#print axioms FourSplit.split_two
