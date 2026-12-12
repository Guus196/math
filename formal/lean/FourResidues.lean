import HiveRigidity

namespace FourSplit
open HiveLocal HiveRigidity

def Valid (rim : Height) (left upper right : Int) : Prop :=
  0 ≤ rim (0, 1) + left - rim (0, 2) - rim (1, 0) ∧
  0 ≤ rim (0, 2) + upper - rim (0, 3) - left ∧
  0 ≤ rim (0, 3) + rim (1, 3) - rim (0, 4) - upper ∧
  0 ≤ left + right - upper - rim (2, 0) ∧
  0 ≤ upper + rim (2, 2) - rim (1, 3) - right ∧
  0 ≤ right + rim (3, 1) - rim (2, 2) - rim (3, 0) ∧
  0 ≤ rim (1, 0) + left - rim (0, 1) - rim (2, 0) ∧
  0 ≤ left + upper - rim (0, 2) - right ∧
  0 ≤ upper + rim (1, 3) - rim (0, 3) - rim (2, 2) ∧
  0 ≤ rim (2, 0) + right - left - rim (3, 0) ∧
  0 ≤ right + rim (2, 2) - upper - rim (3, 1) ∧
  0 ≤ rim (3, 0) + rim (3, 1) - right - rim (4, 0) ∧
  0 ≤ rim (1, 0) + rim (0, 1) - rim (0, 0) - left ∧
  0 ≤ left + rim (0, 2) - rim (0, 1) - upper ∧
  0 ≤ upper + rim (0, 3) - rim (0, 2) - rim (1, 3) ∧
  0 ≤ rim (2, 0) + left - rim (1, 0) - right ∧
  0 ≤ right + upper - left - rim (2, 2) ∧
  0 ≤ rim (3, 0) + right - rim (2, 0) - rim (3, 1)

def Splits (rim : Height) (left upper right : Int) : Prop :=
  ∃ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : Int,
    left = a₁ + a₂ + a₃ ∧ upper = b₁ + b₂ + b₃ ∧ right = c₁ + c₂ + c₃ ∧
    Valid rim a₁ b₁ c₁ ∧ Valid rim a₂ b₂ c₂ ∧ Valid rim a₃ b₃ c₃

set_option maxHeartbeats 6000000

theorem residue000 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 0) (3 * upper + 0) (3 * right + 0)) :
    Splits rim (3 * left + 0) (3 * upper + 0) (3 * right + 0) := by
  simp only [Valid, scaled] at ok
  refine ⟨(left + 0), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem residue001 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 0) (3 * upper + 0) (3 * right + 1)) :
    Splits rim (3 * left + 0) (3 * upper + 0) (3 * right + 1) := by
  simp only [Valid, scaled] at ok
  refine ⟨(left + 0), (upper + 0), (right + 1), (left + 0), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem residue002 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 0) (3 * upper + 0) (3 * right + 2)) :
    Splits rim (3 * left + 0) (3 * upper + 0) (3 * right + 2) := by
  simp only [Valid, scaled] at ok
  refine ⟨(left + 0), (upper + 0), (right + 1), (left + 0), (upper + 0), (right + 1), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem residue010 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 0) (3 * upper + 1) (3 * right + 0)) :
    Splits rim (3 * left + 0) (3 * upper + 1) (3 * right + 0) := by
  simp only [Valid, scaled] at ok
  refine ⟨(left + 0), (upper + 1), (right + 0), (left + 0), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem residue011 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 0) (3 * upper + 1) (3 * right + 1)) :
    Splits rim (3 * left + 0) (3 * upper + 1) (3 * right + 1) := by
  simp only [Valid, scaled] at ok
  refine ⟨(left + 0), (upper + 1), (right + 1), (left + 0), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem residue012 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 0) (3 * upper + 1) (3 * right + 2)) :
    Splits rim (3 * left + 0) (3 * upper + 1) (3 * right + 2) := by
  simp only [Valid, scaled] at ok
  by_cases adjust : right + upper - left - rim (2, 2) < 0
  · refine ⟨(left + 0), (upper + 0), (right + 1), (left + 0), (upper + 0), (right + 1), (left + 0), (upper + 1), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega
  · refine ⟨(left + 0), (upper + 1), (right + 1), (left + 0), (upper + 0), (right + 1), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega

theorem residue020 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 0) (3 * upper + 2) (3 * right + 0)) :
    Splits rim (3 * left + 0) (3 * upper + 2) (3 * right + 0) := by
  simp only [Valid, scaled] at ok
  refine ⟨(left + 0), (upper + 1), (right + 0), (left + 0), (upper + 1), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem residue021 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 0) (3 * upper + 2) (3 * right + 1)) :
    Splits rim (3 * left + 0) (3 * upper + 2) (3 * right + 1) := by
  simp only [Valid, scaled] at ok
  by_cases adjust : right + upper - left - rim (2, 2) < 0
  · refine ⟨(left + 0), (upper + 1), (right + 0), (left + 0), (upper + 1), (right + 0), (left + 0), (upper + 0), (right + 1), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega
  · refine ⟨(left + 0), (upper + 1), (right + 1), (left + 0), (upper + 1), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega

theorem residue022 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 0) (3 * upper + 2) (3 * right + 2)) :
    Splits rim (3 * left + 0) (3 * upper + 2) (3 * right + 2) := by
  simp only [Valid, scaled] at ok
  by_cases adjust : right + upper - left - rim (2, 2) < 0
  · refine ⟨(left + 0), (upper + 1), (right + 1), (left + 0), (upper + 1), (right + 0), (left + 0), (upper + 0), (right + 1), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega
  · refine ⟨(left + 0), (upper + 1), (right + 1), (left + 0), (upper + 1), (right + 1), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega

theorem residue100 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 1) (3 * upper + 0) (3 * right + 0)) :
    Splits rim (3 * left + 1) (3 * upper + 0) (3 * right + 0) := by
  simp only [Valid, scaled] at ok
  refine ⟨(left + 1), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem residue101 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 1) (3 * upper + 0) (3 * right + 1)) :
    Splits rim (3 * left + 1) (3 * upper + 0) (3 * right + 1) := by
  simp only [Valid, scaled] at ok
  refine ⟨(left + 1), (upper + 0), (right + 1), (left + 0), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem residue102 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 1) (3 * upper + 0) (3 * right + 2)) :
    Splits rim (3 * left + 1) (3 * upper + 0) (3 * right + 2) := by
  simp only [Valid, scaled] at ok
  by_cases adjust : left + right - upper - rim (2, 0) < 0
  · refine ⟨(left + 0), (upper + 0), (right + 1), (left + 0), (upper + 0), (right + 1), (left + 1), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega
  · refine ⟨(left + 1), (upper + 0), (right + 1), (left + 0), (upper + 0), (right + 1), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega

theorem residue110 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 1) (3 * upper + 1) (3 * right + 0)) :
    Splits rim (3 * left + 1) (3 * upper + 1) (3 * right + 0) := by
  simp only [Valid, scaled] at ok
  refine ⟨(left + 1), (upper + 1), (right + 0), (left + 0), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem residue111 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 1) (3 * upper + 1) (3 * right + 1)) :
    Splits rim (3 * left + 1) (3 * upper + 1) (3 * right + 1) := by
  simp only [Valid, scaled] at ok
  refine ⟨(left + 1), (upper + 1), (right + 1), (left + 0), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem residue112 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 1) (3 * upper + 1) (3 * right + 2)) :
    Splits rim (3 * left + 1) (3 * upper + 1) (3 * right + 2) := by
  simp only [Valid, scaled] at ok
  by_cases adjust : left + upper - rim (0, 2) - right < 1
  · refine ⟨(left + 1), (upper + 0), (right + 1), (left + 0), (upper + 1), (right + 1), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega
  · refine ⟨(left + 1), (upper + 1), (right + 1), (left + 0), (upper + 0), (right + 1), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega

theorem residue120 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 1) (3 * upper + 2) (3 * right + 0)) :
    Splits rim (3 * left + 1) (3 * upper + 2) (3 * right + 0) := by
  simp only [Valid, scaled] at ok
  by_cases adjust : left + upper - rim (0, 2) - right < 0
  · refine ⟨(left + 0), (upper + 1), (right + 0), (left + 0), (upper + 1), (right + 0), (left + 1), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega
  · refine ⟨(left + 1), (upper + 1), (right + 0), (left + 0), (upper + 1), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega

theorem residue121 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 1) (3 * upper + 2) (3 * right + 1)) :
    Splits rim (3 * left + 1) (3 * upper + 2) (3 * right + 1) := by
  simp only [Valid, scaled] at ok
  by_cases adjust : left + right - upper - rim (2, 0) < 1
  · refine ⟨(left + 1), (upper + 1), (right + 0), (left + 0), (upper + 1), (right + 1), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega
  · refine ⟨(left + 1), (upper + 1), (right + 1), (left + 0), (upper + 1), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega

theorem residue122 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 1) (3 * upper + 2) (3 * right + 2)) :
    Splits rim (3 * left + 1) (3 * upper + 2) (3 * right + 2) := by
  simp only [Valid, scaled] at ok
  by_cases adjust : right + upper - left - rim (2, 2) < 0
  · refine ⟨(left + 1), (upper + 1), (right + 1), (left + 0), (upper + 1), (right + 0), (left + 0), (upper + 0), (right + 1), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega
  · refine ⟨(left + 1), (upper + 1), (right + 1), (left + 0), (upper + 1), (right + 1), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega

theorem residue200 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 2) (3 * upper + 0) (3 * right + 0)) :
    Splits rim (3 * left + 2) (3 * upper + 0) (3 * right + 0) := by
  simp only [Valid, scaled] at ok
  refine ⟨(left + 1), (upper + 0), (right + 0), (left + 1), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem residue201 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 2) (3 * upper + 0) (3 * right + 1)) :
    Splits rim (3 * left + 2) (3 * upper + 0) (3 * right + 1) := by
  simp only [Valid, scaled] at ok
  by_cases adjust : left + right - upper - rim (2, 0) < 0
  · refine ⟨(left + 1), (upper + 0), (right + 0), (left + 1), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 1), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega
  · refine ⟨(left + 1), (upper + 0), (right + 1), (left + 1), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega

theorem residue202 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 2) (3 * upper + 0) (3 * right + 2)) :
    Splits rim (3 * left + 2) (3 * upper + 0) (3 * right + 2) := by
  simp only [Valid, scaled] at ok
  by_cases adjust : left + right - upper - rim (2, 0) < 0
  · refine ⟨(left + 1), (upper + 0), (right + 1), (left + 1), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 1), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega
  · refine ⟨(left + 1), (upper + 0), (right + 1), (left + 1), (upper + 0), (right + 1), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega

theorem residue210 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 2) (3 * upper + 1) (3 * right + 0)) :
    Splits rim (3 * left + 2) (3 * upper + 1) (3 * right + 0) := by
  simp only [Valid, scaled] at ok
  by_cases adjust : left + upper - rim (0, 2) - right < 0
  · refine ⟨(left + 1), (upper + 0), (right + 0), (left + 1), (upper + 0), (right + 0), (left + 0), (upper + 1), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega
  · refine ⟨(left + 1), (upper + 1), (right + 0), (left + 1), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega

theorem residue211 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 2) (3 * upper + 1) (3 * right + 1)) :
    Splits rim (3 * left + 2) (3 * upper + 1) (3 * right + 1) := by
  simp only [Valid, scaled] at ok
  by_cases adjust : right + upper - left - rim (2, 2) < 1
  · refine ⟨(left + 1), (upper + 1), (right + 0), (left + 1), (upper + 0), (right + 1), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega
  · refine ⟨(left + 1), (upper + 1), (right + 1), (left + 1), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega

theorem residue212 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 2) (3 * upper + 1) (3 * right + 2)) :
    Splits rim (3 * left + 2) (3 * upper + 1) (3 * right + 2) := by
  simp only [Valid, scaled] at ok
  by_cases adjust : left + right - upper - rim (2, 0) < 0
  · refine ⟨(left + 1), (upper + 1), (right + 1), (left + 1), (upper + 0), (right + 0), (left + 0), (upper + 0), (right + 1), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega
  · refine ⟨(left + 1), (upper + 1), (right + 1), (left + 1), (upper + 0), (right + 1), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega

theorem residue220 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 2) (3 * upper + 2) (3 * right + 0)) :
    Splits rim (3 * left + 2) (3 * upper + 2) (3 * right + 0) := by
  simp only [Valid, scaled] at ok
  by_cases adjust : left + upper - rim (0, 2) - right < 0
  · refine ⟨(left + 1), (upper + 1), (right + 0), (left + 1), (upper + 0), (right + 0), (left + 0), (upper + 1), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega
  · refine ⟨(left + 1), (upper + 1), (right + 0), (left + 1), (upper + 1), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega

theorem residue221 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 2) (3 * upper + 2) (3 * right + 1)) :
    Splits rim (3 * left + 2) (3 * upper + 2) (3 * right + 1) := by
  simp only [Valid, scaled] at ok
  by_cases adjust : left + upper - rim (0, 2) - right < 0
  · refine ⟨(left + 1), (upper + 1), (right + 1), (left + 1), (upper + 0), (right + 0), (left + 0), (upper + 1), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega
  · refine ⟨(left + 1), (upper + 1), (right + 1), (left + 1), (upper + 1), (right + 0), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
    unfold Valid
    omega

theorem residue222 (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) (3 * left + 2) (3 * upper + 2) (3 * right + 2)) :
    Splits rim (3 * left + 2) (3 * upper + 2) (3 * right + 2) := by
  simp only [Valid, scaled] at ok
  refine ⟨(left + 1), (upper + 1), (right + 1), (left + 1), (upper + 1), (right + 1), (left + 0), (upper + 0), (right + 0), by omega, by omega, by omega, ?_⟩
  unfold Valid
  omega

theorem split_valid (rim : Height) (left upper right : Int)
    (ok : Valid (scaled 3 rim) left upper right) : Splits rim left upper right := by
  have parts (value : Int) : ∃ base : Int,
      value = 3 * base + 0 ∨ value = 3 * base + 1 ∨ value = 3 * base + 2 :=
    ⟨value / 3, by omega⟩
  obtain ⟨low, lowCase⟩ := parts left
  obtain ⟨mid, midCase⟩ := parts upper
  obtain ⟨high, highCase⟩ := parts right
  rcases lowCase with rfl | rfl | rfl <;> rcases midCase with rfl | rfl | rfl <;>
    rcases highCase with rfl | rfl | rfl
  · exact residue000 rim low mid high ok
  · exact residue001 rim low mid high ok
  · exact residue002 rim low mid high ok
  · exact residue010 rim low mid high ok
  · exact residue011 rim low mid high ok
  · exact residue012 rim low mid high ok
  · exact residue020 rim low mid high ok
  · exact residue021 rim low mid high ok
  · exact residue022 rim low mid high ok
  · exact residue100 rim low mid high ok
  · exact residue101 rim low mid high ok
  · exact residue102 rim low mid high ok
  · exact residue110 rim low mid high ok
  · exact residue111 rim low mid high ok
  · exact residue112 rim low mid high ok
  · exact residue120 rim low mid high ok
  · exact residue121 rim low mid high ok
  · exact residue122 rim low mid high ok
  · exact residue200 rim low mid high ok
  · exact residue201 rim low mid high ok
  · exact residue202 rim low mid high ok
  · exact residue210 rim low mid high ok
  · exact residue211 rim low mid high ok
  · exact residue212 rim low mid high ok
  · exact residue220 rim low mid high ok
  · exact residue221 rim low mid high ok
  · exact residue222 rim low mid high ok

end FourSplit
#print axioms FourSplit.split_valid
