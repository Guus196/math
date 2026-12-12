import Lean

/-! The fundamental parallelogram of an empty integral triangle. -/
namespace HiveTriangle

variable {ι : Type}

def combination (u v : ι → Int) (a b : Int) : ι → Int :=
  fun p => a * u p + b * v p

/-- Independence of the two integer directions. -/
def Independent (u v : ι → Int) : Prop :=
  ∀ ⦃a b c d : Int⦄, combination u v a b = combination u v c d → a = c ∧ b = d

def determinant (u v : ι → Int) (p q : ι) : Int :=
  u p * v q - u q * v p

private theorem combination_minor_left (u v : ι → Int) (p q : ι) (a b : Int) :
    determinant (combination u v a b) v p q = a * determinant u v p q := by
  simp only [determinant, combination, Int.add_mul, Int.mul_sub, Int.mul_assoc]
  rw [Int.mul_comm (v p) (v q)]
  omega

private theorem combination_minor_right (u v : ι → Int) (p q : ι) (a b : Int) :
    determinant u (combination u v a b) p q = b * determinant u v p q := by
  simp only [determinant, combination, Int.mul_add, Int.mul_sub]
  rw [Int.mul_left_comm (u p) a, Int.mul_left_comm (u q) a,
    Int.mul_left_comm (u p) b, Int.mul_left_comm (u q) b, Int.mul_comm (u p) (u q)]
  omega

/-- A nonzero two-coordinate minor certifies independence. -/
theorem independent_of_minor {u v : ι → Int} {p q : ι}
    (nonzero : determinant u v p q ≠ 0) : Independent u v := by
  intro a b c d eq
  have left := congrArg (fun x => determinant x v p q) eq
  have right := congrArg (fun x => determinant u x p q) eq
  simp only [combination_minor_left] at left
  simp only [combination_minor_right] at right
  exact ⟨Int.eq_of_mul_eq_mul_right nonzero left, Int.eq_of_mul_eq_mul_right nonzero right⟩

/-- Independence is equivalent to the existence of a nonzero minor. -/
theorem independent_iff_minor {u v : ι → Int} :
    Independent u v ↔ ∃ p q, determinant u v p q ≠ 0 := by
  constructor
  · intro independent
    apply Classical.byContradiction
    intro none
    have all (p q : ι) : determinant u v p q = 0 := by
      apply Classical.byContradiction
      intro nz
      exact none ⟨p, q, nz⟩
    by_cases nonzero : ∃ p, u p ≠ 0
    · obtain ⟨p, hp⟩ := nonzero
      have relation : combination u v (v p) (-u p) = combination u v 0 0 := by
        funext q
        have eq := all p q
        simp only [determinant] at eq
        simp only [combination, Int.neg_mul, Int.zero_mul, Int.zero_add]
        rw [Int.mul_comm (v p) (u q)]
        omega
      have := (independent relation).2
      omega
    · have zero (p : ι) : u p = 0 := by
        apply Classical.byContradiction
        intro nz
        exact nonzero ⟨p, nz⟩
      have relation : combination u v 1 0 = combination u v 0 0 := by
        funext p
        simp [combination, zero p]
      have := (independent relation).1
      omega
  · rintro ⟨p, q, nonzero⟩
    exact independent_of_minor nonzero

/-- Integral points in the rational span, expressed by clearing a
positive common denominator. -/
def InSaturatedSpan (u v z : ι → Int) : Prop :=
  ∃ q a b : Int, 0 < q ∧ (fun p => q * z p) = combination u v a b

/-- The closed triangle on zero and the two directions contains only
its three vertices as integral points. -/
def EmptyUnitTriangle (u v : ι → Int) : Prop :=
  ∀ (z : ι → Int) (q a b : Int), 0 < q → 0 ≤ a → 0 ≤ b → a + b ≤ q →
    (fun p => q * z p) = combination u v a b →
    z = (fun _ => 0) ∨ z = u ∨ z = v

/-- Integer division translates the point into the half-open fundamental
parallelogram. If the remainder coefficients add to more than the
denominator, reflect in its center to reach the closed triangle. -/
theorem parallelogram_integral_coordinates {u v z : ι → Int} (independent : Independent u v)
    (empty : EmptyUnitTriangle u v) {q a b : Int} (positive : 0 < q)
    (point : (fun p => q * z p) = combination u v a b) :
    q * (a / q) = a ∧ q * (b / q) = b := by
  let r := a % q
  let s := b % q
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hs : 0 ≤ s := Int.emod_nonneg _ (by omega)
  have hrq : r < q := Int.emod_lt_of_pos _ positive
  have hsq : s < q := Int.emod_lt_of_pos _ positive
  have da : q * (a / q) + r = a := Int.ediv_add_emod a q
  have db : q * (b / q) + s = b := Int.ediv_add_emod b q
  let w (p : ι) := z p - (a / q) * u p - (b / q) * v p
  have reduced : (fun p => q * w p) = combination u v r s := by
    funext p
    have eq := congrFun point p
    have au := congrArg (fun x : Int => x * u p) da
    have bv := congrArg (fun x : Int => x * v p) db
    simp only [Int.add_mul] at au bv
    change q * z p = a * u p + b * v p at eq
    simp only [w, combination, Int.mul_sub, ← Int.mul_assoc]
    omega
  have insideBox {x : ι → Int} {i j : Int} (hi : 0 ≤ i) (hj : 0 ≤ j)
      (hiq : i < q) (hjq : j < q) (sum : i + j ≤ q)
      (eq : (fun p => q * x p) = combination u v i j) : i = 0 ∧ j = 0 := by
    rcases empty x q i j positive hi hj sum eq with hx | hx | hx
    · have coords : combination u v i j = combination u v 0 0 := by
        rw [← eq, hx] <;> funext p <;> simp [combination]
      exact independent coords
    · have coords : combination u v i j = combination u v q 0 := by
        rw [← eq, hx] <;> funext p <;> simp [combination]
      have := (independent coords).1
      omega
    · have coords : combination u v i j = combination u v 0 q := by
        rw [← eq, hx] <;> funext p <;> simp [combination]
      have := (independent coords).2
      omega
  have zeroRemainders : r = 0 ∧ s = 0 := by
    by_cases sum : r + s ≤ q
    · exact insideBox hr hs hrq hsq sum reduced
    · let reflected (p : ι) := u p + v p - w p
      have reflectedEq : (fun p => q * reflected p) = combination u v (q - r) (q - s) := by
        funext p
        have eq := congrFun reduced p
        change q * w p = r * u p + s * v p at eq
        simp only [reflected, combination, Int.mul_add, Int.mul_sub, Int.sub_mul]
        omega
      have impossible := insideBox (by omega) (by omega) (by omega) (by omega)
        (by omega) reflectedEq
      omega
  omega

/-- The two directions are a basis of the saturated lattice in their
plane, with unique integral coordinates. -/
theorem saturated_span_basis {u v z : ι → Int} (independent : Independent u v)
    (empty : EmptyUnitTriangle u v) :
    InSaturatedSpan u v z ↔
      ∃ a b : Int, z = combination u v a b ∧
        ∀ c d : Int, z = combination u v c d → c = a ∧ d = b := by
  constructor
  · rintro ⟨q, a, b, positive, point⟩
    obtain ⟨ha, hb⟩ := parallelogram_integral_coordinates independent empty positive point
    have repr : z = combination u v (a / q) (b / q) := by
      funext p
      apply Int.eq_of_mul_eq_mul_left (by omega : q ≠ 0)
      have eq := congrFun point p
      change q * z p = a * u p + b * v p at eq
      simpa only [combination, Int.mul_add, ← Int.mul_assoc, ha, hb] using eq
    exact ⟨_, _, repr, fun _ _ other => independent (other.symm.trans repr)⟩
  · rintro ⟨a, b, point, _⟩
    exact ⟨1, a, b, by decide, by simpa only [Int.one_mul] using point⟩

end HiveTriangle

#print axioms HiveTriangle.parallelogram_integral_coordinates
#print axioms HiveTriangle.saturated_span_basis
#print axioms HiveTriangle.independent_of_minor
#print axioms HiveTriangle.independent_iff_minor
