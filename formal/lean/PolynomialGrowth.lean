import Lean

namespace PolynomialGrowth

/-- Polynomial evaluation with the most significant coefficient first. -/
def evaluate : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c * x ^ cs.length + evaluate cs x

def coefficientMass : List Int → Nat
  | [] => 0
  | c :: cs => c.natAbs + coefficientMass cs

private theorem abs_cast_pow (x k : Nat) : ((x : Int) ^ k).natAbs = x ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Int.pow_succ, Nat.pow_succ, Int.natAbs_mul, ih, Int.natAbs_ofNat]

theorem evaluation_bound (cs : List Int) (x : Nat) (hx : 0 < x) :
    (evaluate cs x).natAbs ≤ coefficientMass cs * x ^ (cs.length - 1) := by
  induction cs with
  | nil => simp [evaluate, coefficientMass]
  | cons c cs ih =>
      simp only [evaluate, coefficientMass, List.length_cons, Nat.add_sub_cancel]
      calc
        _ ≤ (c * (x : Int) ^ cs.length).natAbs + (evaluate cs x).natAbs :=
          Int.natAbs_add_le _ _
        _ ≤ c.natAbs * x ^ cs.length + coefficientMass cs * x ^ cs.length := by
          rw [Int.natAbs_mul, abs_cast_pow]
          exact Nat.add_le_add_left (Nat.le_trans ih
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (Nat.sub_le _ _)))) _
        _ = _ := (Nat.add_mul _ _ _).symm

private theorem leading_zero {f : Nat → Nat} (C N : Nat) (D c : Int)
    (cs : List Int) (degree : 3 ≤ cs.length)
    (growth : ∀ t : Nat, N ≤ t → f t ≤ C * t * t)
    (law : ∀ t : Nat, evaluate (c :: cs) t = D * (f t : Int)) :
    c = 0 := by
  apply Classical.byContradiction
  intro nonzero
  let t := D.natAbs * C + coefficientMass cs + N + 1
  have positive : 0 < t := by omega
  have pastStart : N ≤ t := by omega
  have nonzeroAbs : 1 ≤ c.natAbs := Int.natAbs_pos.mpr nonzero
  have front : c * (t : Int) ^ cs.length = evaluate (c :: cs) t - evaluate cs t := by
    rw [evaluate, Int.add_sub_cancel]
  have bound : t ^ cs.length ≤ (D.natAbs * C + coefficientMass cs) * t ^ (cs.length - 1) := by
    calc
      _ ≤ c.natAbs * t ^ cs.length := by
        simpa using Nat.mul_le_mul_right (t ^ cs.length) nonzeroAbs
      _ = (c * (t : Int) ^ cs.length).natAbs := by rw [Int.natAbs_mul, abs_cast_pow]
      _ ≤ (evaluate (c :: cs) t).natAbs + (evaluate cs t).natAbs := by
        rw [front]
        exact Int.natAbs_sub_le _ _
      _ ≤ (D.natAbs * C) * t ^ (cs.length - 1) +
            coefficientMass cs * t ^ (cs.length - 1) := by
        rw [law t, Int.natAbs_mul, Int.natAbs_ofNat]
        apply Nat.add_le_add _ (evaluation_bound cs t positive)
        calc
          _ ≤ D.natAbs * (C * t * t) := Nat.mul_le_mul_left _ (growth t pastStart)
          _ = (D.natAbs * C) * t ^ 2 := by simp [Nat.pow_succ, Nat.mul_assoc]
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right positive (by omega))
      _ = _ := (Nat.add_mul _ _ _).symm
  have power : t ^ cs.length = t * t ^ (cs.length - 1) := by
    have exponent : cs.length - 1 + 1 = cs.length := by omega
    calc
      t ^ cs.length = t ^ (cs.length - 1 + 1) := congrArg (fun k : Nat => t ^ k) exponent.symm
      _ = _ := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [power] at bound
  have := Nat.le_of_mul_le_mul_right bound (Nat.pow_pos positive)
  omega

/-- An eventual quadratic bound annihilates all coefficients above degree two. -/
theorem degree_at_most_two {f : Nat → Nat} (C N : Nat) (D : Int) (cs : List Int)
    (growth : ∀ t : Nat, N ≤ t → f t ≤ C * t * t)
    (law : ∀ t : Nat, evaluate cs t = D * (f t : Int)) :
    ∃ a b c : Int, ∀ t : Nat,
      a * ((t : Int) * t) + b * t + c = D * (f t : Int) := by
  induction cs with
  | nil =>
      exact ⟨0, 0, 0, fun t => by simpa [evaluate] using law t⟩
  | cons c cs ih =>
      by_cases degree : 3 ≤ cs.length
      · have zero := leading_zero C N D c cs degree growth law
        exact ih (fun t => by simpa [evaluate, zero] using law t)
      · rcases cs with _ | ⟨b, cs⟩
        · exact ⟨0, 0, c, fun t => by simpa [evaluate] using law t⟩
        · rcases cs with _ | ⟨a, cs⟩
          · exact ⟨0, c, b, fun t => by simpa [evaluate, Int.pow_succ] using law t⟩
          · rcases cs with _ | ⟨extra, cs⟩
            · exact ⟨c, b, a, fun t => by simpa [evaluate, Int.pow_succ, Int.add_assoc] using law t⟩
            · simp at degree

#print axioms evaluation_bound
#print axioms degree_at_most_two

end PolynomialGrowth
