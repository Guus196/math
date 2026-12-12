import KostantCounting

namespace EhrhartCells.TypeA.Kostant

/-- Weak compositions of a nonnegative amount into `k + 1` positions,
    counted by the amount assigned to the first `k` positions. -/
def weakCount : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, q => ((List.range (q + 1)).map (weakCount k)).sum

def weakInt (k : Nat) (x : Int) : Int :=
  if x < 0 then 0 else (weakCount k x.toNat : Int)

theorem weakCount_zero (k : Nat) : weakCount k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [weakCount] using ih

private theorem sum_append_nat (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem weakCount_step (k q : Nat) :
    weakCount (k + 1) (q + 1) = weakCount (k + 1) q + weakCount k (q + 1) := by
  change ((List.range (q + 1 + 1)).map (weakCount k)).sum =
    ((List.range (q + 1)).map (weakCount k)).sum + weakCount k (q + 1)
  rw [List.range_succ, List.map_append, sum_append_nat]
  simp

theorem weakInt_difference (k : Nat) (x : Int) :
    weakInt (k + 1) x - weakInt (k + 1) (x - 1) = weakInt k x := by
  rcases Int.lt_trichotomy x 0 with neg | rfl | pos
  · simp [weakInt, neg, show x - 1 < 0 by omega]
  · simp [weakInt, weakCount_zero]
  · have eq : x.toNat = (x - 1).toNat + 1 := by omega
    rw [weakInt, weakInt, weakInt, if_neg (by omega), if_neg (by omega), if_neg (by omega), eq,
      weakCount_step, Int.natCast_add]
    omega

theorem weakInt_zero (x : Int) :
    weakInt 0 x - weakInt 0 (x - 1) = if x = 0 then 1 else 0 := by
  rcases Int.lt_trichotomy x 0 with neg | rfl | pos
  · simp [weakInt, neg, show x - 1 < 0 by omega, Int.ne_of_lt neg]
  · decide
  · simp [weakInt, weakCount, Int.ne_of_gt pos, show ¬ x < 0 by omega, show ¬ x - 1 < 0 by omega]

def factorial : Nat → Int
  | 0 => 1
  | k + 1 => (k + 1 : Nat) * factorial k

theorem factorial_positive (k : Nat) : 0 < factorial k := by
  induction k with
  | zero => decide
  | succ k ih => exact Int.mul_pos (by omega) ih

def rising : Nat → Int → Int
  | 0, _ => 1
  | k + 1, x => (x + (k + 1 : Nat)) * rising k x

theorem rising_shift (k : Nat) (x : Int) : rising (k + 1) (x - 1) = x * rising k x := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    change (x - 1 + (k + 1 + 1 : Nat)) * rising (k + 1) (x - 1) =
      x * ((x + (k + 1 : Nat)) * rising k x)
    rw [ih, show x - 1 + (k + 1 + 1 : Nat) = x + (k + 1 : Nat) by omega]
    ac_rfl

theorem rising_difference (k : Nat) (x : Int) :
    rising (k + 1) x - rising (k + 1) (x - 1) = (k + 1 : Nat) * rising k x := by
  rw [rising_shift]
  change ((x + (k + 1 : Nat)) * rising k x) - x * rising k x = _
  rw [Int.add_mul]
  omega

theorem factorial_weakCount (k q : Nat) :
    factorial k * (weakCount k q : Int) = rising k q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    induction q with
    | zero =>
      rw [weakCount_zero, Int.natCast_one, Int.mul_one]
      change (k + 1 : Nat) * factorial k = (0 + (k + 1 : Nat)) * rising k 0
      have eq : factorial k = rising k 0 := by simpa [weakCount_zero] using ih 0
      rw [Int.zero_add, eq]
    | succ q step =>
      have h := rising_difference k ((q + 1 : Nat) : Int)
      rw [show ((q + 1 : Nat) : Int) - 1 = q by omega] at h
      rw [weakCount_step, Int.natCast_add, Int.mul_add, step]
      have eq : factorial (k + 1) * (weakCount k (q + 1) : Int) =
          (k + 1 : Nat) * rising k (q + 1 : Nat) := by
        change ((k + 1 : Nat) * factorial k) * (weakCount k (q + 1) : Int) = _
        rw [Int.mul_assoc, ih]
      rw [eq]
      omega

theorem factorial_weakInt (k : Nat) (x : Int) (hx : 0 ≤ x) :
    factorial k * weakInt k x = rising k x := by
  rw [weakInt, if_neg (by omega), factorial_weakCount, Int.toNat_of_nonneg hx]

end EhrhartCells.TypeA.Kostant
