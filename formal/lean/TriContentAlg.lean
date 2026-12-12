import SignsWide

/-!
# Day 12 · the closed form of the two-row ballot count

`gt2 q A B` is defined by the branching recursion of two-row Gelfand–Tsetlin
patterns on `q` free positions:

  `gt2 0 A B = [A = 0 ∧ B = 0]`,
  `gt2 (q+1) A B = Σ_{a ≤ A, B ≤ a} Σ_{b ≤ B} gt2 q a b`.

It is the number of semistandard tableaux of shape `(A, B)` with entries in
`[q]` (proved for the actual pair enumeration in `TriContentPairs`). Here we prove
the product formula, for every `n` and `B ≤ A`,

  `(n+1)! · n! · gt2 (n+2) A B = (A − B + 1) · rf (A+2) n · rf (B+1) n`,

where `rf x k = x (x+1) ⋯ (x+k−1)` is the rising factorial. Only telescoping
identities are used; every algebraic step factors out one atom.
-/

namespace Day12Sign

open TwoLetter (rsum rsum_congr rsum_mul)
open LeanSigns (fact sum_append_nat')

/-! ## Rising factorials over the integers -/

/-- `rf x k = x (x+1) ⋯ (x+k-1)`. -/
def rf (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => rf x k * (x + k)

theorem rf_zero (x : Int) : rf x 0 = 1 := rfl

theorem rf_succ (x : Int) (k : Nat) : rf x (k + 1) = rf x k * (x + k) := rfl

theorem rf_succ' (x : Int) : ∀ k : Nat, rf x (k + 1) = x * rf (x + 1) k
  | 0 => by simp [rf]
  | k + 1 => by
    rw [rf_succ, rf_succ' x k, rf_succ, Int.mul_assoc]
    congr 2
    push_cast
    omega

theorem rf_zero_base (k : Nat) : rf 0 (k + 1) = 0 := by
  rw [rf_succ', Int.zero_mul]

/-- Telescoping step: `rf (x+1) (k+1) - rf x (k+1) = (k+1) rf (x+1) k`. -/
theorem rf_tele (x : Int) (k : Nat) :
    rf (x + 1) (k + 1) - rf x (k + 1) = ((k : Int) + 1) * rf (x + 1) k := by
  rw [rf_succ (x + 1), rf_succ' x]
  have e : rf (x + 1) k * (x + 1 + k) = rf (x + 1) k * x + rf (x + 1) k * ((k : Int) + 1) := by
    rw [← Int.mul_add]
    congr 1
    omega
  rw [e, Int.mul_comm x, Int.mul_comm ((k : Int) + 1)]
  omega

/-- Hockey stick: `(n+1) Σ_{i<N} rf (x0+i+1) n = rf (x0+N) (n+1) − rf x0 (n+1)`. -/
theorem tele_sum (n : Nat) (x0 : Int) : ∀ N : Nat,
    ((n : Int) + 1) * rsum (fun i => rf (x0 + i + 1) n) N = rf (x0 + N) (n + 1) - rf x0 (n + 1)
  | 0 => by simp [rsum]
  | N + 1 => by
    show ((n : Int) + 1) * (rsum (fun i => rf (x0 + i + 1) n) N + rf (x0 + N + 1) n) = _
    rw [Int.mul_add, tele_sum n x0 N]
    have h := rf_tele (x0 + N) n
    have e : x0 + ((N + 1 : Nat) : Int) = x0 + N + 1 := by push_cast; omega
    rw [e]
    omega

/-! ## Elementary sums -/

theorem rsum_const (c : Int) : ∀ N : Nat, rsum (fun _ => c) N = (N : Int) * c
  | 0 => by simp [rsum]
  | N + 1 => by
    show rsum (fun _ => c) N + c = _
    rw [rsum_const c N]
    push_cast
    rw [Int.add_mul, Int.one_mul]

theorem rsum_indicator (c : Int) : ∀ N : Nat,
    rsum (fun i => if i = 0 then c else 0) (N + 1) = c
  | 0 => by simp [rsum]
  | N + 1 => by
    show rsum (fun i => if i = 0 then c else 0) (N + 1) + (if N + 1 = 0 then c else 0) = c
    rw [rsum_indicator c N, if_neg (by omega), Int.add_zero]

theorem rsum_all_zero {f : Nat → Int} : ∀ N : Nat, (∀ i, i < N → f i = 0) → rsum f N = 0
  | 0, _ => rfl
  | N + 1, h => by
    show rsum f N + f N = 0
    rw [rsum_all_zero N (fun i hi => h i (by omega)), h N (by omega), Int.add_zero]

theorem sum_range_cast (f : Nat → Nat) : ∀ N : Nat,
    ((((List.range N).map f).sum : Nat) : Int) = rsum (fun i => (f i : Int)) N
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ, List.map_append, sum_append_nat']
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    push_cast
    rw [sum_range_cast f N]
    rfl

/-- A guarded sum `Σ_{a<N, B ≤ a} F a` as a sum over `a = B + i`. -/
theorem rsum_guard_zero (F : Nat → Int) (B : Nat) : ∀ N : Nat, N ≤ B →
    rsum (fun a => if B ≤ a then F a else 0) N = 0
  | 0, _ => rfl
  | N + 1, h => by
    show rsum (fun a => if B ≤ a then F a else 0) N + (if B ≤ N then F N else 0) = 0
    rw [rsum_guard_zero F B N (by omega), if_neg (by omega), Int.add_zero]

theorem rsum_guard (F : Nat → Int) (B : Nat) : ∀ N : Nat, B ≤ N →
    rsum (fun a => if B ≤ a then F a else 0) N = rsum (fun i => F (B + i)) (N - B)
  | 0, h => by
    have : B = 0 := by omega
    subst this
    rfl
  | N + 1, h => by
    by_cases hb : B ≤ N
    · show rsum (fun a => if B ≤ a then F a else 0) N + (if B ≤ N then F N else 0) = _
      rw [rsum_guard F B N hb, if_pos hb, show N + 1 - B = (N - B) + 1 by omega]
      show _ = rsum (fun i => F (B + i)) (N - B) + F (B + (N - B))
      rw [show B + (N - B) = N by omega]
    · have hB : B = N + 1 := by omega
      rw [rsum_guard_zero F B (N + 1) (by omega), hB, Nat.sub_self]
      rfl

/-! ## The branching recursion -/

/-- The number of pairs on `q` free positions (see `TriContentPairs`). -/
def gt2 : Nat → Nat → Nat → Nat
  | 0, A, B => if A = 0 ∧ B = 0 then 1 else 0
  | q + 1, A, B => ((List.range (A + 1)).map fun a =>
      if B ≤ a then ((List.range (B + 1)).map fun b => gt2 q a b).sum else 0).sum

theorem gt2_succ_cast (q A B : Nat) :
    (gt2 (q + 1) A B : Int) = rsum (fun a => if B ≤ a then
      rsum (fun b => (gt2 q a b : Int)) (B + 1) else 0) (A + 1) := by
  show ((((List.range (A + 1)).map fun a =>
      if B ≤ a then ((List.range (B + 1)).map fun b => gt2 q a b).sum else 0).sum : Nat) : Int) = _
  rw [sum_range_cast]
  apply rsum_congr
  intro a
  split
  · exact sum_range_cast _ _
  · rfl

theorem gt2_lt : ∀ (q A B : Nat), A < B → gt2 q A B = 0
  | 0, A, B, h => by
    simp only [gt2]
    rw [if_neg (by omega)]
  | q + 1, A, B, h => by
    have c := gt2_succ_cast q A B
    rw [rsum_guard_zero _ B (A + 1) (by omega)] at c
    omega

/-- The branching recursion as a sum over `a = B + i`. -/
theorem gt2_succ (q A B : Nat) (h : B ≤ A) :
    (gt2 (q + 1) A B : Int) =
      rsum (fun i => rsum (fun b => (gt2 q (B + i) b : Int)) (B + 1)) (A + 1 - B) := by
  rw [gt2_succ_cast, rsum_guard _ B (A + 1) (by omega)]

theorem gt2_one (A B : Nat) : gt2 1 A B = if B = 0 then 1 else 0 := by
  by_cases hAB : B ≤ A
  · have c : (gt2 1 A B : Int) = _ := gt2_succ 0 A B hAB
    by_cases hB : B = 0
    · subst hB
      rw [if_pos rfl]
      have inner : ∀ i, rsum (fun b => (gt2 0 (0 + i) b : Int)) (0 + 1) =
          if i = 0 then 1 else 0 := by
        intro i
        show (0 : Int) + (gt2 0 (0 + i) 0 : Int) = _
        by_cases hi : i = 0 <;> simp [gt2, hi]
      rw [rsum_congr inner, Nat.sub_zero, rsum_indicator] at c
      omega
    · rw [if_neg hB]
      have zero : ∀ i, rsum (fun b => (gt2 0 (B + i) b : Int)) (B + 1) = 0 := by
        intro i
        apply rsum_all_zero
        intro b _
        simp only [gt2]
        rw [if_neg (by omega)]
        rfl
      rw [rsum_congr zero, rsum_const, Int.mul_zero] at c
      omega
  · rw [gt2_lt 1 A B (by omega), if_neg (by omega)]

theorem gt2_two (A B : Nat) (h : B ≤ A) : (gt2 2 A B : Int) = (A : Int) - B + 1 := by
  rw [gt2_succ 1 A B h]
  have inner : ∀ i, rsum (fun b => (gt2 1 (B + i) b : Int)) (B + 1) = 1 := by
    intro i
    have e : ∀ b, (gt2 1 (B + i) b : Int) = if b = 0 then 1 else 0 := by
      intro b
      rw [gt2_one]
      split <;> rfl
    rw [rsum_congr e, rsum_indicator]
  rw [rsum_congr inner, rsum_const, Int.mul_one]
  omega

/-! ## The two summation lemmas -/

/-- Inner sum. For `a : Int`,
`(n+1)(n+2) Σ_{b ≤ B} (a − b + 1) rf (b+1) n = rf (B+1) (n+1) ((n+2)(a+1) − (n+1) B)`. -/
theorem inner_sum (n B : Nat) (a : Int) :
    ((n : Int) + 1) * ((n : Int) + 2) *
        rsum (fun b => (a - b + 1) * rf ((b : Int) + 1) n) (B + 1) =
      rf ((B : Int) + 1) (n + 1) * (((n : Int) + 2) * (a + 1) - ((n : Int) + 1) * B) := by
  -- termwise: (a - b + 1) rf (b+1) n = (a + n + 2) rf (b+1) n - rf (b+1) (n+1)
  have term : ∀ b : Nat, (a - b + 1) * rf ((b : Int) + 1) n =
      (a + n + 2) * rf (0 + b + 1) n - rf (0 + b + 1) (n + 1) := by
    intro b
    rw [Int.zero_add, rf_succ]
    have e1 : (a - b + 1) * rf ((b : Int) + 1) n =
        a * rf ((b : Int) + 1) n - (b : Int) * rf ((b : Int) + 1) n + rf ((b : Int) + 1) n := by
      rw [Int.add_mul, Int.sub_mul, Int.one_mul]
    have e2 : (a + n + 2) * rf ((b : Int) + 1) n =
        a * rf ((b : Int) + 1) n + (n : Int) * rf ((b : Int) + 1) n + 2 * rf ((b : Int) + 1) n := by
      rw [Int.add_mul, Int.add_mul]
    have e3 : rf ((b : Int) + 1) n * ((b : Int) + 1 + n) =
        (b : Int) * rf ((b : Int) + 1) n + rf ((b : Int) + 1) n + (n : Int) * rf ((b : Int) + 1) n := by
      rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_comm _ (b : Int), Int.mul_comm _ (n : Int)]
    rw [e1, e2, e3]
    omega
  rw [rsum_congr term, TwoLetter.rsum_sub, rsum_mul]
  have s0 := tele_sum n 0 (B + 1)
  have s1 := tele_sum (n + 1) 0 (B + 1)
  rw [rf_zero_base, Int.sub_zero] at s0 s1
  have e4 : (0 : Int) + ((B + 1 : Nat) : Int) = (B : Int) + 1 := by push_cast; omega
  rw [e4] at s0 s1
  -- s0 : (n+1) Σ rf (0+i+1) n = rf (B+1) (n+1);  s1 : (n+2) Σ rf (0+i+1) (n+1) = rf (B+1) (n+2)
  have cast2 : ((n + 1 : Nat) : Int) + 1 = (n : Int) + 2 := by push_cast; omega
  rw [cast2] at s1
  rw [rf_succ ((B : Int) + 1) (n + 1)] at s1
  generalize hS0 : rsum (fun i => rf (0 + (i : Int) + 1) n) (B + 1) = S0 at s0 ⊢
  generalize hS1 : rsum (fun i => rf (0 + (i : Int) + 1) (n + 1)) (B + 1) = S1 at s1 ⊢
  generalize hR : rf ((B : Int) + 1) (n + 1) = R at s0 s1 ⊢
  -- goal: (n+1)(n+2)((a+n+2) S0 - S1) = R ((n+2)(a+1) - (n+1)B)
  have g1 : ((n : Int) + 1) * ((n : Int) + 2) * ((a + n + 2) * S0 - S1) =
      ((n : Int) + 2) * (a + n + 2) * (((n : Int) + 1) * S0) -
        ((n : Int) + 1) * (((n : Int) + 2) * S1) := by
    rw [Int.mul_sub]
    congr 1
    · simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    · simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [g1, s0, s1]
  push_cast
  -- R ((n+2)(a+n+2)) - (n+1)(R (B+1+(n+1))) = R ((n+2)(a+1) - (n+1)B)
  have poly : ((n : Int) + 2) * (a + n + 2) - ((n : Int) + 1) * ((B : Int) + 1 + ((n : Int) + 1)) =
      ((n : Int) + 2) * (a + 1) - ((n : Int) + 1) * B := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
    simp only [Int.mul_comm (n : Int) a, Int.mul_comm (n : Int) (B : Int)]
    omega
  rw [← poly, Int.mul_sub]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- Outer sum. `Σ_{i<N} rf (B+i+2) n ((n+2)(B+i+1) − (n+1) B) = N · rf (B+N+1) (n+1)`. -/
theorem outer_sum (n B : Nat) : ∀ N : Nat,
    rsum (fun i => rf ((B : Int) + i + 2) n *
        (((n : Int) + 2) * ((B : Int) + i + 1) - ((n : Int) + 1) * B)) N =
      (N : Int) * rf ((B : Int) + N + 1) (n + 1)
  | 0 => by simp [rsum]
  | N + 1 => by
    show rsum _ N + rf ((B : Int) + N + 2) n *
        (((n : Int) + 2) * ((B : Int) + N + 1) - ((n : Int) + 1) * B) = _
    rw [outer_sum n B N]
    have c1 : (B : Int) + ((N + 1 : Nat) : Int) + 1 = (B : Int) + N + 2 := by push_cast; omega
    rw [c1, rf_succ' ((B : Int) + N + 1) n, rf_succ ((B : Int) + N + 2) n]
    have c2 : (B : Int) + N + 1 + 1 = (B : Int) + N + 2 := by omega
    rw [c2]
    generalize rf ((B : Int) + N + 2) n = s
    push_cast
    -- N (B+N+1) s + s ((n+2)(B+N+1) - (n+1) B) = (N+1) (s (B+N+2+n))
    have poly : (N : Int) * ((B : Int) + N + 1) + (((n : Int) + 2) * ((B : Int) + N + 1) -
        ((n : Int) + 1) * B) = ((N : Int) + 1) * ((B : Int) + N + 2 + n) := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul, Int.mul_sub, Int.sub_mul]
      simp only [Int.mul_comm (n : Int) (B : Int), Int.mul_comm (n : Int) (N : Int),
        Int.mul_comm (N : Int) (B : Int)]
      omega
    have lhs : (N : Int) * (((B : Int) + N + 1) * s) + s * (((n : Int) + 2) * ((B : Int) + N + 1) -
        ((n : Int) + 1) * B) = s * ((N : Int) * ((B : Int) + N + 1) + (((n : Int) + 2) *
        ((B : Int) + N + 1) - ((n : Int) + 1) * B)) := by
      rw [Int.mul_add s]
      congr 1
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [lhs, poly]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-! ## The product formula -/

theorem fact_step (n : Nat) :
    fact (n + 2) * fact (n + 1) = (n + 2) * (n + 1) * (fact (n + 1) * fact n) := by
  show (n + 1 + 1) * fact (n + 1) * ((n + 1) * fact n) = (n + 2) * (n + 1) * (fact (n + 1) * fact n)
  rw [show n + 1 + 1 = n + 2 from rfl]
  ac_rfl

/-- **Product formula.** For `B ≤ A`,
`(n+1)! n! · gt2 (n+2) A B = (A − B + 1) · rf (A+2) n · rf (B+1) n`. -/
theorem gt2_closed : ∀ (n A B : Nat), B ≤ A →
    ((fact (n + 1) * fact n : Nat) : Int) * gt2 (n + 2) A B =
      ((A : Int) - B + 1) * rf ((A : Int) + 2) n * rf ((B : Int) + 1) n
  | 0, A, B, h => by
    rw [gt2_two A B h]
    simp [fact, rf]
  | n + 1, A, B, h => by
    rw [fact_step, Int.natCast_mul, gt2_succ (n + 2) A B h]
    have e1 : ((n + 2 : Nat) : Int) = (n : Int) + 2 := by omega
    have e2 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    have hK : (((n + 2) * (n + 1) : Nat) : Int) = ((n : Int) + 1) * ((n : Int) + 2) := by
      rw [Int.natCast_mul, e1, e2, Int.mul_comm]
    have ih : ∀ i b : Nat, b < B + 1 →
        ((fact (n + 1) * fact n : Nat) : Int) * (gt2 (n + 2) (B + i) b : Int) =
          rf ((B : Int) + i + 2) n * ((((B : Int) + i) - b + 1) * rf ((b : Int) + 1) n) := by
      intro i b hb
      rw [gt2_closed n (B + i) b (by omega)]
      push_cast
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have step1 : ((fact (n + 1) * fact n : Nat) : Int) *
        rsum (fun i => rsum (fun b => (gt2 (n + 2) (B + i) b : Int)) (B + 1)) (A + 1 - B) =
        rsum (fun i => rf ((B : Int) + i + 2) n *
          rsum (fun b => (((B : Int) + i) - b + 1) * rf ((b : Int) + 1) n) (B + 1)) (A + 1 - B) := by
      rw [← rsum_mul]
      apply rsum_congr
      intro i
      rw [← rsum_mul, ← rsum_mul]
      exact LeanSigns.rsum_congr_lt (fun b hb => ih i b hb)
    rw [hK, Int.mul_assoc, step1, ← rsum_mul]
    have per : ∀ i : Nat, ((n : Int) + 1) * ((n : Int) + 2) * (rf ((B : Int) + i + 2) n *
          rsum (fun b => (((B : Int) + i) - b + 1) * rf ((b : Int) + 1) n) (B + 1)) =
        rf ((B : Int) + 1) (n + 1) * (rf ((B : Int) + i + 2) n *
          (((n : Int) + 2) * ((B : Int) + i + 1) - ((n : Int) + 1) * B)) := by
      intro i
      have hi := inner_sum n B ((B : Int) + i)
      have re : ((n : Int) + 1) * ((n : Int) + 2) * (rf ((B : Int) + i + 2) n *
            rsum (fun b => (((B : Int) + i) - b + 1) * rf ((b : Int) + 1) n) (B + 1)) =
          rf ((B : Int) + i + 2) n * (((n : Int) + 1) * ((n : Int) + 2) *
            rsum (fun b => (((B : Int) + i) - b + 1) * rf ((b : Int) + 1) n) (B + 1)) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      rw [re, hi]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [rsum_congr per, rsum_mul, outer_sum n B (A + 1 - B)]
    have c1 : (B : Int) + ((A + 1 - B : Nat) : Int) + 1 = (A : Int) + 2 := by omega
    have c2 : ((A + 1 - B : Nat) : Int) = (A : Int) - B + 1 := by omega
    rw [c1, c2]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

end Day12Sign

#print axioms Day12Sign.gt2_closed
