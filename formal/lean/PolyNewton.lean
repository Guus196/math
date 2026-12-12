import PolyDiff

/-!
# Newton form and an explicit denominator

For every function `g : ℕ → ℤ`, `g t = Σ_{k ≤ t} C(t, k) Δ^k g(0)` (`newton_all`, by Pascal's
rule). If the `(d + 1)`-st difference vanishes, the sum stops at `k = d` (`newton_trunc`).
For the stretch of a boundary with `c ≥ 1` and growth degree `d` this gives

* `stretch_newton`: `f(t) = Σ_{k ≤ d} Δ^k f(0) · C(t, k)` at every natural scale, with
  integer coefficients `Δ^k f(0)`;
* `stretch_factorial_law`: `d! · f` is one integer polynomial with at most `d + 1`
  coefficients at every natural scale, with constant term `d!`. So the common denominator
  can be taken to be `d!`, for instance `((n - 1)(n - 2)/2)!` in rank `n` and `(c - 1)!` when
  `μ` has at most two nonzero parts.

`binom`, `fact` and `falling` are defined here by their recursions; the Lean 4.19 core
library has no binomial coefficients.
-/

namespace EhrhartCells.Poly

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR PolynomialGrowth HiveLRArrays

/-- Binomial coefficients by Pascal's rule. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | t + 1, k + 1 => binom t k + binom t (k + 1)

/-- Factorial. -/
def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

/-- Falling factorial `t (t - 1) ⋯ (t - k + 1)`, in the integers. -/
def falling (t : Nat) : Nat → Int
  | 0 => 1
  | k + 1 => falling t k * ((t : Int) - k)

/-- Finite sums `f 0 + ⋯ + f (m - 1)`. -/
def nsum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => nsum m f + f m

theorem binom_zero_right (t : Nat) : binom t 0 = 1 := by
  cases t <;> rfl

theorem binom_succ_succ (t k : Nat) : binom (t + 1) (k + 1) = binom t k + binom t (k + 1) := by
  simp only [binom]

theorem binom_eq_zero : ∀ (t k : Nat), t < k → binom t k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => by simp only [binom]
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | t + 1, k + 1, h => by
      rw [binom_succ_succ, binom_eq_zero t k (by omega), binom_eq_zero t (k + 1) (by omega)]

theorem binom_one : ∀ t : Nat, binom t 1 = t
  | 0 => by simp only [binom]
  | t + 1 => by
      rw [binom_succ_succ, binom_zero_right, binom_one t]
      omega

theorem nsum_add (f g : Nat → Int) : ∀ m, nsum m (fun k => f k + g k) = nsum m f + nsum m g
  | 0 => by simp [nsum]
  | m + 1 => by
      show nsum m (fun k => f k + g k) + (f m + g m) = nsum m f + f m + (nsum m g + g m)
      rw [nsum_add f g m]
      omega

theorem nsum_shift (f : Nat → Int) : ∀ m, nsum (m + 1) f = f 0 + nsum m (fun k => f (k + 1))
  | 0 => by simp [nsum]
  | m + 1 => by
      show nsum (m + 1) f + f (m + 1) = f 0 + (nsum m (fun k => f (k + 1)) + f (m + 1))
      rw [nsum_shift f m]
      omega

theorem nsum_congr {f g : Nat → Int} : ∀ m, (∀ k, k < m → f k = g k) → nsum m f = nsum m g
  | 0, _ => rfl
  | m + 1, h => by
      show nsum m f + f m = nsum m g + g m
      rw [nsum_congr m (fun k hk => h k (by omega)), h m (by omega)]

theorem nsum_extend {f : Nat → Int} (m : Nat) : ∀ e, (∀ k, m ≤ k → k < m + e → f k = 0) →
    nsum (m + e) f = nsum m f
  | 0, _ => rfl
  | e + 1, h => by
      show nsum (m + e) f + f (m + e) = nsum m f
      rw [nsum_extend m e (fun k h1 h2 => h k h1 (by omega)), h (m + e) (by omega) (by omega)]
      omega

theorem diffIter_add (a : Nat) : ∀ (b : Nat) (g : Nat → Int),
    diffIter (a + b) g = diffIter a (diffIter b g)
  | 0, _ => rfl
  | b + 1, g => diffIter_add a b (diff g)

theorem diffIter_zero_fn : ∀ a : Nat, diffIter a (fun _ => (0 : Int)) = fun _ => 0
  | 0 => rfl
  | a + 1 => by
      have same : diff (fun _ => (0 : Int)) = fun _ => 0 := by
        funext s
        exact Int.sub_self 0
      show diffIter a (diff (fun _ => (0 : Int))) = _
      rw [same]
      exact diffIter_zero_fn a

theorem diffIter_vanish {g : Nat → Int} {d : Nat} (zero : ∀ t, diffIter (d + 1) g t = 0) :
    ∀ k, d + 1 ≤ k → ∀ t, diffIter k g t = 0 := by
  intro k hk t
  have split : k = (k - (d + 1)) + (d + 1) := by omega
  have fn : diffIter (d + 1) g = fun _ => 0 := funext zero
  rw [split, diffIter_add, fn, diffIter_zero_fn]

/-- **Newton's forward-difference formula**, for every `g : ℕ → ℤ` and every `t`. -/
theorem newton_all : ∀ (t : Nat) (g : Nat → Int),
    g t = nsum (t + 1) (fun k => (binom t k : Int) * diffIter k g 0)
  | 0, g => by
      show g 0 = 0 + (binom 0 0 : Int) * g 0
      rw [binom_zero_right]
      simp
  | t + 1, g => by
      have first := newton_all t g
      have second : diff g t =
          nsum (t + 1) (fun k => (binom t k : Int) * diffIter (k + 1) g 0) :=
        newton_all t (diff g)
      have s1 : nsum (t + 1 + 1) (fun k => (binom (t + 1) k : Int) * diffIter k g 0) =
          (binom (t + 1) 0 : Int) * diffIter 0 g 0 +
            nsum (t + 1) (fun k => (binom (t + 1) (k + 1) : Int) * diffIter (k + 1) g 0) :=
        nsum_shift (fun k => (binom (t + 1) k : Int) * diffIter k g 0) (t + 1)
      have s2 : nsum (t + 1 + 1) (fun k => (binom t k : Int) * diffIter k g 0) =
          (binom t 0 : Int) * diffIter 0 g 0 +
            nsum (t + 1) (fun k => (binom t (k + 1) : Int) * diffIter (k + 1) g 0) :=
        nsum_shift (fun k => (binom t k : Int) * diffIter k g 0) (t + 1)
      have s3 : nsum (t + 1 + 1) (fun k => (binom t k : Int) * diffIter k g 0) =
          nsum (t + 1) (fun k => (binom t k : Int) * diffIter k g 0) +
            (binom t (t + 1) : Int) * diffIter (t + 1) g 0 := rfl
      have s4 : nsum (t + 1) (fun k => (binom (t + 1) (k + 1) : Int) * diffIter (k + 1) g 0) =
          nsum (t + 1) (fun k => (binom t k : Int) * diffIter (k + 1) g 0) +
            nsum (t + 1) (fun k => (binom t (k + 1) : Int) * diffIter (k + 1) g 0) := by
        rw [← nsum_add]
        apply nsum_congr
        intro k _
        rw [binom_succ_succ, Int.natCast_add, Int.add_mul]
      have z1 : (binom (t + 1) 0 : Int) * diffIter 0 g 0 = g 0 := by
        rw [binom_zero_right]
        show ((1 : Nat) : Int) * g 0 = g 0
        simp
      have z2 : (binom t 0 : Int) * diffIter 0 g 0 = g 0 := by
        rw [binom_zero_right]
        show ((1 : Nat) : Int) * g 0 = g 0
        simp
      have z3 : (binom t (t + 1) : Int) * diffIter (t + 1) g 0 = 0 := by
        rw [binom_eq_zero t (t + 1) (by omega)]
        simp
      have step : g (t + 1) = g t + diff g t := by
        show g (t + 1) = g t + (g (t + 1) - g t)
        omega
      rw [z1, s4, ← second] at s1
      rw [z2] at s2
      rw [z3] at s3
      omega

/-- If the `(d + 1)`-st difference vanishes, Newton's sum stops at `k = d`. -/
theorem newton_trunc {g : Nat → Int} {d : Nat} (zero : ∀ t, diffIter (d + 1) g t = 0)
    (t : Nat) : g t = nsum (d + 1) (fun k => (binom t k : Int) * diffIter k g 0) := by
  rw [newton_all t g]
  by_cases le : t ≤ d
  · have e := nsum_extend (f := fun k => (binom t k : Int) * diffIter k g 0) (t + 1) (d - t)
      (fun k h1 _ => by
        show (binom t k : Int) * diffIter k g 0 = 0
        rw [binom_eq_zero t k (by omega)]
        simp)
    have dd : t + 1 + (d - t) = d + 1 := by omega
    rw [dd] at e
    exact e.symm
  · have e := nsum_extend (f := fun k => (binom t k : Int) * diffIter k g 0) (d + 1) (t - d)
      (fun k h1 _ => by
        show (binom t k : Int) * diffIter k g 0 = 0
        rw [diffIter_vanish zero k h1 0]
        simp)
    have dd : d + 1 + (t - d) = t + 1 := by omega
    rw [dd] at e
    exact e

/-- **Newton form of the stretch.** For `c ≥ 1` and growth degree `d`, at every natural scale,
    `f(t) = Σ_{k ≤ d} Δ^k f(0) · C(t, k)`. -/
theorem stretch_newton {n d : Nat} (b : PartitionBoundary n)
    (positive : 0 < signedMultiplicity b)
    (growth : LeanCycles.GrowthDegree (signedStretch b) d) (t : Nat) :
    (signedStretch b t : Int) = nsum (d + 1) (fun k =>
      (binom t k : Int) * diffIter k (fun s => (signedStretch b s : Int)) 0) :=
  newton_trunc (stretch_difference_zero b positive growth) t

/-! ## The denominator `d!` -/

/-- Absorption: `(k + 1) C(t, k + 1) = (t - k) C(t, k)`. -/
theorem binom_absorb : ∀ (t k : Nat),
    ((k : Int) + 1) * (binom t (k + 1) : Int) = ((t : Int) - k) * (binom t k : Int)
  | 0, 0 => by simp [binom]
  | 0, k + 1 => by simp [binom]
  | t + 1, 0 => by
      rw [binom_one, binom_zero_right]
      simp
  | t + 1, k + 1 => by
      have i1 := binom_absorb t (k + 1)
      have i2 := binom_absorb t k
      rw [binom_succ_succ, binom_succ_succ (t := t) (k := k)]
      simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.mul_add, Int.sub_mul,
        Int.mul_sub, Int.one_mul, Int.mul_one] at i1 i2 ⊢
      omega

theorem fact_mul_binom (t : Nat) : ∀ k : Nat, (fact k : Int) * (binom t k : Int) = falling t k
  | 0 => by
      rw [binom_zero_right]
      simp [fact, falling]
  | k + 1 => by
      have ih := fact_mul_binom t k
      have ab := binom_absorb t k
      show (((k + 1) * fact k : Nat) : Int) * (binom t (k + 1) : Int) =
        falling t k * ((t : Int) - k)
      rw [← ih, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      calc ((k : Int) + 1) * (fact k : Int) * (binom t (k + 1) : Int)
          = (fact k : Int) * (((k : Int) + 1) * (binom t (k + 1) : Int)) := by
            rw [Int.mul_comm ((k : Int) + 1) (fact k : Int), Int.mul_assoc]
        _ = (fact k : Int) * (((t : Int) - k) * (binom t k : Int)) := by rw [ab]
        _ = (fact k : Int) * (binom t k : Int) * ((t : Int) - k) := by
            rw [Int.mul_comm ((t : Int) - k) (binom t k : Int), Int.mul_assoc]

theorem polyLe_falling : ∀ k : Nat, PolyLe (fun t => falling t k) (k + 1)
  | 0 => polyLe_congr (fun t => by simp [falling]) (polyLe_const 1)
  | k + 1 => by
      have a := polyLe_mulX (polyLe_falling k)
      have b := polyLe_mono (polyLe_scale (-(k : Int)) (polyLe_falling k)) (Nat.le_succ (k + 1))
      refine polyLe_congr (fun t => ?_) (polyLe_add a b)
      show (t : Int) * falling t k + -(k : Int) * falling t k = falling t k * ((t : Int) - k)
      rw [Int.mul_sub, Int.neg_mul, Int.mul_comm (t : Int) (falling t k),
        Int.mul_comm (k : Int) (falling t k)]
      omega

theorem fact_dvd {k : Nat} : ∀ d, k ≤ d → ∃ m : Nat, fact d = fact k * m
  | 0, h => ⟨1, by rw [show k = 0 by omega]; rfl⟩
  | d + 1, h => by
      by_cases eq : k = d + 1
      · exact ⟨1, by rw [eq, Nat.mul_one]⟩
      · obtain ⟨m, hm⟩ := fact_dvd (k := k) d (by omega)
        refine ⟨(d + 1) * m, ?_⟩
        show (d + 1) * fact d = fact k * ((d + 1) * m)
        rw [hm, Nat.mul_left_comm]

theorem polyLe_zero_fn (L : Nat) : PolyLe (fun _ => 0) L :=
  ⟨[], by simp, fun t => by simp [evaluate]⟩

theorem polyLe_nsum {F : Nat → Nat → Int} {L : Nat} :
    ∀ m, (∀ k, k < m → PolyLe (F k) L) → PolyLe (fun t => nsum m (fun k => F k t)) L
  | 0, _ => polyLe_congr (fun t => rfl) (polyLe_zero_fn L)
  | m + 1, h => by
      have rest := polyLe_nsum m (fun k hk => h k (by omega))
      exact polyLe_add rest (h m (by omega))

/-- **Explicit denominator.** For `c ≥ 1` and growth degree `d`, `d! · f` is one integer
    polynomial with at most `d + 1` coefficients at every natural scale, constant term `d!`. -/
theorem stretch_factorial_law {n d : Nat} (b : PartitionBoundary n)
    (positive : 0 < signedMultiplicity b)
    (growth : LeanCycles.GrowthDegree (signedStretch b) d) :
    ∃ coefficients : List Int, coefficients.length ≤ d + 1 ∧
      (∀ t : Nat, evaluate coefficients t = (fact d : Int) * (signedStretch b t : Int)) ∧
        evaluate coefficients 0 = fact d := by
  let a : Nat → Int := fun k => diffIter k (fun s => (signedStretch b s : Int)) 0
  have terms : ∀ k, k < d + 1 →
      PolyLe (fun t => a k * ((fact d : Int) * (binom t k : Int))) (d + 1) := by
    intro k hk
    obtain ⟨m, hm⟩ := fact_dvd (k := k) d (by omega)
    have p := polyLe_mono (polyLe_scale (a k * (m : Int)) (polyLe_falling k)) (by omega : k + 1 ≤ d + 1)
    refine polyLe_congr (fun t => ?_) p
    show a k * (m : Int) * falling t k = a k * ((fact d : Int) * (binom t k : Int))
    rw [← fact_mul_binom, hm, Int.natCast_mul]
    rw [Int.mul_comm (fact k : Int) (m : Int), Int.mul_assoc, Int.mul_assoc]
  obtain ⟨cs, len, eq⟩ := polyLe_nsum (F := fun k t => a k * ((fact d : Int) * (binom t k : Int)))
    (d + 1) terms
  have value : ∀ t : Nat, evaluate cs t = (fact d : Int) * (signedStretch b t : Int) := by
    intro t
    rw [← eq t, stretch_newton b positive growth t]
    show nsum (d + 1) (fun k => a k * ((fact d : Int) * (binom t k : Int))) =
      (fact d : Int) * nsum (d + 1) (fun k => (binom t k : Int) * a k)
    have scale : ∀ m, nsum m (fun k => a k * ((fact d : Int) * (binom t k : Int))) =
        (fact d : Int) * nsum m (fun k => (binom t k : Int) * a k) := by
      intro m
      induction m with
      | zero => simp [nsum]
      | succ m ih =>
          show nsum m (fun k => a k * ((fact d : Int) * (binom t k : Int))) +
              a m * ((fact d : Int) * (binom t m : Int)) =
            (fact d : Int) * (nsum m (fun k => (binom t k : Int) * a k) + (binom t m : Int) * a m)
          rw [ih, Int.mul_add, Int.mul_comm (a m), Int.mul_assoc]
    exact scale (d + 1)
  refine ⟨cs, len, value, ?_⟩
  have zero := value 0
  rw [signed_lr_stretch_zero (boundaryHeight_rim b)] at zero
  simpa using zero

/-- The rank form: `((n - 1)(n - 2)/2)!` is a common denominator in rank `n`. -/
theorem signed_lr_factorial_law {n : Nat} (b : PartitionBoundary n)
    (positive : 0 < signedMultiplicity b) :
    ∃ coefficients : List Int, coefficients.length ≤ tri (n - 1) + 1 ∧
      (∀ t : Nat, evaluate coefficients t = (fact (tri (n - 1)) : Int) * (signedStretch b t : Int)) ∧
        evaluate coefficients 0 = fact (tri (n - 1)) :=
  stretch_factorial_law b positive (lr_growth_degree_le b)

/-- The two-part content form: `(c - 1)!` is a common denominator, in every rank. -/
theorem two_letter_factorial_law {n : Nat} (b : PartitionBoundary n)
    (mu : ∀ i, 2 ≤ i → SchurBridge.partD b.mu i = 0) (positive : 0 < signedMultiplicity b) :
    ∃ coefficients : List Int, coefficients.length ≤ signedMultiplicity b ∧
      (∀ t : Nat, evaluate coefficients t =
        (fact (signedMultiplicity b - 1) : Int) * (signedStretch b t : Int)) ∧
        evaluate coefficients 0 = fact (signedMultiplicity b - 1) := by
  obtain ⟨cs, len, law, zero⟩ :=
    stretch_factorial_law b positive (two_letter_growth_degree b mu positive)
  exact ⟨cs, by omega, law, zero⟩

end EhrhartCells.Poly

#print axioms EhrhartCells.Poly.newton_all
#print axioms EhrhartCells.Poly.newton_trunc
#print axioms EhrhartCells.Poly.stretch_newton
#print axioms EhrhartCells.Poly.binom_absorb
#print axioms EhrhartCells.Poly.fact_mul_binom
#print axioms EhrhartCells.Poly.stretch_factorial_law
#print axioms EhrhartCells.Poly.signed_lr_factorial_law
#print axioms EhrhartCells.Poly.two_letter_factorial_law
