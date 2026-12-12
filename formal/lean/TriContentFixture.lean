import TriContentLaw

/-!
# Day 12 · the three-part family is nonempty in every rank and every odd degree

For every `k` the boundary of rank `k + 3` with
`λ = (2k+4, 2k+2, …, 2, 0)`, `ν = (2k+6, 2k+4, …, 4, 2)`, `μ = (2k+3, 2, 1, 0, …, 0)`
satisfies `WideTriContent 2 1` with `k + 3` nonempty rows (all of width `2`). Hence
`(k+1)! k! · c^{tν}_{tλ,tμ}` has natural-number monomial coefficients, length `2k + 2`,
top coefficient `2^k ≥ 1`: degree exactly `2k + 1`. For `k ≥ 1`, `λ`, `μ` and `ν` all have
at least three nonzero parts.
-/

namespace Day12Sign

open GeneralLR TwoLetter TwoLetterStretch
open HiveFlowTransport (Partition PartitionBoundary)
open SchurBridge (partD partD_of_lt partD_of_ge lamL nuL)
open LeanSigns (evalNat fact cntNE nonemptyRows inn_base out_base size_eq_rsum)

def lamT (k : Nat) : Partition (k + 3) where
  part i := 2 * (k + 2 - i.val)
  decreasing _ _ h := Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left h (k + 2))

def nuT (k : Nat) : Partition (k + 3) where
  part i := 2 * (k + 3 - i.val)
  decreasing _ _ h := Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left h (k + 3))

def muValT (k : Nat) : Nat → Nat
  | 0 => 2 * k + 3
  | 1 => 2
  | 2 => 1
  | _ + 3 => 0

theorem muValT_anti (k : Nat) : ∀ {a b : Nat}, a ≤ b → muValT k b ≤ muValT k a
  | 0, 0, _ => Nat.le_refl _
  | 0, 1, _ => by show 2 ≤ 2 * k + 3; omega
  | 0, 2, _ => by show 1 ≤ 2 * k + 3; omega
  | 0, _ + 3, _ => Nat.zero_le _
  | 1, 0, h => absurd h (by omega)
  | 1, 1, _ => Nat.le_refl _
  | 1, 2, _ => by show 1 ≤ 2; omega
  | 1, _ + 3, _ => Nat.zero_le _
  | 2, 0, h => absurd h (by omega)
  | 2, 1, h => absurd h (by omega)
  | 2, 2, _ => Nat.le_refl _
  | 2, _ + 3, _ => Nat.zero_le _
  | _ + 3, 0, h => absurd h (by omega)
  | _ + 3, 1, h => absurd h (by omega)
  | _ + 3, 2, h => absurd h (by omega)
  | _ + 3, _ + 3, _ => Nat.le_refl _

def muT (k : Nat) : Partition (k + 3) where
  part i := muValT k i.val
  decreasing _ _ h := muValT_anti k h

theorem partD_lamT (k i : Nat) (h : i < k + 3) : partD (lamT k) i = 2 * (k + 2 - i) := by
  rw [partD_of_lt _ h]
  rfl

theorem partD_nuT (k i : Nat) (h : i < k + 3) : partD (nuT k) i = 2 * (k + 3 - i) := by
  rw [partD_of_lt _ h]
  rfl

theorem partD_muT_rest (k i : Nat) (hi : 3 ≤ i) : partD (muT k) i = 0 := by
  by_cases h : i < k + 3
  · rw [partD_of_lt _ h]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
    rfl
  · exact partD_of_ge _ h

theorem partD_muT_zero (k : Nat) : partD (muT k) 0 = 2 * k + 3 := by
  rw [partD_of_lt (i := 0) _ (by omega)]
  rfl

theorem partD_muT_one (k : Nat) : partD (muT k) 1 = 2 := by
  rw [partD_of_lt (i := 1) _ (by omega)]
  rfl

theorem partD_muT_two (k : Nat) : partD (muT k) 2 = 1 := by
  rw [partD_of_lt (i := 2) _ (by omega)]
  rfl

theorem triFix_balance (k : Nat) : (nuT k).size = (lamT k).size + (muT k).size := by
  rw [size_eq_rsum, size_eq_rsum, size_eq_rsum]
  have step : ∀ m, m ≤ k + 3 → rsum (fun i => (partD (nuT k) i : Int)) m =
      rsum (fun i => (partD (lamT k) i : Int)) m + 2 * (m : Int) := by
    intro m
    induction m with
    | zero =>
      intro _
      show (0 : Int) = 0 + 2 * ((0 : Nat) : Int)
      omega
    | succ m ih =>
      intro hm
      show rsum (fun i => (partD (nuT k) i : Int)) m + (partD (nuT k) m : Int) =
        rsum (fun i => (partD (lamT k) i : Int)) m + (partD (lamT k) m : Int) +
          2 * ((m + 1 : Nat) : Int)
      rw [ih (by omega), partD_nuT k m (by omega), partD_lamT k m (by omega)]
      omega
  have mu3 := rsum_head_three (f := fun i => (partD (muT k) i : Int))
    (fun i hi => by
      show (partD (muT k) i : Int) = 0
      rw [partD_muT_rest k i hi]
      rfl) k
  have e0 := partD_muT_zero k
  have e1 := partD_muT_one k
  have e2 := partD_muT_two k
  have s := step (k + 3) (Nat.le_refl _)
  simp only at mu3
  rw [e0, e1, e2] at mu3
  omega

/-- The fixture of rank `k + 3`. -/
def triFix (k : Nat) : PartitionBoundary (k + 3) where
  lambda := lamT k
  mu := muT k
  nu := nuT k
  balance := triFix_balance k

theorem triFix_wide (k : Nat) : WideTriContent 2 1 (triFix k) where
  strip i := by
    show partD (nuT k) (i + 1) ≤ partD (lamT k) i
    by_cases h : i + 1 < k + 3
    · rw [partD_nuT k (i + 1) h, partD_lamT k i (by omega)]
      omega
    · have e := partD_of_ge (nuT k) h
      omega
  contained i := by
    show partD (lamT k) i ≤ partD (nuT k) i
    by_cases h : i < k + 3
    · rw [partD_nuT k i h, partD_lamT k i h]
      omega
    · have e1 := partD_of_ge (lamT k) h
      have e2 := partD_of_ge (nuT k) h
      omega
  wide i hi := by
    change partD (lamT k) i < partD (nuT k) i at hi
    show partD (lamT k) i + 2 ≤ partD (nuT k) i
    by_cases h : i < k + 3
    · rw [partD_nuT k i h, partD_lamT k i h] at hi ⊢
      omega
    · have e1 := partD_of_ge (lamT k) h
      have e2 := partD_of_ge (nuT k) h
      omega
  mu_one := partD_muT_one k
  mu_two := partD_muT_two k
  mu_rest i hi := partD_muT_rest k i hi

theorem cntNE_succ_of_lt (S : Skew) (m : Nat) (h : S.inn m < S.out m) :
    cntNE S (m + 1) = cntNE S m + 1 := by
  show cntNE S m + (if S.inn m < S.out m then 1 else 0) = cntNE S m + 1
  rw [if_pos h]

theorem triFix_rows (k : Nat) : nonemptyRows (triFix k) = k + 3 := by
  have step : ∀ m, m ≤ k + 3 → cntNE (base (lamL (triFix k)) (nuL (triFix k))) m = m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hlt : (base (lamL (triFix k)) (nuL (triFix k))).inn m <
          (base (lamL (triFix k)) (nuL (triFix k))).out m := by
        rw [inn_base, out_base]
        show partD (lamT k) m < partD (nuT k) m
        rw [partD_lamT k m (by omega), partD_nuT k m (by omega)]
        omega
      rw [cntNE_succ_of_lt _ m hlt, ih (by omega)]
  exact step (k + 3) (Nat.le_refl _)

/-- **Every odd degree, with three-part `λ`, `μ`, `ν`.** For each `k` there is a boundary
of rank `k + 3` in the family, with `λ_2 = 2k`, `μ_2 = 1`, `c ≥ 1`, whose stretching
function times `(k+1)! k!` has natural-number monomial coefficients, `2k + 2` of them,
with top coefficient `2^k`. -/
theorem every_odd_degree (k : Nat) :
    ∃ b : PartitionBoundary (k + 3),
      WideTriContent 2 1 b ∧ nonemptyRows b = k + 3 ∧
      partD b.lambda 2 = 2 * k ∧ partD b.mu 2 = 1 ∧ partD b.nu 2 = 2 * k + 2 ∧
      1 ≤ signedMultiplicity b ∧
      ∃ cs : List Nat, cs.length = 2 * k + 2 ∧ cs.getD (2 * k + 1) 0 = 2 ^ k ∧
        ∀ t : Nat, fact (k + 1) * fact k * EhrhartCells.signedStretch b t = evalNat cs t := by
  obtain ⟨c1, _, len, top, cert⟩ :=
    tri_content_positivity (triFix k) (triFix_wide k) (triFix_rows k)
  refine ⟨triFix k, triFix_wide k, triFix_rows k, ?_, partD_muT_two k, ?_, c1, triCoeffs 2 1 k,
    len, ?_, cert⟩
  · show partD (lamT k) 2 = 2 * k
    have e := partD_lamT k 2 (by omega)
    omega
  · show partD (nuT k) 2 = 2 * k + 2
    have e := partD_nuT k 2 (by omega)
    omega
  · rw [top, Nat.one_pow, Nat.one_mul]
    exact Nat.mul_one _

/-- A cubic instance in rank four: `λ = (6,4,2,0)`, `μ = (5,2,1,0)`, `ν = (8,6,4,2)`;
`2 · c^{tν}_{tλ,tμ} = 2 + 6t + 6t² + 2t³`, that is `c^{tν}_{tλ,tμ} = (t + 1)³`. -/
theorem cubic_instance (t : Nat) :
    2 * EhrhartCells.signedStretch (triFix 1) t = 2 + t * (6 + t * (6 + t * 2)) := by
  have h := (tri_content_positivity (triFix 1) (triFix_wide 1) (triFix_rows 1)).2.2.2.2 t
  have hc : triCoeffs 2 1 1 = [2, 6, 6, 2] := rfl
  rw [hc] at h
  simp only [evalNat] at h
  have hf : fact (1 + 1) * fact 1 = 2 := rfl
  rw [hf] at h
  rw [h]
  simp only [Nat.mul_zero, Nat.add_zero]

end Day12Sign

#print axioms Day12Sign.triFix_balance
#print axioms Day12Sign.triFix_wide
#print axioms Day12Sign.triFix_rows
#print axioms Day12Sign.every_odd_degree
#print axioms Day12Sign.cubic_instance
