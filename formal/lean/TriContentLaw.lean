import TriContentBridge

/-!
# Day 12 · stretching law and monomial positivity for three-part content on wide strips

Boundary-level statement. `WideTriContent m₁ m₂ b`: in any rank, `ν/λ` is a horizontal
strip (`ν_{i+1} ≤ λ_i`), every nonempty row of `ν/λ` has width at least `m₁`, and
`μ = (μ₀, m₁, m₂, 0, …)` (so `m₂ ≤ m₁ ≤ μ₀` because `μ` is a partition). Empty rows may
occur anywhere.

* `tri_content_stretch`: `c^{tν}_{tλ,tμ} = gt2 (r − 1) (t m₁) (t m₂)` for every `t`, where
  `r` is the number of nonempty rows of `ν/λ`.
* `tri_content_positivity`: if `r = k + 3`, then
  `(k+1)! k! · c^{tν}_{tλ,tμ} = evalNat (triCoeffs m₁ m₂ k) t`, a polynomial with
  natural-number monomial coefficients, namely the expansion of
  `((m₁ − m₂) t + 1) · Π_{j<k} (m₁ t + 2 + j) · Π_{j<k} (m₂ t + 1 + j)`;
  its coefficient list has length `2k + 2` and top coefficient `m₂^k m₁^k (m₁ − m₂)`
  (degree exactly `2k + 1` when `m₁ > m₂ > 0`); and `c^ν_{λμ} ≥ 1`.
-/

namespace Day12Sign

open GeneralLR TwoLetter TwoLetterStretch
open HiveEhrhart (HasCount count_unique)
open HiveFlowTransport (Partition PartitionBoundary)
open SchurBridge (partD Represents lamL nuL getD_ofFn partD_of_lt partD_of_ge)
open LeanSigns (evalNat addList evalNat_addList evalNat_map_mul length_addList getD_addList
  getD_map_mul getD_of_length_le fact cntNE freeRow nfree nfree_freeRow nonemptyRows
  inn_base out_base partD_anti size_eq_rsum signed_at_one)

/-! ## Natural-number coefficient lists for products of affine factors -/

/-- Multiplication by `c t + j`, coefficientwise; never subtracts. -/
def mulAff (c j : Nat) (q : List Nat) : List Nat :=
  addList (0 :: q.map (c * ·)) (q.map (j * ·))

theorem evalNat_mulAff (t c j : Nat) (q : List Nat) :
    evalNat (mulAff c j q) t = (t * c + j) * evalNat q t := by
  simp only [mulAff, evalNat_addList, evalNat, evalNat_map_mul, Nat.add_mul, Nat.zero_add]
  rw [Nat.mul_assoc]

theorem length_mulAff (c j : Nat) (q : List Nat) : (mulAff c j q).length = q.length + 1 := by
  rw [mulAff, length_addList _ _ (by simp only [List.length_map, List.length_cons]; omega)]
  simp only [List.length_cons, List.length_map]

theorem getD_mulAff_top (c j : Nat) (q : List Nat) (L : Nat) (hq : q.length = L + 1) :
    (mulAff c j q).getD (L + 1) 0 = c * q.getD L 0 := by
  rw [mulAff, getD_addList, List.getD_cons_succ, getD_map_mul, getD_map_mul,
    getD_of_length_le (show q.length ≤ L + 1 by omega), Nat.mul_zero, Nat.add_zero]

/-- `riseN x k = x (x + 1) ⋯ (x + k − 1)`. -/
def riseN (x : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => riseN x k * (x + k)

theorem riseN_cast (x : Nat) : ∀ k, ((riseN x k : Nat) : Int) = rf (x : Int) k
  | 0 => rfl
  | k + 1 => by
    show ((riseN x k * (x + k) : Nat) : Int) = rf (x : Int) (k + 1)
    rw [rf_succ, Int.natCast_mul, riseN_cast x k, Int.natCast_add]

theorem riseN_pos {x : Nat} (hx : 1 ≤ x) : ∀ k, 1 ≤ riseN x k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    show 1 ≤ riseN x k * (x + k)
    exact Nat.mul_pos (riseN_pos hx k) (by omega)

/-- Multiply `q` by `Π_{j<k} (c t + s + j)`. -/
def affOn (c s : Nat) : Nat → List Nat → List Nat
  | 0, q => q
  | k + 1, q => mulAff c (s + k) (affOn c s k q)

theorem evalNat_affOn (t c s : Nat) (q : List Nat) : ∀ k,
    evalNat (affOn c s k q) t = riseN (t * c + s) k * evalNat q t
  | 0 => by
    show evalNat q t = 1 * evalNat q t
    rw [Nat.one_mul]
  | k + 1 => by
    show evalNat (mulAff c (s + k) (affOn c s k q)) t = riseN (t * c + s) k * (t * c + s + k) * evalNat q t
    rw [evalNat_mulAff, evalNat_affOn t c s q k, Nat.add_assoc (t * c) s k]
    rw [Nat.mul_left_comm, Nat.mul_assoc]

theorem length_affOn (c s : Nat) (q : List Nat) : ∀ k, (affOn c s k q).length = q.length + k
  | 0 => rfl
  | k + 1 => by
    show (mulAff c (s + k) (affOn c s k q)).length = q.length + (k + 1)
    rw [length_mulAff, length_affOn c s q k, Nat.add_assoc]

theorem getD_affOn_top (c s : Nat) (q : List Nat) (L : Nat) (hq : q.length = L + 1) : ∀ k,
    (affOn c s k q).getD (L + k) 0 = c ^ k * q.getD L 0
  | 0 => by
    show q.getD L 0 = c ^ 0 * q.getD L 0
    rw [Nat.pow_zero, Nat.one_mul]
  | k + 1 => by
    show (mulAff c (s + k) (affOn c s k q)).getD (L + k + 1) 0 = c ^ (k + 1) * q.getD L 0
    rw [getD_mulAff_top c (s + k) (affOn c s k q) (L + k)
      (by rw [length_affOn, hq, Nat.add_right_comm]), getD_affOn_top c s q L hq k,
      Nat.pow_succ, Nat.mul_comm (c ^ k) c, Nat.mul_assoc]

/-- The certificate: the expansion of
`((m₁ − m₂) t + 1) · Π_{j<k} (m₁ t + 2 + j) · Π_{j<k} (m₂ t + 1 + j)`. -/
def triCoeffs (m1 m2 k : Nat) : List Nat :=
  affOn m2 1 k (affOn m1 2 k (mulAff (m1 - m2) 1 [1]))

theorem evalNat_triCoeffs (m1 m2 k t : Nat) :
    evalNat (triCoeffs m1 m2 k) t =
      riseN (t * m2 + 1) k * (riseN (t * m1 + 2) k * (t * (m1 - m2) + 1)) := by
  rw [triCoeffs, evalNat_affOn, evalNat_affOn, evalNat_mulAff]
  simp only [evalNat, Nat.mul_zero, Nat.add_zero, Nat.mul_one]

theorem length_triCoeffs (m1 m2 k : Nat) : (triCoeffs m1 m2 k).length = 2 * k + 2 := by
  rw [triCoeffs, length_affOn, length_affOn, length_mulAff]
  simp only [List.length_cons, List.length_nil]
  omega

theorem top_triCoeffs (m1 m2 k : Nat) :
    (triCoeffs m1 m2 k).getD (2 * k + 1) 0 = m2 ^ k * (m1 ^ k * (m1 - m2)) := by
  have h0 : (mulAff (m1 - m2) 1 [1]).getD (0 + 1) 0 = (m1 - m2) * [1].getD 0 0 :=
    getD_mulAff_top (m1 - m2) 1 [1] 0 rfl
  have l0 : (mulAff (m1 - m2) 1 [1]).length = 1 + 1 := by rw [length_mulAff]; rfl
  have h1 := getD_affOn_top m1 2 (mulAff (m1 - m2) 1 [1]) 1 l0 k
  have l1 : (affOn m1 2 k (mulAff (m1 - m2) 1 [1])).length = (1 + k) + 1 := by
    rw [length_affOn, l0]
    omega
  have h2 := getD_affOn_top m2 1 (affOn m1 2 k (mulAff (m1 - m2) 1 [1])) (1 + k) l1 k
  rw [triCoeffs, show 2 * k + 1 = 1 + k + k by omega, h2, h1]
  rw [show (1 : Nat) = 0 + 1 from rfl, h0]
  simp only [List.getD_cons_zero, Nat.mul_one]

/-- The arithmetic core: the closed form of `gt2` read as a product of affine factors. -/
theorem cert_core (k A B D : Nat) (hD : D + B = A) :
    fact (k + 1) * fact k * gt2 (k + 2) A B = riseN (B + 1) k * (riseN (A + 2) k * (D + 1)) := by
  have cl := gt2_closed k A B (by omega)
  have cA : ((A + 2 : Nat) : Int) = (A : Int) + 2 := by omega
  have cB : ((B + 1 : Nat) : Int) = (B : Int) + 1 := by omega
  have cD : ((D + 1 : Nat) : Int) = (A : Int) - B + 1 := by omega
  have key : ((fact (k + 1) * fact k * gt2 (k + 2) A B : Nat) : Int) =
      ((riseN (B + 1) k * (riseN (A + 2) k * (D + 1)) : Nat) : Int) := by
    rw [Int.natCast_mul, cl, Int.natCast_mul, Int.natCast_mul, riseN_cast, riseN_cast, cA, cB, cD]
    rw [Int.mul_comm _ (rf ((B : Int) + 1) k), Int.mul_comm ((A : Int) - B + 1)]
  exact Int.ofNat.inj key

/-! ## Boundary-level hypotheses -/

/-- Any horizontal strip `ν/λ ⊇ ∅` in any rank whose nonempty rows all have width at
least `m1`, with content `μ = (μ_0, m1, m2, 0, …)`. -/
structure WideTriContent {n : Nat} (m1 m2 : Nat) (b : PartitionBoundary n) : Prop where
  strip : ∀ i, partD b.nu (i + 1) ≤ partD b.lambda i
  contained : ∀ i, partD b.lambda i ≤ partD b.nu i
  wide : ∀ i, partD b.lambda i < partD b.nu i → partD b.lambda i + m1 ≤ partD b.nu i
  mu_one : partD b.mu 1 = m1
  mu_two : partD b.mu 2 = m2
  mu_rest : ∀ i, 3 ≤ i → partD b.mu i = 0

theorem rsum_head_three {f : Nat → Int} (hf : ∀ i, 3 ≤ i → f i = 0) :
    ∀ m, rsum f (m + 3) = f 0 + f 1 + f 2
  | 0 => by
    show 0 + f 0 + f 1 + f 2 = f 0 + f 1 + f 2
    omega
  | m + 1 => by
    have ih := rsum_head_three hf m
    have z := hf (m + 3) (by omega)
    show rsum f (m + 3) + f (m + 3) = f 0 + f 1 + f 2
    omega

theorem rsum_low_three {f : Nat → Int} (hf : ∀ i, 3 ≤ i → f i = 0) :
    ∀ {n : Nat}, (∀ i, n ≤ i → f i = 0) → rsum f n = f 0 + f 1 + f 2
  | 0, hn => by
    have z0 := hn 0 (by omega)
    have z1 := hn 1 (by omega)
    have z2 := hn 2 (by omega)
    show (0 : Int) = f 0 + f 1 + f 2
    omega
  | 1, hn => by
    have z1 := hn 1 (by omega)
    have z2 := hn 2 (by omega)
    show 0 + f 0 = f 0 + f 1 + f 2
    omega
  | 2, hn => by
    have z2 := hn 2 (by omega)
    show 0 + f 0 + f 1 = f 0 + f 1 + f 2
    omega
  | m + 3, _ => rsum_head_three hf m

theorem WideTriContent.le {n m1 m2 : Nat} {b : PartitionBoundary n}
    (h : WideTriContent m1 m2 b) : m2 ≤ m1 := by
  have := partD_anti b.mu 1
  rw [h.mu_one, h.mu_two] at this
  exact this

theorem stripTW_of {n m1 m2 : Nat} {b : PartitionBoundary n} (h : WideTriContent m1 m2 b) :
    StripTW (lamL b) (nuL b) (partD b.mu 0) m1 m2 := by
  have len : (nuL b).length = n := List.length_ofFn
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    rw [inn_base, inn_base]
    exact partD_anti _ i
  · intro i
    rw [out_base, out_base]
    exact partD_anti _ i
  · intro i
    rw [inn_base, out_base]
    exact h.contained i
  · intro i
    rw [out_base, inn_base]
    exact h.strip i
  · intro i hi
    rw [inn_base, out_base] at hi ⊢
    exact h.wide i hi
  · rw [len]
    have wd_eq : ∀ i, wd (base (lamL b) (nuL b)) i =
        (partD b.nu i : Int) - (partD b.lambda i : Int) := by
      intro i
      unfold wd Skew.width
      rw [out_base, inn_base]
      have := h.contained i
      omega
    rw [rsum_congr wd_eq, rsum_sub]
    have bal := b.balance
    rw [size_eq_rsum, size_eq_rsum, size_eq_rsum] at bal
    have mu3 := @rsum_low_three (fun i => (partD b.mu i : Int))
      (fun i hi => by simp [h.mu_rest i hi]) n
      (fun i hi => by simp [partD_of_ge b.mu (show ¬ i < n by omega)])
    simp only [h.mu_one, h.mu_two] at mu3
    omega

theorem represents_triContent {n m1 m2 : Nat} {b : PartitionBoundary n}
    (h : WideTriContent m1 m2 b) : Represents b (lamL b) [partD b.mu 0, m1, m2] (nuL b) where
  rows := List.length_ofFn
  lam_eq := getD_ofFn b.lambda
  nu_eq := getD_ofFn b.nu
  mu_eq := fun i => by
    match i with
    | 0 => rfl
    | 1 => exact h.mu_one.symm
    | 2 => exact h.mu_two.symm
    | i + 3 => exact (h.mu_rest (i + 3) (by omega)).symm

theorem contained_triContent {n m1 m2 : Nat} {b : PartitionBoundary n}
    (h : WideTriContent m1 m2 b) : HiveLRCells.Contained b := fun r => by
  have key := h.contained r.val
  rw [partD_of_lt _ r.isLt, partD_of_lt _ r.isLt] at key
  exact key

/-! ## The law and the certificate -/

/-- **Stretching law for three-part content on any wide horizontal strip.** -/
theorem tri_content_stretch {n m1 m2 : Nat} (b : PartitionBoundary n)
    (h : WideTriContent m1 m2 b) (t : Nat) :
    EhrhartCells.signedStretch b t = gt2 (nonemptyRows b - 1) (t * m1) (t * m2) := by
  have hc := tri_tableau_count (stripTW_of h) t
  rw [nfree_freeRow, show (nuL b).length = n from List.length_ofFn] at hc
  exact count_unique
    (SchurBridge.stretched_count (represents_triContent h) (contained_triContent h) t) hc

/-- **All-degree monomial positivity for three-part content on wide horizontal strips.**
If `ν/λ` has `k + 3` nonempty rows, then `c = c^ν_{λμ} ≥ 1`, and
`(k+1)! k! · c^{tν}_{tλ,tμ} = Σ_i cs_i t^i` with natural-number coefficients
`cs = triCoeffs m1 m2 k` of length `2k + 2` and top coefficient `m2^k m1^k (m1 − m2)`. -/
theorem tri_content_positivity {n k m1 m2 : Nat} (b : PartitionBoundary n)
    (h : WideTriContent m1 m2 b) (hp : nonemptyRows b = k + 3) :
    1 ≤ signedMultiplicity b ∧
      (∀ t, EhrhartCells.signedStretch b t = gt2 (k + 2) (t * m1) (t * m2)) ∧
      (triCoeffs m1 m2 k).length = 2 * k + 2 ∧
      (triCoeffs m1 m2 k).getD (2 * k + 1) 0 = m2 ^ k * (m1 ^ k * (m1 - m2)) ∧
      ∀ t : Nat, fact (k + 1) * fact k * EhrhartCells.signedStretch b t =
        evalNat (triCoeffs m1 m2 k) t := by
  have hle := h.le
  have law : ∀ t, EhrhartCells.signedStretch b t = gt2 (k + 2) (t * m1) (t * m2) := by
    intro t
    rw [tri_content_stretch b h t, hp]
    rfl
  have cert : ∀ t : Nat, fact (k + 1) * fact k * EhrhartCells.signedStretch b t =
      evalNat (triCoeffs m1 m2 k) t := by
    intro t
    rw [law t, evalNat_triCoeffs]
    exact cert_core k (t * m1) (t * m2) (t * (m1 - m2))
      (by rw [← Nat.mul_add, Nat.sub_add_cancel hle])
  refine ⟨?_, law, length_triCoeffs m1 m2 k, top_triCoeffs m1 m2 k, cert⟩
  have c1 := cert 1
  rw [signed_at_one, evalNat_triCoeffs] at c1
  have p1 := riseN_pos (show 1 ≤ 1 * m2 + 1 by omega) k
  have p2 := riseN_pos (show 1 ≤ 1 * m1 + 2 by omega) k
  have p3 : 1 ≤ riseN (1 * m2 + 1) k * (riseN (1 * m1 + 2) k * (1 * (m1 - m2) + 1)) :=
    Nat.mul_pos p1 (Nat.mul_pos p2 (by omega))
  apply Decidable.byContradiction
  intro hc
  have z : signedMultiplicity b = 0 := by omega
  rw [z, Nat.mul_zero] at c1
  omega

end Day12Sign

#print axioms Day12Sign.cert_core
#print axioms Day12Sign.top_triCoeffs
#print axioms Day12Sign.tri_content_stretch
#print axioms Day12Sign.tri_content_positivity
