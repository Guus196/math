import UniformRank

/-!
# Growth degree at most `c + 1` for two-part `μ`, uniformly in the rank

A solution of the prefix model with `m` rows is determined by `P 1, …, P (m-1)`, each in
`[0, N]`, so there are at most `(N + 1)^(m-1)` of them (`count_le_box`). With the rank
compression (`m ≤ c + 2`) this gives, for every partition boundary of any rank with
`μ_i = 0` for `i ≥ 2` and `c = c^ν_{λμ} ≥ 1`, the bound
`c^{tν}_{tλ,tμ} ≤ C · t^(c+1)` for all `t ≥ 1` (`two_letter_growth`). This is the growth
hypothesis `GrowthDegree f (c + 1)` of overnight/lean-cycles (`∃ C M, ∀ t ≥ M,
f t ≤ C t^d`) with a degree depending on `c` only, for this family.
-/

namespace LeanUniform

open HiveFlowTransport (PartitionBoundary)
open SchurBridge (partD)
open LatticeLaws (CountOf exists_of_count length_le_of_nodup_subset)

/-- `consAll vals L` lists `d :: l` for `d ∈ vals`, `l ∈ L`. -/
def consAll : List Int → List (List Int) → List (List Int)
  | [], _ => []
  | d :: ds, L => L.map (List.cons d) ++ consAll ds L

/-- All lists of length `k` with entries in `vals`. -/
def boxV (vals : List Int) : Nat → List (List Int)
  | 0 => [[]]
  | k + 1 => consAll vals (boxV vals k)

theorem length_consAll (L : List (List Int)) :
    ∀ vals : List Int, (consAll vals L).length = vals.length * L.length
  | [] => by
    show 0 = 0 * L.length
    rw [Nat.zero_mul]
  | d :: ds => by
    show (L.map (List.cons d) ++ consAll ds L).length = (ds.length + 1) * L.length
    rw [List.length_append, List.length_map, length_consAll L ds, Nat.add_mul, Nat.one_mul]
    omega

theorem mem_consAll {L : List (List Int)} {d : Int} {l : List Int} (hl : l ∈ L) :
    ∀ {vals : List Int}, d ∈ vals → d :: l ∈ consAll vals L
  | [], h => nomatch h
  | e :: es, h => by
    show d :: l ∈ L.map (List.cons e) ++ consAll es L
    rcases List.mem_cons.mp h with h' | h'
    · rw [h']
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨l, hl, rfl⟩))
    · exact List.mem_append.mpr (Or.inr (mem_consAll hl h'))

theorem length_boxV (vals : List Int) : ∀ k, (boxV vals k).length = vals.length ^ k
  | 0 => rfl
  | k + 1 => by
    show (consAll vals (boxV vals k)).length = vals.length ^ (k + 1)
    rw [length_consAll, length_boxV vals k, Nat.pow_succ, Nat.mul_comm]

/-- `P r, P (r-1), …, P 1`. -/
def encL (P : Nat → Int) : Nat → List Int
  | 0 => []
  | r + 1 => P (r + 1) :: encL P r

theorem encL_mem {vals : List Int} {P : Nat → Int} :
    ∀ r, (∀ i, 1 ≤ i → i ≤ r → P i ∈ vals) → encL P r ∈ boxV vals r
  | 0, _ => List.mem_singleton.mpr rfl
  | r + 1, h => by
    show P (r + 1) :: encL P r ∈ consAll vals (boxV vals r)
    exact mem_consAll (encL_mem r (fun i h1 h2 => h i h1 (by omega))) (h (r + 1) (by omega) (Nat.le_refl _))

theorem encL_inj {P Q : Nat → Int} :
    ∀ r, encL P r = encL Q r → ∀ i, 1 ≤ i → i ≤ r → P i = Q i
  | 0, _, i, h1, h2 => absurd h2 (by omega)
  | r + 1, e, i, h1, h2 => by
    obtain ⟨head, tail⟩ := List.cons.inj e
    by_cases c : i = r + 1
    · rw [c]
      exact head
    · exact encL_inj r tail i h1 (by omega)

/-- The integers `0, …, B`. -/
def vals0 (B : Nat) : List Int := (List.range (B + 1)).map fun d : Nat => (d : Int)

theorem length_vals0 (B : Nat) : (vals0 B).length = B + 1 := by
  rw [vals0, List.length_map, List.length_range]

theorem mem_vals0 {B : Nat} {x : Int} (h0 : 0 ≤ x) (h1 : x ≤ B) : x ∈ vals0 B := by
  have e := Int.toNat_of_nonneg h0
  exact List.mem_map.mpr ⟨x.toNat, List.mem_range.mpr (by omega), e⟩

/-- **Counting bound.** If all values lie below `B`, the model with `m` rows has at most
`(B + 1)^(m-1)` solutions. -/
theorem count_le_box {m : Nat} {g : Nat → Int} {N : Int} (B : Nat) (hB : N = B) {k : Nat}
    (hc : CountOf (Sol m g N) k) : k ≤ (B + 1) ^ (m - 1) := by
  obtain ⟨l, nd, mem, len⟩ := hc
  have range : ∀ P, Sol m g N P → ∀ i, 1 ≤ i → i ≤ m - 1 → P i ∈ vals0 B := by
    intro P hP i h1 h2
    have lo := (hP.tele i 0 (Nat.zero_le i) (by omega)).1
    have hi := (hP.tele m i (by omega) (Nat.le_refl m)).1
    have z := hP.zero
    have top := hP.top m (Nat.le_refl m)
    exact mem_vals0 (by omega) (by omega)
  have inj : ∀ P ∈ l, ∀ Q ∈ l, encL P (m - 1) = encL Q (m - 1) → P = Q := by
    intro P hP Q hQ e
    have sP := (mem P).mpr hP
    have sQ := (mem Q).mpr hQ
    funext i
    by_cases c0 : i = 0
    · rw [c0, sP.zero, sQ.zero]
    · by_cases c1 : m ≤ i
      · rw [sP.top i c1, sQ.top i c1]
      · exact encL_inj (m - 1) e i (by omega) (by omega)
  have sub : ∀ x ∈ l.map (fun P => encL P (m - 1)), x ∈ boxV (vals0 B) (m - 1) := by
    intro x hx
    obtain ⟨P, hP, ex⟩ := List.mem_map.mp hx
    rw [← ex]
    exact encL_mem (m - 1) (range P ((mem P).mpr hP))
  have le := length_le_of_nodup_subset (nodup_map_on nd inj) sub
  rw [List.length_map, len, length_boxV, length_vals0] at le
  exact le

/-- **Uniform growth degree `c + 1` for two-part `μ`.** For every partition boundary of
any rank with `μ_i = 0` for `i ≥ 2` and `c = c^ν_{λμ} ≥ 1` there is `C` with
`c^{tν}_{tλ,tμ} ≤ C · t^(c+1)` for all `t ≥ 1`. -/
theorem two_letter_growth {n : Nat} (b : PartitionBoundary n)
    (hmu : ∀ i, 2 ≤ i → partD b.mu i = 0) (hc : 1 ≤ EhrhartCells.signedStretch b 1) :
    ∃ C : Nat, ∀ t, 1 ≤ t →
      EhrhartCells.signedStretch b t ≤ C * t ^ (EhrhartCells.signedStretch b 1 + 1) := by
  obtain ⟨m, a, M, hm, _, hcount⟩ := two_letter_rank_compression b hmu hc
  have one := hcount 1
  rw [sc_one, sc_one_mul] at one
  obtain ⟨Q₁, hQ₁⟩ := exists_of_count one (by omega)
  have M0 := hQ₁.top_le.1
  have eM := Int.toNat_of_nonneg M0
  refine ⟨(M.toNat + 1) ^ (EhrhartCells.signedStretch b 1 + 1), fun t ht => ?_⟩
  have hB : (t : Int) * M = ((t * M.toNat : Nat) : Int) := by
    rw [Int.natCast_mul, eM]
  have h1 := count_le_box (t * M.toNat) hB (hcount t)
  have h2 : (t * M.toNat + 1) ^ (m - 1) ≤ (t * M.toNat + 1) ^ (EhrhartCells.signedStretch b 1 + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (t * M.toNat + 1) ^ (EhrhartCells.signedStretch b 1 + 1) ≤
      (t * (M.toNat + 1)) ^ (EhrhartCells.signedStretch b 1 + 1) :=
    Nat.pow_le_pow_left (by rw [Nat.mul_add, Nat.mul_one]; omega) _
  have h4 : (t * (M.toNat + 1)) ^ (EhrhartCells.signedStretch b 1 + 1) =
      (M.toNat + 1) ^ (EhrhartCells.signedStretch b 1 + 1) * t ^ (EhrhartCells.signedStretch b 1 + 1) := by
    rw [Nat.mul_pow, Nat.mul_comm]
  omega

/-- The same in the form of lean-cycles' growth hypothesis
`GrowthDegree f d := ∃ C M, ∀ t, M ≤ t → f t ≤ C * t ^ d`, with `d = c + 1`. -/
theorem two_letter_growth_degree {n : Nat} (b : PartitionBoundary n)
    (hmu : ∀ i, 2 ≤ i → partD b.mu i = 0) (hc : 1 ≤ EhrhartCells.signedStretch b 1) :
    ∃ C M : Nat, ∀ t, M ≤ t →
      EhrhartCells.signedStretch b t ≤ C * t ^ (EhrhartCells.signedStretch b 1 + 1) := by
  obtain ⟨C, hC⟩ := two_letter_growth b hmu hc
  exact ⟨C, 1, hC⟩

end LeanUniform

#print axioms LeanUniform.count_le_box
#print axioms LeanUniform.two_letter_growth
#print axioms LeanUniform.two_letter_growth_degree
