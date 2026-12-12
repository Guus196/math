import PolyDegree

/-!
# An explicit degree bound in every rank

An integral hive is determined by its LR row array (`HiveLRArrays.fromHive`,
`toHive_fromHive`), and every entry of the array lies in `[0, t·ν₁]`
(`AllCPositivity.entry_range`). The row sums and the content sums determine the diagonal,
the last row and the corner, so the `tri (n - 1) = (n - 1)(n - 2)/2` entries at the
positions `s < r < n - 1` determine the array (`rowArray_eq_of_free`). A base `t ν₁ + 1`
code of these entries is injective on the hives at scale `t`, hence
`f(t) ≤ (t ν₁ + 1)^tri(n-1)` (`stretch_le_pow`, no hypothesis on `c`). With the degree
certificate this gives an exact law of degree at most `(n - 1)(n - 2)/2` at every scale
(`signed_lr_degree_bound`). In rank three the degree is at most one: the stretch is
`(c - 1) t + 1` for `c ≥ 1` (`rank_three_line`) and vanishes at every positive scale for
`c = 0` (`rank_three_saturation`).
-/

namespace EhrhartCells.Poly

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR PolynomialGrowth HiveLRArrays

/-- `tri m = 0 + 1 + ⋯ + (m - 1)`. -/
def tri : Nat → Nat
  | 0 => 0
  | m + 1 => tri m + m

/-- `2 · tri m = m (m - 1)`, written without subtraction. -/
theorem two_mul_tri (m : Nat) : 2 * tri m + m = m * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have square : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
      simp only [tri]
      omega

/-- The positions `(r, s)` with `s < r < m`, row by row. -/
def freeIndex : Nat → List (Nat × Nat)
  | 0 => []
  | m + 1 => freeIndex m ++ (List.range m).map (fun s => (m, s))

theorem freeIndex_length (m : Nat) : (freeIndex m).length = tri m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [freeIndex, tri, ih]

theorem mem_freeIndex {m r s : Nat} (hr : r < m) (hs : s < r) : (r, s) ∈ freeIndex m := by
  induction m with
  | zero => exact absurd hr (Nat.not_lt_zero _)
  | succ m ih =>
      simp only [freeIndex, List.mem_append, List.mem_map, List.mem_range]
      by_cases last : r = m
      · subst last
        exact Or.inr ⟨s, hs, rfl⟩
      · exact Or.inl (ih (by omega))

/-- Base `B + 1` code of the values of `g` at the listed positions. -/
def encode (B : Nat) (g : Nat → Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => g p.1 p.2 + (B + 1) * encode B g ps

theorem encode_lt {B : Nat} {g : Nat → Nat → Nat} (range : ∀ r s, g r s ≤ B) :
    ∀ ps : List (Nat × Nat), encode B g ps < (B + 1) ^ ps.length
  | [] => by simp [encode]
  | p :: ps => by
      have ih := encode_lt range ps
      have digit := range p.1 p.2
      have step : (B + 1) * (encode B g ps + 1) ≤ (B + 1) * (B + 1) ^ ps.length :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at step
      simp only [encode, List.length_cons, Nat.pow_succ]
      rw [Nat.mul_comm ((B + 1) ^ ps.length) (B + 1)]
      omega

theorem encode_injective {B : Nat} {g g' : Nat → Nat → Nat} (range : ∀ r s, g r s ≤ B)
    (range' : ∀ r s, g' r s ≤ B) :
    ∀ ps : List (Nat × Nat), encode B g ps = encode B g' ps →
      ∀ p ∈ ps, g p.1 p.2 = g' p.1 p.2
  | [], _, _, mem => by simp at mem
  | q :: ps, same, p, mem => by
      simp only [encode] at same
      have low : g q.1 q.2 = g' q.1 q.2 := by
        have digits := congrArg (· % (B + 1)) same
        simp only [Nat.add_mul_mod_self_left] at digits
        rwa [Nat.mod_eq_of_lt (show g q.1 q.2 < B + 1 by have := range q.1 q.2; omega),
          Nat.mod_eq_of_lt (show g' q.1 q.2 < B + 1 by have := range' q.1 q.2; omega)]
          at digits
      have high : encode B g ps = encode B g' ps := by
        rw [low] at same
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos B) (Nat.add_left_cancel same)
      rcases List.mem_cons.mp mem with here | there
      · subst here
        exact low
      · exact encode_injective range range' ps high p there

/-- A summand is determined by the sum and the other summands. -/
theorem total_agree {f g : Nat → Int} (m k : Nat) (hk : k < m)
    (agree : ∀ j, j < m → j ≠ k → f j = g j)
    (sum : HiveLocal.Primitive.total m f = HiveLocal.Primitive.total m g) : f k = g k := by
  induction m with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
      simp only [HiveLocal.Primitive.total] at sum
      by_cases top : k = m
      · subst top
        rw [HiveLocal.Primitive.total_congr k f g
          (fun j hj => agree j (by omega) (by omega))] at sum
        omega
      · rw [agree m (by omega) (fun h => top h.symm)] at sum
        exact ih (by omega) (fun j hj ne => agree j (by omega) ne) (by omega)

/-- Two LR arrays of one boundary that agree at the positions `s < r < n - 1` are equal:
    the row sums give the diagonal, the content sums the last row, and the last row sum
    the corner. -/
theorem rowArray_eq_of_free {n : Nat} {b : PartitionBoundary n} {a a' : RowArray b}
    (free : ∀ r s, s < r → r < n - 1 → a.entry r s = a'.entry r s) : a = a' := by
  have out : ∀ r s, n ≤ r ∨ r < s → a.entry r s = a'.entry r s := fun r s h => by
    rw [a.outside r s h, a'.outside r s h]
  apply RowArray.ext
  funext r s
  by_cases n0 : n = 0
  · exact out r s (Or.inl (by omega))
  have diag : ∀ k, k < n - 1 → a.entry k k = a'.entry k k := by
    intro k hk
    have rows := (a.rowSum k (by omega)).trans (a'.rowSum k (by omega)).symm
    have prefixes : rowPrefix a.entry k n = rowPrefix a'.entry k n := by omega
    have sums : HiveLocal.Primitive.total n (a.entry k) =
        HiveLocal.Primitive.total n (a'.entry k) := prefixes
    exact total_agree n k (by omega) (fun j _ ne => by
      rcases Nat.lt_or_gt_of_ne ne with lt | gt
      · exact free k j lt hk
      · exact out k j (Or.inr gt)) sums
  have last : ∀ j, j < n - 1 → a.entry (n - 1) j = a'.entry (n - 1) j := by
    intro j hj
    have letters := (a.contentSum j (by omega)).trans (a'.contentSum j (by omega)).symm
    have sums : HiveLocal.Primitive.total n (fun i => a.entry i j) =
        HiveLocal.Primitive.total n (fun i => a'.entry i j) := letters
    exact total_agree (f := fun i => a.entry i j) (g := fun i => a'.entry i j) n (n - 1)
      (by omega) (fun i hi ne => by
        by_cases lt : i < j
        · exact out i j (Or.inr lt)
        · by_cases same : i = j
          · subst same
            exact diag i hj
          · exact free i j (by omega) (by omega)) sums
  have corner : a.entry (n - 1) (n - 1) = a'.entry (n - 1) (n - 1) := by
    have rows := (a.rowSum (n - 1) (by omega)).trans (a'.rowSum (n - 1) (by omega)).symm
    have prefixes : rowPrefix a.entry (n - 1) n = rowPrefix a'.entry (n - 1) n := by omega
    have sums : HiveLocal.Primitive.total n (a.entry (n - 1)) =
        HiveLocal.Primitive.total n (a'.entry (n - 1)) := prefixes
    exact total_agree n (n - 1) (by omega) (fun j hj ne => last j (by omega)) sums
  by_cases outside : n ≤ r ∨ r < s
  · exact out r s outside
  · by_cases top : r = n - 1
    · subst top
      by_cases diagonal : s = n - 1
      · subst diagonal
        exact corner
      · exact last s (by omega)
    · by_cases diagonal : s = r
      · subst diagonal
        exact diag s (by omega)
      · exact free r s (by omega) (by omega)

/-- **Counting bound in every rank.** At scale `t` there are at most
    `(t ν₁ + 1)^tri(n-1)` integral hives, where `2·tri(n-1) = (n-1)(n-2)`. -/
theorem stretch_le_pow {n : Nat} (b : PartitionBoundary n) (t : Nat) :
    signedStretch b t ≤ (t * (b.nu.atIndex 0).natAbs + 1) ^ tri (n - 1) := by
  have rim := boundaryHeight_rim b
  have count : HasCount (Fiber n (boundaryHeight b) t) (signedStretch b t) :=
    (littlewood_richardson_hives rim).hiveCount t
  have hB : ((t * (b.nu.atIndex 0).natAbs : Nat) : Int) = (t : Int) * b.nu.atIndex 0 := by
    rw [Int.natCast_mul, Int.natAbs_of_nonneg (AllCPositivity.atIndex_nonneg b.nu 0)]
  have digit_le : ∀ (y : Fiber n (boundaryHeight b) t) (r s : Nat),
      ((fromHive rim y).entry r s).toNat ≤ t * (b.nu.atIndex 0).natAbs := by
    intro y r s
    obtain ⟨lo, hi⟩ := AllCPositivity.entry_range (fromHive rim y) r s
    apply Int.ofNat_le.mp
    rw [Int.toNat_of_nonneg lo, hB]
    exact hi
  let code : Fiber n (boundaryHeight b) t →
      Fin ((t * (b.nu.atIndex 0).natAbs + 1) ^ tri (n - 1)) := fun y =>
    ⟨encode (t * (b.nu.atIndex 0).natAbs) (fun r s => ((fromHive rim y).entry r s).toNat)
      (freeIndex (n - 1)), by
        rw [← freeIndex_length (n - 1)]
        exact encode_lt (digit_le y) _⟩
  refine AllCPositivity.count_le_of_injection code (fun y y' same => ?_) count (fin_count _)
  have digits := encode_injective (digit_le y) (digit_le y') (freeIndex (n - 1))
    (congrArg Fin.val same)
  have arrays : fromHive rim y = fromHive rim y' := rowArray_eq_of_free (fun r s hs hr => by
    have d : ((fromHive rim y).entry r s).toNat = ((fromHive rim y').entry r s).toNat :=
      digits (r, s) (mem_freeIndex hr hs)
    have c1 := Int.toNat_of_nonneg (AllCPositivity.entry_range (fromHive rim y) r s).1
    have c2 := Int.toNat_of_nonneg (AllCPositivity.entry_range (fromHive rim y') r s).1
    omega)
  rw [← toHive_fromHive rim y, ← toHive_fromHive rim y', arrays]

/-- Growth of degree `tri (n - 1)`, uniformly in the scale. -/
theorem stretch_growth {n : Nat} (b : PartitionBoundary n) :
    ∀ t : Nat, 1 ≤ t →
      signedStretch b t ≤ ((b.nu.atIndex 0).natAbs + 1) ^ tri (n - 1) * t ^ tri (n - 1) := by
  intro t ht
  have base : t * (b.nu.atIndex 0).natAbs + 1 ≤ ((b.nu.atIndex 0).natAbs + 1) * t := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (b.nu.atIndex 0).natAbs t]
    omega
  calc signedStretch b t ≤ (t * (b.nu.atIndex 0).natAbs + 1) ^ tri (n - 1) := stretch_le_pow b t
    _ ≤ (((b.nu.atIndex 0).natAbs + 1) * t) ^ tri (n - 1) := Nat.pow_le_pow_left base _
    _ = _ := Nat.mul_pow _ _ _

/-- **Degree bound in every rank.** For positive multiplicity, `D·f` is at every natural
    scale one integer polynomial of degree at most `tri (n - 1) = (n - 1)(n - 2)/2`, with
    constant term `D`. -/
theorem signed_lr_degree_bound {n : Nat} (b : PartitionBoundary n)
    (positive : 0 < signedMultiplicity b) :
    ∃ D : Int, 0 < D ∧ ∃ coefficients : List Int, coefficients.length ≤ tri (n - 1) + 1 ∧
      (∀ t : Nat, evaluate coefficients t = D * (signedStretch b t : Int)) ∧
        evaluate coefficients 0 = D :=
  (signed_lr_degree_iff b positive (tri (n - 1))).mp ⟨_, 1, stretch_growth b⟩

/-- In rank three the stretch grows at most linearly, in particular at most quadratically. -/
theorem rank_three_growth (b : PartitionBoundary 3) : GrowthAtMostTwo (signedStretch b) := by
  refine ⟨(b.nu.atIndex 0).natAbs + 1, 1, fun t ht => ?_⟩
  have bound := stretch_growth b t ht
  have one : tri (3 - 1) = 1 := by decide
  rw [one, Nat.pow_one, Nat.pow_one] at bound
  calc signedStretch b t ≤ ((b.nu.atIndex 0).natAbs + 1) * t := bound
    _ = ((b.nu.atIndex 0).natAbs + 1) * t * 1 := (Nat.mul_one _).symm
    _ ≤ ((b.nu.atIndex 0).natAbs + 1) * t * t := Nat.mul_le_mul_left _ ht

/-- **Rank three, every `c ≥ 1`.** `f(t) = (c - 1) t + 1` at every natural scale. -/
theorem rank_three_line (b : PartitionBoundary 3) (positive : 0 < signedMultiplicity b)
    (t : Nat) : signedStretch b t = (signedMultiplicity b - 1) * t + 1 := by
  obtain ⟨D, Dpos, cs, length, law, atZero⟩ := signed_lr_degree_bound b positive
  have short : cs.length ≤ 2 := by
    have two : tri (3 - 1) + 1 = 2 := by decide
    omega
  obtain ⟨α, β, form⟩ : ∃ α β : Int, ∀ x : Int, evaluate cs x = α * x + β := by
    match cs, short with
    | [], _ => exact ⟨0, 0, fun x => by simp [evaluate]⟩
    | [β], _ => exact ⟨0, β, fun x => by simp [evaluate]⟩
    | [α, β], _ => exact ⟨α, β, fun x => by simp [evaluate, Int.pow_succ]⟩
    | _ :: _ :: _ :: _, h =>
        simp only [List.length_cons] at h
        omega
  have zero : β = D := by
    have := (form 0).symm.trans atZero
    simpa using this
  have one := law 1
  rw [form, stretch_one, zero] at one
  have hα : α = D * (signedMultiplicity b : Int) - D := by
    simp at one
    omega
  have value := law t
  rw [form, hα, zero] at value
  have key : D * (signedStretch b t : Int) =
      D * (((signedMultiplicity b : Int) - 1) * t + 1) := by
    rw [← value, Int.mul_add, Int.mul_one, ← Int.mul_assoc, Int.mul_sub, Int.mul_one]
  have cancel := Int.eq_of_mul_eq_mul_left (by omega : D ≠ 0) key
  have castc : ((signedMultiplicity b - 1 : Nat) : Int) = (signedMultiplicity b : Int) - 1 := by
    omega
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul, castc, Int.natCast_one]
  exact cancel

/-- **Saturation in rank three.** Multiplicity zero forces every positive dilate to have
    no hive. -/
theorem rank_three_saturation (b : PartitionBoundary 3) (zero : signedMultiplicity b = 0) :
    ∀ t : Nat, 0 < t → signedStretch b t = 0 :=
  signed_lr_saturation_of_growth b zero (rank_three_growth b)

end EhrhartCells.Poly

#print axioms EhrhartCells.Poly.two_mul_tri
#print axioms EhrhartCells.Poly.encode_injective
#print axioms EhrhartCells.Poly.rowArray_eq_of_free
#print axioms EhrhartCells.Poly.stretch_le_pow
#print axioms EhrhartCells.Poly.stretch_growth
#print axioms EhrhartCells.Poly.signed_lr_degree_bound
#print axioms EhrhartCells.Poly.rank_three_growth
#print axioms EhrhartCells.Poly.rank_three_line
#print axioms EhrhartCells.Poly.rank_three_saturation
