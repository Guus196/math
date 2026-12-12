import ArraysCutBridge
import SharpTwoRow

/-!
# Blocks of at most two letters between full cuts (day 12, `arrays`)

`TwoBlocks b m`: the content `μ` of `b` vanishes from index `m` on, and among any two
consecutive positions `K + 1, K + 2` with `K + 2 < m` at least one is a full cut
(`ContentCut`). Equivalently, the full cuts split the letters `0, …, m - 1` into consecutive
blocks of at most two letters.

* `twoBlocks_sharp_growth`: `c^{tν}_{tλ,tμ} ≤ C · t^(c-1)` for all `t ≥ 1`, for every
  boundary of the family with `c = c^ν_{λμ} ≥ 1`, all ranks.
* `twoBlocks_degree_bound`: the same bound in the form of the right-hand side of
  `LeanCycles.ktt33_iff_degree_bound`, with `g(c) = c - 1`.

Proof: strong induction on `m`. For `m ≤ 2` this is overnight/lean-sharp
(`LeanUniform.two_letter_sharp_growth`). Otherwise there is a full cut at `K ∈ {1, 2}`;
`cut_factorization` writes the stretching function as a product of a two-letter one (top) and
one of a boundary whose content is `μ` shifted by `K` (bottom). The bottom boundary is again in
the family with `m - K` (`cut_transfer`, via the depth shift `depthEnd_shift`), and the sharp
exponent is preserved by products (`sharp_mul`: `(c₁ - 1) + (c₂ - 1) ≤ c₁ c₂ - 1`).
-/

namespace ArraysWindow

open TwoLetter (rsum)
open HiveFlowTransport (PartitionBoundary)
open SchurBridge (partD)

/-! ## Products preserve the sharp exponent -/

theorem exp_le (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) : (p - 1) + (q - 1) ≤ p * q - 1 := by
  have h1 : q - 1 ≤ p * (q - 1) := by
    calc q - 1 = 1 * (q - 1) := (Nat.one_mul _).symm
      _ ≤ p * (q - 1) := Nat.mul_le_mul_right _ hp
  have h2 : p * q = p * (q - 1) + p := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  generalize p * (q - 1) = X at h1 h2
  omega

theorem sharp_mul {f g h : Nat → Nat} (hfg : ∀ t, h t = f t * g t) (pf : 1 ≤ f 1) (pg : 1 ≤ g 1)
    {Cf Cg : Nat} (bf : ∀ t, 1 ≤ t → f t ≤ Cf * t ^ (f 1 - 1))
    (bg : ∀ t, 1 ≤ t → g t ≤ Cg * t ^ (g 1 - 1)) :
    ∀ t, 1 ≤ t → h t ≤ (Cf * Cg) * t ^ (h 1 - 1) := by
  intro t ht
  rw [hfg t, hfg 1]
  calc f t * g t ≤ (Cf * t ^ (f 1 - 1)) * (Cg * t ^ (g 1 - 1)) :=
        Nat.mul_le_mul (bf t ht) (bg t ht)
    _ = (Cf * Cg) * t ^ ((f 1 - 1) + (g 1 - 1)) := by
        rw [Nat.pow_add]
        first
          | rw [Nat.mul_mul_mul_comm]
          | simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
    _ ≤ (Cf * Cg) * t ^ (f 1 * g 1 - 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (exp_le _ _ pf pg))

/-! ## The bottom boundary of a cut sees the depths shifted by `K` -/

theorem depthEnd_shift {n : Nat} {b b₂ : PartitionBoundary n} {K : Nat}
    (hl : ∀ i, partD b₂.lambda i = depthEnd b i K) (hn : ∀ i, partD b₂.nu i = partD b.nu i)
    (i l : Nat) : depthEnd b₂ i l = depthEnd b i (l + K) := by
  unfold depthEnd
  rw [hn i, hl (i - l)]
  unfold depthEnd
  have a1 := partD_anti_le b.nu (Nat.sub_le i l)
  by_cases h1 : l ≤ i
  · rw [if_pos h1]
    by_cases h2 : K ≤ i - l
    · rw [if_pos h2, if_pos (show l + K ≤ i by omega), show i - l - K = i - (l + K) by omega]
      omega
    · rw [if_neg h2, if_neg (show ¬ (l + K ≤ i) by omega)]
      omega
  · rw [if_neg h1, if_neg (show ¬ (l + K ≤ i) by omega)]

theorem depthProfile_shift {n : Nat} {b b₂ : PartitionBoundary n} {K : Nat}
    (hl : ∀ i, partD b₂.lambda i = depthEnd b i K) (hn : ∀ i, partD b₂.nu i = partD b.nu i)
    (l : Nat) : depthProfile b₂ l = depthProfile b (l + K) := by
  unfold depthProfile
  refine rs_congr n (fun i _ => ?_)
  rw [depthEnd_shift hl hn, depthEnd_shift hl hn, show l + 1 + K = l + K + 1 by omega]

theorem rs_split (f : Nat → Int) (K : Nat) :
    ∀ m, rsum f (m + K) = rsum f K + rsum (fun l => f (l + K)) m
  | 0 => by
    rw [Nat.zero_add]
    show rsum f K = rsum f K + 0
    omega
  | m + 1 => by
    rw [show m + 1 + K = m + K + 1 by omega]
    show rsum f (m + K) + f (m + K) = rsum f K + (rsum (fun l => f (l + K)) m + f (m + K))
    rw [rs_split f K m]
    omega

/-- Full cuts of `b` beyond a full cut `K` are full cuts of the bottom boundary. -/
theorem cut_transfer {n : Nat} {b b₂ : PartitionBoundary n} {K K' : Nat}
    (hl : ∀ i, partD b₂.lambda i = depthEnd b i K) (hn : ∀ i, partD b₂.nu i = partD b.nu i)
    (hm : ∀ i, partD b₂.mu i = partD b.mu (i + K))
    (h0 : ContentCut b K) (h1 : ContentCut b (K' + K)) : ContentCut b₂ K' := by
  refine ⟨by have := h1.1; omega, ?_⟩
  have e1 : rsum (fun l => (partD b.mu l : Int)) (K' + K) =
      rsum (fun l => (partD b.mu l : Int)) K + rsum (fun l => (partD b.mu (l + K) : Int)) K' :=
    rs_split _ K K'
  have e2 : rsum (fun l => depthProfile b l) (K' + K) =
      rsum (fun l => depthProfile b l) K + rsum (fun l => depthProfile b (l + K)) K' :=
    rs_split _ K K'
  have m1 : rsum (fun l => (partD b₂.mu l : Int)) K' =
      rsum (fun l => (partD b.mu (l + K) : Int)) K' :=
    rs_congr K' (fun l _ => by rw [hm l])
  have m2 : rsum (fun l => depthProfile b₂ l) K' = rsum (fun l => depthProfile b (l + K)) K' :=
    rs_congr K' (fun l _ => depthProfile_shift hl hn l)
  have c0 := h0.2
  have c1 := h1.2
  rw [m1, m2]
  omega

/-! ## The family and its sharp growth -/

/-- **Blocks of at most two letters.** `μ_l = 0` for `l ≥ m`, and for every `K` with
`K + 2 < m`, position `K + 1` or position `K + 2` is a full cut. -/
def TwoBlocks {n : Nat} (b : PartitionBoundary n) (m : Nat) : Prop :=
  (∀ l, m ≤ l → partD b.mu l = 0) ∧
    ∀ K, K + 2 < m → ContentCut b (K + 1) ∨ ContentCut b (K + 2)

/-- Sharp growth with exponent `c - 1`. -/
def SharpGrowth {n : Nat} (b : PartitionBoundary n) : Prop :=
  ∃ C : Nat, ∀ t, 1 ≤ t →
    EhrhartCells.signedStretch b t ≤ C * t ^ (EhrhartCells.signedStretch b 1 - 1)

theorem twoBlocks_sharp (N : Nat) : ∀ (m n : Nat) (b : PartitionBoundary n), m ≤ N + 2 →
    TwoBlocks b m → 1 ≤ EhrhartCells.signedStretch b 1 → SharpGrowth b := by
  induction N with
  | zero =>
    intro m n b _ hB pos
    exact LeanUniform.two_letter_sharp_growth b (fun i hi => hB.1 i (by omega)) pos
  | succ N ih =>
    intro m n b hmN hB pos
    by_cases hm : m ≤ 2
    · exact LeanUniform.two_letter_sharp_growth b (fun i hi => hB.1 i (by omega)) pos
    · have hcut : ∃ K, (K = 1 ∨ K = 2) ∧ ContentCut b K := by
        rcases hB.2 0 (by omega) with h | h
        · exact ⟨1, Or.inl rfl, h⟩
        · exact ⟨2, Or.inr rfl, h⟩
      obtain ⟨K, hK12, hK⟩ := hcut
      obtain ⟨b₁, b₂, _, _, m1, l2, n2, m2, fac⟩ := cut_factorization b hK pos
      have p1 : 1 ≤ EhrhartCells.signedStretch b₁ 1 := by
        rcases Nat.eq_zero_or_pos (EhrhartCells.signedStretch b₁ 1) with h | h
        · have q := pos
          rw [fac 1, h, Nat.zero_mul] at q
          omega
        · exact h
      have p2 : 1 ≤ EhrhartCells.signedStretch b₂ 1 := by
        rcases Nat.eq_zero_or_pos (EhrhartCells.signedStretch b₂ 1) with h | h
        · have q := pos
          rw [fac 1, h, Nat.mul_zero] at q
          omega
        · exact h
      have s1 : SharpGrowth b₁ :=
        LeanUniform.two_letter_sharp_growth b₁
          (fun i hi => by rw [m1 i, if_neg (by omega)]) p1
      have hB₂ : TwoBlocks b₂ (m - K) := by
        refine ⟨fun l hl => by rw [m2 l]; exact hB.1 (l + K) (by omega), fun K' hK' => ?_⟩
        rcases hB.2 (K' + K) (by omega) with h | h
        · left
          exact cut_transfer l2 n2 m2 hK (by rw [show K' + 1 + K = K' + K + 1 by omega]; exact h)
        · right
          exact cut_transfer l2 n2 m2 hK (by rw [show K' + 2 + K = K' + K + 2 by omega]; exact h)
      have s2 : SharpGrowth b₂ := ih (m - K) n b₂ (by omega) hB₂ p2
      obtain ⟨C₁, h₁⟩ := s1
      obtain ⟨C₂, h₂⟩ := s2
      exact ⟨C₁ * C₂, sharp_mul fac p1 p2 h₁ h₂⟩

/-- **Sharp growth for the two-letter-block family**, all ranks. -/
theorem twoBlocks_sharp_growth {n : Nat} (b : PartitionBoundary n) {m : Nat}
    (hB : TwoBlocks b m) (pos : 1 ≤ EhrhartCells.signedStretch b 1) :
    ∃ C : Nat, ∀ t : Nat, 1 ≤ t →
      EhrhartCells.signedStretch b t ≤ C * t ^ (EhrhartCells.signedStretch b 1 - 1) :=
  twoBlocks_sharp m m n b (by omega) hB pos

/-- **Degree bound `g(c) = c - 1` on the two-letter-block family**, in the form of the
right-hand side of `LeanCycles.ktt33_iff_degree_bound`. -/
theorem twoBlocks_degree_bound :
    ∀ (n : Nat) (b : PartitionBoundary n) (m : Nat), TwoBlocks b m →
      1 ≤ EhrhartCells.signedStretch b 1 →
        ∃ C M : Nat, ∀ t, M ≤ t →
          EhrhartCells.signedStretch b t ≤ C * t ^ (EhrhartCells.signedStretch b 1 - 1) := by
  intro n b m hB pos
  obtain ⟨C, hC⟩ := twoBlocks_sharp_growth b hB pos
  exact ⟨C, 1, fun t ht => hC t ht⟩

end ArraysWindow

#check @ArraysWindow.ContentCut
#check @ArraysWindow.TwoBlocks
#check @ArraysWindow.cut_bijection
#check @ArraysWindow.cut_factorization
#check @ArraysWindow.twoBlocks_sharp_growth
#check @ArraysWindow.twoBlocks_degree_bound
#print axioms ArraysWindow.cut_bijection
#print axioms ArraysWindow.cut_factorization
#print axioms ArraysWindow.twoBlocks_sharp_growth
#print axioms ArraysWindow.twoBlocks_degree_bound
