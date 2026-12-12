import ArraysBlocks
import KTTEquivalence

/-!
# Finite laws for the block family, and reduction of KTT 3.3 to cut-irreducible boundaries
(day 12, `arrays`)

* `twoBlocks_finite_laws`: KTT Conjecture 3.3 for the two-letter-block family `TwoBlocks`,
  uniformly in the rank (degree bound `c - 1` from `twoBlocks_degree_bound`, then
  `LeanCycles.lr_finite_laws_bounded_degree`).
* `reduce_to_irreducible`: a growth bound `C · t^g(c)` on **cut-irreducible** boundaries
  (no full cut strictly inside the support of `μ`) implies the same bound on **all**
  boundaries, for every `g` with `g c₁ + g c₂ ≤ g (c₁ c₂)` (for example `g c = A (c - 1)`).
  Proof: induction on the support, splitting at a full cut with `cut_factorization`.
* `ktt33_of_irreducible`: with `LeanCycles.ktt33_iff_degree_bound`, KTT 3.3 for all `c` and all
  ranks follows from such a bound on cut-irreducible boundaries alone.
-/

namespace ArraysWindow

open HiveFlowTransport (PartitionBoundary)
open SchurBridge (partD partD_of_ge)

/-- **KTT 3.3 for the two-letter-block family, all ranks.** -/
theorem twoBlocks_finite_laws (c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n) (m : Nat),
      TwoBlocks b m → EhrhartCells.signedStretch b 1 = c →
        ∃ F ∈ laws, ∀ t : Nat, EhrhartCells.signedStretch b t = F t := by
  obtain ⟨laws, hl⟩ := LeanCycles.lr_finite_laws_bounded_degree (c - 1) c hc
  refine ⟨laws, fun n b m hB base => hl n b base ?_⟩
  obtain ⟨C, M, hC⟩ := twoBlocks_degree_bound n b m hB (by omega)
  rw [base] at hC
  exact ⟨C, M, hC⟩

/-- No full cut strictly inside the support `0 < K < m` of the content. -/
def CutIrreducible {n : Nat} (b : PartitionBoundary n) (m : Nat) : Prop :=
  (∀ l, m ≤ l → partD b.mu l = 0) ∧ ∀ K, 0 < K → K < m → ¬ ContentCut b K

theorem growth_mul (G : Nat → Nat) {f g h : Nat → Nat} (hfg : ∀ t, h t = f t * g t)
    (hG : G (f 1) + G (g 1) ≤ G (h 1)) {Cf Cg : Nat}
    (bf : ∀ t, 1 ≤ t → f t ≤ Cf * t ^ G (f 1)) (bg : ∀ t, 1 ≤ t → g t ≤ Cg * t ^ G (g 1)) :
    ∀ t, 1 ≤ t → h t ≤ (Cf * Cg) * t ^ G (h 1) := by
  intro t ht
  rw [hfg t]
  calc f t * g t ≤ (Cf * t ^ G (f 1)) * (Cg * t ^ G (g 1)) :=
        Nat.mul_le_mul (bf t ht) (bg t ht)
    _ = (Cf * Cg) * t ^ (G (f 1) + G (g 1)) := by
        rw [Nat.pow_add]
        first
          | rw [Nat.mul_mul_mul_comm]
          | simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
    _ ≤ (Cf * Cg) * t ^ G (h 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht hG)

theorem factor_pos {a b c : Nat} (h : a = b * c) (pos : 1 ≤ a) : 1 ≤ b ∧ 1 ≤ c := by
  constructor
  · rcases Nat.eq_zero_or_pos b with e | e
    · rw [h, e, Nat.zero_mul] at pos
      omega
    · exact e
  · rcases Nat.eq_zero_or_pos c with e | e
    · rw [h, e, Nat.mul_zero] at pos
      omega
    · exact e

theorem reduce_aux (g : Nat → Nat)
    (hg : ∀ c₁ c₂, 1 ≤ c₁ → 1 ≤ c₂ → g c₁ + g c₂ ≤ g (c₁ * c₂)) (c₀ : Nat)
    (hirr : ∀ (n : Nat) (b : PartitionBoundary n) (m : Nat), CutIrreducible b m →
      1 ≤ EhrhartCells.signedStretch b 1 → EhrhartCells.signedStretch b 1 ∣ c₀ →
        ∃ C : Nat, ∀ t, 1 ≤ t →
          EhrhartCells.signedStretch b t ≤ C * t ^ g (EhrhartCells.signedStretch b 1))
    (N : Nat) : ∀ (m n : Nat) (b : PartitionBoundary n), m ≤ N →
      (∀ l, m ≤ l → partD b.mu l = 0) → 1 ≤ EhrhartCells.signedStretch b 1 →
      EhrhartCells.signedStretch b 1 ∣ c₀ →
        ∃ C : Nat, ∀ t, 1 ≤ t →
          EhrhartCells.signedStretch b t ≤ C * t ^ g (EhrhartCells.signedStretch b 1) := by
  induction N with
  | zero =>
    intro m n b hm hs pos hd
    exact hirr n b m ⟨hs, fun K h0 hK => absurd hK (by omega)⟩ pos hd
  | succ N ih =>
    intro m n b hm hs pos hd
    by_cases hcut : ∃ K, 0 < K ∧ K < m ∧ ContentCut b K
    · obtain ⟨K, h0, hKm, hK⟩ := hcut
      obtain ⟨b₁, b₂, _, _, m1, _, _, m2, fac⟩ := cut_factorization b hK pos
      obtain ⟨p1, p2⟩ := factor_pos (fac 1) pos
      have d1 : EhrhartCells.signedStretch b₁ 1 ∣ c₀ :=
        Nat.dvd_trans (by rw [fac 1]; exact Nat.dvd_mul_right _ _) hd
      have d2 : EhrhartCells.signedStretch b₂ 1 ∣ c₀ :=
        Nat.dvd_trans (by rw [fac 1]; exact Nat.dvd_mul_left _ _) hd
      obtain ⟨C₁, h₁⟩ := ih K n b₁ (by omega)
        (fun l hl => by rw [m1 l, if_neg (by omega)]) p1 d1
      obtain ⟨C₂, h₂⟩ := ih (m - K) n b₂ (by omega)
        (fun l hl => by rw [m2 l]; exact hs (l + K) (by omega)) p2 d2
      have hG : g (EhrhartCells.signedStretch b₁ 1) + g (EhrhartCells.signedStretch b₂ 1) ≤
          g (EhrhartCells.signedStretch b 1) := by
        rw [fac 1]
        exact hg _ _ p1 p2
      exact ⟨C₁ * C₂, growth_mul g fac hG h₁ h₂⟩
    · exact hirr n b m ⟨hs, fun K h0 hK hc => hcut ⟨K, h0, hK, hc⟩⟩ pos hd

/-- **Per-`c` reduction to cut-irreducible boundaries.** A growth bound on the cut-irreducible
boundaries whose LR coefficient divides `c₀` gives the same bound on every boundary with
LR coefficient `c₀`. -/
theorem reduce_at (g : Nat → Nat)
    (hg : ∀ c₁ c₂, 1 ≤ c₁ → 1 ≤ c₂ → g c₁ + g c₂ ≤ g (c₁ * c₂)) (c₀ : Nat)
    (hirr : ∀ (n : Nat) (b : PartitionBoundary n) (m : Nat), CutIrreducible b m →
      1 ≤ EhrhartCells.signedStretch b 1 → EhrhartCells.signedStretch b 1 ∣ c₀ →
        ∃ C : Nat, ∀ t, 1 ≤ t →
          EhrhartCells.signedStretch b t ≤ C * t ^ g (EhrhartCells.signedStretch b 1)) :
    ∀ (n : Nat) (b : PartitionBoundary n), EhrhartCells.signedStretch b 1 = c₀ → 1 ≤ c₀ →
      ∃ C : Nat, ∀ t, 1 ≤ t → EhrhartCells.signedStretch b t ≤ C * t ^ g c₀ := by
  intro n b base hc
  obtain ⟨C, hC⟩ := reduce_aux g hg c₀ hirr n n n b (Nat.le_refl n)
    (fun l hl => partD_of_ge _ (by omega)) (by omega) (by rw [base]; exact Nat.dvd_refl _)
  exact ⟨C, fun t ht => by rw [← base]; exact hC t ht⟩

/-- **Reduction to cut-irreducible boundaries.** -/
theorem reduce_to_irreducible (g : Nat → Nat)
    (hg : ∀ c₁ c₂, 1 ≤ c₁ → 1 ≤ c₂ → g c₁ + g c₂ ≤ g (c₁ * c₂))
    (hirr : ∀ (n : Nat) (b : PartitionBoundary n) (m : Nat), CutIrreducible b m →
      1 ≤ EhrhartCells.signedStretch b 1 →
        ∃ C : Nat, ∀ t, 1 ≤ t →
          EhrhartCells.signedStretch b t ≤ C * t ^ g (EhrhartCells.signedStretch b 1)) :
    ∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ EhrhartCells.signedStretch b 1 →
      ∃ C : Nat, ∀ t, 1 ≤ t →
        EhrhartCells.signedStretch b t ≤ C * t ^ g (EhrhartCells.signedStretch b 1) :=
  fun n b pos => reduce_at g hg (EhrhartCells.signedStretch b 1)
    (fun n' b' m' hI p _ => hirr n' b' m' hI p) n b rfl pos

/-- **KTT 3.3 from cut-irreducible boundaries.** If cut-irreducible boundaries satisfy a growth
bound `C · t^g(c)` with `g c₁ + g c₂ ≤ g (c₁ c₂)`, then for every `c ≥ 1` only finitely many
stretching functions occur with `c^ν_{λμ} = c`, uniformly in the rank. -/
theorem ktt33_of_irreducible (g : Nat → Nat)
    (hg : ∀ c₁ c₂, 1 ≤ c₁ → 1 ≤ c₂ → g c₁ + g c₂ ≤ g (c₁ * c₂))
    (hirr : ∀ (n : Nat) (b : PartitionBoundary n) (m : Nat), CutIrreducible b m →
      1 ≤ EhrhartCells.signedStretch b 1 →
        ∃ C : Nat, ∀ t, 1 ≤ t →
          EhrhartCells.signedStretch b t ≤ C * t ^ g (EhrhartCells.signedStretch b 1)) :
    ∀ c, 1 ≤ c → ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      EhrhartCells.signedStretch b 1 = c → ∃ F ∈ laws, ∀ t, EhrhartCells.signedStretch b t = F t :=
  LeanCycles.ktt33_iff_degree_bound.mpr ⟨g, fun n b pos => by
    obtain ⟨C, hC⟩ := reduce_to_irreducible g hg hirr n b pos
    exact ⟨C, 1, fun t ht => hC t ht⟩⟩

/-- `g c = A (c - 1)` satisfies the product condition. -/
theorem linear_superadditive (A : Nat) :
    ∀ c₁ c₂, 1 ≤ c₁ → 1 ≤ c₂ → A * (c₁ - 1) + A * (c₂ - 1) ≤ A * (c₁ * c₂ - 1) := by
  intro c₁ c₂ h₁ h₂
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left A (exp_le c₁ c₂ h₁ h₂)

end ArraysWindow

#check @ArraysWindow.CutIrreducible
#check @ArraysWindow.twoBlocks_finite_laws
#check @ArraysWindow.reduce_to_irreducible
#check @ArraysWindow.ktt33_of_irreducible
#print axioms ArraysWindow.twoBlocks_finite_laws
#print axioms ArraysWindow.reduce_to_irreducible
#print axioms ArraysWindow.ktt33_of_irreducible
#print axioms ArraysWindow.linear_superadditive
