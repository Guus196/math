import ArraysReduce
import BaryCore

/-!
# The reduction with the `c = 1` blocks removed (day 12, `arrays`)

`GrowthBary.fulton_all_ranks` (day12/growth, imported unchanged) says that `c = 1` forces
`f ≡ 1` in every rank. With it, the hypotheses of the reductions in `ArraysReduce` are needed
only for cut-irreducible boundaries with `c ≥ 2`:

* `ktt33_at_of_irreducible`: KTT 3.3 at a single value `c₀` follows from **any** uniform degree
  bound `D` for the cut-irreducible boundaries whose LR coefficient is a divisor `≥ 2` of `c₀`
  (for prime `c₀`: only those with coefficient exactly `c₀`);
* `ktt33_of_irreducible_two`: KTT 3.3 for every `c` from a growth bound `C · t^g(c)` on the
  cut-irreducible boundaries with `c ≥ 2`, for any `g` with `g c₁ + g c₂ ≤ g (c₁ c₂)`.
-/

namespace ArraysWindow

open HiveFlowTransport (PartitionBoundary)
open SchurBridge (partD partD_of_ge)

theorem one_le_pow_of {t : Nat} (ht : 1 ≤ t) (k : Nat) : 1 ≤ t ^ k := by
  induction k with
  | zero => rw [Nat.pow_zero]; exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ]
    calc 1 = 1 * 1 := rfl
      _ ≤ t ^ k * t := Nat.mul_le_mul ih ht

/-- Fulton/KTW in every rank, in the form used here (`GrowthBary.fulton_all_ranks`). -/
theorem stretch_eq_one {n : Nat} (b : PartitionBoundary n)
    (h : EhrhartCells.signedStretch b 1 = 1) (t : Nat) : EhrhartCells.signedStretch b t = 1 :=
  GrowthBary.fulton_all_ranks b ((LeanPlane.stretch_one b).symm.trans h) t

/-- **KTT 3.3 at one value `c₀`, reduced to cut-irreducible boundaries with `2 ≤ c ∣ c₀`.** -/
theorem ktt33_at_of_irreducible (c₀ : Nat) (hc₀ : 1 ≤ c₀) (D : Nat)
    (hirr : ∀ (n : Nat) (b : PartitionBoundary n) (m : Nat), CutIrreducible b m →
      2 ≤ EhrhartCells.signedStretch b 1 → EhrhartCells.signedStretch b 1 ∣ c₀ →
        ∃ C : Nat, ∀ t, 1 ≤ t → EhrhartCells.signedStretch b t ≤ C * t ^ D) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      EhrhartCells.signedStretch b 1 = c₀ →
        ∃ F ∈ laws, ∀ t : Nat, EhrhartCells.signedStretch b t = F t := by
  have hirr' : ∀ (n : Nat) (b : PartitionBoundary n) (m : Nat), CutIrreducible b m →
      1 ≤ EhrhartCells.signedStretch b 1 → EhrhartCells.signedStretch b 1 ∣ c₀ →
        ∃ C : Nat, ∀ t, 1 ≤ t →
          EhrhartCells.signedStretch b t ≤ C * t ^ (D * (EhrhartCells.signedStretch b 1 - 1)) := by
    intro n b m hI pos hd
    by_cases h1 : EhrhartCells.signedStretch b 1 = 1
    · refine ⟨1, fun t ht => ?_⟩
      rw [stretch_eq_one b h1 t, Nat.one_mul]
      exact one_le_pow_of ht _
    · obtain ⟨C, hC⟩ := hirr n b m hI (by omega) hd
      have hD : D ≤ D * (EhrhartCells.signedStretch b 1 - 1) := by
        have : 1 ≤ EhrhartCells.signedStretch b 1 - 1 := by omega
        calc D = D * 1 := (Nat.mul_one D).symm
          _ ≤ D * (EhrhartCells.signedStretch b 1 - 1) := Nat.mul_le_mul_left D this
      exact ⟨C, fun t ht =>
        Nat.le_trans (hC t ht) (Nat.mul_le_mul_left C (Nat.pow_le_pow_right ht hD))⟩
  obtain ⟨laws, hl⟩ := LeanCycles.lr_finite_laws_bounded_degree (D * (c₀ - 1)) c₀ hc₀
  refine ⟨laws, fun n b base => hl n b base ?_⟩
  obtain ⟨C, hC⟩ := reduce_at (fun c => D * (c - 1)) (linear_superadditive D) c₀ hirr' n b
    base hc₀
  exact ⟨C, 1, fun t ht => hC t ht⟩

/-- **KTT 3.3 from cut-irreducible boundaries with `c ≥ 2`.** -/
theorem ktt33_of_irreducible_two (g : Nat → Nat)
    (hg : ∀ c₁ c₂, 1 ≤ c₁ → 1 ≤ c₂ → g c₁ + g c₂ ≤ g (c₁ * c₂))
    (hirr : ∀ (n : Nat) (b : PartitionBoundary n) (m : Nat), CutIrreducible b m →
      2 ≤ EhrhartCells.signedStretch b 1 →
        ∃ C : Nat, ∀ t, 1 ≤ t →
          EhrhartCells.signedStretch b t ≤ C * t ^ g (EhrhartCells.signedStretch b 1)) :
    ∀ c, 1 ≤ c → ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      EhrhartCells.signedStretch b 1 = c → ∃ F ∈ laws, ∀ t, EhrhartCells.signedStretch b t = F t :=
  ktt33_of_irreducible g hg fun n b m hI pos => by
    by_cases h1 : EhrhartCells.signedStretch b 1 = 1
    · exact ⟨1, fun t ht => by rw [stretch_eq_one b h1 t, Nat.one_mul]; exact one_le_pow_of ht _⟩
    · exact hirr n b m hI (by omega)

end ArraysWindow

#check @ArraysWindow.reduce_at
#check @ArraysWindow.ktt33_at_of_irreducible
#check @ArraysWindow.ktt33_of_irreducible_two
#print axioms ArraysWindow.reduce_at
#print axioms ArraysWindow.stretch_eq_one
#print axioms ArraysWindow.ktt33_at_of_irreducible
#print axioms ArraysWindow.ktt33_of_irreducible_two
