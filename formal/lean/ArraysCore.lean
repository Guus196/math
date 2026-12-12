import ArraysReduceRows
import ArraysEndpoints

/-!
# The remaining core (day 12, `arrays`)

Combining the reductions (`ArraysReduceRows`: full cuts and row cuts, `ArraysFulton`: `c = 1`)
with the window family (`ArraysEndpoints.window_sharp_growth`: exponent `c - 1`; this family
contains every boundary with two-letter content and `c ≥ 1`), KTT 3.3 needs a growth bound only
on **core** boundaries:

* no full cut and no row cut strictly inside the support of `μ` (`CutRowIrreducible`);
* not a window boundary (`ContentWindow b j` fails for every `j`);
* `c^ν_{λμ} ≥ 2`.

* `ktt33_at_of_core`: KTT 3.3 at `c₀` from any uniform degree bound `D` on the core boundaries
  whose coefficient divides `c₀`;
* `ktt33_of_core`: KTT 3.3 for every `c` from a bound `C · t^(D (c - 1))` on all core
  boundaries.
-/

namespace ArraysWindow

open HiveFlowTransport (PartitionBoundary)

/-- **Core boundaries**: what the formal reductions of this directory leave open. -/
def CoreBoundary {n : Nat} (b : PartitionBoundary n) (m : Nat) : Prop :=
  CutRowIrreducible b m ∧ (∀ j, ¬ ContentWindow b j) ∧ 2 ≤ EhrhartCells.signedStretch b 1

/-- **KTT 3.3 at one value `c₀` from the core.** -/
theorem ktt33_at_of_core (c₀ : Nat) (hc₀ : 1 ≤ c₀) (D : Nat)
    (hcore : ∀ (n : Nat) (b : PartitionBoundary n) (m : Nat), CoreBoundary b m →
      EhrhartCells.signedStretch b 1 ∣ c₀ →
        ∃ C : Nat, ∀ t, 1 ≤ t → EhrhartCells.signedStretch b t ≤ C * t ^ D) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      EhrhartCells.signedStretch b 1 = c₀ →
        ∃ F ∈ laws, ∀ t : Nat, EhrhartCells.signedStretch b t = F t := by
  refine ktt33_at_of_cutrow_irreducible c₀ hc₀ (D + c₀) fun n b m hI two hd => ?_
  by_cases hw : ∃ j, ContentWindow b j
  · obtain ⟨j, hW⟩ := hw
    obtain ⟨C, hC⟩ := window_sharp_growth b hW (by omega)
    have hle : EhrhartCells.signedStretch b 1 ≤ c₀ := Nat.le_of_dvd hc₀ hd
    exact ⟨C, fun t ht => Nat.le_trans (hC t ht)
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_right ht (by omega)))⟩
  · obtain ⟨C, hC⟩ := hcore n b m ⟨hI, fun j hj => hw ⟨j, hj⟩, two⟩ hd
    exact ⟨C, fun t ht => Nat.le_trans (hC t ht)
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_right ht (by omega)))⟩

/-- **KTT 3.3 for every `c` from the core.** -/
theorem ktt33_of_core (D : Nat)
    (hcore : ∀ (n : Nat) (b : PartitionBoundary n) (m : Nat), CoreBoundary b m →
      ∃ C : Nat, ∀ t, 1 ≤ t →
        EhrhartCells.signedStretch b t ≤ C * t ^ (D * (EhrhartCells.signedStretch b 1 - 1))) :
    ∀ c, 1 ≤ c → ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      EhrhartCells.signedStretch b 1 = c → ∃ F ∈ laws, ∀ t, EhrhartCells.signedStretch b t = F t :=
  ktt33_of_cutrow_irreducible (fun c => (D + 1) * (c - 1)) (linear_superadditive (D + 1))
    fun n b m hI two => by
      show ∃ C : Nat, ∀ t, 1 ≤ t →
        EhrhartCells.signedStretch b t ≤ C * t ^ ((D + 1) * (EhrhartCells.signedStretch b 1 - 1))
      have e : (D + 1) * (EhrhartCells.signedStretch b 1 - 1) =
          D * (EhrhartCells.signedStretch b 1 - 1) + (EhrhartCells.signedStretch b 1 - 1) :=
        Nat.succ_mul D _
      by_cases hw : ∃ j, ContentWindow b j
      · obtain ⟨j, hW⟩ := hw
        obtain ⟨C, hC⟩ := window_sharp_growth b hW (by omega)
        exact ⟨C, fun t ht => Nat.le_trans (hC t ht)
          (Nat.mul_le_mul_left C (Nat.pow_le_pow_right ht (by omega)))⟩
      · obtain ⟨C, hC⟩ := hcore n b m ⟨hI, fun j hj => hw ⟨j, hj⟩, two⟩
        exact ⟨C, fun t ht => Nat.le_trans (hC t ht)
          (Nat.mul_le_mul_left C (Nat.pow_le_pow_right ht (by omega)))⟩

end ArraysWindow

#check @ArraysWindow.CoreBoundary
#check @ArraysWindow.ContentWindow
#check @ArraysWindow.ktt33_at_of_core
#check @ArraysWindow.ktt33_of_core
#print axioms ArraysWindow.ktt33_at_of_core
#print axioms ArraysWindow.ktt33_of_core
