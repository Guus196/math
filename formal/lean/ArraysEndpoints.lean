import ArraysBridge
import SharpTwoRow

/-!
# Endpoints for the window family (day 12, `arrays`)

`ArraysWindow.ContentWindow b j`: `j + 2 ≤ n` and the content `μ` of `b` equals the depth
profile of `ν/λ` at every letter index `l < n` outside `{j, j+1}`. No bound on the rank, on
the number of nonzero parts of `μ`, or on the shape.

* `window_finite_laws`: KTT Conjecture 3.3 for the window family, uniformly in the rank.
* `window_sharp_growth`: `c^{tν}_{tλ,tμ} ≤ C · t^(c-1)` for `t ≥ 1`.
* `window_degree_bound`: the right-hand side of `LeanCycles.ktt33_iff_degree_bound`
  restricted to the window family, with `g(c) = c - 1`.

All three reduce to the two-letter results of overnight/lean-uniform and overnight/lean-sharp
through `ArraysWindow.window_reduction`.
-/

namespace ArraysWindow

open HiveFlowTransport (PartitionBoundary)

/-- **KTT 3.3 for the window family, all ranks.** -/
theorem window_finite_laws (c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n) (j : Nat),
      ContentWindow b j → EhrhartCells.signedStretch b 1 = c →
        ∃ F ∈ laws, ∀ t : Nat, EhrhartCells.signedStretch b t = F t := by
  obtain ⟨laws, hl⟩ := LeanUniform.two_letter_finite_laws c hc
  refine ⟨laws, fun n b j hW base => ?_⟩
  obtain ⟨b', hmu, heq⟩ := window_reduction b hW (by omega)
  obtain ⟨F, hF, law⟩ := hl n b' hmu (by rw [← heq 1]; exact base)
  exact ⟨F, hF, fun t => by rw [heq t]; exact law t⟩

/-- **Sharp growth for the window family.** -/
theorem window_sharp_growth {n : Nat} (b : PartitionBoundary n) {j : Nat}
    (hW : ContentWindow b j) (pos : 1 ≤ EhrhartCells.signedStretch b 1) :
    ∃ C : Nat, ∀ t : Nat, 1 ≤ t →
      EhrhartCells.signedStretch b t ≤ C * t ^ (EhrhartCells.signedStretch b 1 - 1) := by
  obtain ⟨b', hmu, heq⟩ := window_reduction b hW pos
  have pos' : 1 ≤ EhrhartCells.signedStretch b' 1 := by rw [← heq 1]; exact pos
  obtain ⟨C, hC⟩ := LeanUniform.two_letter_sharp_growth b' hmu pos'
  refine ⟨C, fun t ht => ?_⟩
  rw [heq t, heq 1]
  exact hC t ht

/-- **Degree bound `g(c) = c - 1` on the window family**, in the form of the right-hand
side of `LeanCycles.ktt33_iff_degree_bound`. -/
theorem window_degree_bound :
    ∀ (n : Nat) (b : PartitionBoundary n) (j : Nat), ContentWindow b j →
      1 ≤ EhrhartCells.signedStretch b 1 →
        ∃ C M : Nat, ∀ t, M ≤ t →
          EhrhartCells.signedStretch b t ≤ C * t ^ (EhrhartCells.signedStretch b 1 - 1) := by
  intro n b j hW pos
  obtain ⟨C, hC⟩ := window_sharp_growth b hW pos
  exact ⟨C, 1, fun t ht => hC t ht⟩

end ArraysWindow

#check @ArraysWindow.ContentWindow
#check @ArraysWindow.depthProfile
#check @ArraysWindow.depthEnd
#check @ArraysWindow.window_bijection
#check @ArraysWindow.window_reduction
#check @ArraysWindow.window_finite_laws
#check @ArraysWindow.window_sharp_growth
#check @ArraysWindow.window_degree_bound
#print axioms ArraysWindow.window_bijection
#print axioms ArraysWindow.window_reduction
#print axioms ArraysWindow.window_finite_laws
#print axioms ArraysWindow.window_sharp_growth
#print axioms ArraysWindow.window_degree_bound
