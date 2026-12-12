import Std

namespace KTT.Cycles

/-- Count the directed edges of a list absent from the parent cycle. -/
def absent {Edge : Type} (used : Edge → Bool) : List Edge → Nat
  | [] => 0
  | e :: es => (if used e then 0 else 1) + absent used es

theorem absent_both {Edge : Type} (used : Edge → Bool) (flip : Edge → Edge)
    (oriented : ∀ e, used e = true → used (flip e) = false) (edges : List Edge) :
    edges.length ≤ absent used edges + absent used (edges.map flip) := by
  induction edges with
  | nil => simp [absent]
  | cons e es ih =>
    cases h : used e with
    | true => simp [absent, h, oriented e h] at *; omega
    | false =>
      cases h' : used (flip e) <;> simp [absent, h, h'] at * <;> omega

/-- The nonreversal counting argument in Appendix A, with a variable
shortcut budget. Edge order cannot affect either of the two counts. -/
theorem incompatible_reverse {Edge : Type} (used : Edge → Bool) (flip : Edge → Edge)
    (oriented : ∀ e, used e = true → used (flip e) = false) (edges : List Edge)
    (budget : Nat) (girth : 2*budget < edges.length) (h₁ : absent used edges ≤ budget) :
    ¬ absent used (edges.map flip) ≤ budget := by
  have hh := absent_both used flip oriented edges
  omega

/-- The shorter-cycle induction with all its combinatorial inputs exposed.
Use the subtype of preserving proper cycles as Cycle. -/
theorem secure_of_shortening {Cycle : Type} (length : Cycle → Nat)
    (secure : Cycle → Prop) (rev : Cycle → Cycle)
    (uniquePair : ∀ a b, secure a → secure b → a = b ∨ a = rev b)
    (shorten : ∀ c, ¬ secure c → ∃ a b,
      length a < length c ∧ length b < length c ∧ a ≠ b ∧ a ≠ rev b) :
    ∀ c, secure c := by
  intro c
  generalize he : length c = n
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    apply Classical.byContradiction
    intro hn
    obtain ⟨a,b,ha,hb,hab,hr⟩ := shorten c hn
    rw [he] at ha hb
    rcases uniquePair a b (ih _ ha a rfl) (ih _ hb b rfl) with h | h
    · exact hab h
    · exact hr h

#print axioms incompatible_reverse
#print axioms secure_of_shortening
end KTT.Cycles
