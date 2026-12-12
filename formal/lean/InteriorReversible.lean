import InteriorDegree

/-! Reversible moves at one relatively interior hive generate every direction.
The one-sided shortcut theorem and the signed split are from PlaneThree. -/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

open GrowthBary (FlatOn InSpan inSpan_add inSpan_neg inSpan_congr)

theorem rev_length (c : Cycle n) : c.rev.length = c.length := by
  induction c using Quotient.inductionOn with
  | _ board => rfl

theorem rev_flat {h : Height} {c : Cycle n} (fix : FlatOn n h c.increment) :
    FlatOn n h c.rev.increment := by
  intro e dom flat
  have zero := fix e dom flat
  rw [c.increment_rev]
  simp only [rh, slack] at zero ⊢
  omega

theorem reversible_split {h : Height} (feas : Feasible n h)
    (fixed : ∀ a : Cycle n, Secure h a → FlatOn n h a.increment)
    (c : Cycle n) (fix : FlatOn n h c.increment) (no : ¬ Secure h c) :
    ∃ a b : Cycle n, a.length < c.length ∧ b.length < c.length ∧
      FlatOn n h a.increment ∧ FlatOn n h b.increment ∧
      ∀ p, c.increment p = a.increment p + b.increment p := by
  have pres : Preserving h c := fun e dom flat => by rw [fix e dom flat]; omega
  obtain ⟨a, b, sa, sb, pa, sum⟩ := LeanPlane.split_preserving_left feas c pres no
  have fa := (LeanPlane.secure_sums_of_fixed_flats feas fixed a pa).1
  refine ⟨a, b, sa, sb, fa, ?_, sum⟩
  intro e dom flat
  have eq := fix e dom flat
  rw [funext sum, GrowthBary.rh_add, fa e dom flat, Int.zero_add] at eq
  exact eq

/-- Shortening both orientations gives simultaneous reversibility, even
    when a full step in either sign can hit a slack-one rhombus. -/
theorem reversible_closure {h : Height} (feas : Feasible n h)
    (fixed : ∀ a : Cycle n, Secure h a → FlatOn n h a.increment)
    {P : Height → Prop}
    (add : ∀ {u v}, P u → P v → P (fun p => u p + v p))
    (neg : ∀ {u}, P u → P (fun p => -u p))
    (base : ∀ a : Cycle n, Secure h a → Secure h a.rev → P a.increment)
    (c : Cycle n) (fix : FlatOn n h c.increment) : P c.increment := by
  by_cases forward : Secure h c
  · by_cases backward : Secure h c.rev
    · exact base c forward backward
    · obtain ⟨a, b, sa, sb, fa, fb, sum⟩ := reversible_split feas fixed c.rev (rev_flat fix) backward
      have left := reversible_closure feas fixed add neg base a fa
      have right := reversible_closure feas fixed add neg base b fb
      have eq : c.increment = fun p => -(a.increment p + b.increment p) := by
        funext p
        rw [← sum p, c.increment_rev, Int.neg_neg]
      rw [eq]
      exact neg (add left right)
  · obtain ⟨a, b, sa, sb, fa, fb, sum⟩ := reversible_split feas fixed c fix forward
    have left := reversible_closure feas fixed add neg base a fa
    have right := reversible_closure feas fixed add neg base b fb
    rw [funext sum]
    exact add left right
termination_by c.length
decreasing_by all_goals simp_wf; simp only [rev_length] at *; assumption

theorem span_reversible {t : Nat} {S : Fiber n (boundaryHeight b) t} (inner : RelInterior b S)
    (X : Fiber n (boundaryHeight b) 1) (ws : List Height)
    (flat : ∀ w ∈ ws, FlatOn n S.val w)
    (carry : ∀ a : Cycle n, Secure S.val a → Secure S.val a.rev → InSpan ws a.increment)
    (s : Nat) (Y : Fiber n (boundaryHeight b) s) :
    InSpan ws (fun p => Y.val p - (s : Int) * X.val p) := by
  have fixed := GrowthBary.fix_of_relInterior inner
  exact GrowthBary.span_of_secure (boundaryHeight_rim b) X S.property.1 ws
    (fun e dom zero => inner e dom zero 1 X) flat
    (fun c secure => reversible_closure S.property.1 fixed (P := InSpan ws) inSpan_add
      inSpan_neg carry c (fixed c secure)) s Y

/-- Any collection of points of the same fibre containing at least one
    representative of each reversible direction through S spans the
    full dimension, after subtracting S. -/
theorem reversible_rank (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d)
    {t : Nat} {S : Fiber n (boundaryHeight b) t} (inner : RelInterior b S)
    (xs : List (Fiber n (boundaryHeight b) t))
    (cover : ∀ a : Cycle n, Secure S.val a → Secure S.val a.rev →
      ∃ y ∈ xs, y.val = (fun p => S.val p + a.increment p) ∨
        y.val = (fun p => S.val p + a.rev.increment p)) :
    d ≤ xs.length := by
  obtain ⟨X⟩ := LeanCycles.base_hive (count_fiber b 1) pos
  let ws := xs.map fun y p => y.val p - S.val p
  have flat : ∀ w ∈ ws, FlatOn n S.val w := by
    intro w hw
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hw
    intro e dom zero
    rw [GrowthBary.rh_sub, inner e dom zero t y, zero, Int.sub_zero]
  have carry : ∀ a : Cycle n, Secure S.val a → Secure S.val a.rev → InSpan ws a.increment := by
    intro a f r
    obtain ⟨y, hy, eq⟩ := cover a f r
    have mem : InSpan ws (fun p => y.val p - S.val p) :=
      GrowthBary.inSpan_mem (List.mem_map.mpr ⟨y, hy, rfl⟩)
    rcases eq with eq | eq
    · rw [eq] at mem
      exact inSpan_congr (fun p => by dsimp only; omega) mem
    · rw [eq, a.increment_rev] at mem
      exact inSpan_congr (fun p => by dsimp only; omega) (inSpan_neg mem)
  have bound := degree.2 _ (degree_of_span pos ws X.val (span_reversible inner X ws flat carry))
  simpa only [ws, List.length_map] using bound

end InteriorLR

#print axioms InteriorLR.reversible_closure
#print axioms InteriorLR.reversible_rank
