import InteriorTerminal

/-!
Sharp control on each side of an interior point after deleting a
translated LR section. The argument uses reversible hive cycles.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Shift
open GrowthBary (InSpan inSpan_mem inSpan_congr inSpan_mono)
variable {b' : PartitionBoundary n} {s t : Nat} {A : Height}
  {F : Height → Int} {S : Fiber n (boundaryHeight b) t}

theorem rerim_diff {h h' : Height} (old : HasPartitionBoundary h b)
    (new : HasPartitionBoundary h' b) (X Y : Fiber n h s) (p : Pt) :
    (rerim old new X).val p - (rerim old new Y).val p = X.val p - Y.val p := by
  by_cases inside : Interior n p
  · have dom : Inside n p := by unfold Interior at inside; unfold Inside; omega
    rw [rerim_label old new X dom, rerim_label old new Y dom]
    omega
  · rw [(rerim old new X).property.2 p inside, (rerim old new Y).property.2 p inside,
      X.property.2 p inside, Y.property.2 p inside, Int.sub_self, Int.sub_self]

theorem section_diff (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    {X Y : Fiber n (boundaryHeight b) t}
    (hx : Holds (n := n) A t X.val) (hy : Holds (n := n) A t Y.val) :
    Displacement b' (fun p => X.val p - Y.val p) := by
  obtain ⟨U, hU⟩ := (sectionEquiv ok t (b := b)).surjective ⟨X,hx⟩
  obtain ⟨V, hV⟩ := (sectionEquiv ok t (b := b)).surjective ⟨Y,hy⟩
  refine ⟨t, rerim rim (boundaryHeight_rim b') U, rerim rim (boundaryHeight_rim b') V, fun p => ?_⟩
  rw [rerim_diff]
  have x := congrArg (fun Z : Section b A t => Z.val.val p) hU
  have y := congrArg (fun Z : Section b A t => Z.val.val p) hV
  change U.val p + (t : Int)*A p = X.val p at x
  change V.val p + (t : Int)*A p = Y.val p at y
  dsimp only
  omega

/-- All the heights on either open side of S span the d directions.
    The second spanning list can be arbitrary, including off-plane vectors. -/
theorem rank_below (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d)
    (inner : RelInterior b S) (add : Additive F)
    (inj : ∀ x y : Fiber n (boundaryHeight b) t, F x.val = F y.val → x = y)
    (ws : List Height)
    (span : ∀ x : Fiber n (boundaryHeight b) t, F x.val < F S.val →
      InSpan ws (fun p => x.val p - S.val p)) : d ≤ ws.length := by
  classical
  obtain ⟨X⟩ := LeanCycles.base_hive (count_fiber b 1) pos
  obtain ⟨xs, _, all, _⟩ := count_fiber b t
  let ys := xs.filter (fun y => decide (F y.val < F S.val))
  let vs := ys.map (fun y p => y.val p - S.val p)
  have carry (x : Fiber n (boundaryHeight b) t) (lt : F x.val < F S.val) :
      InSpan vs (fun p => x.val p - S.val p) :=
    inSpan_mem (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨all x, by simpa using lt⟩, rfl⟩)
  have flat : ∀ v ∈ vs, GrowthBary.FlatOn n S.val v := by
    intro v hv
    obtain ⟨Y, _, rfl⟩ := List.mem_map.mp hv
    exact Displacement.flat (v := fun p => Y.val p - S.val p) ⟨t,Y,S,fun _ => rfl⟩ inner
  have steps : ∀ a : Cycle n, Secure S.val a → Secure S.val a.rev → InSpan vs a.increment := by
    intro a f r
    obtain ⟨x, eqx⟩ := (secure_iff_fiber_neighbor S a).mp f
    obtain ⟨y, eqy⟩ := (secure_iff_fiber_neighbor S a.rev).mp r
    have sum : F x.val + F y.val = F S.val + F S.val := by
      rw [← add, ← add, eqx, eqy, a.increment_rev]
      apply congrArg F
      funext p
      dsimp only
      omega
    have ne : F x.val ≠ F y.val := by
      intro same
      have eq := congrArg Subtype.val (inj x y same)
      rw [eqx, eqy] at eq
      apply a.rev_ne
      apply Cycle.increment_injective
      funext p
      have atp := congrFun eq p
      omega
    by_cases lt : F x.val < F S.val
    · refine inSpan_congr (fun p => ?_) (carry x lt)
      dsimp only
      rw [eqx]
      dsimp only
      omega
    · refine inSpan_congr (fun p => ?_) (GrowthBary.inSpan_neg (carry y (by omega)))
      dsimp only
      rw [eqy, a.increment_rev]
      dsimp only
      omega
  have sub : ∀ v ∈ vs, InSpan ws v := by
    intro v hv
    obtain ⟨Y, hy, rfl⟩ := List.mem_map.mp hv
    exact span Y (of_decide_eq_true (List.mem_filter.mp hy).2)
  exact degree.2 _ (degree_of_span pos ws X.val (fun s Y =>
    inSpan_mono sub (span_reversible inner X vs flat steps s Y)))

open Classical in
theorem below_mod (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d)
    (inner : RelInterior b S) (add : Additive F)
    (inj : ∀ x y : Fiber n (boundaryHeight b) t, F x.val = F y.val → x = y)
    (R : Fiber n (boundaryHeight b) t → Prop) (ws : List Height)
    (span : ∀ x, R x → InSpan ws (fun p => x.val p - S.val p))
    {xs : List (Fiber n (boundaryHeight b) t)} (all : ∀ y, y ∈ xs) :
    (d : Int) ≤ (xs.map fun y => hit (F y.val < F S.val ∧ ¬R y)).sum + ws.length := by
  let Q := fun x : Fiber n (boundaryHeight b) t => F x.val < F S.val ∧ ¬R x
  let ys := xs.filter (fun y => @decide (Q y) (Classical.propDecidable _))
  let vs := ys.map (fun y p => y.val p - S.val p)
  rw [← filter_length_hits Q, ← Int.natCast_add]
  apply Int.ofNat_le.mpr
  have eq : (vs ++ ws).length = ys.length + ws.length := by simp only [vs, List.length_append, List.length_map]
  change d ≤ ys.length + ws.length
  rw [← eq]
  apply rank_below pos degree inner add inj
  intro x lt
  by_cases hx : R x
  · exact inSpan_mono (fun _ m => inSpan_mem (List.mem_append.mpr (.inr m))) (span x hx)
  · have inside : x ∈ ys := List.mem_filter.mpr ⟨all x, by simpa [Q] using (And.intro lt hx)⟩
    exact inSpan_mem (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x, inside, rfl⟩)))

/-- A tie-breaking additive functional that respects the ordering
    given by any specified additive functional. -/
theorem refine_order (b : PartitionBoundary n) (t : Nat) (G : Height → Int) (lin : Additive G) :
    ∃ F : Height → Int, Additive F ∧
      (∀ x y : Fiber n (boundaryHeight b) t, F x.val = F y.val → x = y) ∧
      ∀ x y : Fiber n (boundaryHeight b) t, G x.val < G y.val → F x.val < F y.val := by
  obtain ⟨L, add, inj⟩ := separate_fiber b t
  obtain ⟨xs, _, all, _⟩ := count_fiber b t
  obtain ⟨m, _, bound⟩ := exists_uniform_bound xs (fun x => (L x.val).natAbs) 0
  let a := (m : Int) + m
  let F (v : Height) := a * G v + L v
  have order (x y : Fiber n (boundaryHeight b) t) (lt : G x.val < G y.val) : F x.val < F y.val := by
    have := bound x (all x)
    have := bound y (all y)
    have h := Int.mul_le_mul_of_nonneg_left (show G x.val + 1 ≤ G y.val by omega)
      (show 0 ≤ a by dsimp [a]; omega)
    rw [Int.mul_add, Int.mul_one] at h
    dsimp only [F, a] at h ⊢
    omega
  refine ⟨F, ?_, ?_, order⟩
  · intro x y
    dsimp only [F]
    rw [lin, add, Int.mul_add]
    omega
  · intro x y same
    have eq : G x.val = G y.val := by
      by_cases forward : G x.val < G y.val
      · have := order x y forward
        omega
      by_cases back : G y.val < G x.val
      · have := order y x back
        omega
      omega
    dsimp only [F] at same
    rw [eq] at same
    exact inj x y (by omega)

end Shift
end InteriorLR

#print axioms InteriorLR.Shift.section_diff
#print axioms InteriorLR.Shift.rank_below
#print axioms InteriorLR.Shift.below_mod
#print axioms InteriorLR.Shift.refine_order
