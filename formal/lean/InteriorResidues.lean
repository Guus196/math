import InteriorShell

/-!
Two distinct simple cycle increments with identical coordinate residues
modulo q≥2 have opposite signs. Thus a single residue class accounts for
at most one reversible direction at any integral hive.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}


private theorem realized (board : BoardCycle n) :
    board.val.Realizes (Cycle.ofBoard board).increment := by
  have flow : LocalThroughputs n board.val board.val.subdivide.increment := by
    intro seg src dst
    rw [← board.val.suppress_subdivide, board.val.subdivide.suppression_flux]
    exact board.val.subdivide.canonical_throughputs n seg src dst
  intro seg
  have ext := finite_extension board.property flow seg
  let y := extendHeight n board.val.subdivide.increment
  let z := board.val.subdivide.increment (0,0)
  change y seg.dst - z - (y seg.src - z) = board.val.flux seg
  change y seg.dst - y seg.src = board.val.flux seg at ext
  omega

theorem cycle_range (a : Cycle n) (p q : Pt) :
    a.increment p - a.increment q ≤ 1 := by
  induction a using Quotient.inductionOn with
  | _ board =>
    obtain ⟨m, u, norm, _⟩ := board.val.normalized_bits (realized board)
    change (Cycle.ofBoard board).increment p - (Cycle.ofBoard board).increment q ≤ 1
    rw [norm, norm]
    cases u p <;> cases u q <;> simp only [bit, Bool.false_eq_true, not_false_eq_true,
      ↓reduceIte] <;> omega

theorem cycle_unit (a : Cycle n) (p : Pt) : -1 ≤ a.increment p ∧ a.increment p ≤ 1 := by
  have left := cycle_range a (0,0) p
  have right := cycle_range a p (0,0)
  have anchor := a.increment_boundary (p := (0,0)) (by simp [Interior])
  omega

theorem nonunit_mod {q : Nat} (hq : 2 ≤ q) {x y : Int} (dvd : (q : Int) ∣ x - y) :
    x = y ∨ x + 2 ≤ y ∨ y + 2 ≤ x := by
  by_cases small : (x - y).natAbs < (q : Int).natAbs
  · have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd small
    omega
  · rw [Int.natAbs_ofNat] at small
    omega

theorem cycle_mod {q : Nat} (hq : 2 ≤ q) (a c : Cycle n)
    (cong : ∀ p : Pt, (q : Int) ∣ a.increment p - c.increment p) :
    a = c ∨ a = c.rev := by
  by_cases eq : a.increment = c.increment
  · exact Or.inl (Cycle.increment_injective eq)
  obtain ⟨p, ne⟩ : ∃ p, a.increment p ≠ c.increment p := by
    apply Classical.byContradiction
    intro none
    exact eq (funext fun p => Classical.byContradiction fun no => none ⟨p, no⟩)
  right
  apply Cycle.increment_injective
  rw [c.increment_rev]
  funext z
  have hp := nonunit_mod hq (cong p)
  have hz := nonunit_mod hq (cong z)
  have ap := cycle_unit a p
  have cp := cycle_unit c p
  have az := cycle_unit a z
  have cz := cycle_unit c z
  have apz := cycle_range a p z
  have azp := cycle_range a z p
  have cpz := cycle_range c p z
  have czp := cycle_range c z p
  omega

variable {t q : Nat} {R : Fiber n (boundaryHeight b) t → Prop}

def OneResidue (q : Nat) (R : Fiber n (boundaryHeight b) t → Prop) : Prop :=
  ∀ x y, R x → R y → ∀ p : Pt, (q : Int) ∣ x.val p - y.val p

theorem one_residue_rank (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d)
    {S : Fiber n (boundaryHeight b) t} (inner : RelInterior b S)
    (hq : 2 ≤ q) (one : OneResidue q R) (xs : List (Fiber n (boundaryHeight b) t))
    (cover : ∀ a : Cycle n, Secure S.val a → Secure S.val a.rev →
      ∃ y, (R y ∨ y ∈ xs) ∧ (y.val = (fun p => S.val p + a.increment p) ∨
        y.val = (fun p => S.val p + a.rev.increment p))) :
    d ≤ xs.length + 1 := by
  have help : ∃ w : Fiber n (boundaryHeight b) t,
      ∀ a : Cycle n, ∀ x, R x → x.val = (fun p => S.val p + a.increment p) →
        w.val = (fun p => S.val p + a.increment p) ∨
        w.val = (fun p => S.val p + a.rev.increment p) := by
    by_cases has : ∃ w, R w ∧ ∃ c : Cycle n, w.val = (fun p => S.val p + c.increment p)
    · obtain ⟨w, hw, c, wc⟩ := has
      refine ⟨w, fun a x hx xa => ?_⟩
      have cong (p : Pt) : (q : Int) ∣ c.increment p - a.increment p := by
        have h := one w x hw hx p
        rw [wc, xa] at h
        rwa [show c.increment p - a.increment p =
          S.val p + c.increment p - (S.val p + a.increment p) by omega]
      rcases cycle_mod hq c a cong with rfl | eq
      · exact Or.inl wc
      · exact Or.inr (by rw [wc, eq])
    · exact ⟨S, fun a x hx eq => absurd ⟨x, hx, a, eq⟩ has⟩
  obtain ⟨w, hw⟩ := help
  apply reversible_rank pos degree inner (w :: xs)
  intro a f r
  obtain ⟨y, mem, eq⟩ := cover a f r
  rcases mem with hy | hy
  · refine ⟨w, List.mem_cons_self, ?_⟩
    rcases eq with eq | eq
    · exact hw a y hy eq
    · have h := hw a.rev y hy eq
      rw [a.rev_rev] at h
      exact h.symm
  · exact ⟨y, List.mem_cons_of_mem _ hy, eq⟩

open Classical in
theorem lower_outside (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d)
    {S : Fiber n (boundaryHeight b) t} (inner : RelInterior b S)
    (hq : 2 ≤ q) (one : OneResidue q R)
    {F : Height → Int} (add : Additive F)
    (inj : ∀ x y : Fiber n (boundaryHeight b) t, F x.val = F y.val → x = y)
    {xs : List (Fiber n (boundaryHeight b) t)} (all : ∀ y, y ∈ xs) :
    (d : Int) ≤ (xs.map fun y => hit (F y.val < F S.val ∧ ¬ R y)).sum + 1 := by
  let Q := fun y : Fiber n (boundaryHeight b) t => F y.val < F S.val ∧ ¬ R y
  rw [← filter_length_hits Q]
  have yes (x : Fiber n (boundaryHeight b) t) (lt : F x.val < F S.val) :
      R x ∨ x ∈ xs.filter (fun y => @decide (Q y) (Classical.propDecidable (Q y))) := by
    by_cases h : R x
    · exact Or.inl h
    · exact Or.inr (List.mem_filter.mpr ⟨all x, by simpa [Q] using (And.intro lt h)⟩)
  rw [← Int.natCast_one, ← Int.natCast_add]
  apply Int.ofNat_le.mpr
  apply one_residue_rank pos degree inner hq one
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
  · exact ⟨x, yes x lt, Or.inl eqx⟩
  · exact ⟨y, yes y (by omega), Or.inr eqy⟩

end InteriorLR

#print axioms InteriorLR.cycle_mod
#print axioms InteriorLR.one_residue_rank
#print axioms InteriorLR.lower_outside
