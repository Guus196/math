import InteriorRim

/-! Minimize the maximum total base slack while keeping rank and degree.
    Both positive and interior counts can only decrease. Any feasible
    subhive with a nonzero slack now has to cost at least one degree.
    This includes patterns that are present in every base hive. -/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Shift
variable {b' : PartitionBoundary n} {s t : Nat} {A : Height}

def Nontrivial (n : Nat) (A : Height) : Prop :=
  ∃ e, DomainRhombus (Inside n) e ∧ 0 < rh A e

open Classical in
noncomputable def mass (n : Nat) (H : Height) : Nat :=
  ((LeanCycles.gridSegments n).map (fun e =>
    if DomainRhombus (Inside n) e then (rh H e).toNat else 0)).sum

def Cap (b : PartitionBoundary n) (M : Nat) : Prop :=
  ∀ X : Fiber n (boundaryHeight b) 1, mass n X.val ≤ M

theorem bounded (b : PartitionBoundary n) : ∃ M, Cap b M := by
  obtain ⟨xs, _, all, _⟩ := count_fiber b 1
  obtain ⟨M, _, h⟩ := exists_uniform_bound xs (fun x => mass n x.val) 0
  exact ⟨M, fun x => Nat.le_of_lt (h x (all x))⟩

theorem sum_lt {α : Type} (f g : α → Nat) (le : ∀ a, f a ≤ g a)
    (xs : List α) {a : α} (ha : a ∈ xs) (lt : f a < g a) :
    (xs.map f).sum < (xs.map g).sum := by
  have weak (ys : List α) : (ys.map f).sum ≤ (ys.map g).sum := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons y ys ih => exact Nat.add_le_add (le y) ih
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | m
    · exact Nat.add_lt_add_of_lt_of_le lt (weak _)
    · exact Nat.add_lt_add_of_le_of_lt (le _) (ih m)

theorem mass_drop (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    (nz : Nontrivial n A) (X : Fiber n (boundaryHeight b') 1) :
    mass n X.val < mass n (liftHive ok rim X).val := by
  classical
  obtain ⟨e, dom, openRow⟩ := nz
  unfold mass
  refine sum_lt _ _ ?_ _ (LeanCycles.domain_in_grid dom) ?_
  · intro q
    by_cases h : DomainRhombus (Inside n) q
    · simp only [if_pos h, lift_rh ok rim X h, Int.natCast_one, Int.one_mul]
      have := ok q h
      omega
    · simp only [if_neg h, Nat.le_refl]
  · simp only [if_pos dom, lift_rh ok rim X dom, Int.natCast_one, Int.one_mul]
    have := X.property.1 e dom
    omega

/-- Terminal means that no nonzero feasible cut with surviving base
    preserves the exact degree. The multiplicity need not go down. -/
def Terminal (b : PartitionBoundary n) (d : Nat) : Prop :=
  ∀ (A : Height) (a : PartitionBoundary n), Feasible n A → Nontrivial n A →
    HasPartitionBoundary (rimMinus b A) a → 1 ≤ signedStretch a 1 → ¬ExactDegree a d

theorem terminal_exists (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d) :
    ∃ a : PartitionBoundary n, Terminal a d ∧ ExactDegree a d ∧ 1 ≤ signedStretch a 1 ∧
      (∀ t, signedStretch a t ≤ signedStretch b t) ∧
      (∀ t, 1 ≤ t → interiorCount a t ≤ interiorCount b t) := by
  let Q (M : Nat) := ∃ a : PartitionBoundary n, Cap a M ∧ ExactDegree a d ∧
    1 ≤ signedStretch a 1 ∧ (∀ t, signedStretch a t ≤ signedStretch b t) ∧
    ∀ t, 1 ≤ t → interiorCount a t ≤ interiorCount b t
  obtain ⟨M, cap⟩ := bounded b
  obtain ⟨k, ⟨a, limit, exactA, good, le, inner⟩, least⟩ := GrowthBary.exists_least (P := Q)
    ⟨M, b, cap, degree, pos, fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _⟩
  refine ⟨a, ?_, exactA, good, le, inner⟩
  intro A z ok nz rim positive exactZ
  have lt (X : Fiber n (boundaryHeight z) 1) : mass n X.val < k :=
    Nat.lt_of_lt_of_le (mass_drop ok rim nz X) (limit _)
  have lower := least (k-1) ⟨z, fun X => by have := lt X; omega, exactZ, positive,
    fun t => Nat.le_trans (subcount ok rim t) (le t),
    fun t ht => Nat.le_trans (interior_le ok rim positive exactA exactZ ht) (inner t ht)⟩
  obtain ⟨X⟩ := LeanCycles.base_hive (count_fiber z 1) positive
  have := lt X
  omega

theorem terminal_codegree (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d)
    (late : Late b t) :
    ∃ a : PartitionBoundary n, Terminal a d ∧ ExactDegree a d ∧ 1 ≤ signedStretch a 1 ∧
      signedStretch a 1 ≤ signedStretch b 1 ∧ Late a t := by
  obtain ⟨a, term, deg, positive, counts, inner⟩ := terminal_exists pos degree
  exact ⟨a, term, deg, positive, counts 1, fun s hs fix =>
    late s hs ((interior_pos_iff pos s).mp
      (Nat.le_trans ((interior_pos_iff positive s).mpr fix) (inner s hs)))⟩

theorem Terminal.loss (term : Terminal b d) (degree : ExactDegree b d)
    (ok : Feasible n A) (nz : Nontrivial n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    (pos' : 1 ≤ signedStretch b' 1) (degree' : ExactDegree b' j) : j < d := by
  have weak : j ≤ d := by
    obtain ⟨C, M, growth⟩ := degree.1
    exact degree'.2 d ⟨C, M, fun t ht => Nat.le_trans (subcount ok rim t) (growth t ht)⟩
  exact Nat.lt_of_le_of_ne weak (fun eq => term A b' ok nz rim pos' (eq ▸ degree'))

/-- Every nonzero raw feasible subhive of every base hive of a terminal
    representative forces a loss, even without any given partition rim. -/
theorem Terminal.raw_loss (term : Terminal b d) (degree : ExactDegree b d)
    (ok : Feasible n A) (nz : Nontrivial n A)
    (X : Fiber n (boundaryHeight b) 1) (above : Holds (n := n) A 1 X.val) :
    ∃ (B : Height) (b' : PartitionBoundary n) (j : Nat), (∀ e, rh B e = rh A e) ∧
      HasPartitionBoundary (rimMinus b B) b' ∧ 1 ≤ signedStretch b' 1 ∧
      (∀ t, signedStretch b' t ≤ signedStretch b t) ∧ ExactDegree b' j ∧ j < d := by
  obtain ⟨B, a, eq, rim⟩ := normalize_cut X above
  have feas : Feasible n B := fun e dom => by rw [eq]; exact ok e dom
  have nonzero : Nontrivial n B := by
    obtain ⟨e, dom, h⟩ := nz
    exact ⟨e, dom, by rwa [eq]⟩
  have above' : Holds (n := n) B 1 X.val := fun e dom => by rw [eq]; exact above e dom
  have good := (count_pos_iff (section_count feas rim 1)).mpr ⟨⟨X, above'⟩⟩
  obtain ⟨j, deg⟩ := exact_degree_exists good
  exact ⟨B, a, j, eq, rim, good, subcount feas rim, deg,
    term.loss degree feas nonzero rim good deg⟩

theorem Terminal.no_margin (term : Terminal b d) (degree : ExactDegree b d)
    (ok : Feasible n A) (nz : Nontrivial n A)
    (X : Fiber n (boundaryHeight b) 1) (above : Holds (n := n) A 1 X.val)
    (Y : Fiber n (boundaryHeight b) s) : ¬Holds (n := n) A (s+1) Y.val := by
  intro margin
  obtain ⟨B, a, j, eq, rim, _, _, deg, lt⟩ := term.raw_loss degree ok nz X above
  have feas : Feasible n B := fun e dom => by rw [eq]; exact ok e dom
  have margin' : Holds (n := n) B (s+1) Y.val := fun e dom => by rw [eq]; exact margin e dom
  exact Nat.not_le_of_lt lt (degree.2 _ ((degree_iff feas rim Y margin' _).mpr deg.1))

theorem Terminal.squarefree (term : Terminal b d) (degree : ExactDegree b d)
    (ok : Feasible n A) (nz : Nontrivial n A) (X : Fiber n (boundaryHeight b) 1) :
    ¬Holds (n := n) A 2 X.val := by
  intro twice
  have once : Holds (n := n) A 1 X.val := by
    intro e dom
    have := twice e dom
    have := ok e dom
    omega
  exact term.no_margin degree ok nz X once X twice

end Shift
end InteriorLR

#print axioms InteriorLR.Shift.terminal_exists
#print axioms InteriorLR.Shift.terminal_codegree
#print axioms InteriorLR.Shift.Terminal.raw_loss
#print axioms InteriorLR.Shift.Terminal.no_margin
#print axioms InteriorLR.Shift.Terminal.squarefree
