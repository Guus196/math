import InteriorShift

/-!
One concrete subtraction. At the origin only one domain rhombus sees
the corner, as a tip. Raising that corner by one removes one box from
the first row of each of λ and ν, leaving μ unchanged.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Corner
open HiveLocal.Primitive (total)

def edge := diagonal 0 0
def pattern : Height := Half.pulse (0,0) (-1)

theorem domain (n : Nat) (hn : 2 ≤ n) : DomainRhombus (Inside n) edge := by
  simp [edge, diagonal, DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor]
  omega

theorem single {e : Segment} (dom : DomainRhombus (Inside n) e) :
    (e = edge ∧ rh pattern e = 1) ∨ (e ≠ edge ∧ rh pattern e = 0) := by
  by_cases eq : e = edge
  · subst e
    exact Or.inl ⟨rfl, by decide⟩
  have none : ¬Half.EndAt (0,0) e ∧ ¬Half.TipAt (0,0) e := by
    obtain ⟨⟨x, y⟩, a⟩ := e
    cases a <;> simp [DomainRhombus, Inside, Half.EndAt, Half.TipAt, Segment.src, Segment.dst,
      Segment.tips, neighbor, edge, diagonal] at dom eq ⊢ <;> omega
  right
  refine ⟨eq, ?_⟩
  unfold pattern
  rw [Half.pulse_rh, if_neg none.1, if_neg none.2]
  rfl

theorem feasible (n : Nat) : Feasible n pattern := by
  intro e h
  rcases single h with ⟨_, eq⟩ | ⟨_, eq⟩ <;> omega

theorem holds_iff {t : Nat} (hn : 2 ≤ n) (Y : Fiber n (boundaryHeight b) t)
    (s : Nat) : Shift.Holds (n := n) pattern s Y.val ↔ (s : Int) ≤ rh Y.val edge := by
  constructor
  · intro h
    have := h edge (domain n hn)
    rwa [show rh pattern edge = 1 by decide, Int.mul_one] at this
  · intro le e dom
    rcases single dom with ⟨rfl, eq⟩ | ⟨_, eq⟩
    · rwa [eq, Int.mul_one]
    · rw [eq, Int.mul_zero]
      exact Y.property.1 _ dom

def Drop (p : Partition n) : Prop := p.atIndex 1 < p.atIndex 0

/-- A positive corner slack proves both strict partition drops, so the
    decrements at the two first rows are actually legal. -/
theorem drops (hn : 2 ≤ n) (X : Fiber n (boundaryHeight b) 1)
    (openCorner : 1 ≤ rh X.val edge) : Drop b.lambda ∧ Drop b.nu := by
  have north := X.property.1 (northSide 1 0) (by
    simp [northSide, DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor]; omega)
  have east := X.property.1 (eastSide 0 1) (by
    simp [eastSide, DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor]; omega)
  have origin : X.val (0,0) = 0 := by
    rw [X.property.2 _ (by simp [Interior]), scaled, boundaryHeight]
    rfl
  have H10 : X.val (1,0) = b.lambda.atIndex 0 := by
    rw [X.property.2 _ (by simp [Interior]), scaled, Int.natCast_one, Int.one_mul]
    change 0 + b.lambda.atIndex 0 = _
    omega
  have H20 : X.val (2,0) = b.lambda.atIndex 0 + b.lambda.atIndex 1 := by
    rw [X.property.2 _ (by simp [Interior]), scaled, Int.natCast_one, Int.one_mul]
    change 0 + b.lambda.atIndex 0 + b.lambda.atIndex 1 = _
    omega
  have H01 : X.val (0,1) = b.nu.atIndex 0 := by
    rw [X.property.2 _ (by simp [Interior]), scaled, Int.natCast_one, Int.one_mul]
    change 0 + b.nu.atIndex 0 = _
    omega
  have H02 : X.val (0,2) = b.nu.atIndex 0 + b.nu.atIndex 1 := by
    rw [X.property.2 _ (by simp [Interior]), scaled, Int.natCast_one, Int.one_mul]
    change 0 + b.nu.atIndex 0 + b.nu.atIndex 1 = _
    omega
  change 1 ≤ X.val (1,0) + X.val (0,1) - X.val (0,0) - X.val (1,1) at openCorner
  change 0 ≤ X.val (1,0) + X.val (1,1) - X.val (0,1) - X.val (2,0) at north
  change 0 ≤ X.val (0,1) + X.val (1,1) - X.val (0,2) - X.val (1,0) at east
  unfold Drop
  omega

variable {p : Partition n}
theorem Drop.first (h : Drop p) (hn : 2 ≤ n) (i : Fin n) (hi : i.val = 0) :
    1 ≤ p.part i ∧ ∀ j : Fin n, 0 < j.val → p.part j < p.part i := by
  have h1 : 1 < n := hn
  have h0 : 0 < n := by omega
  unfold Drop at h
  simp only [Partition.atIndex, dif_pos h1, dif_pos h0] at h
  rw [show i = (⟨0, h0⟩ : Fin n) from Fin.ext hi]
  exact ⟨by omega, fun j hj => Nat.lt_of_le_of_lt (p.decreasing ⟨1, h1⟩ j hj) (by omega)⟩

def shrink (p : Partition n) (hn : 2 ≤ n) (h : Drop p) : Partition n where
  part i := if i.val = 0 then p.part i - 1 else p.part i
  decreasing i j order := by
    by_cases zero : i.val = 0
    · rw [if_pos zero]
      split
      · next same =>
        have eq : i = j := Fin.ext (by omega)
        rw [eq]
        exact Nat.le_refl _
      · next nz =>
        have := (h.first hn i zero).2 j (by omega)
        omega
    · rw [if_neg zero, if_neg (show j.val ≠ 0 by omega)]
      exact p.decreasing _ _ order

theorem shrink_part (hn : 2 ≤ n) (h : Drop p) (i : Fin n) :
    ((shrink p hn h).part i : Int) = (p.part i : Int) - (if i.val = 0 then 1 else 0) := by
  dsimp only [shrink]
  split
  · next hi => have := (h.first hn i hi).1; omega
  · omega

theorem shrink_size (hn : 2 ≤ n) (h : Drop p) : (shrink p hn h).size = p.size - 1 := by
  have part (i : Nat) (hi : i < n) :
      (shrink p hn h).atIndex i = p.atIndex i - (if i = 0 then 1 else 0) := by
    simp only [Partition.atIndex, dif_pos hi]
    exact shrink_part hn h ⟨i, hi⟩
  have totalEq (k : Nat) (lower : 1 ≤ k) (upper : k ≤ n) :
      Primitive.total k (shrink p hn h).atIndex = Primitive.total k p.atIndex - 1 := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [Primitive.total, Primitive.total, part k (by omega)]
      by_cases zero : k = 0
      · simp [zero, Primitive.total]
      · rw [if_neg zero, ih (by omega) (by omega)]
        omega
  exact totalEq n (by omega) (Nat.le_refl _)

def trim (b : PartitionBoundary n) (hn : 2 ≤ n) (a : Drop b.lambda) (z : Drop b.nu) :
    PartitionBoundary n where
  lambda := shrink b.lambda hn a
  mu := b.mu
  nu := shrink b.nu hn z
  balance := by rw [shrink_size, shrink_size, b.balance]; omega

theorem cut_rim (hn : 2 ≤ n) (a : Drop b.lambda) (z : Drop b.nu) :
    HasPartitionBoundary (Shift.rimMinus b pattern) (trim b hn a z) := by
  intro i
  obtain ⟨l, m, r⟩ := boundaryHeight_rim b i
  change HiveFlowTransport.diff _ _ = ((shrink b.lambda hn a).part i : Int) ∧
    HiveFlowTransport.diff _ _ = (b.mu.part i : Int) ∧
      HiveFlowTransport.diff _ _ = ((shrink b.nu hn z).part i : Int)
  rw [shrink_part, shrink_part]
  simp only [HiveFlowTransport.diff, rightRimSide, leftRimSide, bottomRimSide,
    northSide, eastSide, diagonal, Segment.src, Segment.dst, neighbor,
    Shift.rimMinus, pattern, Half.pulse, Prod.mk.injEq] at l m r ⊢
  have nz : (i.val : Int) + 1 ≠ 0 := by omega
  have nz' : (n : Int) - i.val - 1 + 1 ≠ 0 := by omega
  by_cases zero : i.val = 0
  · have z' : (i.val : Int) = 0 := by omega
    simp only [nz, nz', false_and, and_false, true_and, and_true, ↓reduceIte,
      zero, z', Int.natCast_zero] at l m r ⊢
    all_goals omega
  · have z' : (i.val : Int) ≠ 0 := by omega
    simp only [nz, nz', false_and, and_false, true_and, and_true, ↓reduceIte,
      zero, z'] at l m r ⊢
    all_goals omega

end Corner
end InteriorLR

#print axioms InteriorLR.Corner.holds_iff
#print axioms InteriorLR.Corner.drops
#print axioms InteriorLR.Corner.cut_rim
