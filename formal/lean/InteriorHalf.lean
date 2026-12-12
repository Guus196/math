import InteriorDilation

/-!
Halving a strictly positive double hive. Forced flat rhombi are also
allowed in the halving lemma when the parity vector is affine on them.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}


namespace Half

def low (S : Height) : Height := fun p => S p / 2
def high (S : Height) : Height := fun p => S p - S p / 2
def color (S : Height) : Height := fun p => high S p - low S p

theorem bit_range (S : Height) (p : Pt) :
    0 ≤ color S p ∧ color S p ≤ 1 := by
  dsimp only [color, low, high]
  omega

theorem split (S : Height) (p : Pt) : low S p + high S p = S p := by
  dsimp only [low, high]
  omega

theorem split_rh (S : Height) (e : Segment) : rh (low S) e + rh (high S) e = rh S e := by
  rw [← GrowthBary.rh_add, funext (split S)]

theorem color_rh (S : Height) (e : Segment) :
    rh (color S) e = rh (high S) e - rh (low S) e :=
  GrowthBary.rh_sub _ _ _

theorem color_range (S : Height) (e : Segment) :
    -2 ≤ rh (color S) e ∧ rh (color S) e ≤ 2 := by
  have := bit_range S e.src
  have := bit_range S e.dst
  have := bit_range S e.tips.1
  have := bit_range S e.tips.2
  rw [rh, slack]
  omega

def Strict (n : Nat) (S : Height) : Prop :=
  ∀ e, DomainRhombus (Inside n) e → 0 < rh S e

def Compatible (n : Nat) (S : Height) : Prop :=
  ∀ e, DomainRhombus (Inside n) e → rh S e = 0 → rh (color S) e = 0

theorem Strict.compatible {S : Height} (strict : Strict n S) : Compatible n S :=
  fun e dom zero => absurd zero (Int.ne_of_gt (strict e dom))

theorem halves {S : Height} (feas : Feasible n S) (compat : Compatible n S) :
    Feasible n (low S) ∧ Feasible n (high S) := by
  have check (e : Segment) (dom : DomainRhombus (Inside n) e) :
      0 ≤ rh (low S) e ∧ 0 ≤ rh (high S) e := by
    have := feas e dom
    have := color_range S e
    have := split_rh S e
    have := color_rh S e
    have := compat e dom
    omega
  exact ⟨fun e h => (check e h).1, fun e h => (check e h).2⟩

variable {h : Height} {u : Nat}

def floorHive (S : Fiber n h (2 * u)) (compat : Compatible n S.val) : Fiber n h u :=
  ⟨low S.val, (halves S.property.1 compat).1, fun p rim => by
    have v := S.property.2 p rim
    simp only [low, v, scaled, Int.natCast_mul, Int.mul_assoc]
    omega⟩

def ceilHive (S : Fiber n h (2 * u)) (compat : Compatible n S.val) : Fiber n h u :=
  ⟨high S.val, (halves S.property.1 compat).2, fun p rim => by
    have v := S.property.2 p rim
    simp only [high, v, scaled, Int.natCast_mul, Int.mul_assoc]
    omega⟩

theorem decomposes (S : Fiber n h (2 * u)) (compat : Compatible n S.val) :
    ∃ X Y : Fiber n h u, (∀ p, X.val p + Y.val p = S.val p) ∧
      ∀ p, 0 ≤ Y.val p - X.val p ∧ Y.val p - X.val p ≤ 1 :=
  ⟨floorHive S compat, ceilHive S compat, split S.val, bit_range S.val⟩

def EndAt (p : Pt) (e : Segment) : Prop := e.src = p ∨ e.dst = p
def TipAt (p : Pt) (e : Segment) : Prop := e.tips.1 = p ∨ e.tips.2 = p

def Clear (n : Nat) (S : Height) (p : Pt) : Prop :=
  ∀ e, DomainRhombus (Inside n) e → EndAt p e ∨ TipAt p e → 0 < rh S e

def Lower (n : Nat) (X : Height) (p : Pt) : Prop :=
  ∀ e, DomainRhombus (Inside n) e → EndAt p e → 0 < rh X e

def Raise (n : Nat) (X : Height) (p : Pt) : Prop :=
  ∀ e, DomainRhombus (Inside n) e → TipAt p e → 0 < rh X e

def Mobile (n : Nat) (S : Height) (p : Pt) : Prop :=
  Lower n (low S) p ∨ Lower n (high S) p ∨ Raise n (low S) p ∨ Raise n (high S) p

variable {S : Height} {p : Pt}

theorem lower_block (clear : Clear n S p) (stuck : ¬Mobile n S p) :
    ∃ e, EndAt p e ∧ ((color S p = 0 ∧ 0 < rh (color S) e) ∨
      (color S p = 1 ∧ rh (color S) e < 0)) := by
  apply Classical.byContradiction
  intro none
  apply stuck
  by_cases zero : color S p = 0
  · left
    intro e dom atp
    have h := clear e dom (.inl atp)
    have := split_rh S e
    have := color_rh S e
    apply Int.lt_of_not_ge
    intro fail
    exact none ⟨e, atp, Or.inl ⟨zero, by omega⟩⟩
  · right; left
    intro e dom atp
    have h := clear e dom (.inl atp)
    have := split_rh S e
    have := color_rh S e
    have := bit_range S p
    apply Int.lt_of_not_ge
    intro fail
    exact none ⟨e, atp, Or.inr ⟨by omega, by omega⟩⟩

theorem raise_block (clear : Clear n S p) (stuck : ¬Mobile n S p) :
    ∃ e, TipAt p e ∧ color S e.src = color S p ∧ color S e.dst = color S p := by
  apply Classical.byContradiction
  intro none
  apply stuck
  right; right
  have block (e : Segment) (dom : DomainRhombus (Inside n) e) (atp : TipAt p e) :
      (color S p = 0 → 0 < rh (high S) e) ∧
      (color S p = 1 → 0 < rh (low S) e) := by
    have bad : ¬(color S e.src = color S p ∧ color S e.dst = color S p) :=
      fun h => none ⟨e, atp, h⟩
    have h := clear e dom (.inr atp)
    have := split_rh S e
    have diff := color_rh S e
    have := bit_range S e.src
    have := bit_range S e.dst
    have := bit_range S e.tips.1
    have := bit_range S e.tips.2
    rw [rh, slack] at diff
    rcases atp with rfl | rfl <;> omega
  have := bit_range S p
  by_cases zero : color S p = 0
  · exact Or.inr (fun e dom atp => (block e dom atp).1 zero)
  · exact Or.inl (fun e dom atp => (block e dom atp).2 (by omega))

end Half
end InteriorLR

#print axioms InteriorLR.Half.decomposes
#print axioms InteriorLR.Half.lower_block
#print axioms InteriorLR.Half.raise_block
