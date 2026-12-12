import InteriorRing

/-! Independent changes to the rounded hives on disjoint patches. -/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Half

def Near (r : Int) (p q : Pt) : Prop :=
  p.1 ≤ q.1 + r ∧ q.1 ≤ p.1 + r ∧ p.2 ≤ q.2 + r ∧ q.2 ≤ p.2 + r

theorem near_adj {p q : Pt} (h : q = p ∨ Adj p q) : Near 1 p q := by
  rcases h with rfl | ⟨i, rfl⟩
  · simp [Near]; omega
  · cases i <;> simp [Near, neighbor] <;> omega

def Corner (p : Pt) (e : Segment) : Prop := EndAt p e ∨ TipAt p e

theorem close_corners {p q : Pt} {e : Segment} (a : Corner p e) (b : Corner q e) :
    Near 2 p q := by
  obtain ⟨⟨x, y⟩, axis⟩ := e
  obtain ⟨_, _⟩ := p
  obtain ⟨_, _⟩ := q
  cases axis <;> simp only [Corner, EndAt, TipAt, Segment.src, Segment.dst, Segment.tips,
    neighbor, Near, Prod.mk.injEq] at a b ⊢ <;> omega

def pulse (p : Pt) (v : Int) : Height := fun q => if q = p then v else 0
def edit (A : Height) (p : Pt) (v : Int) : Height := fun q => A q + pulse p v q

open Classical in
theorem pulse_rh (p : Pt) (e : Segment) (v : Int) :
    rh (pulse p v) e = (if EndAt p e then v else 0) - (if TipAt p e then v else 0) := by
  have ends := e.distinct
  have tips : e.tips.1 ≠ e.tips.2 := by
    obtain ⟨⟨x, y⟩, axis⟩ := e
    cases axis <;> simp [Segment.tips] <;> omega
  have pair (x y : Pt) (ne : x ≠ y) :
      pulse p v x + pulse p v y = if x = p ∨ y = p then v else 0 := by
    by_cases h : x = p
    · have h' : y ≠ p := fun e => ne (h.trans e.symm)
      simp [pulse, h, h']
    · simp [pulse, h]
  rw [rh, slack, pair _ _ ends, show ∀ a b c : Int, a - b - c = a - (b + c) by
    intro a b c; omega, pair _ _ tips]
  unfold EndAt TipAt
  by_cases a : e.src = p ∨ e.dst = p <;> by_cases b : e.tips.1 = p ∨ e.tips.2 = p <;>
    simp only [a, b, ↓reduceIte]

def Legal (n : Nat) (X : Height) (p : Pt) (v : Int) : Prop :=
  (v = -1 ∧ Lower n X p) ∨ (v = 1 ∧ Raise n X p)

theorem legal_nonzero {X : Height} {p : Pt} {v : Int} (move : Legal n X p v) : v ≠ 0 := by
  rcases move with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

theorem mobile_legal {S : Height} {p : Pt} (mobile : Mobile n S p) :
    (∃ v, Legal n (low S) p v) ∨ (∃ v, Legal n (high S) p v) := by
  rcases mobile with a | b | c | d
  · exact Or.inl ⟨-1, Or.inl ⟨rfl, a⟩⟩
  · exact Or.inr ⟨-1, Or.inl ⟨rfl, b⟩⟩
  · exact Or.inl ⟨1, Or.inr ⟨rfl, c⟩⟩
  · exact Or.inr ⟨1, Or.inr ⟨rfl, d⟩⟩

theorem legal_near {X A : Height} {p : Pt} {v : Int} (move : Legal n X p v)
    (same : ∀ q, Near 2 p q → A q = X q) : Legal n A p v := by
  have eq (e : Segment) (touch : Corner p e) : rh A e = rh X e := by
    rw [rh, rh, same _ (close_corners touch (.inl (.inl rfl))),
      same _ (close_corners touch (.inl (.inr rfl))),
      same _ (close_corners touch (.inr (.inl rfl))),
      same _ (close_corners touch (.inr (.inr rfl)))]
  rcases move with ⟨v0, f⟩ | ⟨v1, f⟩
  · exact Or.inl ⟨v0, fun e dom atp => (eq e (.inl atp)).symm ▸ f e dom atp⟩
  · exact Or.inr ⟨v1, fun e dom atp => (eq e (.inr atp)).symm ▸ f e dom atp⟩

theorem edit_feasible {A : Height} {p : Pt} {v : Int}
    (feas : Feasible n A) (move : Legal n A p v) : Feasible n (edit A p v) := by
  intro e dom
  have := feas e dom
  unfold edit
  rw [GrowthBary.rh_add, pulse_rh]
  rcases move with ⟨rfl, f⟩ | ⟨rfl, f⟩
  · by_cases atp : EndAt p e
    · have h := f e dom atp
      rw [if_pos atp]
      split <;> omega
    · rw [if_neg atp]
      split <;> omega
  · by_cases atp : TipAt p e
    · have h := f e dom atp
      rw [if_pos atp]
      split <;> omega
    · rw [if_neg atp]
      split <;> omega

variable {h : Height} {u : Nat} {p : Pt} {v : Int}

def edited (A : Fiber n h u) (hp : Interior n p) (ok : Legal n A.val p v) : Fiber n h u :=
  ⟨edit A.val p v, edit_feasible A.property.1 ok, fun q out => by
    have ne : q ≠ p := by intro eq; exact out (eq.symm ▸ hp)
    simp only [edit, pulse, if_neg ne, Int.add_zero, A.property.2 q out]⟩

def bitPulse (p : Pt) (v : Int) (b : Bool) : Height :=
  fun q => if b then pulse p v q else 0

def toggled (A : Fiber n h u) (hp : Interior n p) (ok : Legal n A.val p v) (bit : Bool) :
    Fiber n h u := if bit then edited A hp ok else A

theorem toggled_eq (A : Fiber n h u) (hp : Interior n p) (ok : Legal n A.val p v)
    (bit : Bool) (q : Pt) :
    (toggled A hp ok bit).val q = A.val q + bitPulse p v bit q := by
  cases bit <;> simp [toggled, edited, edit, bitPulse]

theorem toggle_pair {S : Height} {α : Type} (x y : α → Fiber n h u)
    (hp : Interior n p) (mobile : Mobile n S p)
    (fresh : ∀ i q, Near 2 p q → (x i).val q = low S q ∧ (y i).val q = high S q) :
    ∃ (v : Int) (a b : α × Bool → Fiber n h u), v ≠ 0 ∧
      (∀ i q, (a i).val q + (b i).val q =
        (x i.1).val q + (y i.1).val q + bitPulse p v i.2 q) ∧
      ∀ i q, q ≠ p → (a i).val q = (x i.1).val q ∧ (b i).val q = (y i.1).val q := by
  rcases mobile_legal mobile with ⟨v, ok⟩ | ⟨v, ok⟩
  · have good (i : α) := legal_near ok (A := (x i).val) (fun q h => (fresh i q h).1)
    refine ⟨v, fun i => toggled (x i.1) hp (good i.1) i.2, fun i => y i.1,
      legal_nonzero ok, ?_, ?_⟩
    · intro i q
      dsimp only
      rw [toggled_eq]
      omega
    · intro i q ne
      simp [toggled_eq, bitPulse, pulse, ne]
  · have good (i : α) := legal_near ok (A := (y i).val) (fun q h => (fresh i q h).2)
    refine ⟨v, fun i => x i.1, fun i => toggled (y i.1) hp (good i.1) i.2,
      legal_nonzero ok, ?_, ?_⟩
    · intro i q
      dsimp only
      rw [toggled_eq]
      omega
    · intro i q ne
      simp [toggled_eq, bitPulse, pulse, ne]

end Half
end InteriorLR

#print axioms InteriorLR.Half.edit_feasible
#print axioms InteriorLR.Half.toggle_pair
