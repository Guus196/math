import InteriorToggle

/-! A separated collection of m clear patches forces 2^m pairs of hives. -/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}


/-- The product enumeration used in HiveDimension, here exposed for
    arbitrary finite types with the library's HasCount witnesses. -/
theorem count_product {α β : Type} {a b : Nat}
    (left : HasCount α a) (right : HasCount β b) : HasCount (α × β) (a * b) := by
  obtain ⟨xs, xd, xc, xl⟩ := left
  obtain ⟨ys, yd, yc, yl⟩ := right
  let ps := xs.flatMap (fun x => ys.map (Prod.mk x))
  refine ⟨ps, ?_, ?_, ?_⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => List.pairwise_map.mpr (yd.imp (fun ne eq => ne (congrArg Prod.snd eq))), ?_⟩
    apply xd.imp
    intro x x' ne p hp q hq same
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨y', _, rfl⟩ := List.mem_map.mp hq
    exact ne (congrArg Prod.fst same)
  · intro p
    exact List.mem_flatMap.mpr ⟨p.1, xc p.1, List.mem_map.mpr ⟨p.2, yc p.2, rfl⟩⟩
  · simp [ps, List.length_flatMap, List.map_const', xl, yl]

namespace Half

def Patch (n : Nat) (S : Height) (p : Pt) : Prop :=
  ∀ q, q = p ∨ Adj p q → Interior n q ∧ Clear n S q

def Apart (p r : Pt) : Prop := ¬ Near 4 p r

theorem mobile_in_patch {S : Height} {p : Pt} (ready : Patch n S p) :
    ∃ q, Near 1 p q ∧ Interior n q ∧ Mobile n S q := by
  obtain ⟨q, near, mobile⟩ := mobile_near (ready p (.inl rfl)).2
    (fun i => (ready _ (.inr ⟨i, rfl⟩)).2)
  exact ⟨q, near_adj near, (ready q near).1, mobile⟩

theorem bool_count : HasCount Bool 2 :=
  ⟨[false, true], by decide, fun b => by cases b <;> simp, rfl⟩

theorem bool_value {v : Int} (nv : v ≠ 0) {p : Pt} {i j : Bool}
    (same : bitPulse p v i p = bitPulse p v j p) : i = j := by
  cases i <;> cases j <;> simp [bitPulse, pulse] at same ⊢ <;> omega

variable {h : Height} {u : Nat}

theorem independent_changes (S : Fiber n h (2*u)) (compat : Compatible n S.val)
    (cs : List Pt) (apart : cs.Pairwise Apart) (ready : ∀ p ∈ cs, Patch n S.val p) :
    ∃ α : Type, HasCount α (2 ^ cs.length) ∧ ∃ x y : α → Fiber n h u,
      (∀ i j, (∀ p, (x i).val p + (y i).val p = (x j).val p + (y j).val p) → i = j) ∧
      (∀ i p, (∀ c ∈ cs, ¬Near 1 c p) →
        (x i).val p = low S.val p ∧ (y i).val p = high S.val p) := by
  induction cs with
  | nil =>
    exact ⟨Unit, ⟨[()], by simp, fun a => by simp, rfl⟩,
      fun _ => floorHive S compat, fun _ => ceilHive S compat,
      fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | cons c cs ih =>
    obtain ⟨sep, rest⟩ := List.pairwise_cons.mp apart
    obtain ⟨α, count, x, y, inj, agree⟩ := ih rest (fun p hp => ready p (List.mem_cons_of_mem _ hp))
    obtain ⟨q, near, inside, mobile⟩ := mobile_in_patch (ready c List.mem_cons_self)
    have fresh (i : α) (z : Pt) (hz : Near 2 q z) :
        (x i).val z = low S.val z ∧ (y i).val z = high S.val z := by
      apply agree
      intro r hr touch
      apply sep r hr
      unfold Near at *
      omega
    obtain ⟨v, a, b, nv, total, other⟩ := toggle_pair x y inside mobile fresh
    refine ⟨α × Bool, ?_, a, b, ?_, ?_⟩
    · rw [List.length_cons, Nat.pow_succ]
      exact count_product count bool_count
    · intro i j same
      have atq := same q
      have atI := fresh i.1 q (by unfold Near; omega)
      have atJ := fresh j.1 q (by unfold Near; omega)
      rw [total, total, atI.1, atI.2, atJ.1, atJ.2] at atq
      have bits : i.2 = j.2 := bool_value nv (p := q) (by omega)
      refine Prod.ext (inj i.1 j.1 (fun z => ?_)) bits
      have eq := same z
      rw [total, total, bits] at eq
      omega
    · intro i z outside
      have ne : z ≠ q := by
        intro eq
        exact outside c List.mem_cons_self (eq.symm ▸ near)
      have old := agree i.1 z (fun r hr => outside r (List.mem_cons_of_mem _ hr))
      have now := other i z ne
      exact ⟨now.1.trans old.1, now.2.trans old.2⟩

/-- Count at half scale controls every separated collection of locally
    strict patches of a parity-compatible integral hive. -/
theorem packing (S : Fiber n (boundaryHeight b) (2*u)) (compat : Compatible n S.val)
    (cs : List Pt) (apart : cs.Pairwise Apart) (ready : ∀ p ∈ cs, Patch n S.val p) :
    2 ^ cs.length ≤ signedStretch b u * signedStretch b u := by
  obtain ⟨α, count, x, y, inj, _⟩ := independent_changes S compat cs apart ready
  refine AllCPositivity.count_le_of_injection (fun i => (x i, y i)) ?_ count
    (count_product (count_fiber b u) (count_fiber b u))
  intro i j eq
  have pair := Prod.mk.inj eq
  exact inj i j (fun p => by rw [pair.1, pair.2])

end Half
end InteriorLR

#print axioms InteriorLR.Half.independent_changes
#print axioms InteriorLR.Half.packing
