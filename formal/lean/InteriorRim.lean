import InteriorImage

/-! Any feasible integral hive, with arbitrary origin and slopes, gives
    a genuine LR boundary after adding an integral affine function.
    This makes a translated section available for every raw subhive. -/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Shift
open HiveLocal.Primitive (total)
variable {A H : Height}

def rightDiff (H : Height) (i : Nat) := HiveFlowTransport.diff H (eastSide i 0)
def leftDiff (H : Height) (i : Nat) := HiveFlowTransport.diff H (northSide 0 i)
def baseDiff (n : Nat) (H : Height) (i : Nat) :=
  HiveFlowTransport.diff H (diagonal ((n : Int) - i - 1) i)

/-- The three rim slopes weakly decrease, by adding the two
    neighbouring rhombi at each noncorner boundary vertex. -/
theorem rim_order (ok : Feasible n H) {i : Nat} (hi : i+1 < n) :
    rightDiff H (i+1) ≤ rightDiff H i ∧ baseDiff n H (i+1) ≤ baseDiff n H i ∧
      leftDiff H (i+1) ≤ leftDiff H i := by
  have a := ok (diagonal i 0) (by
    simp [diagonal, DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor]; omega)
  have f := ok (northSide ((i : Int)+1) 0) (by
    simp [northSide, DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor]; omega)
  have c := ok (diagonal 0 i) (by
    simp [diagonal, DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor]; omega)
  have g := ok (eastSide 0 ((i : Int)+1)) (by
    simp [eastSide, DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor]; omega)
  let x := (n : Int) - i - 1 - 1
  have u := ok (eastSide x ((i : Int)+1)) (by
    simp [x, eastSide, DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor]; omega)
  have v := ok (northSide (x+1) i) (by
    simp [x, northSide, DomainRhombus, Inside, Segment.src, Segment.dst, Segment.tips, neighbor]; omega)
  simp only [rh, slack, northSide, eastSide, diagonal, rightDiff, leftDiff, baseDiff,
    HiveFlowTransport.diff, Segment.src, Segment.dst, Segment.tips, neighbor, Int.add_sub_cancel,
    Int.natCast_succ] at a c f g u v ⊢
  rw [show (n : Int) - (i+1) - 1 = x by dsimp [x]; omega,
      show (n : Int) - i - 1 = x + 1 by dsimp [x]; omega]
  all_goals omega

theorem rim_balance (n : Nat) (H : Height) :
    total n (leftDiff H) = total n (rightDiff H) + total n (baseDiff n H) := by
  have eq := (gradient n H).rim_balance
  have step (e : Nat → Segment) (h : ∀ i, i < n → RimSegment n (e i)) :
      total n (fun k => (gradient n H).value (e k)) =
        total n (fun k => HiveFlowTransport.diff H (e k)) :=
    Primitive.total_congr n _ _ (fun k hk =>
      gradient_value ⟨(h k hk).1, (h k hk).2.1⟩)
  rw [step (fun k => northSide 0 k) (fun k hk => leftRimSide_on_rim (⟨k,hk⟩ : Fin n)),
    step (fun k => eastSide k 0) (fun k hk => rightRimSide_on_rim (⟨k,hk⟩ : Fin n)),
    step (fun k => diagonal ((n : Int)-k-1) k) (fun k hk =>
      bottomRimSide_on_rim (⟨k,hk⟩ : Fin n))] at eq
  exact eq

theorem partition_of_diff (f : Nat → Int) (pos : ∀ i, i < n → 0 ≤ f i)
    (order : ∀ i, i+1 < n → f (i+1) ≤ f i) :
    ∃ a : Partition n, (∀ i : Fin n, f i = a.part i) ∧ a.size = total n f := by
  have mono {i j : Nat} (le : i ≤ j) (hj : j < n) : f j ≤ f i := by
    induction j with
    | zero => rw [show i = 0 by omega]; exact Int.le_refl _
    | succ j ih =>
      by_cases last : i = j+1
      · rw [last]; exact Int.le_refl _
      · exact Int.le_trans (order j hj) (ih (by omega) (by omega))
  let a : Partition n := ⟨fun i => (f i).toNat, fun i j le => by
    have := mono (show i.val ≤ j.val from le) j.isLt
    change (f j.val).toNat ≤ (f i.val).toNat
    omega⟩
  refine ⟨a, fun i => ?_, Primitive.total_congr n _ _ (fun i hi => ?_)⟩
  · have := pos i i.isLt
    dsimp only [a]
    omega
  · have := pos i hi
    simp only [a, Partition.atIndex, dif_pos hi]
    omega

theorem partition_of_nonneg (ok : Feasible n H)
    (positive : ∀ i, i < n → 0 ≤ rightDiff H i ∧ 0 ≤ baseDiff n H i ∧ 0 ≤ leftDiff H i) :
    ∃ b : PartitionBoundary n, HasPartitionBoundary H b := by
  obtain ⟨l, le, ls⟩ := partition_of_diff (rightDiff H) (fun i hi => (positive i hi).1)
    (fun _ hi => (rim_order ok hi).1)
  obtain ⟨m, me, ms⟩ := partition_of_diff (baseDiff n H) (fun i hi => (positive i hi).2.1)
    (fun _ hi => (rim_order ok hi).2.1)
  obtain ⟨r, re, rs⟩ := partition_of_diff (leftDiff H) (fun i hi => (positive i hi).2.2)
    (fun _ hi => (rim_order ok hi).2.2)
  exact ⟨⟨l,m,r,by rw [ls,ms,rs,rim_balance]⟩, fun i => ⟨le i, me i, re i⟩⟩

def plane (m : Int) : Height := fun p => m * p.1 + (m+m) * p.2

theorem plane_rh (m : Int) (e : Segment) : rh (plane m) e = 0 := by
  obtain ⟨⟨x,y⟩,a⟩ := e
  cases a <;> simp only [plane, rh, slack, Segment.src, Segment.dst, Segment.tips, neighbor,
    Int.mul_add, Int.mul_sub, Int.mul_one] <;> omega

theorem plane_diffs (n : Nat) (H : Height) (m : Int) (i : Nat) :
    rightDiff (fun p => H p + plane m p) i = rightDiff H i + m ∧
    baseDiff n (fun p => H p + plane m p) i = baseDiff n H i + m ∧
    leftDiff (fun p => H p + plane m p) i = leftDiff H i + (m+m) := by
  simp only [rightDiff, baseDiff, leftDiff, HiveFlowTransport.diff, plane, northSide, diagonal,
    eastSide, Segment.src, Segment.dst, neighbor, Int.mul_add, Int.mul_sub, Int.mul_one]
  omega

theorem normalize (ok : Feasible n H) :
    ∃ (m : Int) (a : PartitionBoundary n), HasPartitionBoundary (fun p => H p + plane m p) a := by
  obtain ⟨m, _, bound⟩ := exists_uniform_bound (List.range n)
    (fun i => (rightDiff H i).natAbs + (baseDiff n H i).natAbs + (leftDiff H i).natAbs) 0
  refine ⟨m, partition_of_nonneg ?_ ?_⟩
  · intro e dom
    rw [GrowthBary.rh_add, plane_rh, Int.add_zero]
    exact ok _ dom
  · intro i hi
    obtain ⟨r, a, l⟩ := plane_diffs n H m i
    rw [r, a, l]
    have := bound i (List.mem_range.mpr hi)
    omega

/-- No prescribed partition rim for the cut is required. Any
    nonempty integral section produces one with exactly the same slacks. -/
theorem normalize_cut (X : Fiber n (boundaryHeight b) 1) (above : Holds (n := n) A 1 X.val) :
    ∃ (B : Height) (b' : PartitionBoundary n), (∀ e, rh B e = rh A e) ∧
      HasPartitionBoundary (rimMinus b B) b' := by
  have ok : Feasible n (fun p => X.val p - A p) := by
    intro e dom
    rw [GrowthBary.rh_sub]
    have := above e dom
    rw [Int.natCast_one, Int.one_mul] at this
    omega
  obtain ⟨m, a, rim⟩ := normalize ok
  refine ⟨fun p => A p - plane m p, a, fun e => ?_, ?_⟩
  · rw [GrowthBary.rh_sub, plane_rh, Int.sub_zero]
  · apply hasPartitionBoundary_iff.mpr
    rw [← hasPartitionBoundary_iff.mp rim]
    funext e he
    obtain ⟨src, dst⟩ := rim_endpoints he
    change HiveFlowTransport.diff (rimMinus b (fun p => A p - plane m p)) e =
      HiveFlowTransport.diff (fun p => X.val p - A p + plane m p) e
    simp only [HiveFlowTransport.diff, rimMinus, X.property.2 _ src, X.property.2 _ dst,
      scaled, Int.natCast_one, Int.one_mul]
    omega

end Shift
end InteriorLR

#print axioms InteriorLR.Shift.rim_order
#print axioms InteriorLR.Shift.normalize
#print axioms InteriorLR.Shift.normalize_cut
