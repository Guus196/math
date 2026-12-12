import InteriorSectionGap

/-!
A shift in the opposite direction. At scale u a thin hive has slack
at most one on every varying row. Its large constant rows are harmless.
It subtracts from every interior hive from that scale onward.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Shift
variable {u t : Nat} {X : Fiber n (boundaryHeight b) u}

def Thin (b : PartitionBoundary n) {u : Nat} (X : Fiber n (boundaryHeight b) u) : Prop :=
  ∀ e, DomainRhombus (Inside n) e →
    rh X.val e ≤ 1 ∨ ∀ v, Displacement b v → rh v e = 0

theorem Thin.below (thin : Thin b X) (hu : 1 ≤ u)
    {Y : Fiber n (boundaryHeight b) (u+t)} (inner : RelInterior b Y)
    (e : Segment) (dom : DomainRhombus (Inside n) e) : rh X.val e ≤ rh Y.val e := by
  rcases thin e dom with small | fixed
  · have := Y.property.1 _ dom
    by_cases zero : rh Y.val e = 0
    · have := inner e dom zero u X
      omega
    · omega
  · apply Int.le_of_mul_le_mul_left _ (show (0 : Int) < u by omega)
    rw [row_fixed X Y fixed]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (X.property.1 _ dom)

def Thin.remove (thin : Thin b X) (hu : 1 ≤ u) (Y : Inner b (u+t)) :
    Fiber n (boundaryHeight b) t :=
  ⟨fun p => Y.val.val p - X.val p,
    fun e dom => by
      rw [GrowthBary.rh_sub]
      have := thin.below hu Y.property e dom
      omega,
    fun p out => by
      simp only [Y.val.property.2 p out, X.property.2 p out, scaled, Int.natCast_add, Int.add_mul]
      omega⟩

theorem Thin.remove_injective (thin : Thin b X) (hu : 1 ≤ u)
    {Y Z : Inner b (u+t)} (eq : thin.remove hu Y = thin.remove hu Z) : Y = Z := by
  apply Subtype.ext
  apply Subtype.ext
  funext p
  have same := congrArg (fun V : Fiber n (boundaryHeight b) t => V.val p) eq
  change Y.val.val p - X.val p = Z.val.val p - X.val p at same
  omega

theorem Thin.upper (thin : Thin b X) (hu : 1 ≤ u) (t : Nat) :
    interiorCount b (u+t) ≤ signedStretch b t :=
  AllCPositivity.count_le_of_injection (thin.remove hu)
    (fun _ _ => thin.remove_injective hu) (count_inner b (u+t)) (count_fiber b t)

theorem inner_add {Y : Fiber n (boundaryHeight b) u} (inner : RelInterior b Y)
    (Z : Fiber n (boundaryHeight b) t) : RelInterior b (GrowthBary.addFiber Y Z) := by
  intro e dom zero
  change rh (fun p => Y.val p + Z.val p) e = 0 at zero
  rw [GrowthBary.rh_add] at zero
  have := Y.property.1 e dom
  have := Z.property.1 e dom
  exact inner e dom (by omega)

theorem inner_lower {Y : Fiber n (boundaryHeight b) u} (inner : RelInterior b Y) (t : Nat) :
    signedStretch b t ≤ interiorCount b (u+t) := by
  let f (Z : Fiber n (boundaryHeight b) t) : Inner b (u+t) :=
    ⟨GrowthBary.addFiber Y Z, inner_add inner Z⟩
  apply AllCPositivity.count_le_of_injection f _ (count_fiber b t) (count_inner b (u+t))
  intro V W eq
  apply Subtype.ext
  funext p
  have h := congrArg (fun z : Inner b (u+t) => z.val.val p) eq
  change Y.val p + V.val p = Y.val p + W.val p at h
  omega

/-- If the thin witness itself is interior, all higher interior counts
    are ordinary LR counts at a shifted argument. -/
theorem Thin.shift (thin : Thin b X) (hu : 1 ≤ u) (inner : RelInterior b X) (t : Nat) :
    interiorCount b (u+t) = signedStretch b t :=
  Nat.le_antisymm (thin.upper hu t) (inner_lower inner t)

theorem Thin.late (thin : Thin b X) (hu : 1 ≤ u) (multi : 2 ≤ signedStretch b 1) :
    Late b u := by
  intro s hs fix
  apply Nat.le_of_not_gt
  intro lt
  have atPrev := flat_of_le fix (show s ≤ u-1 by omega)
  obtain ⟨Y, inner⟩ := GrowthBary.relInterior_of_flatFixing atPrev
  have lower := inner_lower inner 1
  have upper := thin.upper hu 0
  rw [signed_lr_stretch_zero (boundaryHeight_rim b), Nat.add_zero] at upper
  rw [show u-1+1 = u by omega] at lower
  omega

/-- The test uses only one fibre carrying an interior point. Rows
    constant there are constant on every displacement in every scale. -/
theorem thin_of_test {s : Nat} {S : Fiber n (boundaryHeight b) s} (inner : RelInterior b S)
    (test : ∀ e, DomainRhombus (Inside n) e → 1 < rh X.val e →
      ∀ Y : Fiber n (boundaryHeight b) s, rh Y.val e = rh S.val e) : Thin b X := by
  intro e dom
  by_cases small : rh X.val e ≤ 1
  · exact Or.inl small
  right
  intro v hv
  obtain ⟨t, V, W, eq⟩ := hv
  have same := test e dom (by omega)
  have gen : ∀ a : Cycle n, Secure S.val a → rh a.increment e = 0 := by
    intro a secure
    obtain ⟨Y, h⟩ := (secure_iff_fiber_neighbor S a).mp secure
    have := same Y
    rw [h, GrowthBary.rh_add] at this
    omega
  have flat (z : Fiber n (boundaryHeight b) t) (q : Segment)
      (hq : DomainRhombus (Inside n) q) (zero : rh S.val q = 0) : rh z.val q = 0 :=
    inner q hq zero t z
  have edge {z y : Fiber n (boundaryHeight b) t} (step : SecureStep z y) :
      rh z.val e = rh y.val e := by
    obtain ⟨c, hc⟩ := step
    have pres : Preserving S.val c := by
      intro q hq zero
      have := y.property.1 q hq
      rw [hc, GrowthBary.rh_add, flat z q hq zero, Int.zero_add] at this
      exact this
    obtain ⟨_, steps, good, sum⟩ := LeanPlane.secure_sums_of_fixed_flats S.property.1
      (GrowthBary.fix_of_relInterior inner) c pres
    have zero : rh c.increment e = 0 := by
      rw [funext sum]
      clear sum
      induction steps with
      | nil => simp [rh, slack]
      | cons a steps ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [GrowthBary.rh_add, gen _ (good a List.mem_cons_self), Int.zero_add]
        exact ih (fun z hz => good z (List.mem_cons_of_mem _ hz))
    rw [hc, GrowthBary.rh_add, zero, Int.add_zero]
  obtain ⟨walk⟩ := fullConnected_all_scales_of_BI HiveAlgorithm3.biConnected (boundaryHeight_rim b) t V W
  rw [funext eq, GrowthBary.rh_sub, walk.constant_on (fun z => rh z.val e) edge, Int.sub_self]

end Shift
end InteriorLR

#print axioms InteriorLR.Shift.Thin.upper
#print axioms InteriorLR.Shift.Thin.shift
#print axioms InteriorLR.Shift.Thin.late
#print axioms InteriorLR.Shift.thin_of_test
