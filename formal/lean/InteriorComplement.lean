import InteriorThinDegree

/-! Subtract many thin hives from many interior hives at once.
    Translation and a separating functional give a two-sided
    all-scale count bound and a stronger near-codegree estimate. -/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Shift
variable {u t m : Nat}

abbrev ThinSet (b : PartitionBoundary n) (u : Nat) :=
  {X : Fiber n (boundaryHeight b) u // Thin b X}

theorem count_thin (b : PartitionBoundary n) (u : Nat) :
    ∃ m, HasCount (ThinSet b u) m := by
  classical
  obtain ⟨xs, nd, all, _⟩ := count_fiber b u
  exact ⟨_, count_of_list (xs := xs.filter (fun y => decide (Thin b y)))
    (nd.filter _) (fun y => by simp [List.mem_filter, all y])⟩

theorem count_sum {α β : Type} {a b : Nat}
    (left : HasCount α a) (right : HasCount β b) : HasCount (Sum α β) (a + b) := by
  obtain ⟨xs, xd, xc, xl⟩ := left
  obtain ⟨ys, yd, yc, yl⟩ := right
  refine ⟨xs.map Sum.inl ++ ys.map Sum.inr, ?_, ?_, by simp [xl, yl]⟩
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (xd.imp (fun ne eq => ne (Sum.inl.inj eq))),
      List.pairwise_map.mpr (yd.imp (fun ne eq => ne (Sum.inr.inj eq))), ?_⟩
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    nofun
  · intro z
    cases z with
    | inl x => exact List.mem_append_left _ (List.mem_map.mpr ⟨x, xc x, rfl⟩)
    | inr y => exact List.mem_append_right _ (List.mem_map.mpr ⟨y, yc y, rfl⟩)

/-- The difference set contains at least the sum of the cardinalities
    minus one. Here all differences lie in the same earlier LR fibre. -/
theorem thin_sum_bound (hu : 1 ≤ u) (count : HasCount (ThinSet b u) m) (hm : 1 ≤ m)
    (hi : 1 ≤ interiorCount b (u+t)) :
    interiorCount b (u+t) + m ≤ signedStretch b t + 1 := by
  classical
  obtain ⟨F, add, inj⟩ := separate_fiber b t
  let f (Y : Inner b (u+t)) (X : ThinSet b u) := X.property.remove hu Y
  have val (Y : Inner b (u+t)) (X : ThinSet b u) :
      F (f Y X).val + F X.val.val = F Y.val.val := by
    rw [← add]
    apply congrArg F
    funext p
    change Y.val.val p - X.val.val p + X.val.val p = Y.val.val p
    omega
  have right (Y : Inner b (u+t)) (X Z : ThinSet b u) (eq : f Y X = f Y Z) : X = Z := by
    apply Subtype.ext
    apply Subtype.ext
    funext p
    have same := congrArg (fun V : Fiber n (boundaryHeight b) t => V.val p) eq
    change Y.val.val p - X.val.val p = Y.val.val p - Z.val.val p at same
    omega
  obtain ⟨Y₀, minY⟩ := finite_min (count_inner b (u+t))
    ((count_pos_iff (count_inner b (u+t))).mp hi) (fun y => F y.val.val)
  obtain ⟨X₀, minX⟩ := finite_min count ((count_pos_iff count).mp hm) (fun x => F x.val.val)
  have separate (Y : Inner b (u+t)) (X : ThinSet b u) (eq : f Y X₀ = f Y₀ X) : X = X₀ := by
    have same := congrArg (fun V : Fiber n (boundaryHeight b) t => F V.val) eq
    have left := val Y X₀
    have rightVal := val Y₀ X
    have center := val Y₀ X₀
    have y := minY Y
    have x := minX X
    dsimp only at same y x
    exact right Y₀ X X₀ (inj _ _ (by omega))
  let code : Sum (Inner b (u+t)) (ThinSet b u) → Option (Fiber n (boundaryHeight b) t)
    | .inl Y => some (f Y X₀)
    | .inr X => if X = X₀ then none else some (f Y₀ X)
  apply AllCPositivity.count_le_of_injection code _
    (count_sum (count_inner b (u+t)) count) (count_option (count_fiber b t))
  rintro (Y | X) (Z | W) eq
  · exact congrArg Sum.inl (X₀.property.remove_injective hu (t := t) (Option.some.inj eq))
  · dsimp only [code] at eq
    split at eq
    · contradiction
    · next ne => exact absurd (separate Y W (Option.some.inj eq)) ne
  · dsimp only [code] at eq
    split at eq
    · contradiction
    · next ne => exact absurd (separate Z X (Option.some.inj eq.symm)) ne
  · dsimp only [code] at eq
    split at eq <;> split at eq
    · next x w => rw [x,w]
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (right Y₀ _ _ (Option.some.inj eq))

theorem double_unique (thin : ∀ X : Fiber n (boundaryHeight b) 1, Thin b X)
    (pos : 1 ≤ signedStretch b 1) : interiorCount b 2 ≤ 1 := by
  by_cases h : 1 ≤ interiorCount b 2
  · let f (X : Fiber n (boundaryHeight b) 1) : ThinSet b 1 := ⟨X, thin X⟩
    have count : HasCount (ThinSet b 1) (signedStretch b 1) :=
      count_of_bijection f (fun _ _ he => congrArg (fun z : ThinSet b 1 => z.val) he)
        (fun y => ⟨y.val, Subtype.ext rfl⟩) (count_fiber b 1)
    have bound := thin_sum_bound (t := 1) (by decide : 1 ≤ 1) count pos h
    change interiorCount b 2 + signedStretch b 1 ≤ signedStretch b 1 + 1 at bound
    omega
  · omega

/-- At d−2, a family of thin points gives a quantitative gain whenever
    the next scale already has a relative interior hive. -/
theorem thin_degree_gain (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b (k+3))
    (count : HasCount (ThinSet b (k+1)) m) (hm : 1 ≤ m) (fix : FlatFixing b (k+2)) :
    k+3 + (k+3)*interiorCount b (k+1) + m ≤ 2*signedStretch b 1 := by
  obtain ⟨⟨X, thin⟩⟩ := (count_pos_iff count).mp hm
  have late := thin.late (by omega) (multi_of_degree pos degree (by omega))
  have h := volume_pos pos degree
  rw [short_volume pos degree late, ← Int.natCast_mul] at h
  have upper := thin_sum_bound (t := 1) (by omega) count hm ((interior_pos_iff pos (k+2)).mpr fix)
  change interiorCount b (k+2) + m ≤ signedStretch b 1 + 1 at upper
  omega

end Shift
end InteriorLR

#print axioms InteriorLR.Shift.thin_sum_bound
#print axioms InteriorLR.Shift.double_unique
#print axioms InteriorLR.Shift.thin_degree_gain
