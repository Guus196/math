import InteriorResidues

/-! Boundary growth via one residue class of simple cycle neighbors. -/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

variable {q t u : Nat}

theorem shell_residue_sum {α : Type} (f : α → Int) (P R : α → Prop) (l u : Int)
    (order : l ≤ u) (bounds : ∀ x, P x → l ≤ f x ∧ f x ≤ u)
    (out : ∀ x, R x → ¬P x) (xs : List α) :
    (xs.map (fun x => hit (f x < l ∧ ¬R x))).sum +
      (xs.map (fun x => hit (-f x < -u ∧ ¬R x))).sum +
      (xs.map (fun x => hit (P x))).sum +
      (xs.map (fun x => hit (R x))).sum ≤ (xs.length : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    by_cases h : R x
    · rw [hit_pos h, hit_neg (out x h), hit_neg (show ¬(f x < l ∧ ¬R x) from fun a => a.2 h),
        hit_neg (show ¬(-f x < -u ∧ ¬R x) from fun a => a.2 h)]
      omega
    · rw [hit_neg h, hit_and, hit_and, hit_pos h, Int.mul_one, Int.mul_one]
      by_cases good : P x
      · have := bounds x good
        rw [hit_pos good, hit_neg (show ¬ f x < l by omega), hit_neg (show ¬ -f x < -u by omega)]
        omega
      · rw [hit_neg good]
        by_cases left : f x < l
        · rw [hit_pos left, hit_neg (show ¬ -f x < -u by omega)]
          omega
        · rw [hit_neg left]
          by_cases right : -f x < -u
          · rw [hit_pos right]
            omega
          · rw [hit_neg right]
            omega

theorem boundary_with_residue (degree : ExactDegree b d) (fix : FlatFixing b t)
    {R : Fiber n (boundaryHeight b) t → Prop} (hq : 2 ≤ q) (one : OneResidue q R)
    (out : ∀ x, R x → ¬RelInterior b x) {N : Nat} (count : HasCount {x // R x} N) :
    2 * d + interiorCount b t + N ≤ signedStretch b t + 2 := by
  have pos : 1 ≤ signedStretch b 1 := by
    obtain ⟨_, X, _⟩ := fix
    exact GrowthBary.pos_of_fiber X
  obtain ⟨xs, nd, all, len⟩ := count_fiber b t
  obtain ⟨F, add, inj⟩ := separate_fiber b t
  have inh := (count_pos_iff (count_inner b t)).mp ((interior_pos_iff pos t).mpr fix)
  obtain ⟨lo, hlo⟩ := finite_min (count_inner b t) inh (fun x => F x.val.val)
  obtain ⟨hi, hhi⟩ := finite_min (count_inner b t) inh (fun x => -F x.val.val)
  have lower := lower_outside pos degree lo.property hq one add inj all
  have neg : Additive (fun x => -F x) := by
    intro x y
    dsimp only
    rw [add]
    omega
  have upper := lower_outside pos degree hi.property hq one neg
    (fun x y eq => inj x y (Int.neg_inj.mp eq)) all
  have total := shell_residue_sum (fun y : Fiber n (boundaryHeight b) t => F y.val)
    (RelInterior b) R (F lo.val.val) (F hi.val.val) (hlo hi)
    (fun y hy => ⟨hlo ⟨y, hy⟩, Int.le_of_neg_le_neg (hhi ⟨y, hy⟩)⟩) out xs
  rw [← count_hits nd all (count_inner b t), ← count_hits nd all count, len] at total
  omega

abbrev Outer (b : PartitionBoundary n) (u : Nat) :=
  {z : Fiber n (boundaryHeight b) u // ¬ RelInterior b z}

theorem count_outer (b : PartitionBoundary n) (u : Nat) :
    ∃ B, HasCount (Outer b u) B ∧ signedStretch b u = interiorCount b u + B := by
  classical
  obtain ⟨xs, nd, all, len⟩ := count_fiber b u
  let ys := xs.filter (fun y => decide (¬RelInterior b y))
  have count : HasCount (Outer b u) ys.length :=
    count_of_list (xs := ys) (nd.filter _) (fun y => by simp [ys, List.mem_filter, all y])
  refine ⟨ys.length, count, ?_⟩
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add, count_hits nd all (count_inner b u), count_hits nd all count,
    ← sum_map_add, ← len, ← sum_map_one]
  exact sum_map_congr _ fun y => by rw [hit_not]; omega

theorem count_image {α β : Type} {N : Nat} (f : α → β)
    (inj : ∀ ⦃x y⦄, f x = f y → x = y) (count : HasCount α N) :
    HasCount {y : β // ∃ x, f x = y} N := by
  obtain ⟨xs, nd, all, rfl⟩ := count
  rw [← List.length_map (f := f)]
  exact count_of_list (List.pairwise_map.mpr (nd.imp (fun ne eq => ne (inj eq))))
    (fun y => ⟨fun m => by obtain ⟨x, _, eq⟩ := List.mem_map.mp m; exact ⟨x, eq⟩,
      fun ⟨x, eq⟩ => List.mem_map.mpr ⟨x, all x, eq⟩⟩)

def dilate {h : Height} (q : Nat) (x : Fiber n h u) : Fiber n h (q * u) :=
  ⟨fun p => (q : Int) * x.val p, fun e dom => by
    rw [GrowthBary.rh_smul]
    exact Int.mul_nonneg (by omega) (x.property.1 e dom),
   fun p rim => by
    dsimp only
    rw [x.property.2 p rim, scaled, scaled, Int.natCast_mul, Int.mul_assoc]⟩

theorem dilate_injective {h : Height} (hq : 0 < q) {x y : Fiber n h u}
    (eq : dilate q x = dilate q y) : x = y := by
  apply Subtype.ext
  funext p
  apply Int.eq_of_mul_eq_mul_left (show (q : Int) ≠ 0 by omega)
  exact congrArg (fun z : Fiber n h (q*u) => z.val p) eq

theorem interior_of_dilate {x : Fiber n (boundaryHeight b) u}
    (inner : RelInterior b (dilate q x)) : RelInterior b x := by
  intro e dom zero
  apply inner e dom
  change rh (fun p => (q : Int) * x.val p) e = 0
  rw [GrowthBary.rh_smul, zero, Int.mul_zero]

/-- At every dilation q ≥ 2 with an interior hive the boundary count
    grows by at least 2d−2 from its value at the original scale. -/
theorem boundary_growth (degree : ExactDegree b d) (hq : 2 ≤ q)
    (fix : FlatFixing b (q * u)) :
    2 * d + interiorCount b (q * u) + signedStretch b u ≤
      signedStretch b (q * u) + interiorCount b u + 2 := by
  let f (z : Outer b u) := dilate q z.val
  let R (y : Fiber n (boundaryHeight b) (q * u)) := ∃ z, f z = y
  have one : OneResidue q R := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ p
    exact ⟨x.val.val p - y.val.val p, (Int.mul_sub _ _ _).symm⟩
  have out : ∀ y, R y → ¬RelInterior b y := by
    rintro _ ⟨x, rfl⟩ h
    exact x.property (interior_of_dilate h)
  obtain ⟨_, counted, sum⟩ := count_outer b u
  have image := count_image f (fun _ _ h => Subtype.ext (dilate_injective (by omega) h)) counted
  have bound := boundary_with_residue degree fix hq one out image
  omega

end InteriorLR

#print axioms InteriorLR.boundary_with_residue
#print axioms InteriorLR.boundary_growth
