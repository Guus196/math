import InteriorReversible

/-!
For any positive LR boundary, at each relatively interior scale the number
of boundary hives is at least twice the degree. Use the two extreme interior
hives for an additive functional which separates the entire fibre.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}


def Additive (F : Height → Int) : Prop :=
  ∀ x y, F (fun p => x p + y p) = F x + F y

theorem pair_bound (p : Pt) : ∀ l : List (Height × Height), ∃ N : Nat,
    ∀ q ∈ l, (q.1 p - q.2 p).natAbs < N
  | [] => ⟨0, fun _ mem => absurd mem List.not_mem_nil⟩
  | a :: l => by
    obtain ⟨N, hN⟩ := pair_bound p l
    refine ⟨N + (a.1 p - a.2 p).natAbs + 1, fun q mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | tail
    · omega
    · have := hN q tail
      omega

theorem separate_pairs : ∀ l : List (Height × Height), ∃ F : Height → Int, Additive F ∧
    ∀ q ∈ l, F q.1 = F q.2 → q.1 = q.2
  | [] => ⟨fun _ => 0, fun _ _ => rfl, fun _ mem => absurd mem List.not_mem_nil⟩
  | a :: l => by
    obtain ⟨G, add, good⟩ := separate_pairs l
    by_cases same : a.1 = a.2
    · refine ⟨G, add, fun q mem eq => ?_⟩
      rcases List.mem_cons.mp mem with rfl | tail
      · exact same
      · exact good q tail eq
    obtain ⟨p, diff⟩ : ∃ p : Pt, a.1 p ≠ a.2 p := by
      apply Classical.byContradiction
      intro none
      exact same (funext fun p => Classical.byContradiction fun ne => none ⟨p, ne⟩)
    obtain ⟨N, bound⟩ := pair_bound p (a :: l)
    let F (x : Height) := (N : Int) * G x + x p
    have lin : Additive F := by
      intro x y
      dsimp only [F]
      rw [add, Int.mul_add]
      omega
    refine ⟨F, lin, fun q mem eq => ?_⟩
    have small := bound q mem
    have pos : (N : Int) ≠ 0 := by omega
    dsimp only [F] at eq
    have dvd : (N : Int) ∣ q.1 p - q.2 p := by
      refine ⟨G q.2 - G q.1, ?_⟩
      rw [Int.mul_sub]
      omega
    have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by rw [Int.natAbs_ofNat]; exact small)
    rcases List.mem_cons.mp mem with rfl | tail
    · omega
    · exact good q tail (Int.eq_of_mul_eq_mul_left pos (by omega))

theorem separate_list (xs : List Height) :
    ∃ F : Height → Int, Additive F ∧ ∀ x ∈ xs, ∀ y ∈ xs, F x = F y → x = y := by
  obtain ⟨F, hF, good⟩ := separate_pairs (xs.flatMap fun x => xs.map fun y => (x, y))
  exact ⟨F, hF, fun x hx y hy => good (x, y)
    (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩)⟩

theorem separate_fiber (b : PartitionBoundary n) (t : Nat) :
    ∃ F : Height → Int, Additive F ∧
      ∀ x y : Fiber n (boundaryHeight b) t, F x.val = F y.val → x = y := by
  obtain ⟨xs, _, all, _⟩ := count_fiber b t
  obtain ⟨F, hF, sep⟩ := separate_list (xs.map Subtype.val)
  exact ⟨F, hF, fun x y eq => Subtype.ext (sep x.val (List.mem_map.mpr ⟨x, all x, rfl⟩)
    y.val (List.mem_map.mpr ⟨y, all y, rfl⟩) eq)⟩

theorem finite_min {α : Type} {k : Nat} (count : HasCount α k) (inh : Nonempty α)
    (f : α → Int) : ∃ x, ∀ y, f x ≤ f y := by
  obtain ⟨xs, _, all, _⟩ := count
  obtain ⟨a⟩ := inh
  have min : ∀ l : List α, ∃ x, f x ≤ f a ∧ ∀ y ∈ l, f x ≤ f y := by
    intro l
    induction l with
    | nil => exact ⟨a, Int.le_refl _, fun _ m => absurd m List.not_mem_nil⟩
    | cons y ys ih =>
      obtain ⟨x, hx, good⟩ := ih
      by_cases h : f x ≤ f y
      · refine ⟨x, hx, fun z m => ?_⟩
        rcases List.mem_cons.mp m with rfl | tail
        · exact h
        · exact good z tail
      · refine ⟨y, by omega, fun z m => ?_⟩
        rcases List.mem_cons.mp m with rfl | tail
        · omega
        · have := good z tail
          omega
  obtain ⟨x, _, good⟩ := min xs
  exact ⟨x, fun y => good y (all y)⟩

open Classical in
theorem lower_neighbors (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d)
    {t : Nat} {S : Fiber n (boundaryHeight b) t} (inner : RelInterior b S)
    {F : Height → Int} (add : Additive F)
    (inj : ∀ x y : Fiber n (boundaryHeight b) t, F x.val = F y.val → x = y)
    {xs : List (Fiber n (boundaryHeight b) t)} (all : ∀ y, y ∈ xs) :
    (d : Int) ≤ (xs.map fun y => hit (F y.val < F S.val)).sum := by
  rw [← filter_length_hits (fun y : Fiber n (boundaryHeight b) t => F y.val < F S.val)]
  apply Int.ofNat_le.mpr
  apply reversible_rank pos degree inner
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
  · exact ⟨x, List.mem_filter.mpr ⟨all x, by simpa using lt⟩, Or.inl eqx⟩
  · have right : F y.val < F S.val := by omega
    exact ⟨y, List.mem_filter.mpr ⟨all y, by simpa using right⟩, Or.inr eqy⟩

theorem shell_sum {α : Type} (f : α → Int) (P : α → Prop) (l u : Int) (order : l ≤ u)
    (bounds : ∀ x, P x → l ≤ f x ∧ f x ≤ u) (xs : List α) :
    (xs.map (fun x => hit (f x < l))).sum +
      (xs.map (fun x => hit (-f x < -u))).sum +
      (xs.map (fun x => hit (P x))).sum ≤ (xs.length : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    by_cases h : P x
    · have := bounds x h
      rw [hit_pos h, hit_neg (show ¬ f x < l by omega), hit_neg (show ¬ -f x < -u by omega)]
      omega
    · rw [hit_neg h]
      by_cases left : f x < l
      · rw [hit_pos left, hit_neg (show ¬ -f x < -u by omega)]
        omega
      · rw [hit_neg left]
        by_cases right : -f x < -u
        · rw [hit_pos right]
          omega
        · rw [hit_neg right]
          omega

/-- Count both sides of the hull of all interior integral hives. -/
theorem boundary_ge_twice_degree (degree : ExactDegree b d)
    {t : Nat} (fix : FlatFixing b t) :
    2 * d + interiorCount b t ≤ signedStretch b t := by
  have pos : 1 ≤ signedStretch b 1 := by
    obtain ⟨_, X, _⟩ := fix
    exact GrowthBary.pos_of_fiber X
  obtain ⟨xs, nd, all, len⟩ := count_fiber b t
  obtain ⟨F, add, inj⟩ := separate_fiber b t
  have inh := (count_pos_iff (count_inner b t)).mp ((interior_pos_iff pos t).mpr fix)
  obtain ⟨lo, hlo⟩ := finite_min (count_inner b t) inh (fun x => F x.val.val)
  obtain ⟨hi, hhi⟩ := finite_min (count_inner b t) inh (fun x => -F x.val.val)
  have lower := lower_neighbors pos degree lo.property add inj all
  have neg : Additive (fun x => -F x) := by
    intro x y
    dsimp only
    rw [add]
    omega
  have upper := lower_neighbors pos degree hi.property neg
    (fun x y eq => inj x y (Int.neg_inj.mp eq)) all
  have total := shell_sum (fun y : Fiber n (boundaryHeight b) t => F y.val)
    (RelInterior b) (F lo.val.val) (F hi.val.val) (hlo hi)
    (fun y hy => ⟨hlo ⟨y, hy⟩, Int.le_of_neg_le_neg (hhi ⟨y, hy⟩)⟩) xs
  rw [← count_hits nd all (count_inner b t), len] at total
  omega

theorem improved_sandwich (pos : 1 ≤ signedStretch b 1) :
    ∃ r d : Nat, 1 ≤ r ∧ FlatFixing b r ∧
      (∀ j, 1 ≤ j → FlatFixing b j → r ≤ j) ∧ ExactDegree b d ∧
      r ≤ d + 1 ∧ 2 * d + interiorCount b r ≤ signedStretch b r := by
  obtain ⟨r, d, hr, fix, least, degree, le, _⟩ := lr_codegree_sandwich pos
  exact ⟨r, d, hr, fix, least, degree, le, boundary_ge_twice_degree degree fix⟩

end InteriorLR

#print axioms InteriorLR.lower_neighbors
#print axioms InteriorLR.boundary_ge_twice_degree
#print axioms InteriorLR.improved_sandwich
