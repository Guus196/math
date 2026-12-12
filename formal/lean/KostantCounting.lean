import KostantCycles

namespace EhrhartCells.TypeA.Kostant

def allocationBalance : List (Root n) → List Nat → Lattice n
  | a :: as, q :: qs => add (multiples q a.vector) (allocationBalance as qs)
  | _, _ => zero

def Allocation (roots : List (Root n)) (v : Lattice n) :=
  {qs : List Nat // qs.length = roots.length ∧ allocationBalance roots qs = v}

def allocations : List (Root n) → Lattice n → List (List Nat)
  | [], v => if ∀ i, v i = 0 then [[]] else []
  | a :: as, v => (List.range (cutoff (grading n) 0 v)).flatMap fun q =>
    (allocations as (sub v (multiples q a.vector))).map (List.cons q)

theorem allocation_height_nonnegative (roots : List (Root n)) (qs : List Nat) :
    0 ≤ (grading n).height (allocationBalance roots qs) := by
  induction roots generalizing qs with
  | nil => simp [allocationBalance, Grading.zero_height]
  | cons a as ih =>
    cases qs with
    | nil => simp [allocationBalance, Grading.zero_height]
    | cons q qs =>
      simp only [allocationBalance, Grading.add_height, Grading.multiple_height]
      exact Int.add_nonneg (Int.mul_nonneg (Int.ofNat_zero_le _)
        (Int.le_of_lt (root_positive a))) (ih qs)

theorem sub_add_cancel (u v : Lattice n) : add u (sub v u) = v := by
  funext i
  simp only [add, sub]
  omega

theorem add_sub_cancel (u v : Lattice n) : sub (add u v) u = v := by
  funext i
  simp only [add, sub]
  omega

theorem mem_allocations (roots : List (Root n)) (v : Lattice n) (qs : List Nat) :
    qs ∈ allocations roots v ↔ qs.length = roots.length ∧ allocationBalance roots qs = v := by
  induction roots generalizing v qs with
  | nil =>
    have eq : (∀ i, v i = 0) ↔ zero = v :=
      ⟨fun h => funext (fun i => (h i).symm), fun h i => congrFun h.symm i⟩
    cases qs <;> simp [allocations, allocationBalance, eq]
  | cons a as ih =>
    cases qs with
    | nil => simp [allocations]
    | cons q qs =>
      constructor
      · intro mem
        obtain ⟨p, _, lp⟩ := List.mem_flatMap.mp mem
        obtain ⟨rs, hrs, same⟩ := List.mem_map.mp lp
        obtain ⟨rfl, rfl⟩ := List.cons.inj same
        obtain ⟨len, h⟩ := (ih _ _).mp hrs
        exact ⟨by simp [len], by rw [allocationBalance, h, sub_add_cancel]⟩
      · rintro ⟨len, eq⟩
        have balance := congrArg (grading n).height eq
        simp only [allocationBalance, Grading.add_height, Grading.multiple_height] at balance
        have ha := root_positive a
        have hr := allocation_height_nonnegative as qs
        have hq := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (grading n).height a.vector by omega)
          (Int.ofNat_zero_le q)
        simp only [Int.mul_one] at hq
        have upper : q < cutoff (grading n) 0 v := by unfold cutoff; omega
        have h : allocationBalance as qs = sub v (multiples q a.vector) := by
          rw [← eq, allocationBalance, add_sub_cancel]
        exact List.mem_flatMap.mpr ⟨q, List.mem_range.mpr upper,
          List.mem_map.mpr ⟨qs, (ih _ _).mpr ⟨by simpa using len, h⟩, rfl⟩⟩

theorem allocations_nodup (roots : List (Root n)) (v : Lattice n) :
    (allocations roots v).Nodup := by
  induction roots generalizing v with
  | nil =>
    unfold allocations
    split <;> simp
  | cons a as ih =>
    unfold allocations
    apply List.pairwise_flatMap.mpr
    constructor
    · intro q _
      exact List.pairwise_map.mpr ((ih _).imp (fun ne eq => ne (List.cons.inj eq).2))
    · apply (List.nodup_range).imp
      intro p q ne x hx y hy eq
      obtain ⟨xs, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨ys, _, rfl⟩ := List.mem_map.mp hy
      exact ne (List.cons.inj eq).1

theorem natSum_cast (xs : List Nat) : (xs.sum : Int) = (xs.map (fun x : Nat => (x : Int))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem coefficient_eq_length (roots : List (Root n)) (v : Lattice n) :
    coefficient roots v = ((allocations roots v).length : Int) := by
  induction roots generalizing v with
  | nil =>
    simp only [coefficient, delta, allocations]
    split <;> rfl
  | cons a as ih =>
    simp only [coefficient, S, partialSum_as_list, allocations, List.length_flatMap, natSum_cast,
      List.map_map, Function.comp_apply, List.length_map, ih]
    rfl

theorem allocation_annihilated (c : Lattice n) (roots : List (Root n)) (qs : List Nat)
    (h : ∀ a ∈ roots, weightedSum c a.vector = 0) :
    weightedSum c (allocationBalance roots qs) = 0 := by
  induction roots generalizing qs with
  | nil => exact weightedSum_zero c
  | cons a as ih =>
    cases qs with
    | nil => exact weightedSum_zero c
    | cons q qs =>
      have hmul : weightedSum c (multiples q a.vector) = (q : Int) * weightedSum c a.vector :=
        (linearGrading c).multiple_height q a.vector
      simp [allocationBalance, weightedSum_add, hmul, h a (by simp),
        ih qs (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem coefficient_supported_on_form (c : Lattice n) (roots : List (Root n))
    (h : ∀ a ∈ roots, weightedSum c a.vector = 0) (v : Lattice n)
    (ne : weightedSum c v ≠ 0) : coefficient roots v = 0 := by
  have empty : allocations roots v = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro qs hqs
    obtain ⟨_, eq⟩ := (mem_allocations roots v qs).mp hqs
    exact ne (eq ▸ allocation_annihilated c roots qs h)
  rw [coefficient_eq_length, empty]
  rfl

end EhrhartCells.TypeA.Kostant
