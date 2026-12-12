import InteriorPacking

/-!
For any positive rank, many disjoint clear patches fit into a strictly
positive hive. At scale two this gives a uniform degree bound in the
multiplicity alone, with an exponential inequality in the degree.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Half

def center (i : Nat × Nat) : Pt :=
  (5 * ((i.1 : Int) - i.2 - 1) + 2, 5 * (i.2 : Int) + 2)

theorem index_bounds {m : Nat} {i : Nat × Nat} (mem : i ∈ freeIndex m) : i.2 < i.1 ∧ i.1 < m := by
  induction m with
  | zero => simp [freeIndex] at mem
  | succ m ih =>
    simp only [freeIndex, List.mem_append, List.mem_map, List.mem_range] at mem
    rcases mem with prev | ⟨j, less, rfl⟩
    · have := ih prev
      omega
    · exact ⟨less, Nat.lt_succ_self _⟩

theorem distinct_grid (m : Nat) : (freeIndex m).Nodup := by
  induction m with
  | zero => exact List.nodup_nil
  | succ m ih =>
    rw [freeIndex]
    refine List.pairwise_append.mpr ⟨ih, ?_, ?_⟩
    · exact List.pairwise_map.mpr (List.nodup_range.imp (fun ne eq => ne (Prod.mk.inj eq).2))
    · intro i old j fresh same
      have := index_bounds old
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp fresh
      subst i
      omega

def centers (m : Nat) := (freeIndex (m + 1)).map center

theorem centers_apart (m : Nat) : (centers m).Pairwise Apart := by
  apply List.pairwise_map.mpr
  apply (distinct_grid (m+1)).imp
  intro i j ne close
  unfold Near center at close
  apply ne
  exact Prod.ext (by omega) (by omega)

theorem centers_ready {S : Height} (strict : Strict n S) {m : Nat} (size : 5 * m < n) :
    ∀ p ∈ centers m, Patch n S p := by
  intro p hp q close
  refine ⟨?_, fun e dom _ => strict e dom⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have := index_bounds hi
  unfold Interior
  rcases close with rfl | ⟨dir, rfl⟩
  · dsimp only [center]
    omega
  · cases dir <;> dsimp only [neighbor, center] <;> omega

/-- A grid of 1+...+m independent toggles in rank n>5m. -/
theorem strict_count {u m : Nat} (S : Fiber n (boundaryHeight b) (2*u))
    (strict : Strict n S.val) (size : 5 * m < n) :
    2 ^ tri (m + 1) ≤ signedStretch b u * signedStretch b u := by
  have bound := packing S strict.compatible _ (centers_apart m) (centers_ready strict size)
  simpa only [centers, List.length_map, freeIndex_length] using bound

theorem triangle_grid (n : Nat) :
    tri (n - 1) ≤ 30 * tri ((n - 1) / 5 + 1) + 6 := by
  let m := (n - 1) / 5
  have upper : n - 1 ≤ 5 * m + 4 := by dsimp only [m]; omega
  apply Nat.le_trans (tri_mono upper)
  have s := two_mul_tri (5*m + 4)
  have t := two_mul_tri m
  rw [Nat.add_mul, Nat.mul_add, show 5*m*(5*m) = 25 * (m*m) by
    change 5*m*(5*m) = 5*5 * (m*m)
    ac_rfl, Nat.mul_add 4] at s
  change tri (5 * m + 4) ≤ 30 * tri (m + 1) + 6
  rw [show tri (m + 1) = tri m + m from rfl]
  omega

theorem grid_bound {u : Nat} (S : Fiber n (boundaryHeight b) (2*u))
    (strict : Strict n S.val) (pos : 1 ≤ signedStretch b u) :
    2 ^ tri (n-1) ≤ 64 * signedStretch b u ^ 60 := by
  by_cases hn : n = 0
  · subst n
    have := Nat.pow_pos (n := 60) pos
    change 1 ≤ 64 * signedStretch b u ^ 60
    omega
  let m := (n-1)/5
  have grid := strict_count S strict (m := m) (by dsimp only [m]; omega)
  calc
    _ ≤ 2 ^ (30 * tri (m+1) + 6) := Nat.pow_le_pow_right (by decide) (triangle_grid n)
    _ = 64 * (2 ^ tri (m+1)) ^ 30 := by
      rw [Nat.pow_add, Nat.mul_comm 30, Nat.pow_mul, Nat.mul_comm]
    _ ≤ 64 * (signedStretch b u * signedStretch b u) ^ 30 :=
      Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left grid _)
    _ = _ := by
      rw [show (60 : Nat) = 2*30 by decide, Nat.pow_mul, Nat.pow_succ _ 1, Nat.pow_one]

theorem pow_dom (c : Nat) (hc : 1 ≤ c) : c ≤ 2 ^ (c-1) := by
  cases c with
  | zero => omega
  | succ c =>
    change c+1 ≤ 2^c
    induction c with
    | zero => decide
    | succ c ih =>
      rw [Nat.pow_succ]
      have := ih (by omega)
      omega

theorem exp_degree {u : Nat} (S : Fiber n (boundaryHeight b) (2*u))
    (strict : Strict n S.val) (pos : 1 ≤ signedStretch b u)
    (degree : ExactDegree b d) : 2 ^ d ≤ 64 * signedStretch b u ^ 60 :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide) (degree.2 _ (lr_growth_degree_le b)))
    (grid_bound S strict pos)

theorem strict_growth {u : Nat} (S : Fiber n (boundaryHeight b) (2*u))
    (strict : Strict n S.val) (pos : 1 ≤ signedStretch b u) :
    GrowthDegree (signedStretch b) (60 * (signedStretch b u - 1) + 6) := by
  have bound := Nat.le_trans (grid_bound S strict pos)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pow_dom _ pos) 60))
  rw [← Nat.pow_mul, Nat.mul_comm (signedStretch b u - 1) 60,
    show (64 : Nat) = 2^6 by decide, ← Nat.pow_add, Nat.add_comm 6] at bound
  apply LeanCycles.growth_mono _ (lr_growth_degree_le b)
  apply Nat.le_of_not_gt
  intro gt
  have more := Nat.pow_le_pow_right (show 0 < 2 by decide) gt
  rw [Nat.pow_succ] at more
  have := Nat.pow_pos (n := 60 * (signedStretch b u - 1) + 6) (show 0 < 2 by decide)
  omega

/-- KTT finiteness for arbitrary rank and c when one scale-two integral
    hive has strictly positive slack on every domain rhombus. -/
theorem strict_two_laws (c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c →
      (∃ S : Fiber n (boundaryHeight b) 2, Strict n S.val) →
        ∃ F ∈ laws, ∀ t : Nat, signedStretch b t = F t := by
  obtain ⟨laws, cover⟩ := LeanCycles.lr_finite_laws_bounded_degree (60*(c-1)+6) c hc
  refine ⟨laws, fun n b mult inside => cover n b mult ?_⟩
  obtain ⟨S, strict⟩ := inside
  have bound := strict_growth (u := 1) S strict (by omega)
  rwa [mult] at bound

end Half
end InteriorLR

#print axioms InteriorLR.Half.strict_count
#print axioms InteriorLR.Half.grid_bound
#print axioms InteriorLR.Half.exp_degree
#print axioms InteriorLR.Half.strict_growth
#print axioms InteriorLR.Half.strict_two_laws
