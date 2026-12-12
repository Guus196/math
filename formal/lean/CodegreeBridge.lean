import BaryExists

namespace CodegreeBridge
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open GeneralLR EhrhartCells HiveLRArrays GrowthBary LeanCycles

theorem delayed_chain {rank : Nat} {boundary : PartitionBoundary rank}
    (base : Fiber rank (boundaryHeight boundary) 1) (depth : Nat) {scale : Nat}
    (positive : 0 < scale) (current : Fiber rank (boundaryHeight boundary) scale)
    (anchor : FlatOn rank current.val base.val)
    (delay : ∀ index, 1 ≤ index → index * 2 ≤ scale * 2 ^ depth → ¬ FlatFixing boundary index) :
    ∃ chain : List (Segment × Witness rank (boundaryHeight boundary)),
      TriChain chain ∧ chain.length = depth ∧
      ∀ entry ∈ chain, DomainRhombus (Inside rank) entry.1 ∧ rh current.val entry.1 = 0 := by
  induction depth generalizing scale with
  | zero => exact ⟨[], trivial, rfl, by simp⟩
  | succ depth previous =>
    have bound : scale * 2 ^ (depth + 1) = (scale + scale) * 2 ^ depth := by
      rw [Nat.pow_succ, Nat.add_mul, Nat.mul_two, Nat.mul_add]
    rw [bound] at delay
    have big := Nat.le_mul_of_pos_right (scale + scale) (by exact Nat.pow_pos (by decide : 0 < 2) :
      0 < 2 ^ depth)
    have opens : ∃ move : Cycle rank, Secure current.val move ∧
        ∃ edge, DomainRhombus (Inside rank) edge ∧ rh current.val edge = 0 ∧
          rh move.increment edge ≠ 0 := by
      apply Classical.byContradiction
      intro none
      apply delay scale positive (by omega)
      refine ⟨current, base, anchor, ?_⟩
      intro move safe edge domain flat
      exact Classical.byContradiction fun changes =>
        none ⟨move, safe, edge, domain, flat, changes⟩
    obtain ⟨move, safe, edge, domain, flat, changes⟩ := opens
    obtain ⟨other, eq⟩ := (secure_iff_fiber_neighbor current move).mp safe
    let next := addFiber current other
    have retains (side : Segment) (valid : DomainRhombus (Inside rank) side)
        (tight : rh next.val side = 0) : rh current.val side = 0 ∧ rh move.increment side = 0 := by
      have nonneg := current.property.1 side valid
      have also := other.property.1 side valid
      change rh (fun site => current.val site + other.val site) side = 0 at tight
      rw [GrowthBary.rh_add] at tight
      have plus : rh other.val side = rh current.val side + rh move.increment side := by
        rw [eq, GrowthBary.rh_add]
      omega
    obtain ⟨tail, tri, size, remaining⟩ := previous (by omega) next
      (fun side valid tight => anchor side valid (retains side valid tight).1) delay
    let step : Witness rank (boundaryHeight boundary) :=
      ⟨scale, current, move.increment, eq ▸ other.property.1, fun _ out => move.increment_boundary out⟩
    refine ⟨(edge, step) :: tail, triChain_cons tri changes ?_, by simp [size], ?_⟩
    · intro entry mem
      obtain ⟨valid, tight⟩ := remaining entry mem
      exact (retains _ valid tight).2
    · intro entry mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨domain, flat⟩
      · obtain ⟨valid, tight⟩ := remaining entry rest
        exact ⟨valid, (retains _ valid tight).1⟩

theorem codegree_le {rank : Nat} (boundary : PartitionBoundary rank)
    (positive : 1 ≤ signedStretch boundary 1) {degree coeff start : Nat}
    (growth : ∀ scale, start ≤ scale → signedStretch boundary scale ≤ coeff * scale ^ degree)
    {least : Nat} (minimal : ∀ index, 1 ≤ index → FlatFixing boundary index → least ≤ index) :
    least ≤ 2 ^ degree := by
  apply Classical.byContradiction
  intro large
  obtain ⟨base⟩ := LeanCycles.base_hive
    ((littlewood_richardson_hives (boundaryHeight_rim boundary)).hiveCount 1) positive
  have delayed : ∀ index, 1 ≤ index → index * 2 ≤ 1 * 2 ^ (degree + 1) →
      ¬ FlatFixing boundary index := by
    intro index pos within fix
    have min := minimal index pos fix
    rw [Nat.one_mul, Nat.pow_succ] at within
    omega
  obtain ⟨chain, tri, size, _⟩ :=
    delayed_chain (boundary := boundary) base (degree + 1) (Nat.le_refl 1) base
      (fun _ _ tight => tight) delayed
  have le := triChain_length_le boundary growth tri
  omega

theorem ktt33_iff_codegree :
    (∀ count, 1 ≤ count → ∃ laws : List (Nat → Nat),
      ∀ (rank : Nat) (boundary : PartitionBoundary rank), signedStretch boundary 1 = count →
        ∃ law ∈ laws, ∀ scale, signedStretch boundary scale = law scale) ↔
    (∃ limit : Nat → Nat, ∀ (rank : Nat) (boundary : PartitionBoundary rank) (least : Nat),
      1 ≤ signedStretch boundary 1 → 1 ≤ least → FlatFixing boundary least →
      (∀ index, 1 ≤ index → FlatFixing boundary index → least ≤ index) →
      signedStretch boundary least ≤ limit (signedStretch boundary 1)) := by
  constructor
  · intro finite
    obtain ⟨degree, growth⟩ := degree_bound_of_ktt33 finite
    have each : ∀ count, ∃ bound : Nat, 1 ≤ count →
        ∀ (rank : Nat) (boundary : PartitionBoundary rank) (least : Nat),
          signedStretch boundary 1 = count →
          (∀ index, 1 ≤ index → FlatFixing boundary index → least ≤ index) →
          signedStretch boundary least ≤ bound := by
      intro count
      by_cases pos : 1 ≤ count
      · obtain ⟨laws, cover⟩ := finite count pos
        let scales := List.range (2 ^ degree count + 1)
        refine ⟨(laws.map fun law => (scales.map law).sum).sum, ?_⟩
        intro _ rank boundary least base minimal
        have good : 1 ≤ signedStretch boundary 1 := by omega
        obtain ⟨coeff, start, upper⟩ := growth rank boundary good
        have le := codegree_le boundary good upper minimal
        rw [base] at le
        obtain ⟨law, member, same⟩ := cover rank boundary base
        rw [same]
        have inside : least ∈ scales := List.mem_range.mpr (by omega)
        exact Nat.le_trans (le_sum_of_mem (List.mem_map.mpr ⟨least, inside, rfl⟩) :
            law least ≤ (scales.map law).sum)
          (le_sum_of_mem (List.mem_map.mpr ⟨law, member, rfl⟩))
      · exact ⟨0, fun bad => absurd bad pos⟩
    obtain ⟨limit, uniform⟩ := Classical.axiomOfChoice each
    exact ⟨limit, fun rank boundary least positive _ _ minimal =>
      uniform _ positive rank boundary least rfl minimal⟩
  · rintro ⟨limit, bound⟩
    exact ktt33_of_codegree_bound limit bound

end CodegreeBridge

#check @CodegreeBridge.codegree_le
#print axioms CodegreeBridge.codegree_le
#check @CodegreeBridge.ktt33_iff_codegree
#print axioms CodegreeBridge.ktt33_iff_codegree
