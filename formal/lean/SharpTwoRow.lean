import UniformGrowth

namespace LeanUniform

open HiveFlowTransport (PartitionBoundary)
open SchurBridge (partD)
open LatticeLaws (CountOf exists_of_count length_le_of_nodup_subset)

private def finish (rows : Nat) (target : Int) (path : Nat → Int) : Nat → Int :=
  fun idx => if idx ≤ rows then path idx else target

private theorem pre_same {rows : Nat} {orig ext : Nat → Int}
    (same : ∀ idx, idx < rows → ext idx = orig idx) :
    ∀ idx, idx ≤ rows → pre ext idx = pre orig idx
  | 0, _ => rfl
  | idx + 1, bound => by
    rw [pre_succ, pre_succ, pre_same same idx (by omega), same idx (by omega)]

private theorem balanced_count {rows count : Nat} {orig ext : Nat → Int} {target total : Int}
    (same : ∀ idx, idx < rows → ext idx = orig idx)
    (last : ext rows = total - target) (sum : pre orig rows = target + total)
    (inc : target ≤ total) (card : CountOf (Sol rows orig target) count) :
    CountOf (Sol (rows + 1) ext total) count := by
  have endSum := pre_same same rows (Nat.le_refl rows)
  have penult : ∀ path, Sol (rows + 1) ext total path → path rows = target := by
    intro path sol
    have top := sol.top (rows + 1) (by omega)
    have cap := sol.cap rows (by omega)
    have ballot := sol.ballot rows (by omega)
    omega
  refine CountOf.bij (finish rows total) (finish rows target) ?_ ?_ ?_ ?_ card
  · intro path sol
    refine ⟨by simpa [finish] using sol.zero, ?_, ?_, ?_, ?_⟩
    · intro idx bound
      simp [finish, show ¬idx ≤ rows by omega]
    · intro idx bound
      by_cases lt : idx < rows
      · simpa only [finish, if_pos (Nat.le_of_lt lt), if_pos (show idx + 1 ≤ rows by omega)] using sol.up idx lt
      · rw [show idx = rows by omega]
        simpa [finish, sol.top rows (Nat.le_refl _), show ¬rows + 1 ≤ rows by omega] using inc
    · intro idx bound
      by_cases lt : idx < rows
      · simp only [finish, if_pos (Nat.le_of_lt lt), if_pos (show idx + 1 ≤ rows by omega), same idx lt]
        exact sol.cap idx lt
      · rw [show idx = rows by omega]
        simp only [finish, if_neg (show ¬rows + 1 ≤ rows by omega), if_pos (Nat.le_refl rows),
          sol.top rows (Nat.le_refl _)]
        omega
    · intro idx bound
      by_cases lt : idx < rows
      · simp only [finish, if_pos (Nat.le_of_lt lt), if_pos (show idx + 1 ≤ rows by omega),
          pre_same same idx (Nat.le_of_lt lt)]
        exact sol.ballot idx lt
      · rw [show idx = rows by omega]
        simp only [finish, if_neg (show ¬rows + 1 ≤ rows by omega), if_pos (Nat.le_refl rows),
          sol.top rows (Nat.le_refl _)]
        omega
  · intro path sol
    refine ⟨by simpa [finish] using sol.zero, ?_, ?_, ?_, ?_⟩
    · intro idx bound
      by_cases eq : idx = rows
      · subst idx
        simpa [finish] using penult path sol
      · simp [finish, show ¬idx ≤ rows by omega]
    · intro idx lt
      simp only [finish, if_pos (Nat.le_of_lt lt), if_pos (show idx + 1 ≤ rows by omega)]
      exact sol.up idx (by omega)
    · intro idx lt
      simp only [finish, if_pos (Nat.le_of_lt lt), if_pos (show idx + 1 ≤ rows by omega), ← same idx lt]
      exact sol.cap idx (by omega)
    · intro idx lt
      simp only [finish, if_pos (Nat.le_of_lt lt), if_pos (show idx + 1 ≤ rows by omega),
        ← pre_same same idx (Nat.le_of_lt lt)]
      exact sol.ballot idx (by omega)
  · intro path sol
    funext idx
    by_cases bound : idx ≤ rows
    · simp [finish, bound]
    · simp [finish, bound, sol.top idx (by omega)]
  · intro path sol
    funext idx
    by_cases bound : idx ≤ rows
    · simp [finish, bound]
    · simp [finish, bound, sol.top idx (by omega)]

theorem two_letter_balanced_compression {rank : Nat} (bd : PartitionBoundary rank)
    (mu : ∀ idx, 2 ≤ idx → partD bd.mu idx = 0) (pos : 1 ≤ EhrhartCells.signedStretch bd 1) :
    ∃ (rows : Nat) (width : Nat → Int) (target : Int), rows ≤ EhrhartCells.signedStretch bd 1 + 2 ∧
      (∀ idx, idx < rows → 1 ≤ width idx) ∧ pre width rows = target + target ∧
      ∀ scale, CountOf (Sol rows (sc scale width) ((scale : Int) * target))
        (EhrhartCells.signedStretch bd scale) := by
  obtain ⟨rows, width, target, bound, widths, counts⟩ := two_letter_rank_compression bd mu pos
  have base := counts 1
  rw [sc_one, sc_one_mul] at base
  obtain ⟨path, sol⟩ := exists_of_count base (by omega)
  obtain ⟨low, high⟩ := sol.top_le
  by_cases eq : pre width rows = target + target
  · exact ⟨rows, width, target, bound, widths, eq, counts⟩
  by_cases deg : Degenerate rows width target
  · refine ⟨0, fun _ => 0, 0, by omega, fun idx lt => absurd lt (Nat.not_lt_zero idx),
      by simp [pre], fun scale => ?_⟩
    rw [countOf_unique (counts scale) (deg_count_one deg sol scale), Int.mul_zero]
    exact empty_count _
  let total := pre width rows - target
  let ext := fun idx => if idx < rows then width idx else total - target
  have larger : target < total := by unfold total; omega
  have same : ∀ idx, idx < rows → ext idx = width idx := fun idx lt => if_pos lt
  have last : ext rows = total - target := if_neg (Nat.lt_irrefl _)
  have sum : pre width rows = target + total := by unfold total; omega
  have balanced : pre ext (rows + 1) = total + total := by
    rw [pre_succ, pre_same same rows (Nat.le_refl _), last]; omega
  have positive : ∀ idx, idx < rows + 1 → 1 ≤ ext idx := by
    intro idx lt
    by_cases old : idx < rows
    · rw [same idx old]; exact widths idx old
    · rw [show idx = rows by omega, last]; omega
  have strict : ∀ idx, idx < rows + 1 → total + ext idx < pre ext (rows + 1) := by
    intro idx lt
    by_cases old : idx < rows
    · rw [same idx old]
      have small : target + width idx < pre width rows := by
        exact Int.lt_of_not_ge (fun ge => deg (Or.inr ⟨idx, old, ge⟩))
      omega
    · have nonzero : target ≠ 0 := fun zero => deg (Or.inl zero)
      rw [show idx = rows by omega, last]; omega
  have size := many_solutions positive (by omega : 1 ≤ total) (by omega) strict
    (balanced_count same last sum (Int.le_of_lt larger) base)
  refine ⟨rows + 1, ext, total, size, positive, balanced, fun scale => ?_⟩
  apply balanced_count _ _ _ _ (counts scale)
  · intro idx lt; simp only [sc, same idx lt]
  · simp only [sc, last, Int.mul_sub]
  · rw [pre_sc, sum, Int.mul_add]
  · exact Int.mul_le_mul_of_nonneg_left (Int.le_of_lt larger) (Int.ofNat_zero_le scale)

private theorem balanced_box {rows count size dim : Nat} {width : Nat → Int} {target : Int}
    (topEq : target = size) (balanced : pre width rows = target + target)
    (bound : rows ≤ dim + 3) (card : CountOf (Sol rows width target) count) :
    count ≤ (size + 1) ^ dim := by
  obtain ⟨paths, nodup, mem, len⟩ := card
  let code := fun path : Nat → Int => encL (fun idx => path (idx + 1)) dim
  have first : ∀ path, Sol rows width target path → 0 < rows → path 1 = 0 := by
    intro path sol lt
    have ballot := sol.ballot 0 lt
    have up := sol.up 0 lt
    rw [pre_zero, sol.zero] at ballot
    rw [sol.zero] at up
    exact Int.le_antisymm (by simpa using ballot) up
  have last : ∀ path, Sol rows width target path → ∀ idx, idx + 1 = rows → path idx = target - width idx := by
    intro path sol idx eq
    have top := sol.top (idx + 1) (by omega)
    have cap := sol.cap idx (by omega)
    have ballot := sol.ballot idx (by omega)
    have sum := pre_succ width idx
    rw [eq] at sum
    omega
  have inj : ∀ left ∈ paths, ∀ right ∈ paths, code left = code right → left = right := by
    intro left hl right hr eq
    have leftSol := (mem left).mpr hl
    have rightSol := (mem right).mpr hr
    funext idx
    by_cases beyond : rows ≤ idx
    · rw [leftSol.top idx beyond, rightSol.top idx beyond]
    by_cases zero : idx = 0
    · rw [zero, leftSol.zero, rightSol.zero]
    by_cases one : idx = 1
    · rw [one, first left leftSol (by omega), first right rightSol (by omega)]
    by_cases endIdx : idx + 1 = rows
    · rw [last left leftSol idx endIdx, last right rightSol idx endIdx]
    unfold code at eq
    have value := encL_inj dim eq (idx - 1) (by omega) (by omega)
    simpa only [show idx - 1 + 1 = idx by omega] using value
  have sub : ∀ item ∈ paths.map code, item ∈ boxV (vals0 size) dim := by
    intro item inside
    obtain ⟨path, hp, rfl⟩ := List.mem_map.mp inside
    have sol := (mem path).mpr hp
    apply encL_mem
    intro idx _ _
    by_cases beyond : rows ≤ idx + 1
    · rw [sol.top _ beyond, topEq]
      exact mem_vals0 (Int.ofNat_zero_le _) (Int.le_refl _)
    · have lo := (sol.tele (idx + 1) 0 (by omega) (by omega)).1
      have hi := (sol.tele rows (idx + 1) (by omega) (by omega)).1
      have start := sol.zero
      have stop := sol.top rows (by omega)
      exact mem_vals0 (by omega) (by omega)
  have le := length_le_of_nodup_subset (nodup_map_on nodup inj) sub
  rw [List.length_map, len, length_boxV, length_vals0] at le
  exact le

theorem two_letter_sharp_box {rank : Nat} (bd : PartitionBoundary rank)
    (mu : ∀ idx, 2 ≤ idx → partD bd.mu idx = 0) (pos : 1 ≤ EhrhartCells.signedStretch bd 1) :
    ∃ size : Nat, ∀ scale : Nat, EhrhartCells.signedStretch bd scale ≤
      (scale * size + 1) ^ (EhrhartCells.signedStretch bd 1 - 1) := by
  obtain ⟨rows, width, target, bound, _, balanced, counts⟩ := two_letter_balanced_compression bd mu pos
  have base := counts 1
  rw [sc_one, sc_one_mul] at base
  obtain ⟨_, sol⟩ := exists_of_count base (by omega)
  refine ⟨target.toNat, fun scale => balanced_box ?_ ?_ (by omega) (counts scale)⟩
  · rw [Int.natCast_mul, Int.toNat_of_nonneg sol.top_le.1]
  · rw [pre_sc, balanced, Int.mul_add]

theorem two_letter_sharp_growth {rank : Nat} (bd : PartitionBoundary rank)
    (mu : ∀ idx, 2 ≤ idx → partD bd.mu idx = 0) (pos : 1 ≤ EhrhartCells.signedStretch bd 1) :
    ∃ factor : Nat, ∀ scale : Nat, 1 ≤ scale → EhrhartCells.signedStretch bd scale ≤
      factor * scale ^ (EhrhartCells.signedStretch bd 1 - 1) := by
  obtain ⟨size, box⟩ := two_letter_sharp_box bd mu pos
  refine ⟨(size + 1) ^ (EhrhartCells.signedStretch bd 1 - 1), fun scale positive => ?_⟩
  rw [← Nat.mul_pow, Nat.mul_comm (size + 1), Nat.mul_add, Nat.mul_one]
  exact Nat.le_trans (box scale) (Nat.pow_le_pow_left (by omega) _)

end LeanUniform

#print axioms LeanUniform.two_letter_balanced_compression
#print axioms LeanUniform.two_letter_sharp_box
#print axioms LeanUniform.two_letter_sharp_growth
