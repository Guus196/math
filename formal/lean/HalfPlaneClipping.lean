import HomogeneousTriangles

namespace EhrhartCells.Homogeneous

namespace Triangle

/-- A new homogeneous ray in the relative interior of the first edge. -/
def edge (T : Triangle) (k l : Int) : Row := add (scale k T.a) (scale l T.b)

private theorem edge_pos (T : Triangle) {k l : Int} (hk : 0 < k) (hl : 0 < l) :
    0 < (T.edge k l).1 :=
  Int.add_pos (Int.mul_pos hk T.a_pos) (Int.mul_pos hl T.b_pos)

def splitLeft (T : Triangle) {k l : Int} (hk : 0 < k) (hl : 0 < l) : Triangle where
  a := T.a
  b := T.edge k l
  c := T.c
  a_pos := T.a_pos
  b_pos := T.edge_pos hk hl
  c_pos := T.c_pos
  oriented := by
    have eq : det T.a (T.edge k l) T.c = l * det T.a T.b T.c := by
      simp only [edge, add, scale, det]
      homogeneous_ring
    rw [eq]
    exact Int.mul_pos hl T.oriented

def splitRight (T : Triangle) {k l : Int} (hk : 0 < k) (hl : 0 < l) : Triangle where
  a := T.edge k l
  b := T.b
  c := T.c
  a_pos := T.edge_pos hk hl
  b_pos := T.b_pos
  c_pos := T.c_pos
  oriented := by
    have eq : det (T.edge k l) T.b T.c = k * det T.a T.b T.c := by
      simp only [edge, add, scale, det]
      homogeneous_ring
    rw [eq]
    exact Int.mul_pos hk T.oriented

variable (T : Triangle) {k l : Int} (hk : 0 < k) (hl : 0 < l)

private theorem splitLeft_cramer (p : Row) :
    cramer (T.splitLeft hk hl).a (T.splitLeft hk hl).b (T.splitLeft hk hl).c p =
      (l * det p T.b T.c - k * det T.a p T.c, det T.a p T.c, l * det T.a T.b p) := by
  apply Prod.ext
  · simp only [splitLeft, cramer, edge, add, scale, det]
    homogeneous_ring
  · apply Prod.ext <;> simp only [splitLeft, cramer, edge, add, scale, det] <;> homogeneous_ring

private theorem splitRight_cramer (p : Row) :
    cramer (T.splitRight hk hl).a (T.splitRight hk hl).b (T.splitRight hk hl).c p =
      (det p T.b T.c, k * det T.a p T.c - l * det p T.b T.c, k * det T.a T.b p) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> simp only [splitRight, cramer, edge, add, scale, det] <;> homogeneous_ring

theorem splitLeft_member_iff (strict : Bool) (p : Row) :
    (T.splitLeft hk hl).Member strict p ↔
      Coeff strict (l * det p T.b T.c - k * det T.a p T.c) ∧
        Coeff strict (det T.a p T.c) ∧ Coeff strict (det T.a T.b p) := by
  rw [Member, T.splitLeft_cramer hk hl]
  simp only [Signs, coeff_mul_iff hl]

theorem splitRight_member_iff (strict : Bool) (p : Row) :
    (T.splitRight hk hl).Member strict p ↔
      Coeff strict (det p T.b T.c) ∧ Coeff strict (k * det T.a p T.c - l * det p T.b T.c) ∧
        Coeff strict (det T.a T.b p) := by
  rw [Member, T.splitRight_cramer hk hl]
  simp only [Signs, coeff_mul_iff hk]

theorem splitLeft_subset (strict : Bool) (p : Row) (mem : (T.splitLeft hk hl).Member strict p) :
    T.Member strict p := by
  obtain ⟨side, b, c⟩ := (T.splitLeft_member_iff hk hl strict p).mp mem
  have kb := (coeff_mul_iff hk).mpr b
  refine ⟨(coeff_mul_iff hl).mp ?_, b, c⟩
  cases strict <;> simp only [cramer, Coeff, Bool.false_eq_true, if_false, if_true] at * <;> omega

theorem splitRight_subset (strict : Bool) (p : Row) (mem : (T.splitRight hk hl).Member strict p) :
    T.Member strict p := by
  obtain ⟨a, side, c⟩ := (T.splitRight_member_iff hk hl strict p).mp mem
  have la := (coeff_mul_iff hl).mpr a
  refine ⟨a, (coeff_mul_iff hk).mp ?_, c⟩
  cases strict <;> simp only [cramer, Coeff, Bool.false_eq_true, if_false, if_true] at * <;> omega

/-- Splitting at a point in the relative interior of the first edge gives
    exact closed coverage. -/
theorem split_cover (p : Row) (mem : T.Member false p) :
    (T.splitLeft hk hl).Member false p ∨ (T.splitRight hk hl).Member false p := by
  obtain ⟨a, b, c⟩ := mem
  by_cases side : 0 ≤ l * det p T.b T.c - k * det T.a p T.c
  · exact Or.inl ((T.splitLeft_member_iff hk hl false p).mpr ⟨side, b, c⟩)
  · exact Or.inr ((T.splitRight_member_iff hk hl false p).mpr ⟨a, by
      change 0 ≤ k * det T.a p T.c - l * det p T.b T.c
      omega, c⟩)

theorem split_separated : Separated (T.splitLeft hk hl) (T.splitRight hk hl) := by
  intro p left right
  have a := (T.splitLeft_member_iff hk hl true p).mp left |>.1
  have b := (T.splitRight_member_iff hk hl true p).mp right |>.2.1
  change 0 < l * det p T.b T.c - k * det T.a p T.c at a
  change 0 < k * det T.a p T.c - l * det p T.b T.c at b
  omega

theorem splitLeft_valid (r : Row) (valid : T.Valid r) : (T.splitLeft hk hl).Valid r := by
  refine ⟨valid.1, ?_, valid.2.2⟩
  change 0 ≤ slack r (T.edge k l)
  rw [edge, slack_edge]
  exact Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt hk) valid.1)
    (Int.mul_nonneg (Int.le_of_lt hl) valid.2.1)

theorem splitRight_valid (r : Row) (valid : T.Valid r) : (T.splitRight hk hl).Valid r :=
  ⟨(T.splitLeft_valid hk hl r valid).2.1, valid.2.1, valid.2.2⟩

end Triangle

/-- One cut preserves all earlier vertex inequalities and pairwise open
    separation. Coverage is asserted on the strict side of this cut. -/
structure Clipping (T : Triangle) (r : Row) where
  cells : List Triangle
  valid : ∀ U ∈ cells, U.Valid r
  preserves : ∀ U ∈ cells, ∀ s, T.Valid s → U.Valid s
  subset : ∀ U ∈ cells, ∀ strict p, U.Member strict p → T.Member strict p
  covered : ∀ p, 0 < slack r p → T.Member false p → ∃ U ∈ cells, U.Member false p
  separated : cells.Pairwise Separated

namespace Clipping

private def keep (T : Triangle) (r : Row) (valid : T.Valid r) : Clipping T r where
  cells := [T]
  valid := by intro U mem; simp only [List.mem_singleton] at mem; simpa only [mem] using valid
  preserves := by intro U mem s old; simp only [List.mem_singleton] at mem; simpa only [mem] using old
  subset := by intro U mem b p h; simp only [List.mem_singleton] at mem; simpa only [mem] using h
  covered := fun p _ mem => ⟨T, by simp, mem⟩
  separated := by simp

private def discard (T : Triangle) (r : Row)
    (ha : slack r T.a ≤ 0) (hb : slack r T.b ≤ 0) (hc : slack r T.c ≤ 0) : Clipping T r where
  cells := []
  valid := by simp
  preserves := by simp
  subset := by simp
  covered := by
    intro p hp mem
    have nonpositive := T.slack_nonpos r p ha hb hc mem
    omega
  separated := by simp

private def transport {T U : Triangle} {r : Row}
    (memEq : ∀ strict p, U.Member strict p ↔ T.Member strict p)
    (validEq : ∀ s, U.Valid s ↔ T.Valid s) (clip : Clipping U r) : Clipping T r where
  cells := clip.cells
  valid := clip.valid
  preserves := fun V hV s hs => clip.preserves V hV s ((validEq s).mpr hs)
  subset := fun V hV strict p hp => (memEq strict p).mp (clip.subset V hV strict p hp)
  covered := fun p hp h => clip.covered p hp ((memEq false p).mpr h)
  separated := clip.separated

private def merge {T : Triangle} {r : Row} {k l : Int} {hk : 0 < k} {hl : 0 < l}
    (left : Clipping (T.splitLeft hk hl) r) (right : Clipping (T.splitRight hk hl) r) :
    Clipping T r where
  cells := left.cells ++ right.cells
  valid := by
    intro U hU
    exact (List.mem_append.mp hU).elim (left.valid U) (right.valid U)
  preserves := by
    intro U hU s hs
    exact (List.mem_append.mp hU).elim
      (fun mem => left.preserves U mem s (T.splitLeft_valid hk hl s hs))
      (fun mem => right.preserves U mem s (T.splitRight_valid hk hl s hs))
  subset := by
    intro U hU strict p hp
    exact (List.mem_append.mp hU).elim
      (fun mem => T.splitLeft_subset hk hl strict p (left.subset U mem strict p hp))
      (fun mem => T.splitRight_subset hk hl strict p (right.subset U mem strict p hp))
  covered := by
    intro p hp mem
    rcases T.split_cover hk hl p mem with inLeft | inRight
    · obtain ⟨U, hU, inside⟩ := left.covered p hp inLeft
      exact ⟨U, List.mem_append.mpr (Or.inl hU), inside⟩
    · obtain ⟨U, hU, inside⟩ := right.covered p hp inRight
      exact ⟨U, List.mem_append.mpr (Or.inr hU), inside⟩
  separated := by
    refine List.pairwise_append.mpr ⟨left.separated, right.separated, ?_⟩
    intro U hU V hV p a b
    exact T.split_separated hk hl p (left.subset U hU true p a) (right.subset V hV true p b)

private def Nonpositive (T : Triangle) (r : Row) : Prop :=
  slack r T.a ≤ 0 ∧ slack r T.b ≤ 0 ∧ slack r T.c ≤ 0

private def Crosses (T : Triangle) (r : Row) : Prop :=
  (0 < slack r T.a ∧ slack r T.b < 0) ∨ (slack r T.a < 0 ∧ 0 < slack r T.b)

private instance (T : Triangle) (r : Row) : Decidable (T.Valid r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
private instance (T : Triangle) (r : Row) : Decidable (Nonpositive T r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
private instance (T : Triangle) (r : Row) : Decidable (Crosses T r) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

private def pivot (r : Row) (T : Triangle) : Triangle :=
  if Crosses T r then T else if Crosses T.cycle r then T.cycle else T.cycle.cycle

private theorem pivot_crosses (r : Row) (T : Triangle)
    (good : ¬ T.Valid r) (bad : ¬ Nonpositive T r) : Crosses (pivot r T) r := by
  unfold pivot
  split
  · assumption
  · split
    · assumption
    · simp only [Triangle.Valid, Nonpositive, Crosses, Triangle.cycle] at *
      omega

private theorem pivot_member (r : Row) (T : Triangle) (strict : Bool) (p : Row) :
    (pivot r T).Member strict p ↔ T.Member strict p := by
  unfold pivot
  split
  · rfl
  · split <;> simp only [Triangle.cycle_member_iff]

private theorem pivot_valid (r : Row) (T : Triangle) (s : Row) :
    (pivot r T).Valid s ↔ T.Valid s := by
  unfold pivot
  split
  · rfl
  · split <;> simp only [Triangle.cycle_valid_iff]

private def active (r : Row) (T : Triangle) : Nat :=
  (if slack r T.a = 0 then 0 else 1) +
  (if slack r T.b = 0 then 0 else 1) +
  (if slack r T.c = 0 then 0 else 1)

private theorem pivot_active (r : Row) (T : Triangle) : active r (pivot r T) = active r T := by
  unfold pivot
  split
  · rfl
  · split <;> simp only [active, Triangle.cycle] <;> omega

private structure EdgeCut (T : Triangle) (r : Row) where
  k : Int
  l : Int
  hk : 0 < k
  hl : 0 < l
  zero : slack r (T.edge k l) = 0
  a_ne : slack r T.a ≠ 0
  b_ne : slack r T.b ≠ 0

private def edgeCut (T : Triangle) (r : Row) (cross : Crosses T r) : EdgeCut T r := by
  by_cases ha : 0 < slack r T.a
  · have hb : slack r T.b < 0 := by
      simp only [Crosses] at cross
      omega
    refine ⟨-slack r T.b, slack r T.a, by omega, ha, ?_, by omega, by omega⟩
    rw [Triangle.edge, slack_edge]
    homogeneous_ring
  · have sign : slack r T.a < 0 ∧ 0 < slack r T.b := by
      simp only [Crosses] at cross
      omega
    refine ⟨slack r T.b, -slack r T.a, sign.2, by omega, ?_, by omega, by omega⟩
    rw [Triangle.edge, slack_edge]
    homogeneous_ring

private theorem left_active {r : Row} {T : Triangle} (E : EdgeCut T r) :
    active r (T.splitLeft E.hk E.hl) < active r T := by
  simp only [active, Triangle.splitLeft, E.zero, E.a_ne, E.b_ne, if_true, if_false]
  omega

private theorem right_active {r : Row} {T : Triangle} (E : EdgeCut T r) :
    active r (T.splitRight E.hk E.hl) < active r T := by
  simp only [active, Triangle.splitRight, E.zero, E.a_ne, E.b_ne, if_true, if_false]
  omega

private def clipAux (r : Row) (fuel : Nat) (T : Triangle)
    (enough : active r T ≤ fuel) : Clipping T r :=
  if good : T.Valid r then keep T r good
  else if bad : Nonpositive T r then discard T r bad.1 bad.2.1 bad.2.2
  else
    let U := pivot r T
    let E := edgeCut U r (pivot_crosses r T good bad)
    have left := Nat.lt_of_lt_of_eq (left_active E) (pivot_active r T)
    have right := Nat.lt_of_lt_of_eq (right_active E) (pivot_active r T)
    match fuel with
    | 0 => False.elim (by omega)
    | n + 1 =>
      transport (pivot_member r T) (pivot_valid r T)
        (merge (clipAux r n (U.splitLeft E.hk E.hl) (by omega))
          (clipAux r n (U.splitRight E.hk E.hl) (by omega)))
termination_by structural fuel

/-- Split through a crossing edge until each remaining triangle lies entirely
    on one side. Each split replaces a nonzero slack by zero in both children. -/
def clip (r : Row) (T : Triangle) : Clipping T r :=
  clipAux r 3 T (by unfold active; split <;> split <;> split <;> omega)

end Clipping

end EhrhartCells.Homogeneous

#print axioms EhrhartCells.Homogeneous.Triangle.split_cover
#print axioms EhrhartCells.Homogeneous.Triangle.split_separated
#print axioms EhrhartCells.Homogeneous.Clipping.clip

