import HalfPlaneClipping

namespace EhrhartCells.Homogeneous

def InSquare (b : Int) (p : Row) : Prop :=
  -(b * p.1) ≤ p.2.1 ∧ p.2.1 ≤ b * p.1 ∧
  -(b * p.1) ≤ p.2.2 ∧ p.2.2 ≤ b * p.1

def Feasible (rows : List Row) (p : Row) : Prop := ∀ r ∈ rows, 0 ≤ slack r p

def StrictSystem (rows : List Row) (p : Row) : Prop :=
  ∀ r ∈ rows, r = (0, 0, 0) ∨ 0 < slack r p

theorem feasible_of_strict {rows : List Row} {p : Row} (h : StrictSystem rows p) :
    Feasible rows p := by
  intro r hr
  rcases h r hr with rfl | positive
  · simp [slack]
  · exact Int.le_of_lt positive

def Covered (cells : List Triangle) (p : Row) : Prop :=
  ∃ T ∈ cells, T.Member false p

instance (cells : List Triangle) (p : Row) : Decidable (Covered cells p) :=
  decidable_of_iff (cells.any (fun T => decide (T.Member false p)) = true) (by simp [Covered])

/-- A square subdivided and clipped by a finite list of affine inequalities. -/
structure Mesh (b : Int) (rows : List Row) where
  cells : List Triangle
  valid : ∀ T ∈ cells, ∀ r ∈ rows, T.Valid r
  covered : ∀ p : Row, InSquare b p → StrictSystem rows p → Covered cells p
  separated : cells.Pairwise Separated

namespace Mesh

def lower {b : Int} (hb : 0 < b) : Triangle where
  a := (1, -b, -b)
  b := (1, b, -b)
  c := (1, b, b)
  a_pos := by change (0 : Int) < 1; decide
  b_pos := by change (0 : Int) < 1; decide
  c_pos := by change (0 : Int) < 1; decide
  oriented := by
    have eq : det (1, -b, -b) (1, b, -b) (1, b, b) = (b + b) * (b + b) := by
      simp only [det]
      homogeneous_ring
    rw [eq]
    exact Int.mul_pos (Int.add_pos hb hb) (Int.add_pos hb hb)

def upper {b : Int} (hb : 0 < b) : Triangle where
  a := (1, -b, -b)
  b := (1, b, b)
  c := (1, -b, b)
  a_pos := by change (0 : Int) < 1; decide
  b_pos := by change (0 : Int) < 1; decide
  c_pos := by change (0 : Int) < 1; decide
  oriented := by
    have eq : det (1, -b, -b) (1, b, b) (1, -b, b) = (b + b) * (b + b) := by
      simp only [det]
      homogeneous_ring
    rw [eq]
    exact Int.mul_pos (Int.add_pos hb hb) (Int.add_pos hb hb)

private theorem lower_cramer {b : Int} (hb : 0 < b) (p : Row) :
    cramer (lower hb).a (lower hb).b (lower hb).c p =
      ((b + b) * (b * p.1 - p.2.1), (b + b) * (p.2.1 - p.2.2),
        (b + b) * (b * p.1 + p.2.2)) := by
  apply Prod.ext
  · simp only [lower, cramer, det]
    homogeneous_ring
  · apply Prod.ext <;> simp only [lower, cramer, det] <;> homogeneous_ring

private theorem upper_cramer {b : Int} (hb : 0 < b) (p : Row) :
    cramer (upper hb).a (upper hb).b (upper hb).c p =
      ((b + b) * (b * p.1 - p.2.2), (b + b) * (b * p.1 + p.2.1),
        (b + b) * (p.2.2 - p.2.1)) := by
  apply Prod.ext
  · simp only [upper, cramer, det]
    homogeneous_ring
  · apply Prod.ext <;> simp only [upper, cramer, det] <;> homogeneous_ring

private theorem lower_iff {b : Int} (hb : 0 < b) (strict : Bool) (p : Row) :
    (lower hb).Member strict p ↔
      Coeff strict (b * p.1 - p.2.1) ∧ Coeff strict (p.2.1 - p.2.2) ∧
        Coeff strict (b * p.1 + p.2.2) := by
  rw [Triangle.Member, lower_cramer]
  simp only [Signs, coeff_mul_iff (Int.add_pos hb hb)]

private theorem upper_iff {b : Int} (hb : 0 < b) (strict : Bool) (p : Row) :
    (upper hb).Member strict p ↔
      Coeff strict (b * p.1 - p.2.2) ∧ Coeff strict (b * p.1 + p.2.1) ∧
        Coeff strict (p.2.2 - p.2.1) := by
  rw [Triangle.Member, upper_cramer]
  simp only [Signs, coeff_mul_iff (Int.add_pos hb hb)]

def square {b : Int} (hb : 0 < b) : Mesh b [] where
  cells := [lower hb, upper hb]
  valid := by simp
  covered := by
    intro p hp _
    obtain ⟨lx, ux, ly, uy⟩ := hp
    by_cases h : p.2.2 ≤ p.2.1
    · refine ⟨lower hb, by simp, (lower_iff hb false p).mpr ?_⟩
      simp only [Coeff, Bool.false_eq_true, if_false]
      omega
    · refine ⟨upper hb, by simp, (upper_iff hb false p).mpr ?_⟩
      simp only [Coeff, Bool.false_eq_true, if_false]
      omega
  separated := by
    refine List.pairwise_cons.mpr ⟨?_, by simp⟩
    intro U mem p a c
    simp only [List.mem_singleton] at mem
    subst U
    have h := (lower_iff hb true p).mp a |>.2.1
    have h' := (upper_iff hb true p).mp c |>.2.2
    change 0 < p.2.1 - p.2.2 at h
    change 0 < p.2.2 - p.2.1 at h'
    omega

private def addZero {b : Int} {rows : List Row} (M : Mesh b rows) : Mesh b ((0, 0, 0) :: rows) where
  cells := M.cells
  valid := by
    intro T ht r hr
    rcases List.mem_cons.mp hr with rfl | old
    · simp [Triangle.Valid, slack]
    · exact M.valid T ht r old
  covered := fun p hp close => M.covered p hp (fun r hr => close r (List.mem_cons_of_mem _ hr))
  separated := M.separated

private def addNonzero {b : Int} {rows : List Row} (M : Mesh b rows) (r : Row)
    (nonzero : r ≠ (0, 0, 0)) : Mesh b (r :: rows) where
  cells := M.cells.flatMap fun T => (Clipping.clip r T).cells
  valid := by
    intro U hU s hs
    obtain ⟨T, hT, clipped⟩ := List.mem_flatMap.mp hU
    rcases List.mem_cons.mp hs with rfl | prev
    · exact (Clipping.clip s T).valid U clipped
    · exact (Clipping.clip r T).preserves U clipped s (M.valid T hT s prev)
  covered := by
    intro p hp strict
    have cut : 0 < slack r p := (strict r (by simp)).resolve_left nonzero
    obtain ⟨T, hT, mem⟩ := M.covered p hp (fun s hs => strict s (List.mem_cons_of_mem _ hs))
    obtain ⟨U, hU, inside⟩ := (Clipping.clip r T).covered p cut mem
    exact ⟨U, List.mem_flatMap.mpr ⟨T, hT, hU⟩, inside⟩
  separated := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun T _ => (Clipping.clip r T).separated, M.separated.imp ?_⟩
    intro T U apart X hX Y hY p a c
    exact apart p ((Clipping.clip r T).subset X hX true p a)
      ((Clipping.clip r U).subset Y hY true p c)

/-- Apply each listed half-plane to the initial two triangles. Zero rows act
    as the identity. Parallel and coincident rows use the same clipping rule. -/
def build {b : Int} (hb : 0 < b) : (rows : List Row) → Mesh b rows
  | [] => square hb
  | r :: rows =>
    if h : r = (0, 0, 0) then h ▸ (build hb rows).addZero
    else (build hb rows).addNonzero r h

end Mesh

private theorem eventually_negative {a : Int} (b : Int) (ha : a < 0) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → (k : Int) * a + b < 0 := by
  refine ⟨b.natAbs + 1, ?_⟩
  intro k hk
  have hb := Int.le_natAbs (a := b)
  have bound := Int.mul_le_mul_of_nonneg_left (show a ≤ -1 by omega)
    (show (0 : Int) ≤ (k : Int) by omega)
  simp only [Int.mul_neg, Int.mul_one] at bound
  omega

private theorem eventually_bad_signs (w z : Row) (bad : ¬ Signs false w) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → ¬ Signs false (add (scale (k : Int) w) z) := by
  have negative : w.1 < 0 ∨ w.2.1 < 0 ∨ w.2.2 < 0 := by
    simp only [Signs, Coeff, Bool.false_eq_true, if_false] at bad
    omega
  rcases negative with a | b | c
  · obtain ⟨K, h⟩ := eventually_negative z.1 a
    refine ⟨K, fun k hk signs => ?_⟩
    have nonneg : 0 ≤ (k : Int) * w.1 + z.1 := signs.1
    have negative := h k hk
    omega
  · obtain ⟨K, h⟩ := eventually_negative z.2.1 b
    refine ⟨K, fun k hk signs => ?_⟩
    have nonneg : 0 ≤ (k : Int) * w.2.1 + z.2.1 := signs.2.1
    have negative := h k hk
    omega
  · obtain ⟨K, h⟩ := eventually_negative z.2.2 c
    refine ⟨K, fun k hk signs => ?_⟩
    have nonneg : 0 ≤ (k : Int) * w.2.2 + z.2.2 := signs.2.2
    have negative := h k hk
    omega

private theorem eventually_outside (T : Triangle) (p x : Row) (bad : ¬ T.Member false p) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → ¬ T.Member false (add (scale (k : Int) p) x) := by
  obtain ⟨K, h⟩ := eventually_bad_signs (cramer T.a T.b T.c p) (cramer T.a T.b T.c x) bad
  refine ⟨K, fun k hk => ?_⟩
  rw [Triangle.Member, cramer_add, cramer_scale]
  exact h k hk

private theorem eventually_uncovered (cells : List Triangle) (p x : Row) (bad : ¬ Covered cells p) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → ¬ Covered cells (add (scale (k : Int) p) x) := by
  induction cells with
  | nil => exact ⟨0, by simp [Covered]⟩
  | cons T cells ih =>
    obtain ⟨A, hA⟩ := eventually_outside T p x (fun mem => bad ⟨T, by simp, mem⟩)
    obtain ⟨B, hB⟩ := ih (fun ⟨U, hU, mem⟩ => bad ⟨U, List.mem_cons_of_mem _ hU, mem⟩)
    refine ⟨max A B, ?_⟩
    intro k hk ⟨U, hU, mem⟩
    rcases List.mem_cons.mp hU with rfl | tail
    · exact hA k (by omega) mem
    · exact hB k (by omega) ⟨U, tail, mem⟩

/-- If every perturbation toward a fixed positive-height anchor is covered,
    the boundary point is also covered. A failed determinant test for each
    triangle would remain negative for all sufficiently large multipliers. -/
theorem covered_of_perturbations (cells : List Triangle) (p x : Row)
    (cover : ∀ k : Nat, Covered cells (add (scale (k : Int) p) x)) : Covered cells p := by
  by_cases present : Covered cells p
  · exact present
  · obtain ⟨K, h⟩ := eventually_uncovered cells p x present
    exact False.elim (h K (Nat.le_refl _) (cover K))

end EhrhartCells.Homogeneous

#print axioms EhrhartCells.Homogeneous.Mesh.build
#print axioms EhrhartCells.Homogeneous.covered_of_perturbations

