import SimplicialResidues

/-!
# Shift congruence: exactness without a triangulation

A function `g : Nat → Int` is *shift congruent* with period `d` when every step
`t ↦ t + d * m` changes it by a multiple of `m`. Integer combinations of shift
congruent functions are shift congruent. Cleared half-open simplicial cell counts
are shift congruent (library lemma `Cone.cell_shift_dvd`), at every `t ≥ 0`.

If some positive multiple `F * f` of a counting function is shift congruent and
`f` agrees with a rational polynomial on a tail, then `f` agrees with that same
polynomial at every natural argument. This is the arithmetic core of the
library's `exact_of_eventual`, isolated so that it applies to *signed* sums of
cells of different dimensions.
-/

namespace EhrhartCells.Poly

open HiveEhrhart HiveDichotomy.LR PolynomialGrowth
open EhrhartCells.Simplicial

def ShiftCongruent (d : Nat) (g : Nat → Int) : Prop :=
  ∀ t m : Nat, (m : Int) ∣ g (t + d * m) - g t

theorem ShiftCongruent.zero {d : Nat} : ShiftCongruent d (fun _ => 0) :=
  fun _ _ => ⟨0, by simp⟩

theorem ShiftCongruent.add {d : Nat} {f g : Nat → Int}
    (hf : ShiftCongruent d f) (hg : ShiftCongruent d g) :
    ShiftCongruent d (fun t => f t + g t) := by
  intro t m
  have sum := Int.dvd_add (hf t m) (hg t m)
  rw [show f (t + d * m) + g (t + d * m) - (f t + g t) =
      f (t + d * m) - f t + (g (t + d * m) - g t) by omega]
  exact sum

theorem ShiftCongruent.smul {d : Nat} {g : Nat → Int} (c : Int)
    (hg : ShiftCongruent d g) : ShiftCongruent d (fun t => c * g t) := by
  intro t m
  rw [← Int.mul_sub]
  exact dvd_scale (hg t m) c

theorem ShiftCongruent.of_dvd {d : Nat} {g : Nat → Int} {a F : Int}
    (hg : ShiftCongruent d (fun t => a * g t)) (divides : a ∣ F) :
    ShiftCongruent d (fun t => F * g t) := by
  obtain ⟨q, rfl⟩ := divides
  intro t m
  have step := (hg.smul q) t m
  show (m : Int) ∣ a * q * g (t + d * m) - a * q * g t
  rw [Int.mul_comm a q, Int.mul_assoc, Int.mul_assoc]
  exact step

theorem ShiftCongruent.list_sum {α : Type} {d : Nat} (xs : List α) (g : α → Nat → Int)
    (each : ∀ a ∈ xs, ShiftCongruent d (g a)) :
    ShiftCongruent d (fun t => (xs.map (fun a => g a t)).sum) := by
  induction xs with
  | nil => intro t m; exact ⟨0, by simp⟩
  | cons a xs ih =>
    have tail := ih (fun b mem => each b (List.mem_cons_of_mem _ mem))
    have head := each a List.mem_cons_self
    intro t m
    have step := (head.add tail) t m
    simp only [List.map_cons, List.sum_cons]
    exact step

/-- Library cell counts, cleared by the factorial of the cell dimension. -/
theorem cell_shift_congruent {k d : Nat} (C : Simplicial.Cone k) (hd : 0 < d) :
    ShiftCongruent d (fun t => TypeA.Kostant.factorial k * (C.cellCount d t : Int)) :=
  fun t m => C.cell_shift_dvd hd t m

/-- Shift congruence of a cleared count and a tail law give the tail law at
    every natural argument. -/
theorem exact_of_shift_congruent {d : Nat} {F : Int} {f : Nat → Nat} (hd : 0 < d)
    (hF : 0 < F) (congruent : ShiftCongruent d (fun t => F * (f t : Int)))
    (eventual : EventualRationalPolynomialLaw f) : RationalPolynomialLaw f := by
  obtain ⟨D, Dpos, coeffs, start, tail⟩ := eventual
  refine ⟨D, Dpos, coeffs, fun t => ?_⟩
  let diff := F * evaluate coeffs t - D * (F * (f t : Int))
  let m := diff.natAbs + start + 1
  let u := t + d * m
  have past : start ≤ u := by have := Nat.le_mul_of_pos_left m hd; omega
  have eqTail : F * evaluate coeffs u - D * (F * (f u : Int)) = 0 := by
    rw [tail u past, Int.mul_left_comm F D, Int.sub_self]
  have polyStep : (m : Int) ∣ (t : Int) - (u : Int) := by
    refine ⟨-(d : Int), ?_⟩
    simp only [u, Int.natCast_add, Int.natCast_mul, Int.mul_neg]
    rw [Int.mul_comm (m : Int) (d : Int)]
    omega
  have a := dvd_scale (dvd_evaluate_sub polyStep coeffs) F
  have b : (m : Int) ∣ F * (f u : Int) - F * (f t : Int) := congruent t m
  have sum := Int.dvd_add a (dvd_scale b D)
  simp only [Int.mul_sub] at sum
  have divides : (m : Int) ∣ diff := by
    rw [show diff = F * evaluate coeffs t - F * evaluate coeffs u +
      (D * (F * (f u : Int)) - D * (F * (f t : Int))) by dsimp only [diff]; omega]
    exact sum
  have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs divides (show diff.natAbs < (m : Int).natAbs by
    simp only [Int.natAbs_ofNat, m]; omega)
  dsimp only [diff] at zero
  rw [Int.mul_left_comm D F, ← Int.mul_sub] at zero
  exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp zero).resolve_left (Int.ne_of_gt hF))

end EhrhartCells.Poly

#print axioms EhrhartCells.Poly.ShiftCongruent.list_sum
#print axioms EhrhartCells.Poly.cell_shift_congruent
#print axioms EhrhartCells.Poly.exact_of_shift_congruent
