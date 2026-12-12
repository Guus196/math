import InteriorPacking

/-!
Digit expansions in base D bound the number of attained residue classes
modulo D by D^d. This uses only polynomial growth and addition of hives.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Approx

theorem pow_compare {a B C : Nat} (pos : 0 < B) (bound : ∀ i, a^i ≤ C * B^i) : a ≤ B := by
  apply Nat.le_of_not_gt
  intro bigger
  have lower (i : Nat) : (B + i) * B^i ≤ B * a^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc B (a^i)]
      refine Nat.le_trans ?_ (Nat.mul_le_mul ih (show B + 1 ≤ a from bigger))
      rw [← Nat.mul_assoc, Nat.mul_right_comm (B+i.succ), Nat.mul_right_comm (B+i)]
      apply Nat.mul_le_mul_right
      rw [show B + i.succ = B + i + 1 by omega, Nat.add_mul, Nat.one_mul,
        Nat.mul_add (B+i), Nat.mul_one]
      omega
  let i := B*C + 1
  have le := Nat.le_trans (lower i) (Nat.mul_le_mul_left B (bound i))
  rw [← Nat.mul_assoc] at le
  have := Nat.le_of_mul_le_mul_right le (Nat.pow_pos pos)
  dsimp only [i] at this
  omega

variable {D t : Nat}
def residue (D : Nat) (Y : Height) : Height := fun p => Y p % (D : Int)
abbrev Classes (b : PartitionBoundary n) (D t : Nat) :=
  {u : Height // ∃ Y : Fiber n (boundaryHeight b) t, residue D Y.val = u}

theorem count_classes (b : PartitionBoundary n) (D t : Nat) :
    ∃ a : Nat, HasCount (Classes b D t) a := by
  classical
  obtain ⟨xs, _, all, _⟩ := count_fiber b t
  let ys := xs.map (fun x => residue D x.val)
  refine ⟨_, count_of_list (LeanCycles.nodup_dedup ys) ?_⟩
  intro z
  rw [LeanCycles.mem_dedup]
  exact ⟨fun h => by obtain ⟨x, _, eq⟩ := List.mem_map.mp h; exact ⟨x, eq⟩,
    fun ⟨x, eq⟩ => List.mem_map.mpr ⟨x, all x, eq⟩⟩

noncomputable def rep (u : Classes b D t) : Fiber n (boundaryHeight b) t :=
  Classical.choose u.property

theorem rep_residue (u : Classes b D t) : residue D (rep u).val = u.val :=
  Classical.choose_spec u.property

theorem radix_step {a : Nat} (count : HasCount (Classes b D t) a) (pos : 0 < D) (s : Nat) :
    a * signedStretch b s ≤ signedStretch b (t + D*s) := by
  let f (z : Classes b D t × Fiber n (boundaryHeight b) s) :=
    GrowthBary.addFiber (rep z.1) (dilate D z.2)
  refine AllCPositivity.count_le_of_injection f ?_ (count_product count (count_fiber b s))
    (count_fiber b _)
  rintro ⟨i, X⟩ ⟨j, Y⟩ eq
  have same (p : Pt) :
      (rep i).val p + (D : Int) * X.val p = (rep j).val p + (D : Int) * Y.val p :=
    congrArg (fun z : Fiber n (boundaryHeight b) (t+D*s) => z.val p) eq
  have low : i = j := by
    apply Subtype.ext
    rw [← rep_residue i, ← rep_residue j]
    funext p
    have := congrArg (fun z => z % (D : Int)) (same p)
    simpa only [Int.add_mul_emod_self_left] using this
  subst j
  have high : X = Y := Subtype.ext (funext fun p =>
    Int.eq_of_mul_eq_mul_left (by omega : (D : Int) ≠ 0) (Int.add_left_cancel (same p)))
  rw [high]

/-- Every subset of hives at one scale occupies at most D^d distinct
    residue classes. The exponent is the growth bound, in every rank. -/
theorem classes_le (pos : 1 ≤ signedStretch b 1)
    (growth : GrowthDegree (signedStretch b) d) {a : Nat}
    (count : HasCount (Classes b D t) a) (hd : 2 ≤ D) : a ≤ D^d := by
  obtain ⟨C, M, growth⟩ := growth
  obtain ⟨X⟩ := LeanCycles.base_hive (count_fiber b 1) pos
  have positive : 1 ≤ signedStretch b M := by
    have y : Nonempty (Fiber n (boundaryHeight b) M) := by
      simpa only [Nat.mul_one] using (show Nonempty (Fiber n (boundaryHeight b) (M*1)) from
        ⟨dilate M X⟩)
    exact (count_pos_iff (count_fiber b M)).mpr y
  have radix (i : Nat) : ∃ s : Nat, M ≤ s ∧ s+t ≤ (M+t)*D^i ∧ a^i ≤ signedStretch b s := by
    induction i with
    | zero => exact ⟨M, Nat.le_refl _, by simp, by simpa using positive⟩
    | succ i ih =>
      obtain ⟨s, large, size, many⟩ := ih
      have ds := Nat.le_mul_of_pos_left s (show 0 < D by omega)
      refine ⟨t + D*s, by omega, ?_, ?_⟩
      · rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ D]
        apply Nat.le_trans _ (Nat.mul_le_mul_left D size)
        rw [Nat.mul_add]
        have := Nat.mul_le_mul_right t hd
        omega
      · rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.le_trans (Nat.mul_le_mul_left a many) (radix_step count (by omega) s)
  apply pow_compare (C := C * (M+t)^d) (Nat.pow_pos (by omega))
  intro i
  obtain ⟨s, large, size, many⟩ := radix i
  apply Nat.le_trans (Nat.le_trans many (growth s large))
  rw [Nat.mul_assoc, ← Nat.pow_mul, Nat.mul_comm d i, Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)

end Approx
end InteriorLR

#print axioms InteriorLR.Approx.radix_step
#print axioms InteriorLR.Approx.classes_le
