import CyclePattern
import LatticeLaws

/-!
# Fixed-c finiteness of LR stretching for a bounded number of step cycles

Join of the bridge `schur_stretch_matrix` (this directory) with
`LatticeLaws.all_rows_finite_laws` (lean-dickson, vendored snapshot `LatticeLaws.lean`).

For every `m` and `c ≥ 1` there is a finite list of functions `ℕ → ℕ` that contains the
stretching function `t ↦ c^{tν}_{tλ,tμ}` of every triple, of any length, with
`c^ν_{λμ} = c` and exactly `m` distinct cycles occurring in secure steps
(`lr_finite_laws_fixed_steps`); the same holds for at most `M` step cycles
(`lr_finite_laws_bounded_steps`). The only missing input for KTT 3.3 on this route is a
bound on the number of step cycles in terms of `c`.
-/

namespace LeanCycles

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays

theorem sum_ofFn_mul : ∀ (m : Nat) (a x : Fin m → Int),
    (List.ofFn fun j => a j * x j).sum = DicksonShape.dotN m a x
  | 0, _, _ => by simp [DicksonShape.dotN]
  | m + 1, a, x => by
      simp only [List.ofFn_succ, List.sum_cons, DicksonShape.dotN]
      rw [sum_ofFn_mul m]

theorem map_ofFn' {β γ : Type} : ∀ {m : Nat} (g : Fin m → β) (f : β → γ),
    (List.ofFn g).map f = List.ofFn fun i => f (g i)
  | 0, _, _ => by simp
  | m + 1, g, f => by
      rw [List.ofFn_succ, List.map_cons, map_ofFn' (fun i => g i.succ) f,
        List.ofFn_succ (f := fun i => f (g i))]

theorem latticeDot_eq {m : Nat} (a x : Fin m → Int) :
    LatticeLaws.dot a x = DicksonShape.dot a x := by
  show ((List.ofFn fun i : Fin m => i).map fun j => a j * x j).sum = DicksonShape.dotN m a x
  rw [← sum_ofFn_mul, map_ofFn']

theorem image_iff {m r : Nat} (A : Fin r → Fin m → Int) (y : Fin r → Int) :
    LatticeLaws.image A y ↔ DicksonShape.image A y := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun i => (hx i).trans (latticeDot_eq _ _)⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, fun i => (hx i).trans (latticeDot_eq _ _).symm⟩

theorem feas_iff {m r : Nat} (A : Fin r → Fin m → Int) (b : Fin r → Nat) (t : Nat)
    (y : Fin r → Int) :
    DicksonShape.Feas (DicksonShape.image A) b t y ↔ LatticeLaws.Feas (LatticeLaws.image A) b t y := by
  constructor
  · rintro ⟨im, le⟩
    exact ⟨(image_iff A y).mpr im, le⟩
  · rintro ⟨im, le⟩
    exact ⟨(image_iff A y).mp im, le⟩

theorem countOf_transfer {m r : Nat} {A : Fin r → Fin m → Int} {b : Fin r → Nat} {t k : Nat}
    (count : DicksonShape.CountOf (DicksonShape.Feas (DicksonShape.image A) b t) k) :
    LatticeLaws.CountOf (LatticeLaws.Feas (LatticeLaws.image A) b t) k := by
  obtain ⟨l, nd, mem, len⟩ := count
  exact ⟨l, nd, fun y => (feas_iff A b t y).symm.trans (mem y), len⟩

theorem countOf_unique {α : Type} {P : α → Prop} {k k' : Nat}
    (first : LatticeLaws.CountOf P k) (second : LatticeLaws.CountOf P k') : k = k' := by
  classical
  obtain ⟨l, nd, mem, rfl⟩ := first
  obtain ⟨l', nd', mem', rfl⟩ := second
  exact Nat.le_antisymm
    (length_le_of_nodup_subset nd (fun y hy => (mem' y).mp ((mem y).mpr hy)))
    (length_le_of_nodup_subset nd' (fun y hy => (mem y).mp ((mem' y).mpr hy)))

theorem nodup_same_length {α : Type} {l l' : List α} (nd : l.Nodup) (nd' : l'.Nodup)
    (same : ∀ x, x ∈ l ↔ x ∈ l') : l.length = l'.length := by
  classical
  exact Nat.le_antisymm (length_le_of_nodup_subset nd (fun x hx => (same x).mp hx))
    (length_le_of_nodup_subset nd' (fun x hx => (same x).mpr hx))

/-- Exactly `m` distinct cycles occur in secure steps of `b` at some scale. -/
def StepCount {n : Nat} (b : PartitionBoundary n) (m : Nat) : Prop :=
  ∃ vs : List (Cycle n), vs.Nodup ∧ (∀ c, c ∈ vs ↔ StepCycle (boundaryHeight b) c) ∧
    vs.length = m

/-- Every boundary with `c ≥ 1` has a (finite) number of step cycles. -/
theorem stepCount_exists {n : Nat} (b : PartitionBoundary n) (base : 1 ≤ signedStretch b 1) :
    ∃ m, StepCount b m := by
  obtain ⟨vs, nodup, spec, _⟩ := schur_stretch_pattern_steps b base
  exact ⟨vs.length, vs, nodup, spec, rfl⟩

/-- **Fixed-c finiteness for a fixed number of step cycles.** For all `m` and `c ≥ 1`
there is a finite list of functions containing `t ↦ c^{tν}_{tλ,tμ}` for every partition
boundary, of any length, with `c^ν_{λμ} = c` and exactly `m` distinct step cycles. -/
theorem lr_finite_laws_fixed_steps (m c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c → StepCount b m →
        ∃ F ∈ laws, ∀ t : Nat, signedStretch b t = F t := by
  obtain ⟨laws, hlaws⟩ := LatticeLaws.all_rows_finite_laws m c
  refine ⟨laws, fun n b base steps => ?_⟩
  obtain ⟨vs, m', r, A, bd, nodup, spec, dimEq, _, small, counts⟩ :=
    schur_stretch_matrix b (by omega)
  obtain ⟨ws, ndw, specw, lenw⟩ := steps
  have same : vs.length = ws.length :=
    nodup_same_length nodup ndw (fun x => (spec x).trans (specw x).symm)
  have hm : m' = m := by omega
  subst hm
  have one := countOf_transfer (counts 1)
  rw [base] at one
  obtain ⟨F, hF, law⟩ := hlaws r A small bd one
  exact ⟨F, hF, fun t => countOf_unique (countOf_transfer (counts t)) (law t)⟩

/-- The same for at most `M` step cycles. -/
theorem lr_finite_laws_bounded_steps (M c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n) (m : Nat),
      signedStretch b 1 = c → StepCount b m → m ≤ M →
        ∃ F ∈ laws, ∀ t : Nat, signedStretch b t = F t := by
  have each := fun m : Nat => lr_finite_laws_fixed_steps m c hc
  obtain ⟨G, hG⟩ := Classical.axiomOfChoice each
  refine ⟨(List.range (M + 1)).flatMap G, fun n b m base steps le => ?_⟩
  obtain ⟨F, hF, law⟩ := hG m n b base steps
  exact ⟨F, List.mem_flatMap.mpr ⟨m, List.mem_range.mpr (by omega), hF⟩, law⟩

end LeanCycles

#print axioms LeanCycles.latticeDot_eq
#print axioms LeanCycles.lr_finite_laws_fixed_steps
#print axioms LeanCycles.lr_finite_laws_bounded_steps
