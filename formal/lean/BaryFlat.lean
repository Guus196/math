import BarySteps

/-!
# Flat fixing at one integral hive: rank from the first relatively interior scale
(Lean 4.19.0, arbitrary rank)

`span_of_secure` is the propagation argument of `bary_span` for an arbitrary feasible height
`S` and an arbitrary list `ws` of directions vanishing on the flat rhombi of `S`: if every
secure move at `S` lies in the rational span of `ws`, so does `z − s·h₁` for every integral hive
`z` of every scale `s` (`h₁` a scale-one hive flat on the flats of `S`). The proof is again
`LeanPlane.secure_sums_of_fixed_flats` plus connectivity of every fibre under secure steps.

**Flat fixing at scale `t`** (`FlatFixing b t`): an integral hive `S` at scale `t` whose secure
moves keep its flat rhombi flat (and a scale-one hive flat on those rhombi). Then
* `flat_fixing_faces`: every integral hive of every scale is flat on the flats of `S`, i.e.
  `S` lies in the relative interior (`RelInterior`, `relInterior_of_flatFixing`); conversely
  a relatively interior `S` has flat fixing (`flatFixing_of_relInterior`);
* `flat_fixing_span`: every integral hive of every scale lies in the rational affine span of
  the integral hives at scale `t`;
* `stepCount_le_of_flatFixing`: at most `5^(f(t) - 1)` step cycles, `f(t) = c^{tν}_{tλ,tμ}`.

At `t = 1` this is a scale-one criterion: **if an integral hive lies in the relative interior
of the hive polytope, the integral hives affinely span it, there are at most `5^(c-1)` step
cycles, and for fixed `c` only finitely many stretching functions occur**
(`relInterior_span`, `stepCount_le_of_relInterior`, `lr_finite_laws_relInterior`,
`degree_bound_relInterior`). The same holds with the library's relative-interior lattice set
`HiveEhrhart.InteriorLattice` (`interiorLattice_span`, `stepCount_le_of_interiorLattice`,
`lr_finite_laws_interiorLattice`, `degree_bound_interiorLattice`). Barycentric closure implies
flat fixing at scale `c` (`flatFixing_of_baryClosed`).
-/

namespace GrowthBary

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays

/-! ## Spans -/

/-- `v` vanishes on every flat rhombus of `S`. -/
def FlatOn (n : Nat) (S v : Height) : Prop :=
  ∀ e, DomainRhombus (Inside n) e → rh S e = 0 → rh v e = 0

theorem flatOn_of_inSpan {n : Nat} {S : Height} {ws : List Height}
    (flatW : ∀ w ∈ ws, FlatOn n S w) {v : Height} (hv : InSpan ws v) : FlatOn n S v := by
  intro e dom flat
  obtain ⟨m, hm, c, hc⟩ := inSpan_rh hv
  have zero : comb (ws.map rhVec) c e = 0 :=
    comb_vanish_at _ c e (fun w hw => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
      exact flatW g hg e dom flat)
  have he := hc e
  rw [zero] at he
  rcases Int.mul_eq_zero.mp he with z | z
  · exact absurd z hm
  · exact z

theorem inSpan_smul {ι : Type} {ws : List (ι → Int)} (a : Int) {u : ι → Int}
    (hu : InSpan ws u) : InSpan ws (fun i => a * u i) := by
  obtain ⟨m, hm, c, hc⟩ := hu
  refine ⟨m, hm, fun j => a * c j + 0 * c j, fun i => ?_⟩
  rw [comb_lin, ← hc i, Int.zero_mul, Int.add_zero]
  exact Int.mul_left_comm m a (u i)

theorem inSpan_comb {ι : Type} {ws' : List (ι → Int)} :
    ∀ (ws : List (ι → Int)), (∀ w ∈ ws, InSpan ws' w) → ∀ c : Nat → Int, InSpan ws' (comb ws c)
  | [], _, _ => inSpan_congr (fun _ => rfl) (inSpan_zero ws')
  | w :: ws, sub, c => by
      have hw := sub w List.mem_cons_self
      have rest := inSpan_comb ws (fun v hv => sub v (List.mem_cons_of_mem _ hv))
        (fun j => c (j + 1))
      exact inSpan_congr (fun _ => rfl) (inSpan_add (inSpan_smul (c 0) hw) rest)

theorem inSpan_mono {ι : Type} {ws ws' : List (ι → Int)} (sub : ∀ w ∈ ws, InSpan ws' w)
    {u : ι → Int} (hu : InSpan ws u) : InSpan ws' u := by
  obtain ⟨m, hm, c, hc⟩ := hu
  obtain ⟨k, hk, d, hd⟩ := inSpan_comb ws sub c
  refine ⟨k * m, Int.mul_ne_zero hk hm, d, fun i => ?_⟩
  rw [Int.mul_assoc, hc i]
  exact hd i

/-- The members of a list satisfying a predicate, as a list. -/
theorem exists_sub_list {α : Type} (P : α → Prop) :
    ∀ l : List α, ∃ Y : List α, Y.length ≤ l.length ∧ (∀ y ∈ Y, P y ∧ y ∈ l) ∧
      ∀ y ∈ l, P y → y ∈ Y
  | [] => ⟨[], Nat.le_refl 0, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩
  | a :: l => by
      obtain ⟨Y, len, sound, complete⟩ := exists_sub_list P l
      by_cases ha : P a
      · refine ⟨a :: Y, Nat.succ_le_succ len, ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with h | h
          · rw [h]
            exact ⟨ha, List.mem_cons_self⟩
          · exact ⟨(sound y h).1, List.mem_cons_of_mem _ (sound y h).2⟩
        · intro y hy hp
          rcases List.mem_cons.mp hy with h | h
          · rw [h]
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (complete y h hp)
      · refine ⟨Y, Nat.le_succ_of_le len, ?_, ?_⟩
        · intro y hy
          exact ⟨(sound y hy).1, List.mem_cons_of_mem _ (sound y hy).2⟩
        · intro y hy hp
          rcases List.mem_cons.mp hy with h | h
          · rw [h] at hp
            exact absurd hp ha
          · exact complete y h hp

/-! ## Propagation from one feasible height -/

/-- **Span propagation from a feasible height `S`.** If the directions `ws` and the scale-one
hive `h₁` vanish on the flat rhombi of `S`, and every secure move at `S` lies in the rational
span of `ws`, then `z − s·h₁` lies in that span for every integral hive `z` of every scale. -/
theorem span_of_secure {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (h₁ : Fiber n h 1) {S : Height} (feasS : Feasible n S)
    (ws : List Height) (flatH : FlatOn n S h₁.val) (flatW : ∀ w ∈ ws, FlatOn n S w)
    (closed : ∀ c : Cycle n, Secure S c → InSpan ws c.increment)
    (s : Nat) (z : Fiber n h s) : InSpan ws (fun p => z.val p - (s : Int) * h₁.val p) := by
  have fixed : ∀ c : Cycle n, Secure S c → LeanPlane.FixesFlats S c :=
    fun c sec e dom flat => flatOn_of_inSpan flatW (closed c sec) e dom flat
  have presSpan : ∀ c : Cycle n, Preserving S c → InSpan ws c.increment := by
    intro c pres
    obtain ⟨_, steps, good, sum⟩ := LeanPlane.secure_sums_of_fixed_flats feasS fixed c pres
    have all := inSpan_listSum (fun (a : Cycle n) => a.increment) steps
      (fun a ha => closed a (good a ha))
    exact inSpan_congr (fun p => (sum p).symm) all
  have step : ∀ {y w : Fiber n h s}, SecureStep y w →
      InSpan ws (fun p => y.val p - (s : Int) * h₁.val p) →
      InSpan ws (fun p => w.val p - (s : Int) * h₁.val p) := by
    intro y w hstep hy
    obtain ⟨c, hc⟩ := hstep
    have pres : Preserving S c := by
      intro e dom flat
      have yflat : rh y.val e = 0 := by
        have hz := flatOn_of_inSpan flatW hy e dom flat
        rw [rh_sub, rh_smul, flatH e dom flat, Int.mul_zero, Int.sub_zero] at hz
        exact hz
      have wfeas := w.property.1 e dom
      rw [hc, rh_add, yflat, Int.zero_add] at wfeas
      exact wfeas
    refine inSpan_congr (fun p => ?_) (inSpan_add hy (presSpan c pres))
    have wp : w.val p = y.val p + c.increment p := congrFun hc p
    show y.val p - (s : Int) * h₁.val p + c.increment p = w.val p - (s : Int) * h₁.val p
    rw [wp]
    omega
  obtain ⟨walk⟩ := fullConnected_all_scales_of_BI HiveAlgorithm3.biConnected rim s
    (scaleHive s h₁) z
  refine walk_closed walk (P := fun y : Fiber n h s =>
    InSpan ws (fun p => y.val p - (s : Int) * h₁.val p)) (fun hs hy => step hs hy) ?_
  exact inSpan_congr (fun p => by
    show (0 : Int) = (s : Int) * h₁.val p - (s : Int) * h₁.val p
    omega) (inSpan_zero _)

/-! ## Flat fixing at an integral hive -/

/-- Core: under flat fixing at the integral hive `S` (scale `t`), every hive of every scale
lies in the rational affine span of those scale-`t` hives that are flat on the flats of `S`. -/
theorem flat_fixing_core {n : Nat} {b : PartitionBoundary n} {t : Nat}
    (S : Fiber n (boundaryHeight b) t) (h₁ : Fiber n (boundaryHeight b) 1)
    (flatH : FlatOn n S.val h₁.val)
    (fix : ∀ c : Cycle n, Secure S.val c → FlatOn n S.val c.increment)
    (pts : List (Fiber n (boundaryHeight b) t)) (allPts : ∀ w, w ∈ pts) :
    ∃ Y : List Height, (∀ y ∈ Y, FlatOn n S.val y ∧ y ∈ gens t h₁.val (pts.map Subtype.val)) ∧
      ∀ (s : Nat) (z : Fiber n (boundaryHeight b) s),
        InSpan Y (fun p => z.val p - (s : Int) * h₁.val p) := by
  obtain ⟨Y, _, sound, complete⟩ :=
    exists_sub_list (FlatOn n S.val) (gens t h₁.val (pts.map Subtype.val))
  have member : ∀ w : Fiber n (boundaryHeight b) t, FlatOn n S.val w.val →
      (fun p => w.val p - (t : Int) * h₁.val p) ∈ Y := by
    intro w hw
    apply complete
    · exact List.mem_map.mpr ⟨w.val, List.mem_map.mpr ⟨w, allPts w, rfl⟩, rfl⟩
    · intro e dom flat
      rw [rh_sub, rh_smul, hw e dom flat, flatH e dom flat, Int.mul_zero, Int.sub_zero]
  have closed : ∀ c : Cycle n, Secure S.val c → InSpan Y c.increment := by
    intro c sec
    obtain ⟨w, hw⟩ := (secure_iff_fiber_neighbor S c).mp sec
    have flatW : FlatOn n S.val w.val := by
      intro e dom flat
      rw [hw, rh_add, flat, fix c sec e dom flat, Int.add_zero]
    have selfFlat : FlatOn n S.val S.val := fun _ _ flat => flat
    refine inSpan_congr (fun p => ?_)
      (inSpan_sub (inSpan_mem (member w flatW)) (inSpan_mem (member S selfFlat)))
    have wp : w.val p = S.val p + c.increment p := congrFun hw p
    show (w.val p - (t : Int) * h₁.val p) - (S.val p - (t : Int) * h₁.val p) = c.increment p
    omega
  exact ⟨Y, sound, span_of_secure (boundaryHeight_rim b) h₁ S.property.1 Y flatH
    (fun y hy => (sound y hy).1) closed⟩

/-- **Rank from scale `t`.** Under flat fixing at an integral hive `S` of scale `t`, every
integral hive of every scale lies in the rational affine span of the integral hives at
scale `t`. -/
theorem flat_fixing_span {n : Nat} {b : PartitionBoundary n} {t : Nat}
    (S : Fiber n (boundaryHeight b) t) (h₁ : Fiber n (boundaryHeight b) 1)
    (flatH : FlatOn n S.val h₁.val)
    (fix : ∀ c : Cycle n, Secure S.val c → FlatOn n S.val c.increment)
    (pts : List (Fiber n (boundaryHeight b) t)) (allPts : ∀ w, w ∈ pts)
    (s : Nat) (z : Fiber n (boundaryHeight b) s) :
    InSpan (gens t h₁.val (pts.map Subtype.val)) (fun p => z.val p - (s : Int) * h₁.val p) := by
  obtain ⟨Y, sound, span⟩ := flat_fixing_core S h₁ flatH fix pts allPts
  exact inSpan_mono (fun y hy => inSpan_mem (sound y hy).2) (span s z)

/-- Under flat fixing at `S`, every integral hive of every scale is flat on the flats of `S`. -/
theorem flat_fixing_faces {n : Nat} {b : PartitionBoundary n} {t : Nat}
    (S : Fiber n (boundaryHeight b) t) (h₁ : Fiber n (boundaryHeight b) 1)
    (flatH : FlatOn n S.val h₁.val)
    (fix : ∀ c : Cycle n, Secure S.val c → FlatOn n S.val c.increment)
    (s : Nat) (z : Fiber n (boundaryHeight b) s) : FlatOn n S.val z.val := by
  have counted : HasCount (Fiber n (boundaryHeight b) t) (signedStretch b t) :=
    (littlewood_richardson_hives (boundaryHeight_rim b)).hiveCount t
  obtain ⟨pts, _, allPts, _⟩ := counted
  obtain ⟨Y, sound, span⟩ := flat_fixing_core S h₁ flatH fix pts allPts
  have flatZ := flatOn_of_inSpan (fun y hy => (sound y hy).1) (span s z)
  intro e dom flat
  have hz := flatZ e dom flat
  rw [rh_sub, rh_smul, flatH e dom flat, Int.mul_zero, Int.sub_zero] at hz
  exact hz

/-- **Flat fixing at scale `t`**: an integral hive `S` at scale `t` whose secure moves keep
its flat rhombi flat, and an integral hive `h₁` at scale one flat on those rhombi. -/
def FlatFixing {n : Nat} (b : PartitionBoundary n) (t : Nat) : Prop :=
  ∃ (S : Fiber n (boundaryHeight b) t) (h₁ : Fiber n (boundaryHeight b) 1),
    FlatOn n S.val h₁.val ∧ ∀ c : Cycle n, Secure S.val c → FlatOn n S.val c.increment

/-- An integral hive `S` (any scale) **in the relative interior**: every rhombus flat at `S`
is flat at every integral hive of every scale. -/
def RelInterior {n : Nat} (b : PartitionBoundary n) {t : Nat}
    (S : Fiber n (boundaryHeight b) t) : Prop :=
  ∀ e, DomainRhombus (Inside n) e → rh S.val e = 0 →
    ∀ (s : Nat) (z : Fiber n (boundaryHeight b) s), rh z.val e = 0

theorem fix_of_relInterior {n : Nat} {b : PartitionBoundary n} {t : Nat}
    {S : Fiber n (boundaryHeight b) t} (inner : RelInterior b S) :
    ∀ c : Cycle n, Secure S.val c → FlatOn n S.val c.increment := by
  intro c sec e dom flat
  obtain ⟨w, hw⟩ := (secure_iff_fiber_neighbor S c).mp sec
  have we := inner e dom flat t w
  rw [hw, rh_add, flat, Int.zero_add] at we
  exact we

theorem flatFixing_of_relInterior {n : Nat} {b : PartitionBoundary n} {t : Nat}
    {S : Fiber n (boundaryHeight b) t} (inner : RelInterior b S)
    (h₁ : Fiber n (boundaryHeight b) 1) : FlatFixing b t :=
  ⟨S, h₁, fun e dom flat => inner e dom flat 1 h₁, fix_of_relInterior inner⟩

theorem relInterior_of_flatFixing {n : Nat} {b : PartitionBoundary n} {t : Nat}
    (fix : FlatFixing b t) : ∃ S : Fiber n (boundaryHeight b) t, RelInterior b S := by
  obtain ⟨S, h₁, flatH, fx⟩ := fix
  exact ⟨S, fun e dom flat s z => flat_fixing_faces S h₁ flatH fx s z e dom flat⟩

/-! ## Step bounds and laws -/

/-- **Step bound from flat fixing at scale `t`**: at most `5^(f(t) - 1)` step cycles. -/
theorem stepCount_le_of_flatFixing {n : Nat} (b : PartitionBoundary n) {t : Nat}
    (fix : FlatFixing b t) {m : Nat} (steps : LeanCycles.StepCount b m) :
    m ≤ 5 ^ (signedStretch b t - 1) := by
  obtain ⟨S, h₁, flatH, fx⟩ := fix
  have counted : HasCount (Fiber n (boundaryHeight b) t) (signedStretch b t) :=
    (littlewood_richardson_hives (boundaryHeight_rim b)).hiveCount t
  obtain ⟨pts, _, allPts, len⟩ := counted
  have span := flat_fixing_span S h₁ flatH fx pts allPts
  have chainBound : ∀ chain : List (Segment × LeanCycles.Witness n (boundaryHeight b)),
      LeanCycles.TriChain chain → chain.length ≤ signedStretch b t - 1 := by
    intro chain tri
    have le := chain_le_of_span_zero span
      (g := fun p => (scaleHive t h₁).val p - (t : Int) * h₁.val p)
      (List.mem_map.mpr ⟨(scaleHive t h₁).val,
        List.mem_map.mpr ⟨scaleHive t h₁, allPts _, rfl⟩, rfl⟩)
      (fun p => by
        show (t : Int) * h₁.val p - (t : Int) * h₁.val p = 0
        omega) tri
    simp only [gens, List.length_map] at le
    omega
  obtain ⟨vs, nodup, spec, rfl⟩ := steps
  exact steps_le_pow_of_chain_bound b h₁ chainBound nodup (fun c hc => (spec c).mp hc)

/-- **Relatively interior integral hive ⇒ the integral hives span.** If some integral hive
at scale one lies in the relative interior, every integral hive of every scale lies in the
rational affine span of the scale-one hives. -/
theorem relInterior_span {n : Nat} {b : PartitionBoundary n}
    (x₀ : Fiber n (boundaryHeight b) 1) (inner : RelInterior b x₀)
    (pts : List (Fiber n (boundaryHeight b) 1)) (allPts : ∀ w, w ∈ pts)
    (s : Nat) (z : Fiber n (boundaryHeight b) s) :
    InSpan (gens 1 x₀.val (pts.map Subtype.val)) (fun p => z.val p - (s : Int) * x₀.val p) :=
  flat_fixing_span x₀ x₀ (fun _ _ flat => flat) (fix_of_relInterior inner) pts allPts s z

/-- **Step bound from a relatively interior integral hive**: at most `5^(c-1)` step cycles,
`c = c^ν_{λμ}`. -/
theorem stepCount_le_of_relInterior {n : Nat} (b : PartitionBoundary n)
    (x₀ : Fiber n (boundaryHeight b) 1) (inner : RelInterior b x₀)
    {m : Nat} (steps : LeanCycles.StepCount b m) : m ≤ 5 ^ (signedStretch b 1 - 1) :=
  stepCount_le_of_flatFixing b (flatFixing_of_relInterior inner x₀) steps

/-- **Finitely many laws for fixed `c`, `t` and `B`** among boundaries with flat fixing at
scale `t` and `c^{tν}_{tλ,tμ} ≤ B`. -/
theorem lr_finite_laws_flatFixing (t B c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c → FlatFixing b t → signedStretch b t ≤ B →
        ∃ F ∈ laws, ∀ u : Nat, signedStretch b u = F u := by
  obtain ⟨laws, hlaws⟩ := LeanCycles.lr_finite_laws_bounded_steps (5 ^ (B - 1)) c hc
  refine ⟨laws, fun n b base fix bound => ?_⟩
  obtain ⟨m, steps⟩ := LeanCycles.stepCount_exists b (by omega)
  have le := stepCount_le_of_flatFixing b fix steps
  exact hlaws n b m base steps (Nat.le_trans le (Nat.pow_le_pow_right (by omega) (by omega)))

/-- **Finitely many laws when an integral hive is relatively interior.** For every `c ≥ 1`
there is a finite list of functions containing `t ↦ c^{tν}_{tλ,tμ}` for every partition
boundary, of any length, with `c^ν_{λμ} = c` that has an integral hive in the relative
interior of its hive polytope. -/
theorem lr_finite_laws_relInterior (c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c → (∃ x₀ : Fiber n (boundaryHeight b) 1, RelInterior b x₀) →
        ∃ F ∈ laws, ∀ t : Nat, signedStretch b t = F t := by
  obtain ⟨laws, hlaws⟩ := lr_finite_laws_flatFixing 1 c c hc
  refine ⟨laws, fun n b base inner => ?_⟩
  obtain ⟨x₀, hx⟩ := inner
  exact hlaws n b base (flatFixing_of_relInterior hx x₀) (by omega)

/-- **The right-hand side of `LeanCycles.ktt33_iff_degree_bound` for boundaries with a
relatively interior integral hive**, all ranks, all `c ≥ 1`. -/
theorem degree_bound_relInterior :
    ∃ g : Nat → Nat, ∀ (n : Nat) (b : PartitionBoundary n),
      (∃ x₀ : Fiber n (boundaryHeight b) 1, RelInterior b x₀) →
        ∃ C M, ∀ t, M ≤ t → signedStretch b t ≤ C * t ^ g (signedStretch b 1) := by
  obtain ⟨g, hg⟩ := degree_bound_of_class
    (fun n b => ∃ x₀ : Fiber n (boundaryHeight b) 1, RelInterior b x₀) (fun c hc => by
      obtain ⟨laws, hlaws⟩ := lr_finite_laws_relInterior c hc
      exact ⟨laws, fun n b kb base => hlaws n b base kb⟩)
  refine ⟨g, fun n b inner => hg n b inner ?_⟩
  obtain ⟨x₀, _⟩ := inner
  exact pos_of_fiber x₀

/-- The degree bound for flat fixing at scale `t` with `c^{tν}_{tλ,tμ} ≤ B`. -/
theorem degree_bound_flatFixing (t B : Nat) :
    ∃ g : Nat → Nat, ∀ (n : Nat) (b : PartitionBoundary n),
      FlatFixing b t → signedStretch b t ≤ B →
        ∃ C M, ∀ u, M ≤ u → signedStretch b u ≤ C * u ^ g (signedStretch b 1) := by
  obtain ⟨g, hg⟩ := degree_bound_of_class
    (fun n b => FlatFixing b t ∧ signedStretch b t ≤ B) (fun c hc => by
      obtain ⟨laws, hlaws⟩ := lr_finite_laws_flatFixing t B c hc
      exact ⟨laws, fun n b kb base => hlaws n b base kb.1 kb.2⟩)
  refine ⟨g, fun n b fix bound => hg n b ⟨fix, bound⟩ ?_⟩
  obtain ⟨_, h₁, _, _⟩ := fix
  exact pos_of_fiber h₁

/-- **Finitely many laws from a bounded relatively interior scale.** For fixed `c` and `B`
only finitely many stretching functions occur among boundaries that have flat fixing
(equivalently, a relatively interior integral hive) at **some** scale `t` with
`c^{tν}_{tλ,tμ} ≤ B`; the step bound `5^(B-1)` does not depend on `t`. -/
theorem lr_finite_laws_flatFixing_some (B c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c → (∃ t, FlatFixing b t ∧ signedStretch b t ≤ B) →
        ∃ F ∈ laws, ∀ u : Nat, signedStretch b u = F u := by
  obtain ⟨laws, hlaws⟩ := LeanCycles.lr_finite_laws_bounded_steps (5 ^ (B - 1)) c hc
  refine ⟨laws, fun n b base some => ?_⟩
  obtain ⟨t, fix, bound⟩ := some
  obtain ⟨m, steps⟩ := LeanCycles.stepCount_exists b (by omega)
  have le := stepCount_le_of_flatFixing b fix steps
  exact hlaws n b m base steps (Nat.le_trans le (Nat.pow_le_pow_right (by omega) (by omega)))

/-- **KTT 3.3 from a bound at a relatively interior scale.** If every boundary with
`c = c^ν_{λμ} ≥ 1` has flat fixing (a relatively interior integral hive) at some scale `t` with
`c^{tν}_{tλ,tμ} ≤ B(c)`, then for every `c ≥ 1` only finitely many stretching functions
occur. -/
theorem ktt33_of_interior_bound (B : Nat → Nat)
    (bound : ∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      ∃ t, FlatFixing b t ∧ signedStretch b t ≤ B (signedStretch b 1))
    (c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c → ∃ F ∈ laws, ∀ t : Nat, signedStretch b t = F t := by
  obtain ⟨laws, hlaws⟩ := lr_finite_laws_flatFixing_some (B c) c hc
  refine ⟨laws, fun n b base => hlaws n b base ?_⟩
  have some := bound n b (by omega)
  rw [base] at some
  exact some

/-- The degree bound on the class of boundaries with flat fixing at some scale `t` and
`c^{tν}_{tλ,tμ} ≤ B`. -/
theorem degree_bound_flatFixing_some (B : Nat) :
    ∃ g : Nat → Nat, ∀ (n : Nat) (b : PartitionBoundary n),
      (∃ t, FlatFixing b t ∧ signedStretch b t ≤ B) →
        ∃ C M, ∀ u, M ≤ u → signedStretch b u ≤ C * u ^ g (signedStretch b 1) := by
  obtain ⟨g, hg⟩ := degree_bound_of_class
    (fun n b => ∃ t, FlatFixing b t ∧ signedStretch b t ≤ B) (fun c hc => by
      obtain ⟨laws, hlaws⟩ := lr_finite_laws_flatFixing_some B c hc
      exact ⟨laws, fun n b kb base => hlaws n b base kb⟩)
  refine ⟨g, fun n b some => hg n b some ?_⟩
  obtain ⟨_, fix, _⟩ := some
  obtain ⟨_, h₁, _, _⟩ := fix
  exact pos_of_fiber h₁

/-! ## The library's relative-interior lattice points -/

/-- A point of the library's relative-interior lattice set (`HiveEhrhart.InteriorSlack`,
`HiveEhrhart.InteriorLattice`, the set counted by Ehrhart reciprocity) gives flat fixing at
scale one. -/
theorem fix_of_interiorSlack {n : Nat} {b : PartitionBoundary n}
    {x₀ : Fiber n (boundaryHeight b) 1} (inside : InteriorSlack x₀) :
    ∀ c : Cycle n, Secure x₀.val c → FlatOn n x₀.val c.increment := by
  intro c sec e dom flat
  obtain ⟨w, hw⟩ := (secure_iff_fiber_neighbor x₀ c).mp sec
  have we := inside e dom flat 1 (by decide) w
  rw [hw, rh_add, flat, Int.zero_add] at we
  exact we

theorem flatFixing_of_interiorSlack {n : Nat} {b : PartitionBoundary n}
    {x₀ : Fiber n (boundaryHeight b) 1} (inside : InteriorSlack x₀) : FlatFixing b 1 :=
  ⟨x₀, x₀, fun _ _ flat => flat, fix_of_interiorSlack inside⟩

/-- **A relative-interior lattice point forces the integral hives to span.** If the hive
polytope of `b` has an integral point in its relative interior (`InteriorLattice`), every
integral hive of every scale lies in the rational affine span of the integral hives at scale
one. -/
theorem interiorLattice_span {n : Nat} {b : PartitionBoundary n}
    (x₀ : InteriorLattice n (boundaryHeight b))
    (pts : List (Fiber n (boundaryHeight b) 1)) (allPts : ∀ w, w ∈ pts)
    (s : Nat) (z : Fiber n (boundaryHeight b) s) :
    InSpan (gens 1 x₀.val.val (pts.map Subtype.val))
      (fun p => z.val p - (s : Int) * x₀.val.val p) :=
  flat_fixing_span x₀.val x₀.val (fun _ _ flat => flat) (fix_of_interiorSlack x₀.property)
    pts allPts s z

/-- **Step bound from a relative-interior lattice point**: at most `5^(c-1)` step cycles. -/
theorem stepCount_le_of_interiorLattice {n : Nat} (b : PartitionBoundary n)
    (inside : Nonempty (InteriorLattice n (boundaryHeight b)))
    {m : Nat} (steps : LeanCycles.StepCount b m) : m ≤ 5 ^ (signedStretch b 1 - 1) := by
  obtain ⟨x₀⟩ := inside
  exact stepCount_le_of_flatFixing b (flatFixing_of_interiorSlack x₀.property) steps

/-- **Finitely many laws when the hive polytope has a relative-interior lattice point.** For
every `c ≥ 1` there is a finite list of functions containing `t ↦ c^{tν}_{tλ,tμ}` for every
partition boundary, of any length, with `c^ν_{λμ} = c` whose hive polytope has an integral
point in its relative interior. -/
theorem lr_finite_laws_interiorLattice (c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c → Nonempty (InteriorLattice n (boundaryHeight b)) →
        ∃ F ∈ laws, ∀ t : Nat, signedStretch b t = F t := by
  obtain ⟨laws, hlaws⟩ := lr_finite_laws_flatFixing 1 c c hc
  refine ⟨laws, fun n b base inside => ?_⟩
  obtain ⟨x₀⟩ := inside
  exact hlaws n b base (flatFixing_of_interiorSlack x₀.property) (by omega)

/-- **The right-hand side of `LeanCycles.ktt33_iff_degree_bound` for boundaries whose hive
polytope has a relative-interior lattice point**, all ranks, all `c ≥ 1`. -/
theorem degree_bound_interiorLattice :
    ∃ g : Nat → Nat, ∀ (n : Nat) (b : PartitionBoundary n),
      Nonempty (InteriorLattice n (boundaryHeight b)) →
        ∃ C M, ∀ t, M ≤ t → signedStretch b t ≤ C * t ^ g (signedStretch b 1) := by
  obtain ⟨g, hg⟩ := degree_bound_of_class
    (fun n b => Nonempty (InteriorLattice n (boundaryHeight b))) (fun c hc => by
      obtain ⟨laws, hlaws⟩ := lr_finite_laws_interiorLattice c hc
      exact ⟨laws, fun n b kb base => hlaws n b base kb⟩)
  refine ⟨g, fun n b inside => hg n b inside ?_⟩
  obtain ⟨x₀⟩ := inside
  exact pos_of_fiber x₀.val

/-! ## Barycentric closure is flat fixing at scale `c` -/

theorem flatFixing_of_baryClosed {n : Nat} {b : PartitionBoundary n} (closed : BaryClosed b) :
    FlatFixing b (signedStretch b 1) := by
  obtain ⟨xs, x₀, nd, all, mem, sec⟩ := closed
  rw [← length_of_baryClosed nd all]
  have feasXs : ∀ y ∈ xs.map Subtype.val, Feasible n y := fun y hy => by
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    exact z.property.1
  have flatX : ∀ y ∈ xs.map Subtype.val, FlatOn n (sumHeight (xs.map Subtype.val)) y :=
    fun y hy _ dom flat => flat_of_sum_flat feasXs dom flat y hy
  have flatH : FlatOn n (sumHeight (xs.map Subtype.val)) x₀.val :=
    flatX x₀.val (List.mem_map.mpr ⟨x₀, mem, rfl⟩)
  refine ⟨sumFiberOne xs, x₀, flatH, fun c hc => ?_⟩
  refine flatOn_of_inSpan (fun g hg => ?_) (sec c hc)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
  intro e dom flat
  show rh (fun p => y p - ((1 : Nat) : Int) * x₀.val p) e = 0
  rw [rh_sub, rh_smul, flatX y hy e dom flat, flatH e dom flat, Int.mul_zero, Int.sub_zero]

end GrowthBary

#print axioms GrowthBary.span_of_secure
#print axioms GrowthBary.flat_fixing_span
#print axioms GrowthBary.flat_fixing_faces
#print axioms GrowthBary.flatFixing_of_relInterior
#print axioms GrowthBary.relInterior_of_flatFixing
#print axioms GrowthBary.stepCount_le_of_flatFixing
#print axioms GrowthBary.relInterior_span
#print axioms GrowthBary.stepCount_le_of_relInterior
#print axioms GrowthBary.lr_finite_laws_flatFixing
#print axioms GrowthBary.lr_finite_laws_relInterior
#print axioms GrowthBary.degree_bound_relInterior
#print axioms GrowthBary.degree_bound_flatFixing
#print axioms GrowthBary.flatFixing_of_baryClosed
#print axioms GrowthBary.lr_finite_laws_flatFixing_some
#print axioms GrowthBary.ktt33_of_interior_bound
#print axioms GrowthBary.degree_bound_flatFixing_some
#print axioms GrowthBary.flatFixing_of_interiorSlack
#print axioms GrowthBary.interiorLattice_span
#print axioms GrowthBary.stepCount_le_of_interiorLattice
#print axioms GrowthBary.lr_finite_laws_interiorLattice
#print axioms GrowthBary.degree_bound_interiorLattice
