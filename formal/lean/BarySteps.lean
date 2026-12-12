import BaryCore
import KTTEquivalence

/-!
# Step bounds and finitely many laws from barycentric closure (Lean 4.19.0, arbitrary rank)

`bary_span` (BaryCore) puts every integral hive of every scale into the rational affine span
of a list `xs` of hives at one scale `t`, as soon as the secure moves at `S = Σ xs` stay in
that span. Here this is turned into quantitative bounds for the lean-cycles machinery:

* `chain_le_of_span_zero`: every triangular chain of secure-step witnesses
  (`LeanCycles.TriChain`) has at most `xs.length - 1` members (the generator of the anchor
  `t·h₁` is zero, and `tri_length_le` bounds chains inside a rational span).
* `steps_le_pow_of_chain_bound`: the rank-selection argument of
  `LeanCycles.steps_le_pow_degree`, with the growth hypothesis replaced by a chain bound.
* `stepCount_le_of_bary`: at most `5^(xs.length - 1)` distinct step cycles.
* `stepCount_le_of_baryClosed`: for barycentrically closed boundaries at most `5^(c-1)` step
  cycles, `c = c^ν_{λμ}`.
* `lr_finite_laws_baryClosed`: for each `c ≥ 1` a finite list of functions contains
  `t ↦ c^{tν}_{tλ,tμ}` for every barycentrically closed boundary of any rank with
  `c^ν_{λμ} = c`; `lr_finite_laws_sumset` for the sumset criterion;
  `lr_finite_laws_certificate` for a certificate of size `B` at any scale.
* `degree_bound_baryClosed`, `degree_bound_certificate`: the right-hand side of
  `LeanCycles.ktt33_iff_degree_bound` on these classes.
-/

namespace GrowthBary

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays

/-! ## Witness increments lie in the span -/

/-- The end point `start + inc` of a secure-step witness, as a hive at the witness scale. -/
def witnessEnd {n : Nat} {h : Height} (w : LeanCycles.Witness n h) : Fiber n h w.scale :=
  ⟨fun p => w.start.val p + w.inc p, w.next, fun p out => by
    have e1 : w.start.val p = (w.scale : Int) * h p := w.start.property.2 p out
    have e2 : w.inc p = 0 := w.rimZero p out
    show w.start.val p + w.inc p = (w.scale : Int) * h p
    rw [e1, e2, Int.add_zero]⟩

theorem witness_inc_inSpan {n : Nat} {h : Height} {ws : List Height} {h₁ : Height}
    (span : ∀ (s : Nat) (z : Fiber n h s), InSpan ws (fun p => z.val p - (s : Int) * h₁ p))
    (w : LeanCycles.Witness n h) : InSpan ws w.inc := by
  refine inSpan_congr (fun p => ?_)
    (inSpan_sub (span w.scale (witnessEnd w)) (span w.scale w.start))
  show (w.start.val p + w.inc p - (w.scale : Int) * h₁ p) -
    (w.start.val p - (w.scale : Int) * h₁ p) = w.inc p
  omega

/-- A lean-cycles triangular chain gives a triangular chain of rhombus vectors. -/
theorem tri_of_triChain {n : Nat} {h : Height} :
    ∀ (chain : List (Segment × LeanCycles.Witness n h)), LeanCycles.TriChain chain →
      Tri (chain.map fun q => (q.1, rhVec q.2.inc))
  | [], _ => trivial
  | q :: rest, tri => by
      have tri' : LeanCycles.TriChain rest ∧ rh q.2.inc q.1 ≠ 0 ∧
          ∀ r ∈ rest, rh q.2.inc r.1 = 0 := tri
      obtain ⟨triRest, nz, van⟩ := tri'
      show Tri (rest.map fun q => (q.1, rhVec q.2.inc)) ∧ rhVec q.2.inc q.1 ≠ 0 ∧
        ∀ r ∈ rest.map (fun q => (q.1, rhVec q.2.inc)), rhVec q.2.inc r.1 = 0
      refine ⟨tri_of_triChain rest triRest, nz, ?_⟩
      intro r hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      exact van r' hr'

/-- If every hive of every scale lies in `s·h₁ + span ws`, triangular chains have at most
`ws.length` members. -/
theorem chain_le_of_span {n : Nat} {h : Height} {ws : List Height} {h₁ : Height}
    (span : ∀ (s : Nat) (z : Fiber n h s), InSpan ws (fun p => z.val p - (s : Int) * h₁ p))
    {chain : List (Segment × LeanCycles.Witness n h)} (tri : LeanCycles.TriChain chain) :
    chain.length ≤ ws.length := by
  have bound := tri_length_le (chain.map fun q => (q.1, rhVec q.2.inc)) (ws.map rhVec)
    (tri_of_triChain chain tri) (fun q hq => by
      obtain ⟨q', _, rfl⟩ := List.mem_map.mp hq
      exact inSpan_rh (witness_inc_inSpan span q'.2))
  simpa using bound

/-- The same with a zero generator removed. -/
theorem chain_le_of_span_zero {n : Nat} {h : Height} {ws : List Height} {h₁ : Height}
    (span : ∀ (s : Nat) (z : Fiber n h s), InSpan ws (fun p => z.val p - (s : Int) * h₁ p))
    {g : Height} (mem : g ∈ ws) (zero : ∀ p, g p = 0)
    {chain : List (Segment × LeanCycles.Witness n h)} (tri : LeanCycles.TriChain chain) :
    chain.length + 1 ≤ ws.length := by
  obtain ⟨ws', len, red⟩ := span_length_drop_zero mem zero
  have le := chain_le_of_span (ws := ws') (fun s z => red _ (span s z)) tri
  omega

/-! ## Rank selection with a chain bound -/

/-- `LeanCycles.steps_le_pow_degree` with its growth hypothesis replaced by a bound `K` on
the length of triangular chains: any duplicate-free list of step cycles has at most `5^K`
members. -/
theorem steps_le_pow_of_chain_bound {n : Nat} (b : PartitionBoundary n)
    (h0 : Fiber n (boundaryHeight b) 1) {K : Nat}
    (bound : ∀ chain : List (Segment × LeanCycles.Witness n (boundaryHeight b)),
      LeanCycles.TriChain chain → chain.length ≤ K)
    {vs : List (Cycle n)} (nodup : vs.Nodup)
    (steps : ∀ c ∈ vs, LeanCycles.StepCycle (boundaryHeight b) c) : vs.length ≤ 5 ^ K := by
  classical
  have model := littlewood_richardson_hives (boundaryHeight_rim b)
  have count1 : HasCount (Fiber n (boundaryHeight b) 1) (signedStretch b 1) := model.hiveCount 1
  obtain ⟨k, ⟨chain, tri, len⟩, maximal⟩ :=
    LeanCycles.exists_largest (Q := fun k => ∃ chain : List (Segment × LeanCycles.Witness n
        (boundaryHeight b)), LeanCycles.TriChain chain ∧ chain.length = k) K ⟨[], trivial, rfl⟩
      (fun k hk => by
        obtain ⟨chain, tri, len⟩ := hk
        rw [← len]
        exact bound chain tri)
  have kK : k ≤ K := by
    rw [← len]
    exact bound chain tri
  have separate : ∀ u ∈ vs, ∀ v ∈ vs,
      (chain.map Prod.fst).map (fun e => rh u.increment e) =
        (chain.map Prod.fst).map (fun e => rh v.increment e) → u = v := by
    intro u hu v hv same
    apply Classical.byContradiction
    intro ne
    obtain ⟨e, _, diff⟩ := LeanCycles.separating_rhombus count1 h0 ne
    obtain ⟨t, u0, u1, su⟩ := steps u hu
    obtain ⟨s, v0, v1, sv⟩ := steps v hv
    have tri' : LeanCycles.TriChain
        ((e, LeanCycles.diffWitness u0 u1 v0 v1 u v su sv) :: chain) := by
      apply LeanCycles.triChain_cons tri
      · rw [LeanCycles.diffWitness_inc, rh_sub]
        omega
      · intro r hr
        rw [LeanCycles.diffWitness_inc, rh_sub]
        have eq : rh u.increment r.1 = rh v.increment r.1 :=
          LeanCycles.map_eq_at same (List.mem_map.mpr ⟨r, hr, rfl⟩)
        omega
    have := maximal (k + 1) ⟨_, tri', by simp [len]⟩
    omega
  have sub : vs.map (fun u => (chain.map Prod.fst).map fun e => rh u.increment e) ⊆
      LeanCycles.signBox k := by
    intro z hz
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
    apply LeanCycles.mem_signBox (by simp [len])
    intro z hz
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hz
    exact LeanCycles.increment_rh_small u e
  have nd := LeanCycles.nodup_map_on
    (f := fun u : Cycle n => (chain.map Prod.fst).map fun e => rh u.increment e) nodup separate
  have le := LeanCycles.length_le_of_nodup_subset nd sub
  rw [List.length_map, LeanCycles.signBox_length] at le
  exact Nat.le_trans le (Nat.pow_le_pow_right (by omega) kK)

/-! ## Step bounds -/

/-- **Step bound from a barycentric certificate at any scale.** Hives `xs` at scale `t ≥ 1`
containing `t·h₁`, with every secure move at `Σ xs` in the rational span of the directions
`x − t·h₁`: the boundary has at most `5^(xs.length - 1)` distinct step cycles. -/
theorem stepCount_le_of_bary {n : Nat} (b : PartitionBoundary n) {t : Nat} (ht : 1 ≤ t)
    (h₁ : Fiber n (boundaryHeight b) 1) (xs : List (Fiber n (boundaryHeight b) t))
    (anchor : ∃ x ∈ xs, ∀ p, x.val p = (t : Int) * h₁.val p)
    (closed : ∀ c : Cycle n, Secure (sumHeight (xs.map Subtype.val)) c →
      InSpan (gens t h₁.val (xs.map Subtype.val)) c.increment)
    {m : Nat} (steps : LeanCycles.StepCount b m) : m ≤ 5 ^ (xs.length - 1) := by
  have span := bary_span (boundaryHeight_rim b) ht h₁ xs anchor closed
  obtain ⟨x, hx, eq⟩ := anchor
  have chainBound : ∀ chain : List (Segment × LeanCycles.Witness n (boundaryHeight b)),
      LeanCycles.TriChain chain → chain.length ≤ xs.length - 1 := by
    intro chain tri
    have le := chain_le_of_span_zero span (g := fun p => x.val p - (t : Int) * h₁.val p)
      (List.mem_map.mpr ⟨x.val, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩)
      (fun p => by
        have := eq p
        show x.val p - (t : Int) * h₁.val p = 0
        omega) tri
    simp only [gens, List.length_map] at le
    omega
  obtain ⟨vs, nodup, spec, rfl⟩ := steps
  exact steps_le_pow_of_chain_bound b h₁ chainBound nodup (fun c hc => (spec c).mp hc)

theorem pos_of_fiber {n : Nat} {b : PartitionBoundary n} (h₁ : Fiber n (boundaryHeight b) 1) :
    1 ≤ signedStretch b 1 := by
  have counted : HasCount (Fiber n (boundaryHeight b) 1) (signedStretch b 1) :=
    (littlewood_richardson_hives (boundaryHeight_rim b)).hiveCount 1
  obtain ⟨pts, _, all, len⟩ := counted
  have mem := all h₁
  rw [← len]
  cases pts with
  | nil => simp at mem
  | cons _ _ => simp

theorem length_of_baryClosed {n : Nat} {b : PartitionBoundary n}
    {xs : List (Fiber n (boundaryHeight b) 1)} (nd : xs.Nodup) (all : ∀ x, x ∈ xs) :
    xs.length = signedStretch b 1 :=
  count_unique ⟨xs, nd, all, rfl⟩ ((littlewood_richardson_hives (boundaryHeight_rim b)).hiveCount 1)

/-- **Step bound under barycentric closure.** At most `5^(c-1)` distinct step cycles,
`c = c^ν_{λμ}`. -/
theorem stepCount_le_of_baryClosed {n : Nat} (b : PartitionBoundary n) (closed : BaryClosed b)
    {m : Nat} (steps : LeanCycles.StepCount b m) : m ≤ 5 ^ (signedStretch b 1 - 1) := by
  obtain ⟨xs, x₀, nd, all, mem, sec⟩ := closed
  rw [← length_of_baryClosed nd all]
  exact stepCount_le_of_bary b (Nat.le_refl 1) x₀ xs ⟨x₀, mem, fun p => by simp⟩ sec steps

/-! ## Finitely many laws -/

/-- **Finitely many laws for barycentrically closed boundaries.** For every `c ≥ 1` there is
a finite list of functions containing `t ↦ c^{tν}_{tλ,tμ}` for every barycentrically closed
partition boundary, of any length, with `c^ν_{λμ} = c`. -/
theorem lr_finite_laws_baryClosed (c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c → BaryClosed b → ∃ F ∈ laws, ∀ t : Nat, signedStretch b t = F t := by
  obtain ⟨laws, hlaws⟩ := LeanCycles.lr_finite_laws_bounded_steps (5 ^ (c - 1)) c hc
  refine ⟨laws, fun n b base closed => ?_⟩
  obtain ⟨m, steps⟩ := LeanCycles.stepCount_exists b (by omega)
  have le := stepCount_le_of_baryClosed b closed steps
  rw [base] at le
  exact hlaws n b m base steps le

/-- **Finitely many laws under the sumset criterion.** For every `c ≥ 1` a finite list of
functions contains `t ↦ c^{tν}_{tλ,tμ}` for every boundary of any rank with `c^ν_{λμ} = c`
whose integral hives at scale `c` are sums of `c` integral hives at scale one. -/
theorem lr_finite_laws_sumset (c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c →
      (∀ w : Fiber n (boundaryHeight b) c, ∃ ys : List (Fiber n (boundaryHeight b) 1),
        ys.length = c ∧ ∀ p, w.val p = (ys.map fun y => y.val p).sum) →
      ∃ F ∈ laws, ∀ t : Nat, signedStretch b t = F t := by
  obtain ⟨laws, hlaws⟩ := lr_finite_laws_baryClosed c hc
  refine ⟨laws, fun n b base sums => hlaws n b base ?_⟩
  have counted : HasCount (Fiber n (boundaryHeight b) 1) (signedStretch b 1) :=
    (littlewood_richardson_hives (boundaryHeight_rim b)).hiveCount 1
  obtain ⟨x₀⟩ := LeanCycles.base_hive counted (by omega)
  obtain ⟨xs, nd, all, len⟩ := counted
  have lenc : xs.length = c := len.trans base
  rw [← lenc] at sums
  exact baryClosed_of_sums b xs x₀ nd all (all x₀) sums

/-- A **barycentric certificate of size `B`**: at some scale `t ≥ 1`, at most `B` integral
hives containing `t·h₁` (`h₁` a scale-one hive) whose sum has all its secure moves in the
rational span of the directions `x − t·h₁`. Barycentric closure is the certificate made of
the `c` scale-one hives. -/
def BaryCertificate {n : Nat} (b : PartitionBoundary n) (B : Nat) : Prop :=
  ∃ (t : Nat) (h₁ : Fiber n (boundaryHeight b) 1) (xs : List (Fiber n (boundaryHeight b) t)),
    1 ≤ t ∧ xs.length ≤ B ∧ (∃ x ∈ xs, ∀ p, x.val p = (t : Int) * h₁.val p) ∧
    ∀ c : Cycle n, Secure (sumHeight (xs.map Subtype.val)) c →
      InSpan (gens t h₁.val (xs.map Subtype.val)) c.increment

theorem baryCertificate_of_closed {n : Nat} {b : PartitionBoundary n} (closed : BaryClosed b) :
    BaryCertificate b (signedStretch b 1) := by
  obtain ⟨xs, x₀, nd, all, mem, sec⟩ := closed
  exact ⟨1, x₀, xs, Nat.le_refl 1, Nat.le_of_eq (length_of_baryClosed nd all),
    ⟨x₀, mem, fun p => by simp⟩, sec⟩

/-- **Finitely many laws for fixed `c` and fixed certificate size `B`.** -/
theorem lr_finite_laws_certificate (B c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c → BaryCertificate b B →
        ∃ F ∈ laws, ∀ t : Nat, signedStretch b t = F t := by
  obtain ⟨laws, hlaws⟩ := LeanCycles.lr_finite_laws_bounded_steps (5 ^ (B - 1)) c hc
  refine ⟨laws, fun n b base cert => ?_⟩
  obtain ⟨t, h₁, xs, ht, len, anchor, closed⟩ := cert
  obtain ⟨m, steps⟩ := LeanCycles.stepCount_exists b (by omega)
  have le := stepCount_le_of_bary b ht h₁ xs anchor closed steps
  exact hlaws n b m base steps (Nat.le_trans le (Nat.pow_le_pow_right (by omega) (by omega)))

/-! ## The degree bound on these classes -/

/-- `LeanCycles.degree_bound_of_ktt33` for a class of boundaries: finitely many laws at every
fixed `c` within the class bound the growth degree on the class by a function of `c`. -/
theorem degree_bound_of_class (K : ∀ n : Nat, PartitionBoundary n → Prop)
    (finite : ∀ c, 1 ≤ c → ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      K n b → signedStretch b 1 = c → ∃ F ∈ laws, ∀ t, signedStretch b t = F t) :
    ∃ g : Nat → Nat, ∀ (n : Nat) (b : PartitionBoundary n), K n b → 1 ≤ signedStretch b 1 →
      ∃ C M, ∀ t, M ≤ t → signedStretch b t ≤ C * t ^ g (signedStretch b 1) := by
  classical
  have each : ∀ c, ∃ e : Nat, 1 ≤ c → ∀ (n : Nat) (b : PartitionBoundary n),
      K n b → signedStretch b 1 = c → LeanCycles.GrowthDegree (signedStretch b) e := by
    intro c
    by_cases hc : 1 ≤ c
    · obtain ⟨laws, hlaws⟩ := finite c hc
      refine ⟨(laws.map LeanCycles.degOf).sum, fun _ n b kb base => ?_⟩
      obtain ⟨F, hF, eq⟩ := hlaws n b kb base
      have fe : signedStretch b = F := funext eq
      have some : ∃ d, LeanCycles.GrowthDegree F d := by
        obtain ⟨d, C, M, bound⟩ := LeanCycles.lr_growth_exists b
        exact ⟨d, C, M, fun t ht => by rw [← fe]; exact bound t ht⟩
      have le : LeanCycles.degOf F ≤ (laws.map LeanCycles.degOf).sum :=
        LeanCycles.le_sum_of_mem (List.mem_map.mpr ⟨F, hF, rfl⟩)
      rw [fe]
      exact LeanCycles.growth_mono le (LeanCycles.degOf_spec some)
    · exact ⟨0, fun h => absurd h hc⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice each
  exact ⟨g, fun n b kb pos => hg (signedStretch b 1) pos n b kb rfl⟩

/-- **The right-hand side of `LeanCycles.ktt33_iff_degree_bound` for barycentrically closed
boundaries**, all ranks, all `c ≥ 1`. -/
theorem degree_bound_baryClosed :
    ∃ g : Nat → Nat, ∀ (n : Nat) (b : PartitionBoundary n), BaryClosed b →
      ∃ C M, ∀ t, M ≤ t → signedStretch b t ≤ C * t ^ g (signedStretch b 1) := by
  obtain ⟨g, hg⟩ := degree_bound_of_class (fun _ b => BaryClosed b) (fun c hc => by
    obtain ⟨laws, hlaws⟩ := lr_finite_laws_baryClosed c hc
    exact ⟨laws, fun n b kb base => hlaws n b base kb⟩)
  refine ⟨g, fun n b closed => hg n b closed ?_⟩
  obtain ⟨_, x₀, _, _, _, _⟩ := closed
  exact pos_of_fiber x₀

/-- **The degree bound for boundaries with a barycentric certificate of size `B`.** -/
theorem degree_bound_certificate (B : Nat) :
    ∃ g : Nat → Nat, ∀ (n : Nat) (b : PartitionBoundary n), BaryCertificate b B →
      ∃ C M, ∀ t, M ≤ t → signedStretch b t ≤ C * t ^ g (signedStretch b 1) := by
  obtain ⟨g, hg⟩ := degree_bound_of_class (fun _ b => BaryCertificate b B) (fun c hc => by
    obtain ⟨laws, hlaws⟩ := lr_finite_laws_certificate B c hc
    exact ⟨laws, fun n b kb base => hlaws n b base kb⟩)
  refine ⟨g, fun n b cert => hg n b cert ?_⟩
  obtain ⟨_, h₁, _, _, _, _, _⟩ := cert
  exact pos_of_fiber h₁

end GrowthBary

#print axioms GrowthBary.chain_le_of_span_zero
#print axioms GrowthBary.steps_le_pow_of_chain_bound
#print axioms GrowthBary.stepCount_le_of_bary
#print axioms GrowthBary.stepCount_le_of_baryClosed
#print axioms GrowthBary.lr_finite_laws_baryClosed
#print axioms GrowthBary.lr_finite_laws_sumset
#print axioms GrowthBary.lr_finite_laws_certificate
#print axioms GrowthBary.degree_bound_baryClosed
#print axioms GrowthBary.degree_bound_certificate
