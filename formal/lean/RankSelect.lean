import GrowthSteps
import KTTJoin

/-!
# At most `5^d` step cycles under growth `O(t^d)`

Let `v₁, …, v_m` be the distinct cycles occurring in secure steps (at any scale) of an LR
triple with `c ≥ 1` and `f(t) = c^{tν}_{tλ,tμ} ≤ C t^d` for large `t`.

* The difference `v - w` of two step cycles is itself the increment of a secure step:
  if `x → x + v` at scale `t` and `x' → x' + w` at scale `s`, then
  `x + x' + w → x + x' + v` at scale `t + s` (`diffWitness`).
* A *triangular chain* `(e_k, u_k)` of rhombi and step increments, where each new `u_k`
  vanishes on all older rhombi and not on `e_k`, has `ℤ`-independent increments
  (`triChain_independent`), so it has at most `d` members (growth forcing).
* Take a chain of maximal length `k ≤ d`. Its rhombi separate the step cycles: two cycles
  `v ≠ w` agreeing on them differ on some rhombus `e` (rigidity of the finite fibre), and
  `(e, v - w)` would extend the chain.
* Rhombus values of cycles lie in `{-2,…,2}`, so `m ≤ 5^k ≤ 5^d` (`steps_le_pow_degree`).

With `KTTJoin` this gives finitely many stretching functions for fixed `c` and fixed growth
degree `d` (`lr_finite_laws_bounded_degree`), and fixed-`c` finiteness (KTT 3.3) from any
bound of the growth degree in terms of `c` (`ktt33_of_degree_bound`).
-/

namespace LeanCycles

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays

theorem rh_add (f g : Height) (e : Segment) :
    rh (fun p => f p + g p) e = rh f e + rh g e := by
  simp only [rh, slack]
  omega

/-! ## Differences of step cycles are step increments -/

/-- If `x → x + a` at scale `t` and `x' → x' + b` at scale `s` are secure steps, then
`x + x' + b → x + x' + a` is a step at scale `t + s` with increment `a - b`. -/
noncomputable def diffWitness {n : Nat} {h : Height} {t s : Nat} (x y : Fiber n h t) (x' y' : Fiber n h s)
    (a b : Cycle n) (sa : y.val = fun p => x.val p + a.increment p)
    (sb : y'.val = fun p => x'.val p + b.increment p) : Witness n h where
  scale := t + s
  start := ⟨fun p => x.val p + y'.val p,
    fun e dom => by
      rw [rh_add]
      have h1 := x.property.1 e dom
      have h2 := y'.property.1 e dom
      omega,
    fun p out => by
      have e1 : x.val p = (t : Int) * h p := x.property.2 p out
      have e2 : y'.val p = (s : Int) * h p := y'.property.2 p out
      show x.val p + y'.val p = ((t + s : Nat) : Int) * h p
      rw [e1, e2, Int.natCast_add, Int.add_mul]⟩
  inc := fun p => a.increment p - b.increment p
  next := fun e dom => by
    have eq : (fun p => (x.val p + y'.val p) + (a.increment p - b.increment p)) =
        fun p => y.val p + x'.val p := by
      funext p
      have ya : y.val p = x.val p + a.increment p := congrFun sa p
      have yb : y'.val p = x'.val p + b.increment p := congrFun sb p
      show (x.val p + y'.val p) + (a.increment p - b.increment p) = y.val p + x'.val p
      omega
    have h1 := y.property.1 e dom
    have h2 := x'.property.1 e dom
    show 0 ≤ rh (fun p => (x.val p + y'.val p) + (a.increment p - b.increment p)) e
    rw [eq, rh_add]
    omega
  rimZero := fun p out => by
    show a.increment p - b.increment p = 0
    rw [a.increment_boundary out, b.increment_boundary out, Int.sub_self]

theorem diffWitness_inc {n : Nat} {h : Height} {t s : Nat} (x y : Fiber n h t)
    (x' y' : Fiber n h s) (a b : Cycle n) (sa : y.val = fun p => x.val p + a.increment p)
    (sb : y'.val = fun p => x'.val p + b.increment p) :
    (diffWitness x y x' y' a b sa sb).inc = fun p => a.increment p - b.increment p := rfl

/-! ## Triangular chains are independent -/

/-- A chain of rhombi and witnesses, newest first: the newest increment vanishes on every
older rhombus and not on its own rhombus. -/
def TriChain {n : Nat} {h : Height} : List (Segment × Witness n h) → Prop
  | [] => True
  | q :: rest => TriChain rest ∧ rh q.2.inc q.1 ≠ 0 ∧ ∀ r ∈ rest, rh q.2.inc r.1 = 0

theorem triChain_cons {n : Nat} {h : Height} {rest : List (Segment × Witness n h)}
    {e : Segment} {w : Witness n h} (tri : TriChain rest) (nz : rh w.inc e ≠ 0)
    (van : ∀ r ∈ rest, rh w.inc r.1 = 0) : TriChain ((e, w) :: rest) := by
  show TriChain rest ∧ rh w.inc e ≠ 0 ∧ ∀ r ∈ rest, rh w.inc r.1 = 0
  exact ⟨tri, nz, van⟩

/-- `Σ_j c_j rh(u_j, e)`. -/
def rhCombo {n : Nat} {h : Height} : List (Witness n h) → (Nat → Int) → Segment → Int
  | [], _, _ => 0
  | w :: ws, c, e => c 0 * rh w.inc e + rhCombo ws (fun j => c (j + 1)) e

theorem rh_incCombo {n : Nat} {h : Height} :
    ∀ (ws : List (Witness n h)) (c : Nat → Int) (e : Segment),
      rh (incCombo ws c) e = rhCombo ws c e
  | [], _, _ => by simp [incCombo, rhCombo, rh, slack]
  | w :: ws, c, e => by
      have rest := rh_incCombo ws (fun j => c (j + 1)) e
      show rh (fun p => c 0 * w.inc p + incCombo ws (fun j => c (j + 1)) p) e =
        c 0 * rh w.inc e + rhCombo ws (fun j => c (j + 1)) e
      rw [← rest]
      simp only [rh, slack, Int.mul_sub, Int.mul_add]
      omega

theorem rhCombo_vanish {n : Nat} {h : Height} :
    ∀ (ws : List (Witness n h)) (c : Nat → Int) (e : Segment),
      (∀ j, j < ws.length → c j = 0) → rhCombo ws c e = 0
  | [], _, _, _ => rfl
  | w :: ws, c, e, zero => by
      have head : c 0 = 0 := zero 0 (by simp only [List.length_cons]; omega)
      have rest := rhCombo_vanish ws (fun j => c (j + 1)) e
        (fun j hj => zero (j + 1) (by simp only [List.length_cons]; omega))
      show c 0 * rh w.inc e + rhCombo ws (fun j => c (j + 1)) e = 0
      rw [head, rest, Int.zero_mul, Int.add_zero]

theorem triChain_zero {n : Nat} {h : Height} :
    ∀ (chain : List (Segment × Witness n h)) (c : Nat → Int), TriChain chain →
      (∀ q ∈ chain, rhCombo (chain.map Prod.snd) c q.1 = 0) →
        ∀ j, j < chain.length → c j = 0
  | [], _, _, _, j, hj => by simp at hj
  | q :: rest, c, tri, zero, j, hj => by
      have tri' : TriChain rest ∧ rh q.2.inc q.1 ≠ 0 ∧ ∀ r ∈ rest, rh q.2.inc r.1 = 0 := tri
      obtain ⟨triRest, nz, van⟩ := tri'
      have restZero : ∀ r ∈ rest,
          rhCombo (rest.map Prod.snd) (fun j => c (j + 1)) r.1 = 0 := by
        intro r hr
        have this : c 0 * rh q.2.inc r.1 +
            rhCombo (rest.map Prod.snd) (fun j => c (j + 1)) r.1 = 0 :=
          zero r (List.mem_cons_of_mem _ hr)
        rw [van r hr, Int.mul_zero, Int.zero_add] at this
        exact this
      have ih := triChain_zero rest (fun j => c (j + 1)) triRest restZero
      have tail : rhCombo (rest.map Prod.snd) (fun j => c (j + 1)) q.1 = 0 :=
        rhCombo_vanish _ _ _ (fun j hj => ih j (by simpa using hj))
      have own : c 0 * rh q.2.inc q.1 +
          rhCombo (rest.map Prod.snd) (fun j => c (j + 1)) q.1 = 0 :=
        zero q (by simp)
      rw [tail, Int.add_zero] at own
      have c0 : c 0 = 0 := by
        rcases Int.mul_eq_zero.mp own with z | z
        · exact z
        · exact absurd z nz
      cases j with
      | zero => exact c0
      | succ j => exact ih j (by simp only [List.length_cons] at hj; omega)

theorem triChain_independent {n : Nat} {h : Height} {chain : List (Segment × Witness n h)}
    (tri : TriChain chain) : Independent (chain.map Prod.snd) := by
  intro c zero j hj
  refine triChain_zero chain c tri ?_ j (by simpa using hj)
  intro q _
  rw [← rh_incCombo]
  have flat : incCombo (chain.map Prod.snd) c = fun _ => 0 := funext zero
  rw [flat]
  simp [rh, slack]

/-- Under growth `O(t^d)` a triangular chain has at most `d` members. -/
theorem triChain_length_le {n : Nat} (b : PartitionBoundary n) {d C M : Nat}
    (growth : ∀ t, M ≤ t → signedStretch b t ≤ C * t ^ d)
    {chain : List (Segment × Witness n (boundaryHeight b))} (tri : TriChain chain) :
    chain.length ≤ d := by
  have := lr_independent_steps_le_degree b (chain.map Prod.snd) (triChain_independent tri) growth
  simpa using this

/-! ## Maximal chains separate the step cycles -/

theorem exists_largest {Q : Nat → Prop} (N : Nat) (q0 : Q 0) (bound : ∀ k, Q k → k ≤ N) :
    ∃ k, Q k ∧ ∀ k', Q k' → k' ≤ k := by
  apply Classical.byContradiction
  intro none
  have grow : ∀ i, ∃ k, Q k ∧ i ≤ k := by
    intro i
    induction i with
    | zero => exact ⟨0, q0, Nat.le_refl 0⟩
    | succ i ih =>
      obtain ⟨k, qk, ik⟩ := ih
      apply Classical.byContradiction
      intro no
      apply none
      refine ⟨k, qk, fun k' qk' => ?_⟩
      apply Classical.byContradiction
      intro gt
      exact no ⟨k', qk', by omega⟩
  obtain ⟨k, qk, le⟩ := grow (N + 1)
  have := bound k qk
  omega

/-- Two distinct cycles differ on some rhombus (rigidity of the finite fibre). -/
theorem separating_rhombus {n : Nat} {h : Height} {k : Nat} (count : HasCount (Fiber n h 1) k)
    (h0 : Fiber n h 1) {a b : Cycle n} (ne : a ≠ b) :
    ∃ e, DomainRhombus (Inside n) e ∧ rh a.increment e ≠ rh b.increment e := by
  apply Classical.byContradiction
  intro none
  apply ne
  apply Cycle.increment_injective
  funext p
  have zero : a.increment p - b.increment p = 0 :=
    fiber_rigid count h0 (d := fun q => a.increment q - b.increment q)
      (fun q out => by
        show a.increment q - b.increment q = 0
        rw [a.increment_boundary out, b.increment_boundary out, Int.sub_self])
      (fun e dom => by
        rw [rh_sub]
        apply Classical.byContradiction
        intro nz
        exact none ⟨e, dom, by omega⟩) p
  omega

/-- **Rank selection.** If `f(t) ≤ C t^d` for large `t`, then any duplicate-free list of
cycles occurring in secure steps has at most `5^d` members. -/
theorem steps_le_pow_degree {n : Nat} (b : PartitionBoundary n) (base : 1 ≤ signedStretch b 1)
    {d C M : Nat} (growth : ∀ t, M ≤ t → signedStretch b t ≤ C * t ^ d)
    {vs : List (Cycle n)} (nodup : vs.Nodup)
    (steps : ∀ c ∈ vs, StepCycle (boundaryHeight b) c) : vs.length ≤ 5 ^ d := by
  classical
  have rim := boundaryHeight_rim b
  have model := littlewood_richardson_hives rim
  have count1 : HasCount (Fiber n (boundaryHeight b) 1) (signedStretch b 1) := model.hiveCount 1
  obtain ⟨h0⟩ := base_hive count1 base
  obtain ⟨k, ⟨chain, tri, len⟩, maximal⟩ :=
    exists_largest (Q := fun k => ∃ chain : List (Segment × Witness n (boundaryHeight b)),
        TriChain chain ∧ chain.length = k) d ⟨[], trivial, rfl⟩
      (fun k hk => by
        obtain ⟨chain, tri, len⟩ := hk
        rw [← len]
        exact triChain_length_le b growth tri)
  have kd : k ≤ d := by
    rw [← len]
    exact triChain_length_le b growth tri
  have separate : ∀ u ∈ vs, ∀ v ∈ vs,
      (chain.map Prod.fst).map (fun e => rh u.increment e) =
        (chain.map Prod.fst).map (fun e => rh v.increment e) → u = v := by
    intro u hu v hv same
    apply Classical.byContradiction
    intro ne
    obtain ⟨e, _, diff⟩ := separating_rhombus count1 h0 ne
    obtain ⟨t, u0, u1, su⟩ := steps u hu
    obtain ⟨s, v0, v1, sv⟩ := steps v hv
    have tri' : TriChain ((e, diffWitness u0 u1 v0 v1 u v su sv) :: chain) := by
      apply triChain_cons tri
      · rw [diffWitness_inc, rh_sub]
        omega
      · intro r hr
        rw [diffWitness_inc, rh_sub]
        have eq : rh u.increment r.1 = rh v.increment r.1 :=
          map_eq_at same (List.mem_map.mpr ⟨r, hr, rfl⟩)
        omega
    have := maximal (k + 1) ⟨_, tri', by simp [len]⟩
    omega
  have sub : vs.map (fun u => (chain.map Prod.fst).map fun e => rh u.increment e) ⊆
      signBox k := by
    intro z hz
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
    apply mem_signBox (by simp [len])
    intro z hz
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hz
    exact increment_rh_small u e
  have nd := nodup_map_on (f := fun u : Cycle n => (chain.map Prod.fst).map fun e => rh u.increment e)
    nodup separate
  have le := length_le_of_nodup_subset nd sub
  rw [List.length_map, signBox_length] at le
  exact Nat.le_trans le (Nat.pow_le_pow_right (by omega) kd)

theorem stepCount_le_pow_degree {n : Nat} (b : PartitionBoundary n)
    (base : 1 ≤ signedStretch b 1) {d C M : Nat}
    (growth : ∀ t, M ≤ t → signedStretch b t ≤ C * t ^ d) {m : Nat} (steps : StepCount b m) :
    m ≤ 5 ^ d := by
  obtain ⟨vs, nodup, spec, rfl⟩ := steps
  exact steps_le_pow_degree b base growth nodup (fun c hc => (spec c).mp hc)

/-! ## Finiteness for fixed `c` and fixed growth degree -/

/-- **Fixed `c`, fixed degree.** For all `d` and `c ≥ 1` there is a finite list of functions
containing `t ↦ c^{tν}_{tλ,tμ}` for every partition boundary, of any length, with
`c^ν_{λμ} = c` and `c^{tν}_{tλ,tμ} = O(t^d)`. -/
theorem lr_finite_laws_bounded_degree (d c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c → (∃ C M, ∀ t, M ≤ t → signedStretch b t ≤ C * t ^ d) →
        ∃ F ∈ laws, ∀ t : Nat, signedStretch b t = F t := by
  obtain ⟨laws, hlaws⟩ := lr_finite_laws_bounded_steps (5 ^ d) c hc
  refine ⟨laws, fun n b base grow => ?_⟩
  obtain ⟨C, M, growth⟩ := grow
  have pos : 1 ≤ signedStretch b 1 := by omega
  obtain ⟨m, steps⟩ := stepCount_exists b pos
  exact hlaws n b m base steps (stepCount_le_pow_degree b pos growth steps)

/-- **KTT 3.3 from a degree bound.** If the growth degree of LR stretching is bounded by a
function `g` of `c = c^ν_{λμ}` alone, then for every `c ≥ 1` only finitely many stretching
functions occur. The hypothesis `degree` is the only remaining input. -/
theorem ktt33_of_degree_bound (g : Nat → Nat)
    (degree : ∀ (n : Nat) (b : PartitionBoundary n), 1 ≤ signedStretch b 1 →
      ∃ C M, ∀ t, M ≤ t → signedStretch b t ≤ C * t ^ g (signedStretch b 1))
    (c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c → ∃ F ∈ laws, ∀ t : Nat, signedStretch b t = F t := by
  obtain ⟨laws, hlaws⟩ := lr_finite_laws_bounded_degree (g c) c hc
  refine ⟨laws, fun n b base => hlaws n b base ?_⟩
  have bound := degree n b (by omega)
  rw [base] at bound
  exact bound

end LeanCycles

#print axioms LeanCycles.diffWitness
#print axioms LeanCycles.triChain_independent
#print axioms LeanCycles.separating_rhombus
#print axioms LeanCycles.steps_le_pow_degree
#print axioms LeanCycles.stepCount_le_pow_degree
#print axioms LeanCycles.lr_finite_laws_bounded_degree
#print axioms LeanCycles.ktt33_of_degree_bound
