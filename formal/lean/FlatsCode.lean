import BaryExists

/-!
# Day 12 / flats — shortest new directions at a relatively interior hive (every `c`)

Unconditional, every rank, every multiplicity.

* `ShortestNew S ws c`: `c` is preserving at `S`, outside the rational span of `ws`, and every
  strictly shorter cycle preserving at `S` lies in that span. `shortestNew_exists`.
* `shortestNew_secure` (**Lemma A for an arbitrary span**): if every direction of `ws` vanishes
  on the flat rhombi of `S`, a shortest new direction is secure at every feasible height `u`
  at which it is preserving and whose flat rhombi contain those of `S`. (The `c = 3` case with
  a two-dimensional span is `ThreeShortest.shortest_secure_of_preserving`.)
* `shortestNew_invisible`: if moreover the differences of the scale-one hives lie in the span,
  a shortest new direction is preserving at no scale-one hive whose flats contain those of `S`.
* `chain_start`, `chain_dichotomy`: at a relatively interior integral hive `R`, starting from
  the scale-one differences, either every integral hive of every scale lies in the span, or
  there is a shortest new direction `c` that is secure at `R`, fixes the flats of `R`, is
  preserving at **no** scale-one hive, and `ws ++ [c]` again satisfies the hypotheses.
* `shortestNew_secure_relInterior`: such a `c` is a secure step at every relatively interior
  integral hive of every scale.
* `BaseVisible b`: at some relatively interior integral hive every preserving cycle is
  preserving at some scale-one hive. `span_of_baseVisible`, `stepCount_le_of_baseVisible`,
  `lr_finite_laws_baseVisible`, `degree_bound_baseVisible`: on this class every hive lies in
  the base span, there are at most `5^(c-1)` step cycles, finitely many laws for each `c`, and
  the right-hand side of `LeanCycles.ktt33_iff_degree_bound` holds. The class contains
  growth's scale-one relative-interior class (`baseVisible_of_relInterior`).

Consequence for the "obstruction code" programme: along any chain of shortest new
directions every element has the same code at the base points (obstructed everywhere), so
codes on the `c` base hives cannot bound the length of such chains.
-/

namespace FlatsCode
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays GrowthBary

/-- `c` is a **shortest new direction** at `S` relative to the directions `ws`. -/
def ShortestNew {n : Nat} (S : Height) (ws : List Height) (c : Cycle n) : Prop :=
  Preserving S c ∧ ¬ InSpan ws c.increment ∧
    ∀ d : Cycle n, d.length < c.length → Preserving S d → InSpan ws d.increment

theorem shortestNew_exists {n : Nat} {S : Height} {ws : List Height} (c : Cycle n)
    (pres : Preserving S c) (bad : ¬ InSpan ws c.increment) :
    ∃ d : Cycle n, ShortestNew S ws d := by
  by_cases shorter : ∃ d : Cycle n, d.length < c.length ∧ Preserving S d ∧
      ¬ InSpan ws d.increment
  · obtain ⟨d, lt, pd, bd⟩ := shorter
    exact shortestNew_exists d pd bd
  · refine ⟨c, pres, bad, fun d lt pd => ?_⟩
    apply Classical.byContradiction
    intro bd
    exact shorter ⟨d, lt, pd, bd⟩
termination_by c.length

/-- **Lemma A for an arbitrary span.** -/
theorem shortestNew_secure {n : Nat} {S : Height} {ws : List Height} {c : Cycle n}
    (flatW : ∀ w ∈ ws, FlatOn n S w) (short : ShortestNew S ws c)
    {u : Height} (feas : Feasible n u)
    (flats : ∀ e, DomainRhombus (Inside n) e → rh S e = 0 → rh u e = 0)
    (pres : Preserving u c) : Secure u c := by
  apply Classical.byContradiction
  intro insecure
  obtain ⟨left, right, shorterL, shorterR, presL, total⟩ :=
    LeanPlane.split_preserving_left feas c pres insecure
  have presLS : Preserving S left := by
    intro e dom flat
    exact presL e dom (flats e dom flat)
  have spanL := short.2.2 left shorterL presLS
  have presRS : Preserving S right := by
    intro e dom flat
    have fixL := flatOn_of_inSpan flatW spanL e dom flat
    have pc := short.1 e dom flat
    have lin : rh c.increment e = rh left.increment e + rh right.increment e := by
      simp only [rh, slack, total]
      omega
    omega
  have spanR := short.2.2 right shorterR presRS
  exact short.2.1 (inSpan_congr (fun p => (total p).symm) (inSpan_add spanL spanR))

/-- A shortest new direction is invisible at every scale-one hive whose flats contain those
of `S`, once the differences of scale-one hives lie in the span. -/
theorem shortestNew_invisible {n : Nat} {b : PartitionBoundary n} {S : Height}
    {ws : List Height} {c : Cycle n} (flatW : ∀ w ∈ ws, FlatOn n S w)
    (short : ShortestNew S ws c) (x₀ : Fiber n (boundaryHeight b) 1)
    (base : ∀ x : Fiber n (boundaryHeight b) 1, InSpan ws (fun p => x.val p - x₀.val p))
    (x : Fiber n (boundaryHeight b) 1)
    (flats : ∀ e, DomainRhombus (Inside n) e → rh S e = 0 → rh x.val e = 0) :
    ¬ Preserving x.val c := by
  intro pres
  have sec := shortestNew_secure flatW short x.property.1 flats pres
  obtain ⟨y, hy⟩ := (secure_iff_fiber_neighbor x c).mp sec
  apply short.2.1
  refine inSpan_congr (fun p => ?_) (inSpan_sub (base y) (base x))
  have hyp : y.val p = x.val p + c.increment p := congrFun hy p
  show y.val p - x₀.val p - (x.val p - x₀.val p) = c.increment p
  omega

theorem gens_flat {n : Nat} {b : PartitionBoundary n} {t : Nat}
    (R : Fiber n (boundaryHeight b) t) (inner : RelInterior b R)
    (x₀ : Fiber n (boundaryHeight b) 1) (xs : List (Fiber n (boundaryHeight b) 1)) :
    ∀ w ∈ gens 1 x₀.val (xs.map Subtype.val), FlatOn n R.val w := by
  intro w mem
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp mem
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hg
  intro e dom flat
  have h1 := inner e dom flat 1 y
  have h2 := inner e dom flat 1 x₀
  simp only [rh, slack] at h1 h2 ⊢
  omega

theorem gens_span {n : Nat} {b : PartitionBoundary n} (x₀ : Fiber n (boundaryHeight b) 1)
    (xs : List (Fiber n (boundaryHeight b) 1)) (all : ∀ x, x ∈ xs)
    (x : Fiber n (boundaryHeight b) 1) :
    InSpan (gens 1 x₀.val (xs.map Subtype.val)) (fun p => x.val p - x₀.val p) := by
  have mem : (fun p => x.val p - ((1 : Nat) : Int) * x₀.val p) ∈
      gens 1 x₀.val (xs.map Subtype.val) :=
    List.mem_map.mpr ⟨x.val, List.mem_map.mpr ⟨x, all x, rfl⟩, rfl⟩
  exact inSpan_congr (fun p => by
    show x.val p - ((1 : Nat) : Int) * x₀.val p = x.val p - x₀.val p
    omega) (inSpan_mem mem)

/-- The chain can start: a relatively interior integral hive exists, and the differences of
the scale-one hives vanish on its flat rhombi and span all scale-one differences. -/
theorem chain_start {n : Nat} (b : PartitionBoundary n) (x₀ : Fiber n (boundaryHeight b) 1)
    (xs : List (Fiber n (boundaryHeight b) 1)) (all : ∀ x, x ∈ xs) :
    ∃ (t : Nat) (R : Fiber n (boundaryHeight b) t), 1 ≤ t ∧ RelInterior b R ∧
      (∀ w ∈ gens 1 x₀.val (xs.map Subtype.val), FlatOn n R.val w) ∧
      ∀ x : Fiber n (boundaryHeight b) 1,
        InSpan (gens 1 x₀.val (xs.map Subtype.val)) (fun p => x.val p - x₀.val p) := by
  obtain ⟨t, R, ht, inner⟩ := exists_relInterior b x₀
  exact ⟨t, R, ht, inner, gens_flat R inner x₀ xs, gens_span x₀ xs all⟩

/-- **One step of a chain of shortest new directions** at a relatively interior hive `R`.
Either every integral hive of every scale lies in the span of `ws` (the chain stops), or a
shortest new direction `c` exists; it is secure at `R`, fixes the flats of `R`, is preserving
at no scale-one hive, and `ws ++ [c]` again vanishes on the flats of `R`. -/
theorem chain_dichotomy {n : Nat} {b : PartitionBoundary n} {t : Nat}
    (R : Fiber n (boundaryHeight b) t) (inner : RelInterior b R)
    (x₀ : Fiber n (boundaryHeight b) 1) (ws : List Height)
    (flatW : ∀ w ∈ ws, FlatOn n R.val w)
    (base : ∀ x : Fiber n (boundaryHeight b) 1, InSpan ws (fun p => x.val p - x₀.val p)) :
    (∀ (s : Nat) (z : Fiber n (boundaryHeight b) s),
        InSpan ws (fun p => z.val p - (s : Int) * x₀.val p)) ∨
      ∃ c : Cycle n, ShortestNew R.val ws c ∧ Secure R.val c ∧ FlatOn n R.val c.increment ∧
        (∀ x : Fiber n (boundaryHeight b) 1, ¬ Preserving x.val c) ∧
        (∀ w ∈ ws ++ [c.increment], FlatOn n R.val w) := by
  by_cases closed : ∀ c : Cycle n, Preserving R.val c → InSpan ws c.increment
  · left
    intro s z
    exact span_of_secure (boundaryHeight_rim b) x₀ R.property.1 ws
      (fun e dom flat => inner e dom flat 1 x₀) flatW
      (fun c sec => closed c (secure_preserving sec)) s z
  · right
    obtain ⟨c0, pres0, bad0⟩ : ∃ c : Cycle n, Preserving R.val c ∧ ¬ InSpan ws c.increment := by
      apply Classical.byContradiction
      intro none
      apply closed
      intro c pres
      apply Classical.byContradiction
      intro bad
      exact none ⟨c, pres, bad⟩
    obtain ⟨c, short⟩ := shortestNew_exists c0 pres0 bad0
    have sec : Secure R.val c :=
      shortestNew_secure flatW short R.property.1 (fun _ _ flat => flat) short.1
    have fix : FlatOn n R.val c.increment := fix_of_relInterior inner c sec
    refine ⟨c, short, sec, fix, fun x => ?_, fun w mem => ?_⟩
    · exact shortestNew_invisible flatW short x₀ base x (fun e dom flat => inner e dom flat 1 x)
    · rcases List.mem_append.mp mem with old | new
      · exact flatW w old
      · rw [List.mem_singleton.mp new]
        exact fix

/-- A shortest new direction at a relatively interior hive `R` is a secure step at every
relatively interior integral hive of every scale. -/
theorem shortestNew_secure_relInterior {n : Nat} {b : PartitionBoundary n} {t s : Nat}
    (R : Fiber n (boundaryHeight b) t) (inner : RelInterior b R) {ws : List Height}
    (flatW : ∀ w ∈ ws, FlatOn n R.val w) {c : Cycle n} (short : ShortestNew R.val ws c)
    (R' : Fiber n (boundaryHeight b) s) (inner' : RelInterior b R') : Secure R'.val c :=
  shortestNew_secure flatW short R'.property.1 (fun e dom flat => inner e dom flat s R')
    (fun e dom flat => short.1 e dom (inner' e dom flat t R))

/-! ## A class with a uniform degree bound: base visibility -/

/-- **Base visibility**: a scale-one hive exists, and at some relatively interior integral
hive `R` every preserving cycle is preserving at some scale-one hive (no direction at `R` is
obstructed at every base hive). -/
def BaseVisible {n : Nat} (b : PartitionBoundary n) : Prop :=
  Nonempty (Fiber n (boundaryHeight b) 1) ∧
    ∃ (t : Nat) (R : Fiber n (boundaryHeight b) t), RelInterior b R ∧
      ∀ c : Cycle n, Preserving R.val c → ∃ x : Fiber n (boundaryHeight b) 1, Preserving x.val c

/-- Growth's scale-one relative-interior class is contained in the base-visibility class. -/
theorem baseVisible_of_relInterior {n : Nat} {b : PartitionBoundary n}
    (x₀ : Fiber n (boundaryHeight b) 1) (inner : RelInterior b x₀) : BaseVisible b :=
  ⟨⟨x₀⟩, 1, x₀, inner, fun _ pres => ⟨x₀, pres⟩⟩

/-- **Base visibility forces the base span**: every integral hive of every scale lies in the
rational affine span of the scale-one hives. -/
theorem span_of_baseVisible {n : Nat} {b : PartitionBoundary n} (vis : BaseVisible b)
    (x₀ : Fiber n (boundaryHeight b) 1) (xs : List (Fiber n (boundaryHeight b) 1))
    (all : ∀ x, x ∈ xs) (s : Nat) (z : Fiber n (boundaryHeight b) s) :
    InSpan (gens 1 x₀.val (xs.map Subtype.val)) (fun p => z.val p - (s : Int) * x₀.val p) := by
  obtain ⟨_, t, R, inner, visible⟩ := vis
  rcases chain_dichotomy R inner x₀ _ (gens_flat R inner x₀ xs) (gens_span x₀ xs all) with
    spans | ⟨c, short, _, _, invisible, _⟩
  · exact spans s z
  · obtain ⟨x, px⟩ := visible c short.1
    exact absurd px (invisible x)

/-- **Step bound under base visibility**: at most `5^(c-1)` step cycles. -/
theorem stepCount_le_of_baseVisible {n : Nat} (b : PartitionBoundary n) (vis : BaseVisible b)
    {m : Nat} (steps : LeanCycles.StepCount b m) : m ≤ 5 ^ (signedStretch b 1 - 1) := by
  obtain ⟨x₀⟩ := vis.1
  obtain ⟨xs, _, all, len⟩ := (littlewood_richardson_hives (boundaryHeight_rim b)).hiveCount 1
  change xs.length = signedStretch b 1 at len
  have span := span_of_baseVisible vis x₀ xs all
  have chainBound : ∀ chain : List (Segment × LeanCycles.Witness n (boundaryHeight b)),
      LeanCycles.TriChain chain → chain.length ≤ signedStretch b 1 - 1 := by
    intro chain tri
    have le := chain_le_of_span_zero span
      (g := fun p => x₀.val p - ((1 : Nat) : Int) * x₀.val p)
      (List.mem_map.mpr ⟨x₀.val, List.mem_map.mpr ⟨x₀, all x₀, rfl⟩, rfl⟩)
      (fun p => by
        show x₀.val p - ((1 : Nat) : Int) * x₀.val p = 0
        omega) tri
    simp only [gens, List.length_map] at le
    omega
  obtain ⟨vs, nodup, spec, rfl⟩ := steps
  exact steps_le_pow_of_chain_bound b x₀ chainBound nodup (fun c hc => (spec c).mp hc)

/-- **Finitely many laws under base visibility**, every rank, every `c ≥ 1`. -/
theorem lr_finite_laws_baseVisible (c : Nat) (hc : 1 ≤ c) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c → BaseVisible b → ∃ F ∈ laws, ∀ t : Nat, signedStretch b t = F t := by
  obtain ⟨laws, hlaws⟩ := LeanCycles.lr_finite_laws_bounded_steps (5 ^ (c - 1)) c hc
  refine ⟨laws, fun n b base vis => ?_⟩
  obtain ⟨m, steps⟩ := LeanCycles.stepCount_exists b (by omega)
  have le := stepCount_le_of_baseVisible b vis steps
  rw [base] at le
  exact hlaws n b m base steps le

/-- **The right-hand side of `LeanCycles.ktt33_iff_degree_bound` on the base-visibility
class**, all ranks, all `c ≥ 1`. -/
theorem degree_bound_baseVisible :
    ∃ g : Nat → Nat, ∀ (n : Nat) (b : PartitionBoundary n), BaseVisible b →
      ∃ C M, ∀ t, M ≤ t → signedStretch b t ≤ C * t ^ g (signedStretch b 1) := by
  obtain ⟨g, hg⟩ := degree_bound_of_class (fun _ b => BaseVisible b) (fun c hc => by
    obtain ⟨laws, hlaws⟩ := lr_finite_laws_baseVisible c hc
    exact ⟨laws, fun n b kb base => hlaws n b base kb⟩)
  refine ⟨g, fun n b vis => hg n b vis ?_⟩
  obtain ⟨x₀⟩ := vis.1
  exact pos_of_fiber x₀

end FlatsCode

#check @FlatsCode.shortestNew_secure
#print axioms FlatsCode.shortestNew_secure
#check @FlatsCode.chain_dichotomy
#print axioms FlatsCode.chain_dichotomy
#check @FlatsCode.chain_start
#print axioms FlatsCode.chain_start
#check @FlatsCode.shortestNew_secure_relInterior
#print axioms FlatsCode.shortestNew_secure_relInterior
#check @FlatsCode.span_of_baseVisible
#print axioms FlatsCode.span_of_baseVisible
#check @FlatsCode.lr_finite_laws_baseVisible
#print axioms FlatsCode.lr_finite_laws_baseVisible
#check @FlatsCode.degree_bound_baseVisible
#print axioms FlatsCode.degree_bound_baseVisible
