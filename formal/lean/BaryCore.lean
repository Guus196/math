import PlaneThree
import BaryChain

/-!
# Barycentric propagation of an affine span (Lean 4.19.0, arbitrary rank)

Let `b` be a partition boundary of arbitrary rank with rim height `h`, and let
`xs = [x₁, …, x_k]` be integral hives at a common scale `t ≥ 1` such that `t·h₁ ∈ xs`
for a scale-one hive `h₁`. Their sum `S = Σ xᵢ` is a hive at scale `k·t`.

`bary_span`: if every **secure move at `S`** has increment in the rational span of the
directions `xᵢ − t·h₁`, then **every integral hive at every scale `s`** lies in the rational
affine span of the `xᵢ`, i.e. `z − s·h₁` lies in that rational span.

Proof. A rhombus flat at `S` is flat at every `xᵢ` (slacks are nonnegative and add) and at
`h₁`, hence on the whole span; so secure moves at `S` fix the flats of `S`. The general
fixed-flats lemma `LeanPlane.secure_sums_of_fixed_flats` (consequences/PlaneThree.lean) then
writes every cycle preserving at `S` as a sum of secure moves at `S`, so it lies in the span.
A secure step from a hive in the affine span preserves at `S` (its flats contain those of
`S`), so it stays in the affine span. Every fibre is connected under secure steps
(`HiveAlgorithm3.biConnected`) and contains `s·h₁`.

Consequences proved here:
* `fulton_all_ranks`: multiplicity one forces `c^{tν}_{tλ,tμ} = 1` for every `t`
  (Fulton's conjecture, Knutson–Tao–Woodward), in every rank, from the hive model alone.
  The hypothesis of `bary_span` is vacuous for `xs = [h₁]`.
* `bary_closed_span`: the scale-one criterion with `xs` the list of all scale-one hives.
* `baryClosed_of_sums`: it holds whenever every hive at scale `c` is a sum of `c`
  scale-one hives.
-/

namespace GrowthBary

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays

/-! ## Heights: sums, rhombus linearity -/

/-- Pointwise sum of a list of heights. -/
def sumHeight (xs : List Height) : Height := fun p => (xs.map fun x => x p).sum

/-- Directions `x − t·h₁`. -/
def gens (t : Nat) (h₁ : Height) (xs : List Height) : List Height :=
  xs.map fun x p => x p - (t : Int) * h₁ p

/-- Rhombus values of a height, as a vector indexed by segments. -/
def rhVec (g : Height) : Segment → Int := fun e => rh g e

theorem rh_add (f g : Height) (e : Segment) : rh (fun p => f p + g p) e = rh f e + rh g e := by
  simp only [rh, slack]
  omega

theorem rh_sub (f g : Height) (e : Segment) : rh (fun p => f p - g p) e = rh f e - rh g e := by
  simp only [rh, slack]
  omega

theorem rh_smul (a : Int) (g : Height) (e : Segment) : rh (fun p => a * g p) e = a * rh g e := by
  simp only [rh, slack, Int.mul_sub, Int.mul_add] <;> omega

theorem rh_sumHeight : ∀ (xs : List Height) (e : Segment),
    rh (sumHeight xs) e = (xs.map fun x => rh x e).sum
  | [], e => by simp [sumHeight, rh, slack]
  | x :: xs, e => by
      have ih := rh_sumHeight xs e
      have split : sumHeight (x :: xs) = fun p => x p + sumHeight xs p := by
        funext p
        simp [sumHeight]
      rw [split, rh_add, ih]
      simp

theorem rh_comb : ∀ (ws : List Height) (c : Nat → Int) (e : Segment),
    rh (comb ws c) e = comb (ws.map rhVec) c e
  | [], c, e => by simp [comb, rh, slack]
  | w :: ws, c, e => by
      have split : comb (w :: ws) c = fun p => c 0 * w p + comb ws (fun j => c (j + 1)) p := by
        funext p
        rfl
      rw [split, rh_add, rh_smul, rh_comb ws (fun j => c (j + 1)) e]
      rfl

theorem inSpan_rh {ws : List Height} {u : Height} (hu : InSpan ws u) :
    InSpan (ws.map rhVec) (rhVec u) := by
  obtain ⟨m, hm, c, hc⟩ := hu
  refine ⟨m, hm, c, fun e => ?_⟩
  show m * rh u e = comb (ws.map rhVec) c e
  rw [← rh_smul, ← rh_comb]
  congr 1
  funext p
  exact hc p

theorem sum_nonneg' : ∀ (l : List Int), (∀ a ∈ l, 0 ≤ a) → 0 ≤ l.sum
  | [], _ => by simp
  | x :: l, h => by
      have rest := sum_nonneg' l (fun a ha => h a (List.mem_cons_of_mem _ ha))
      have hx := h x List.mem_cons_self
      simp only [List.sum_cons]
      omega

theorem eq_zero_of_sum_zero : ∀ (l : List Int), (∀ a ∈ l, 0 ≤ a) → l.sum = 0 → ∀ a ∈ l, a = 0
  | [], _, _, _, mem => by simp at mem
  | x :: l, h, sum, a, mem => by
      have rest := sum_nonneg' l (fun b hb => h b (List.mem_cons_of_mem _ hb))
      have hx := h x List.mem_cons_self
      simp only [List.sum_cons] at sum
      rcases List.mem_cons.mp mem with eq | tail
      · rw [eq]
        omega
      · exact eq_zero_of_sum_zero l (fun b hb => h b (List.mem_cons_of_mem _ hb)) (by omega) a tail

theorem feasible_sum {n : Nat} (xs : List Height) (feas : ∀ x ∈ xs, Feasible n x) :
    Feasible n (sumHeight xs) := by
  intro e dom
  rw [rh_sumHeight]
  apply sum_nonneg'
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact feas x hx e dom

theorem flat_of_sum_flat {n : Nat} {xs : List Height} (feas : ∀ x ∈ xs, Feasible n x)
    {e : Segment} (dom : DomainRhombus (Inside n) e) (flat : rh (sumHeight xs) e = 0) :
    ∀ x ∈ xs, rh x e = 0 := by
  intro x hx
  rw [rh_sumHeight] at flat
  exact eq_zero_of_sum_zero _ (fun a ha => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    exact feas y hy e dom) flat _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- `s·h₁` as a hive at scale `s`. -/
def scaleHive {n : Nat} {h : Height} (s : Nat) (h₁ : Fiber n h 1) : Fiber n h s :=
  ⟨fun p => (s : Int) * h₁.val p, fun e dom => by
      rw [rh_smul]
      exact Int.mul_nonneg (by omega) (h₁.property.1 e dom),
    fun p out => by
      have r := h₁.property.2 p out
      simp only [scaled] at r ⊢
      rw [r]
      simp⟩

theorem walk_closed {V : Type} {R : V → V → Prop} {x y : V} (walk : Walk R x y)
    {P : V → Prop} (closed : ∀ {a b}, R a b → P a → P b) (start : P x) : P y := by
  induction walk with
  | nil => exact start
  | cons edge _ ih => exact ih (closed edge start)

/-! ## The propagation theorem -/

/-- **Barycentric span propagation.** Hives `xs` at scale `t ≥ 1` containing `t·h₁`; if every
secure move at their sum lies in the rational span of the directions `x − t·h₁`, then every
integral hive `z` at every scale `s` satisfies `z − s·h₁ ∈ span`. -/
theorem bary_span {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) {t : Nat} (ht : 1 ≤ t) (h₁ : Fiber n h 1)
    (xs : List (Fiber n h t)) (anchor : ∃ x ∈ xs, ∀ p, x.val p = (t : Int) * h₁.val p)
    (closed : ∀ c : Cycle n, Secure (sumHeight (xs.map Subtype.val)) c →
      InSpan (gens t h₁.val (xs.map Subtype.val)) c.increment)
    (s : Nat) (z : Fiber n h s) :
    InSpan (gens t h₁.val (xs.map Subtype.val)) (fun p => z.val p - (s : Int) * h₁.val p) := by
  have feasXs : ∀ x ∈ xs.map Subtype.val, Feasible n x := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.property.1
  have feasS : Feasible n (sumHeight (xs.map Subtype.val)) := feasible_sum _ feasXs
  have flatX : ∀ e, DomainRhombus (Inside n) e → rh (sumHeight (xs.map Subtype.val)) e = 0 →
      ∀ x ∈ xs.map Subtype.val, rh x e = 0 :=
    fun e dom flat => flat_of_sum_flat feasXs dom flat
  have flatH : ∀ e, DomainRhombus (Inside n) e → rh (sumHeight (xs.map Subtype.val)) e = 0 →
      rh h₁.val e = 0 := by
    intro e dom flat
    obtain ⟨x, hx, eq⟩ := anchor
    have hxe := flatX e dom flat x.val (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have hx' : x.val = fun p => (t : Int) * h₁.val p := funext eq
    rw [hx', rh_smul] at hxe
    rcases Int.mul_eq_zero.mp hxe with z | z
    · omega
    · exact z
  have flatG : ∀ e, DomainRhombus (Inside n) e → rh (sumHeight (xs.map Subtype.val)) e = 0 →
      ∀ g ∈ gens t h₁.val (xs.map Subtype.val), rhVec g e = 0 := by
    intro e dom flat g hg
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
    show rh (fun p => x p - (t : Int) * h₁.val p) e = 0
    rw [rh_sub, rh_smul, flatX e dom flat x hx, flatH e dom flat, Int.mul_zero, Int.sub_zero]
  have spanFlat : ∀ v, InSpan (gens t h₁.val (xs.map Subtype.val)) v →
      ∀ e, DomainRhombus (Inside n) e → rh (sumHeight (xs.map Subtype.val)) e = 0 →
        rh v e = 0 := by
    intro v hv e dom flat
    obtain ⟨m, hm, c, hc⟩ := inSpan_rh hv
    have zero : comb ((gens t h₁.val (xs.map Subtype.val)).map rhVec) c e = 0 :=
      comb_vanish_at _ c e (fun w hw => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
        exact flatG e dom flat g hg)
    have he := hc e
    rw [zero] at he
    rcases Int.mul_eq_zero.mp he with z | z
    · exact absurd z hm
    · exact z
  have fixed : ∀ c : Cycle n, Secure (sumHeight (xs.map Subtype.val)) c →
      LeanPlane.FixesFlats (sumHeight (xs.map Subtype.val)) c :=
    fun c sec e dom flat => spanFlat _ (closed c sec) e dom flat
  have presSpan : ∀ c : Cycle n, Preserving (sumHeight (xs.map Subtype.val)) c →
      InSpan (gens t h₁.val (xs.map Subtype.val)) c.increment := by
    intro c pres
    obtain ⟨_, steps, good, sum⟩ := LeanPlane.secure_sums_of_fixed_flats feasS fixed c pres
    have all := inSpan_listSum (fun (a : Cycle n) => a.increment) steps
      (fun a ha => closed a (good a ha))
    exact inSpan_congr (fun p => (sum p).symm) all
  have step : ∀ {y w : Fiber n h s}, SecureStep y w →
      InSpan (gens t h₁.val (xs.map Subtype.val)) (fun p => y.val p - (s : Int) * h₁.val p) →
      InSpan (gens t h₁.val (xs.map Subtype.val)) (fun p => w.val p - (s : Int) * h₁.val p) := by
    intro y w hstep hy
    obtain ⟨c, hc⟩ := hstep
    have pres : Preserving (sumHeight (xs.map Subtype.val)) c := by
      intro e dom flat
      have yflat : rh y.val e = 0 := by
        have hz := spanFlat _ hy e dom flat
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
    InSpan (gens t h₁.val (xs.map Subtype.val)) (fun p => y.val p - (s : Int) * h₁.val p))
    (fun hs hy => step hs hy) ?_
  exact inSpan_congr (fun p => by
    show (0 : Int) = (s : Int) * h₁.val p - (s : Int) * h₁.val p
    omega) (inSpan_zero _)

/-! ## Multiplicity one: Fulton's conjecture in every rank -/

theorem nodup_single {α : Type} (a : α) : [a].Nodup :=
  List.nodup_cons.mpr ⟨(fun h => nomatch h), List.nodup_nil⟩

/-- **Fulton's conjecture (Knutson–Tao–Woodward), all ranks.** If `c^ν_{λμ} = 1` then
`c^{tν}_{tλ,tμ} = 1` for every natural `t`. Here it follows from the hive model alone:
`bary_span` with `xs = [h₁]`, whose hypothesis is vacuous since a secure move at the only
scale-one hive would produce a second one. -/
theorem fulton_all_ranks {n : Nat} (b : PartitionBoundary n) (one : signedMultiplicity b = 1)
    (t : Nat) : signedStretch b t = 1 := by
  have rim := boundaryHeight_rim b
  have model := littlewood_richardson_hives rim
  have count1 : HasCount (Fiber n (boundaryHeight b) 1) 1 := by
    have counted : HasCount (Fiber n (boundaryHeight b) 1) (signedStretch b 1) :=
      model.hiveCount 1
    rwa [LeanPlane.stretch_one, one] at counted
  obtain ⟨pts, _, all, len⟩ := count1
  obtain ⟨h₁, rfl⟩ : ∃ h₁, pts = [h₁] := by
    match pts, len with
    | [a], _ => exact ⟨a, rfl⟩
  have uniq : ∀ x : Fiber n (boundaryHeight b) 1, x = h₁ := fun x => by
    have hx := all x
    simpa using hx
  have anchor : ∃ x ∈ [h₁], ∀ p, x.val p = ((1 : Nat) : Int) * h₁.val p :=
    ⟨h₁, List.mem_cons_self, fun p => by simp⟩
  have closed : ∀ c : Cycle n, Secure (sumHeight ([h₁].map Subtype.val)) c →
      InSpan (gens 1 h₁.val ([h₁].map Subtype.val)) c.increment := by
    intro c sec
    exfalso
    have Sval : sumHeight ([h₁].map Subtype.val) = h₁.val := by
      funext p
      simp [sumHeight]
    rw [Sval] at sec
    obtain ⟨y, hy⟩ := (secure_iff_fiber_neighbor h₁ c).mp sec
    rw [uniq y] at hy
    obtain ⟨e, _, _, jump⟩ := c.increment_primitive
    have a : h₁.val e.src = h₁.val e.src + c.increment e.src := congrFun hy e.src
    have d : h₁.val e.dst = h₁.val e.dst + c.increment e.dst := congrFun hy e.dst
    omega
  have single : ∀ z : Fiber n (boundaryHeight b) t, z = scaleHive t h₁ := by
    intro z
    obtain ⟨m, hm, c, hc⟩ := bary_span rim (Nat.le_refl 1) h₁ [h₁] anchor closed t z
    apply Subtype.ext
    funext p
    have hp : m * (z.val p - (t : Int) * h₁.val p) =
        comb (gens 1 h₁.val ([h₁].map Subtype.val)) c p := hc p
    have zero : comb (gens 1 h₁.val ([h₁].map Subtype.val)) c p = 0 := by
      simp [gens, comb]
    rw [zero] at hp
    rcases Int.mul_eq_zero.mp hp with h0 | h0
    · exact absurd h0 hm
    · show z.val p = (t : Int) * h₁.val p
      omega
  have countT : HasCount (Fiber n (boundaryHeight b) t) 1 :=
    ⟨[scaleHive t h₁], nodup_single _, fun z => by rw [single z]; exact List.mem_cons_self, rfl⟩
  exact count_unique (model.hiveCount t) countT

/-! ## The scale-one barycentric criterion -/

/-- **Barycentric closure at scale one.** For the complete duplicate-free list `xs` of the
`c` integral hives at scale one and a member `x₀`, every secure move at `S = Σ xs` (a hive
at scale `c`) has increment in the rational span of the differences `x − x₀`. -/
def BaryClosed {n : Nat} (b : PartitionBoundary n) : Prop :=
  ∃ (xs : List (Fiber n (boundaryHeight b) 1)) (x₀ : Fiber n (boundaryHeight b) 1),
    xs.Nodup ∧ (∀ x, x ∈ xs) ∧ x₀ ∈ xs ∧
    ∀ c : Cycle n, Secure (sumHeight (xs.map Subtype.val)) c →
      InSpan (gens 1 x₀.val (xs.map Subtype.val)) c.increment

/-- Under barycentric closure every integral hive at every scale lies in the rational affine
span of the scale-one hives. -/
theorem bary_closed_span {n : Nat} {b : PartitionBoundary n} (closed : BaryClosed b) :
    ∃ (xs : List (Fiber n (boundaryHeight b) 1)) (x₀ : Fiber n (boundaryHeight b) 1),
      xs.Nodup ∧ (∀ x, x ∈ xs) ∧ x₀ ∈ xs ∧
      ∀ (s : Nat) (z : Fiber n (boundaryHeight b) s),
        InSpan (gens 1 x₀.val (xs.map Subtype.val)) (fun p => z.val p - (s : Int) * x₀.val p) := by
  obtain ⟨xs, x₀, nd, all, mem, sec⟩ := closed
  refine ⟨xs, x₀, nd, all, mem, fun s z => ?_⟩
  exact bary_span (boundaryHeight_rim b) (Nat.le_refl 1) x₀ xs ⟨x₀, mem, fun p => by simp⟩ sec s z

/-! ## A sufficient condition: the scale-`c` fibre is the `c`-fold sumset -/

theorem sum_rim {n : Nat} {h : Height} {t : Nat} {p : Pt} (out : ¬ Interior n p) :
    ∀ xs : List (Fiber n h t),
      sumHeight (xs.map Subtype.val) p = ((xs.length * t : Nat) : Int) * h p
  | [] => by simp [sumHeight]
  | x :: xs => by
      have ih := sum_rim out xs
      have hx : x.val p = (t : Int) * h p := x.property.2 p out
      have split : sumHeight ((x :: xs).map Subtype.val) p =
          x.val p + sumHeight (xs.map Subtype.val) p := by
        simp [sumHeight]
      rw [split, ih, hx, List.length_cons, Nat.add_mul, Nat.one_mul, Int.natCast_add, Int.add_mul]
      omega

/-- The sum of a list of scale-one hives, as a hive at scale `xs.length`. -/
def sumFiberOne {n : Nat} {h : Height} (xs : List (Fiber n h 1)) : Fiber n h xs.length :=
  ⟨sumHeight (xs.map Subtype.val),
    feasible_sum _ (fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact y.property.1),
    fun p out => by
      rw [sum_rim out xs, Nat.mul_one]
      rfl⟩

theorem sum_map_sub_const {α : Type} (f : α → Int) (a : Int) : ∀ l : List α,
    (l.map fun y => f y - a).sum = (l.map f).sum - (l.length : Int) * a
  | [] => by simp
  | y :: l => by
      have ih := sum_map_sub_const f a l
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Int.natCast_add,
        Int.add_mul]
      omega

/-- **Sumset criterion.** If every integral hive at scale `c` is a sum of `c` integral hives
at scale one, the boundary is barycentrically closed. -/
theorem baryClosed_of_sums {n : Nat} (b : PartitionBoundary n)
    (xs : List (Fiber n (boundaryHeight b) 1)) (x₀ : Fiber n (boundaryHeight b) 1)
    (nd : xs.Nodup) (all : ∀ x, x ∈ xs) (mem : x₀ ∈ xs)
    (sums : ∀ w : Fiber n (boundaryHeight b) xs.length,
      ∃ ys : List (Fiber n (boundaryHeight b) 1), ys.length = xs.length ∧
        ∀ p, w.val p = (ys.map fun y => y.val p).sum) :
    BaryClosed b := by
  refine ⟨xs, x₀, nd, all, mem, fun c sec => ?_⟩
  obtain ⟨w, hw⟩ := (secure_iff_fiber_neighbor (sumFiberOne xs) c).mp sec
  obtain ⟨ys, len, hys⟩ := sums w
  have term : ∀ y : Fiber n (boundaryHeight b) 1,
      InSpan (gens 1 x₀.val (xs.map Subtype.val)) (fun p => y.val p - ((1 : Nat) : Int) * x₀.val p) :=
    fun y => inSpan_mem (List.mem_map.mpr ⟨y.val, List.mem_map.mpr ⟨y, all y, rfl⟩, rfl⟩)
  have sumY := inSpan_listSum (fun (y : Fiber n (boundaryHeight b) 1) p =>
    y.val p - ((1 : Nat) : Int) * x₀.val p) ys (fun y _ => term y)
  have sumX := inSpan_listSum (fun (y : Fiber n (boundaryHeight b) 1) p =>
    y.val p - ((1 : Nat) : Int) * x₀.val p) xs (fun y _ => term y)
  refine inSpan_congr (fun p => ?_) (inSpan_sub sumY sumX)
  have wp : w.val p = (sumFiberOne xs).val p + c.increment p := congrFun hw p
  have sp : (sumFiberOne xs).val p = (xs.map fun x => x.val p).sum := by
    show ((xs.map Subtype.val).map fun x => x p).sum = _
    rw [List.map_map]
    rfl
  rw [sum_map_sub_const (fun y : Fiber n (boundaryHeight b) 1 => y.val p),
    sum_map_sub_const (fun y : Fiber n (boundaryHeight b) 1 => y.val p), len, ← hys p, ← sp]
  omega

end GrowthBary

#print axioms GrowthBary.bary_span
#print axioms GrowthBary.fulton_all_ranks
#print axioms GrowthBary.bary_closed_span
#print axioms GrowthBary.baryClosed_of_sums
