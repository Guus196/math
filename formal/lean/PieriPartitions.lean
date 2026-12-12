import PieriCells
import PieriAlternants

/-! Identify the independent exponent intervals with horizontal strips of partitions. -/

namespace PieriPartitions

open HiveFlowTransport PieriCells PieriAlgebra
open HiveLocal.Primitive (total total_congr total_sub)

variable {n : Nat}

def exponent (p : Partition n) (i : Fin n) : Nat := p.part i + (n - 1 - i.val)
def exponents (p : Partition n) : List Nat := List.ofFn (exponent p)

@[simp] theorem length_exponents (p : Partition n) : (exponents p).length = n :=
  List.length_ofFn

@[simp] theorem get_exponents (p : Partition n) (i : Nat) (hi : i < (exponents p).length) :
    (exponents p)[i] = exponent p ⟨i, by simpa using hi⟩ :=
  List.getElem_ofFn hi

theorem exponents_descending (p : Partition n) : (exponents p).Pairwise (· > ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  let a : Fin n := ⟨i, by simpa using hi⟩
  let b : Fin n := ⟨j, by simpa using hj⟩
  simp only [get_exponents]
  change p.part b + (n - 1 - j) < p.part a + (n - 1 - i)
  have order : p.part b ≤ p.part a := p.decreasing a b (Nat.le_of_lt lt)
  have := b.isLt
  change j < n at this
  omega

private theorem mem_interval (a count : Nat) (v : Increment) :
    v ∈ interval a count ↔ v.1 = a ∧ v.2 < count := by
  obtain ⟨b, d⟩ := v
  simp only [interval, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨rfl, hi⟩
  · rintro ⟨rfl, hi⟩
    exact ⟨d, hi, rfl, rfl⟩

private theorem length_bounded (p : Nat) (as : List Nat) : (bounded p as).length = as.length := by
  induction as generalizing p with
  | nil => rfl
  | cons a as ih => simp [bounded, ih]

@[simp] theorem length_allowed (k : Nat) (as : List Nat) :
    (allowed k as).length = as.length := by
  cases as <;> simp [allowed, length_bounded]

private theorem bounded_get (p : Nat) (as : List Nat) (i : Nat) (hi : i < as.length) :
    (bounded p as)[i]'(by simpa only [length_bounded] using hi) =
      interval as[i] ((p :: as)[i]'(by simp; omega) - as[i]) := by
  induction as generalizing i p with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h : i < as.length := by simpa using hi
      exact ih a i h

private theorem allowed_first (k : Nat) (as : List Nat) (hi : 0 < as.length) :
    (allowed k as)[0]'(by simpa only [length_allowed] using hi) = interval as[0] (k + 1) := by
  cases as with
  | nil => simp at hi
  | cons => rfl

private theorem allowed_next (k : Nat) (as : List Nat) (i : Nat) (hi : i + 1 < as.length) :
    (allowed k as)[i + 1]'(by simpa only [length_allowed] using hi) =
      interval as[i + 1] (as[i]'(by omega) - as[i + 1]) := by
  cases as with
  | nil => simp at hi
  | cons a as =>
    have h : i < as.length := by simpa using hi
    exact bounded_get a as i h

private theorem mem_choices (opts : List (List α)) (as : List α) :
    as ∈ choices opts ↔
      ∃ e : as.length = opts.length, ∀ i (hi : i < as.length), as[i] ∈ opts[i]'(e ▸ hi) := by
  induction opts generalizing as with
  | nil => cases as <;> simp [choices]
  | cons l ls ih =>
    cases as with
    | nil => simp [choices]
    | cons a as =>
      constructor
      · intro mem
        obtain ⟨b, hb, hbs⟩ := List.mem_flatMap.mp mem
        obtain ⟨r, hr, same⟩ :=
          List.mem_map.mp (show a :: as ∈ (choices ls).map (b :: ·) from hbs)
        injection same with head tail
        subst b
        subst r
        obtain ⟨length, get⟩ := (ih as).mp hr
        refine ⟨by simp [length], fun i hi => ?_⟩
        cases i with
        | zero => exact hb
        | succ i => exact get i (by simpa using hi)
      · rintro ⟨length, get⟩
        have head : a ∈ l := get 0 (by simp)
        have tail : as ∈ choices ls := (ih as).mpr
          ⟨by simpa using length, fun i hi => get (i + 1) (by simpa using hi)⟩
        exact List.mem_flatMap.mpr ⟨a, head, List.mem_map.mpr ⟨as, tail, rfl⟩⟩

private theorem mem_allowed_slot (p : Partition n) (k i : Nat) (hi : i < n) (a : Increment) :
    a ∈ (allowed k (exponents p))[i]'(by simpa using hi) ↔
      a.1 = exponent p ⟨i, hi⟩ ∧
      (i = 0 → a.2 ≤ k) ∧
      (∀ j : Fin n, j.val + 1 = i → p.part ⟨i, hi⟩ + a.2 ≤ p.part j) := by
  cases i with
  | zero =>
    rw [allowed_first k (exponents p) (by simpa using hi), mem_interval, get_exponents]
    constructor
    · rintro ⟨base, top⟩
      exact ⟨base, fun _ => by omega, fun j h => by omega⟩
    · rintro ⟨base, top, _⟩
      exact ⟨base, by have := top rfl; omega⟩
  | succ i =>
    rw [allowed_next k (exponents p) i (by simpa using hi), mem_interval]
    simp only [get_exponents, Nat.succ_ne_zero, false_implies, true_and]
    let j : Fin n := ⟨i, by omega⟩
    let r : Fin n := ⟨i + 1, hi⟩
    have monotone : p.part r ≤ p.part j := p.decreasing j r (Nat.le_succ i)
    have gap :
        a.2 < exponent p j - exponent p r ↔ p.part r + a.2 ≤ p.part j := by
      unfold exponent
      change a.2 < (p.part j + (n - 1 - i)) - (p.part r + (n - 1 - (i + 1))) ↔ _
      omega
    constructor
    · rintro ⟨base, inc⟩
      refine ⟨base, fun j' next => ?_⟩
      have same : j' = j := Fin.ext (by change j'.val = i; omega)
      rw [same]
      exact gap.mp inc
    · rintro ⟨base, cross⟩
      exact ⟨base, gap.mpr (cross j rfl)⟩

def increments (p : Partition n) (d : Fin n → Nat) : List Increment :=
  List.ofFn fun i => (exponent p i, d i)

def IncrementsFit (p : Partition n) (k : Nat) (d : Fin n → Nat) : Prop :=
  (∀ i : Fin n, i.val = 0 → d i ≤ k) ∧
    ∀ i j : Fin n, i.val + 1 = j.val → p.part j + d j ≤ p.part i

theorem increments_mem (p : Partition n) (k : Nat) (d : Fin n → Nat) :
    increments p d ∈ choices (allowed k (exponents p)) ↔ IncrementsFit p k d := by
  rw [mem_choices]
  constructor
  · rintro ⟨_, get⟩
    have slot (i : Fin n) := (mem_allowed_slot p k i i.isLt (exponent p i, d i)).mp
      (by simpa only [increments, List.getElem_ofFn] using
        get i (by simpa only [increments, List.length_ofFn] using i.isLt))
    exact ⟨fun i => (slot i).2.1, fun i j next => (slot j).2.2 i next⟩
  · intro fit
    refine ⟨by simp [increments], fun i hi => ?_⟩
    have hn : i < n := by simpa only [increments, List.length_ofFn] using hi
    let r : Fin n := ⟨i, hn⟩
    have slot : (increments p d)[i] = (exponent p r, d r) := List.getElem_ofFn hi
    rw [slot]
    exact (mem_allowed_slot p k i hn _).mpr
      ⟨rfl, fit.1 r, fun j next => fit.2 j r next⟩

private theorem length_choice (p : Partition n) (k : Nat) (as : List Increment)
    (mem : as ∈ choices (allowed k (exponents p))) : as.length = n := by
  obtain ⟨length, _⟩ := (mem_choices _ _).mp mem
  simpa only [length_allowed, length_exponents] using length

def widthsOf (p : Partition n) (k : Nat) (as : List Increment)
    (mem : as ∈ choices (allowed k (exponents p))) (i : Fin n) : Nat :=
  (as[i.val]'(length_choice p k as mem ▸ i.isLt)).2

theorem increments_widthsOf (p : Partition n) (k : Nat) (as : List Increment)
    (mem : as ∈ choices (allowed k (exponents p))) :
    increments p (widthsOf p k as mem) = as := by
  refine List.ext_getElem (by simp [increments, length_choice p k as mem]) ?_
  intro i hl hr
  obtain ⟨_, get⟩ := (mem_choices _ _).mp mem
  have hi : i < n := by simpa [length_choice p k as mem] using hr
  have base := ((mem_allowed_slot p k i hi as[i]).mp (get i hr)).1
  simp only [increments, List.getElem_ofFn, widthsOf, ← base]

private theorem ofFn_snoc (f : Fin (n + 1) → α) :
    List.ofFn f = (List.ofFn fun i : Fin n => f i.castSucc) ++ [f (Fin.last n)] := by
  refine List.ext_getElem (by simp) ?_
  intro i hi _
  simp only [List.length_ofFn] at hi
  by_cases lt : i < n
  · rw [List.getElem_append_left (by simpa using lt)]
    simp only [List.getElem_ofFn]
    rfl
  · rw [List.getElem_append_right (by simpa using lt)]
    have eq : i = n := by omega
    subst i
    simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero, List.getElem_ofFn]
    rfl

private theorem sum_append_nat (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons a as ih => simp [ih, Nat.add_assoc]

private theorem casts_sum_ofFn (f : Nat → Nat) (m : Nat) :
    ((List.ofFn (fun i : Fin m => f i)).sum : Int) = total m (fun i => (f i : Int)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ofFn_snoc, sum_append_nat, Int.natCast_add, total]
    simpa using congrArg (· + (f m : Int)) ih

private theorem map_ofFn (f : Fin n → α) (g : α → β) :
    (List.ofFn f).map g = List.ofFn (fun i => g (f i)) := by
  refine List.ext_getElem (by simp) ?_
  intro i _ _
  simp

private theorem degree_size (p q : Partition n) (d : Fin n → Nat)
    (parts : ∀ i, q.part i = p.part i + d i) :
    (degree (increments p d) : Int) = q.size - p.size := by
  let f (i : Nat) := if h : i < n then d ⟨i, h⟩ else 0
  have hf : (fun i : Fin n => f i) = d := funext (fun i => dif_pos i.isLt)
  rw [degree, increments, map_ofFn]
  change ((List.ofFn d).sum : Int) = _
  rw [← hf, casts_sum_ofFn, Partition.size, Partition.size, ← total_sub]
  apply total_congr
  intro i hi
  unfold f Partition.atIndex
  rw [dif_pos hi, dif_pos hi, dif_pos hi, parts, Int.natCast_add]
  omega

private theorem head_le_degree (p : Partition n) (d : Fin n → Nat) (i : Fin n)
    (hi : i.val = 0) : d i ≤ degree (increments p d) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have eq : i = 0 := Fin.ext hi
    subst i
    simp only [degree, increments, map_ofFn, List.ofFn_succ, List.sum_cons]
    exact Nat.le_add_right _ _

def outer (p : Partition n) (d : Fin n → Nat)
    (cross : ∀ i j : Fin n, i.val + 1 = j.val → p.part j + d j ≤ p.part i) : Partition n where
  part i := p.part i + d i
  decreasing i j order := by
    by_cases same : i = j
    · exact same ▸ Nat.le_refl _
    · have lt : i.val < j.val := by
        have le : i.val ≤ j.val := order
        have ne : i.val ≠ j.val := fun h => same (Fin.ext h)
        omega
      let a : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
      have next : a.val + 1 = j.val := by dsimp [a]; omega
      have le : i ≤ a := by show i.val ≤ a.val; dsimp [a]; omega
      exact Nat.le_trans (cross a j next)
        (Nat.le_trans (p.decreasing i a le) (Nat.le_add_right _ _))

theorem outer_strip (p : Partition n) (d : Fin n → Nat)
    (cross : ∀ i j : Fin n, i.val + 1 = j.val → p.part j + d j ≤ p.part i) :
    HorizontalStrip p (outer p d cross) :=
  ⟨fun _ => Nat.le_add_right _ _, cross⟩

theorem partition_ext {p q : Partition n} (h : ∀ i, p.part i = q.part i) : p = q := by
  cases p
  cases q
  congr
  exact funext h

abbrev IntervalTerm (p : Partition n) (k : Nat) :=
  { as : List Increment // as ∈ choices (allowed k (exponents p)) ∧ degree as = k }

abbrev StripTerm (p : Partition n) (k : Nat) :=
  { q : Partition n // HorizontalStrip p q ∧ q.size = p.size + (k : Int) }

def toStrip (p : Partition n) (k : Nat) (a : IntervalTerm p k) : StripTerm p k := by
  let d := widthsOf p k a.val a.property.1
  have eq := increments_widthsOf p k a.val a.property.1
  have fit := (increments_mem p k d).mp (eq ▸ a.property.1)
  let q := outer p d fit.2
  refine ⟨q, outer_strip p d fit.2, ?_⟩
  have size := degree_size p q d (fun _ => rfl)
  rw [eq, a.property.2] at size
  omega

def toIntervals (p : Partition n) (k : Nat) (q : StripTerm p k) : IntervalTerm p k := by
  let d (i : Fin n) := q.val.part i - p.part i
  have parts (i : Fin n) : q.val.part i = p.part i + d i := by
    have := q.property.1.1 i
    dsimp [d]
    omega
  have degreeEq : degree (increments p d) = k := by
    have h := degree_size p q.val d parts
    rw [q.property.2] at h
    omega
  refine ⟨increments p d, (increments_mem p k d).mpr ⟨?_, ?_⟩, degreeEq⟩
  · intro i hi
    rw [← degreeEq]
    exact head_le_degree p d i hi
  · intro i j next
    rw [← parts j]
    exact q.property.1.2 i j next

/-- Every independent tuple of degree k is one horizontal strip of size k and conversely. -/
theorem interval_strip_bijection (p : Partition n) (k : Nat) :
    (∀ a : IntervalTerm p k, toIntervals p k (toStrip p k a) = a) ∧
      (∀ q : StripTerm p k, toStrip p k (toIntervals p k q) = q) := by
  constructor
  · intro a
    apply Subtype.ext
    change increments p (fun i => (p.part i + widthsOf p k a.val a.property.1 i) - p.part i) = a.val
    simp only [Nat.add_sub_cancel_left, increments_widthsOf]
  · intro q
    apply Subtype.ext
    apply partition_ext
    intro i
    have inside := q.property.1.1 i
    change p.part i + widthsOf p k (toIntervals p k q).val (toIntervals p k q).property.1 i = q.val.part i
    unfold widthsOf
    change p.part i + ((increments p (fun j => q.val.part j - p.part j))[i.val]'(by simp [increments])).2
        = q.val.part i
    simp only [increments, List.getElem_ofFn]
    change p.part i + (q.val.part i - p.part i) = q.val.part i
    omega

/-- The raised exponent of each selected column is precisely the outer partition exponent. -/
theorem raised_exponents (p : Partition n) (k : Nat) (a : IntervalTerm p k) :
    a.val.map raised = exponents (toStrip p k a).val := by
  let d := widthsOf p k a.val a.property.1
  have eq := increments_widthsOf p k a.val a.property.1
  change a.val.map raised = List.ofFn (fun i : Fin n => (p.part i + d i) + (n - 1 - i.val))
  rw [← eq, increments, map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [raised, exponent, d]
  omega

theorem exponents_injective {p q : Partition n} (eq : exponents p = exponents q) : p = q := by
  apply partition_ext
  intro i
  have lt : i.val < (exponents p).length := (length_exponents p).symm ▸ i.isLt
  have lt' : i.val < (exponents q).length := (length_exponents q).symm ▸ i.isLt
  have same := congrArg (fun l : List Nat => l[i.val]?) eq
  change (exponents p)[i.val]? = (exponents q)[i.val]? at same
  rw [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem lt', Option.some.injEq,
    get_exponents, get_exponents] at same
  change p.part i + (n - 1 - i.val) = q.part i + (n - 1 - i.val) at same
  omega

private theorem interval_nodup (a count : Nat) : (interval a count).Nodup := by
  unfold interval List.Nodup
  exact List.nodup_range.map _ (fun x y h eq => h (congrArg Prod.snd eq))

private theorem bounded_nodup (p : Nat) (as : List Nat) :
    ∀ l ∈ bounded p as, List.Nodup l := by
  induction as generalizing p with
  | nil => simp [bounded]
  | cons a as ih => simp only [bounded, List.forall_mem_cons]; exact ⟨interval_nodup _ _, ih a⟩

private theorem choices_nodup (opts : List (List α)) (hd : ∀ l ∈ opts, List.Nodup l) :
    (choices opts).Nodup := by
  induction opts with
  | nil => simp [choices]
  | cons l ls ih =>
    have tail := ih (fun l h => hd l (List.mem_cons_of_mem _ h))
    have head := hd l List.mem_cons_self
    unfold choices List.Nodup
    apply List.pairwise_flatMap.mpr
    refine ⟨fun a _ => tail.map _ (fun _ _ h eq => h (List.cons.inj eq).2), ?_⟩
    apply head.imp
    intro a b ne ys hy zs hz eq
    obtain ⟨ys, _, rfl⟩ := List.mem_map.mp hy
    obtain ⟨zs, _, rfl⟩ := List.mem_map.mp hz
    exact ne (List.cons.inj eq).1

def degreeChoices (p : Partition n) (k : Nat) : List (List Increment) :=
  (choices (allowed k (exponents p))).filter (fun a => decide (degree a = k))

private theorem mem_degreeChoices (p : Partition n) (k : Nat) (a : List Increment) :
    a ∈ degreeChoices p k ↔ a ∈ choices (allowed k (exponents p)) ∧ degree a = k := by
  simp [degreeChoices]

def selected (p : Partition n) (k : Nat) : List (IntervalTerm p k) :=
  (degreeChoices p k).attachWith _ (fun a h => (mem_degreeChoices p k a).mp h)

theorem selected_complete (p : Partition n) (k : Nat) (a : IntervalTerm p k) :
    a ∈ selected p k :=
  (List.mem_attachWith _ a).mpr ((mem_degreeChoices p k a.val).mpr a.property)

theorem selected_nodup (p : Partition n) (k : Nat) : (selected p k).Nodup := by
  have all : ∀ l ∈ allowed k (exponents p), l.Nodup := by
    cases exponents p with
    | nil => simp [allowed]
    | cons a as =>
      simp only [allowed, List.forall_mem_cons]
      exact ⟨interval_nodup _ _, bounded_nodup a as⟩
  have raw : (degreeChoices p k).Nodup := (choices_nodup _ all).filter _
  have vals : (selected p k).map Subtype.val = degreeChoices p k :=
    List.attachWith_map_subtype_val _
  apply List.Pairwise.of_map (S := fun a b : List Increment => a ≠ b) Subtype.val
    (fun a b ne eq => ne (congrArg Subtype.val eq))
  rw [vals]
  exact raw

/-- Every horizontal strip of the prescribed degree occurs exactly once. -/
def strips (p : Partition n) (k : Nat) : List (StripTerm p k) :=
  (selected p k).map (toStrip p k)

theorem strips_complete (p : Partition n) (k : Nat) (q : StripTerm p k) :
    q ∈ strips p k :=
  List.mem_map.mpr ⟨toIntervals p k q, selected_complete p k _, (interval_strip_bijection p k).2 q⟩

theorem strips_nodup (p : Partition n) (k : Nat) : (strips p k).Nodup :=
  (selected_nodup p k).map _ (fun a b ne same =>
    ne (by simpa only [(interval_strip_bijection p k).1] using congrArg (toIntervals p k) same))

def rows (n : Nat) : List (Fin n) := List.finRange n

def partitionAlternant {R : Type u} [Ring R] (x : Fin n → R) (p : Partition n) : R :=
  alternant x (exponents p) (rows n)

private theorem sum_filter_degree {R : Type u} [Ring R] (f : List Increment → R)
    (k : Nat) (l : List (List Increment)) :
    sum (l.map fun a => if k = degree a then f a else 0) =
      sum ((l.filter fun a => decide (degree a = k)).map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : degree a = k
    · simp [h, ih]
    · simp [h, Ne.symm h, ih]

theorem horizontal_pieri_partition_sum {R : Type u} [Ring R] (x : Fin n → R)
    (p : Partition n) (k : Nat) :
    partitionAlternant x p * complete x (rows n) k =
      sum ((strips p k).map fun q => partitionAlternant x q.val) := by
  rw [partitionAlternant, horizontal_pieri x _ _ k (exponents_descending p), sum_filter_degree]
  change sum ((degreeChoices p k).map fun a => alternant x (a.map raised) (rows n)) = _
  have term :
      (fun a : IntervalTerm p k => partitionAlternant x (toStrip p k a).val) =
        fun a => alternant x (a.val.map raised) (rows n) := by
    funext a
    rw [partitionAlternant, raised_exponents p k a]
  rw [strips, List.map_map]
  simp only [Function.comp_def, term]
  exact congrArg sum (List.attachWith_map_val
    (f := fun (a : List Increment) => alternant x (a.map raised) (rows n)) _).symm

end PieriPartitions

#print axioms PieriPartitions.exponents_descending
#print axioms PieriPartitions.interval_strip_bijection
#print axioms PieriPartitions.raised_exponents
#print axioms PieriPartitions.strips_complete
#print axioms PieriPartitions.strips_nodup
#print axioms PieriPartitions.horizontal_pieri_partition_sum
