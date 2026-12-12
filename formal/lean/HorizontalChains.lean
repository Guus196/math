import SignedJacobi

namespace GeneralLR

open HiveFlowTransport PieriAlgebra PieriCells PieriPartitions JacobiSeries

variable {n : Nat}

/-- A chain stores the successive outer shapes. Its inner shape is supplied separately. -/
abbrev Path (n : Nat) := List (Partition n)

def stage (p : Partition n) (ps : Path n) : Nat → Partition n
  | 0 => p
  | i + 1 => match ps with
    | [] => p
    | q :: qs => stage q qs i

@[simp] theorem stage_zero (p : Partition n) (ps : Path n) : stage p ps 0 = p := by
  cases ps <;> rfl

def endpoint (p : Partition n) (ps : Path n) : Partition n := stage p ps ps.length

@[simp] theorem endpoint_nil (p : Partition n) : endpoint p [] = p := rfl
@[simp] theorem endpoint_cons (p q : Partition n) (ps : Path n) :
    endpoint p (q :: ps) = endpoint q ps := rfl

def Step (p q : Partition n) (d : Int) : Prop :=
  0 ≤ d ∧ HorizontalStrip p q ∧ q.size = p.size + d

def IsChain (p : Partition n) : List Int → Path n → Prop
  | [], [] => True
  | d :: ds, q :: qs => Step p q d ∧ IsChain q ds qs
  | _, _ => False

def chains (p : Partition n) : List Int → List (Path n)
  | [] => [[]]
  | d :: ds => if 0 ≤ d then
      (strips p d.toNat).flatMap fun q => (chains q.val ds).map (q.val :: ·)
    else []

theorem mem_chains {p : Partition n} {ds : List Int} {ps : Path n} :
    ps ∈ chains p ds ↔ IsChain p ds ps := by
  induction ds generalizing p ps with
  | nil => cases ps <;> simp [chains, IsChain]
  | cons d ds ih =>
    by_cases nonneg : 0 ≤ d
    · have cast := Int.toNat_of_nonneg nonneg
      cases ps with
      | nil => simp [chains, IsChain, nonneg]
      | cons q qs =>
        rw [chains, if_pos nonneg, List.mem_flatMap]
        constructor
        · rintro ⟨r, _, h⟩
          obtain ⟨path, mem, eq⟩ := List.mem_map.mp h
          cases eq
          exact ⟨⟨nonneg, r.property.1, by simpa only [cast] using r.property.2⟩, ih.mp mem⟩
        · rintro ⟨⟨_, strip, size⟩, tail⟩
          let r : StripTerm p d.toNat := ⟨q, strip, by simpa only [cast] using size⟩
          exact ⟨r, strips_complete p _ r, List.mem_map.mpr ⟨qs, ih.mpr tail, rfl⟩⟩
    · cases ps <;> simp [chains, IsChain, Step, nonneg]

theorem chains_nodup (p : Partition n) (ds : List Int) : (chains p ds).Nodup := by
  induction ds generalizing p with
  | nil => simp [chains]
  | cons d ds ih =>
    rw [chains]
    split
    · apply nodup_flatMap (strips_nodup p d.toNat)
      · intro q _
        exact (ih q.val).map _ (fun _ _ ne eq => ne (List.cons.inj eq).2)
      · intro q _ r _ path m m'
        obtain ⟨tail, _, eq⟩ := List.mem_map.mp m
        obtain ⟨other, _, eq'⟩ := List.mem_map.mp m'
        exact Subtype.ext (List.cons.inj (eq.trans eq'.symm)).1
    · simp

theorem chain_length {p : Partition n} {ds : List Int} {ps : Path n}
    (h : IsChain p ds ps) : ps.length = ds.length := by
  induction ds generalizing p ps with
  | nil => cases ps <;> simp_all [IsChain]
  | cons d ds ih =>
    cases ps with
    | nil => exact False.elim h
    | cons q qs => simpa only [List.length_cons] using congrArg Nat.succ (ih h.2)

theorem stage_step {p : Partition n} {ds : List Int} {ps : Path n}
    (h : IsChain p ds ps) (i : Nat) (hi : i < ds.length) :
    Step (stage p ps i) (stage p ps (i + 1)) ds[i] := by
  induction ds generalizing p ps i with
  | nil => simp at hi
  | cons d ds ih =>
    cases ps with
    | nil => exact False.elim h
    | cons q qs =>
      cases i with
      | zero => simpa [stage] using h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem chain_of_stages {p : Partition n} {ds : List Int} {ps : Path n}
    (len : ps.length = ds.length)
    (steps : ∀ i (hi : i < ds.length), Step (stage p ps i) (stage p ps (i + 1)) ds[i]) :
    IsChain p ds ps := by
  induction ds generalizing p ps with
  | nil => simp_all [IsChain]
  | cons d ds ih =>
    cases ps with
    | nil => simp at len
    | cons q qs =>
      exact ⟨by simpa [stage] using steps 0 (by simp), ih (by simpa using len) (fun i hi =>
        steps (i + 1) (by simpa using hi))⟩

theorem stage_mono {p : Partition n} {ds : List Int} {ps : Path n}
    (h : IsChain p ds ps) {i j : Nat} (le : i ≤ j) (hj : j ≤ ps.length) (r : Fin n) :
    (stage p ps i).part r ≤ (stage p ps j).part r := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    rw [eq]
    exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i = j + 1
    · rw [eq]; exact Nat.le_refl _
    · have smaller := ih (by omega) (by omega)
      have len := chain_length h
      exact Nat.le_trans smaller ((stage_step h j (by omega)).2.1.1 r)

theorem path_ext {p : Partition n} {ps qs : Path n} (len : ps.length = qs.length)
    (same : ∀ i, i ≤ ps.length → stage p ps i = stage p qs i) : ps = qs := by
  induction ps generalizing p qs with
  | nil => exact (List.eq_nil_iff_length_eq_zero.mpr len.symm).symm
  | cons a as ih =>
    cases qs with
    | nil => simp at len
    | cons b bs =>
      have eq : a = b := by simpa [stage] using same 1 (by simp)
      subst b
      exact congrArg (a :: ·) (ih (by simpa using len) (fun i hi =>
        same (i + 1) (by simpa using hi)))

theorem stage_range (f : Nat → Partition n) (m s i : Nat) (hi : i ≤ m) :
    stage (f s) ((List.range' (s + 1) m).map f) i = f (s + i) := by
  induction m generalizing s i with
  | zero =>
    have eq : i = 0 := by omega
    rw [eq]
    rfl
  | succ m ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.range'_succ, List.map_cons, stage, ih (s + 1) i (by omega)]
      congr 1
      omega

private theorem product_complete_chains {R : Type u} [Ring R] (x : Fin n → R)
    (p : Partition n) (ds : List Int) :
    partitionAlternant x p * product (ds.map (completeInt x (rows n))) =
      sum ((chains p ds).map fun ps => partitionAlternant x (endpoint p ps)) := by
  induction ds generalizing p with
  | nil => simp [chains]
  | cons d ds ih =>
    by_cases nonneg : 0 ≤ d
    · rw [List.map_cons, product_cons, ← mul_assoc, ← Int.toNat_of_nonneg nonneg,
        completeInt_nat, horizontal_pieri_partition_sum, mul_comm, ← sum_mul_map]
      simp only [chains, Int.toNat_ofNat, Int.ofNat_nonneg, if_true, sum_flatMap]
      congr 1
      apply List.map_congr_left
      intro q _
      rw [mul_comm, ih, List.map_map]
      rfl
    · simp [chains, nonneg, completeInt_neg x (rows n) (Int.lt_of_not_ge nonneg)]

/-- A determinant summand together with a choice of every successive partition. -/
structure Term (n : Nat) where
  order : List (Fin n)
  odd : Bool
  path : Path n

def terms (p mu : Partition n) : List (Term n) :=
  (determinantOrders n).flatMap fun (order, odd) =>
    (chains p (weights mu order)).map fun ps => ⟨order, odd, ps⟩

theorem mem_terms {p mu : Partition n} {t : Term n} :
    t ∈ terms p mu ↔
      (t.order, t.odd) ∈ determinantOrders n ∧ IsChain p (weights mu t.order) t.path := by
  obtain ⟨order, odd, ps⟩ := t
  rw [terms, List.mem_flatMap]
  constructor
  · rintro ⟨⟨pathOrder, sign⟩, ord, pathMem⟩
    obtain ⟨path, mem, eq⟩ := List.mem_map.mp pathMem
    cases eq
    exact ⟨ord, mem_chains.mp mem⟩
  · rintro ⟨ord, valid⟩
    exact ⟨(order, odd), ord, List.mem_map.mpr ⟨ps, mem_chains.mpr valid, rfl⟩⟩

theorem terms_nodup (p mu : Partition n) : (terms p mu).Nodup := by
  unfold terms
  apply nodup_flatMap (determinantOrders_nodup n)
  · rintro ⟨order, odd⟩ _
    exact (chains_nodup p (weights mu order)).map _ (fun _ _ ne eq => ne (congrArg Term.path eq))
  · rintro ⟨o, s⟩ _ ⟨o', s'⟩ _ t ht ht'
    obtain ⟨ps, _, eq⟩ := List.mem_map.mp ht
    obtain ⟨ps', _, eq'⟩ := List.mem_map.mp ht'
    exact congrArg (fun t : Term n => (t.order, t.odd)) (eq.trans eq'.symm)

/-- Jacobi–Trudi and iterated horizontal Pieri, in alternant normalization. -/
theorem signed_chain_expansion {R : Type u} [Ring R] (x : Fin n → R)
    (p mu : Partition n) :
    partitionAlternant x p * JacobiTrudi.jacobiDet x mu =
      sum ((terms p mu).map fun t => signed t.odd (partitionAlternant x (endpoint p t.path))) := by
  rw [jacobi_signed_products, ← sum_mul_map, terms, sum_flatMap]
  congr 1
  apply List.map_congr_left
  rintro ⟨order, odd⟩ _
  rw [← signed_mul, product_complete_chains, signed_sum, List.map_map]
  rfl

theorem schur_signed_chain_expansion {R : Type u} [Ring R] (x : Fin n → R)
    (p mu : Partition n) (inverse : R)
    (unit : inverse * partitionAlternant x (SchurPieri.empty n) = 1) :
    SchurPieri.schur x inverse p * SchurPieri.schur x inverse mu =
      sum ((terms p mu).map fun t => signed t.odd (SchurPieri.schur x inverse (endpoint p t.path))) := by
  rw [JacobiTrudi.jacobi_trudi_schur x mu inverse unit, SchurPieri.schur, mul_assoc,
    signed_chain_expansion, ← sum_mul_map]
  congr 1
  apply List.map_congr_left
  intro t _
  exact (signed_mul t.odd _ _).symm

end GeneralLR
