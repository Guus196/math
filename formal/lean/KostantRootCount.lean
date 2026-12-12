import KostantCounting
import TypeAChambers

namespace EhrhartCells.TypeA.Kostant

def rootAt (i j : Fin n) : Option (Root n) :=
  if h : i.val < j.val then some ⟨i, j, h⟩ else none

def rootsWithSource (i : Fin n) : List (Root n) :=
  (List.finRange n).filterMap (rootAt i)

def allRoots (n : Nat) : List (Root n) :=
  (List.finRange n).flatMap rootsWithSource

private theorem rootAt_endpoints {i j : Fin n} {a : Root n} (h : rootAt i j = some a) :
    a.source = i ∧ a.sink = j := by
  unfold rootAt at h
  split at h
  · have eq := Option.some.inj h
    rw [← eq]
    exact ⟨rfl, rfl⟩
  · contradiction

theorem mem_rootsWithSource (i : Fin n) (a : Root n) :
    a ∈ rootsWithSource i ↔ a.source = i := by
  constructor
  · intro h
    obtain ⟨j, _, eq⟩ := List.mem_filterMap.mp h
    exact (rootAt_endpoints eq).1
  · intro eq
    subst i
    apply List.mem_filterMap.mpr
    exact ⟨a.sink, mem_vertices _, dif_pos a.increasing⟩

theorem allRoots_complete (a : Root n) : a ∈ allRoots n :=
  List.mem_flatMap.mpr ⟨a.source, mem_vertices _, (mem_rootsWithSource _ _).mpr rfl⟩

theorem allRoots_nodup (n : Nat) : (allRoots n).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_filterMap.mpr
    apply (vertices_nodup n).imp
    intro j k ne a ha b hb eq
    have ht := (rootAt_endpoints (Option.mem_def.mp ha)).2
    have hu := (rootAt_endpoints (Option.mem_def.mp hb)).2
    rw [eq, hu] at ht
    exact ne ht.symm
  · apply (vertices_nodup n).imp
    intro i j ne a ha b hb eq
    have hs := (mem_rootsWithSource _ _).mp ha
    have ht := (mem_rootsWithSource _ _).mp hb
    rw [eq, ht] at hs
    exact ne hs.symm

abbrev Matrix (n : Nat) := Fin n → Fin n → Nat

def unitFlow (a : Root n) (q : Nat) : Matrix n :=
  fun i j => if i = a.source ∧ j = a.sink then q else 0

def matrixOf : List (Root n) → List Nat → Matrix n
  | a :: as, q :: qs => fun i j => unitFlow a q i j + matrixOf as qs i j
  | _, _ => fun _ _ => 0

private theorem unitFlow_at_other (a b : Root n) (q : Nat) (ne : b ≠ a) :
    unitFlow a q b.source b.sink = 0 := by
  apply if_neg
  exact fun h => ne (Root.eq_of_endpoints h.1 h.2)

private theorem matrixOf_absent (roots : List (Root n)) (qs : List Nat)
    (a : Root n) (absent : a ∉ roots) : matrixOf roots qs a.source a.sink = 0 := by
  induction roots generalizing qs with
  | nil => rfl
  | cons b bs ih =>
    cases qs with
    | nil => rfl
    | cons q qs =>
      have ne : a ≠ b := fun eq => absent (List.mem_cons.mpr (Or.inl eq))
      have tail : a ∉ bs := fun h => absent (List.mem_cons_of_mem _ h)
      simp [matrixOf, unitFlow_at_other b a q ne, ih qs tail]

private theorem matrixOf_lower (roots : List (Root n)) (qs : List Nat)
    (i j : Fin n) (lower : j.val ≤ i.val) : matrixOf roots qs i j = 0 := by
  induction roots generalizing qs with
  | nil => rfl
  | cons a as ih =>
    cases qs with
    | nil => rfl
    | cons q qs =>
      have ne : ¬ (i = a.source ∧ j = a.sink) := by
        rintro ⟨rfl, rfl⟩
        have h := a.increasing
        omega
      simp [matrixOf, unitFlow, ne, ih qs]

def readMatrix (roots : List (Root n)) (f : Matrix n) : List Nat :=
  roots.map (fun a => f a.source a.sink)

private theorem readMatrix_matrixOf (roots : List (Root n)) (qs : List Nat)
    (nd : roots.Nodup) (len : qs.length = roots.length) :
    readMatrix roots (matrixOf roots qs) = qs := by
  induction roots generalizing qs with
  | nil => exact (List.eq_nil_of_length_eq_zero len).symm
  | cons a as ih =>
    cases qs with
    | nil => simp at len
    | cons q qs =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
      have eq := ih qs tail (by simpa using len)
      change (unitFlow a q a.source a.sink + matrixOf as qs a.source a.sink) ::
          ((as.map fun b => unitFlow a q b.source b.sink + matrixOf as qs b.source b.sink)) = q :: qs
      rw [matrixOf_absent as qs a fresh]
      simp only [unitFlow, true_and, if_true, Nat.add_zero, List.cons.injEq, true_and]
      apply Eq.trans _ eq
      apply List.map_congr_left
      intro b hb
      have h := unitFlow_at_other a b q (fun h => fresh (h ▸ hb))
      unfold unitFlow at h
      rw [h, Nat.zero_add]

private theorem matrixOf_readMatrix_at (roots : List (Root n)) (f : Matrix n) (a : Root n)
    (nd : roots.Nodup) (mem : a ∈ roots) :
    matrixOf roots (readMatrix roots f) a.source a.sink = f a.source a.sink := by
  induction roots with
  | nil => simp at mem
  | cons b bs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    change unitFlow b (f b.source b.sink) a.source a.sink +
      matrixOf bs (readMatrix bs f) a.source a.sink = _
    rcases List.mem_cons.mp mem with rfl | inTail
    · rw [matrixOf_absent bs _ _ fresh]
      simp [unitFlow]
    · rw [unitFlow_at_other b a _ (fun h => fresh (h ▸ inTail)), ih tail inTail, Nat.zero_add]

private theorem matrixOf_read_all (f : Matrix n) (lower : ∀ i j, j.val ≤ i.val → f i j = 0) :
    matrixOf (allRoots n) (readMatrix (allRoots n) f) = f := by
  funext i j
  by_cases h : i.val < j.val
  · let a : Root n := ⟨i, j, h⟩
    exact matrixOf_readMatrix_at _ f a (allRoots_nodup n) (allRoots_complete a)
  · have le : j.val ≤ i.val := by omega
    rw [matrixOf_lower _ _ i j le, lower i j le]

private theorem sum_const_zero (xs : List α) : (xs.map (fun _ => (0 : Int))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem flowBalance_zero (i : Fin n) :
    flowBalance (fun _ _ => 0) i = 0 := by
  simp [flowBalance, sum_const_zero]

private theorem flowBalance_add (f g : Matrix n) (i : Fin n) :
    flowBalance (fun j k => f j k + g j k) i = flowBalance f i + flowBalance g i := by
  simp only [flowBalance, Int.natCast_add, Int.add_mul, sum_map_add]

private theorem flowBalance_unit (a : Root n) (q : Nat) (i : Fin n) :
    flowBalance (unitFlow a q) i = (q : Int) * a.vector i := by
  let z := (q : Int) * incidenceColumn (a.source, a.sink) i
  have inner (j : Fin n) :
      ((List.finRange n).map (fun k => (unitFlow a q j k : Int) * incidenceColumn (j, k) i)).sum =
        if j = a.source then z else 0 := by
    by_cases hj : j = a.source
    · subst j
      rw [if_pos rfl]
      have eq : (fun k : Fin n => (unitFlow a q a.source k : Int) *
          incidenceColumn (a.source, k) i) = (fun k => if k = a.sink then z else 0) := by
        funext k
        by_cases hk : k = a.sink
        · subst k
          simp [unitFlow, z]
        · simp [unitFlow, hk]
      rw [eq, sum_map_indicator _ _ _ (vertices_nodup n), if_pos (mem_vertices _)]
    · simp [unitFlow, hj, sum_const_zero]
  unfold flowBalance
  rw [List.map_congr_left (fun j _ => inner j),
    sum_map_indicator _ _ _ (vertices_nodup n), if_pos (mem_vertices _)]
  rfl

theorem matrixOf_balance (roots : List (Root n)) (qs : List Nat) (i : Fin n) :
    flowBalance (matrixOf roots qs) i = allocationBalance roots qs i := by
  induction roots generalizing qs with
  | nil => exact flowBalance_zero i
  | cons a as ih =>
    cases qs with
    | nil => exact flowBalance_zero i
    | cons q qs =>
      simp only [matrixOf, allocationBalance, flowBalance_add, flowBalance_unit, ih, add, multiples]

def allocationToRootDecomposition (v : Lattice n) (p : Allocation (allRoots n) v) :
    RootDecomposition v :=
  ⟨matrixOf (allRoots n) p.val, matrixOf_lower _ _, fun i =>
    (matrixOf_balance _ _ i).trans (congrFun p.property.2 i)⟩

theorem allocationToRootDecomposition_injective (v : Lattice n) :
    ∀ ⦃p q⦄, allocationToRootDecomposition v p = allocationToRootDecomposition v q → p = q := by
  intro p q eq
  apply Subtype.ext
  have h := congrArg (fun r : RootDecomposition v => readMatrix (allRoots n) r.val) eq
  change readMatrix (allRoots n) (matrixOf (allRoots n) p.val) =
    readMatrix (allRoots n) (matrixOf (allRoots n) q.val) at h
  rwa [readMatrix_matrixOf _ _ (allRoots_nodup n) p.property.1,
    readMatrix_matrixOf _ _ (allRoots_nodup n) q.property.1] at h

theorem allocationToRootDecomposition_surjective (v : Lattice n) :
    ∀ f : RootDecomposition v, ∃ p, allocationToRootDecomposition v p = f := by
  intro f
  let qs := readMatrix (allRoots n) f.val
  have matrix : matrixOf (allRoots n) qs = f.val := matrixOf_read_all _ f.property.1
  have bal : allocationBalance (allRoots n) qs = v := by
    funext i
    rw [← matrixOf_balance, matrix]
    exact f.property.2 i
  refine ⟨⟨qs, by simp [qs, readMatrix], bal⟩, ?_⟩
  exact Subtype.ext matrix

theorem allocations_hasCount (roots : List (Root n)) (v : Lattice n) :
    HiveEhrhart.HasCount (Allocation roots v) (allocations roots v).length := by
  let proof (qs : List Nat) (h : qs ∈ allocations roots v) := (mem_allocations roots v qs).mp h
  let points := (allocations roots v).attachWith (fun qs =>
    qs.length = roots.length ∧ allocationBalance roots qs = v) proof
  refine ⟨points, ?_, ?_, List.length_attachWith⟩
  · have eq : points.map Subtype.val = allocations roots v :=
      List.attachWith_map_subtype_val proof
    have nd := allocations_nodup roots v
    rw [← eq] at nd
    exact (List.pairwise_map.mp nd).imp (fun ne e => ne (congrArg Subtype.val e))
  · intro x
    exact (List.mem_attachWith proof x).mpr ((mem_allocations roots v x.val).mpr x.property)

def kostant (n : Nat) (v : Lattice n) : Nat := (allocations (allRoots n) v).length

theorem kostant_counts (n : Nat) (v : Lattice n) :
    HiveEhrhart.HasCount (RootDecomposition v) (kostant n v) :=
  HiveEhrhart.count_of_bijection (allocationToRootDecomposition v)
    (allocationToRootDecomposition_injective v)
    (allocationToRootDecomposition_surjective v) (allocations_hasCount _ _)

theorem coefficient_allRoots (n : Nat) (v : Lattice n) :
    coefficient (allRoots n) v = (kostant n v : Int) := coefficient_eq_length _ _

theorem kostant_zero_of_nonzero_sum (n : Nat) (v : Lattice n)
    (outside : ((List.finRange n).map v).sum ≠ 0) : kostant n v = 0 := by
  have hs : weightedSum (fun _ => 1) v ≠ 0 := by
    unfold weightedSum
    simpa only [Int.one_mul] using outside
  have eq := coefficient_supported_on_form (fun _ => 1) (allRoots n) (by
    intro a _
    rw [weightedSum_root]
    rfl) v hs
  rw [coefficient_allRoots] at eq
  omega

end EhrhartCells.TypeA.Kostant
