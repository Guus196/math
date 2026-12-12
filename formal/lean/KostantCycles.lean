import KostantOperators

namespace EhrhartCells.TypeA.Kostant

structure Root (n : Nat) where
  source : Fin n
  sink : Fin n
  increasing : source.val < sink.val
  deriving DecidableEq

theorem Root.eq_of_endpoints {a b : Root n} (hs : a.source = b.source)
    (ht : a.sink = b.sink) : a = b := by
  cases a
  cases b
  cases hs
  cases ht
  rfl

def Root.vector (a : Root n) : Lattice n :=
  fun i => (if i = a.source then 1 else 0) - (if i = a.sink then 1 else 0)

theorem Root.vector_at_source (a : Root n) : a.vector a.source = 1 := by
  have ne : a.source ≠ a.sink := fun e => by
    have h := a.increasing
    rw [e] at h
    omega
  simp [Root.vector, ne]

theorem Root.vector_at_sink (a : Root n) : a.vector a.sink = -1 := by
  have ne : a.sink ≠ a.source := fun e => by
    have h := a.increasing
    rw [e] at h
    omega
  simp [Root.vector, ne]

theorem Root.vector_at_other (a : Root n) (i : Fin n) (hs : i ≠ a.source) (ht : i ≠ a.sink) :
    a.vector i = 0 := by simp [Root.vector, hs, ht]

theorem sum_map_add (xs : List α) (f h : α → Int) :
    (xs.map (fun x => f x + h x)).sum = (xs.map f).sum + (xs.map h).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ac_rfl

theorem sum_map_sub (xs : List α) (f h : α → Int) :
    (xs.map (fun x => f x - h x)).sum = (xs.map f).sum - (xs.map h).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_mul (xs : List α) (f : α → Int) (z : Int) :
    (xs.map (fun x => z * f x)).sum = z * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.mul_add]

theorem sum_map_indicator [DecidableEq α] (c : α → Int) (a : α) (xs : List α)
    (nd : xs.Nodup) :
    (xs.map (fun i => if i = a then c i else 0)).sum = if a ∈ xs then c a else 0 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    by_cases h : i = a
    · subst i
      simp [ih tail, fresh]
    · simp [ih tail, h, Ne.symm h]

def weightedSum (c v : Lattice n) : Int :=
  ((List.finRange n).map (fun i => c i * v i)).sum

theorem mem_vertices (i : Fin n) : i ∈ List.finRange n :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

theorem vertices_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [List.getElem_finRange] at eq
  exact (Nat.ne_of_lt lt) (congrArg Fin.val eq)

theorem weightedSum_add (c u v : Lattice n) :
    weightedSum c (add u v) = weightedSum c u + weightedSum c v := by
  unfold weightedSum
  simp only [add, Int.mul_add, sum_map_add]

def linearGrading (c : Lattice n) : Grading n :=
  ⟨weightedSum c, weightedSum_add c⟩

theorem weightedSum_sub (c u v : Lattice n) :
    weightedSum c (sub u v) = weightedSum c u - weightedSum c v :=
  (linearGrading c).sub_height u v

theorem weightedSum_zero (c : Lattice n) : weightedSum c zero = 0 :=
  (linearGrading c).zero_height

theorem weightedSum_root (c : Lattice n) (a : Root n) :
    weightedSum c a.vector = c a.source - c a.sink := by
  unfold weightedSum
  have ind (j : Fin n) : (fun i => c i * (if i = j then 1 else 0)) =
      (fun i => if i = j then c i else 0) := by
    funext i
    by_cases h : i = j <;> simp [h]
  simp only [Root.vector, Int.mul_sub, sum_map_sub, ind,
    sum_map_indicator _ _ _ (vertices_nodup n), mem_vertices, if_true]

def grading (n : Nat) : Grading n where
  height := weightedSum (fun i => (n : Int) - i.val)
  add_height := weightedSum_add _

theorem root_positive (a : Root n) : 0 < (grading n).height a.vector := by
  change 0 < weightedSum _ a.vector
  rw [weightedSum_root]
  have inc := a.increasing
  omega

def delta (v : Lattice n) : Int := if ∀ i, v i = 0 then 1 else 0

open Classical in
theorem delta_eq (v : Lattice n) : delta v = if v = zero then 1 else 0 := by
  have eq : (∀ i, v i = 0) ↔ v = zero := ⟨fun h => funext h, fun h i => congrFun h i⟩
  simp [delta, eq]

theorem delta_below : VanishesBelow (grading n) 0 delta := by
  classical
  intro v hv
  rw [delta_eq, if_neg]
  intro e
  rw [e, (grading n).zero_height] at hv
  omega

/-- Every list position represents a separate geometric factor. -/
def coefficient : List (Root n) → Coeff n
  | [] => delta
  | a :: rest => S (grading n) 0 a.vector (coefficient rest)

theorem coefficient_below (roots : List (Root n)) :
    VanishesBelow (grading n) 0 (coefficient roots) := by
  induction roots with
  | nil => exact delta_below
  | cons a rest ih => exact S_below (Int.le_of_lt (root_positive a)) ih

theorem coefficient_perm {as bs : List (Root n)} (h : as.Perm bs) :
    coefficient as = coefficient bs := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [coefficient, ih]
  | swap a b rest =>
    exact S_comm (root_positive b) (root_positive a) (coefficient_below rest)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

structure OrientedStep (n : Nat) where
  root : Root n
  forward : Bool

def OrientedStep.weight (s : OrientedStep n) : Lattice n :=
  if s.forward then s.root.vector else neg s.root.vector

def OrientedStep.shift (s : OrientedStep n) (p : Lattice n) : Lattice n :=
  if s.forward then p else add p (neg s.root.vector)

def OrientedStep.sign (s : OrientedStep n) : Int := if s.forward then 1 else -1

def walkEnd (p : Lattice n) : List (OrientedStep n) → Lattice n
  | [] => p
  | s :: rest => walkEnd (add p s.weight) rest

def walkDifferences (p : Lattice n) (f : Coeff n) (v : Lattice n) :
    List (OrientedStep n) → Int
  | [] => 0
  | s :: rest =>
    s.sign * T (s.shift p) (D s.root.vector f) v +
      walkDifferences (add p s.weight) f v rest

theorem oriented_difference (s : OrientedStep n) (p : Lattice n) (f : Coeff n) (v : Lattice n) :
    s.sign * T (s.shift p) (D s.root.vector f) v = T p f v - T (add p s.weight) f v := by
  rcases s with ⟨a, forward⟩
  cases forward
  · simp only [OrientedStep.sign, OrientedStep.weight, OrientedStep.shift, Bool.false_eq_true,
      if_false, Int.neg_one_mul]
    have cancel : add (add p (neg a.vector)) a.vector = p := by
      rw [add_assoc, add_comm (neg a.vector), add_neg, add_comm p, zero_add]
    change -(T (add p (neg a.vector)) f v - T (add p (neg a.vector)) (T a.vector f) v) = _
    rw [← T_add, cancel]
    omega
  · simp only [OrientedStep.sign, OrientedStep.weight, OrientedStep.shift, if_true, Int.one_mul]
    rw [T_add]
    rfl

theorem walk_telescopes (steps : List (OrientedStep n)) (p : Lattice n) (f : Coeff n)
    (v : Lattice n) :
    walkDifferences p f v steps = T p f v - T (walkEnd p steps) f v := by
  induction steps generalizing p with
  | nil => simp [walkDifferences, walkEnd]
  | cons s rest ih =>
    simp only [walkDifferences, walkEnd, oriented_difference, ih]
    omega

/-- The exact signed difference relation for any closed walk of roots. -/
theorem closed_walk_relation (steps : List (OrientedStep n)) (p : Lattice n)
    (closed : walkEnd p steps = p) (f : Coeff n) (v : Lattice n) :
    walkDifferences p f v steps = 0 := by rw [walk_telescopes, closed, Int.sub_self]

end EhrhartCells.TypeA.Kostant
