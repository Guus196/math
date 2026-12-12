import KostantAffine
import KostantGraph

namespace EhrhartCells.TypeA.Kostant

structure ForestFraction (n : Nat) where
  sign : Int
  shift : Lattice n
  blocks : List (CutBlock n)
  certified : CutCertificate blocks

def ForestFraction.value (t : ForestFraction n) (v : Lattice n) : Int :=
  t.sign * forestValue t.blocks (sub v t.shift)

def ForestFraction.tests (t : ForestFraction n) : List (WallTest n) :=
  forestTests t.blocks (shiftedCoordinates t.shift)

def ForestFraction.walls (t : ForestFraction n) : List (Hyperplane n) :=
  t.tests.map WallTest.wall

def ForestFraction.denominator (t : ForestFraction n) : Int :=
  forestDenominator t.blocks

def forestFractionSum (terms : List (ForestFraction n)) (v : Lattice n) : Int :=
  (terms.map (fun t => t.value v)).sum

theorem certified_forest_expansion (roots : List (Root n)) :
    ∃ terms : List (ForestFraction n),
      (∀ t ∈ terms, (expand t.blocks).length = roots.length) ∧
      ∀ v, coefficient roots v = forestFractionSum terms v := by
  obtain ⟨terms, ht, eq⟩ := finite_cut_forest_expansion roots
  have convert (terms : List (Fraction n))
      (ht : ∀ t ∈ terms, ForestSupport t.roots ∧ t.roots.length = roots.length) :
      ∃ cs : List (ForestFraction n),
        (∀ t ∈ cs, (expand t.blocks).length = roots.length) ∧
        ∀ v, fractionSum terms v = forestFractionSum cs v := by
    induction terms with
    | nil => exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), fun _ => rfl⟩
    | cons t ts ih =>
      obtain ⟨forest, length⟩ := ht t (by simp)
      obtain ⟨bs, cb, pb, _⟩ := graph_forest_has_cut_certificate t.roots forest
      obtain ⟨cs, clen, ce⟩ := ih (fun q hq => ht q (List.mem_cons_of_mem _ hq))
      let c : ForestFraction n := ⟨t.sign, t.shift, bs, cb⟩
      refine ⟨c :: cs, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | tail
        · exact pb.length_eq.symm.trans length
        · exact clen x tail
      · intro v
        change t.sign * coefficient t.roots (sub v t.shift) + fractionSum ts v =
          t.sign * forestValue bs (sub v t.shift) + forestFractionSum cs v
        rw [coefficient_perm pb, coefficient_forest bs cb, ce]
  obtain ⟨cs, hcs, ecs⟩ := convert terms ht
  exact ⟨cs, hcs, fun v => (eq v).trans (ecs v)⟩

theorem sign_eq_of_mem {walls : List (Hyperplane n)} {w : Hyperplane n} {u v : Lattice n}
    (same : signProfile walls u = signProfile walls v) (hw : w ∈ walls) :
    (w.value u).sign = (w.value v).sign := by
  induction walls with
  | nil => simp at hw
  | cons a as ih =>
    change (a.value u).sign :: signProfile as u = (a.value v).sign :: signProfile as v at same
    have ⟨head, tail⟩ := List.cons.inj same
    rcases List.mem_cons.mp hw with rfl | rest
    · exact head
    · exact ih tail rest

theorem ForestFraction.admissible_congr_sign (t : ForestFraction n) (u v : Lattice n)
    (same : ∀ w ∈ t.walls, (w.value u).sign = (w.value v).sign) :
    forestAdmissible t.blocks (sub u t.shift) ↔ forestAdmissible t.blocks (sub v t.shift) := by
  have tests (w : Lattice n) :
      (∀ a ∈ t.tests, a.holds w) ↔ forestAdmissible t.blocks (sub w t.shift) := by
    unfold ForestFraction.tests
    rw [forestTests_spec, shiftedCoordinates_at]
  rw [← tests u, ← tests v]
  constructor
  · intro h a ha
    exact (a.holds_congr_sign u v (same a.wall (List.mem_map_of_mem ha))).mp (h a ha)
  · intro h a ha
    exact (a.holds_congr_sign u v (same a.wall (List.mem_map_of_mem ha))).mpr (h a ha)

open Classical in
noncomputable def ForestFraction.polynomial (t : ForestFraction n) (anchor : Lattice n) :
    Polynomial n :=
  if forestAdmissible t.blocks (sub anchor t.shift) then
    polyScale t.sign (forestPolynomial t.blocks (shiftedCoordinates t.shift))
  else []

theorem ForestFraction.polynomial_value (t : ForestFraction n) (anchor v : Lattice n)
    (same : ∀ w ∈ t.walls, (w.value anchor).sign = (w.value v).sign) :
    polynomialValue (t.polynomial anchor) v = t.denominator * t.value v := by
  have congr := t.admissible_congr_sign anchor v same
  have clear := cleared_forest_value t.blocks (sub v t.shift)
  by_cases h : forestAdmissible t.blocks (sub anchor t.shift)
  · rw [if_pos (congr.mp h)] at clear
    rw [ForestFraction.polynomial, if_pos h, polyScale_value, forestPolynomial_value,
      shiftedCoordinates_at, ← clear]
    unfold ForestFraction.denominator ForestFraction.value
    ac_rfl
  · rw [if_neg (fun hv => h (congr.mpr hv))] at clear
    rw [ForestFraction.polynomial, if_neg h]
    change 0 = forestDenominator t.blocks * (t.sign * forestValue t.blocks (sub v t.shift))
    rw [Int.mul_left_comm, clear, Int.mul_zero]

def familyWalls : List (ForestFraction n) → List (Hyperplane n)
  | [] => []
  | t :: ts => t.walls ++ familyWalls ts

def familyDenominator : List (ForestFraction n) → Int
  | [] => 1
  | t :: ts => t.denominator * familyDenominator ts

theorem familyDenominator_positive (terms : List (ForestFraction n)) : 0 < familyDenominator terms := by
  induction terms with
  | nil => change (0 : Int) < 1; decide
  | cons t ts ih => exact Int.mul_pos (forestDenominator_positive t.blocks) ih

noncomputable def familyPolynomial : List (ForestFraction n) → Lattice n → Polynomial n
  | [], _ => []
  | t :: ts, anchor =>
    polyScale (familyDenominator ts) (t.polynomial anchor) ++
      polyScale t.denominator (familyPolynomial ts anchor)

theorem familyPolynomial_value (terms : List (ForestFraction n)) (anchor v : Lattice n)
    (same : ∀ w ∈ familyWalls terms, (w.value anchor).sign = (w.value v).sign) :
    polynomialValue (familyPolynomial terms anchor) v =
      familyDenominator terms * forestFractionSum terms v := by
  induction terms with
  | nil =>
    change 0 = (1 : Int) * 0
    decide
  | cons t ts ih =>
    have ht (w) (h : w ∈ t.walls) := same w (List.mem_append.mpr (Or.inl h))
    have hs (w) (h : w ∈ familyWalls ts) := same w (List.mem_append.mpr (Or.inr h))
    rw [familyPolynomial, polyAppend_value, polyScale_value, polyScale_value,
      t.polynomial_value anchor v ht, ih hs]
    change familyDenominator ts * (t.denominator * t.value v) +
      t.denominator * (familyDenominator ts * forestFractionSum ts v) =
      (t.denominator * familyDenominator ts) * (t.value v + forestFractionSum ts v)
    rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (familyDenominator ts)]

open Classical in
noncomputable def polynomialForProfile (terms : List (ForestFraction n)) (profile : List Int) :
    Polynomial n :=
  if existsAnchor : ∃ v, signProfile (familyWalls terms) v = profile then
    familyPolynomial terms (Classical.choose existsAnchor)
  else []

theorem polynomialForProfile_value (terms : List (ForestFraction n)) (v : Lattice n) :
    polynomialValue (polynomialForProfile terms (signProfile (familyWalls terms) v)) v =
      familyDenominator terms * forestFractionSum terms v := by
  have existsAnchor : ∃ u, signProfile (familyWalls terms) u = signProfile (familyWalls terms) v :=
    ⟨v, rfl⟩
  rw [polynomialForProfile, dif_pos existsAnchor]
  apply familyPolynomial_value
  intro w hw
  exact sign_eq_of_mem (Classical.choose_spec existsAnchor) hw

/-- Every list of Type A positive roots, with arbitrary multiplicities,
    has integer polynomials after a common positive denominator on its
    finite arrangement of complete affine sign profiles. -/
theorem root_list_chambers (roots : List (Root n)) :
    ∃ (walls : List (Hyperplane n)) (denominator : Int) (polynomial : List Int → Polynomial n),
      0 < denominator ∧ ∀ v,
        polynomialValue (polynomial (signProfile walls v)) v = denominator * coefficient roots v := by
  obtain ⟨terms, _, eq⟩ := certified_forest_expansion roots
  refine ⟨familyWalls terms, familyDenominator terms, polynomialForProfile terms,
    familyDenominator_positive terms, fun v => ?_⟩
  rw [polynomialForProfile_value, eq]

/-- The K126 chamber contract is satisfied for every rank. -/
theorem kostantChamberData_exists (n : Nat) : Nonempty (KostantChamberData (kostant n)) := by
  obtain ⟨walls, d, p, positive, chamber⟩ := root_list_chambers (allRoots n)
  exact ⟨⟨kostant_counts n, walls, d, positive, p, fun v => by
    rw [chamber, coefficient_allRoots]⟩⟩

noncomputable def kostantChamberData (n : Nat) : KostantChamberData (kostant n) :=
  Classical.choice (kostantChamberData_exists n)

/-- When a caller uses a different counting implementation, its K126
    cardinality witnesses suffice to transport the chamber data. -/
theorem kostantChamberData_of_counts (K : Lattice n → Nat)
    (counts : ∀ v, HiveEhrhart.HasCount (RootDecomposition v) (K v)) :
    Nonempty (KostantChamberData K) := by
  have eq : K = kostant n := funext (fun v => HiveEhrhart.count_unique (counts v) (kostant_counts n v))
  rw [eq]
  exact kostantChamberData_exists n

end EhrhartCells.TypeA.Kostant
