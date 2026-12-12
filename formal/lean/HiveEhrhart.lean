import HiveThree
import HiveTriangle
import Triangle

namespace HiveEhrhart

open HiveLocal HiveRigidity HiveTriangle HiveFlowTransport

/-- A cardinality witness using only the standard library. -/
def HasCount (α : Type) (size : Nat) : Prop :=
  ∃ points : List α, points.Nodup ∧ (∀ x, x ∈ points) ∧ points.length = size

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α]
    {xs ys : List α} (distinct : xs.Nodup) (subset : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    have present : x ∈ ys := subset (by simp)
    have rest : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (subset (List.mem_cons_of_mem _ hy))
    have less := ih tail rest
    have shorter := List.length_erase_of_mem present
    have positive : 0 < ys.length := List.length_pos_of_mem present
    simp only [List.length_cons]
    omega

theorem count_unique {α : Type} {m n : Nat} (first : HasCount α m)
    (second : HasCount α n) : m = n := by
  classical
  obtain ⟨xs, xd, xsAll, rfl⟩ := first
  obtain ⟨ys, yd, ysAll, rfl⟩ := second
  exact Nat.le_antisymm (length_le_of_nodup_subset xd (fun {_} _ => ysAll _))
    (length_le_of_nodup_subset yd (fun {_} _ => xsAll _))

theorem count_of_bijection {α β : Type} {size : Nat} (f : α → β)
    (inj : ∀ ⦃x y⦄, f x = f y → x = y) (onto : ∀ y, ∃ x, f x = y)
    (count : HasCount α size) : HasCount β size := by
  obtain ⟨xs, nodup, all, len⟩ := count
  refine ⟨xs.map f, List.pairwise_map.mpr (nodup.imp (fun ne eq => ne (inj eq))), ?_, by simpa⟩
  intro y
  obtain ⟨x, eq⟩ := onto y
  exact List.mem_map.mpr ⟨x, all x, eq⟩

private theorem onto_of_equal_count {α β : Type} {size : Nat} (f : α → β)
    (inj : ∀ ⦃x y⦄, f x = f y → x = y)
    (domain : HasCount α size) (codomain : HasCount β size) :
    ∀ y, ∃ x, f x = y := by
  classical
  obtain ⟨xs, nodup, _, len⟩ := domain
  obtain ⟨ys, _, all, total⟩ := codomain
  intro y
  apply Classical.byContradiction
  intro missing
  have fresh : y ∉ xs.map f := fun mem => missing (by
    obtain ⟨x, _, eq⟩ := List.mem_map.mp mem
    exact ⟨x, eq⟩)
  have longer : (y :: xs.map f).Nodup :=
    List.nodup_cons.mpr ⟨fresh, List.pairwise_map.mpr (nodup.imp (fun ne eq => ne (inj eq)))⟩
  have impossible := length_le_of_nodup_subset longer (ys := ys) (fun {_} _ => all _)
  simp only [List.length_cons, List.length_map, len, total] at impossible
  omega

def triangleCount (t : Nat) : Nat := (t + 1) * (t + 2) / 2

theorem triple_count (t : Nat) : HasCount (Triple t) (triangleCount t) := by
  let points := KTT.Triangle.enumerate t
  let hs (x : Nat × Nat × Nat) (hx : x ∈ points) : x.1 + x.2.1 + x.2.2 = t :=
    (KTT.Triangle.mem_enumerate t x.1 x.2.1 x.2.2).mp hx
  let listed : List (Triple t) := points.attachWith _ hs
  have distinct : (listed.map Subtype.val).Nodup := by
    change ((points.attachWith _ hs).map Subtype.val).Nodup
    rw [List.attachWith_map_subtype_val]
    exact KTT.Triangle.nodup_enumerate t
  refine ⟨listed, (List.pairwise_map.mp distinct).imp (fun ne eq => ne (congrArg Subtype.val eq)),
    ?_, ?_⟩
  · intro x
    exact (List.mem_attachWith hs x).mpr
      ((KTT.Triangle.mem_enumerate t x.val.1 x.val.2.1 x.val.2.2).mpr x.property)
  · simpa only [listed, List.length_attachWith, triangleCount] using KTT.Triangle.length_enumerate t

private theorem fin_count (n : Nat) : HasCount (Fin n) n := by
  have nodup : (List.finRange n).Nodup := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.finRange_succ, List.nodup_cons]
      refine ⟨?_, List.pairwise_map.mpr (ih.imp (fun ne eq => ne (Fin.succ_inj.mp eq)))⟩
      intro member
      obtain ⟨i, _, eq⟩ := List.mem_map.mp member
      have atVal := congrArg Fin.val eq
      change i.val + 1 = 0 at atVal
      omega
  exact ⟨List.finRange n, nodup, fun i => List.mem_ofFn.mpr ⟨i, rfl⟩, List.length_finRange⟩

theorem trianglePoint_injective {n h} {a b c : Fiber n h 1} {p q : Pt}
    (minor : determinant (difference b.val a.val) (difference c.val a.val) p q ≠ 0)
    {t : Nat} {s r : Triple t} (eq : trianglePoint a b c s = trianglePoint a b c r) : s = r := by
  have coords (v : Triple t) :
      (fun p => (trianglePoint a b c v).val p - (t : Int) * a.val p) =
        combination (difference b.val a.val) (difference c.val a.val) v.val.2.1 v.val.2.2 := by
    have total : (v.val.1 : Int) + v.val.2.1 + v.val.2.2 = 1 * (t : Int) := by
      have := v.property
      omega
    have direct : (fun p => 1 * (trianglePoint a b c v).val p) =
        vertexSum a.val b.val c.val v.val.1 v.val.2.1 v.val.2.2 := by
      simp only [Int.one_mul]
      rfl
    simpa only [Int.one_mul] using (barycentric_recenter_iff total).mp direct
  obtain ⟨second, third⟩ := independent_of_minor minor ((coords s).symm.trans (eq.symm ▸ coords r))
  apply Subtype.ext
  apply Prod.ext
  · have := s.property
    have := r.property
    omega
  · apply Prod.ext <;> omega

theorem vertices_distinct {n h} {a b c : Fiber n h 1} {p q : Pt}
    (minor : determinant (difference b.val a.val) (difference c.val a.val) p q ≠ 0) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  constructor
  · rintro rfl
    exact minor (by simp [determinant, difference])
  constructor
  · rintro rfl
    exact minor (by simp [determinant, difference])
  · rintro rfl
    exact minor (by simp [determinant, Int.mul_comm])

theorem scale_one_count {n h} {a b c : Fiber n h 1} {p q : Pt}
    (three : ∀ x : Fiber n h 1, x = a ∨ x = b ∨ x = c)
    (minor : determinant (difference b.val a.val) (difference c.val a.val) p q ≠ 0) :
    HasCount (Fiber n h 1) 3 := by
  obtain ⟨ab, ac, bc⟩ := vertices_distinct minor
  refine ⟨[a, b, c], ?_, ?_, rfl⟩
  · simp [ab, ac, bc]
  · intro x
    simpa using three x

/-- At a relative interior point each tight rhombus is tight throughout
the fiber. Rational points are tested as integral dilates. -/
def InteriorSlack {n h} (f : Fiber n h 1) : Prop :=
  ∀ e, DomainRhombus (Inside n) e → rh f.val e = 0 →
    ∀ (t : Nat), 0 < t → ∀ y : Fiber n h t, rh y.val e = 0

/-- At scale one this is the lattice set counted by reciprocity. -/
abbrev InteriorLattice (n : Nat) (h : Height) :=
  { f : Fiber n h 1 // InteriorSlack f }

private theorem relint_preserving_reverse {n h} {f : Fiber n h 1}
    (inside : InteriorSlack f) {c : Cycle n} (pres : Preserving f.val c) :
    Preserving f.val c.rev := by
  let half : Fiber n h 2 := ⟨fun p => 2 * f.val p + c.increment p,
    (preserving_iff_half_step c f.property.1).mp pres, by
      intro p rim
      simp only [f.property.2 p rim, scaled, Int.ofNat_one, Int.one_mul,
        c.increment_boundary rim, Int.add_zero]
      rfl⟩
  intro e dom flat
  have atHalf := inside e dom flat 2 (by decide) half
  have linear : rh half.val e = 2 * rh f.val e + rh c.increment e := by
    simp only [half, rh, slack, Int.mul_add, Int.mul_sub]
    omega
  have reversed : rh c.rev.increment e = -rh c.increment e := by
    rw [c.increment_rev]
    simp only [rh, slack]
    omega
  change 0 ≤ rh c.rev.increment e
  omega

private theorem reverse_length {n} (c : Cycle n) : c.rev.length = c.length := by
  induction c using Quotient.inductionOn
  rfl

theorem no_interior_lattice {n h} {boundary : PartitionBoundary n}
    (base : HasPartitionBoundary h boundary) {a b c : Fiber n h 1} {p q : Pt}
    (three : ∀ x : Fiber n h 1, x = a ∨ x = b ∨ x = c)
    (minor : determinant (difference b.val a.val) (difference c.val a.val) p q ≠ 0) :
    ¬ Nonempty (InteriorLattice n h) := by
  rintro ⟨⟨f, inside⟩⟩
  obtain ⟨ab, _, _⟩ := vertices_distinct minor
  have other : ∃ g : Fiber n h 1, f ≠ g := by
    by_cases eq : f = a
    · exact ⟨b, eq.symm ▸ ab⟩
    · exact ⟨a, eq⟩
  obtain ⟨g, ne⟩ := other
  obtain ⟨walk⟩ := fullConnected_all_scales_of_BI HiveAlgorithm3.biConnected base 1 f g
  have anyPres : ∃ d : Cycle n, Preserving f.val d := by
    cases walk with
    | nil => exact False.elim (ne rfl)
    | cons edge _ =>
      obtain ⟨d, step⟩ := edge
      exact ⟨d, secure_preserving ((secure_iff_fiber_neighbor f d).mpr ⟨_, step⟩)⟩
  have minCycle : ∃ d : Cycle n, Preserving f.val d ∧
      ∀ e : Cycle n, Preserving f.val e → d.length ≤ e.length := by
    obtain ⟨d, pd⟩ := anyPres
    suffices h : ∀ k : Nat, ∀ e : Cycle n, e.length = k → Preserving f.val e →
        ∃ d : Cycle n, Preserving f.val d ∧
          ∀ g : Cycle n, Preserving f.val g → d.length ≤ g.length by
      exact h d.length d rfl pd
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro e el pe
      by_cases existsShorter : ∃ g : Cycle n, Preserving f.val g ∧ g.length < k
      · obtain ⟨g, pg, shorter⟩ := existsShorter
        exact ih g.length shorter g rfl pg
      · exact ⟨e, pe, fun g pg => by
          rw [el]
          exact Nat.le_of_not_gt (fun shorter => existsShorter ⟨g, pg, shorter⟩)⟩
  obtain ⟨d, pd, minimum⟩ := minCycle
  have revPres := relint_preserving_reverse inside pd
  have secureOfMin (e : Cycle n) (pres : Preserving f.val e) (len : e.length = d.length) :
      Secure f.val e := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨u, _, pu, _, shorter, _, _, _⟩ := shorten_preserving f.property.1 e pres bad
    have lower := minimum u pu
    omega
  obtain ⟨plus, plusEq⟩ := (secure_iff_fiber_neighbor f d).mp (secureOfMin d pd rfl)
  obtain ⟨minus, minusEq⟩ := (secure_iff_fiber_neighbor f d.rev).mp
    (secureOfMin d.rev revPres (reverse_length d))
  have distinct : d.increment ≠ fun _ => 0 := by
    intro eq
    exact d.increment_ne_double (fun _ => 0) (by simp [eq])
  have plusNe : plus ≠ f := by
    intro eq
    apply distinct
    rw [eq] at plusEq
    exact funext (fun x => by
      have h := congrFun plusEq x
      change f.val x = f.val x + d.increment x at h
      omega)
  have minusNe : minus ≠ f := by
    intro eq
    apply distinct
    rw [eq, d.increment_rev] at minusEq
    exact funext (fun x => by
      have h := congrFun minusEq x
      change f.val x = f.val x + -d.increment x at h
      omega)
  have oppositeNe : plus ≠ minus := by
    intro eq
    apply distinct
    rw [eq] at plusEq
    rw [d.increment_rev] at minusEq
    exact funext (fun x => by
      have hp := congrFun plusEq x
      have hm := congrFun minusEq x
      change minus.val x = f.val x + d.increment x at hp
      change minus.val x = f.val x + -d.increment x at hm
      omega)
  have coord (x : Fiber n h 1) : ∃ k : Int, ∀ v, x.val v = f.val v + k * d.increment v := by
    have cover : x = f ∨ x = plus ∨ x = minus := by
      classical
      apply Classical.byContradiction
      intro missing
      obtain ⟨points, _, all, len⟩ := scale_one_count three minor
      have fresh : x ∉ [f, plus, minus] := by simpa using missing
      have tail : ([f, plus, minus] : List (Fiber n h 1)).Nodup := by
        simp [Ne.symm plusNe, Ne.symm minusNe, oppositeNe]
      have distinct := List.nodup_cons.mpr ⟨fresh, tail⟩
      have impossible := length_le_of_nodup_subset distinct (ys := points) (fun {_} _ => all _)
      simp [len] at impossible
    rcases cover with rfl | rfl | rfl
    · exact ⟨0, fun v => by simp⟩
    · exact ⟨1, fun v => by simpa using congrFun plusEq v⟩
    · rw [d.increment_rev] at minusEq
      exact ⟨-1, fun v => by simpa using congrFun minusEq v⟩
  obtain ⟨i, ai⟩ := coord a
  obtain ⟨j, bj⟩ := coord b
  obtain ⟨k, ck⟩ := coord c
  apply minor
  have edgeB (v : Pt) : difference b.val a.val v = (j - i) * d.increment v := by
    simp only [difference, ai v, bj v, Int.sub_mul]
    omega
  have edgeC (v : Pt) : difference c.val a.val v = (k - i) * d.increment v := by
    simp only [difference, ai v, ck v, Int.sub_mul]
    omega
  simp only [determinant, edgeB, edgeC, Int.sub_eq_zero]
  ac_rfl

/-- Integer coefficients for the numerator of a rational polynomial of
degree at most two, with one positive coefficient denominator. -/
structure Quadratic where
  denominator : Int
  positive : 0 < denominator
  quadratic : Int
  linear : Int
  constant : Int

def Quadratic.numerator (P : Quadratic) (x : Int) : Int :=
  P.quadratic * (x * x) + P.linear * x + P.constant

/-- The only polynomial conditions used outside the reciprocity step. -/
structure PolynomialCounts (n : Nat) (h : Height) (P : Quadratic) : Prop where
  atZero : P.numerator 0 = P.denominator
  atPositive : ∀ t : Nat, 0 < t → ∃ k : Nat,
    HasCount (Fiber n h t) k ∧ P.numerator t = P.denominator * k

/-- In the exact degree-two case K60's collinear law forces the
independence condition. Only positive evaluations are used here. -/
theorem independence_of_quadratic_degree {n h P} {boundary : PartitionBoundary n}
    (base : HasPartitionBoundary h boundary) {a b c : Fiber n h 1}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (three : ∀ x : Fiber n h 1, x = a ∨ x = b ∨ x = c)
    (law : PolynomialCounts n h P) (degreeTwo : P.quadratic ≠ 0) :
    ∃ p q : Pt, determinant (difference b.val a.val) (difference c.val a.val) p q ≠ 0 := by
  apply Classical.byContradiction
  intro noMinor
  have line : HiveThree.Collinear a.val b.val c.val := by
    intro p q
    have zero : determinant (difference b.val a.val) (difference c.val a.val) p q = 0 :=
      Classical.byContradiction (fun nonzero => noMinor ⟨p, q, nonzero⟩)
    exact Int.sub_eq_zero.mp zero
  obtain ⟨_, _, indexed⟩ := HiveThree.positive_scales_collinear_three base ab ac bc three line
  have evaluation (t : Nat) (positive : 0 < t) :
      P.numerator t = P.denominator * (2 * t + 1 : Nat) := by
    obtain ⟨point, _, injective, surjective⟩ := indexed t positive
    have linear := count_of_bijection point (fun {i j} => injective i j) surjective
      (fin_count (2 * t + 1))
    obtain ⟨k, counted, value⟩ := law.atPositive t positive
    rwa [count_unique counted linear] at value
  have one := evaluation 1 (by decide)
  have two := evaluation 2 (by decide)
  have three := evaluation 3 (by decide)
  change P.quadratic * 1 + P.linear * 1 + P.constant = P.denominator * 3 at one
  change P.quadratic * 4 + P.linear * 2 + P.constant = P.denominator * 5 at two
  change P.quadratic * 9 + P.linear * 3 + P.constant = P.denominator * 7 at three
  exact degreeTwo (by omega)

/-- The even-dimensional reciprocity identity is needed only at -1. -/
def ReciprocityAtOne (n : Nat) (h : Height) (P : Quadratic) : Prop :=
  ∃ k : Nat, HasCount (InteriorLattice n h) k ∧ P.numerator (-1) = P.denominator * k

theorem polynomial_at_neg_one {n h P} (reciprocity : ReciprocityAtOne n h P)
    (empty : ¬ Nonempty (InteriorLattice n h)) : P.numerator (-1) = 0 := by
  obtain ⟨k, count, value⟩ := reciprocity
  have zero : HasCount (InteriorLattice n h) 0 :=
    ⟨[], by simp, fun f => False.elim (empty ⟨f⟩), rfl⟩
  simpa only [count_unique count zero, Int.natCast_zero, Int.mul_zero] using value

theorem forced_quadratic (P : Quadratic) (atZero : P.numerator 0 = P.denominator)
    (atOne : P.numerator 1 = 3 * P.denominator) (atNegOne : P.numerator (-1) = 0) :
    (2 * P.quadratic = P.denominator ∧ 2 * P.linear = 3 * P.denominator ∧
      P.constant = P.denominator) ∧
    ∀ x : Int, 2 * P.numerator x = P.denominator * ((x + 1) * (x + 2)) := by
  simp only [Quadratic.numerator, Int.mul_zero, Int.zero_add, Int.mul_one,
    Int.neg_mul, Int.mul_neg, Int.neg_neg] at atZero atOne atNegOne
  have quadratic : 2 * P.quadratic = P.denominator := by omega
  have linear : 2 * P.linear = 3 * P.denominator := by omega
  refine ⟨⟨quadratic, linear, atZero⟩, fun x => ?_⟩
  simp only [Quadratic.numerator, Int.mul_add, Int.add_mul, ← Int.mul_assoc,
    quadratic, linear, atZero, Int.mul_one]
  rw [Int.mul_comm P.denominator 2]
  simp only [Int.mul_assoc]
  rw [Int.mul_comm x 2, Int.mul_left_comm P.denominator 2]
  omega

theorem twice_triangle_count (t : Nat) : 2 * triangleCount t = (t + 1) * (t + 2) := by
  have doubled := KTT.Triangle.length_aux t (t + 1) (by omega)
  have count := KTT.Triangle.length_enumerate t
  change (KTT.Triangle.enumerateAux t (t + 1)).length = triangleCount t at count
  rw [count] at doubled
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_assoc] at doubled ⊢
  omega

theorem lattice_count_of_polynomial {n h P} {a b c : Fiber n h 1} {p q : Pt}
    (three : ∀ x : Fiber n h 1, x = a ∨ x = b ∨ x = c)
    (minor : determinant (difference b.val a.val) (difference c.val a.val) p q ≠ 0)
    (law : PolynomialCounts n h P) (atNegOne : P.numerator (-1) = 0)
    (t : Nat) (positive : 0 < t) : HasCount (Fiber n h t) (triangleCount t) := by
  obtain ⟨k₁, countedOne, valueOne⟩ := law.atPositive 1 (by decide)
  have one : P.numerator 1 = 3 * P.denominator := by
    rw [count_unique countedOne (scale_one_count three minor)] at valueOne
    simpa only [Int.ofNat_one, Int.mul_comm] using valueOne
  have forced := (forced_quadratic P law.atZero one atNegOne).2 (t : Int)
  obtain ⟨k, count, value⟩ := law.atPositive t positive
  have doubled : 2 * (triangleCount t : Int) = ((t : Int) + 1) * ((t : Int) + 2) := by
    exact_mod_cast twice_triangle_count t
  rw [value, ← doubled, Int.mul_left_comm 2 P.denominator] at forced
  have eq := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt P.positive) forced
  have same : k = triangleCount t := by omega
  exact same ▸ count

theorem positive_scales_ehrhart {n h P} {a b c : Fiber n h 1} {p q : Pt}
    (three : ∀ x : Fiber n h 1, x = a ∨ x = b ∨ x = c)
    (minor : determinant (difference b.val a.val) (difference c.val a.val) p q ≠ 0)
    (law : PolynomialCounts n h P) (atNegOne : P.numerator (-1) = 0)
    (t : Nat) (positive : 0 < t) :
    (∀ i j : Triple t, trianglePoint a b c i = trianglePoint a b c j → i = j) ∧
      ∀ y : Fiber n h t, ∃ i : Triple t, trianglePoint a b c i = y := by
  exact ⟨fun _ _ => trianglePoint_injective minor,
    onto_of_equal_count (trianglePoint a b c) (fun {_ _} => trianglePoint_injective minor)
      (triple_count t) (lattice_count_of_polynomial three minor law atNegOne t positive)⟩

theorem positive_scales_of_reciprocity {n h P} {boundary : PartitionBoundary n}
    (base : HasPartitionBoundary h boundary) {a b c : Fiber n h 1} {p q : Pt}
    (three : ∀ x : Fiber n h 1, x = a ∨ x = b ∨ x = c)
    (minor : determinant (difference b.val a.val) (difference c.val a.val) p q ≠ 0)
    (law : PolynomialCounts n h P) (reciprocity : ReciprocityAtOne n h P)
    (t : Nat) (positive : 0 < t) :
    (∀ i j : Triple t, trianglePoint a b c i = trianglePoint a b c j → i = j) ∧
      ∀ y : Fiber n h t, ∃ i : Triple t, trianglePoint a b c i = y :=
  positive_scales_ehrhart three minor law
    (polynomial_at_neg_one reciprocity (no_interior_lattice base three minor)) t positive

theorem positive_scales_of_degree_two {n h P} {boundary : PartitionBoundary n}
    (base : HasPartitionBoundary h boundary) {a b c : Fiber n h 1}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (three : ∀ x : Fiber n h 1, x = a ∨ x = b ∨ x = c)
    (law : PolynomialCounts n h P) (degreeTwo : P.quadratic ≠ 0)
    (reciprocity : ReciprocityAtOne n h P) (t : Nat) (positive : 0 < t) :
    (∀ i j : Triple t, trianglePoint a b c i = trianglePoint a b c j → i = j) ∧
      ∀ y : Fiber n h t, ∃ i : Triple t, trianglePoint a b c i = y := by
  obtain ⟨_, _, minor⟩ := independence_of_quadratic_degree base ab ac bc three law degreeTwo
  exact positive_scales_of_reciprocity base three minor law reciprocity t positive

/-- The original shared-denominator interface is now a conclusion. -/
theorem rational_containment_of_ehrhart {n h P} {a b c : Fiber n h 1} {p q : Pt}
    (three : ∀ x : Fiber n h 1, x = a ∨ x = b ∨ x = c)
    (minor : determinant (difference b.val a.val) (difference c.val a.val) p q ≠ 0)
    (law : PolynomialCounts n h P) (atNegOne : P.numerator (-1) = 0) :
    RationalFiberInTriangle a b c := by
  intro t positive y
  obtain ⟨i, eq⟩ := (positive_scales_ehrhart three minor law atNegOne t positive).2 y
  refine ⟨1, i.val.1, i.val.2.1, i.val.2.2, by decide, by omega, by omega, by omega, ?_, ?_⟩
  · have := i.property
    omega
  · simpa only [Int.one_mul] using (congrArg Subtype.val eq).symm

end HiveEhrhart

#print axioms HiveEhrhart.count_unique
#print axioms HiveEhrhart.count_of_bijection
#print axioms HiveEhrhart.triple_count
#print axioms HiveEhrhart.trianglePoint_injective
#print axioms HiveEhrhart.vertices_distinct
#print axioms HiveEhrhart.scale_one_count
#print axioms HiveEhrhart.no_interior_lattice
#print axioms HiveEhrhart.independence_of_quadratic_degree
#print axioms HiveEhrhart.polynomial_at_neg_one
#print axioms HiveEhrhart.forced_quadratic
#print axioms HiveEhrhart.twice_triangle_count
#print axioms HiveEhrhart.lattice_count_of_polynomial
#print axioms HiveEhrhart.positive_scales_ehrhart
#print axioms HiveEhrhart.positive_scales_of_reciprocity
#print axioms HiveEhrhart.positive_scales_of_degree_two
#print axioms HiveEhrhart.rational_containment_of_ehrhart

