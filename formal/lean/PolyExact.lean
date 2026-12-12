import PolyPulling

/-!
# The signed LR stretch is a rational polynomial at every natural scale

Summing the pointwise identity `chains_identity` over the lattice points of each
hive fiber writes the fiber count as the count of the closed apex ray plus a
signed integer combination of library simplicial cell counts. Every cell has a
closed coordinate, so after clearing factorials the combination is shift
congruent (`PolyShift`). The tail law `signed_lr_eventual` then holds at every
natural scale, including scale zero.

The only hypothesis is that the hive fiber at scale one is nonempty. It holds
when `signedMultiplicity b` is positive. It cannot be dropped:
`IntegrationFixtures.infeasible_no_exact` in the library is a boundary with
multiplicity zero whose stretch is not a rational polynomial.
-/

namespace EhrhartCells.Poly

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR EhrhartCells.Simplicial PolynomialGrowth

/-! ## Counting with indicators -/

open Classical in
theorem filter_length_hits {α : Type} (Q : α → Prop) : ∀ P : List α,
    ((P.filter (fun y => decide (Q y))).length : Int) = (P.map (fun y => hit (Q y))).sum
  | [] => rfl
  | y :: P => by
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← filter_length_hits Q P]
    by_cases hq : Q y
    · rw [if_pos (decide_eq_true hq), hit_pos hq, List.length_cons]
      omega
    · rw [if_neg (by simpa using hq), hit_neg hq]
      omega

open Classical in
theorem count_hits {α : Type} {Q : α → Prop} {P : List α} (nodup : P.Nodup)
    (complete : ∀ x, x ∈ P) {m : Nat} (count : HasCount {x // Q x} m) :
    (m : Int) = (P.map (fun y => hit (Q y))).sum := by
  have listed : HasCount {x // Q x} (P.filter (fun y => decide (Q y))).length :=
    count_of_list (nodup.filter _) (fun x => by simp [List.mem_filter, complete x])
  rw [count_unique count listed]
  exact filter_length_hits Q P

def prodInt : List Int → Int
  | [] => 1
  | a :: l => a * prodInt l

theorem prodInt_pos : ∀ {l : List Int}, (∀ a ∈ l, 0 < a) → 0 < prodInt l
  | [], _ => by
    show (0 : Int) < 1
    omega
  | a :: _, pos => Int.mul_pos (pos a List.mem_cons_self)
      (prodInt_pos fun b mem => pos b (List.mem_cons_of_mem _ mem))

theorem dvd_prodInt : ∀ {l : List Int} {a : Int}, a ∈ l → a ∣ prodInt l
  | [], _, mem => nomatch mem
  | b :: l, a, mem => by
    rcases List.mem_cons.mp mem with same | tail
    · rw [same]
      exact Int.dvd_mul_right b _
    · exact Int.dvd_trans (dvd_prodInt tail) (Int.dvd_mul_left b _)

section Counting

variable {n : Nat} {h : Height}

/-- The closed ray through the apex. It contains the origin. -/
noncomputable def topRay {I : List Segment} (occ : Occupied n h I) :
    HiveSimplex n h 0 (commonScale n h) :=
  Poly.single (apex occ) (commonScale_pos n h)

noncomputable def topCount {I : List Segment} (occ : Occupied n h I) (t : Nat) : Nat :=
  ((topRay occ).cone (fun _ => false) ⟨0, rfl⟩).cellCount (commonScale n h) t

theorem topCount_hasCount {I : List Segment} (occ : Occupied n h I) (t : Nat) :
    HasCount {y : Fiber n h t // (topRay occ).Contains (fun _ => false) t y.val}
      (topCount occ t) :=
  ((topRay occ).lattice_bijection (strict := fun _ => false) (closed := ⟨0, rfl⟩) t).count
    (((topRay occ).cone (fun _ => false) ⟨0, rfl⟩).count_cell (commonScale_pos n h) t)

theorem topCount_shift {I : List Segment} (occ : Occupied n h I) :
    ShiftCongruent (commonScale n h)
      (fun t => TypeA.Kostant.factorial 0 * (topCount occ t : Int)) :=
  cell_shift_congruent ((topRay occ).cone (fun _ => false) ⟨0, rfl⟩) (commonScale_pos n h)

/-- Library cell count of a chain whose apex coordinate is closed. -/
noncomputable def Chain.count {I : List Segment} (c : Chain n h I) (t : Nat) : Nat :=
  if closed : c.strict 0 = false then
    (c.simplex.cone c.strict ⟨0, closed⟩).cellCount (commonScale n h) t
  else 0

theorem Chain.count_eq {I : List Segment} (c : Chain n h I) (closed : c.strict 0 = false)
    (t : Nat) : c.count t = (c.simplex.cone c.strict ⟨0, closed⟩).cellCount (commonScale n h) t := by
  unfold Chain.count
  rw [dif_pos closed]

theorem Chain.count_hasCount {I : List Segment} (c : Chain n h I) (closed : c.strict 0 = false)
    (t : Nat) : HasCount {y : Fiber n h t // c.simplex.Contains c.strict t y.val} (c.count t) := by
  rw [c.count_eq closed t]
  exact (c.simplex.lattice_bijection (strict := c.strict) (closed := ⟨0, closed⟩) t).count
    ((c.simplex.cone c.strict ⟨0, closed⟩).count_cell (commonScale_pos n h) t)

theorem Chain.count_shift {I : List Segment} (c : Chain n h I) (closed : c.strict 0 = false) :
    ShiftCongruent (commonScale n h)
      (fun t => TypeA.Kostant.factorial c.k * (c.count t : Int)) := by
  have base := cell_shift_congruent (c.simplex.cone c.strict ⟨0, closed⟩) (commonScale_pos n h)
  have same : (fun t => TypeA.Kostant.factorial c.k * (c.count t : Int)) =
      (fun t => TypeA.Kostant.factorial c.k *
        ((c.simplex.cone c.strict ⟨0, closed⟩).cellCount (commonScale n h) t : Int)) :=
    funext fun t => by rw [c.count_eq closed t]
  rw [same]
  exact base

/-- Every lattice point of every fiber, including the origin at scale zero, is
    counted once by the closed apex ray and the signed chains. -/
theorem point_identity {occ : Occupied n h []} {rest : List (Int × Chain n h [])}
    (top : chains n h (notIn n []) [] = (1, Chain.single occ) :: rest) {t : Nat}
    (y : Fiber n h t) :
    hit ((topRay occ).Contains (fun _ => false) t y.val) + signedHits rest t y.val = 1 := by
  by_cases tpos : 0 < t
  · have inside : 0 < (t : Int) ∧ InCone n h t y.val ∧ Face n [] y.val :=
      ⟨by omega, fiber_inCone y, face_nil n y.val⟩
    have total := chains_identity (n := n) (h := h) (notIn n []) [] (Nat.le_refl _) t y.val
    rw [top, signedHits_cons, hit_pos inside] at total
    have same : hit ((topRay occ).Contains (fun _ => false) t y.val) =
        hit ((Chain.single occ).simplex.Contains (Chain.single occ).strict t y.val) := by
      apply hit_congr
      rw [Chain.single_contains_iff]
      show (Poly.single (apex occ) (commonScale_pos n h)).Contains (fun _ => false) t y.val ↔ _
      rw [Poly.single_contains_iff]
      simp only [Bool.false_eq_true, if_false]
      exact ⟨fun ⟨ray, _⟩ => ⟨ray, by omega⟩, fun ⟨ray, _⟩ => ⟨ray, by omega⟩⟩
    rw [same]
    omega
  · have zero : t = 0 := by omega
    subst zero
    have val := zero_scale_unique y
    have none : signedHits rest ((0 : Nat) : Int) y.val = 0 :=
      signedHits_outside rest (fun inside => by have := inside.1; omega)
    have closedTop : (topRay occ).Contains (fun _ => false) ((0 : Nat) : Int) y.val := by
      show (Poly.single (apex occ) (commonScale_pos n h)).Contains (fun _ => false) _ _
      rw [Poly.single_contains_iff, val]
      refine ⟨fun p => ?_, ?_⟩
      · show (commonScale n h : Int) * 0 = ((0 : Nat) : Int) * (apex occ).val p
        omega
      · simp only [Bool.false_eq_true, if_false]
        all_goals omega
    rw [none, hit_pos closedTop]
    omega

/-- Counting the pointwise identity over a fiber. -/
theorem count_identity {occ : Occupied n h []} {rest : List (Int × Chain n h [])}
    (top : chains n h (notIn n []) [] = (1, Chain.single occ) :: rest)
    (closed : ∀ c ∈ rest, c.2.strict 0 = false) {t size : Nat}
    (count : HasCount (Fiber n h t) size) :
    (size : Int) =
      (topCount occ t : Int) + (rest.map (fun c => c.1 * (c.2.count t : Int))).sum := by
  obtain ⟨points, nodup, complete, len⟩ := count
  have total : (points.map (fun y : Fiber n h t =>
      hit ((topRay occ).Contains (fun _ => false) t y.val) + signedHits rest t y.val)).sum =
      (points.length : Int) := by
    rw [sum_map_congr _ (fun y => point_identity top y), sum_map_one]
  rw [sum_map_add, ← count_hits nodup complete (topCount_hasCount occ t)] at total
  have swap : (points.map (fun y : Fiber n h t => signedHits rest t y.val)).sum =
      (rest.map (fun c => c.1 * (c.2.count t : Int))).sum := by
    unfold signedHits
    rw [sum_comm]
    apply sum_map_congr_mem
    intro c mem
    rw [sum_map_mul, ← count_hits nodup complete (c.2.count_hasCount (closed c mem) t)]
  rw [swap, len] at total
  omega

theorem stretch_one (b : PartitionBoundary n) : signedStretch b 1 = signedMultiplicity b := by
  have oneScale : b.scale 1 = b := by
    cases b
    congr 1 <;> (cases ‹HiveFlowTransport.Partition n›; simp [PartitionBoundary.scale, HiveFlowTransport.Partition.scale])
  exact congrArg signedMultiplicity oneScale

/-- A positive signed multiplicity gives a hive at scale one, so the whole cone is
    an occupied face. -/
theorem occupied_of_multiplicity {b : PartitionBoundary n} (rim : HasPartitionBoundary h b)
    (positive : 0 < signedMultiplicity b) : Occupied n h [] := by
  have count : HasCount (Fiber n h 1) (signedStretch b 1) :=
    (littlewood_richardson_hives rim).hiveCount 1
  rw [stretch_one] at count
  obtain ⟨points, _, _, len⟩ := count
  cases points with
  | nil =>
    simp only [List.length_nil] at len
    omega
  | cons y _ => exact ⟨1, Nat.one_pos, y.val, fiber_inCone y, face_nil n y.val⟩

/-- A hive at some positive scale also makes the whole cone an occupied face. -/
theorem occupied_of_scale {b : PartitionBoundary n} (rim : HasPartitionBoundary h b) {t : Nat}
    (tpos : 0 < t) (positive : 0 < signedStretch b t) : Occupied n h [] := by
  have count : HasCount (Fiber n h t) (signedStretch b t) :=
    (littlewood_richardson_hives rim).hiveCount t
  obtain ⟨points, _, _, len⟩ := count
  cases points with
  | nil =>
    simp only [List.length_nil] at len
    omega
  | cons y _ => exact ⟨t, tpos, y.val, fiber_inCone y, face_nil n y.val⟩

/-- Exactness at every natural scale for any rim whose cone is occupied. -/
theorem signed_lr_law_of_occupied {b : PartitionBoundary n} (rim : HasPartitionBoundary h b)
    (occ : Occupied n h []) : RationalPolynomialLaw (signedStretch b) := by
  obtain ⟨rest, top, closed⟩ := chains_head (n := n) (h := h) (notIn n []) occ
  let F : Int := prodInt (rest.map (fun c => TypeA.Kostant.factorial c.2.k))
  have Fpos : 0 < F := prodInt_pos fun a mem => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp mem
    exact TypeA.Kostant.factorial_positive _
  have law (t : Nat) : F * (signedStretch b t : Int) =
      F * (topCount occ t : Int) + (rest.map (fun c => c.1 * (F * (c.2.count t : Int)))).sum := by
    rw [count_identity top closed ((littlewood_richardson_hives rim).hiveCount t), Int.mul_add,
      ← sum_map_mul]
    congr 1
    apply sum_map_congr
    intro c
    exact Int.mul_left_comm _ _ _
  have topPart : ShiftCongruent (commonScale n h) (fun t => F * (topCount occ t : Int)) :=
    (topCount_shift occ).of_dvd (by
      rw [show TypeA.Kostant.factorial 0 = 1 from rfl]
      exact Int.one_dvd F)
  have tailPart : ShiftCongruent (commonScale n h)
      (fun t => (rest.map (fun c => c.1 * (F * (c.2.count t : Int)))).sum) :=
    ShiftCongruent.list_sum rest (fun c t => c.1 * (F * (c.2.count t : Int))) fun c mem =>
      ((c.2.count_shift (closed c mem)).of_dvd
        (dvd_prodInt (List.mem_map.mpr ⟨c, mem, rfl⟩))).smul c.1
  have congruent : ShiftCongruent (commonScale n h) (fun t => F * (signedStretch b t : Int)) := by
    rw [show (fun t => F * (signedStretch b t : Int)) = (fun t => F * (topCount occ t : Int) +
      (rest.map (fun c => c.1 * (F * (c.2.count t : Int)))).sum) from funext law]
    exact topPart.add tailPart
  exact exact_of_shift_congruent (commonScale_pos n h) Fpos congruent (signed_lr_eventual b)

end Counting

/-- Main theorem. For every rank and every partition boundary with positive signed
    multiplicity, a positive common denominator and one integer coefficient list
    represent the signed stretch at every natural scale. -/
theorem signed_lr_rational_polynomial_law {n : Nat} (b : PartitionBoundary n)
    (positive : 0 < signedMultiplicity b) : RationalPolynomialLaw (signedStretch b) :=
  signed_lr_law_of_occupied (HiveLRArrays.boundaryHeight_rim b)
    (occupied_of_multiplicity (HiveLRArrays.boundaryHeight_rim b) positive)

/-- Normalized form: the polynomial `evaluate coefficients t / D` takes the value
    one at scale zero, so its constant term is one. -/
theorem signed_lr_polynomial_all_scales {n : Nat} (b : PartitionBoundary n)
    (positive : 0 < signedMultiplicity b) :
    ∃ D : Int, 0 < D ∧ ∃ coefficients : List Int,
      (∀ t : Nat, evaluate coefficients t = D * (signedStretch b t : Int)) ∧
        evaluate coefficients 0 = D := by
  obtain ⟨D, Dpos, coefficients, law⟩ := signed_lr_rational_polynomial_law b positive
  refine ⟨D, Dpos, coefficients, law, ?_⟩
  have zero := law 0
  rw [signed_lr_stretch_zero (HiveLRArrays.boundaryHeight_rim b)] at zero
  have c0 : ((0 : Nat) : Int) = 0 := rfl
  have c1 : ((1 : Nat) : Int) = 1 := rfl
  rw [c0, c1, Int.mul_one] at zero
  exact zero

/-- Exactness from a hive at any positive scale. -/
theorem signed_lr_law_of_scale {n : Nat} (b : PartitionBoundary n) {t : Nat} (tpos : 0 < t)
    (positive : 0 < signedStretch b t) : RationalPolynomialLaw (signedStretch b) :=
  signed_lr_law_of_occupied (HiveLRArrays.boundaryHeight_rim b)
    (occupied_of_scale (HiveLRArrays.boundaryHeight_rim b) tpos positive)

/-- Characterization for every rank and boundary: the signed stretch agrees with
    one rational polynomial at every natural scale exactly when some positive
    dilate has a hive. Otherwise the stretch is one at scale zero and zero at
    every positive scale, which no polynomial does. -/
theorem signed_lr_law_iff {n : Nat} (b : PartitionBoundary n) :
    RationalPolynomialLaw (signedStretch b) ↔ ∃ t : Nat, 0 < t ∧ 0 < signedStretch b t := by
  constructor
  · intro law
    refine Classical.byContradiction fun none => ?_
    obtain ⟨D, Dpos, cs, values⟩ := law
    have vanish (t : Nat) (ht : 1 ≤ t) : signedStretch b t = 0 :=
      Classical.byContradiction fun ne => none ⟨t, by omega, by omega⟩
    have tail (t : Nat) (ht : 1 ≤ t) :
        1 * PolynomialGrowth.evaluate cs t = D * PolynomialGrowth.evaluate [] t := by
      rw [values t, vanish t ht]
      simp [PolynomialGrowth.evaluate]
    have atZero := PolynomialGrowth.cross_mul_eq_of_eventual tail 0
    have countZero := values 0
    simp only [Int.natCast_zero, signed_lr_stretch_zero (HiveLRArrays.boundaryHeight_rim b),
      Int.natCast_one, Int.mul_one] at countZero
    simp only [Int.one_mul, PolynomialGrowth.evaluate, Int.mul_zero] at atZero
    omega
  · rintro ⟨t, tpos, positive⟩
    exact signed_lr_law_of_scale b tpos positive

end EhrhartCells.Poly

#print axioms EhrhartCells.Poly.signed_lr_law_iff
#print axioms EhrhartCells.Poly.point_identity
#print axioms EhrhartCells.Poly.count_identity
#print axioms EhrhartCells.Poly.signed_lr_law_of_occupied
#print axioms EhrhartCells.Poly.signed_lr_rational_polynomial_law
#print axioms EhrhartCells.Poly.signed_lr_polynomial_all_scales
