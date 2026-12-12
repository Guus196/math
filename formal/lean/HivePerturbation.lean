import HiveCells

namespace EhrhartCells

open HiveLocal HiveRigidity HiveTriangle HiveEhrhart

def allOpen : Facets := (true, true, true)

def refFacets (r : Row) : Facets :=
  (decide (r.1 < 0), decide (r.2.1 < 0), decide (r.2.2 < 0))

def absBound (r : Row) : Nat := r.1.natAbs + r.2.1.natAbs + r.2.2.natAbs

def nonzeroCoords (r : Row) : Prop := r.1 ≠ 0 ∧ r.2.1 ≠ 0 ∧ r.2.2 ≠ 0

def negRow (r : Row) : Row := (-r.1, -r.2.1, -r.2.2)

private theorem component_bounds {r : Row} {k : Int} (h : (absBound r : Int) < k) :
    (r.1.natAbs : Int) < k ∧ (r.2.1.natAbs : Int) < k ∧ (r.2.2.natAbs : Int) < k := by
  simp only [absBound, Int.natCast_add] at h
  exact ⟨by omega, by omega, by omega⟩

private theorem absBound_neg (r : Row) : absBound (negRow r) = absBound r := by
  simp [absBound, negRow]

private theorem refFacets_neg {r : Row} (nz : nonzeroCoords r) :
    refFacets (negRow r) = opposite (refFacets r) := by
  have one {a : Int} (hn : a ≠ 0) : decide (-a < 0) = !decide (a < 0) := by
    by_cases h : a < 0 <;> simp [h, show (-a < 0) ↔ ¬ a < 0 by omega]
  exact Prod.ext (one nz.1) (Prod.ext (one nz.2.1) (one nz.2.2))

private theorem scalar_step {k x z : Int} (bound : (z.natAbs : Int) < k) (nz : z ≠ 0) :
    (if decide (z < 0) then 0 < x else 0 ≤ x) ↔ 0 < k * x + z := by
  have zle : z ≤ z.natAbs := Int.le_natAbs
  have nzle : -z ≤ z.natAbs := by simpa using (Int.le_natAbs (a := -z))
  by_cases xp : 0 < x
  · have prod : k ≤ k * x := by
      simpa only [Int.mul_one] using
        (Int.mul_le_mul_of_nonneg_left (show 1 ≤ x by omega) (show 0 ≤ k by omega))
    have step : 0 < k * x + z := by omega
    by_cases zp : z < 0 <;> simp [zp, xp, Int.le_of_lt xp, step]
  · by_cases xn : x < 0
    · have prod : k * x ≤ -k := by
        simpa only [Int.mul_neg, Int.mul_one] using
          (Int.mul_le_mul_of_nonneg_left (show x ≤ -1 by omega) (show 0 ≤ k by omega))
      have step : ¬ 0 < k * x + z := by omega
      by_cases zp : z < 0 <;> simp [zp, xp, step, show ¬ 0 ≤ x by omega]
    · have zero : x = 0 := by omega
      by_cases zp : z < 0
      · simp [zp, zero, show ¬ 0 < z by omega]
      · simp [zp, zero, show 0 < z by omega]

namespace HiveTriangleLift

variable {n : Nat} {h : Height} {d : Nat} (T : HiveTriangleLift n h d)

theorem ref_hasClosed {s : Int} {z : Height} (hs : 0 < s) :
    HasClosed (refFacets (T.coordinates s z)) := by
  have total := T.coordinates_total s z
  have pos := Int.mul_pos T.delta_pos hs
  have guard : 0 ≤ (T.coordinates s z).1 ∨ 0 ≤ (T.coordinates s z).2.1 ∨
      0 ≤ (T.coordinates s z).2.2 := by
    simp only [rowTotal] at total
    omega
  simpa [HasClosed, refFacets, Int.not_lt] using guard

/-- Move a lattice point infinitesimally toward the reference point by
    taking `k*x+z` in the cone. The sign of each zero barycentric coordinate
    is exactly the sign at the reference. -/
theorem toward_iff {t s k : Int} {x z : Height}
    (plane : T.InPlane s z) (generic : nonzeroCoords (T.coordinates s z))
    (large : (absBound (T.coordinates s z) : Int) < k) :
    T.InCell (refFacets (T.coordinates s z)) t x ↔
      T.InCell allOpen (k * t + s) (combination x z k 1) := by
  have positive : 0 < k := by omega
  have hp := T.inPlane_combine_iff (s := t) (t := s) (a := k) (b := 1) (x := x)
    (Int.ne_of_gt positive) plane
  rw [Int.one_mul] at hp
  unfold InCell
  apply and_congr hp.symm
  have lin := T.coordinates_linear t s k 1 x z
  rw [Int.one_mul] at lin
  rw [lin]
  have big := component_bounds large
  simp only [signedLower, refFacets, allOpen, combineRows, Int.one_mul, if_true]
  exact and_congr (scalar_step big.1 generic.1)
    (and_congr (scalar_step big.2.1 generic.2.1) (scalar_step big.2.2 generic.2.2))

theorem away_iff {t s k : Int} {x z : Height}
    (plane : T.InPlane s z) (generic : nonzeroCoords (T.coordinates s z))
    (large : (absBound (T.coordinates s z) : Int) < k) :
    T.InCell (opposite (refFacets (T.coordinates s z))) t x ↔
      T.InCell allOpen (k * t - s) (combination x z k (-1)) := by
  let negZ : Height := fun p => -z p
  have reflect_z : combination z z (-1) 0 = negZ := by
    funext p
    simp [combination, negZ]
  have negPlane : T.InPlane (-s) negZ := by
    have move := (T.inPlane_combine_iff (s := s) (t := s) (x := z) (a := -1) (b := 0)
      (by decide : (-1 : Int) ≠ 0) plane).mpr plane
    simpa [reflect_z] using move
  have coords : T.coordinates (-s) negZ = negRow (T.coordinates s z) := by
    simpa [reflect_z, combineRows, negRow] using T.coordinates_linear s s (-1) 0 z z
  have negGeneric : nonzeroCoords (T.coordinates (-s) negZ) := by
    simpa [coords, nonzeroCoords, negRow] using generic
  have negBig : (absBound (T.coordinates (-s) negZ) : Int) < k := by
    rwa [coords, absBound_neg]
  have moved := T.toward_iff (t := t) (x := x) negPlane negGeneric negBig
  rw [coords, refFacets_neg generic] at moved
  have point : combination x negZ k 1 = combination x z k (-1) := by
    funext p
    simp [combination, negZ]
  rw [point] at moved
  rw [Int.sub_eq_add_neg]
  exact moved

theorem generic_after_step {t s k b : Int} {x z : Height}
    (unit : b = 1 ∨ b = -1) (generic : nonzeroCoords (T.coordinates s z))
    (large : (absBound (T.coordinates s z) : Int) < k) :
    nonzeroCoords (T.coordinates (k * t + b * s) (combination x z k b)) := by
  have step (u v : Int) (nz : v ≠ 0) (bound : (v.natAbs : Int) < k) : k * u + b * v ≠ 0 := by
    have vabs : (b * v).natAbs = v.natAbs := by obtain rfl | rfl := unit <;> simp
    have vne : b * v ≠ 0 := by obtain rfl | rfl := unit <;> simp [nz]
    intro eq
    have div : k ∣ b * v := ⟨-u, by rw [Int.mul_neg]; omega⟩
    have kpos : 0 ≤ k := by omega
    have lt : (b * v).natAbs < k.natAbs := by
      rw [vabs]
      have cast : (k.natAbs : Int) = k := Int.natAbs_of_nonneg kpos
      omega
    exact vne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div lt)
  have big := component_bounds large
  rw [T.coordinates_linear]
  exact ⟨step _ _ generic.1 big.1, step _ _ generic.2.1 big.2.1, step _ _ generic.2.2 big.2.2⟩

theorem strict_of_generic {t : Int} {y : Height} (closed : T.InCell allClosed t y)
    (generic : nonzeroCoords (T.coordinates t y)) : T.InCell allOpen t y := by
  refine ⟨closed.1, ?_⟩
  have signs := closed.2
  simp only [signedLower, allOpen, allClosed, if_true, Bool.false_eq_true, if_false] at signs ⊢
  exact ⟨by have := signs.1; have := generic.1; omega,
    by have := signs.2.1; have := generic.2.1; omega,
    by have := signs.2.2; have := generic.2.2; omega⟩

end HiveTriangleLift

/-- The existing relative-interior criterion at scale one, with a cleared
    positive denominator at another scale. -/
def RelativeSlack {n : Nat} {h : Height} {s : Nat} (z : Fiber n h s) : Prop :=
  ∀ e, DomainRhombus (Inside n) e → rh z.val e = 0 →
    ∀ t : Nat, 0 < t → ∀ y : Fiber n h t, rh y.val e = 0

theorem relativeSlack_one {n h} (y : Fiber n h 1) : RelativeSlack y ↔ InteriorSlack y :=
  Iff.rfl

theorem slack_combination (x z : Height) (a b : Int) (e : Segment) :
    rh (combination x z a b) e = a * rh x e + b * rh z e := by
  simp only [rh, slack, combination, Int.mul_sub, Int.mul_add]
  omega

def towardHive {n h t s} (y : Fiber n h t) (z : Fiber n h s) (k : Nat) :
    Fiber n h (k * t + s) := by
  refine ⟨combination y.val z.val (k : Int) 1, ?_, ?_⟩
  · intro e dom
    rw [slack_combination, Int.one_mul]
    exact Int.add_nonneg (Int.mul_nonneg (by omega) (y.property.1 e dom)) (z.property.1 e dom)
  · intro p outside
    simp only [combination, y.property.2 p outside, z.property.2 p outside, scaled,
      Int.natCast_add, Int.natCast_mul, Int.mul_assoc, Int.add_mul, Int.one_mul]

theorem away_feasible_iff {n h s} {y : Fiber n h 1} {z : Fiber n h s} {k : Nat}
    (hs : 0 < s) (refInterior : RelativeSlack z)
    (large : ∀ e, DomainRhombus (Inside n) e → rh z.val e < (k : Int)) :
    Feasible n (combination y.val z.val (k : Int) (-1)) ↔ InteriorSlack y := by
  constructor
  · intro feasible e dom flat
    have direction := feasible e dom
    rw [slack_combination, flat, Int.mul_zero, Int.zero_add, Int.neg_mul, Int.one_mul] at direction
    have refNonneg := z.property.1 e dom
    exact refInterior e dom (by omega)
  · intro inside e dom
    have original := y.property.1 e dom
    rw [slack_combination, Int.neg_mul, Int.one_mul]
    by_cases flat : rh y.val e = 0
    · rw [flat, inside e dom flat s hs z]
      simp
    · have prod : (k : Int) ≤ (k : Int) * rh y.val e := by
        simpa only [Int.mul_one] using
          (Int.mul_le_mul_of_nonneg_left (show 1 ≤ rh y.val e by omega) (show 0 ≤ (k : Int) by omega))
      have step := large e dom
      omega

def awayHive {n h s} (y : Fiber n h 1) (z : Fiber n h s) (k : Nat)
    (hs : s ≤ k) (feasible : Feasible n (combination y.val z.val (k : Int) (-1))) :
    Fiber n h (k - s) := by
  refine ⟨combination y.val z.val (k : Int) (-1), feasible, ?_⟩
  intro p outside
  simp only [combination, y.property.2 p outside, z.property.2 p outside, scaled,
    Int.ofNat_sub hs, Int.natCast_one, Int.mul_assoc, Int.sub_mul, Int.neg_mul, Int.one_mul,
    Int.sub_eq_add_neg, Int.add_mul]

end EhrhartCells

#print axioms EhrhartCells.HiveTriangleLift.ref_hasClosed
#print axioms EhrhartCells.HiveTriangleLift.toward_iff
#print axioms EhrhartCells.HiveTriangleLift.away_iff
#print axioms EhrhartCells.HiveTriangleLift.generic_after_step
#print axioms EhrhartCells.away_feasible_iff

