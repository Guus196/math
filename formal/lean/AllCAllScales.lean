import AllCCollinear

/-!
# The Pick law at every scale from non-collinear hives at some scale

`AllCPositivity` proves the Pick law at every scale when three integral hives
at scale one have a nonzero minor. Here the same conclusion is obtained when
this happens at some scale `d ≥ 1`. The library builds a closed rational
triangulation for the dilated rim `d·h`. Its triangles are reread as
triangles of degree `e·d` for the original rim. A hive `y` at scale `t` lies
in a cell exactly when `d·y` does, so the reread triangles cover every
scale `t`, not only the multiples of `d`. The library then supplies a
reference hive, the quadratic law at every natural scale and Ehrhart
reciprocity at one.

Main results:

* `pick_law_of_spread_somewhere` : arbitrary rank, arbitrary base count `c`.
  If the stretch grows at most quadratically and the integral hives are not
  collinear at some scale, then `2 f(t) = (c + k - 2) t² + (c - k) t + 2` for
  every natural `t`, with `k ≤ c` the number of relative-interior hives at scale
  one and `c + k ≥ 2`.
* `signed_lr_growth_dichotomy` : under quadratic growth alone, either this
  Pick law holds at every scale, or the integral hives are collinear at every
  positive scale. In the second case the stretch is at most `t·ν₁ + 1`, and
  every eventual polynomial law has zero quadratic and nonnegative linear
  coefficient.
-/

namespace AllCPositivity

open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR EhrhartCells PolynomialGrowth HiveLRArrays

/-! ## Rereading the dilated rim -/

/-- A hive of the rim `d·h` at scale `e` is a hive of `h` at scale `e·d`. -/
def fromDilated {n : Nat} {h : Height} {d e : Nat} (y : Fiber n (scaled d h) e) :
    Fiber n h (e * d) :=
  ⟨y.val, y.property.1, fun p hp => by
    rw [y.property.2 p hp]
    simp only [scaled, Int.natCast_mul, Int.mul_assoc]⟩

/-- Multiplying a hive of `h` at scale `t` by `d` gives a hive of `d·h` at scale `t`. -/
def dilateHive {n : Nat} {h : Height} (d : Nat) {t : Nat} (y : Fiber n h t) :
    Fiber n (scaled d h) t :=
  ⟨fun p => (d : Int) * y.val p, fun e dom => by
      have base := y.property.1 e dom
      have expand : rh (fun p => (d : Int) * y.val p) e = (d : Int) * rh y.val e := by
        simp only [rh, slack, Int.mul_add, Int.mul_sub]
      rw [expand]
      exact Int.mul_nonneg (by omega) base,
    fun p hp => by
      simp only [y.property.2 p hp, scaled]
      exact Int.mul_left_comm _ _ _⟩

/-- The triangle of degree `e` for the rim `d·h`, reread for the rim `h`. -/
def liftTriangle {n : Nat} {h : Height} {d e : Nat} (hd : 0 < d)
    (T : HiveTriangleLift n (scaled d h) e) : HiveTriangleLift n h (e * d) where
  degree_pos := Nat.mul_pos T.degree_pos hd
  a := fromDilated T.a
  b := fromDilated T.b
  c := fromDilated T.c
  p := T.p
  q := T.q
  independent := T.independent

theorem coordinates_eq {n : Nat} {h : Height} {d : Nat} (T : HiveTriangleLift n h d)
    (t : Int) (y : Height) :
    T.coordinates t y =
      (T.delta * t -
          determinant (fun p => (d : Int) * y p - t * T.a.val p)
            (difference T.c.val T.a.val) T.p T.q -
          determinant (difference T.b.val T.a.val)
            (fun p => (d : Int) * y p - t * T.a.val p) T.p T.q,
        determinant (fun p => (d : Int) * y p - t * T.a.val p)
          (difference T.c.val T.a.val) T.p T.q,
        determinant (difference T.b.val T.a.val)
          (fun p => (d : Int) * y p - t * T.a.val p) T.p T.q) := rfl

theorem lift_coordinates {n : Nat} {h : Height} {d e : Nat} (hd : 0 < d)
    (T : HiveTriangleLift n (scaled d h) e) (t : Int) (y : Height) :
    (liftTriangle hd T).coordinates t y = T.coordinates t (fun p => (d : Int) * y p) := by
  have centered : (fun p => ((e * d : Nat) : Int) * y p - t * (liftTriangle hd T).a.val p) =
      (fun p => (e : Int) * ((d : Int) * y p) - t * T.a.val p) := by
    funext p
    simp only [Int.natCast_mul, Int.mul_assoc]
    rfl
  rw [coordinates_eq, coordinates_eq, centered]
  rfl

theorem lift_inCell {n : Nat} {h : Height} {d e : Nat} (hd : 0 < d)
    (T : HiveTriangleLift n (scaled d h) e) (F : Facets) (t : Int) (y : Height) :
    (liftTriangle hd T).InCell F t y ↔ T.InCell F t (fun p => (d : Int) * y p) := by
  unfold HiveTriangleLift.InCell HiveTriangleLift.InPlane
  rw [lift_coordinates]
  have modulus (p : Pt) : ((liftTriangle hd T).modulus : Int) * y p =
      (T.modulus : Int) * ((d : Int) * y p) := by
    rw [HiveTriangleLift.modulus_cast, HiveTriangleLift.modulus_cast]
    have same : (liftTriangle hd T).delta = T.delta := rfl
    rw [same, Int.natCast_mul]
    ac_rfl
  simp only [modulus]
  rfl

/-- The library triangulation of the dilated rim, reread for the original rim. -/
def liftTriangulation {n : Nat} {h : Height} {d : Nat} (hd : 0 < d)
    (tr : ClosedHiveTriangulation n (scaled d h)) : ClosedHiveTriangulation n h where
  degree := tr.degree * d
  triangles := tr.triangles.map (liftTriangle hd)
  covered := by
    intro t ht y
    obtain ⟨T, mem, cell⟩ := tr.covered t ht (dilateHive d y)
    exact ⟨liftTriangle hd T, List.mem_map_of_mem mem, (lift_inCell hd T _ _ _).mpr cell⟩
  disjoint := by
    apply List.pairwise_map.mpr
    apply tr.disjoint.imp
    intro T U separated t ht y hT hU
    exact separated t ht (dilateHive d y) ((lift_inCell hd T _ _ _).mp hT)
      ((lift_inCell hd U _ _ _).mp hU)

/-- Non-collinear hives at some scale and quadratic growth give a library
    triangulation of the original rim, valid at every natural scale. -/
theorem triangulation_of_spread {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) {d : Nat} (hd : 0 < d) (spread : SpreadAt n h d)
    (growth : GrowthAtMostTwo (signedStretch b)) : Nonempty (HiveTriangulation n h) := by
  obtain ⟨A⟩ := lift_of_spread (by decide) (spread_dilate spread)
  let dilatedModel := littlewood_richardson_hives (rim.scale d)
  have dilatedPlane := affine_dimension_two_of_eventual_quadratic_bound A
    dilatedModel.hiveCount (growth_of_scale b hd growth)
  obtain ⟨dilated⟩ := hive_planar_half_open_triangulation A dilatedPlane
  let closed := liftTriangulation hd dilated.toClosedHiveTriangulation
  let model := littlewood_richardson_hives rim
  obtain ⟨x, _, _, _, _, _⟩ := spread
  exact closed.with_reference_of_plane
    (fun T _ => affine_dimension_two_of_eventual_quadratic_bound T model.hiveCount growth) hd x

/-- The Pick law from any library triangulation of the rim. -/
theorem pick_law_of_triangulation {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (tr : HiveTriangulation n h) :
    ∃ k : Nat, HasCount (InteriorLattice n h) k ∧ k ≤ signedMultiplicity b ∧
      2 ≤ signedMultiplicity b + k ∧
      ∀ t : Nat, 2 * (signedStretch b t : Int) =
        ((signedMultiplicity b : Int) + k - 2) * ((t : Int) * t) +
          ((signedMultiplicity b : Int) - k) * t + 2 := by
  let model := littlewood_richardson_hives rim
  obtain ⟨P, law⟩ : HasPolynomialAtMostTwo (signedStretch b) :=
    tr.polynomiality_of_eventual model.hiveCount (signed_lr_eventual b)
  have atZero : P.numerator 0 = P.denominator := by
    simpa only [signed_lr_stretch_zero rim, Int.natCast_one, Int.mul_one] using law 0
  have counts : PolynomialCounts n h P :=
    ⟨atZero, fun t _ => ⟨signedStretch b t, model.hiveCount t, law t⟩⟩
  obtain ⟨k, interior, atNegOne⟩ := tr.reciprocity_at_one counts
  have scaleOne : HasCount (Fiber n h 1) (signedMultiplicity b) := by
    have counted : HasCount (Fiber n h 1) (signedStretch b 1) := model.hiveCount 1
    rwa [stretch_at_one] at counted
  have inside : k ≤ signedMultiplicity b :=
    count_le_of_injection (fun x : InteriorLattice n h => x.val)
      (fun x y eq => Subtype.ext eq) interior scaleOne
  have atOne := law 1
  rw [stretch_at_one] at atOne
  simp only [Quadratic.numerator] at atZero atOne atNegOne
  have zero' : P.constant = P.denominator := by simpa using atZero
  have one' : P.quadratic + P.linear + P.constant =
      P.denominator * (signedMultiplicity b : Int) := by simpa using atOne
  have neg' : P.quadratic - P.linear + P.constant = P.denominator * (k : Int) := by
    simpa [Int.sub_eq_add_neg] using atNegOne
  have pick (t : Nat) : 2 * (signedStretch b t : Int) =
      ((signedMultiplicity b : Int) + k - 2) * ((t : Int) * t) +
        ((signedMultiplicity b : Int) - k) * t + 2 :=
    pick_identity P.positive zero' one' neg' (by simpa [Quadratic.numerator] using law t)
  refine ⟨k, interior, inside, ?_, pick⟩
  have three := pick 3
  have nonneg : (0 : Int) ≤ signedStretch b 3 := by omega
  omega

/-- **Pick law at every scale** from non-collinear integral hives at some
    scale `d ≥ 1` and quadratic growth. Arbitrary rank, arbitrary base count. -/
theorem pick_law_of_spread_somewhere {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) {d : Nat} (hd : 0 < d) (spread : SpreadAt n h d)
    (growth : GrowthAtMostTwo (signedStretch b)) :
    ∃ k : Nat, HasCount (InteriorLattice n h) k ∧ k ≤ signedMultiplicity b ∧
      2 ≤ signedMultiplicity b + k ∧
      ∀ t : Nat, 2 * (signedStretch b t : Int) =
        ((signedMultiplicity b : Int) + k - 2) * ((t : Int) * t) +
          ((signedMultiplicity b : Int) - k) * t + 2 := by
  obtain ⟨tr⟩ := triangulation_of_spread rim hd spread growth
  exact pick_law_of_triangulation rim tr

/-- Natural-number monomial form at every scale. -/
theorem monomials_of_spread_somewhere {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) {d : Nat} (hd : 0 < d) (spread : SpreadAt n h d)
    (growth : GrowthAtMostTwo (signedStretch b)) :
    ∃ A B : Nat, ∀ t : Nat, 2 * signedStretch b t = A * (t * t) + B * t + 2 := by
  obtain ⟨k, _, inside, two, pick⟩ := pick_law_of_spread_somewhere rim hd spread growth
  refine ⟨signedMultiplicity b + k - 2, signedMultiplicity b - k, fun t => ?_⟩
  have eq := pick t
  have castA : ((signedMultiplicity b + k - 2 : Nat) : Int) =
      (signedMultiplicity b : Int) + k - 2 := by omega
  have castB : ((signedMultiplicity b - k : Nat) : Int) =
      (signedMultiplicity b : Int) - k := by omega
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul, castA, castB]
  exact eq

/-- **Growth dichotomy for LR stretching.** Arbitrary rank, arbitrary base
    count, quadratic growth as the only hypothesis. Either the stretch obeys
    the Pick law at every natural scale (so its polynomial has nonnegative
    monomial coefficients and constant term one), or the integral hives are
    collinear at every positive scale, the stretch is at most `t·ν₁ + 1`, and
    every rational polynomial agreeing with it on a tail is `(b t + c)/D` with
    `b ≥ 0`. -/
theorem signed_lr_growth_dichotomy {n : Nat} (b : PartitionBoundary n)
    (growth : GrowthAtMostTwo (signedStretch b)) :
    (∃ k : Nat, k ≤ signedMultiplicity b ∧ 2 ≤ signedMultiplicity b + k ∧
      ∀ t : Nat, 2 * (signedStretch b t : Int) =
        ((signedMultiplicity b : Int) + k - 2) * ((t : Int) * t) +
          ((signedMultiplicity b : Int) - k) * t + 2) ∨
    ((∀ t : Nat, signedStretch b t ≤ t * (b.nu.atIndex 0).natAbs + 1) ∧
      ∀ (D : Int) (cs : List Int) (M : Nat), 0 < D →
        (∀ t : Nat, M ≤ t → evaluate cs t = D * (signedStretch b t : Int)) →
        ∃ b' c : Int, (∀ x : Int, evaluate cs x = b' * x + c) ∧ 0 ≤ b') := by
  let rim := HiveLRArrays.boundaryHeight_rim b
  by_cases spread : ∃ d : Nat, 0 < d ∧ SpreadAt n (HiveLRArrays.boundaryHeight b) d
  · obtain ⟨d, hd, sp⟩ := spread
    obtain ⟨k, _, inside, two, pick⟩ := pick_law_of_spread_somewhere rim hd sp growth
    exact Or.inl ⟨k, inside, two, pick⟩
  · have flat : ∀ d : Nat, 0 < d → ¬ SpreadAt n (HiveLRArrays.boundaryHeight b) d :=
      fun d hd sp => spread ⟨d, hd, sp⟩
    refine Or.inr ⟨flat_growth rim flat, fun D cs M hD law => ?_⟩
    obtain ⟨a, b', c, form, _, sb, _, linear⟩ := signed_lr_eventual_signs rim growth D cs M hD law
    obtain ⟨za, _⟩ := linear flat
    refine ⟨b', c, fun x => ?_, sb⟩
    rw [form x, za, Int.zero_mul, Int.zero_add]

end AllCPositivity

#print axioms AllCPositivity.fromDilated
#print axioms AllCPositivity.dilateHive
#print axioms AllCPositivity.lift_coordinates
#print axioms AllCPositivity.lift_inCell
#print axioms AllCPositivity.liftTriangulation
#print axioms AllCPositivity.triangulation_of_spread
#print axioms AllCPositivity.pick_law_of_triangulation
#print axioms AllCPositivity.pick_law_of_spread_somewhere
#print axioms AllCPositivity.monomials_of_spread_somewhere
#print axioms AllCPositivity.signed_lr_growth_dichotomy
