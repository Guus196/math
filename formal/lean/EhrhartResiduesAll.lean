import EhrhartPartitions
import LRPolynomialDegree

namespace PolynomialGrowth

theorem dvd_scale {m x : Int} (h : m ∣ x) (c : Int) : m ∣ c * x := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨c * q, by ac_rfl⟩

/-- Integer polynomial evaluation preserves congruences, in the existing
    highest-coefficient-first representation. -/
theorem dvd_evaluate_sub {m x y : Int} (h : m ∣ x - y) (cs : List Int) :
    m ∣ evaluate cs x - evaluate cs y := by
  have powers (n : Nat) : m ∣ x ^ n - y ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.pow_succ, Int.pow_succ, show
        x ^ n * x - y ^ n * y = x ^ n * (x - y) + (x ^ n - y ^ n) * y by
          simp only [Int.mul_sub, Int.sub_mul]; omega]
      exact Int.dvd_add (dvd_scale h _) (by simpa only [Int.mul_comm y] using dvd_scale ih y)
  induction cs with
  | nil => simp [evaluate]
  | cons c cs ih =>
    simp only [evaluate]
    rw [show c * x ^ cs.length + evaluate cs x - (c * y ^ cs.length + evaluate cs y) =
      c * (x ^ cs.length - y ^ cs.length) + (evaluate cs x - evaluate cs y) by
        simp only [Int.mul_sub]; omega]
    exact Int.dvd_add (dvd_scale (powers cs.length) _) ih

/-- Two polynomial fractions agreeing at every sufficiently large natural
    argument are equal at every integer argument. -/
theorem cross_mul_eq_of_eventual {A B : Int} {left right : List Int} {N : Nat}
    (tail : ∀ t : Nat, N ≤ t → B * evaluate left t = A * evaluate right t) (x : Int) :
    B * evaluate left x = A * evaluate right x := by
  let diff := B * evaluate left x - A * evaluate right x
  let m := diff.natAbs + x.natAbs + N + 1
  let y := x + (m : Int)
  have past : (N : Int) ≤ y := by
    have bound : -x ≤ x.natAbs := by simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -x))
    simp [y, m, Int.natCast_add]
    omega
  have nonneg : 0 ≤ y := by omega
  have cast : (y.toNat : Int) = y := Int.toNat_of_nonneg nonneg
  have large := tail y.toNat (by omega)
  rw [cast] at large
  have residue : (m : Int) ∣ x - y := ⟨-1, by simp [y]; omega⟩
  have dvd := Int.dvd_sub (dvd_scale (dvd_evaluate_sub residue left) B)
    (dvd_scale (dvd_evaluate_sub residue right) A)
  simp only [Int.mul_sub] at dvd
  have small : (m : Int) ∣ diff := by
    rw [show diff = (B * evaluate left x - B * evaluate left y) -
        (A * evaluate right x - A * evaluate right y) by dsimp [diff]; omega]
    exact dvd
  have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs small (by simp [m]; omega)
  dsimp [diff] at zero
  omega

end PolynomialGrowth

namespace HiveDichotomy.LR

/-- A single rational polynomial on a natural-number tail. -/
def EventualRationalPolynomialLaw (f : Nat → Nat) : Prop :=
  ∃ (D : Int), 0 < D ∧ ∃ (cs : List Int) (N : Nat),
    ∀ t : Nat, N ≤ t → PolynomialGrowth.evaluate cs t = D * (f t : Int)

private theorem evaluate_quadratic (P : HiveEhrhart.Quadratic) (x : Int) :
    PolynomialGrowth.evaluate [P.quadratic, P.linear, P.constant] x = P.numerator x := by
  simp [PolynomialGrowth.evaluate, HiveEhrhart.Quadratic.numerator, Int.pow_succ, Int.add_assoc]

/-- Polynomial laws are unique as rational functions. Their integer
    representatives may use different positive denominators. -/
theorem polynomialLaw_unique {f : Nat → Nat} {P Q : HiveEhrhart.Quadratic}
    (p : PolynomialLaw f P) (q : PolynomialLaw f Q) (x : Int) :
    Q.denominator * P.numerator x = P.denominator * Q.numerator x := by
  simp only [← evaluate_quadratic]
  apply PolynomialGrowth.cross_mul_eq_of_eventual (N := 0)
  intro t _
  rw [evaluate_quadratic, evaluate_quadratic, p, q]
  ac_rfl

end HiveDichotomy.LR

namespace EhrhartCells

open HiveEhrhart HiveDichotomy.LR PolynomialGrowth

private def admissibleLayers (C : Cone) (F : Facets) (s k : Nat) : List Weights :=
  (([0, 1, 2] : List Nat).filter (· ≤ k)).flatMap
    (fun j => translateList C F (progression C.degree s j) (k - j))

private theorem admissibleLayers_nodup (C : Cone) (F : Facets) (s k : Nat) :
    (admissibleLayers C F s k).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun _ _ => translateList_nodup .., ?_⟩
  have distinct : ([0, 1, 2] : List Nat).Nodup := by decide
  apply (distinct.filter (fun j => decide (j ≤ k))).imp
  intro i j ne x hx y hy eq
  obtain ⟨r, a, hr, _, rfl⟩ := mem_translateList.mp hx
  obtain ⟨v, b, hv, _, rfl⟩ := mem_translateList.mp hy
  obtain ⟨sr, lr, ur⟩ := mem_boxList.mp hr
  obtain ⟨sv, lv, uv⟩ := mem_boxList.mp hv
  obtain ⟨rfl, _⟩ := translate_injective lr ur lv uv eq
  have height := Nat.eq_of_mul_eq_mul_left C.modulus_pos (sr.2.symm.trans sv.2)
  exact ne (Nat.eq_of_mul_eq_mul_left C.degree_pos (Nat.add_left_cancel height))

private theorem mem_admissibleLayers {C : Cone} {F : Facets} {s k : Nat} {u : Weights}
    (closed : HasClosed F) (hs : s < C.degree) :
    u ∈ admissibleLayers C F s k ↔ C.slice (progression C.degree s k) u ∧ lower F u := by
  rw [admissibleLayers, List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, hu⟩
    have le : j ≤ k := of_decide_eq_true (List.mem_filter.mp hj).2
    obtain ⟨r, a, hr, hq, rfl⟩ := mem_translateList.mp hu
    obtain ⟨sliced, lo, _⟩ := mem_boxList.mp hr
    have h := slice_translate (a := a) sliced
    rw [hq, progression, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le le] at h
    exact ⟨h, lower_translate lo⟩
  · rintro ⟨hslice, lo⟩
    obtain ⟨h, r, a, hr, lr, ur, grade, eq⟩ := cell_decomposition hslice lo
    have bound := box_height_lt closed hr ur
    have hmod : h % C.degree = s := by
      have residues := congrArg (fun x : Nat => x % C.degree) grade
      simpa [progression, Nat.mod_eq_of_lt hs] using residues.symm
    let j := h / C.degree
    have hj : progression C.degree s j = h := by
      simpa only [progression, j, hmod] using Nat.mod_add_div h C.degree
    have jbound : j < 3 := by
      apply (Nat.mul_lt_mul_left C.degree_pos).mp
      change C.degree * j < C.degree * 3
      rw [Nat.mul_comm C.degree 3]
      unfold progression at hj
      omega
    have k_eq : k = j + total a := by
      apply Nat.eq_of_mul_eq_mul_left C.degree_pos
      rw [Nat.mul_add]
      rw [← hj, progression, progression, Nat.add_assoc] at grade
      exact Nat.add_left_cancel grade
    have jm : j ∈ ([0, 1, 2] : List Nat) := by
      have cases (i : Nat) (hi : i < 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      simpa using cases j jbound
    have aq : total a = k - j := by rw [k_eq, Nat.add_sub_cancel_left]
    exact ⟨j, List.mem_filter.mpr ⟨jm, decide_eq_true (by omega)⟩,
      mem_translateList.mpr ⟨r, a, mem_boxList.mpr ⟨hj.symm ▸ hr, lr, ur⟩, aq, eq.symm⟩⟩

private def layerCount (C : Cone) (F : Facets) (s k j : Nat) : Nat :=
  if j ≤ k then C.boxCount F (progression C.degree s j) * triangleCount (k - j) else 0

private theorem length_admissibleLayers (C : Cone) (F : Facets) (s k : Nat) :
    (admissibleLayers C F s k).length =
      layerCount C F s k 0 + layerCount C F s k 1 + layerCount C F s k 2 := by
  have expand (js : List Nat) :
      (((js.filter (· ≤ k)).flatMap (fun j =>
        translateList C F (progression C.degree s j) (k - j))).length) =
      (js.map (layerCount C F s k)).sum := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      by_cases hj : j ≤ k <;>
        simp [hj, List.filter_cons, length_translateList, layerCount, ih]
  simpa [admissibleLayers, Nat.add_assoc] using expand [0, 1, 2]

private theorem twice_layerCount (C : Cone) (F : Facets) (s k j : Nat) (hj : j ≤ 2) :
    2 * (layerCount C F s k j : Int) =
      (C.boxCount F (progression C.degree s j) : Int) *
        (((k : Int) - j + 1) * ((k : Int) - j + 2)) := by
  by_cases le : j ≤ k
  · have twice := congrArg (fun x : Nat => (x : Int)) (twice_triangle_count (k - j))
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.ofNat_two,
      Int.ofNat_sub le] at twice
    rw [layerCount, if_pos le, Int.natCast_mul, Int.mul_left_comm, twice]
  · have missing : (k : Int) - j = -1 ∨ (k : Int) - j = -2 := by omega
    rcases missing with delta | delta <;> simp [layerCount, le, delta]

/-- The residue formula at every quotient, including zero and one.
    Missing layers evaluate to zero because their binomial factors have
    arguments corresponding to differences -1 and -2. -/
theorem twice_cell_count_on_progression (C : Cone) (F : Facets) (closed : HasClosed F)
    {s : Nat} (hs : s < C.degree) (k : Nat) :
    2 * ((C.cellList F (progression C.degree s k)).length : Int) =
      (C.boxCount F s : Int) * (((k : Int) + 1) * ((k : Int) + 2)) +
      (C.boxCount F (s + C.degree) : Int) * ((k : Int) * ((k : Int) + 1)) +
      (C.boxCount F (s + C.degree * 2) : Int) * (((k : Int) - 1) * (k : Int)) := by
  have actual := count_unique (cell_count C F (progression C.degree s k))
    (count_of_list (admissibleLayers_nodup C F s k) (fun _ => mem_admissibleLayers closed hs))
  rw [actual, length_admissibleLayers]
  simp only [Int.natCast_add, Int.mul_add 2]
  rw [twice_layerCount C F s k 0 (by decide), twice_layerCount C F s k 1 (by decide),
    twice_layerCount C F s k 2 (by decide)]
  simp only [progression, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Int.natCast_zero,
    Int.natCast_one, Int.ofNat_two, Int.sub_zero, Int.sub_add_cancel]
  rw [show (k : Int) - 1 + 2 = (k : Int) + 1 by omega,
    show (k : Int) - 2 + 1 = (k : Int) - 1 by omega]

private def totalBoxCount (cs : List Piece) (h : Nat) : Int :=
  ((cs.map (fun p => p.cone.boxCount p.facets h)).sum : Nat)

def residueCoefficients (d s : Nat) (cs : List Piece) : List Int :=
  let a := totalBoxCount cs s
  let b := totalBoxCount cs (s + d)
  let c := totalBoxCount cs (s + d * 2)
  [a + b + c, 3 * a + b - c, 2 * a]

private theorem twice_closedTotal (d s k : Nat) (cs : List Piece)
    (same : ∀ c ∈ cs, c.cone.degree = d) (hs : s < d) :
    2 * (closedTotal (progression d s k) cs : Int) =
      totalBoxCount cs s * (((k : Int) + 1) * ((k : Int) + 2)) +
      totalBoxCount cs (s + d) * ((k : Int) * ((k : Int) + 1)) +
      totalBoxCount cs (s + d * 2) * (((k : Int) - 1) * (k : Int)) := by
  induction cs with
  | nil => simp [closedTotal, totalBoxCount]
  | cons c cs ih =>
    have degree := same c (by simp)
    have one := twice_cell_count_on_progression c.cone c.facets c.hasClosed (by omega : s < c.cone.degree) k
    rw [degree] at one
    have rest := ih (fun p mem => same p (List.mem_cons_of_mem _ mem))
    simp only [closedTotal, totalBoxCount, List.map_cons, List.sum_cons, Int.natCast_add,
      Int.mul_add, Int.add_mul] at one rest ⊢
    omega

theorem evaluate_residueCoefficients (d s k : Nat) (cs : List Piece)
    (same : ∀ c ∈ cs, c.cone.degree = d) (hs : s < d) :
    evaluate (residueCoefficients d s cs) k = 2 * (closedTotal (progression d s k) cs : Int) := by
  rw [twice_closedTotal d s k cs same hs]
  let a := totalBoxCount cs s
  let b := totalBoxCount cs (s + d)
  let c := totalBoxCount cs (s + d * 2)
  let x : Int := k
  change (a + b + c) * x ^ 2 + ((3 * a + b - c) * x ^ 1 + (2 * a * x ^ 0 + 0)) =
    a * ((x + 1) * (x + 2)) + b * (x * (x + 1)) + c * ((x - 1) * x)
  have product : (x + 1) * (x + 2) = x * x + 3 * x + 2 := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.reduceMul, Int.mul_comm x 2]
    omega
  simp only [product, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one,
    Int.add_zero, Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

/-- For each residue, shift the quotient by a number larger than the
    discrepancy at the requested scale. The discrepancy is divisible by
    that shift and therefore zero. -/
theorem closedTotal_exact_of_eventual (d : Nat) (hd : 0 < d) (cs : List Piece)
    (same : ∀ c ∈ cs, c.cone.degree = d) {D : Int} {coeffs : List Int} {N : Nat}
    (tail : ∀ t : Nat, N ≤ t → evaluate coeffs t = D * (closedTotal t cs : Int)) :
    ∀ t : Nat, evaluate coeffs t = D * (closedTotal t cs : Int) := by
  intro t
  let s := t % d
  let k := t / d
  have hs : s < d := Nat.mod_lt t hd
  have ht : progression d s k = t := Nat.mod_add_div t d
  let rs := residueCoefficients d s cs
  let diff := 2 * evaluate coeffs t - D * evaluate rs k
  let m := diff.natAbs + N + 1
  let u := progression d s (k + m)
  have step : u = t + d * m := by
    simp only [u, progression, Nat.mul_add, ← Nat.add_assoc]
    exact congrArg (· + d * m) ht
  have past : N ≤ u := by
    have := Nat.le_mul_of_pos_left m hd
    omega
  have a : (m : Int) ∣ (t : Int) - (u : Int) := by
    refine ⟨-(d : Int), ?_⟩
    rw [step, Int.natCast_add, Int.natCast_mul, Int.mul_neg, Int.mul_comm (m : Int)]
    omega
  have b : (m : Int) ∣ (k : Int) - ((k + m : Nat) : Int) := by
    refine ⟨-1, ?_⟩
    simp [Int.natCast_add]
    omega
  have equal : 2 * evaluate coeffs u = D * evaluate rs ((k + m : Nat) : Int) := by
    rw [tail u past, evaluate_residueCoefficients d s (k + m) cs same hs]
    change 2 * (D * (closedTotal u cs : Int)) = D * (2 * (closedTotal u cs : Int))
    ac_rfl
  have dvd := Int.dvd_sub (dvd_scale (dvd_evaluate_sub a coeffs) 2)
    (dvd_scale (dvd_evaluate_sub b rs) D)
  simp only [Int.mul_sub] at dvd
  have small : (m : Int) ∣ diff := by
    rw [show diff = (2 * evaluate coeffs t - 2 * evaluate coeffs u) -
        (D * evaluate rs k - D * evaluate rs ((k + m : Nat) : Int)) by dsimp [diff]; omega]
    exact dvd
  have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs small (by simp [m]; omega)
  dsimp [diff, rs] at zero
  rw [evaluate_residueCoefficients d s k cs same hs, ht, Int.mul_left_comm D] at zero
  omega

private def cellGrowthConstant (C : Cone) : Nat := (C.modulus + 2) * (C.modulus + 2)

private theorem cellList_length_bound (C : Cone) (F : Facets) (t : Nat) (ht : 0 < t) :
    (C.cellList F t).length ≤ cellGrowthConstant C * (t * t) := by
  let q := C.modulus * t / C.degree
  have size : (C.cellList F t).length ≤ (KTT.Triangle.enumerate q).length :=
    Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)
  have hq : q ≤ C.modulus * t := Nat.div_le_self _ _
  have two : 2 ≤ 2 * t := by
    simpa using Nat.mul_le_mul_left 2 (show 1 ≤ t by omega)
  have max : q + 2 ≤ (C.modulus + 2) * t := by rw [Nat.add_mul]; omega
  calc
    _ ≤ triangleCount q := by simpa only [KTT.Triangle.length_enumerate, triangleCount] using size
    _ ≤ (q + 1) * (q + 2) := Nat.div_le_self _ _
    _ ≤ ((C.modulus + 2) * t) * ((C.modulus + 2) * t) :=
      Nat.mul_le_mul (by omega) max
    _ = _ := by unfold cellGrowthConstant; ac_rfl

theorem closedTotal_growth (cs : List Piece) : GrowthAtMostTwo (fun t => closedTotal t cs) := by
  refine ⟨(cs.map (fun p => cellGrowthConstant p.cone)).sum, 1, ?_⟩
  intro t ht
  rw [Nat.mul_assoc]
  induction cs with
  | nil => simp [closedTotal]
  | cons c cs ih =>
    simpa only [closedTotal, List.map_cons, List.sum_cons, Nat.add_mul] using
      Nat.add_le_add (cellList_length_bound c.cone c.facets t (by omega)) ih

end EhrhartCells

#print axioms PolynomialGrowth.dvd_evaluate_sub
#print axioms PolynomialGrowth.cross_mul_eq_of_eventual
#print axioms HiveDichotomy.LR.polynomialLaw_unique
#print axioms EhrhartCells.twice_cell_count_on_progression
#print axioms EhrhartCells.evaluate_residueCoefficients
#print axioms EhrhartCells.closedTotal_exact_of_eventual
#print axioms EhrhartCells.closedTotal_growth

