import EhrhartResiduesAll
import HiveTriangulation
import LRInvolution
import TypeAIncidence

namespace PolynomialGrowth

private theorem evaluate_cons_zero (cs : List Int) (x : Int) :
    evaluate (0 :: cs) x = evaluate cs x := by simp [evaluate]

private theorem evaluate_pad (n : Nat) (cs : List Int) (x : Int) :
    evaluate (List.replicate n 0 ++ cs) x = evaluate cs x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [List.replicate_succ, List.cons_append, evaluate_cons_zero] using ih

private theorem evaluate_zipWith_add (cs ds : List Int) (same : cs.length = ds.length) (x : Int) :
    evaluate (List.zipWith (· + ·) cs ds) x = evaluate cs x + evaluate ds x := by
  induction cs generalizing ds with
  | nil =>
    cases ds <;> simp_all [evaluate]
  | cons c cs ih =>
    cases ds with
    | nil => simp at same
    | cons d ds =>
      have lengths : cs.length = ds.length := by simpa using same
      have zipLength : (List.zipWith (· + ·) cs ds).length = cs.length := by simp [lengths]
      simp only [List.zipWith_cons_cons, evaluate, zipLength, ← lengths, Int.add_mul, ih ds lengths]
      omega

def addCoefficients (cs ds : List Int) : List Int :=
  List.zipWith (· + ·)
    (List.replicate (ds.length - cs.length) 0 ++ cs)
    (List.replicate (cs.length - ds.length) 0 ++ ds)

@[simp] theorem evaluate_addCoefficients (cs ds : List Int) (x : Int) :
    evaluate (addCoefficients cs ds) x = evaluate cs x + evaluate ds x := by
  unfold addCoefficients
  rw [evaluate_zipWith_add, evaluate_pad, evaluate_pad]
  simp only [List.length_append, List.length_replicate]
  omega

@[simp] theorem evaluate_scaleCoefficients (c : Int) (cs : List Int) (x : Int) :
    evaluate (cs.map (c * ·)) x = c * evaluate cs x := by
  induction cs with
  | nil => simp [evaluate]
  | cons d ds ih =>
    simp [evaluate, ih, Int.mul_add, Int.mul_assoc]

private theorem evaluate_append_zero (cs : List Int) (x : Int) :
    evaluate (cs ++ [0]) x = x * evaluate cs x := by
  induction cs with
  | nil => simp [evaluate]
  | cons c cs ih =>
    simp only [List.cons_append, evaluate, List.length_append, List.length_singleton,
      Int.pow_succ, ih, Int.mul_add]
    rw [show c * (x ^ cs.length * x) = x * (c * x ^ cs.length) by ac_rfl]

def multiplyAffine (a b : Int) (cs : List Int) : List Int :=
  addCoefficients (cs.map (a * ·) ++ [0]) (cs.map (b * ·))

@[simp] theorem evaluate_multiplyAffine (a b : Int) (cs : List Int) (x : Int) :
    evaluate (multiplyAffine a b cs) x = (a * x + b) * evaluate cs x := by
  simp only [multiplyAffine, evaluate_addCoefficients, evaluate_append_zero,
    evaluate_scaleCoefficients, Int.add_mul, Int.mul_assoc, Int.mul_left_comm x a]

end PolynomialGrowth

namespace EhrhartCells

open PolynomialGrowth HiveFlowTransport HiveDichotomy.LR GeneralLR

abbrev signedStretch {n : Nat} (b : PartitionBoundary n) : Nat → Nat :=
  stretch (fun {_} boundary => signedMultiplicity boundary) b

namespace TypeA

abbrev Weight (n : Nat) := Fin n → Int

structure AffineRay (n : Nat) where
  direction : Weight n
  origin : Weight n

def AffineRay.at {n : Nat} (ray : AffineRay n) (x : Int) : Weight n :=
  fun i => ray.direction i * x + ray.origin i

/-- A rational affine hyperplane with its denominators cleared by a
    positive integer. Its sign records either strict side or the wall. -/
structure Hyperplane (n : Nat) where
  normal : Weight n
  offset : Int

private def dot (is : List ι) (a b : ι → Int) : Int :=
  (is.map (fun i => a i * b i)).sum

def Hyperplane.value {n : Nat} (wall : Hyperplane n) (v : Weight n) : Int :=
  dot (List.finRange n) wall.normal v + wall.offset

private theorem dot_on_ray {a u v : ι → Int} (is : List ι) (x : Int) :
    dot is a (fun i => u i * x + v i) = dot is a u * x + dot is a v := by
  induction is with
  | nil => simp [dot]
  | cons i is ih =>
    simp only [dot, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
    omega

private theorem value_on_ray {n : Nat} (wall : Hyperplane n) (ray : AffineRay n) (x : Int) :
    wall.value (ray.at x) =
      dot (List.finRange n) wall.normal ray.direction * x + wall.value ray.origin := by
  unfold Hyperplane.value AffineRay.at
  rw [dot_on_ray, Int.add_assoc]

/-- At every natural scale above the absolute intercept, a nonzero
    integral slope fixes the sign. Zero slope, including the case of
    a ray lying in the wall, preserves the intercept's sign. -/
theorem affine_sign_stable (a b : Int) {t : Nat} (ht : b.natAbs < t) :
    (a * (t : Int) + b).sign = if a = 0 then b.sign else a.sign := by
  have above : (b.natAbs : Int) < (t : Int) := by omega
  have hpos : (0 : Int) ≤ t := Int.ofNat_zero_le _
  have top : b ≤ b.natAbs := Int.le_natAbs
  have bot : -b ≤ b.natAbs := by simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -b))
  rcases Int.lt_trichotomy a 0 with neg | zero | pos
  · have an : a ≤ -1 := by omega
    have le := Int.mul_le_mul_of_nonneg_right an hpos
    have strictly : a * (t : Int) + b < 0 := by simp only [Int.neg_mul, Int.one_mul] at le; omega
    rw [if_neg (by omega), Int.sign_eq_neg_one_of_neg strictly, Int.sign_eq_neg_one_of_neg neg]
  · simp [zero]
  · have ap : 1 ≤ a := by omega
    have le := Int.mul_le_mul_of_nonneg_right ap hpos
    have strictly : 0 < a * (t : Int) + b := by simp only [Int.one_mul] at le; omega
    rw [if_neg (by omega), Int.sign_eq_one_of_pos strictly, Int.sign_eq_one_of_pos pos]

def signProfile {n : Nat} (walls : List (Hyperplane n)) (v : Weight n) : List Int :=
  walls.map (fun wall => (wall.value v).sign)

def rayThreshold {n : Nat} (walls : List (Hyperplane n)) (ray : AffineRay n) : Nat :=
  (walls.map (fun wall => (wall.value ray.origin).natAbs)).sum + 1

private theorem intercept_lt_threshold {n : Nat} {walls : List (Hyperplane n)}
    (ray : AffineRay n) {wall : Hyperplane n} (mem : wall ∈ walls) :
    (wall.value ray.origin).natAbs < rayThreshold walls ray := by
  have sum_le {xs : List Nat} {x : Nat} (belongs : x ∈ xs) : x ≤ xs.sum := by
    induction xs with
    | nil => simp at belongs
    | cons a xs ih =>
      rcases List.mem_cons.mp belongs with rfl | tail
      · simp
      · have := ih tail
        simp only [List.sum_cons]
        omega
  have le : (wall.value ray.origin).natAbs ≤
      (walls.map (fun w => (w.value ray.origin).natAbs)).sum :=
    sum_le (List.mem_map_of_mem (f := fun w : Hyperplane n => (w.value ray.origin).natAbs) mem)
  exact Nat.lt_succ_of_le le

/-- The complete sign profile of a finite rational hyperplane system is
    constant on an affine integral ray beyond an explicit cutoff. -/
theorem signProfile_on_ray {n : Nat} (walls : List (Hyperplane n)) (ray : AffineRay n)
    {t u : Nat} (ht : rayThreshold walls ray ≤ t) (hu : rayThreshold walls ray ≤ u) :
    signProfile walls (ray.at t) = signProfile walls (ray.at u) := by
  apply List.map_congr_left
  intro wall mem
  change (wall.value (ray.at t)).sign = (wall.value (ray.at u)).sign
  have cut := intercept_lt_threshold ray mem
  simp only [value_on_ray,
    affine_sign_stable _ _ (Nat.lt_of_lt_of_le cut ht),
    affine_sign_stable _ _ (Nat.lt_of_lt_of_le cut hu)]

abbrev Monomial (n : Nat) := Int × List (Fin n)

private def monomialValue {n : Nat} (point : Weight n) (term : Monomial n) : Int :=
  term.1 * PieriAlgebra.product (term.2.map point)

def polynomialValue {n : Nat} (terms : List (Monomial n)) (point : Weight n) : Int :=
  (terms.map (monomialValue point)).sum

private def monomialOnRay {n : Nat} (ray : AffineRay n) (coefficient : Int) :
    List (Fin n) → List Int
  | [] => [coefficient]
  | i :: is => multiplyAffine (ray.direction i) (ray.origin i) (monomialOnRay ray coefficient is)

private theorem monomialOnRay_evaluate {n : Nat} (ray : AffineRay n) (coefficient : Int)
    (is : List (Fin n)) (x : Int) :
    evaluate (monomialOnRay ray coefficient is) x = monomialValue (ray.at x) (coefficient, is) := by
  induction is with
  | nil => simp [monomialOnRay, monomialValue, evaluate]
  | cons i is ih =>
    simp only [monomialOnRay, evaluate_multiplyAffine, ih, monomialValue, List.map_cons,
      PieriAlgebra.product_cons, AffineRay.at]
    ac_rfl

def polynomialOnRay {n : Nat} (ray : AffineRay n) : List (Monomial n) → List Int
  | [] => []
  | term :: terms =>
    addCoefficients (monomialOnRay ray term.1 term.2) (polynomialOnRay ray terms)

theorem polynomialOnRay_evaluate {n : Nat} (ray : AffineRay n) (terms : List (Monomial n)) (x : Int) :
    evaluate (polynomialOnRay ray terms) x = polynomialValue terms (ray.at x) := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    rcases term with ⟨coefficient, is⟩
    change evaluate (addCoefficients (monomialOnRay ray coefficient is) (polynomialOnRay ray terms)) x =
      monomialValue (ray.at x) (coefficient, is) + polynomialValue terms (ray.at x)
    rw [evaluate_addCoefficients, monomialOnRay_evaluate, ih]

def flowBalance {n : Nat} (flow : Fin n → Fin n → Nat) (i : Fin n) : Int :=
  ((List.finRange n).map (fun j => ((List.finRange n).map (fun k =>
    (flow j k : Int) * incidenceColumn (j, k) i)).sum)).sum

/-- Each upper-triangular edge i < j represents the positive root
    e_i - e_j. The equations sum the corresponding incidence columns. -/
def RootDecomposition {n : Nat} (v : Weight n) :=
  {flow : Fin n → Fin n → Nat //
    (∀ i j, j.val ≤ i.val → flow i j = 0) ∧ ∀ i, flowBalance flow i = v i}

/-- Chamber polynomial data for the Type A Kostant partition function.
    The finite sign arrangement includes the support boundary and the
    wall strata. A common positive denominator clears the coefficients. -/
structure KostantChamberData {n : Nat} (K : Weight n → Nat) where
  counts : ∀ v, HiveEhrhart.HasCount (RootDecomposition v) (K v)
  walls : List (Hyperplane n)
  denominator : Int
  positive : 0 < denominator
  polynomial : List Int → List (Monomial n)
  onProfile : ∀ v : Weight n,
    polynomialValue (polynomial (signProfile walls v)) v = denominator * (K v : Int)

def KostantChamberData.onRay {n : Nat} {K : Weight n → Nat}
    (data : KostantChamberData K) (ray : AffineRay n) : List Int :=
  let anchor := rayThreshold data.walls ray
  polynomialOnRay ray (data.polynomial (signProfile data.walls (ray.at anchor)))

theorem KostantChamberData.onRay_evaluate {n : Nat} {K : Weight n → Nat}
    (data : KostantChamberData K) (ray : AffineRay n) {t : Nat}
    (past : rayThreshold data.walls ray ≤ t) :
    evaluate (data.onRay ray) t = data.denominator * (K (ray.at t) : Int) := by
  unfold KostantChamberData.onRay
  rw [polynomialOnRay_evaluate, signProfile_on_ray data.walls ray (Nat.le_refl _) past]
  exact data.onProfile (ray.at t)

private abbrev Order (n : Nat) := List (Fin n) × Bool

/-- A staircase representative of the Weyl shift. Adding a constant
    to every coordinate of the Weyl vector cancels in the formula. -/
def staircase {n : Nat} (i : Fin n) : Int := (n : Int) - 1 - i.val

def steinbergRay {n : Nat} (b : PartitionBoundary n) (σ τ : List (Fin n)) : AffineRay n where
  direction := fun i =>
    (b.lambda.part (σ.getD i.val i) : Int) + (b.mu.part (τ.getD i.val i) : Int) - (b.nu.part i : Int)
  origin := fun i => staircase (σ.getD i.val i) + staircase (τ.getD i.val i) - 2 * staircase i

def steinbergTerms {n : Nat} (b : PartitionBoundary n) : List (Int × AffineRay n) :=
  let orders := determinantOrders n
  orders.flatMap (fun σ : Order n => orders.map (fun τ : Order n =>
    (signed (σ.2 ^^ τ.2) (1 : Int), steinbergRay b σ.1 τ.1)))

/-- The Type A Steinberg identity for the coefficient computed by
    K103. This comparison is supplied separately from chamber data. -/
def SteinbergExpansion {n : Nat} (b : PartitionBoundary n) (K : Weight n → Nat) : Prop :=
  ∀ t : Nat, 0 < t →
    (signedStretch b t : Int) =
      ((steinbergTerms b).map (fun term => term.1 * (K (term.2.at t) : Int))).sum

private def sumOnRays {n : Nat} {K : Weight n → Nat} (data : KostantChamberData K) :
    List (Int × AffineRay n) → List Int
  | [] => []
  | (sign, ray) :: rest =>
    addCoefficients ((data.onRay ray).map (sign * ·)) (sumOnRays data rest)

private theorem sumOnRays_evaluate {n : Nat} {K : Weight n → Nat}
    (data : KostantChamberData K) (terms : List (Int × AffineRay n))
    (t : Nat) (bound : ∀ term ∈ terms, rayThreshold data.walls term.2 ≤ t) :
    evaluate (sumOnRays data terms) t =
      data.denominator * ((terms.map (fun term => term.1 * (K (term.2.at t) : Int))).sum) := by
  induction terms with
  | nil => simp [sumOnRays, evaluate]
  | cons term rest ih =>
    rcases term with ⟨sign, ray⟩
    have h := data.onRay_evaluate ray (bound (sign, ray) (by simp))
    have tail := ih (fun q mem => bound q (List.mem_cons_of_mem _ mem))
    simp only [sumOnRays, evaluate_addCoefficients, evaluate_scaleCoefficients,
      h, tail, List.map_cons, List.sum_cons, Int.mul_add]
    rw [Int.mul_left_comm sign data.denominator]

/-- Chamber laws and the explicit Type A formula give one rational
    polynomial on the tail of the K103 stretch. -/
theorem eventual_signed_stretch {n : Nat} (b : PartitionBoundary n) {K : Weight n → Nat}
    (data : KostantChamberData K) (steinberg : SteinbergExpansion b K) :
    EventualRationalPolynomialLaw (signedStretch b) := by
  obtain ⟨N, positive, bound⟩ := exists_uniform_bound (steinbergTerms b)
    (fun term => rayThreshold data.walls term.2) 0
  refine ⟨data.denominator, data.positive, sumOnRays data (steinbergTerms b), N, ?_⟩
  intro t past
  rw [steinberg t (by omega)]
  exact sumOnRays_evaluate data (steinbergTerms b) t
    (fun term mem => Nat.le_trans (Nat.le_of_lt (bound term mem)) past)

end TypeA
end EhrhartCells

#print axioms EhrhartCells.TypeA.affine_sign_stable
#print axioms EhrhartCells.TypeA.signProfile_on_ray
#print axioms EhrhartCells.TypeA.polynomialOnRay_evaluate
#print axioms EhrhartCells.TypeA.KostantChamberData.onRay_evaluate
#print axioms EhrhartCells.TypeA.eventual_signed_stretch

