import LRIntegration

/-!
# Monomial positivity of LR stretching under quadratic growth, at every base count

For a partition boundary `b` of arbitrary rank write `f = signedStretch b`, so that
`f t` is the Littlewood–Richardson coefficient of the `t`-fold stretched triple
(`signedMultiplicity`, identified with LR tableaux and integral hives in the
all-rank library), and `c = f 1 = signedMultiplicity b`.

Main results (no assumption on the value of `c`):

* `signed_lr_pick` (Pick law). If the integral hives at scale one are not all
  collinear and `f` has growth `O(t²)`, then for every natural `t`
  `2 f(t) = (c + k - 2) t² + (c - k) t + 2`, where `k` is the number of
  relative-interior integral hives at scale one, `k ≤ c` and `c + k ≥ 2`.
* `signed_lr_monomial_positive` : the same hypotheses give natural numbers
  `A B` with `2 f(t) = A t² + B t + 2` for every `t`.
* `signed_lr_eventual_positive_of_spread_at` (dilation). If the hives of some
  dilate `b.scale d` are not collinear at its scale one and `f = O(t²)`, then
  every rational polynomial agreeing with `f` on a tail has the form
  `A/(2d²) t² + B/(2d) t + 1` with natural `A B`; in particular its monomial
  coefficients are nonnegative and its constant term is one.
-/

namespace AllCPositivity

open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR EhrhartCells PolynomialGrowth

/-! ## Counting helpers -/

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α]
    {xs ys : List α} (distinct : xs.Nodup) (subset : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    have present : x ∈ ys := subset x (by simp)
    have rest : ∀ y ∈ xs, y ∈ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (subset y (List.mem_cons_of_mem _ hy))
    have less := ih tail rest
    have shorter := List.length_erase_of_mem present
    have positive : 0 < ys.length := List.length_pos_of_mem present
    simp only [List.length_cons]
    omega

/-- Injections do not increase counts. -/
theorem count_le_of_injection {α β : Type} {a b : Nat} (f : α → β)
    (injective : ∀ ⦃x y⦄, f x = f y → x = y)
    (left : HasCount α a) (right : HasCount β b) : a ≤ b := by
  classical
  obtain ⟨xs, xd, _, rfl⟩ := left
  obtain ⟨ys, _, yc, rfl⟩ := right
  have nodup : (xs.map f).Nodup :=
    List.pairwise_map.mpr (xd.imp (fun ne eq => ne (injective eq)))
  have le := length_le_of_nodup_subset nodup (fun y _ => yc y)
  simpa only [List.length_map] using le

/-! ## Scaling of partition boundaries -/

theorem partition_scale_scale {n : Nat} (p : Partition n) (s d : Nat) :
    (p.scale d).scale s = p.scale (s * d) := by
  cases p
  simp only [HiveFlowTransport.Partition.scale, HiveFlowTransport.Partition.mk.injEq]
  funext k
  exact (Nat.mul_assoc s d _).symm

theorem boundary_scale_scale {n : Nat} (b : PartitionBoundary n) (s d : Nat) :
    (b.scale d).scale s = b.scale (s * d) := by
  cases b
  simp only [PartitionBoundary.scale, PartitionBoundary.mk.injEq, partition_scale_scale,
    and_self]

theorem partition_scale_one {n : Nat} (p : Partition n) : p.scale 1 = p := by
  cases p
  simp only [HiveFlowTransport.Partition.scale, HiveFlowTransport.Partition.mk.injEq]
  funext k
  exact Nat.one_mul _

theorem boundary_scale_one {n : Nat} (b : PartitionBoundary n) : b.scale 1 = b := by
  cases b
  simp only [PartitionBoundary.scale, PartitionBoundary.mk.injEq, partition_scale_one,
    and_self]

theorem stretch_at_one {n : Nat} (b : PartitionBoundary n) :
    signedStretch b 1 = signedMultiplicity b :=
  congrArg signedMultiplicity (boundary_scale_one b)

/-- Stretching the dilate `b.scale d` by `s` is stretching `b` by `s * d`. -/
theorem stretch_of_scale {n : Nat} (b : PartitionBoundary n) (d s : Nat) :
    signedStretch (b.scale d) s = signedStretch b (s * d) :=
  congrArg signedMultiplicity (boundary_scale_scale b s d)

theorem growth_of_scale {n : Nat} (b : PartitionBoundary n) {d : Nat} (hd : 0 < d)
    (growth : GrowthAtMostTwo (signedStretch b)) :
    GrowthAtMostTwo (signedStretch (b.scale d)) := by
  obtain ⟨C, N, bound⟩ := growth
  refine ⟨C * d * d, N, fun s hs => ?_⟩
  rw [stretch_of_scale]
  have large : N ≤ s * d := Nat.le_trans hs (Nat.le_mul_of_pos_right s hd)
  have := bound (s * d) large
  have same : C * (s * d) * (s * d) = C * d * d * s * s := by ac_rfl
  omega

/-! ## Non-collinear integral hives -/

/-- Three integral hives at scale `d` whose differences have a nonzero 2×2
    minor: the integral hives at that scale do not all lie on one line. -/
def SpreadAt (n : Nat) (h : Height) (d : Nat) : Prop :=
  ∃ (a b c : Fiber n h d) (p q : Pt),
    determinant (difference b.val a.val) (difference c.val a.val) p q ≠ 0

theorem lift_of_spread {n : Nat} {h : Height} {d : Nat} (hd : 0 < d)
    (spread : SpreadAt n h d) : Nonempty (HiveTriangleLift n h d) := by
  obtain ⟨a, b, c, p, q, nz⟩ := spread
  by_cases pos : 0 < determinant (difference b.val a.val) (difference c.val a.val) p q
  · exact ⟨⟨hd, a, b, c, p, q, pos⟩⟩
  · refine ⟨⟨hd, a, b, c, q, p, ?_⟩⟩
    simp only [determinant] at nz pos ⊢
    omega

/-! ## The Pick law -/

/-- Pure arithmetic: a quadratic numerator normalised at zero, with the values
    `c` at one and `k` at minus one, is the Pick polynomial. -/
theorem pick_identity {D Q L K c k F x : Int} (hD : 0 < D)
    (atZero : K = D) (atOne : Q + L + K = D * c) (atNegOne : Q - L + K = D * k)
    (law : Q * (x * x) + L * x + K = D * F) :
    2 * F = (c + k - 2) * (x * x) + (c - k) * x + 2 := by
  have hq : 2 * Q = D * (c + k - 2) := by
    rw [Int.mul_sub, Int.mul_add]
    omega
  have hl : 2 * L = D * (c - k) := by
    rw [Int.mul_sub]
    omega
  have scaled : D * (2 * F) = D * ((c + k - 2) * (x * x) + (c - k) * x + 2) := by
    calc D * (2 * F) = 2 * (D * F) := Int.mul_left_comm D 2 F
      _ = 2 * (Q * (x * x) + L * x + K) := by rw [law]
      _ = (2 * Q) * (x * x) + (2 * L) * x + 2 * K := by
          simp only [Int.mul_add, Int.mul_assoc]
      _ = (D * (c + k - 2)) * (x * x) + (D * (c - k)) * x + 2 * D := by
          rw [hq, hl, atZero]
      _ = D * ((c + k - 2) * (x * x) + (c - k) * x + 2) := by
          simp only [Int.mul_add, Int.mul_assoc]
          omega
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hD) scaled

/-- **Pick law for LR stretching** (rim form). -/
theorem pick_law_of_rim {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (spread : SpreadAt n h 1)
    (growth : GrowthAtMostTwo (signedStretch b)) :
    ∃ k : Nat, HasCount (InteriorLattice n h) k ∧ k ≤ signedMultiplicity b ∧
      2 ≤ signedMultiplicity b + k ∧
      ∀ t : Nat, 2 * (signedStretch b t : Int) =
        ((signedMultiplicity b : Int) + k - 2) * ((t : Int) * t) +
          ((signedMultiplicity b : Int) - k) * t + 2 := by
  obtain ⟨A⟩ := lift_of_spread (by decide) spread
  let model := littlewood_richardson_hives rim
  have plane := affine_dimension_two_of_eventual_quadratic_bound A model.hiveCount growth
  obtain ⟨tr⟩ := hive_planar_half_open_triangulation A plane
  obtain ⟨P, law, atZero⟩ := signed_lr_polynomiality_of_eventual rim A plane (signed_lr_eventual b)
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

/-- **Pick law for LR stretching.** Arbitrary rank, arbitrary base count. -/
theorem signed_lr_pick {n : Nat} (b : PartitionBoundary n)
    (spread : SpreadAt n (HiveLRArrays.boundaryHeight b) 1)
    (growth : GrowthAtMostTwo (signedStretch b)) :
    ∃ k : Nat, HasCount (InteriorLattice n (HiveLRArrays.boundaryHeight b)) k ∧
      k ≤ signedMultiplicity b ∧ 2 ≤ signedMultiplicity b + k ∧
      ∀ t : Nat, 2 * (signedStretch b t : Int) =
        ((signedMultiplicity b : Int) + k - 2) * ((t : Int) * t) +
          ((signedMultiplicity b : Int) - k) * t + 2 :=
  pick_law_of_rim (HiveLRArrays.boundaryHeight_rim b) spread growth

/-- Monomial positivity in natural numbers (rim form). -/
theorem monomial_positive_of_rim {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (spread : SpreadAt n h 1)
    (growth : GrowthAtMostTwo (signedStretch b)) :
    ∃ A B : Nat, ∀ t : Nat, 2 * signedStretch b t = A * (t * t) + B * t + 2 := by
  obtain ⟨k, _, inside, two, pick⟩ := pick_law_of_rim rim spread growth
  refine ⟨signedMultiplicity b + k - 2, signedMultiplicity b - k, fun t => ?_⟩
  have eq := pick t
  have castA : ((signedMultiplicity b + k - 2 : Nat) : Int) =
      (signedMultiplicity b : Int) + k - 2 := by omega
  have castB : ((signedMultiplicity b - k : Nat) : Int) =
      (signedMultiplicity b : Int) - k := by omega
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul, castA, castB]
  exact eq

/-- **Monomial positivity** in natural numbers: `f(t) = (A/2) t² + (B/2) t + 1`. -/
theorem signed_lr_monomial_positive {n : Nat} (b : PartitionBoundary n)
    (spread : SpreadAt n (HiveLRArrays.boundaryHeight b) 1)
    (growth : GrowthAtMostTwo (signedStretch b)) :
    ∃ A B : Nat, ∀ t : Nat, 2 * signedStretch b t = A * (t * t) + B * t + 2 :=
  monomial_positive_of_rim (HiveLRArrays.boundaryHeight_rim b) spread growth

/-- An integral hive at scale `d` is an integral hive of the dilated rim at scale one. -/
def toDilatedFiber {n : Nat} {h : Height} {d : Nat} (y : Fiber n h d) :
    Fiber n (scaled d h) 1 :=
  ⟨y.val, y.property.1, fun p hp => by
    rw [y.property.2 p hp]
    simp [scaled]⟩

theorem spread_dilate {n : Nat} {h : Height} {d : Nat} (spread : SpreadAt n h d) :
    SpreadAt n (scaled d h) 1 := by
  obtain ⟨a, b, c, p, q, nz⟩ := spread
  exact ⟨toDilatedFiber a, toDilatedFiber b, toDilatedFiber c, p, q, nz⟩

/-- **Pick law along the multiples of `d`.** -/
theorem pick_law_along_multiples {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) {d : Nat} (hd : 0 < d) (spread : SpreadAt n h d)
    (growth : GrowthAtMostTwo (signedStretch b)) :
    ∃ k : Nat, HasCount (InteriorLattice n (scaled d h)) k ∧ k ≤ signedStretch b d ∧
      2 ≤ signedStretch b d + k ∧
      ∀ s : Nat, 2 * (signedStretch b (s * d) : Int) =
        ((signedStretch b d : Int) + k - 2) * ((s : Int) * s) +
          ((signedStretch b d : Int) - k) * s + 2 := by
  obtain ⟨k, interior, inside, two, pick⟩ :=
    pick_law_of_rim (rim.scale d) (spread_dilate spread) (growth_of_scale b hd growth)
  have one : signedMultiplicity (b.scale d) = signedStretch b d := by
    rw [← stretch_at_one, stretch_of_scale, Nat.one_mul]
  rw [one] at inside two pick
  refine ⟨k, interior, inside, two, fun s => ?_⟩
  rw [← stretch_of_scale]
  exact pick s

/-! ## Eventual polynomials of quadratic growth -/

private theorem abs_cast_pow (x k : Nat) : ((x : Int) ^ k).natAbs = x ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Int.pow_succ, Nat.pow_succ, Int.natAbs_mul, ih, Int.natAbs_ofNat]

/-- A tail law and an eventual quadratic bound kill a leading coefficient of
    degree at least three. -/
theorem eventual_leading_zero {f : Nat → Nat} (C N M : Nat) (D c : Int)
    (cs : List Int) (degree : 3 ≤ cs.length)
    (growth : ∀ t : Nat, N ≤ t → f t ≤ C * t * t)
    (law : ∀ t : Nat, M ≤ t → evaluate (c :: cs) t = D * (f t : Int)) :
    c = 0 := by
  apply Classical.byContradiction
  intro nonzero
  let t := D.natAbs * C + coefficientMass cs + N + M + 1
  have positive : 0 < t := by omega
  have pastStart : N ≤ t := by omega
  have pastLaw : M ≤ t := by omega
  have nonzeroAbs : 1 ≤ c.natAbs := Int.natAbs_pos.mpr nonzero
  have front : c * (t : Int) ^ cs.length = evaluate (c :: cs) t - evaluate cs t := by
    rw [evaluate, Int.add_sub_cancel]
  have bound : t ^ cs.length ≤ (D.natAbs * C + coefficientMass cs) * t ^ (cs.length - 1) := by
    calc
      _ ≤ c.natAbs * t ^ cs.length := by
        simpa using Nat.mul_le_mul_right (t ^ cs.length) nonzeroAbs
      _ = (c * (t : Int) ^ cs.length).natAbs := by rw [Int.natAbs_mul, abs_cast_pow]
      _ ≤ (evaluate (c :: cs) t).natAbs + (evaluate cs t).natAbs := by
        rw [front]
        exact Int.natAbs_sub_le _ _
      _ ≤ (D.natAbs * C) * t ^ (cs.length - 1) +
            coefficientMass cs * t ^ (cs.length - 1) := by
        rw [law t pastLaw, Int.natAbs_mul, Int.natAbs_ofNat]
        apply Nat.add_le_add _ (evaluation_bound cs t positive)
        calc
          _ ≤ D.natAbs * (C * t * t) := Nat.mul_le_mul_left _ (growth t pastStart)
          _ = (D.natAbs * C) * t ^ 2 := by simp [Nat.pow_succ, Nat.mul_assoc]
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right positive (by omega))
      _ = _ := (Nat.add_mul _ _ _).symm
  have power : t ^ cs.length = t * t ^ (cs.length - 1) := by
    have exponent : cs.length - 1 + 1 = cs.length := by omega
    calc
      t ^ cs.length = t ^ (cs.length - 1 + 1) := congrArg (fun k : Nat => t ^ k) exponent.symm
      _ = _ := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [power] at bound
  have := Nat.le_of_mul_le_mul_right bound (Nat.pow_pos positive)
  omega

/-- Under an eventual quadratic bound, a tail law is a quadratic polynomial
    as a function on all integers. -/
theorem eventual_quadratic_form {f : Nat → Nat} (C N M : Nat) (D : Int) (cs : List Int)
    (growth : ∀ t : Nat, N ≤ t → f t ≤ C * t * t)
    (law : ∀ t : Nat, M ≤ t → evaluate cs t = D * (f t : Int)) :
    ∃ a b c : Int, ∀ x : Int, evaluate cs x = a * (x * x) + b * x + c := by
  induction cs with
  | nil => exact ⟨0, 0, 0, fun x => by simp [evaluate]⟩
  | cons c cs ih =>
      by_cases degree : 3 ≤ cs.length
      · have zero := eventual_leading_zero C N M D c cs degree growth law
        have tailLaw : ∀ t : Nat, M ≤ t → evaluate cs t = D * (f t : Int) := by
          intro t ht
          have := law t ht
          simpa only [evaluate, zero, Int.zero_mul, Int.zero_add] using this
        obtain ⟨a, b, c', form⟩ := ih tailLaw
        refine ⟨a, b, c', fun x => ?_⟩
        simp only [evaluate, zero, Int.zero_mul, Int.zero_add]
        exact form x
      · rcases cs with _ | ⟨b, cs⟩
        · exact ⟨0, 0, c, fun x => by simp [evaluate]⟩
        · rcases cs with _ | ⟨a, cs⟩
          · exact ⟨0, c, b, fun x => by simp [evaluate, Int.pow_succ, Int.pow_zero]⟩
          · rcases cs with _ | ⟨extra, cs⟩
            · exact ⟨c, b, a, fun x => by simp [evaluate, Int.pow_succ, Int.add_assoc]⟩
            · simp at degree

/-- Comparing a quadratic tail law along the multiples of `d` with a Pick law
    in the dilation parameter determines all three coefficients. -/
theorem coefficients_along_multiples {a b c D : Int} {A B d N : Nat}
    (tail : ∀ s : Nat, N ≤ s →
      2 * (a * (((s * d : Nat) : Int) * ((s * d : Nat) : Int)) + b * ((s * d : Nat) : Int) + c) =
        D * ((A : Int) * ((s : Int) * s) + B * s + 2)) :
    2 * (a * d * d) = D * A ∧ 2 * (b * d) = D * B ∧ c = D := by
  have polynomial : ∀ s : Nat, N ≤ s →
      2 * evaluate [a * d * d, b * d, c] s = D * evaluate [(A : Int), (B : Int), 2] s := by
    intro s hs
    have := tail s hs
    simp only [evaluate, List.length_cons, List.length_nil, Int.pow_succ, Int.pow_zero,
      Int.one_mul, Int.mul_one, Int.add_zero, Int.natCast_mul] at this ⊢
    have reorder1 : a * ((s : Int) * d * ((s : Int) * d)) = a * d * d * ((s : Int) * s) := by
      ac_rfl
    have reorder2 : b * ((s : Int) * d) = b * d * s := by ac_rfl
    rw [reorder1, reorder2] at this
    simpa only [Int.add_assoc] using this
  have identity := fun x => cross_mul_eq_of_eventual polynomial x
  have at0 := identity 0
  have at1 := identity 1
  have atm := identity (-1)
  simp only [evaluate, List.length_cons, List.length_nil, Int.pow_succ, Int.pow_zero,
    Int.one_mul, Int.mul_one, Int.add_zero, Int.mul_zero, Int.zero_add, Int.mul_neg,
    Int.neg_mul, Int.neg_neg, Int.mul_add] at at0 at1 atm
  refine ⟨by omega, by omega, by omega⟩

/-- **Dilation transfer.** If some dilate `b.scale d` has non-collinear integral
    hives at its scale one and `f = signedStretch b` grows at most
    quadratically, every rational polynomial agreeing with `f` on a tail is
    `A/(2d²) x² + B/(2d) x + 1` with natural `A` and `B`. -/
theorem eventual_law_of_spread_at {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) {d : Nat} (hd : 0 < d) (spread : SpreadAt n h d)
    (growth : GrowthAtMostTwo (signedStretch b)) :
    ∃ A B : Nat, (∀ s : Nat, 2 * signedStretch b (s * d) = A * (s * s) + B * s + 2) ∧
      ∀ (D : Int) (cs : List Int) (M : Nat), 0 < D →
        (∀ t : Nat, M ≤ t → evaluate cs t = D * (signedStretch b t : Int)) →
        ∃ a b' c : Int, (∀ x : Int, evaluate cs x = a * (x * x) + b' * x + c) ∧
          2 * (a * d * d) = D * A ∧ 2 * (b' * d) = D * B ∧ c = D := by
  obtain ⟨A, B, pick⟩ :=
    monomial_positive_of_rim (rim.scale d) (spread_dilate spread) (growth_of_scale b hd growth)
  have alongMultiples (s : Nat) : 2 * signedStretch b (s * d) = A * (s * s) + B * s + 2 := by
    rw [← stretch_of_scale]
    exact pick s
  refine ⟨A, B, alongMultiples, fun D cs M _ law => ?_⟩
  obtain ⟨C, N, bound⟩ := growth
  obtain ⟨a, b', c, form⟩ := eventual_quadratic_form C N M D cs bound law
  refine ⟨a, b', c, form, coefficients_along_multiples (N := M) (fun s hs => ?_)⟩
  have large : M ≤ s * d := Nat.le_trans hs (Nat.le_mul_of_pos_right s hd)
  have value := law (s * d) large
  rw [form] at value
  rw [value]
  have doubled : 2 * (signedStretch b (s * d) : Int) =
      (A : Int) * ((s : Int) * s) + B * s + 2 := by
    have := alongMultiples s
    exact_mod_cast this
  rw [Int.mul_left_comm, doubled]

/-- **KTT monomial positivity under quadratic growth, via a dilate.** The
    eventual LR stretching polynomial (it exists by `signed_lr_eventual`) has
    nonnegative monomial coefficients and constant term one. -/
theorem signed_lr_eventual_positive_of_spread_at {n : Nat} (b : PartitionBoundary n)
    {d : Nat} (hd : 0 < d) (spread : SpreadAt n (HiveLRArrays.boundaryHeight b) d)
    (growth : GrowthAtMostTwo (signedStretch b)) :
    ∃ (D a b' c : Int) (M : Nat), 0 < D ∧
      (∀ t : Nat, M ≤ t → a * ((t : Int) * t) + b' * t + c = D * (signedStretch b t : Int)) ∧
      0 ≤ a ∧ 0 ≤ b' ∧ c = D := by
  obtain ⟨A, B, _, every⟩ :=
    eventual_law_of_spread_at (HiveLRArrays.boundaryHeight_rim b) hd spread growth
  obtain ⟨D, Dpos, cs, M, law⟩ := signed_lr_eventual b
  obtain ⟨a, b', c, form, ha, hb, hc⟩ := every D cs M Dpos law
  refine ⟨D, a, b', c, M, Dpos, fun t ht => by rw [← form]; exact law t ht, ?_, ?_, hc⟩
  · apply Classical.byContradiction
    intro neg
    have dpos : (0 : Int) < d := by omega
    have : a * d * d < 0 :=
      Int.mul_neg_of_neg_of_pos (Int.mul_neg_of_neg_of_pos (by omega) dpos) dpos
    have : (0 : Int) ≤ D * A := Int.mul_nonneg (Int.le_of_lt Dpos) (by omega)
    omega
  · apply Classical.byContradiction
    intro neg
    have dpos : (0 : Int) < d := by omega
    have : b' * d < 0 := Int.mul_neg_of_neg_of_pos (by omega) dpos
    have : (0 : Int) ≤ D * B := Int.mul_nonneg (Int.le_of_lt Dpos) (by omega)
    omega

end AllCPositivity

#print axioms AllCPositivity.count_le_of_injection
#print axioms AllCPositivity.stretch_of_scale
#print axioms AllCPositivity.growth_of_scale
#print axioms AllCPositivity.lift_of_spread
#print axioms AllCPositivity.pick_identity
#print axioms AllCPositivity.pick_law_of_rim
#print axioms AllCPositivity.signed_lr_pick
#print axioms AllCPositivity.signed_lr_monomial_positive
#print axioms AllCPositivity.spread_dilate
#print axioms AllCPositivity.pick_law_along_multiples
#print axioms AllCPositivity.eventual_leading_zero
#print axioms AllCPositivity.eventual_quadratic_form
#print axioms AllCPositivity.coefficients_along_multiples
#print axioms AllCPositivity.eventual_law_of_spread_at
#print axioms AllCPositivity.signed_lr_eventual_positive_of_spread_at
