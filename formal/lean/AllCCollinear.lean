import AllCPositivity

/-!
# The collinear case and KTT positivity under quadratic growth

If no three integral hives at a scale `t` have a nonzero 2×2 minor (the hives
at that scale are collinear), one entry of the associated LR row array is an
injective coordinate on them. Its values lie in `[0, t·ν₁]`, so at most
`t·ν₁ + 1` hives exist at that scale. If this happens at every positive scale,
the stretch grows linearly and every eventual quadratic law has vanishing
quadratic and nonnegative linear coefficient.

Combined with the Pick law of `AllCPositivity`, this gives:

* `signed_lr_eventual_signs` : for every LR boundary of arbitrary rank whose
  stretch grows at most quadratically, every rational polynomial agreeing with
  the stretch on a tail has nonnegative `t²` and `t` coefficients, and constant
  term one whenever the integral hives are not collinear at some scale.
* `signed_lr_positive_of_polynomial` : if moreover the stretch agrees with one
  rational polynomial at every scale (classical LR polynomiality, used here as
  an explicit hypothesis), that polynomial has nonnegative monomial
  coefficients and constant term one. No hypothesis on the base count.
-/

namespace AllCPositivity

open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR EhrhartCells PolynomialGrowth HiveLRArrays

/-! ## Collinear fibers -/

theorem four_point {u w : Height} {p0 : Pt}
    (minor : ∀ q, u p0 * w q = w p0 * u q) (P1 P2 P3 P4 : Pt) :
    u p0 * ((w P1 - w P2) - (w P3 - w P4)) = w p0 * ((u P1 - u P2) - (u P3 - u P4)) := by
  simp only [Int.mul_sub, minor]

theorem mixed_labels_sub (y z : Height) (r s : Nat) :
    mixed (labels y) r s - mixed (labels z) r s = mixed (labels (difference y z)) r s := by
  simp only [mixed, letterStep, labels, difference]
  omega

theorem mixed_collinear {u w : Height} {p0 : Pt}
    (minor : ∀ q, u p0 * w q = w p0 * u q) (r s : Nat) :
    u p0 * mixed (labels w) r s = w p0 * mixed (labels u) r s := by
  simp only [mixed, letterStep, labels]
  exact four_point minor _ _ _ _

private theorem total_nonneg {f : Nat → Int} {n : Nat}
    (nonnegative : ∀ k, k < n → 0 ≤ f k) : 0 ≤ HiveLocal.Primitive.total n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    exact Int.add_nonneg (ih (fun k hk => nonnegative k (by omega))) (nonnegative n (by omega))

private theorem entry_le_total {f : Nat → Int} {n k : Nat} (bound : k < n)
    (nonnegative : ∀ j, j < n → 0 ≤ f j) : f k ≤ HiveLocal.Primitive.total n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    have last := nonnegative n (by omega)
    rw [HiveLocal.Primitive.total]
    by_cases same : k = n
    · subst k
      have pre := total_nonneg (n := n) (fun j hj => nonnegative j (by omega))
      omega
    · have pre := ih (by omega) (fun j hj => nonnegative j (by omega))
      omega

theorem atIndex_nonneg {n : Nat} (p : Partition n) (k : Nat) : 0 ≤ p.atIndex k := by
  unfold Partition.atIndex
  split <;> omega

theorem atIndex_le_first {n : Nat} (p : Partition n) (k : Nat) :
    p.atIndex k ≤ p.atIndex 0 := by
  unfold Partition.atIndex
  by_cases hk : k < n
  · have h0 : 0 < n := by omega
    simp only [hk, h0, dite_true]
    have := p.decreasing ⟨0, h0⟩ ⟨k, hk⟩ (Nat.zero_le k)
    omega
  · simp only [hk, dite_false]
    split <;> omega

/-- Every LR array entry at scale `t` lies in `[0, t·ν₁]`. -/
theorem entry_range {n t : Nat} {b : PartitionBoundary n} (a : RowArray (b.scale t))
    (r s : Nat) : 0 ≤ a.entry r s ∧ a.entry r s ≤ (t : Int) * b.nu.atIndex 0 := by
  refine ⟨a.nonnegative r s, ?_⟩
  have first : (t : Int) * b.nu.atIndex r ≤ (t : Int) * b.nu.atIndex 0 :=
    Int.mul_le_mul_of_nonneg_left (atIndex_le_first b.nu r) (by omega)
  have firstPos : 0 ≤ (t : Int) * b.nu.atIndex 0 :=
    Int.mul_nonneg (by omega) (atIndex_nonneg b.nu 0)
  by_cases hr : r < n
  · by_cases hs : s < n
    · have row := a.rowSum r hr
      have lam := atIndex_nonneg (b.scale t).lambda r
      have le : a.entry r s ≤ rowPrefix a.entry r n :=
        entry_le_total hs (fun j _ => a.nonnegative r j)
      have nu : (b.scale t).nu.atIndex r = (t : Int) * b.nu.atIndex r :=
        Partition.atIndex_scale t b.nu r
      omega
    · rw [a.outside r s (Or.inr (by omega))]
      exact firstPos
  · rw [a.outside r s (Or.inl (by omega))]
    exact firstPos

/-- **Collinear count bound.** If the integral hives at scale `t` are collinear,
    there are at most `t·ν₁ + 1` of them. -/
theorem flat_count_le {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) {t k : Nat} (flat : ¬ SpreadAt n h t)
    (count : HasCount (Fiber n h t) k) :
    k ≤ t * (b.nu.atIndex 0).natAbs + 1 := by
  have nuAbs : ((b.nu.atIndex 0).natAbs : Int) = b.nu.atIndex 0 :=
    Int.natAbs_of_nonneg (atIndex_nonneg b.nu 0)
  have prodCast : (t : Int) * ((b.nu.atIndex 0).natAbs : Int) = (t : Int) * b.nu.atIndex 0 := by
    rw [nuAbs]
  by_cases two : ∃ y1 y2 : Fiber n h t, y1 ≠ y2
  · obtain ⟨y1, y2, ne⟩ := two
    have arrays : fromHive rim y1 ≠ fromHive rim y2 := fun eq => ne (by
      rw [← toHive_fromHive rim y1, ← toHive_fromHive rim y2, eq])
    obtain ⟨r, s, differ⟩ : ∃ r s, (fromHive rim y1).entry r s ≠ (fromHive rim y2).entry r s :=
      Classical.byContradiction fun none => arrays (RowArray.ext (funext fun r => funext fun s =>
        Classical.byContradiction fun d => none ⟨r, s, d⟩))
    have hr : r < n := Classical.byContradiction fun hr => differ (by
      rw [(fromHive rim y1).outside r s (Or.inl (by omega)),
        (fromHive rim y2).outside r s (Or.inl (by omega))])
    obtain ⟨p0, hp0⟩ : ∃ p0, difference y2.val y1.val p0 ≠ 0 :=
      Classical.byContradiction fun none => ne (Subtype.ext (funext fun p => by
        have zero : difference y2.val y1.val p = 0 :=
          Classical.byContradiction fun nz => none ⟨p, nz⟩
        simp only [difference] at zero
        omega))
    have minorOf (y : Fiber n h t) (q : Pt) :
        difference y2.val y1.val p0 * difference y.val y1.val q =
          difference y.val y1.val p0 * difference y2.val y1.val q := by
      have zero : determinant (difference y2.val y1.val) (difference y.val y1.val) p0 q = 0 :=
        Classical.byContradiction fun nz => flat ⟨y1, y2, y, p0, q, nz⟩
      simp only [determinant] at zero
      rw [Int.mul_comm (difference y.val y1.val p0)]
      omega
    have entryOf (y : Fiber n h t) : (fromHive rim y).entry r s = mixed (labels y.val) r s :=
      fromHive_entry rim y hr
    have key (y : Fiber n h t) :
        difference y2.val y1.val p0 *
            ((fromHive rim y).entry r s - (fromHive rim y1).entry r s) =
          difference y.val y1.val p0 *
            ((fromHive rim y2).entry r s - (fromHive rim y1).entry r s) := by
      rw [entryOf, entryOf, entryOf, mixed_labels_sub, mixed_labels_sub]
      exact mixed_collinear (minorOf y) r s
    have delta : (fromHive rim y2).entry r s - (fromHive rim y1).entry r s ≠ 0 := by omega
    have injective (y y' : Fiber n h t)
        (same : (fromHive rim y).entry r s = (fromHive rim y').entry r s) : y = y' := by
      have ky := key y
      have ky' := key y'
      rw [same] at ky
      have p0eq : difference y.val y1.val p0 = difference y'.val y1.val p0 :=
        Int.eq_of_mul_eq_mul_right delta (ky.symm.trans ky')
      apply Subtype.ext
      funext q
      have mq := minorOf y q
      have mq' := minorOf y' q
      rw [p0eq, ← mq'] at mq
      have eqq := Int.eq_of_mul_eq_mul_left hp0 mq
      simp only [difference] at eqq
      omega
    let code : Fiber n h t → Fin (t * (b.nu.atIndex 0).natAbs + 1) := fun y =>
      ⟨((fromHive rim y).entry r s).natAbs, by
        obtain ⟨lo, hi⟩ := entry_range (fromHive rim y) r s
        have abs := Int.natAbs_of_nonneg lo
        have cast : (((t * (b.nu.atIndex 0).natAbs : Nat)) : Int) =
            (t : Int) * ((b.nu.atIndex 0).natAbs : Int) := Int.natCast_mul _ _
        omega⟩
    have codeInjective : ∀ ⦃x y⦄, code x = code y → x = y := by
      intro x y same
      have values := congrArg Fin.val same
      simp only [code] at values
      obtain ⟨lx, _⟩ := entry_range (fromHive rim x) r s
      obtain ⟨ly, _⟩ := entry_range (fromHive rim y) r s
      have ax := Int.natAbs_of_nonneg lx
      have ay := Int.natAbs_of_nonneg ly
      exact injective x y (by omega)
    exact count_le_of_injection code codeInjective count (fin_count _)
  · have single : ∀ ⦃x y : Fiber n h t⦄, (fun _ => (0 : Fin 1)) x = (fun _ => (0 : Fin 1)) y →
        x = y := fun x y _ =>
      Classical.byContradiction fun ne => two ⟨x, y, ne⟩
    have := count_le_of_injection (fun _ => (0 : Fin 1)) single count (fin_count 1)
    omega

/-- If the hives are collinear at every positive scale, the stretch is at most
    linear: `f(t) ≤ t·ν₁ + 1` for every `t`. -/
theorem flat_growth {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (flat : ∀ d : Nat, 0 < d → ¬ SpreadAt n h d) (t : Nat) :
    signedStretch b t ≤ t * (b.nu.atIndex 0).natAbs + 1 := by
  cases t with
  | zero =>
    rw [signed_lr_stretch_zero rim]
    omega
  | succ t =>
    exact flat_count_le rim (flat (t + 1) (by omega))
      ((littlewood_richardson_hives rim).hiveCount (t + 1))

/-! ## Eventual laws under linear growth -/

private theorem abs_cast_pow' (x k : Nat) : ((x : Int) ^ k).natAbs = x ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Int.pow_succ, Nat.pow_succ, Int.natAbs_mul, ih, Int.natAbs_ofNat]

/-- A tail law and an eventual bound `C·t^e` kill a leading coefficient of
    degree above `e`. -/
theorem eventual_leading_zero_pow {f : Nat → Nat} (C N M e : Nat) (D c : Int)
    (cs : List Int) (degree : e + 1 ≤ cs.length)
    (growth : ∀ t : Nat, N ≤ t → f t ≤ C * t ^ e)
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
      _ = (c * (t : Int) ^ cs.length).natAbs := by rw [Int.natAbs_mul, abs_cast_pow']
      _ ≤ (evaluate (c :: cs) t).natAbs + (evaluate cs t).natAbs := by
        rw [front]
        exact Int.natAbs_sub_le _ _
      _ ≤ (D.natAbs * C) * t ^ (cs.length - 1) +
            coefficientMass cs * t ^ (cs.length - 1) := by
        rw [law t pastLaw, Int.natAbs_mul, Int.natAbs_ofNat]
        apply Nat.add_le_add _ (evaluation_bound cs t positive)
        calc
          _ ≤ D.natAbs * (C * t ^ e) := Nat.mul_le_mul_left _ (growth t pastStart)
          _ = (D.natAbs * C) * t ^ e := (Nat.mul_assoc _ _ _).symm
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

/-- Under the bound `f(t) ≤ K t + 1`, a quadratic tail law has no quadratic
    term and a nonnegative linear term. -/
theorem linear_tail {f : Nat → Nat} {a b c D : Int} {K M : Nat} (hD : 0 < D)
    (law : ∀ t : Nat, M ≤ t → a * ((t : Int) * t) + b * t + c = D * (f t : Int))
    (bound : ∀ t : Nat, f t ≤ t * K + 1) : a = 0 ∧ 0 ≤ b := by
  have asList : ∀ t : Nat, M ≤ t → evaluate (a :: [b, c]) t = D * (f t : Int) := by
    intro t ht
    simp only [evaluate, List.length_cons, List.length_nil, Int.pow_succ, Int.pow_zero,
      Int.one_mul, Int.mul_one, Int.add_zero]
    rw [← law t ht, Int.add_assoc]
  have growth : ∀ t : Nat, 1 ≤ t → f t ≤ (K + 1) * t ^ 1 := by
    intro t ht
    have := bound t
    rw [Nat.pow_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm K t]
    omega
  have zero := eventual_leading_zero_pow (K + 1) 1 M 1 D a [b, c] (by simp) growth asList
  refine ⟨zero, ?_⟩
  apply Classical.byContradiction
  intro neg
  let t := c.natAbs + M + 1
  have value := law t (by omega)
  rw [zero, Int.zero_mul, Int.zero_add] at value
  have slope : b * (t : Int) ≤ (-1) * (t : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have nonneg : 0 ≤ D * (f t : Int) := Int.mul_nonneg (Int.le_of_lt hD) (by omega)
  have cabs := Int.le_natAbs (a := -c)
  rw [Int.natAbs_neg] at cabs
  omega

/-- The sign conclusion of the Pick relations along multiples of `d`. -/
theorem signs_of_relations {a b D : Int} {A B d : Nat} (hD : 0 < D) (hd : 0 < d)
    (ha : 2 * (a * d * d) = D * A) (hb : 2 * (b * d) = D * B) : 0 ≤ a ∧ 0 ≤ b := by
  have dpos : (0 : Int) < d := by omega
  constructor
  · apply Classical.byContradiction
    intro neg
    have : a * d * d < 0 :=
      Int.mul_neg_of_neg_of_pos (Int.mul_neg_of_neg_of_pos (by omega) dpos) dpos
    have : (0 : Int) ≤ D * A := Int.mul_nonneg (Int.le_of_lt hD) (by omega)
    omega
  · apply Classical.byContradiction
    intro neg
    have : b * d < 0 := Int.mul_neg_of_neg_of_pos (by omega) dpos
    have : (0 : Int) ≤ D * B := Int.mul_nonneg (Int.le_of_lt hD) (by omega)
    omega

/-! ## Main theorems -/

/-- **Signs of the eventual LR stretching polynomial under quadratic growth.**
    Arbitrary rank, arbitrary base count, no polynomiality hypothesis. Every
    rational polynomial agreeing with the stretch on a tail is a quadratic
    `a t² + b t + c` over `D` with `a ≥ 0` and `b ≥ 0`. Its constant term is
    one (`c = D`) whenever the integral hives are not collinear at some scale;
    otherwise the stretch is at most linear and `a = 0`. -/
theorem signed_lr_eventual_signs {n : Nat} {h : Height} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (growth : GrowthAtMostTwo (signedStretch b))
    (D : Int) (cs : List Int) (M : Nat) (hD : 0 < D)
    (law : ∀ t : Nat, M ≤ t → evaluate cs t = D * (signedStretch b t : Int)) :
    ∃ a b' c : Int, (∀ x : Int, evaluate cs x = a * (x * x) + b' * x + c) ∧
      0 ≤ a ∧ 0 ≤ b' ∧
      ((∃ d : Nat, 0 < d ∧ SpreadAt n h d) → c = D) ∧
      ((∀ d : Nat, 0 < d → ¬ SpreadAt n h d) →
        a = 0 ∧ ∀ t, signedStretch b t ≤ t * (b.nu.atIndex 0).natAbs + 1) := by
  by_cases spread : ∃ d : Nat, 0 < d ∧ SpreadAt n h d
  · obtain ⟨d, hd, sp⟩ := spread
    obtain ⟨A, B, _, every⟩ := eventual_law_of_spread_at rim hd sp growth
    obtain ⟨a, b', c, form, ha, hb, hc⟩ := every D cs M hD law
    obtain ⟨sa, sb⟩ := signs_of_relations hD hd ha hb
    exact ⟨a, b', c, form, sa, sb, fun _ => hc, fun flat => absurd sp (flat d hd)⟩
  · have flat : ∀ d : Nat, 0 < d → ¬ SpreadAt n h d := fun d hd sp => spread ⟨d, hd, sp⟩
    obtain ⟨C, N, bound⟩ := growth
    obtain ⟨a, b', c, form⟩ := eventual_quadratic_form C N M D cs bound law
    have tail : ∀ t : Nat, M ≤ t →
        a * ((t : Int) * t) + b' * t + c = D * (signedStretch b t : Int) := by
      intro t ht
      rw [← form]
      exact law t ht
    obtain ⟨za, sb⟩ := linear_tail hD tail (flat_growth rim flat)
    exact ⟨a, b', c, form, by omega, sb, fun ⟨d, hd, sp⟩ => absurd sp (flat d hd),
      fun _ => ⟨za, flat_growth rim flat⟩⟩

/-- **KTT monomial positivity under quadratic growth, for every base count.**
    Arbitrary rank. If the LR stretch grows at most quadratically and agrees
    with one rational polynomial at every scale `t ≥ 0`, then that polynomial
    is `(a t² + b t + D)/D` with `a ≥ 0` and `b ≥ 0`. -/
theorem signed_lr_positive_of_polynomial {n : Nat} (b : PartitionBoundary n)
    (growth : GrowthAtMostTwo (signedStretch b))
    (polynomial : RationalPolynomialLaw (signedStretch b)) :
    ∃ D a b' c : Int, 0 < D ∧
      (∀ t : Nat, a * ((t : Int) * t) + b' * t + c = D * (signedStretch b t : Int)) ∧
      0 ≤ a ∧ 0 ≤ b' ∧ c = D := by
  obtain ⟨D, hD, cs, law⟩ := polynomial
  obtain ⟨a, b', c, form, sa, sb, _, _⟩ :=
    signed_lr_eventual_signs (HiveLRArrays.boundaryHeight_rim b) growth D cs 0 hD
      (fun t _ => law t)
  have value (t : Nat) : a * ((t : Int) * t) + b' * t + c = D * (signedStretch b t : Int) := by
    rw [← form]
    exact law t
  have atZero := value 0
  rw [signed_lr_stretch_zero (HiveLRArrays.boundaryHeight_rim b)] at atZero
  simp only [Int.natCast_zero, Int.mul_zero, Int.zero_add, Int.natCast_one, Int.mul_one] at atZero
  exact ⟨D, a, b', c, hD, value, sa, sb, atZero⟩

/-- Natural-number form of the previous theorem: with the common denominator
    `D`, the stretch is `(A t² + B t + D)/D` for natural numbers `A`, `B`, `D`. -/
theorem signed_lr_monomials_of_polynomial {n : Nat} (b : PartitionBoundary n)
    (growth : GrowthAtMostTwo (signedStretch b))
    (polynomial : RationalPolynomialLaw (signedStretch b)) :
    ∃ D A B : Nat, 0 < D ∧
      ∀ t : Nat, A * (t * t) + B * t + D = D * signedStretch b t := by
  obtain ⟨D, a, b', c, hD, value, sa, sb, hc⟩ := signed_lr_positive_of_polynomial b growth polynomial
  refine ⟨D.toNat, a.toNat, b'.toNat, by omega, fun t => ?_⟩
  have v := value t
  have castD : ((D.toNat : Nat) : Int) = D := Int.toNat_of_nonneg (by omega)
  have castA : ((a.toNat : Nat) : Int) = a := Int.toNat_of_nonneg sa
  have castB : ((b'.toNat : Nat) : Int) = b' := Int.toNat_of_nonneg sb
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul, castD, castA, castB]
  rw [hc] at v
  exact v

end AllCPositivity

#print axioms AllCPositivity.mixed_collinear
#print axioms AllCPositivity.entry_range
#print axioms AllCPositivity.flat_count_le
#print axioms AllCPositivity.flat_growth
#print axioms AllCPositivity.eventual_leading_zero_pow
#print axioms AllCPositivity.linear_tail
#print axioms AllCPositivity.signs_of_relations
#print axioms AllCPositivity.signed_lr_eventual_signs
#print axioms AllCPositivity.signed_lr_positive_of_polynomial
#print axioms AllCPositivity.signed_lr_monomials_of_polynomial
