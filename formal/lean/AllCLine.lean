import AllCSumset

namespace AllCPositivity
open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR EhrhartCells PolynomialGrowth HiveLRArrays

/- An endpoint of an integral line of hives remains an endpoint after scaling.
   The argument uses the secure-cycle graph, not period collapse. -/
private theorem straight {n h t} (flat : ¬ SpreadAt n h t)
    (a b c : Fiber n h t) : HiveThree.Collinear a.val b.val c.val := by
  intro p q
  have eq : determinant (difference b.val a.val) (difference c.val a.val) p q = 0 :=
    Classical.byContradiction fun nz => flat ⟨a,b,c,p,q,nz⟩
  exact Int.sub_eq_zero.mp eq

private theorem unitStep {n} (v w : Cycle n) {k : Int}
    (eq : w.increment = fun p => k * v.increment p) : k = 1 ∨ k = -1 := by
  obtain ⟨e, _, _, unit⟩ := w.increment_primitive
  have jump : k * (v.increment e.dst - v.increment e.src) = 1 ∨
      k * (v.increment e.dst - v.increment e.src) = -1 := by
    simpa only [eq, Int.mul_sub] using unit
  have absEq : k.natAbs * (v.increment e.dst - v.increment e.src).natAbs = 1 := by
    rcases jump with jump | jump <;>
      simpa only [Int.natAbs_mul] using congrArg Int.natAbs jump
  have absOne : k.natAbs = 1 := Nat.eq_one_of_dvd_one ⟨_, absEq.symm⟩
  exact Int.natAbs_eq_iff.mp absOne

theorem flat_secure_pair {n h} (flat : ¬ SpreadAt n h 1)
    (x : Fiber n h 1) (a b : Cycle n) (sa : Secure x.val a) (sb : Secure x.val b) :
    a = b ∨ a = b.rev := by
  obtain ⟨y,ey⟩ := (secure_iff_fiber_neighbor x a).mp sa
  obtain ⟨z,ez⟩ := (secure_iff_fiber_neighbor x b).mp sb
  obtain ⟨k,hk⟩ := HiveThree.integral_line_coordinate b ez (straight flat x z y)
  have eq : a.increment = fun p => k * b.increment p := by
    funext p
    have ep := congrFun (ey.symm.trans hk) p
    omega
  rcases unitStep b a eq with e | e
  · exact Or.inl (Cycle.increment_injective (by simpa only [e, Int.one_mul] using eq))
  · exact Or.inr (Cycle.increment_injective (by
      rw [b.increment_rev]
      simpa only [e, Int.neg_one_mul] using eq))

private theorem descend {n h t} (ft : 0 < t) (flat : ¬ SpreadAt n h 1)
    (x : Fiber n h 1) (v : Cycle n) (sec : Secure (scaled t x.val) v) :
    Secure x.val v := by
  exact preserving_secure x.property.1 (flat_secure_pair flat x)
    ((preserving_scaled_iff ft v).mp (secure_preserving sec))

private theorem lineProjection {n h t} {v : Cycle n} {e : Segment}
    (unit : diff v.increment e = 1 ∨ diff v.increment e = -1)
    {a b : Fiber n h t} (edge : b.val = fun p => a.val p + v.increment p)
    (flat : ¬ SpreadAt n h t) :
    (∀ x y : Fiber n h t, diff x.val e = diff y.val e → x = y) ∧
    (∀ x y : Fiber n h t, SecureStep x y →
      diff y.val e = diff x.val e + 1 ∨ diff y.val e = diff x.val e - 1) := by
  have repr (x y : Fiber n h t) : ∃ k : Int,
      y.val = (fun p => x.val p + k * v.increment p) ∧
      diff y.val e = diff x.val e + k * diff v.increment e := by
    obtain ⟨i,hi⟩ := HiveThree.integral_line_coordinate v edge (straight flat a b x)
    obtain ⟨j,hj⟩ := HiveThree.integral_line_coordinate v edge (straight flat a b y)
    have eq : y.val = (fun p => x.val p + (j-i) * v.increment p) := by
      rw [hi, hj]
      funext p
      simp only [Int.sub_mul]
      omega
    refine ⟨j-i, eq, ?_⟩
    rw [eq]
    simp only [diff, Int.mul_sub]
    omega
  constructor
  · intro x y he
    obtain ⟨k, eq, hk⟩ := repr x y
    have zero : k = 0 := by
      rcases unit with u | u <;> rw [u] at hk <;> omega
    exact Subtype.ext (by simpa only [zero, Int.zero_mul, Int.add_zero] using eq.symm)
  · rintro x y ⟨w, hw⟩
    obtain ⟨k, eq, hk⟩ := repr x y
    have step : w.increment = fun p => k * v.increment p := by
      funext p
      have ep := congrFun (hw.symm.trans eq) p
      omega
    rcases unitStep v w step with ek | ek <;> rw [ek] at hk <;> omega

private theorem along {V : Type} {R : V → V → Prop} {x y : V} (walk : Walk R x y)
    {P : V → Prop} (closed : ∀ {a b}, R a b → P a → P b) (start : P x) : P y := by
  induction walk with
  | nil => exact start
  | cons edge _ ih => exact ih (closed edge start)

private theorem width {n h} {c : Nat} (count : HasCount (Fiber n h 1) c)
    (conn : FullConnected n h 1) (e : Segment)
    (jump : ∀ x y : Fiber n h 1, SecureStep x y →
      diff y.val e = diff x.val e + 1 ∨ diff y.val e = diff x.val e - 1)
    (l r : Fiber n h 1) (le : diff l.val e ≤ diff r.val e) :
    diff r.val e - diff l.val e ≤ ((c-1 : Nat) : Int) := by
  let d := (diff r.val e - diff l.val e).toNat
  have hits (i : Fin (d+1)) : ∃ z : Fiber n h 1, diff z.val e = diff l.val e + i.val := by
    obtain ⟨walk⟩ := conn l r
    apply Classical.byContradiction
    intro miss
    have gap (z : Fiber n h 1) : diff z.val e ≠ diff l.val e + i.val :=
      fun he => miss ⟨z, he⟩
    have hi := i.isLt
    dsimp only [d] at hi
    have bad : diff r.val e < diff l.val e + i.val := by
      apply along walk (P := fun z => diff z.val e < diff l.val e + i.val)
      · intro x y step hx
        have := jump x y step
        have := gap y
        omega
      · have := gap l
        omega
    omega
  let code := fun i => Classical.choose (hits i)
  have inj : ∀ ⦃i j⦄, code i = code j → i = j := by
    intro i j eq
    have a : diff (code i).val e = diff l.val e + i.val := Classical.choose_spec (hits i)
    have b : diff (code j).val e = diff l.val e + j.val := Classical.choose_spec (hits j)
    rw [eq] at a
    apply Fin.ext
    omega
  have bd := count_le_of_injection code inj (fin_count _) count
  dsimp only [d] at bd
  omega

private def dil {n h} (t : Nat) (x : Fiber n h 1) : Fiber n h t :=
  scaleHive t x t (by omega)

private theorem dil_diff {n h t} (x : Fiber n h 1) (e : Segment) :
    diff (dil t x).val e = (t : Int) * diff x.val e := by
  simp only [diff,dil,scaleHive, Int.mul_sub]

private theorem endpointStep {n h t} (ht : 0 < t) (flat : ¬ SpreadAt n h 1)
    (x : Fiber n h 1) (y : Fiber n h t) (edge : SecureStep (dil t x) y) (e : Segment) :
    ∃ z : Fiber n h 1,
      diff y.val e - diff (dil t x).val e = diff z.val e - diff x.val e := by
  obtain ⟨v,hv⟩ := edge
  have sec := (secure_iff_fiber_neighbor (dil t x) v).mpr ⟨y,hv⟩
  obtain ⟨z,hz⟩ := (secure_iff_fiber_neighbor x v).mp (descend ht flat x v sec)
  refine ⟨z, ?_⟩
  rw [hv,hz]
  simp only [diff]
  omega

/-- At any positive scale at which the hives are collinear, a nonempty
    collinear base of size c gives at most t(c-1)+1 points. -/
theorem flat_scale_upper {n h t c k} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (ht : 0 < t) (flat : ¬ SpreadAt n h 1)
    (flatT : ¬ SpreadAt n h t) (cnt : HasCount (Fiber n h 1) c)
    (cntT : HasCount (Fiber n h t) k) (x : Fiber n h 1) :
    k ≤ (c-1) * t + 1 := by
  have conn := fullConnected_all_scales_of_BI HiveAlgorithm3.biConnected rim
  by_cases move : ∃ y : Fiber n h t, SecureStep (dil t x) y
  · obtain ⟨y, v, hv⟩ := move
    have sec := (secure_iff_fiber_neighbor (dil t x) v).mpr ⟨y,hv⟩
    obtain ⟨z, hz⟩ := (secure_iff_fiber_neighbor x v).mp (descend ht flat x v sec)
    obtain ⟨e, _, _, u⟩ := v.increment_primitive
    obtain ⟨inj, jump⟩ := lineProjection (e := e) u (a := dil t x) (b := y) hv flatT
    have jump1 := (lineProjection (e := e) u (a := x) (b := z) hz flat).2
    obtain ⟨l, low⟩ := exists_min_of_count cnt x (fun p => diff p.val e)
    obtain ⟨r, high⟩ := exists_min_of_count cnt x (fun p => -diff p.val e)
    have span := width cnt (conn 1) e jump1 l r (low r)
    have bounds (w : Fiber n h t) :
        diff (dil t l).val e ≤ diff w.val e ∧ diff w.val e ≤ diff (dil t r).val e := by
      obtain ⟨walk⟩ := conn t (dil t l) w
      apply along walk (P := fun a => diff (dil t l).val e ≤ diff a.val e ∧
        diff a.val e ≤ diff (dil t r).val e)
      · intro a d step ha
        have j := jump a d step
        constructor
        · by_cases eq : diff a.val e = diff (dil t l).val e
          · have same := inj a (dil t l) eq
            subst a
            obtain ⟨p,hp⟩ := endpointStep ht flat l d step e
            have := low p
            omega
          · omega
        · by_cases eq : diff a.val e = diff (dil t r).val e
          · have same := inj a (dil t r) eq
            subst a
            obtain ⟨p,hp⟩ := endpointStep ht flat r d step e
            have := high p
            omega
          · omega
      · exact ⟨Int.le_refl _, by
          rw [dil_diff, dil_diff]
          exact Int.mul_le_mul_of_nonneg_left (low r) (by omega)⟩
    have wd : diff (dil t r).val e - diff (dil t l).val e ≤ (((c-1)*t : Nat) : Int) := by
      rw [dil_diff, dil_diff, ← Int.mul_sub, Int.natCast_mul, Int.mul_comm _ (t : Int)]
      exact Int.mul_le_mul_of_nonneg_left span (by omega)
    let code : Fiber n h t → Fin ((c-1)*t+1) := fun w =>
      ⟨(diff w.val e - diff (dil t l).val e).toNat, by have := bounds w; omega⟩
    have uniq : ∀ ⦃a d⦄, code a = code d → a = d := by
      intro a d eq
      have he := congrArg Fin.val eq
      dsimp only [code] at he
      have := bounds a
      have := bounds d
      exact inj a d (by omega)
    exact count_le_of_injection code uniq cntT (fin_count _)
  · have only (a : Fiber n h t) : dil t x = a := by
      obtain ⟨walk⟩ := conn t (dil t x) a
      cases walk with
      | nil => rfl
      | cons edge _ => exact False.elim (move ⟨_,edge⟩)
    have single : ∀ ⦃a d : Fiber n h t⦄, (fun _ => (0 : Fin 1)) a = (fun _ => (0 : Fin 1)) d →
        a = d := fun a d _ => (only a).symm.trans (only d)
    have := count_le_of_injection (fun _ => (0 : Fin 1)) single cntT (fin_count 1)
    omega

/-- The collinear law in arbitrary rank. No polynomiality, asymptotic
    statement or growth bound is assumed. -/
theorem signed_collinear_law {n : Nat} (b : PartitionBoundary n)
    (base : 1 ≤ signedMultiplicity b)
    (flat : ∀ d : Nat, 0 < d → ¬ SpreadAt n (HiveLRArrays.boundaryHeight b) d)
    (t : Nat) : signedStretch b t = (signedMultiplicity b - 1) * t + 1 := by
  apply Nat.le_antisymm _ (collinear_lower b base flat t)
  let rim := HiveLRArrays.boundaryHeight_rim b
  let model := littlewood_richardson_hives rim
  by_cases ht : 0 < t
  · have cnt : HasCount (Fiber n (HiveLRArrays.boundaryHeight b) 1) (signedMultiplicity b) := by
      have counted : HasCount (Fiber n (HiveLRArrays.boundaryHeight b) 1)
          (signedStretch b 1) := model.hiveCount 1
      rwa [stretch_at_one] at counted
    have nonempty : Nonempty (Fiber n (HiveLRArrays.boundaryHeight b) 1) := by
      obtain ⟨xs, _, _, len⟩ := cnt
      cases xs with
      | nil => simp at len; omega
      | cons x _ => exact ⟨x⟩
    exact flat_scale_upper rim ht (flat 1 (by decide)) (flat t ht) cnt (model.hiveCount t)
      (Classical.choice nonempty)
  · have ht0 : t = 0 := by omega
    rw [ht0, signed_lr_stretch_zero rim, Nat.mul_zero]
    decide

/-- Monomial positivity under growth at most quadratic, for every positive
    base multiplicity. There is no separate polynomiality hypothesis. -/
theorem signed_lr_monomials_of_quadratic_growth {n : Nat} (b : PartitionBoundary n)
    (base : 1 ≤ signedMultiplicity b) (growth : GrowthAtMostTwo (signedStretch b)) :
    ∃ A B : Nat, ∀ t : Nat, 2 * signedStretch b t = A * (t * t) + B * t + 2 := by
  rcases signed_lr_monomials_or_slope_excess b base growth with done | ⟨flat, _⟩
  · exact done
  · refine ⟨0, 2 * (signedMultiplicity b - 1), fun t => ?_⟩
    rw [signed_collinear_law b base flat t, Nat.zero_mul, Nat.zero_add, Nat.mul_assoc,
      Nat.mul_add, Nat.mul_one]


/-- Restricted fixed-multiplicity finiteness. For fixed positive c there are
    at most 2c-1 functions in this class, uniformly over ranks and boundaries.
    The index i is the doubled quadratic coefficient. -/
theorem signed_lr_finite_of_quadratic_growth {n c : Nat} (b : PartitionBoundary n)
    (hc : 1 ≤ c) (value : signedMultiplicity b = c)
    (growth : GrowthAtMostTwo (signedStretch b)) :
    ∃ i : Fin (2*c-1), ∀ t : Nat,
      2 * signedStretch b t = i.val * (t*t) + (2*c-2-i.val) * t + 2 := by
  obtain ⟨A,B,law⟩ := signed_lr_monomials_of_quadratic_growth b (by omega) growth
  have one := law 1
  rw [stretch_at_one, value, Nat.mul_one, Nat.mul_one] at one
  refine ⟨⟨A, by omega⟩, fun t => ?_⟩
  have eq : 2*c-2-A = B := by omega
  change 2 * signedStretch b t = A * (t*t) + (2*c-2-A) * t + 2
  rw [eq, law]

end AllCPositivity
#print axioms AllCPositivity.flat_scale_upper
#print axioms AllCPositivity.signed_collinear_law
#print axioms AllCPositivity.signed_lr_monomials_of_quadratic_growth
#print axioms AllCPositivity.signed_lr_finite_of_quadratic_growth
