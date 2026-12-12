import AllCBounded

/-!
# Sumsets of collinear fibers: the linear tail law bounds the stretch from above

In the open third case of `signed_lr_trichotomy` the integral hives are
collinear at every positive scale. Adding a hive at scale `s` to a hive at
scale `t` gives a hive at scale `s + t`. On a collinear fiber, evaluation at a
suitable point is injective, so the usual sumset bound `|A + B| ≥ |A| + |B| - 1`
for finite sets of integers applies:

  `f(s) + f(t) ≤ f(s + t) + 1`  for all `s, t`  (`collinear_superadditive`).

Consequently every tail law `D f(t) = β t + γ` satisfies `γ ≤ D`, and the
linear law with constant term one, `D f(t) ≤ β t + D`, holds at **every**
scale (`signed_lr_trichotomy_refined`). The reverse inequality, which would
close the gap, still needs the interval description of the fiber.
-/

namespace AllCPositivity

open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR EhrhartCells PolynomialGrowth HiveLRArrays

/-- The sum of a hive at scale `s` and a hive at scale `t` is a hive at scale `s + t`. -/
def sumHive {n : Nat} {h : Height} {s t : Nat} (x : Fiber n h s) (y : Fiber n h t) :
    Fiber n h (s + t) :=
  ⟨fun p => x.val p + y.val p, fun e dom => by
      have h₁ := x.property.1 e dom
      have h₂ := y.property.1 e dom
      have expand : rh (fun p => x.val p + y.val p) e = rh x.val e + rh y.val e := by
        simp only [rh, slack]
        omega
      rw [expand]
      exact Int.add_nonneg h₁ h₂,
    fun p hp => by
      simp only [x.property.2 p hp, y.property.2 p hp, scaled]
      rw [Int.natCast_add, Int.add_mul]⟩

/-- `m·y` is a hive at scale `r = m·t`. -/
def scaleHive {n : Nat} {h : Height} {t : Nat} (m : Nat) (y : Fiber n h t) (r : Nat)
    (hr : r = m * t) : Fiber n h r :=
  ⟨fun p => (m : Int) * y.val p, fun e dom => by
      have h₁ := y.property.1 e dom
      have expand : rh (fun p => (m : Int) * y.val p) e = (m : Int) * rh y.val e := by
        (simp only [rh, slack, Int.mul_add, Int.mul_sub]) <;> omega
      rw [expand]
      exact Int.mul_nonneg (by omega) h₁,
    fun p hp => by
      subst hr
      simp only [y.property.2 p hp, scaled, Int.natCast_mul, Int.mul_assoc]⟩

/-- On a collinear fiber, if two hives differ at `p0`, then evaluation at `p0`
    is injective on the whole fiber. -/
theorem flat_eval_injective {n : Nat} {h : Height} {t : Nat} (flat : ¬ SpreadAt n h t)
    {y1 y2 : Fiber n h t} {p0 : Pt} (hp0 : y2.val p0 ≠ y1.val p0)
    {y y' : Fiber n h t} (same : y.val p0 = y'.val p0) : y = y' := by
  have minorOf (y : Fiber n h t) (q : Pt) :
      difference y2.val y1.val p0 * difference y.val y1.val q =
        difference y.val y1.val p0 * difference y2.val y1.val q := by
    have zero : determinant (difference y2.val y1.val) (difference y.val y1.val) p0 q = 0 :=
      Classical.byContradiction fun nz => flat ⟨y1, y2, y, p0, q, nz⟩
    simp only [determinant] at zero
    rw [Int.mul_comm (difference y.val y1.val p0)]
    omega
  have nz : difference y2.val y1.val p0 ≠ 0 := by
    simp only [difference]
    omega
  apply Subtype.ext
  funext q
  have mq := minorOf y q
  have mq' := minorOf y' q
  have p0eq : difference y.val y1.val p0 = difference y'.val y1.val p0 := by
    simp only [difference]
    omega
  rw [p0eq, ← mq'] at mq
  have eqq := Int.eq_of_mul_eq_mul_left nz mq
  simp only [difference] at eqq
  omega

/-- A point that separates two hives at scale `s` also separates the hives at
    scale `t`, provided the fiber at scale `s·t` is collinear. -/
theorem common_eval_injective {n : Nat} {h : Height} {s t : Nat} (hs : 0 < s) (ht : 0 < t)
    (flat : ¬ SpreadAt n h (s * t))
    {y1 y2 : Fiber n h s} {p0 : Pt} (hp0 : y2.val p0 ≠ y1.val p0)
    {z z' : Fiber n h t} (same : z.val p0 = z'.val p0) : z = z' := by
  let w1 := scaleHive t y1 (s * t) (Nat.mul_comm s t)
  let w2 := scaleHive t y2 (s * t) (Nat.mul_comm s t)
  let v := scaleHive s z (s * t) rfl
  let v' := scaleHive s z' (s * t) rfl
  have differ : w2.val p0 ≠ w1.val p0 := by
    simp only [w1, w2, scaleHive]
    intro eq
    exact hp0 (Int.eq_of_mul_eq_mul_left (by omega) eq)
  have eqv : v = v' := flat_eval_injective flat differ (by
    simp only [v, v', scaleHive]
    rw [same])
  apply Subtype.ext
  funext q
  have atQ := congrArg (fun w : Fiber n h (s * t) => w.val q) eqv
  simp only [v, v', scaleHive] at atQ
  exact Int.eq_of_mul_eq_mul_left (by omega) atQ

private theorem list_min {α : Type} (g : α → Int) :
    ∀ (x : α) (xs : List α), ∃ a ∈ x :: xs, ∀ b ∈ x :: xs, g a ≤ g b
  | x, [] => ⟨x, List.mem_cons_self, fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Int.le_refl _
      · simp at hb⟩
  | x, y :: ys => by
      obtain ⟨a, ha, least⟩ := list_min g y ys
      by_cases le : g x ≤ g a
      · refine ⟨x, List.mem_cons_self, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Int.le_refl _
        · exact Int.le_trans le (least b hb)
      · refine ⟨a, List.mem_cons_of_mem _ ha, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · exact least b hb

/-- A function on a nonempty finite type attains its minimum. -/
theorem exists_min_of_count {α : Type} {k : Nat} (count : HasCount α k) (x : α)
    (g : α → Int) : ∃ a, ∀ b, g a ≤ g b := by
  obtain ⟨xs, _, all, _⟩ := count
  match xs, all with
  | [], all => exact absurd (all x) (by simp)
  | y :: ys, all =>
    obtain ⟨a, _, least⟩ := list_min g y ys
    exact ⟨a, fun b => least b (all b)⟩

theorem count_pos_of_elem {α : Type} {k : Nat} (count : HasCount α k) (x : α) : 0 < k := by
  obtain ⟨xs, _, all, len⟩ := count
  match xs, all, len with
  | [], all, _ => exact absurd (all x) (by simp)
  | _ :: _, _, len => simp at len; omega

theorem sumCount {α β : Type} {a b : Nat}
    (left : HasCount α a) (right : HasCount β b) : HasCount (Sum α β) (a + b) := by
  obtain ⟨xs, xd, xc, xl⟩ := left
  obtain ⟨ys, yd, yc, yl⟩ := right
  refine ⟨xs.map Sum.inl ++ ys.map Sum.inr, ?_, ?_, by simp [xl, yl]⟩
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (xd.imp (fun ne eq => ne (Sum.inl.inj eq))),
      List.pairwise_map.mpr (yd.imp (fun ne eq => ne (Sum.inr.inj eq))), ?_⟩
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    nofun
  · intro z
    cases z with
    | inl x => exact List.mem_append_left _ (List.mem_map.mpr ⟨x, xc x, rfl⟩)
    | inr y => exact List.mem_append_right _ (List.mem_map.mpr ⟨y, yc y, rfl⟩)

theorem unit_count : HasCount Unit 1 :=
  ⟨[()], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x => by cases x; simp, rfl⟩

/-- **Sumset bound for collinear fibers.** If the fiber at scale `s·t` is
    collinear and the fibers at `s` and `t` are nonempty, then
    `f(s) + f(t) ≤ f(s + t) + 1`. -/
theorem collinear_sumset {n : Nat} {h : Height} {s t p q r : Nat} (hs : 0 < s) (ht : 0 < t)
    (flatST : ¬ SpreadAt n h (s * t))
    (cs : HasCount (Fiber n h s) p) (ct : HasCount (Fiber n h t) q)
    (csum : HasCount (Fiber n h (s + t)) r) (x : Fiber n h s) (z : Fiber n h t) :
    p + q ≤ r + 1 := by
  classical
  by_cases two : ∃ y1 y2 : Fiber n h s, y1 ≠ y2
  · obtain ⟨y1, y2, ne⟩ := two
    obtain ⟨p0, hp0⟩ : ∃ p0, y2.val p0 ≠ y1.val p0 :=
      Classical.byContradiction fun none => ne (Subtype.ext (funext fun p =>
        (Classical.byContradiction fun d => none ⟨p, fun eq => d eq.symm⟩)))
    obtain ⟨amax, top⟩ := exists_min_of_count cs x (fun a => - a.val p0)
    obtain ⟨bmin, bottom⟩ := exists_min_of_count ct z (fun b => b.val p0)
    let F : Sum (Fiber n h s) (Fiber n h t) → Sum (Fiber n h (s + t)) Unit :=
      Sum.elim (fun a => Sum.inl (sumHive a bmin))
        (fun b => if b = bmin then Sum.inr () else Sum.inl (sumHive amax b))
    have injT : ∀ {b b' : Fiber n h t}, b.val p0 = b'.val p0 → b = b' := fun same =>
      common_eval_injective hs ht flatST hp0 same
    have injective : ∀ ⦃u v⦄, F u = F v → u = v := by
      intro u v same
      cases u with
      | inl a =>
        cases v with
        | inl a' =>
          simp only [F, Sum.elim_inl, Sum.inl.injEq] at same
          congr 1
          apply Subtype.ext
          funext q
          have atQ := congrArg (fun w : Fiber n h (s + t) => w.val q) same
          simp only [sumHive] at atQ
          omega
        | inr b' =>
          simp only [F, Sum.elim_inl, Sum.elim_inr] at same
          by_cases hb : b' = bmin
          · rw [if_pos hb] at same
            exact Sum.noConfusion same
          · rw [if_neg hb] at same
            simp only [Sum.inl.injEq] at same
            have atP := congrArg (fun w : Fiber n h (s + t) => w.val p0) same
            simp only [sumHive] at atP
            have ta := top a
            have bb := bottom b'
            simp only at ta bb
            exact (hb (injT (by omega))).elim
      | inr b =>
        cases v with
        | inl a' =>
          simp only [F, Sum.elim_inl, Sum.elim_inr] at same
          by_cases hb : b = bmin
          · rw [if_pos hb] at same
            exact Sum.noConfusion same
          · rw [if_neg hb] at same
            simp only [Sum.inl.injEq] at same
            have atP := congrArg (fun w : Fiber n h (s + t) => w.val p0) same
            simp only [sumHive] at atP
            have ta := top a'
            have bb := bottom b
            simp only at ta bb
            exact (hb (injT (by omega))).elim
        | inr b' =>
          simp only [F, Sum.elim_inl, Sum.elim_inr] at same
          by_cases hb : b = bmin
          · by_cases hb' : b' = bmin
            · rw [hb, hb']
            · rw [if_pos hb, if_neg hb'] at same
              exact Sum.noConfusion same
          · by_cases hb' : b' = bmin
            · rw [if_neg hb, if_pos hb'] at same
              exact Sum.noConfusion same
            · rw [if_neg hb, if_neg hb'] at same
              simp only [Sum.inl.injEq] at same
              congr 1
              apply Subtype.ext
              funext q
              have atQ := congrArg (fun w : Fiber n h (s + t) => w.val q) same
              simp only [sumHive] at atQ
              omega
    exact count_le_of_injection F injective (sumCount cs ct) (sumCount csum unit_count)
  · have single : ∀ ⦃u v : Fiber n h s⦄, (fun _ => (0 : Fin 1)) u = (fun _ => (0 : Fin 1)) v →
        u = v := fun u v _ => Classical.byContradiction fun ne => two ⟨u, v, ne⟩
    have small := count_le_of_injection (fun _ => (0 : Fin 1)) single cs (fin_count 1)
    have shift : ∀ ⦃b b' : Fiber n h t⦄, sumHive x b = sumHive x b' → b = b' := by
      intro b b' same
      apply Subtype.ext
      funext q
      have atQ := congrArg (fun w : Fiber n h (s + t) => w.val q) same
      simp only [sumHive] at atQ
      omega
    have grow := count_le_of_injection (sumHive x) shift ct csum
    omega

/-- **Superadditivity of `f - 1` in the collinear case.** If the hives are
    collinear at every positive scale and `c ≥ 1`, then
    `f(s) + f(t) ≤ f(s + t) + 1` for all `s, t`. -/
theorem collinear_superadditive {n : Nat} (b : PartitionBoundary n)
    (base : 1 ≤ signedMultiplicity b)
    (flat : ∀ d : Nat, 0 < d → ¬ SpreadAt n (HiveLRArrays.boundaryHeight b) d)
    (s t : Nat) : signedStretch b s + signedStretch b t ≤ signedStretch b (s + t) + 1 := by
  let rim := HiveLRArrays.boundaryHeight_rim b
  let model := littlewood_richardson_hives rim
  cases s with
  | zero =>
    have z := signed_lr_stretch_zero rim
    rw [Nat.zero_add]
    omega
  | succ s =>
    cases t with
    | zero =>
      have z := signed_lr_stretch_zero rim
      rw [Nat.add_zero]
      omega
    | succ t =>
      have scaleOne : HasCount (Fiber n (HiveLRArrays.boundaryHeight b) 1)
          (signedMultiplicity b) := by
        have counted : HasCount (Fiber n (HiveLRArrays.boundaryHeight b) 1)
            (signedStretch b 1) := model.hiveCount 1
        rwa [stretch_at_one] at counted
      obtain ⟨xs, _, _, len⟩ := scaleOne
      obtain ⟨x0, _⟩ : ∃ x0, x0 ∈ xs := by
        cases xs with
        | nil => simp at len; omega
        | cons x _ => exact ⟨x, List.mem_cons_self⟩
      exact collinear_sumset (by omega) (by omega)
        (flat ((s + 1) * (t + 1)) (Nat.mul_pos (by omega) (by omega)))
        (model.hiveCount (s + 1)) (model.hiveCount (t + 1)) (model.hiveCount (s + 1 + (t + 1)))
        (scaleHive (s + 1) x0 (s + 1) (by omega)) (scaleHive (t + 1) x0 (t + 1) (by omega))

/-- **Linear upper bound in the collinear case.** Under the hypotheses of
    `collinear_superadditive`, every linear tail law `D f(t) = β t + γ` has
    `γ ≤ D`, and `D f(t) ≤ β t + D` holds at every scale `t`. -/
theorem collinear_linear_upper {n : Nat} (b : PartitionBoundary n)
    (base : 1 ≤ signedMultiplicity b)
    (flat : ∀ d : Nat, 0 < d → ¬ SpreadAt n (HiveLRArrays.boundaryHeight b) d)
    {D β γ : Int} {M : Nat} (hD : 0 < D)
    (law : ∀ t : Nat, M ≤ t → β * t + γ = D * (signedStretch b t : Int)) :
    γ ≤ D ∧ ∀ t : Nat, D * (signedStretch b t : Int) ≤ β * t + D := by
  have upper : ∀ t : Nat, D * (signedStretch b t : Int) ≤ β * t + D := by
    intro t
    have sup := collinear_superadditive b base flat t M
    have cast : (signedStretch b t : Int) + signedStretch b M ≤
        signedStretch b (t + M) + 1 := by exact_mod_cast sup
    have mulBound := Int.mul_le_mul_of_nonneg_left cast (Int.le_of_lt hD)
    rw [Int.mul_add, Int.mul_add, Int.mul_one] at mulBound
    have atM := law M (Nat.le_refl M)
    have atTM := law (t + M) (by omega)
    have split : β * ((t + M : Nat) : Int) = β * t + β * M := by
      rw [Int.natCast_add, Int.mul_add]
    omega
  refine ⟨?_, upper⟩
  have atM := law M (Nat.le_refl M)
  have bound := upper M
  omega

/-- **Refined trichotomy.** As `signed_lr_trichotomy`; in the third case `f - 1`
    is moreover superadditive, and every tail law is `(β t + γ)/D` with
    `β > 0`, `γ ≤ D` and `D f(t) ≤ β t + D` at every scale. -/
theorem signed_lr_trichotomy_refined {n : Nat} (b : PartitionBoundary n)
    (base : 1 ≤ signedMultiplicity b) (growth : GrowthAtMostTwo (signedStretch b)) :
    (∃ k : Nat, k ≤ signedMultiplicity b ∧ 2 ≤ signedMultiplicity b + k ∧
      ∀ t : Nat, 2 * (signedStretch b t : Int) =
        ((signedMultiplicity b : Int) + k - 2) * ((t : Int) * t) +
          ((signedMultiplicity b : Int) - k) * t + 2) ∨
    (∀ t : Nat, signedStretch b t = 1) ∨
    ((∀ d : Nat, 0 < d → ¬ SpreadAt n (HiveLRArrays.boundaryHeight b) d) ∧
      (∀ t : Nat, signedStretch b t ≤ t * (b.nu.atIndex 0).natAbs + 1) ∧
      (∀ s t : Nat, signedStretch b s + signedStretch b t ≤ signedStretch b (s + t) + 1) ∧
      ∀ (D : Int) (cs : List Int) (M : Nat), 0 < D →
        (∀ t : Nat, M ≤ t → evaluate cs t = D * (signedStretch b t : Int)) →
        ∃ β γ : Int, (∀ x : Int, evaluate cs x = β * x + γ) ∧ 0 < β ∧ γ ≤ D ∧
          ∀ t : Nat, D * (signedStretch b t : Int) ≤ β * t + D) := by
  rcases signed_lr_trichotomy b base growth with pick | one | ⟨flat, linear, tails⟩
  · exact Or.inl pick
  · exact Or.inr (Or.inl one)
  · refine Or.inr (Or.inr ⟨flat, linear, collinear_superadditive b base flat, ?_⟩)
    intro D cs M hD law
    obtain ⟨β, γ, form, pos⟩ := tails D cs M hD law
    obtain ⟨small, upper⟩ := collinear_linear_upper b base flat (β := β) (γ := γ) (M := M) hD
      (fun t ht => by rw [← form t]; exact law t ht)
    exact ⟨β, γ, form, pos, small, upper⟩

/-- **Linear lower bound in the collinear case.** Iterating superadditivity
    from scale one: `f(t) ≥ (c - 1) t + 1` at every scale. -/
theorem collinear_lower {n : Nat} (b : PartitionBoundary n)
    (base : 1 ≤ signedMultiplicity b)
    (flat : ∀ d : Nat, 0 < d → ¬ SpreadAt n (HiveLRArrays.boundaryHeight b) d)
    (t : Nat) : (signedMultiplicity b - 1) * t + 1 ≤ signedStretch b t := by
  induction t with
  | zero =>
    have z := signed_lr_stretch_zero (HiveLRArrays.boundaryHeight_rim b)
    rw [Nat.mul_zero, Nat.zero_add]
    omega
  | succ t ih =>
    have sup := collinear_superadditive b base flat t 1
    have one := stretch_at_one b
    rw [Nat.mul_succ]
    omega

/-- **Case 3 criterion.** In the collinear case with `c ≥ 1`, every linear
    tail law `D f(t) = β t + γ` has `(c - 1) D ≤ β`. If the eventual slope
    `β / D` equals `c - 1`, then `f(t) = (c - 1) t + 1` at every scale, which is
    KTT monomial positivity. So the open case reduces to the single identity
    `β = (c - 1) D`. -/
theorem collinear_slope_criterion {n : Nat} (b : PartitionBoundary n)
    (base : 1 ≤ signedMultiplicity b)
    (flat : ∀ d : Nat, 0 < d → ¬ SpreadAt n (HiveLRArrays.boundaryHeight b) d)
    {D β γ : Int} {M : Nat} (hD : 0 < D)
    (law : ∀ t : Nat, M ≤ t → β * t + γ = D * (signedStretch b t : Int)) :
    ((signedMultiplicity b : Int) - 1) * D ≤ β ∧
      (β = ((signedMultiplicity b : Int) - 1) * D →
        ∀ t : Nat, (signedStretch b t : Int) = ((signedMultiplicity b : Int) - 1) * t + 1) := by
  obtain ⟨small, upper⟩ := collinear_linear_upper b base flat hD law
  have cast1 : ((signedMultiplicity b - 1 : Nat) : Int) = (signedMultiplicity b : Int) - 1 := by
    omega
  have lower : ∀ t : Nat,
      ((signedMultiplicity b : Int) - 1) * t + 1 ≤ (signedStretch b t : Int) := by
    intro t
    have l := collinear_lower b base flat t
    have li : ((signedMultiplicity b - 1 : Nat) : Int) * t + 1 ≤ (signedStretch b t : Int) := by
      exact_mod_cast l
    rwa [cast1] at li
  refine ⟨?_, ?_⟩
  · have m := Int.mul_le_mul_of_nonneg_left (lower (M + 1)) (Int.le_of_lt hD)
    rw [Int.mul_add, Int.mul_one] at m
    have assoc : D * (((signedMultiplicity b : Int) - 1) * ((M + 1 : Nat) : Int)) =
        ((signedMultiplicity b : Int) - 1) * D * ((M + 1 : Nat) : Int) := by
      ac_rfl
    have atT := law (M + 1) (by omega)
    have key : ((signedMultiplicity b : Int) - 1) * D * ((M + 1 : Nat) : Int) ≤
        β * ((M + 1 : Nat) : Int) := by
      omega
    exact Int.le_of_mul_le_mul_right key (by omega)
  · intro hβ t
    have up := upper t
    rw [hβ] at up
    have assoc : D * (((signedMultiplicity b : Int) - 1) * t) =
        ((signedMultiplicity b : Int) - 1) * D * t := by
      ac_rfl
    have up2 : D * (signedStretch b t : Int) ≤
        D * (((signedMultiplicity b : Int) - 1) * t + 1) := by
      rw [Int.mul_add, Int.mul_one, assoc]
      exact up
    have le := Int.le_of_mul_le_mul_left up2 hD
    have lo := lower t
    omega

/-- **Main form: monomial positivity or excess slope.** Arbitrary rank,
    `c ≥ 1`, quadratic growth. Either the stretch has a law
    `2 f(t) = A t² + B t + 2` with natural `A, B` at every scale (KTT monomial
    positivity), or the hives are collinear at every positive scale and every
    tail law `(β t + γ)/D` has eventual slope strictly above `c - 1`, with
    `γ ≤ D`. In the interval picture of the collinear fiber the second
    alternative is impossible; its exclusion in Lean is the remaining gap. -/
theorem signed_lr_monomials_or_slope_excess {n : Nat} (b : PartitionBoundary n)
    (base : 1 ≤ signedMultiplicity b) (growth : GrowthAtMostTwo (signedStretch b)) :
    (∃ A B : Nat, ∀ t : Nat, 2 * signedStretch b t = A * (t * t) + B * t + 2) ∨
    ((∀ d : Nat, 0 < d → ¬ SpreadAt n (HiveLRArrays.boundaryHeight b) d) ∧
      ∀ (D : Int) (cs : List Int) (M : Nat), 0 < D →
        (∀ t : Nat, M ≤ t → evaluate cs t = D * (signedStretch b t : Int)) →
        ∃ β γ : Int, (∀ x : Int, evaluate cs x = β * x + γ) ∧
          ((signedMultiplicity b : Int) - 1) * D < β ∧ γ ≤ D) := by
  rcases signed_lr_trichotomy_refined b base growth with
    ⟨k, inside, two, pick⟩ | one | ⟨flat, _, _, tails⟩
  · refine Or.inl ⟨signedMultiplicity b + k - 2, signedMultiplicity b - k, fun t => ?_⟩
    have eq := pick t
    have castA : ((signedMultiplicity b + k - 2 : Nat) : Int) =
        (signedMultiplicity b : Int) + k - 2 := by omega
    have castB : ((signedMultiplicity b - k : Nat) : Int) =
        (signedMultiplicity b : Int) - k := by omega
    apply Int.ofNat.inj
    simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul, castA, castB]
    exact eq
  · refine Or.inl ⟨0, 0, fun t => ?_⟩
    rw [one t]
    simp
  · have cast1 : ((signedMultiplicity b - 1 : Nat) : Int) = (signedMultiplicity b : Int) - 1 := by
      omega
    by_cases exact : ∀ t : Nat,
        (signedStretch b t : Int) = ((signedMultiplicity b : Int) - 1) * t + 1
    · refine Or.inl ⟨0, 2 * (signedMultiplicity b - 1), fun t => ?_⟩
      have e := exact t
      apply Int.ofNat.inj
      simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul, cast1]
      rw [e]
      have two : ((2 : Nat) : Int) = 2 := rfl
      have zero : ((0 : Nat) : Int) = 0 := rfl
      rw [two, zero, Int.zero_mul, Int.zero_add, Int.mul_add, Int.mul_one, Int.mul_assoc]
    · refine Or.inr ⟨flat, fun D cs M hD law => ?_⟩
      obtain ⟨β, γ, form, _, small, _⟩ := tails D cs M hD law
      have law' : ∀ t : Nat, M ≤ t → β * t + γ = D * (signedStretch b t : Int) :=
        fun t ht => by rw [← form t]; exact law t ht
      obtain ⟨atLeast, collapse⟩ := collinear_slope_criterion b base flat hD law'
      refine ⟨β, γ, form, ?_, small⟩
      apply Classical.byContradiction
      intro notLess
      exact exact (collapse (by omega))

end AllCPositivity

#print axioms AllCPositivity.sumHive
#print axioms AllCPositivity.scaleHive
#print axioms AllCPositivity.flat_eval_injective
#print axioms AllCPositivity.common_eval_injective
#print axioms AllCPositivity.collinear_sumset
#print axioms AllCPositivity.collinear_superadditive
#print axioms AllCPositivity.collinear_linear_upper
#print axioms AllCPositivity.signed_lr_trichotomy_refined
#print axioms AllCPositivity.collinear_lower
#print axioms AllCPositivity.collinear_slope_criterion
#print axioms AllCPositivity.signed_lr_monomials_or_slope_excess
