import InteriorReciprocity

/-!
Identify the common dimension of spanning pieces with the least growth
exponent of the ordinary LR stretch. Lower bounds use actual integral
sums of simplex vertices. Upper bounds use the finite signed count.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open EhrhartCells.TypeA.Kostant (factorial rising weakCount)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
open AllCPositivity (count_le_of_injection)

variable {n k d j : Nat} {b : PartitionBoundary n}

def ExactDegree (b : PartitionBoundary n) (k : Nat) : Prop :=
  GrowthDegree (signedStretch b) k ∧ ∀ j, GrowthDegree (signedStretch b) j → k ≤ j

theorem simplex_lower (S : HiveSimplex n (boundaryHeight b) k d) (q : Nat) :
    weakCount k q ≤ signedStretch b (d * q) := by
  let V := {u : Simplicial.Weights (k + 1) // sumFin u = q}
  let weights (v : V) := fun i => (v.val i : Int)
  have grade (v : V) : ((d * q : Nat) : Int) = (d : Int) * sumFin (weights v) := by
    show ((d * q : Nat) : Int) = (d : Int) * sumFin (fun i => (v.val i : Int))
    rw [← sumFin_cast, v.property, Int.natCast_mul]
  have cone (v : V) : InCone n (boundaryHeight b) (d * q : Nat) (S.blend (weights v)) := by
    have mem : S.Contains (fun _ => false) (d * q : Nat) (S.blend (weights v)) := by
      rw [S.contains_iff_representation]
      exact ⟨1, weights v, by decide, by rw [Int.one_mul, grade],
        fun p => Int.one_mul _, fun i => Int.ofNat_nonneg _⟩
    exact (contains_inCone_face S (I := []) (fun _ => face_nil _ _) mem).1
  let into (v : V) : Fiber n (boundaryHeight b) (d * q) := fiberOf (cone v)
  have inj : ∀ ⦃v w⦄, into v = into w → v = w := by
    intro v w eq
    have same : S.blend (weights v) = S.blend (weights w) :=
      congrArg (fun y : Fiber n (boundaryHeight b) (d * q) => y.val) eq
    apply Subtype.ext
    funext i
    have value := congrArg (fun y => S.coordinates (d * q : Nat) y i) same
    change S.coordinates (d * q : Nat) (S.blend (weights v)) i =
      S.coordinates (d * q : Nat) (S.blend (weights w)) i at value
    have get (a : V) : S.coordinates (d * q : Nat) (S.blend (weights a)) i =
        (S.modulus : Int) * (a.val i : Int) := by
      rw [grade a, S.coordinates_blend]
    rw [get v, get w] at value
    exact Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_left (by have := S.modulus_pos; omega) value)
  exact count_le_of_injection into inj (count_compositions k q) (count_fiber b _)

theorem power_le_weak (k q : Nat) : q ^ k ≤ (factorial k).natAbs * weakCount k q := by
  have lower : q ^ k ≤ (rising k q).natAbs := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      rw [TypeA.Kostant.rising, Int.natAbs_mul, Nat.pow_succ, Nat.mul_comm (q ^ k)]
      exact Nat.mul_le_mul (by omega) ih
  rw [← TypeA.Kostant.factorial_weakCount, Int.natAbs_mul, Int.natAbs_ofNat] at lower
  exact lower

theorem simplex_le_degree (S : HiveSimplex n (boundaryHeight b) k d) (hd : 0 < d)
    (growth : GrowthDegree (signedStretch b) j) : k ≤ j := by
  obtain ⟨C, M, growth⟩ := growth
  apply Classical.byContradiction
  intro small
  let L := (factorial k).natAbs * C * d ^ j
  let q := M + L + 1
  have hq : 0 < q := by omega
  have start : M ≤ d * q := Nat.le_trans (by omega : M ≤ q) (Nat.le_mul_of_pos_left _ hd)
  have bound : q ^ j * q ≤ q ^ j * L := by
    calc
      _ = q ^ (j + 1) := (Nat.pow_succ _ _).symm
      _ ≤ q ^ k := Nat.pow_le_pow_right hq (by omega)
      _ ≤ (factorial k).natAbs * weakCount k q := power_le_weak k q
      _ ≤ (factorial k).natAbs * (C * (d * q) ^ j) :=
        Nat.mul_le_mul_left _ (Nat.le_trans (simplex_lower S q) (growth _ start))
      _ = _ := by dsimp only [L]; rw [Nat.mul_pow]; ac_rfl
  have := Nat.le_of_mul_le_mul_left bound (Nat.pow_pos hq)
  omega

theorem wide_growth (pos : 1 ≤ signedStretch b 1)
    (S : HiveSimplex n (boundaryHeight b) k d) (wide : Wide S) :
    GrowthDegree (signedStretch b) k := by
  obtain ⟨base⟩ := LeanCycles.base_hive (count_fiber b 1) pos
  obtain ⟨R⟩ := reference_exists base (pieces b)
  have each (c : Part b) : ∃ C : Nat, ∀ t : Nat, R.size false c t ≤ C * (t + 1) ^ k := by
    by_cases h : Wide c.simplex
    · let A := c.simplex.cone _ (R.hasClosed c h)
      have eq := wide_dimension S c.simplex wide h
      refine ⟨(A.boxList (commonScale n (boundaryHeight b))).length, fun t => ?_⟩
      rw [Reference.size, dif_pos h, eq]
      exact A.cell_growth _ _
    · exact ⟨0, fun t => by rw [Reference.size, dif_neg h]; exact Nat.zero_le _⟩
  have sum (xs : Pieces n (boundaryHeight b)) : ∃ C : Nat, ∀ t : Nat,
      (xs.map (fun a => a.1 * (R.size false a.2 t : Int))).sum.natAbs ≤ C * (t + 1) ^ k := by
    induction xs with
    | nil => exact ⟨0, fun _ => Nat.zero_le _⟩
    | cons a xs ih =>
      obtain ⟨C, head⟩ := each a.2
      obtain ⟨B, tail⟩ := ih
      refine ⟨a.1.natAbs * C + B, fun t => ?_⟩
      rw [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_assoc]
      apply Nat.le_trans (Int.natAbs_add_le _ _)
      rw [Int.natAbs_mul, Int.natAbs_ofNat]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (head t)) (tail t)
  obtain ⟨C, bound⟩ := sum (pieces b)
  refine ⟨C * 2 ^ k, 1, fun t ht => ?_⟩
  have le : (R.total false t).natAbs ≤ C * (t + 1) ^ k := bound t
  rw [R.whole_total ht rfl, Int.natAbs_ofNat] at le
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.le_trans le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem exact_degree_exists (pos : 1 ≤ signedStretch b 1) : ∃ k, ExactDegree b k := by
  obtain ⟨k, S, wide⟩ := wide_exists b pos
  exact ⟨k, wide_growth pos S wide, fun _ h => simplex_le_degree S (commonScale_pos _ _) h⟩

theorem degree_eq_dimension (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b j)
    (S : HiveSimplex n (boundaryHeight b) k d) (hd : 0 < d) (wide : Wide S) : j = k :=
  Nat.le_antisymm (degree.2 _ (wide_growth pos S wide)) (simplex_le_degree S hd degree.1)

/-- Full signed reciprocity for the actual LR law, all ranks and all positive arguments. -/
theorem signed_reciprocity (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b k)
    {D : Int} {coeffs : List Int}
    (law : ∀ t : Nat, evaluate coeffs t = D * (signedStretch b t : Int))
    {t : Nat} (ht : 0 < t) :
    evaluate coeffs (-(t : Int)) = (-1 : Int) ^ k * (D * (interiorCount b t : Int)) := by
  obtain ⟨j, S, wide⟩ := wide_exists b pos
  have same := degree_eq_dimension pos degree S (commonScale_pos _ _) wide
  have sign (r : Nat) : altSign r = (-1 : Int) ^ r := by
    induction r with
    | zero => rfl
    | succ r ih => rw [altSign, ih, Int.pow_succ, Int.mul_neg, Int.mul_one]
  rw [same, ← sign]
  exact cleared_reciprocity pos S wide law ht

theorem degree_of_span (pos : 1 ≤ signedStretch b 1) (ws : List Height) (x : Height)
    (span : ∀ (t : Nat) (y : Fiber n (boundaryHeight b) t),
      GrowthBary.InSpan ws (fun p => y.val p - (t : Int) * x p)) :
    GrowthDegree (signedStretch b) ws.length := by
  obtain ⟨_, S, wide⟩ := wide_exists b pos
  exact LeanCycles.growth_mono (dimension_of_span S ws x span) (wide_growth pos S wide)

/-- At every relatively interior scale the *actual* polynomial degree is
    strictly smaller than the total size of that fibre. -/
theorem degree_lt_fiber (degree : ExactDegree b k) {t : Nat} (fix : FlatFixing b t) :
    k < signedStretch b t := by
  have pos : 1 ≤ signedStretch b 1 := by
    obtain ⟨_, base, _⟩ := fix
    exact GrowthBary.pos_of_fiber base
  obtain ⟨_, S, wide⟩ := wide_exists b pos
  rw [degree_eq_dimension pos degree S (commonScale_pos _ _) wide]
  exact dimension_of_flat S fix

theorem degree_bound_at_flat {t : Nat} (fix : FlatFixing b t) :
    GrowthDegree (signedStretch b) (signedStretch b t - 1) := by
  have pos : 1 ≤ signedStretch b 1 := by
    obtain ⟨_, base, _⟩ := fix
    exact GrowthBary.pos_of_fiber base
  obtain ⟨k, deg⟩ := exact_degree_exists pos
  exact LeanCycles.growth_mono (by have := degree_lt_fiber deg fix; omega) deg.1

theorem lr_codegree_sandwich (pos : 1 ≤ signedStretch b 1) :
    ∃ r k : Nat, 1 ≤ r ∧ FlatFixing b r ∧
      (∀ j, 1 ≤ j → FlatFixing b j → r ≤ j) ∧ ExactDegree b k ∧
      r ≤ k + 1 ∧ k + 1 ≤ signedStretch b r := by
  obtain ⟨r, hr, fix, least, _⟩ := GrowthBary.codegree_exists b pos
  obtain ⟨k, deg⟩ := exact_degree_exists pos
  exact ⟨r, k, hr, fix, least, deg, codegree_le pos deg.1 least, degree_lt_fiber deg fix⟩

end InteriorLR

#print axioms InteriorLR.simplex_le_degree
#print axioms InteriorLR.wide_growth
#print axioms InteriorLR.signed_reciprocity
#print axioms InteriorLR.degree_of_span
#print axioms InteriorLR.degree_bound_at_flat
#print axioms InteriorLR.lr_codegree_sandwich
