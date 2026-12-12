import HiveDichotomy

namespace HiveDichotomy.LR

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart

abbrev LRCoefficient := ∀ {n : Nat}, PartitionBoundary n → Nat
abbrev LRTableaux := ∀ {n : Nat}, PartitionBoundary n → Type

def stretch (lr : LRCoefficient) {n : Nat} (b : PartitionBoundary n) (t : Nat) : Nat :=
  lr (b.scale t)

def ConjugatePartition {n m : Nat} (p : Partition n) (q : Partition m) : Prop :=
  ∀ k : Nat, q.atIndex k =
    ((List.finRange n).filter (fun i => decide (k + 1 ≤ p.part i))).length

def ConjugateBoundary {n m : Nat} (b : PartitionBoundary n) (b' : PartitionBoundary m) : Prop :=
  ConjugatePartition b.lambda b'.lambda ∧ ConjugatePartition b.mu b'.mu ∧
    ConjugatePartition b.nu b'.nu

/-- An external tableau model supplies both its coefficient count and a
bijection of its tableaux with the integral hive fiber at every scale. -/
structure HiveLRLatticeCorrespondence {n : Nat} (h : Height) (b : PartitionBoundary n)
    (tableaux : LRTableaux) (lr : LRCoefficient) : Prop where
  tableauCount : ∀ t : Nat, HasCount (tableaux (b.scale t)) (stretch lr b t)
  latticeBijection : ∀ t : Nat, ∃ f : tableaux (b.scale t) → Fiber n h t,
    (∀ ⦃x y⦄, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

theorem HiveLRLatticeCorrespondence.hiveCount {n h b tableaux lr}
    (model : @HiveLRLatticeCorrespondence n h b tableaux lr) (t : Nat) :
    HasCount (Fiber n h t) (stretch lr b t) := by
  obtain ⟨toHive, injective, onto⟩ := model.latticeBijection t
  exact count_of_bijection toHive injective onto (model.tableauCount t)

def PositiveLaw (f formula : Nat → Nat) : Prop :=
  ∀ t : Nat, 0 < t → f t = formula t

def GrowthAtMostTwo (f : Nat → Nat) : Prop :=
  ∃ (C N : Nat), ∀ t : Nat, N ≤ t → f t ≤ C * t * t

/-- The manuscript's quiver degree bound after flag-quiver identification. -/
def ManuscriptQuiverDegreeBound (left right : Nat → Nat) : Prop :=
  GrowthAtMostTwo left ∨ GrowthAtMostTwo right

def PolynomialLaw (f : Nat → Nat) (P : Quadratic) : Prop :=
  ∀ t : Nat, P.numerator t = P.denominator * (f t : Int)

def HasPolynomialAtMostTwo (f : Nat → Nat) : Prop :=
  ∃ P : Quadratic, PolynomialLaw f P

def HasPolynomialAtMostOne (f : Nat → Nat) : Prop :=
  ∃ P : Quadratic, PolynomialLaw f P ∧ P.quadratic = 0

/-- LR polynomiality, normalization at zero and the conversion from a
growth bound to a polynomial degree bound are external inputs here. -/
def LRPolynomialDegreeBridge (f : Nat → Nat) : Prop :=
  GrowthAtMostTwo f → HasPolynomialAtMostTwo f

def HiveReciprocityInput (n : Nat) (h : Height) : Prop :=
  ∀ (v : ThreeBaseHives n h) (P : Quadratic),
    PolynomialCounts n h P → ReciprocityForMinor v P

/-- The numerical consequences of Lemma R. The explicit case supplies
degree bounds and a difference at scale two. The other case records
mutual stability after a reduction preserving both stretches. -/
def StableReduction (stable : Prop) (left right : Nat → Nat) : Prop :=
  (HasPolynomialAtMostTwo left ∧ HasPolynomialAtMostTwo right ∧ left 2 ≠ right 2) ∨
    (stable ∧ ¬ HasPolynomialAtMostOne left ∧ ¬ HasPolynomialAtMostOne right)

/-- Proposition mutual-transfer supplies this implication in the stable
case. The antecedent concerns a single already classified axis. -/
def MutuallyStableAxisEqualityTransfer (stable : Prop) (left right : Nat → Nat) : Prop :=
  stable → (PositiveLaw left triangleCount ∨ PositiveLaw right triangleCount) →
    PositiveLaw left right

def LRAxisPairs (left right : Nat → Nat) : Prop :=
  (PositiveLaw left lineCount ∧ PositiveLaw right triangleCount) ∨
  (PositiveLaw left triangleCount ∧ PositiveLaw right lineCount) ∨
  (PositiveLaw left triangleCount ∧ PositiveLaw right triangleCount)

theorem lr_zero {n h b tableaux lr} (model : @HiveLRLatticeCorrespondence n h b tableaux lr) :
    stretch lr b 0 = 1 :=
  count_unique (model.hiveCount 0) (zero_scale_count n h)

theorem lr_axis_dichotomy {n h b tableaux lr P}
    (rim : @HasPartitionBoundary n h b) (model : HiveLRLatticeCorrespondence h b tableaux lr)
    (atOne : lr b = 3) (law : PolynomialLaw (stretch lr b) P)
    (reciprocity : HiveReciprocityInput n h) :
    (P.quadratic = 0 ∧ PositiveLaw (stretch lr b) lineCount) ∨
      (P.quadratic ≠ 0 ∧ PositiveLaw (stretch lr b) triangleCount) := by
  have oneScale : b.scale 1 = b := by
    cases b
    congr 1 <;> (cases ‹Partition n›; simp [PartitionBoundary.scale, Partition.scale])
  have count := model.hiveCount 1
  change HasCount (Fiber n h 1) (lr (b.scale 1)) at count
  rw [oneScale, atOne] at count
  obtain ⟨v⟩ := three_base_hives_of_count count
  have counts : PolynomialCounts n h P := by
    refine ⟨?_, fun t _ => ⟨stretch lr b t, model.hiveCount t, law t⟩⟩
    simpa only [lr_zero model, Int.natCast_one, Int.mul_one] using law 0
  have result := hive_dichotomy rim v counts (reciprocity v P counts)
  rcases result.positive with ⟨_, degree, counted⟩ | ⟨_, degree, counted, _⟩
  · exact Or.inl ⟨degree, fun t positive => count_unique (model.hiveCount t) (counted t positive)⟩
  · exact Or.inr ⟨degree, fun t positive => count_unique (model.hiveCount t) (counted t positive)⟩

theorem lr_formulas_disjoint {f : Nat → Nat} :
    ¬ (PositiveLaw f lineCount ∧ PositiveLaw f triangleCount) := by
  rintro ⟨linear, triangle⟩
  have impossible : (5 : Nat) = 6 := (linear 2 (by decide)).symm.trans (triangle 2 (by decide))
  contradiction

theorem lr_axis_pairs_of_inputs {stable : Prop} {left right : Nat → Nat}
    (leftHive : ∀ P, PolynomialLaw left P →
      (P.quadratic = 0 ∧ PositiveLaw left lineCount) ∨
      (P.quadratic ≠ 0 ∧ PositiveLaw left triangleCount))
    (rightHive : ∀ P, PolynomialLaw right P →
      (P.quadratic = 0 ∧ PositiveLaw right lineCount) ∨
      (P.quadratic ≠ 0 ∧ PositiveLaw right triangleCount))
    (degreeBound : ManuscriptQuiverDegreeBound left right)
    (leftDegree : LRPolynomialDegreeBridge left) (rightDegree : LRPolynomialDegreeBridge right)
    (reduction : StableReduction stable left right)
    (transfer : MutuallyStableAxisEqualityTransfer stable left right) :
    LRAxisPairs left right := by
  rcases reduction with ⟨⟨P, p⟩, ⟨Q, q⟩, differentAtTwo⟩ | ⟨stablePair, leftLower, rightLower⟩
  · rcases leftHive P p with ⟨_, leftLine⟩ | ⟨_, leftTriangle⟩ <;>
      rcases rightHive Q q with ⟨_, rightLine⟩ | ⟨_, rightTriangle⟩
    · exact False.elim (differentAtTwo ((leftLine 2 (by decide)).trans (rightLine 2 (by decide)).symm))
    · exact Or.inl ⟨leftLine, rightTriangle⟩
    · exact Or.inr (Or.inl ⟨leftTriangle, rightLine⟩)
    · exact False.elim (differentAtTwo
        ((leftTriangle 2 (by decide)).trans (rightTriangle 2 (by decide)).symm))
  · rcases degreeBound with leftSmall | rightSmall
    · obtain ⟨P, law⟩ := leftDegree leftSmall
      rcases leftHive P law with ⟨linear, _⟩ | ⟨_, triangle⟩
      · exact False.elim (leftLower ⟨P, law, linear⟩)
      · have equal := transfer stablePair (Or.inl triangle)
        exact Or.inr (Or.inr ⟨triangle, fun t positive => (equal t positive).symm.trans (triangle t positive)⟩)
    · obtain ⟨Q, law⟩ := rightDegree rightSmall
      rcases rightHive Q law with ⟨linear, _⟩ | ⟨_, triangle⟩
      · exact False.elim (rightLower ⟨Q, law, linear⟩)
      · have equal := transfer stablePair (Or.inr triangle)
        exact Or.inr (Or.inr ⟨fun t positive => (equal t positive).trans (triangle t positive), triangle⟩)

/-- The two axes stretch the given LR boundary and its conjugate,
respectively. Both have value one at zero. -/
theorem lr_two_sided_dichotomy {n m : Nat} {b : PartitionBoundary n} {b' : PartitionBoundary m}
    {h h' : Height} {tableaux : LRTableaux} {lr : LRCoefficient} {stable : Prop}
    (_conjugate : ConjugateBoundary b b')
    (rim : HasPartitionBoundary h b) (rim' : HasPartitionBoundary h' b')
    (model : HiveLRLatticeCorrespondence h b tableaux lr)
    (model' : HiveLRLatticeCorrespondence h' b' tableaux lr)
    (atOne : lr b = 3) (atOne' : lr b' = 3)
    (degreeBound : ManuscriptQuiverDegreeBound (stretch lr b) (stretch lr b'))
    (leftDegree : LRPolynomialDegreeBridge (stretch lr b))
    (rightDegree : LRPolynomialDegreeBridge (stretch lr b'))
    (reciprocity : HiveReciprocityInput n h) (reciprocity' : HiveReciprocityInput m h')
    (reduction : StableReduction stable (stretch lr b) (stretch lr b'))
    (transfer : MutuallyStableAxisEqualityTransfer stable (stretch lr b) (stretch lr b')) :
    stretch lr b 0 = 1 ∧ stretch lr b' 0 = 1 ∧ LRAxisPairs (stretch lr b) (stretch lr b') :=
  ⟨lr_zero model, lr_zero model',
    lr_axis_pairs_of_inputs (fun _ law => lr_axis_dichotomy rim model atOne law reciprocity)
      (fun _ law => lr_axis_dichotomy rim' model' atOne' law reciprocity')
      degreeBound leftDegree rightDegree reduction transfer⟩

/-- A linear/quadratic pair rules out unconditional equality of axes. -/
theorem mixed_axes_exclude_unconditional_equality :
    ¬ PositiveLaw lineCount triangleCount := by
  intro equal
  have impossible : (5 : Nat) = 6 := equal 2 (by decide)
  contradiction

end HiveDichotomy.LR

#print axioms HiveDichotomy.LR.HiveLRLatticeCorrespondence.hiveCount
#print axioms HiveDichotomy.LR.lr_zero
#print axioms HiveDichotomy.LR.lr_axis_dichotomy
#print axioms HiveDichotomy.LR.lr_formulas_disjoint
#print axioms HiveDichotomy.LR.lr_axis_pairs_of_inputs
#print axioms HiveDichotomy.LR.lr_two_sided_dichotomy
#print axioms HiveDichotomy.LR.mixed_axes_exclude_unconditional_equality
