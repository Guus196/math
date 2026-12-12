import TypeADenominator

namespace EhrhartCells.TypeA

open GeneralLR HiveEhrhart Laurent PieriAlgebra PieriPartitions

variable {n : Nat}

/-- Every positive root has positive integral grade, equal to its edge length. -/
def grade (v : Weight n) : Int := sum ((rows n).map fun i => -(i.val : Int) * v i)

@[simp] theorem grade_zero : grade (zero : Weight n) = 0 := by
  unfold grade
  induction rows n with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, sum_cons, zero, Int.mul_zero, Int.zero_add] at ih ⊢
    exact ih

@[simp] theorem grade_add (a b : Weight n) : grade (add a b) = grade a + grade b := by
  simp only [grade, add, Int.mul_add, sum_add_map]

@[simp] theorem grade_sub (a b : Weight n) : grade (sub a b) = grade a - grade b := by
  simp only [grade, sub, Int.mul_sub, sum_sub_map]

@[simp] theorem grade_neg (a : Weight n) : grade (neg a) = -grade a := by
  have h : neg a = sub zero a := by funext i; simp
  rw [h, grade_sub, grade_zero, Int.zero_sub]

@[simp] theorem grade_nsmul (k : Nat) (a : Weight n) : grade (nsmul k a) = (k : Int) * grade a := by
  unfold grade
  rw [← sum_mul_map]
  apply congrArg sum
  apply List.map_congr_left
  intro i _
  simp only [nsmul]
  ac_rfl

private theorem single_on_rows {rs : List (Fin n)} (nd : rs.Nodup) (i : Fin n) (f : Fin n → Int) :
    sum (rs.map fun j => if j = i then f j else 0) = if i ∈ rs then f i else 0 := by
  induction rs with
  | nil => simp
  | cons j rs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    by_cases h : j = i
    · subst j
      simp [ih tail, fresh]
    · simp [h, Ne.symm h, ih tail]

private theorem grade_basis (i : Fin n) : grade (basis i) = -(i.val : Int) := by
  have point (j : Fin n) : -(j.val : Int) * basis i j = if j = i then -(j.val : Int) else 0 := by
    by_cases h : j = i <;> simp [basis, h]
  simp only [grade, point, single_on_rows (rows_nodup n), mem_rows, if_true]

@[simp] theorem grade_root (e : Edge n) : grade (root e) = (e.2.val : Int) - e.1.val := by
  rw [root_eq_basis, grade_sub, grade_basis, grade_basis]
  omega

/-- The nonnegative multiplicities of a finite ordered list of roots. -/
def Amounts : List (Edge n) → Type
  | [] => Unit
  | _ :: es => Nat × Amounts es

def amountWeight : (es : List (Edge n)) → Amounts es → Weight n
  | [], _ => zero
  | e :: es, a => add (nsmul a.1 (root e)) (amountWeight es a.2)

/-- The finite root-flow fiber at a specific weight. -/
def FlowFiber (es : List (Edge n)) (v : Weight n) := {a : Amounts es // amountWeight es a = v}

private def grid (m : Nat) : (es : List (Edge n)) → List (Amounts es)
  | [] => [()]
  | _ :: es => (List.range (m + 1)).flatMap fun k => (grid m es).map fun a => (k, a)

private def bounded (m : Nat) : (es : List (Edge n)) → Amounts es → Prop
  | [], _ => True
  | _ :: es, a => a.1 ≤ m ∧ bounded m es a.2

private theorem grid_mem (m : Nat) (es : List (Edge n)) (a : Amounts es) :
    a ∈ grid m es ↔ bounded m es a := by
  induction es with
  | nil => cases a; simp [grid, bounded]
  | cons e es ih =>
    obtain ⟨k, a⟩ := a
    change (k, a) ∈ (List.range (m + 1)).flatMap (fun j => (grid m es).map (fun b => (j, b))) ↔ _
    simp [bounded, ih, Nat.lt_succ_iff]

private theorem grid_nodup (m : Nat) (es : List (Edge n)) : (grid m es).Nodup := by
  induction es with
  | nil => simp [grid]
  | cons e es ih =>
    apply nodup_flatMap List.nodup_range
    · intro k _
      exact List.pairwise_map.mpr (ih.imp (fun ne eq => ne (congrArg Prod.snd eq)))
    · intro k _ j _ a ak aj
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ak
      obtain ⟨c, _, eq⟩ := List.mem_map.mp aj
      exact (congrArg Prod.fst eq).symm

private theorem amount_bound (es : List (Edge n)) (positive : ∀ e ∈ es, e.1.val < e.2.val)
    (a : Amounts es) : 0 ≤ grade (amountWeight es a) ∧
      ∀ m : Int, grade (amountWeight es a) ≤ m → bounded m.toNat es a := by
  induction es with
  | nil => exact ⟨by simp [amountWeight], fun _ _ => trivial⟩
  | cons e es ih =>
    obtain ⟨k, a⟩ := a
    have g : 1 ≤ grade (root e) := by
      rw [grade_root]
      have := positive e (by simp)
      omega
    obtain ⟨nonnegative, tailBound⟩ := ih (fun d hd => positive d (by simp [hd])) a
    have kBound : (k : Int) ≤ (k : Int) * grade (root e) := by
      simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left g (Int.ofNat_zero_le k)
    simp only [amountWeight, grade_add, grade_nsmul, bounded]
    refine ⟨by omega, fun m hm => ⟨by omega, tailBound m (by omega)⟩⟩

private def goodAmounts (es : List (Edge n)) (v : Weight n) : List (Amounts es) :=
  (grid (grade v).toNat es).filter fun a => decide (amountWeight es a = v)

/-- Kostant's coefficient restricted to a list of roots. The grade bounds every multiplicity. -/
def kostantOn (es : List (Edge n)) (v : Weight n) : Nat := (goodAmounts es v).length

theorem kostantOn_count (es : List (Edge n)) (positive : ∀ e ∈ es, e.1.val < e.2.val)
    (v : Weight n) : HasCount (FlowFiber es v) (kostantOn es v) := by
  let good := goodAmounts es v
  have proofOfWeight : ∀ a ∈ good, amountWeight es a = v := by
    intro a h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  refine ⟨good.attachWith _ proofOfWeight, ?_, ?_, List.length_attachWith⟩
  · apply List.Pairwise.of_map (S := fun a b => a ≠ b) Subtype.val
      (fun _ _ h eq => h (congrArg Subtype.val eq))
    rw [List.attachWith_map_subtype_val]
    exact List.Pairwise.filter _ (grid_nodup _ _)
  · intro a
    apply (List.mem_attachWith proofOfWeight a).mpr
    have bound := (amount_bound es positive a.val).2 (grade v) (by rw [a.property]; exact Int.le_refl _)
    exact List.mem_filter.mpr ⟨(grid_mem _ _ _).mpr bound, decide_eq_true a.property⟩

private theorem count_sum {α β : Type} {a b : Nat}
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

private theorem amountWeight_zero_cons (e : Edge n) (es : List (Edge n)) (a : Amounts es) :
    amountWeight (e :: es) (0, a) = amountWeight es a := by
  funext i
  simp [amountWeight]

private theorem amountWeight_succ_cons (e : Edge n) (es : List (Edge n)) (k : Nat) (a : Amounts es) :
    amountWeight (e :: es) (k + 1, a) = add (root e) (amountWeight (e :: es) (k, a)) := by
  funext i
  simp only [amountWeight, add, nsmul, Int.natCast_succ, Int.add_mul, Int.one_mul]
  omega

private def mergeFibers (e : Edge n) (es : List (Edge n)) (v : Weight n) :
    Sum (FlowFiber es v) (FlowFiber (e :: es) (sub v (root e))) → FlowFiber (e :: es) v
  | .inl a => ⟨(0, a.val), (amountWeight_zero_cons e es a.val).trans a.property⟩
  | .inr a => ⟨(a.val.1 + 1, a.val.2), by
      rw [amountWeight_succ_cons, Prod.eta, a.property]
      funext i
      simp only [add, sub]
      omega⟩

private theorem mergeFibers_inj (e : Edge n) (es : List (Edge n)) (v : Weight n) :
    ∀ ⦃a b⦄, mergeFibers e es v a = mergeFibers e es v b → a = b := by
  intro a b h
  have eq := congrArg Subtype.val h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      exact congrArg Sum.inl (Subtype.ext (congrArg Prod.snd eq))
    | inr b => exact False.elim (Nat.noConfusion (congrArg Prod.fst eq))
  | inr a =>
    cases b with
    | inl b => exact False.elim (Nat.noConfusion (congrArg Prod.fst eq))
    | inr b =>
      apply congrArg Sum.inr
      apply Subtype.ext
      change (a.val.1 + 1, a.val.2) = (b.val.1 + 1, b.val.2) at eq
      injection eq with first second
      exact Prod.ext (Nat.succ.inj first) second

private theorem mergeFibers_onto (e : Edge n) (es : List (Edge n)) (v : Weight n) :
    ∀ b, ∃ a, mergeFibers e es v a = b := by
  rintro ⟨⟨k, a⟩, h⟩
  cases k with
  | zero =>
    exact ⟨.inl ⟨a, (amountWeight_zero_cons e es a).symm.trans h⟩, rfl⟩
  | succ k =>
    have eq : amountWeight (e :: es) (k, a) = sub v (root e) := by
      rw [amountWeight_succ_cons] at h
      funext i
      have hi := congrFun h i
      simp only [add, sub] at hi ⊢
      omega
    exact ⟨.inr ⟨(k, a), eq⟩, rfl⟩

/-- Partition the flow fiber according to whether the leading root is used. -/
theorem kostantOn_cons (e : Edge n) (es : List (Edge n))
    (positive : ∀ d ∈ e :: es, d.1.val < d.2.val) (v : Weight n) :
      kostantOn (e :: es) v = kostantOn es v + kostantOn (e :: es) (sub v (root e)) := by
  apply count_unique (kostantOn_count (e :: es) positive v)
  apply count_of_bijection (mergeFibers e es v) (mergeFibers_inj e es v) (mergeFibers_onto e es v)
  exact count_sum (kostantOn_count es (fun d hd => positive d (by simp [hd])) v)
    (kostantOn_count (e :: es) positive (sub v (root e)))

/-- The inverse denominator as a weight-indexed coefficient function. -/
def inverseKernel (es : List (Edge n)) : Kernel n := fun v => (kostantOn es (neg v) : Int)

/-- Formal inverse coefficients are supported in nonpositive grades. -/
def GradedKernel (f : Kernel n) : Prop := ∀ v, 0 < grade v → f v = 0

theorem inverseKernel_graded (es : List (Edge n)) (positive : ∀ e ∈ es, e.1.val < e.2.val) :
    GradedKernel (inverseKernel es) := by
  intro v hv
  change ((goodAmounts es (neg v)).length : Int) = 0
  suffices empty : goodAmounts es (neg v) = [] by rw [empty]; rfl
  cases h : goodAmounts es (neg v) with
  | nil => rfl
  | cons a rest =>
    have mem : a ∈ goodAmounts es (neg v) := by simp [h]
    have weight := of_decide_eq_true (List.mem_filter.mp mem).2
    have nonnegative := (amount_bound es positive a).1
    rw [weight, grade_neg] at nonnegative
    omega

private theorem inverse_empty : inverseKernel ([] : List (Edge n)) = delta := by
  funext v
  have eq : (neg v = zero) ↔ v = zero := by
    constructor <;> intro h <;> funext i <;> have hi := congrFun h i <;> simp only [neg, zero] at hi ⊢ <;> omega
  by_cases h : v = zero
  · have hn := eq.mpr h
    simp only [inverseKernel, kostantOn, goodAmounts, grid, amountWeight, delta,
      List.filter_cons, List.filter_nil, decide_eq_true (Eq.symm hn), if_pos h,
      if_true, List.length_cons, List.length_nil]
    rfl
  · have hn : zero ≠ neg v := fun hv => h (eq.mp hv.symm)
    simp only [inverseKernel, kostantOn, goodAmounts, grid, amountWeight, delta,
      List.filter_cons, List.filter_nil, decide_eq_false hn, if_neg h, if_false, List.length_nil]
    rfl

/-- Coefficientwise inverse identity, with each geometric coefficient a finite flow count. -/
theorem denominator_inverse (es : List (Edge n)) (positive : ∀ e ∈ es, e.1.val < e.2.val) :
    denominator es (inverseKernel es) = delta := by
  induction es with
  | nil => exact inverse_empty
  | cons e es ih =>
    have tail : ∀ d ∈ es, d.1.val < d.2.val := fun d hd => positive d (by simp [hd])
    have localInverse : ((1 : Polynomial n) - monomial (neg (root e))) (inverseKernel (e :: es)) =
        inverseKernel es := by
      funext v
      simp only [apply_sub, apply_one, apply_monomial, inverseKernel]
      have translation : neg (sub v (neg (root e))) = sub (neg v) (root e) := by
        funext i
        simp only [neg, sub]
        omega
      rw [translation, kostantOn_cons e es positive (neg v), Int.natCast_add]
      omega
    simp only [denominator, List.map_cons, product_cons]
    rw [mul_comm]
    change denominator es (((1 : Polynomial n) - monomial (neg (root e))) (inverseKernel (e :: es))) = delta
    rw [localInverse, ih tail]

private theorem factor_raises_grade (e : Edge n) (positive : e.1.val < e.2.val) (v : Weight n) :
    grade v < grade (sub v (neg (root e))) := by
  rw [grade_sub, grade_neg, grade_root]
  omega

private theorem factor_injective (e : Edge n) (positive : e.1.val < e.2.val) {f g : Kernel n}
    (hf : GradedKernel f) (hg : GradedKernel g)
    (eq : ((1 : Polynomial n) - monomial (neg (root e))) f = (1 - monomial (neg (root e))) g) : f = g := by
  have go (k : Nat) : ∀ v, (-grade v).toNat = k → f v = g v := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro v key
      by_cases above : 0 < grade v
      · rw [hf v above, hg v above]
      let w := sub v (neg (root e))
      have inc : grade v < grade w := factor_raises_grade e positive v
      have atNext : f w = g w := by
        by_cases aboveNext : 0 < grade w
        · rw [hf w aboveNext, hg w aboveNext]
        · exact ih (-grade w).toNat (by omega) w rfl
      have atCurrent := congrFun eq v
      change f v - f w = g v - g w at atCurrent
      omega
  exact funext (fun v => go _ v rfl)

private theorem denominator_injective (es : List (Edge n)) (positive : ∀ e ∈ es, e.1.val < e.2.val)
    {f g : Kernel n} (hf : GradedKernel f) (hg : GradedKernel g)
    (eq : denominator es f = denominator es g) : f = g := by
  induction es generalizing f g with
  | nil => exact eq
  | cons e es ih =>
    have head : e.1.val < e.2.val := positive e (by simp)
    have tail : ∀ d ∈ es, d.1.val < d.2.val := fun d hd => positive d (by simp [hd])
    let factor : Polynomial n := 1 - monomial (neg (root e))
    have preserve {k : Kernel n} (hk : GradedKernel k) : GradedKernel (factor k) := by
      intro v hv
      change k v - k (sub v (neg (root e))) = 0
      have raised := factor_raises_grade e head v
      rw [hk v hv, hk _ (Int.lt_trans hv raised)]
      rfl
    change (factor * denominator es) f = (factor * denominator es) g at eq
    rw [mul_comm factor] at eq
    exact factor_injective e head hf hg (ih tail (preserve hf) (preserve hg) eq)

/-- The finite flow counts are the unique inverse coefficient function in the grading. -/
theorem denominator_inverse_unique (es : List (Edge n)) (positive : ∀ e ∈ es, e.1.val < e.2.val)
    {f : Kernel n} (support : GradedKernel f) (inverse : denominator es f = delta) : f = inverseKernel es :=
  denominator_injective es positive support (inverseKernel_graded es positive)
    (inverse.trans (denominator_inverse es positive).symm)

private abbrev FlowMatrix (n : Nat) := Edge n → Nat

private def readAmounts (flow : FlowMatrix n) : (es : List (Edge n)) → Amounts es
  | [] => ()
  | e :: es => (flow e, readAmounts flow es)

private def writeAmounts : (es : List (Edge n)) → Amounts es → FlowMatrix n
  | [], _, _ => 0
  | e :: es, a, d => if d = e then a.1 else writeAmounts es a.2 d

private theorem writeAmounts_zero {es : List (Edge n)} (a : Amounts es) {d : Edge n} (h : d ∉ es) :
    writeAmounts es a d = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have ne : d ≠ e := fun eq => h (by simp [eq])
    have tail : d ∉ es := fun mem => h (by simp [mem])
    simp [writeAmounts, ne, ih a.2 tail]

private theorem writeAmounts_read_of_mem (flow : FlowMatrix n) {es : List (Edge n)}
    {d : Edge n} (mem : d ∈ es) : writeAmounts es (readAmounts flow es) d = flow d := by
  induction es with
  | nil => simp at mem
  | cons e es ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [readAmounts, writeAmounts]
    · by_cases eq : d = e
      · simp [readAmounts, writeAmounts, eq]
      · simp [readAmounts, writeAmounts, eq, ih mem]

private theorem readAmounts_congr {f g : FlowMatrix n} (es : List (Edge n))
    (h : ∀ d ∈ es, f d = g d) : readAmounts f es = readAmounts g es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    exact Prod.ext (h e (by simp)) (ih (fun d hd => h d (by simp [hd])))

private theorem readAmounts_write {es : List (Edge n)} (nd : es.Nodup) (a : Amounts es) :
    readAmounts (writeAmounts es a) es = a := by
  induction es with
  | nil => cases a; rfl
  | cons e es ih =>
    obtain ⟨k, a⟩ := a
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    apply Prod.ext
    · simp [readAmounts, writeAmounts]
    · change readAmounts (writeAmounts (e :: es) (k, a)) es = a
      calc
        _ = readAmounts (writeAmounts es a) es := by
          apply readAmounts_congr
          intro d hd
          have ne : d ≠ e := fun eq => fresh (eq ▸ hd)
          simp only [writeAmounts, if_neg ne]
        _ = a := ih tail a

private theorem amountWeight_read (flow : FlowMatrix n) (es : List (Edge n)) (i : Fin n) :
    amountWeight es (readAmounts flow es) i =
      sum (es.map fun e => (flow e : Int) * root e i) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [readAmounts, amountWeight, add, nsmul, List.map_cons, sum_cons, ih]

private theorem sum_upper (xs : List (Fin n)) (ordered : xs.Pairwise (fun i j => i.val < j.val))
    (f : Edge n → Int) (lower : ∀ i j : Fin n, j.val ≤ i.val → f (i, j) = 0) :
    sum (xs.map fun i => sum (xs.map fun j => f (i, j))) = sum ((forwardPairs xs).map f) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨headLt, tail⟩ := List.pairwise_cons.mp ordered
    have dropLower : (xs.map fun j => f (j, i) + sum (xs.map fun k => f (j, k))) =
        (xs.map fun j => sum (xs.map fun k => f (j, k))) := by
      apply List.map_congr_left
      intro j hj
      rw [lower j i (Nat.le_of_lt (headLt j hj)), Int.zero_add]
    simp only [List.map_cons, sum_cons, forwardPairs, List.map_append, sum_append, List.map_map]
    change (f (i, i) + sum (xs.map fun j => f (i, j))) +
        sum (xs.map fun j => f (j, i) + sum (xs.map fun k => f (j, k))) = _
    rw [lower i i (Nat.le_refl _), Int.zero_add, dropLower, ih tail]
    rfl

private theorem flowBalance_read (flow : FlowMatrix n)
    (lower : ∀ i j : Fin n, j.val ≤ i.val → flow (i, j) = 0) (i : Fin n) :
    flowBalance (fun j k => flow (j, k)) i =
      amountWeight (positiveRoots n) (readAmounts flow (positiveRoots n)) i := by
  rw [amountWeight_read, positiveRoots, ← sum_upper (rows n) (rows_increasing n)
    (fun e => (flow e : Int) * root e i)]
  · simp only [flowBalance, root, rows, sum_int_eq_list_sum]
  · intro j k h
    rw [lower j k h]
    simp

/-- The nonnegative multiplicities of upper-triangular edges give exactly the K126 matrices. -/
def toRootDecomposition (v : Weight n) (a : FlowFiber (positiveRoots n) v) : RootDecomposition v := by
  let es := positiveRoots n
  let f := writeAmounts es a.val
  have lower : ∀ i j : Fin n, j.val ≤ i.val → f (i, j) = 0 := by
    intro i j h
    apply writeAmounts_zero
    intro mem
    exact (Nat.not_lt_of_ge h) ((mem_positiveRoots (i, j)).mp mem)
  exact ⟨fun i j => f (i, j), lower, fun i =>
    (flowBalance_read f lower i).trans (congrFun ((congrArg (amountWeight es)
      (readAmounts_write (positiveRoots_nodup n) a.val)).trans a.property) i)⟩

private theorem toRootDecomposition_inj (v : Weight n) :
    ∀ ⦃a b⦄, toRootDecomposition v a = toRootDecomposition v b → a = b := by
  intro a b eq
  have same : writeAmounts (positiveRoots n) a.val = writeAmounts (positiveRoots n) b.val := by
    funext d
    obtain ⟨i, j⟩ := d
    exact congrFun (congrFun (congrArg Subtype.val eq) i) j
  apply Subtype.ext
  have h := congrArg (fun f => readAmounts f (positiveRoots n)) same
  simpa only [readAmounts_write (positiveRoots_nodup n)] using h

private theorem toRootDecomposition_onto (v : Weight n) :
    ∀ b, ∃ a, toRootDecomposition v a = b := by
  intro b
  let f : FlowMatrix n := fun e => b.val e.1 e.2
  have lower : ∀ i j : Fin n, j.val ≤ i.val → f (i, j) = 0 := b.property.1
  have h : amountWeight (positiveRoots n) (readAmounts f (positiveRoots n)) = v := by
    funext i
    exact (flowBalance_read f lower i).symm.trans (b.property.2 i)
  refine ⟨⟨readAmounts f (positiveRoots n), h⟩, ?_⟩
  apply Subtype.ext
  funext i j
  change writeAmounts (positiveRoots n) (readAmounts f (positiveRoots n)) (i, j) = f (i, j)
  by_cases mem : (i, j) ∈ positiveRoots n
  · exact writeAmounts_read_of_mem f mem
  · exact (writeAmounts_zero _ mem).trans (lower i j (Nat.le_of_not_gt (fun h =>
      mem ((mem_positiveRoots (i, j)).mpr h)))).symm

/-- The Type A Kostant partition function with the prescribed incidence orientation. -/
def kostant (v : Weight n) : Nat := kostantOn (positiveRoots n) v

/-- Every K126 root decomposition fiber has this concrete, finite cardinality. -/
theorem kostant_count (v : Weight n) : HasCount (RootDecomposition v) (kostant v) :=
  count_of_bijection (toRootDecomposition v) (toRootDecomposition_inj v) (toRootDecomposition_onto v)
    (kostantOn_count (positiveRoots n) (fun e => (mem_positiveRoots e).mp) v)

/-- The normalized Weyl denominator acts on `v ↦ K(-v)` as the delta function. -/
theorem kostant_inverse (n : Nat) : denominator (positiveRoots n) (fun v => (kostant (neg v) : Int)) = delta :=
  denominator_inverse (positiveRoots n) (fun e => (mem_positiveRoots e).mp)

end EhrhartCells.TypeA
