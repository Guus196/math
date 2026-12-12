import KostantWeakCompositions

namespace EhrhartCells.TypeA.Kostant

def scale (q : Int) (a : Lattice n) : Lattice n := fun i => q * a i

theorem scale_nat (q : Nat) (a : Lattice n) : scale q a = multiples q a := rfl

theorem weightedSum_scale (c a : Lattice n) (q : Int) :
    weightedSum c (scale q a) = q * weightedSum c a := by
  unfold weightedSum
  rw [← sum_map_mul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [scale]
  ac_rfl

/-- A block of copies of one edge and a linear form that extracts its flow.
    On a forest the form can be the indicator of the source-side cut. -/
structure CutBlock (n : Nat) where
  edge : Root n
  degree : Nat
  normal : Lattice n

def CutBlock.flow (b : CutBlock n) (v : Lattice n) : Int := weightedSum b.normal v

def CutBlock.remainder (b : CutBlock n) (v : Lattice n) : Lattice n :=
  sub v (scale (b.flow v) b.edge.vector)

def CutBlock.separates (b : CutBlock n) (rest : List (Root n)) : Prop :=
  b.flow b.edge.vector = 1 ∧ ∀ a ∈ rest, b.flow a.vector = 0

def expand : List (CutBlock n) → List (Root n)
  | [] => []
  | b :: bs => List.replicate (b.degree + 1) b.edge ++ expand bs

def CutCertificate : List (CutBlock n) → Prop
  | [] => True
  | b :: bs => b.separates (expand bs) ∧ CutCertificate bs

def coordinateNormal (i : Fin n) : Lattice n := fun j => if j = i then 1 else 0

theorem weightedSum_coordinate (i : Fin n) (v : Lattice n) :
    weightedSum (coordinateNormal i) v = v i := by
  unfold weightedSum
  have eq : (fun j => coordinateNormal i j * v j) = fun j => if j = i then v j else 0 := by
    funext j
    by_cases h : j = i <;> simp [coordinateNormal, h]
  rw [eq, sum_map_indicator v i _ (vertices_nodup n), if_pos (mem_vertices i)]

theorem group_occurrences (a : Root n) (roots : List (Root n)) :
    roots.Perm (List.replicate (roots.count a) a ++ roots.filter (fun b => decide (b ≠ a))) := by
  induction roots with
  | nil => rfl
  | cons b bs ih =>
    by_cases eq : b = a
    · subst b
      simpa only [List.count_cons_self, List.replicate_succ, List.cons_append, List.filter_cons,
        ne_self_iff_false, decide_false, Bool.false_eq_true, if_false] using ih.cons a
    · simpa only [List.count_cons_of_ne eq, List.filter_cons, decide_eq_true_eq, if_pos eq] using
        List.perm_cons_append_cons b ih

def blockValue (b : CutBlock n) (k : Nat) (f : Coeff n) : Coeff n :=
  fun v => weakInt k (b.flow v) * f (b.remainder v)

theorem CutBlock.flow_sub_edge (b : CutBlock n) (hb : b.flow b.edge.vector = 1)
    (v : Lattice n) : b.flow (sub v b.edge.vector) = b.flow v - 1 := by
  unfold CutBlock.flow at hb ⊢
  rw [weightedSum_sub, hb]

theorem CutBlock.remainder_sub_edge (b : CutBlock n) (hb : b.flow b.edge.vector = 1)
    (v : Lattice n) : b.remainder (sub v b.edge.vector) = b.remainder v := by
  unfold CutBlock.remainder
  rw [b.flow_sub_edge hb]
  funext i
  simp only [sub, scale, Int.sub_mul, Int.one_mul]
  omega

theorem CutBlock.remainder_of_flow_zero (b : CutBlock n) (v : Lattice n)
    (h : b.flow v = 0) : b.remainder v = v := by
  funext i
  simp [CutBlock.remainder, h, sub, scale]

theorem blockValue_below (b : CutBlock n) (k : Nat) {f : Coeff n}
    (hf : VanishesBelow (grading n) 0 f) : VanishesBelow (grading n) 0 (blockValue b k f) := by
  intro v hv
  by_cases neg : b.flow v < 0
  · simp [blockValue, weakInt, neg]
  · have hh : (grading n).height (b.remainder v) < 0 := by
      unfold CutBlock.remainder
      rw [Grading.sub_height]
      have h := weightedSum_scale (fun i : Fin n => (n : Int) - i.val) b.edge.vector (b.flow v)
      change (grading n).height (scale (b.flow v) b.edge.vector) =
        b.flow v * (grading n).height b.edge.vector at h
      rw [h]
      have nonneg := Int.mul_nonneg (show 0 ≤ b.flow v by omega) (Int.le_of_lt (root_positive b.edge))
      omega
    simp [blockValue, hf _ hh]

theorem blockValue_difference (b : CutBlock n) (hb : b.flow b.edge.vector = 1)
    (k : Nat) (f : Coeff n) :
    D b.edge.vector (blockValue b (k + 1) f) = blockValue b k f := by
  funext v
  simp only [D, T, blockValue, b.remainder_sub_edge hb, b.flow_sub_edge hb, ← Int.sub_mul,
    weakInt_difference]

theorem blockValue_difference_zero (b : CutBlock n) (hb : b.flow b.edge.vector = 1)
    (f : Coeff n) (support : ∀ v, b.flow v ≠ 0 → f v = 0) :
    D b.edge.vector (blockValue b 0 f) = f := by
  funext v
  simp only [D, T, blockValue, b.remainder_sub_edge hb, b.flow_sub_edge hb, ← Int.sub_mul, weakInt_zero]
  by_cases h : b.flow v = 0
  · simp [h, b.remainder_of_flow_zero v h]
  · simp [h, support v h]

theorem coefficient_block (b : CutBlock n) (rest : List (Root n)) (sep : b.separates rest) (k : Nat) :
    coefficient (List.replicate (k + 1) b.edge ++ rest) = blockValue b k (coefficient rest) := by
  have hb := root_positive b.edge
  have base := coefficient_below rest
  induction k with
  | zero =>
    change S (grading n) 0 b.edge.vector (coefficient rest) = _
    apply D_injective_below hb (S_below (Int.le_of_lt hb) base) (blockValue_below b 0 base)
    rw [D_S hb base, blockValue_difference_zero b sep.1]
    exact coefficient_supported_on_form b.normal rest sep.2
  | succ k ih =>
    change S (grading n) 0 b.edge.vector (coefficient (List.replicate (k + 1) b.edge ++ rest)) = _
    apply D_injective_below hb (S_below (Int.le_of_lt hb) (coefficient_below _))
      (blockValue_below b (k + 1) base)
    rw [D_S hb (coefficient_below _), blockValue_difference b sep.1, ih]

def forestValue : List (CutBlock n) → Coeff n
  | [] => delta
  | b :: bs => blockValue b b.degree (forestValue bs)

/-- The exact coefficient formula for the certified forest, including all
    zero-flow walls and all weights outside its span. -/
theorem coefficient_forest (blocks : List (CutBlock n)) (cert : CutCertificate blocks) :
    coefficient (expand blocks) = forestValue blocks := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨sep, tail⟩ := cert
    change coefficient (List.replicate (b.degree + 1) b.edge ++ expand bs) = _
    rw [coefficient_block b _ sep, ih tail]
    rfl

def forestFlows : List (CutBlock n) → Lattice n → List Int
  | [], _ => []
  | b :: bs, v => b.flow v :: forestFlows bs (b.remainder v)

def forestResidual : List (CutBlock n) → Lattice n → Lattice n
  | [], v => v
  | b :: bs, v => forestResidual bs (b.remainder v)

def forestBalance : List (CutBlock n) → List Int → Lattice n
  | b :: bs, q :: qs => add (scale q b.edge.vector) (forestBalance bs qs)
  | _, _ => zero

private theorem forestBalance_annihilated (c : Lattice n) (blocks : List (CutBlock n)) (qs : List Int)
    (h : ∀ a ∈ expand blocks, weightedSum c a.vector = 0) :
    weightedSum c (forestBalance blocks qs) = 0 := by
  induction blocks generalizing qs with
  | nil => exact weightedSum_zero c
  | cons b bs ih =>
    cases qs with
    | nil => exact weightedSum_zero c
    | cons q qs =>
      have hb : b.edge ∈ expand (b :: bs) := by
        simp [expand]
      have hbs : ∀ a ∈ expand bs, weightedSum c a.vector = 0 := by
        intro a ha
        exact h a (List.mem_append.mpr (Or.inr ha))
      simp [forestBalance, weightedSum_add, weightedSum_scale, h _ hb, ih qs hbs]

private theorem forestFlows_length (blocks : List (CutBlock n)) (v : Lattice n) :
    (forestFlows blocks v).length = blocks.length := by
  induction blocks generalizing v with
  | nil => rfl
  | cons b bs ih => simp [forestFlows, ih]

private theorem reconstruct_forest (blocks : List (CutBlock n)) (v : Lattice n) :
    add (forestBalance blocks (forestFlows blocks v)) (forestResidual blocks v) = v := by
  induction blocks generalizing v with
  | nil => exact zero_add v
  | cons b bs ih =>
    simp only [forestFlows, forestResidual, forestBalance, add_assoc, ih]
    exact sub_add_cancel _ _

private theorem extract_forest (blocks : List (CutBlock n)) (cert : CutCertificate blocks)
    (qs : List Int) (len : qs.length = blocks.length) :
    forestFlows blocks (forestBalance blocks qs) = qs ∧
      forestResidual blocks (forestBalance blocks qs) = zero := by
  induction blocks generalizing qs with
  | nil =>
    have eq : qs = [] := List.eq_nil_of_length_eq_zero len
    subst qs
    exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    cases qs with
    | nil => simp at len
    | cons q qs =>
      obtain ⟨hb, ht⟩ := cert
      have flow : b.flow (forestBalance (b :: bs) (q :: qs)) = q := by
        change weightedSum b.normal (add (scale q b.edge.vector) (forestBalance bs qs)) = q
        rw [weightedSum_add, weightedSum_scale, forestBalance_annihilated b.normal bs qs hb.2]
        change q * b.flow b.edge.vector + 0 = q
        simp [hb.1]
      have rem : b.remainder (forestBalance (b :: bs) (q :: qs)) = forestBalance bs qs := by
        unfold CutBlock.remainder
        rw [flow, forestBalance, add_sub_cancel]
      obtain ⟨eq, zero⟩ := ih ht qs (by simpa using len)
      simp only [forestFlows, forestResidual, flow, rem, eq, zero, and_self]

/-- Every integer forest balance has exactly the extracted edge flows.
    A zero terminal residual is precisely the existence condition. -/
theorem forest_flow_iff (blocks : List (CutBlock n)) (cert : CutCertificate blocks)
    (v : Lattice n) (qs : List Int) :
    (qs.length = blocks.length ∧ forestBalance blocks qs = v) ↔
      (qs = forestFlows blocks v ∧ forestResidual blocks v = zero) := by
  constructor
  · intro ⟨len, eq⟩
    obtain ⟨flows, res⟩ := extract_forest blocks cert qs len
    rw [eq] at flows res
    exact ⟨flows.symm, res⟩
  · rintro ⟨rfl, res⟩
    refine ⟨forestFlows_length blocks v, ?_⟩
    have h := reconstruct_forest blocks v
    have addZero (w : Lattice n) : add w zero = w := by rw [add_comm, zero_add]
    rwa [res, addZero] at h

def forestAdmissible : List (CutBlock n) → Lattice n → Prop
  | [], v => ∀ i, v i = 0
  | b :: bs, v => 0 ≤ b.flow v ∧ forestAdmissible bs (b.remainder v)

def forestDenominator : List (CutBlock n) → Int
  | [] => 1
  | b :: bs => factorial b.degree * forestDenominator bs

def forestNumerator : List (CutBlock n) → Lattice n → Int
  | [], _ => 1
  | b :: bs, v => rising b.degree (b.flow v) * forestNumerator bs (b.remainder v)

theorem forestDenominator_positive (blocks : List (CutBlock n)) : 0 < forestDenominator blocks := by
  induction blocks with
  | nil => change (0 : Int) < 1; decide
  | cons b bs ih => exact Int.mul_pos (factorial_positive b.degree) ih

open Classical in
theorem cleared_forest_value (blocks : List (CutBlock n)) (v : Lattice n) :
    forestDenominator blocks * forestValue blocks v =
      if forestAdmissible blocks v then forestNumerator blocks v else 0 := by
  induction blocks generalizing v with
  | nil =>
    by_cases h : ∀ i, v i = 0 <;>
      simp [forestDenominator, forestValue, forestAdmissible, forestNumerator, delta, h]
  | cons b bs ih =>
    have eq : forestDenominator (b :: bs) * forestValue (b :: bs) v =
        (factorial b.degree * weakInt b.degree (b.flow v)) *
          (forestDenominator bs * forestValue bs (b.remainder v)) := by
      simp only [forestDenominator, forestValue, blockValue]
      ac_rfl
    rw [eq, ih (b.remainder v)]
    by_cases h : 0 ≤ b.flow v
    · rw [factorial_weakInt _ _ h]
      by_cases good : forestAdmissible bs (b.remainder v) <;>
        simp [forestAdmissible, forestNumerator, good, h]
    · simp [weakInt, show b.flow v < 0 by omega, forestAdmissible, h]

end EhrhartCells.TypeA.Kostant
