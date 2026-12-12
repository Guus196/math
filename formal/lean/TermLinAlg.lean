/-!
# Terminal case of effective §2.2, part 1: a linear-algebra kernel (Lean 4.19.0 core only)

Day-12 round `terminal`. Lean core has no linear algebra, so this module develops, from the
axioms of a field and a vector space, exactly what the length calculus of effective §1.5 and the
rank bound of effective §1.1 need:

* linear combinations `lcf c l = Σ_i c i • l[i]` of finite lists, spans and independence;
* the **Steinitz exchange lemma** (`steinitz`): an independent list inside the span of `n`
  vectors has at most `n` members;
* the dimension of a subspace of a finitely generated space (`dim`), its monotonicity, bases,
  extension of independent lists to bases, and the equality criterion `eq_of_le_dim`;
* **Grassmann's formula** `dim (X ⊓ Y) + dim (X ⊔ Y) = dim X + dim Y` (`grassmann`);
* the **image bound** `dim (J ⊔ f Y) + dim X ≤ dim (J ⊔ f X) + dim Y` for a linear map `f` and
  subspaces `X ⊆ Y` (`image_bound`), the relative form of "a surjection does not increase length".

No field is fixed: every statement holds for an arbitrary field `K` (`LField`), in particular for
the algebraically closed fields of characteristic zero used in effective §1.
-/

namespace TermLin

/-! ## 1. Fields and vector spaces -/

/-- A field, by its axioms. -/
class LField (K : Type) extends Add K, Mul K, Neg K, Zero K where
  one : K
  inv : K → K
  add_assoc : ∀ a b c : K, a + b + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  zero_add : ∀ a : K, 0 + a = a
  neg_add : ∀ a : K, -a + a = 0
  mul_assoc : ∀ a b c : K, a * b * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  one_mul : ∀ a : K, one * a = a
  mul_add : ∀ a b c : K, a * (b + c) = a * b + a * c
  inv_mul : ∀ a : K, a ≠ 0 → inv a * a = one
  zero_ne_one : (0 : K) ≠ one

/-- The inverse, written `a⁻¹`. -/
postfix:max "⁻¹" => LField.inv

/-- A vector space over `K`, by its axioms. -/
class LVec (K : Type) (V : Type) [LField K] extends Add V, Neg V, Zero V where
  smul : K → V → V
  add_assoc : ∀ x y z : V, x + y + z = x + (y + z)
  add_comm : ∀ x y : V, x + y = y + x
  zero_add : ∀ x : V, 0 + x = x
  neg_add : ∀ x : V, -x + x = 0
  smul_add : ∀ (a : K) (x y : V), smul a (x + y) = smul a x + smul a y
  add_smul : ∀ (a b : K) (x : V), smul (a + b) x = smul a x + smul b x
  mul_smul : ∀ (a b : K) (x : V), smul (a * b) x = smul a (smul b x)
  one_smul : ∀ x : V, smul (LField.one : K) x = x

/-- Scalar multiplication, written `a • x`. -/
infixr:73 " • " => LVec.smul

section FieldLemmas

variable {K : Type} [LField K]

theorem f_add_zero (a : K) : a + 0 = a := by rw [LField.add_comm]; exact LField.zero_add a

theorem f_add_neg (a : K) : a + -a = 0 := by rw [LField.add_comm]; exact LField.neg_add a

theorem f_add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have e : -a + (a + b) = -a + (a + c) := by rw [h]
  rwa [← LField.add_assoc, ← LField.add_assoc, LField.neg_add, LField.zero_add,
    LField.zero_add] at e

theorem f_mul_zero (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← LField.mul_add, LField.zero_add, f_add_zero]
  exact f_add_left_cancel h

theorem f_zero_mul (a : K) : 0 * a = 0 := by rw [LField.mul_comm]; exact f_mul_zero a

theorem f_mul_one (a : K) : a * LField.one = a := by rw [LField.mul_comm]; exact LField.one_mul a

theorem f_add_mul (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [LField.mul_comm, LField.mul_add, LField.mul_comm c a, LField.mul_comm c b]

theorem f_eq_neg_of_add_eq_zero {x y : K} (h : x + y = 0) : x = -y := by
  have e : x + y + -y = 0 + -y := by rw [h]
  rwa [LField.add_assoc, f_add_neg, f_add_zero, LField.zero_add] at e

theorem f_neg_mul (a b : K) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by rw [← f_add_mul, LField.neg_add, f_zero_mul]
  exact f_eq_neg_of_add_eq_zero h

theorem f_mul_eq_zero {a b : K} (h : a * b = 0) (ha : a ≠ 0) : b = 0 := by
  have e : a⁻¹ * (a * b) = a⁻¹ * 0 := by rw [h]
  rwa [← LField.mul_assoc, LField.inv_mul _ ha, LField.one_mul, f_mul_zero] at e

end FieldLemmas

section VecLemmas

variable {K : Type} [LField K] {V : Type} [LVec K V]

theorem v_add_zero (x : V) : x + 0 = x := by rw [LVec.add_comm (K := K)]; exact LVec.zero_add (K := K) x

theorem v_add_neg (x : V) : x + -x = 0 := by
  rw [LVec.add_comm (K := K)]; exact LVec.neg_add (K := K) x

theorem v_add_left_cancel {x y z : V} (h : x + y = x + z) : y = z := by
  have e : -x + (x + y) = -x + (x + z) := by rw [h]
  rwa [← LVec.add_assoc (K := K), ← LVec.add_assoc (K := K), LVec.neg_add (K := K),
    LVec.zero_add (K := K), LVec.zero_add (K := K)] at e

theorem v_smul_zero (a : K) : a • (0 : V) = 0 := by
  have h : a • (0 : V) + a • (0 : V) = a • (0 : V) + 0 := by
    rw [← LVec.smul_add, LVec.zero_add (K := K), v_add_zero (K := K)]
  exact v_add_left_cancel (K := K) h

theorem v_zero_smul (x : V) : (0 : K) • x = 0 := by
  have h : (0 : K) • x + (0 : K) • x = (0 : K) • x + 0 := by
    rw [← LVec.add_smul, LField.zero_add, v_add_zero (K := K)]
  exact v_add_left_cancel (K := K) h

theorem v_eq_neg_of_add_eq_zero {x y : V} (h : x + y = 0) : x = -y := by
  have e : x + y + -y = 0 + -y := by rw [h]
  rwa [LVec.add_assoc (K := K), v_add_neg (K := K), v_add_zero (K := K),
    LVec.zero_add (K := K)] at e

theorem v_neg_smul (a : K) (x : V) : (-a) • x = -(a • x) := by
  have h : (-a) • x + a • x = 0 := by rw [← LVec.add_smul, LField.neg_add, v_zero_smul]
  exact v_eq_neg_of_add_eq_zero (K := K) h

theorem v_smul_neg (a : K) (x : V) : a • (-x) = -(a • x) := by
  have h : a • (-x) + a • x = 0 := by rw [← LVec.smul_add, LVec.neg_add (K := K), v_smul_zero]
  exact v_eq_neg_of_add_eq_zero (K := K) h

theorem v_neg_neg (x : V) : -(-x) = x := by
  have h : x + -x = 0 := v_add_neg (K := K) x
  exact (v_eq_neg_of_add_eq_zero (K := K) h).symm

theorem v_add_add_add_comm (x y z w : V) : x + y + (z + w) = x + z + (y + w) := by
  rw [LVec.add_assoc (K := K), LVec.add_assoc (K := K)]
  congr 1
  rw [← LVec.add_assoc (K := K), ← LVec.add_assoc (K := K), LVec.add_comm (K := K) y z]

theorem v_neg_add_eq (x y : V) : -(x + y) = -x + -y := by
  have h : (-x + -y) + (x + y) = 0 := by
    rw [v_add_add_add_comm (K := K), LVec.neg_add (K := K), LVec.neg_add (K := K),
      LVec.zero_add (K := K)]
  exact (v_eq_neg_of_add_eq_zero (K := K) h).symm

theorem v_smul_eq_zero {a : K} {x : V} (h : a • x = 0) (ha : a ≠ 0) : x = 0 := by
  have e : a⁻¹ • (a • x) = a⁻¹ • (0 : V) := by rw [h]
  rwa [← LVec.mul_smul, LField.inv_mul _ ha, LVec.one_smul, v_smul_zero] at e

end VecLemmas

/-! ## 2. Linear combinations of lists, spans, independence -/

section Coef

variable {K : Type}

/-- `c` with the value `e` inserted at position `n`. -/
def insertAt (c : Nat → K) (n : Nat) (e : K) (i : Nat) : K :=
  if i < n then c i else if i = n then e else c (i - 1)

theorem insertAt_lt (c : Nat → K) {n i : Nat} (e : K) (h : i < n) : insertAt c n e i = c i := by
  show (if i < n then c i else if i = n then e else c (i - 1)) = c i
  rw [if_pos h]

theorem insertAt_self (c : Nat → K) (n : Nat) (e : K) : insertAt c n e n = e := by
  show (if n < n then c n else if n = n then e else c (n - 1)) = e
  rw [if_neg (Nat.lt_irrefl n), if_pos rfl]

theorem insertAt_gt (c : Nat → K) {n i : Nat} (e : K) (h : n < i) :
    insertAt c n e i = c (i - 1) := by
  show (if i < n then c i else if i = n then e else c (i - 1)) = c (i - 1)
  rw [if_neg (by omega), if_neg (by omega)]

/-- Concatenation of coefficient functions: `c` on `[0, n)`, then `d` shifted. -/
def catf (c : Nat → K) (n : Nat) (d : Nat → K) (i : Nat) : K :=
  if i < n then c i else d (i - n)

theorem catf_lt (c : Nat → K) {n i : Nat} (d : Nat → K) (h : i < n) : catf c n d i = c i := by
  show (if i < n then c i else d (i - n)) = c i
  rw [if_pos h]

theorem catf_add (c : Nat → K) (n i : Nat) (d : Nat → K) : catf c n d (i + n) = d i := by
  show (if i + n < n then c (i + n) else d (i + n - n)) = d i
  rw [if_neg (by omega), Nat.add_sub_cancel]

end Coef

section Lists

variable {K : Type} [LField K] {V : Type} [LVec K V]

/-- `lcf c l = Σ_i c i • l[i]`. -/
def lcf (c : Nat → K) : List V → V
  | [] => 0
  | v :: l => c 0 • v + lcf (fun i => c (i + 1)) l

theorem lcf_nil (c : Nat → K) : lcf c ([] : List V) = 0 := rfl

theorem lcf_cons (c : Nat → K) (v : V) (l : List V) :
    lcf c (v :: l) = c 0 • v + lcf (fun i => c (i + 1)) l := rfl

theorem lcf_congr : ∀ (l : List V) (c d : Nat → K), (∀ i, i < l.length → c i = d i) →
    lcf c l = lcf d l
  | [], _, _, _ => rfl
  | v :: l, c, d, h => by
    rw [lcf_cons, lcf_cons, h 0 (by rw [List.length_cons]; omega),
      lcf_congr l (fun i => c (i + 1)) (fun i => d (i + 1))
        (fun i hi => h (i + 1) (by rw [List.length_cons]; omega))]

theorem lcf_zero : ∀ (l : List V), lcf (fun _ => (0 : K)) l = 0
  | [] => rfl
  | v :: l => by
    show (0 : K) • v + lcf (fun _ => (0 : K)) l = 0
    rw [v_zero_smul, lcf_zero l, LVec.zero_add (K := K)]

theorem lcf_eq_zero {l : List V} {c : Nat → K} (h : ∀ i, i < l.length → c i = 0) :
    lcf c l = 0 := by
  rw [lcf_congr l c (fun _ => 0) h]; exact lcf_zero l

theorem lcf_add : ∀ (l : List V) (c d : Nat → K),
    lcf (fun i => c i + d i) l = lcf c l + lcf d l
  | [], _, _ => by show (0 : V) = 0 + 0; rw [LVec.zero_add (K := K)]
  | v :: l, c, d => by
    show (c 0 + d 0) • v + lcf (fun i => c (i + 1) + d (i + 1)) l =
      (c 0 • v + lcf (fun i => c (i + 1)) l) + (d 0 • v + lcf (fun i => d (i + 1)) l)
    rw [LVec.add_smul, lcf_add l, v_add_add_add_comm (K := K)]

theorem lcf_smul : ∀ (l : List V) (a : K) (c : Nat → K),
    lcf (fun i => a * c i) l = a • lcf c l
  | [], a, _ => by show (0 : V) = a • (0 : V); rw [v_smul_zero]
  | v :: l, a, c => by
    show (a * c 0) • v + lcf (fun i => a * c (i + 1)) l =
      a • (c 0 • v + lcf (fun i => c (i + 1)) l)
    rw [LVec.mul_smul, lcf_smul l, LVec.smul_add]

theorem lcf_append : ∀ (l₁ l₂ : List V) (c : Nat → K),
    lcf c (l₁ ++ l₂) = lcf c l₁ + lcf (fun i => c (i + l₁.length)) l₂
  | [], l₂, c => by
    show lcf c l₂ = 0 + lcf c l₂
    rw [LVec.zero_add (K := K)]
  | v :: l₁, l₂, c => by
    show c 0 • v + lcf (fun i => c (i + 1)) (l₁ ++ l₂) =
      (c 0 • v + lcf (fun i => c (i + 1)) l₁) + lcf (fun i => c (i + (l₁.length + 1))) l₂
    rw [lcf_append l₁ l₂ (fun i => c (i + 1)), LVec.add_assoc (K := K)]
    rfl

theorem lcf_catf (c d : Nat → K) (l₁ l₂ : List V) :
    lcf (catf c l₁.length d) (l₁ ++ l₂) = lcf c l₁ + lcf d l₂ := by
  rw [lcf_append]
  congr 1
  · exact lcf_congr l₁ _ _ (fun i hi => catf_lt c d hi)
  · exact lcf_congr l₂ _ _ (fun i _ => catf_add c l₁.length i d)

/-- `x` lies in the span of the list `l`. -/
def InSpan (K : Type) {V : Type} [LField K] [LVec K V] (l : List V) (x : V) : Prop :=
  ∃ c : Nat → K, lcf c l = x

/-- The list `l` is linearly independent. -/
def Indep (K : Type) {V : Type} [LField K] [LVec K V] (l : List V) : Prop :=
  ∀ c : Nat → K, lcf c l = 0 → ∀ i, i < l.length → c i = 0

theorem span_zero (l : List V) : InSpan K l 0 := ⟨fun _ => 0, lcf_zero l⟩

theorem span_add {l : List V} {x y : V} (hx : InSpan K l x) (hy : InSpan K l y) :
    InSpan K l (x + y) := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨d, rfl⟩ := hy
  exact ⟨fun i => c i + d i, lcf_add l c d⟩

theorem span_smul {l : List V} {x : V} (a : K) (hx : InSpan K l x) : InSpan K l (a • x) := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨fun i => a * c i, lcf_smul l a c⟩

theorem span_neg {l : List V} {x : V} (hx : InSpan K l x) : InSpan K l (-x) := by
  have h := span_smul (-(LField.one : K)) hx
  rwa [v_neg_smul, LVec.one_smul] at h

theorem span_nil {x : V} (h : InSpan K ([] : List V) x) : x = 0 := by
  obtain ⟨c, hc⟩ := h; rw [← hc]; rfl

theorem span_append_left {l₁ : List V} (l₂ : List V) {x : V} (h : InSpan K l₁ x) :
    InSpan K (l₁ ++ l₂) x := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨catf c l₁.length (fun _ => 0), ?_⟩
  rw [lcf_catf, lcf_zero, v_add_zero (K := K)]

theorem span_append_right (l₁ : List V) {l₂ : List V} {x : V} (h : InSpan K l₂ x) :
    InSpan K (l₁ ++ l₂) x := by
  obtain ⟨d, rfl⟩ := h
  refine ⟨catf (fun _ => 0) l₁.length d, ?_⟩
  rw [lcf_catf, lcf_zero, LVec.zero_add (K := K)]

theorem span_mem {l : List V} {x : V} (h : x ∈ l) : InSpan K l x := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  apply span_append_right s
  refine ⟨fun i => if i = 0 then LField.one else 0, ?_⟩
  show (if 0 = 0 then LField.one else 0) • x +
    lcf (fun i => if i + 1 = 0 then (LField.one : K) else 0) t = x
  rw [if_pos rfl, LVec.one_smul, lcf_eq_zero (fun i _ => by simp), v_add_zero (K := K)]

/-- If every member of `l` lies in the span of `l'`, so does every element of the span of `l`. -/
theorem span_trans {l l' : List V} (h : ∀ v ∈ l, InSpan K l' v) {x : V} (hx : InSpan K l x) :
    InSpan K l' x := by
  obtain ⟨c, rfl⟩ := hx
  induction l generalizing c with
  | nil => exact span_zero l'
  | cons v l ih =>
    rw [lcf_cons]
    exact span_add (span_smul _ (h v (List.mem_cons_self ..)))
      (ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) _)

theorem indep_head_ne_zero {v : V} {l : List V} (h : Indep K (v :: l)) : v ≠ 0 := by
  intro hv
  have := h (fun i => if i = 0 then LField.one else 0) (by
    show (if 0 = 0 then LField.one else 0) • v +
      lcf (fun i => if i + 1 = 0 then (LField.one : K) else 0) l = 0
    rw [if_pos rfl, LVec.one_smul, hv, lcf_eq_zero (fun i _ => by simp), v_add_zero (K := K)])
    0 (by rw [List.length_cons]; omega)
  have h1 : (if (0 : Nat) = 0 then (LField.one : K) else 0) = 0 := this
  rw [if_pos rfl] at h1
  exact LField.zero_ne_one h1.symm

theorem indep_cons {l : List V} {x : V} (hl : Indep K l) (hx : ¬ InSpan K l x) :
    Indep K (x :: l) := by
  intro c hc i hi
  have hc' : c 0 • x + lcf (fun i => c (i + 1)) l = 0 := hc
  have h0 : c 0 = 0 := by
    apply Classical.byContradiction
    intro hne
    apply hx
    refine ⟨fun i => -(c 0)⁻¹ * c (i + 1), ?_⟩
    rw [lcf_smul]
    have e : c 0 • x = -(lcf (fun i => c (i + 1)) l) := v_eq_neg_of_add_eq_zero (K := K) hc'
    calc -(c 0)⁻¹ • lcf (fun i => c (i + 1)) l
        = (c 0)⁻¹ • (-(lcf (fun i => c (i + 1)) l)) := by rw [v_neg_smul, v_smul_neg]
      _ = (c 0)⁻¹ • (c 0 • x) := by rw [e]
      _ = x := by rw [← LVec.mul_smul, LField.inv_mul _ hne, LVec.one_smul]
  have hrest : lcf (fun i => c (i + 1)) l = 0 := by
    rwa [h0, v_zero_smul, LVec.zero_add (K := K)] at hc'
  cases i with
  | zero => exact h0
  | succ i => exact hl _ hrest i (by rw [List.length_cons] at hi; omega)

theorem indep_snoc {l : List V} {x : V} (hl : Indep K l) (hx : ¬ InSpan K l x) :
    Indep K (l ++ [x]) := by
  intro c hc i hi
  have hc' : lcf c l + (c (0 + l.length) • x + 0) = 0 := by
    rw [lcf_append] at hc; exact hc
  rw [v_add_zero (K := K), Nat.zero_add] at hc'
  have hn : c l.length = 0 := by
    apply Classical.byContradiction
    intro hne
    apply hx
    refine ⟨fun i => -(c l.length)⁻¹ * c i, ?_⟩
    rw [lcf_smul]
    have e : c l.length • x = -(lcf c l) := by
      rw [LVec.add_comm (K := K)] at hc'; exact v_eq_neg_of_add_eq_zero (K := K) hc'
    calc -(c l.length)⁻¹ • lcf c l
        = (c l.length)⁻¹ • (-(lcf c l)) := by rw [v_neg_smul, v_smul_neg]
      _ = (c l.length)⁻¹ • (c l.length • x) := by rw [e]
      _ = x := by rw [← LVec.mul_smul, LField.inv_mul _ hne, LVec.one_smul]
  have hrest : lcf c l = 0 := by rwa [hn, v_zero_smul, v_add_zero (K := K)] at hc'
  rw [List.length_append, List.length_cons, List.length_nil] at hi
  by_cases hil : i < l.length
  · exact hl c hrest i hil
  · have : i = l.length := by omega
    rw [this]; exact hn

/-- `dotf c l = Σ_i c i * l[i]`. -/
def dotf (c : Nat → K) : List K → K
  | [] => 0
  | a :: l => c 0 * a + dotf (fun i => c (i + 1)) l

theorem lcf_map_add_smul (g : V → K) (w0 : V) : ∀ (l : List V) (c : Nat → K),
    lcf c (l.map (fun w => w + g w • w0)) = lcf c l + dotf c (l.map g) • w0
  | [], c => by
    show (0 : V) = 0 + (0 : K) • w0
    rw [v_zero_smul, LVec.zero_add (K := K)]
  | v :: l, c => by
    show c 0 • (v + g v • w0) + lcf (fun i => c (i + 1)) (l.map (fun w => w + g w • w0)) =
      (c 0 • v + lcf (fun i => c (i + 1)) l) +
        (c 0 * g v + dotf (fun i => c (i + 1)) (l.map g)) • w0
    rw [lcf_map_add_smul g w0 l, LVec.smul_add, ← LVec.mul_smul, LVec.add_smul,
      v_add_add_add_comm (K := K)]

/-- The elimination step of the exchange lemma. -/
theorem elim_step (v S S0 : V) (a a0 k : K) (ha : a + k * a0 = 0) :
    (a • v + S) + k • (a0 • v + S0) = S + k • S0 := by
  rw [LVec.smul_add, ← LVec.mul_smul, v_add_add_add_comm (K := K), ← LVec.add_smul, ha,
    v_zero_smul, LVec.zero_add (K := K)]

/-- **Steinitz exchange lemma.** An independent list inside the span of `vs` has at most
    `vs.length` members. -/
theorem steinitz : ∀ (vs ws : List V), Indep K ws → (∀ w ∈ ws, InSpan K vs w) →
    ws.length ≤ vs.length
  | [], ws, hi, hs => by
    cases ws with
    | nil => exact Nat.le_refl _
    | cons w ws' =>
      exfalso
      exact indep_head_ne_zero hi (span_nil (hs w (List.mem_cons_self ..)))
  | v :: vs, ws, hi, hs => by
    have hch : ∀ w : V, ∃ p : K × (Nat → K), w ∈ ws → w = p.1 • v + lcf p.2 vs := by
      intro w
      by_cases hw : w ∈ ws
      · obtain ⟨c, hc⟩ := hs w hw
        exact ⟨(c 0, fun i => c (i + 1)), fun _ => hc.symm⟩
      · exact ⟨(0, fun _ => 0), fun h => absurd h hw⟩
    obtain ⟨p, hp⟩ := Classical.axiomOfChoice hch
    by_cases hall : ∀ w ∈ ws, (p w).1 = 0
    · have hs' : ∀ w ∈ ws, InSpan K vs w := by
        intro w hw
        refine ⟨(p w).2, ?_⟩
        have e := hp w hw
        rw [hall w hw, v_zero_smul, LVec.zero_add (K := K)] at e
        exact e.symm
      have := steinitz vs ws hi hs'
      rw [List.length_cons]; omega
    · have hex : ∃ w0, w0 ∈ ws ∧ (p w0).1 ≠ 0 := by
        apply Classical.byContradiction
        intro hno
        apply hall
        intro w hw
        apply Classical.byContradiction
        intro hne
        exact hno ⟨w, hw, hne⟩
      obtain ⟨w0, hw0, ha0⟩ := hex
      obtain ⟨s, t, hst⟩ := List.append_of_mem hw0
      obtain ⟨g, hg⟩ : ∃ g : V → K, ∀ w, g w = -((p w).1 * ((p w0).1)⁻¹) := ⟨_, fun _ => rfl⟩
      have hmem : ∀ w, w ∈ s ++ t → w ∈ ws := by
        intro w hw
        rw [hst]
        rcases List.mem_append.mp hw with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      have hspan : ∀ w' ∈ (s ++ t).map (fun w => w + g w • w0), InSpan K vs w' := by
        intro w' hw'
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
        have hwws := hmem w hw
        refine ⟨fun i => (p w).2 i + g w * (p w0).2 i, ?_⟩
        have hk : (p w).1 + g w * (p w0).1 = 0 := by
          rw [hg w, f_neg_mul, LField.mul_assoc, LField.inv_mul _ ha0, f_mul_one, f_add_neg]
        rw [lcf_add vs (p w).2 (fun i => g w * (p w0).2 i), lcf_smul vs (g w) (p w0).2,
          ← elim_step v (lcf (p w).2 vs) (lcf (p w0).2 vs) (p w).1 (p w0).1 (g w) hk,
          ← hp w hwws, ← hp w0 hw0]
      have hind : Indep K ((s ++ t).map (fun w => w + g w • w0)) := by
        intro c hc i hi'
        rw [List.length_map, List.length_append] at hi'
        rw [lcf_map_add_smul g w0] at hc
        obtain ⟨e, he⟩ : ∃ e : K, e = dotf c ((s ++ t).map g) := ⟨_, rfl⟩
        rw [← he, lcf_append] at hc
        have hcomb : lcf (insertAt c s.length e) (s ++ w0 :: t) = 0 := by
          rw [lcf_append]
          show lcf (insertAt c s.length e) s +
            (insertAt c s.length e (0 + s.length) • w0 +
              lcf (fun j => insertAt c s.length e (j + 1 + s.length)) t) = 0
          have h1 : lcf (insertAt c s.length e) s = lcf c s :=
            lcf_congr s _ _ (fun j hj => insertAt_lt c e hj)
          have h2 : lcf (fun j => insertAt c s.length e (j + 1 + s.length)) t =
              lcf (fun j => c (j + s.length)) t :=
            lcf_congr t _ _ (fun j _ => by
              rw [insertAt_gt c e (by omega)]
              congr 1; omega)
          have h3 : insertAt c s.length e (0 + s.length) = e := by
            rw [Nat.zero_add]; exact insertAt_self c s.length e
          rw [h1, h2, h3, LVec.add_comm (K := K) (e • w0), ← LVec.add_assoc (K := K)]
          exact hc
        have hiw : Indep K (s ++ w0 :: t) := by rw [← hst]; exact hi
        have hz := hiw _ hcomb
        have hlen' : (s ++ w0 :: t).length = s.length + t.length + 1 := by
          rw [List.length_append, List.length_cons]; omega
        by_cases his : i < s.length
        · have := hz i (by omega)
          rwa [insertAt_lt c e his] at this
        · have := hz (i + 1) (by omega)
          rwa [insertAt_gt c e (by omega), Nat.add_sub_cancel] at this
      have hlen := steinitz vs _ hind hspan
      rw [hst, List.length_append, List.length_cons, List.length_cons]
      rw [List.length_map, List.length_append] at hlen
      omega

end Lists

/-! ## 3. Subspaces, linear maps, dimension -/

section Dim

variable {K : Type} [LField K] {V : Type} [LVec K V]

/-- A subspace, as a predicate closed under the vector-space operations. -/
structure Sub (K : Type) (V : Type) [LField K] [LVec K V] where
  mem : V → Prop
  zero_mem : mem 0
  add_mem : ∀ x y, mem x → mem y → mem (x + y)
  smul_mem : ∀ (a : K) (x : V), mem x → mem (a • x)

/-- The whole space. -/
def Sub.top : Sub K V where
  mem _ := True
  zero_mem := trivial
  add_mem _ _ _ _ := trivial
  smul_mem _ _ _ := trivial

/-- Intersection. -/
def Sub.inf (X Y : Sub K V) : Sub K V where
  mem x := X.mem x ∧ Y.mem x
  zero_mem := ⟨X.zero_mem, Y.zero_mem⟩
  add_mem x y hx hy := ⟨X.add_mem x y hx.1 hy.1, Y.add_mem x y hx.2 hy.2⟩
  smul_mem a x hx := ⟨X.smul_mem a x hx.1, Y.smul_mem a x hx.2⟩

/-- Sum. -/
def Sub.sup (X Y : Sub K V) : Sub K V where
  mem x := ∃ y z, X.mem y ∧ Y.mem z ∧ x = y + z
  zero_mem := ⟨0, 0, X.zero_mem, Y.zero_mem, (LVec.zero_add (K := K) 0).symm⟩
  add_mem x x' hx hx' := by
    obtain ⟨y, z, hy, hz, rfl⟩ := hx
    obtain ⟨y', z', hy', hz', rfl⟩ := hx'
    exact ⟨y + y', z + z', X.add_mem _ _ hy hy', Y.add_mem _ _ hz hz',
      v_add_add_add_comm (K := K) y z y' z'⟩
  smul_mem a x hx := by
    obtain ⟨y, z, hy, hz, rfl⟩ := hx
    exact ⟨a • y, a • z, X.smul_mem a y hy, Y.smul_mem a z hz, LVec.smul_add a y z⟩

/-- Span of a list. -/
def Sub.span (K : Type) {V : Type} [LField K] [LVec K V] (l : List V) : Sub K V where
  mem := InSpan K l
  zero_mem := span_zero l
  add_mem _ _ hx hy := span_add hx hy
  smul_mem a _ hx := span_smul a hx

/-- A linear endomorphism. -/
structure LinMap (K : Type) (V : Type) [LField K] [LVec K V] where
  toFun : V → V
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul : ∀ (a : K) (x : V), toFun (a • x) = a • toFun x

theorem LinMap.map_zero (f : LinMap K V) : f.toFun 0 = 0 := by
  have h := f.map_smul 0 0
  rwa [v_zero_smul, v_zero_smul] at h

theorem LinMap.map_lcf (f : LinMap K V) : ∀ (l : List V) (c : Nat → K),
    f.toFun (lcf c l) = lcf c (l.map f.toFun)
  | [], _ => f.map_zero
  | v :: l, c => by
    show f.toFun (c 0 • v + lcf (fun i => c (i + 1)) l) =
      c 0 • f.toFun v + lcf (fun i => c (i + 1)) (l.map f.toFun)
    rw [f.map_add, f.map_smul, LinMap.map_lcf f l]

/-- Image of a subspace under a linear map. -/
def Sub.image (f : LinMap K V) (X : Sub K V) : Sub K V where
  mem x := ∃ y, X.mem y ∧ x = f.toFun y
  zero_mem := ⟨0, X.zero_mem, f.map_zero.symm⟩
  add_mem x x' hx hx' := by
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hx'
    exact ⟨y + y', X.add_mem _ _ hy hy', (f.map_add y y').symm⟩
  smul_mem a x hx := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨a • y, X.smul_mem a y hy, (f.map_smul a y).symm⟩

theorem Sub.lcf_mem (W : Sub K V) : ∀ (l : List V) (c : Nat → K), (∀ x ∈ l, W.mem x) →
    W.mem (lcf c l)
  | [], _, _ => W.zero_mem
  | v :: l, _, h => W.add_mem _ _ (W.smul_mem _ _ (h v (List.mem_cons_self ..)))
      (Sub.lcf_mem W l _ (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem Sub.span_mem (W : Sub K V) {l : List V} (h : ∀ x ∈ l, W.mem x) {x : V}
    (hx : InSpan K l x) : W.mem x := by
  obtain ⟨c, rfl⟩ := hx; exact W.lcf_mem l c h

theorem Sub.neg_mem (W : Sub K V) {x : V} (hx : W.mem x) : W.mem (-x) := by
  have h := W.smul_mem (-(LField.one : K)) x hx
  rwa [v_neg_smul, LVec.one_smul] at h

/-- A finitely generated vector space: a fixed spanning list. -/
class FinDim (K : Type) (V : Type) [LField K] [LVec K V] where
  gens : List V
  spans : ∀ x : V, InSpan K gens x

open Classical in
/-- The largest `k ≤ n` with `p k` (or `0`). -/
noncomputable def greatest (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => if p (n + 1) then n + 1 else greatest p n

theorem le_greatest (p : Nat → Prop) : ∀ n k, k ≤ n → p k → k ≤ greatest p n
  | 0, k, hk, _ => by
    have : k = 0 := by omega
    rw [this]; exact Nat.zero_le _
  | n + 1, k, hk, hp => by
    simp only [greatest]
    split
    · exact hk
    · rename_i h
      by_cases hkn : k = n + 1
      · rw [hkn] at hp; exact absurd hp h
      · exact Nat.le_trans (le_greatest p n k (by omega) hp) (Nat.le_refl _)

theorem greatest_spec (p : Nat → Prop) : ∀ n k, k ≤ n → p k → p (greatest p n)
  | 0, k, hk, hp => by
    have : k = 0 := by omega
    rw [this] at hp; exact hp
  | n + 1, k, hk, hp => by
    simp only [greatest]
    split
    · assumption
    · rename_i h
      by_cases hkn : k = n + 1
      · rw [hkn] at hp; exact absurd hp h
      · exact greatest_spec p n k (by omega) hp

/-- `W` contains an independent list with `k` members. -/
def HasIndep (W : Sub K V) (k : Nat) : Prop :=
  ∃ l : List V, l.length = k ∧ Indep K l ∧ ∀ x ∈ l, W.mem x

/-- `F` extends inside `W` to an independent list `G ++ F` with `k` members. -/
def HasExt (W : Sub K V) (F : List V) (k : Nat) : Prop :=
  ∃ G : List V, (G ++ F).length = k ∧ Indep K (G ++ F) ∧ ∀ x ∈ G ++ F, W.mem x

/-- The dimension of a subspace: the largest size of an independent list in it. -/
noncomputable def dim [FinDim K V] (W : Sub K V) : Nat :=
  greatest (HasIndep W) (FinDim.gens (K := K) (V := V)).length

theorem indep_length_le [FinDim K V] {l : List V} (h : Indep K l) :
    l.length ≤ (FinDim.gens (K := K) (V := V)).length :=
  steinitz _ l h (fun x _ => FinDim.spans x)

theorem indep_nil : Indep K ([] : List V) := fun _ _ i hi => absurd hi (Nat.not_lt_zero i)

theorem hasIndep_zero (W : Sub K V) : HasIndep W 0 :=
  ⟨[], rfl, indep_nil, fun _ hx => absurd hx (List.not_mem_nil)⟩

theorem le_dim [FinDim K V] {W : Sub K V} {k : Nat} (h : HasIndep W k) : k ≤ dim W := by
  have hk : k ≤ (FinDim.gens (K := K) (V := V)).length := by
    obtain ⟨l, hl, hi, _⟩ := h
    rw [← hl]; exact indep_length_le hi
  exact le_greatest _ _ _ hk h

theorem dim_spec [FinDim K V] (W : Sub K V) : HasIndep W (dim W) :=
  greatest_spec _ _ 0 (Nat.zero_le _) (hasIndep_zero W)

theorem dim_mono [FinDim K V] {W W' : Sub K V} (h : ∀ x, W.mem x → W'.mem x) :
    dim W ≤ dim W' := by
  obtain ⟨l, hl, hi, hm⟩ := dim_spec W
  exact le_dim ⟨l, hl, hi, fun x hx => h x (hm x hx)⟩

theorem dim_le_of_span [FinDim K V] {W : Sub K V} {l : List V}
    (h : ∀ x, W.mem x → InSpan K l x) : dim W ≤ l.length := by
  obtain ⟨b, hb, hi, hm⟩ := dim_spec W
  rw [← hb]
  exact steinitz l b hi (fun x hx => h x (hm x hx))

theorem dim_congr [FinDim K V] {W W' : Sub K V} (h : ∀ x, W.mem x ↔ W'.mem x) :
    dim W = dim W' :=
  Nat.le_antisymm (dim_mono (fun x hx => (h x).1 hx)) (dim_mono (fun x hx => (h x).2 hx))

theorem dim_le_top [FinDim K V] (W : Sub K V) : dim W ≤ dim (Sub.top : Sub K V) :=
  dim_mono (fun _ _ => trivial)

/-- Every independent list inside `W` extends to a basis of `W`. -/
theorem extend [FinDim K V] (W : Sub K V) {F : List V} (hF : Indep K F)
    (hFW : ∀ x ∈ F, W.mem x) :
    ∃ G : List V, (G ++ F).length = dim W ∧ Indep K (G ++ F) ∧ (∀ x ∈ G ++ F, W.mem x) ∧
      ∀ x, W.mem x → InSpan K (G ++ F) x := by
  have hp0 : HasExt W F F.length := ⟨[], rfl, hF, hFW⟩
  have hFn : F.length ≤ (FinDim.gens (K := K) (V := V)).length := indep_length_le hF
  obtain ⟨G, hGl, hGi, hGW⟩ := greatest_spec (HasExt W F) _ _ hFn hp0
  have hspan : ∀ x, W.mem x → InSpan K (G ++ F) x := by
    intro x hx
    apply Classical.byContradiction
    intro hns
    have hi' : Indep K (x :: (G ++ F)) := indep_cons hGi hns
    have hpx : HasExt W F
        (greatest (HasExt W F) (FinDim.gens (K := K) (V := V)).length + 1) := by
      refine ⟨x :: G, ?_, ?_, ?_⟩
      · rw [List.cons_append, List.length_cons, hGl]
      · rw [List.cons_append]; exact hi'
      · intro y hy
        rw [List.cons_append] at hy
        rcases List.mem_cons.mp hy with h | h
        · rw [h]; exact hx
        · exact hGW y h
    have hle := le_greatest (HasExt W F) _ _ (by
      have := indep_length_le hi'
      rw [List.length_cons, hGl] at this
      exact this) hpx
    omega
  refine ⟨G, ?_, hGi, hGW, hspan⟩
  apply Nat.le_antisymm
  · exact le_dim ⟨G ++ F, rfl, hGi, hGW⟩
  · exact dim_le_of_span hspan

/-- A basis: an independent spanning list of length `dim W`. -/
theorem basis [FinDim K V] (W : Sub K V) :
    ∃ F : List V, F.length = dim W ∧ Indep K F ∧ (∀ x ∈ F, W.mem x) ∧
      ∀ x, W.mem x → InSpan K F x := by
  obtain ⟨G, h1, h2, h3, h4⟩ := extend W (F := []) indep_nil (fun x hx => absurd hx List.not_mem_nil)
  rw [List.append_nil] at h1 h2 h3 h4
  exact ⟨G, h1, h2, h3, h4⟩

/-- A subspace contained in another of no larger dimension contains it. -/
theorem sub_of_le_dim [FinDim K V] {W W' : Sub K V} (h : ∀ x, W.mem x → W'.mem x)
    (hd : dim W' ≤ dim W) : ∀ x, W'.mem x → W.mem x := by
  obtain ⟨F, hFl, hFi, hFW, _⟩ := basis W
  intro x hx
  apply Classical.byContradiction
  intro hxW
  have hns : ¬ InSpan K F x := fun hs => hxW (W.span_mem hFW hs)
  have hi := indep_cons hFi hns
  have := le_dim (W := W') ⟨x :: F, rfl, hi, fun y hy => by
    rcases List.mem_cons.mp hy with h' | h'
    · rw [h']; exact hx
    · exact h y (hFW y h')⟩
  rw [List.length_cons, hFl] at this
  omega

/-- If `dim W > l.length`, some vector of `W` lies outside the span of `l`. -/
theorem exists_not_mem_span [FinDim K V] (W : Sub K V) (l : List V) (h : l.length < dim W) :
    ∃ x, W.mem x ∧ ¬ InSpan K l x := by
  apply Classical.byContradiction
  intro hno
  have : dim W ≤ l.length := dim_le_of_span (fun x hx => by
    apply Classical.byContradiction
    intro hs
    exact hno ⟨x, hx, hs⟩)
  omega

/-- **Grassmann's formula.** -/
theorem grassmann [FinDim K V] (X Y : Sub K V) :
    dim (X.inf Y) + dim (X.sup Y) = dim X + dim Y := by
  obtain ⟨F, hFl, hFi, hFW, hFs⟩ := basis (X.inf Y)
  obtain ⟨G, hGl, hGi, hGW, hGs⟩ := extend X hFi (fun x hx => (hFW x hx).1)
  obtain ⟨H, hHl, hHi, hHW, hHs⟩ := extend Y hFi (fun x hx => (hFW x hx).2)
  have hind : Indep K (H ++ (G ++ F)) := by
    intro c hc i hi
    rw [lcf_append] at hc
    have hxH : X.mem (lcf c H) := by
      have e := v_eq_neg_of_add_eq_zero (K := K) hc
      rw [e]
      exact X.neg_mem (X.lcf_mem (G ++ F) (fun i => c (i + H.length)) hGW)
    have hyH : Y.mem (lcf c H) := Y.lcf_mem H c (fun x hx => hHW x (List.mem_append_left _ hx))
    obtain ⟨d, hd⟩ := hFs _ ⟨hxH, hyH⟩
    have hcomb : lcf (catf c H.length (fun i => -(LField.one : K) * d i)) (H ++ F) = 0 := by
      rw [lcf_catf, lcf_smul, hd, v_neg_smul, LVec.one_smul, v_add_neg (K := K)]
    have hcH : ∀ j, j < H.length → c j = 0 := by
      intro j hj
      have := hHi _ hcomb j (by rw [List.length_append]; omega)
      rwa [catf_lt _ _ hj] at this
    have hzH : lcf c H = 0 := lcf_eq_zero hcH
    rw [hzH, LVec.zero_add (K := K)] at hc
    have hcGF := hGi _ hc
    rw [List.length_append] at hi
    by_cases hiH : i < H.length
    · exact hcH i hiH
    · have := hcGF (i - H.length) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
  have hmem : ∀ x ∈ H ++ (G ++ F), (X.sup Y).mem x := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact ⟨0, x, X.zero_mem, hHW x (List.mem_append_left _ h),
        (LVec.zero_add (K := K) x).symm⟩
    · exact ⟨x, 0, hGW x h, Y.zero_mem, (v_add_zero (K := K) x).symm⟩
  have hspan : ∀ x, (X.sup Y).mem x → InSpan K (H ++ (G ++ F)) x := by
    intro x hx
    obtain ⟨y, z, hy, hz, rfl⟩ := hx
    apply span_add
    · exact span_append_right H (hGs y hy)
    · apply span_trans _ (hHs z hz)
      intro v hv
      rcases List.mem_append.mp hv with h | h
      · exact span_mem (List.mem_append_left _ h)
      · exact span_mem (List.mem_append_right _ (List.mem_append_right _ h))
  have hdim : dim (X.sup Y) = H.length + (G.length + F.length) := by
    apply Nat.le_antisymm
    · have := dim_le_of_span hspan
      rwa [List.length_append, List.length_append] at this
    · have := le_dim (W := X.sup Y) ⟨H ++ (G ++ F), rfl, hind, hmem⟩
      rwa [List.length_append, List.length_append] at this
  rw [List.length_append] at hGl hHl
  omega

/-- **Image bound.** For a linear map `f`, subspaces `X ⊆ Y` and any subspace `J`,
    `dim (J + f Y) - dim (J + f X) ≤ dim Y - dim X`: the relative form of "a linear map does
    not increase the length of a quotient". -/
theorem image_bound [FinDim K V] (J : Sub K V) (f : LinMap K V) {X Y : Sub K V}
    (hXY : ∀ x, X.mem x → Y.mem x) :
    dim (J.sup (Y.image f)) + dim X ≤ dim (J.sup (X.image f)) + dim Y := by
  obtain ⟨F, hFl, hFi, hFW, _⟩ := basis X
  obtain ⟨G, hGl, _, _, hGs⟩ := extend Y hFi (fun x hx => hXY x (hFW x hx))
  obtain ⟨B, hBl, _, _, hBs⟩ := basis (J.sup (X.image f))
  have hspan : ∀ z, (J.sup (Y.image f)).mem z → InSpan K (G.map f.toFun ++ B) z := by
    intro z hz
    obtain ⟨j, w, hj, ⟨y, hy, rfl⟩, rfl⟩ := hz
    obtain ⟨c, rfl⟩ := hGs y hy
    rw [lcf_append, f.map_add, f.map_lcf G c]
    have hB : InSpan K B (j + f.toFun (lcf (fun i => c (i + G.length)) F)) :=
      hBs _ ⟨j, _, hj, ⟨_, X.lcf_mem F _ hFW, rfl⟩, rfl⟩
    have e : j + (lcf c (G.map f.toFun) + f.toFun (lcf (fun i => c (i + G.length)) F)) =
        lcf c (G.map f.toFun) + (j + f.toFun (lcf (fun i => c (i + G.length)) F)) := by
      rw [← LVec.add_assoc (K := K), LVec.add_comm (K := K) j (lcf c (G.map f.toFun)),
        LVec.add_assoc (K := K)]
    rw [e]
    exact span_add (span_append_left B ⟨c, rfl⟩) (span_append_right _ hB)
  have h1 := dim_le_of_span hspan
  rw [List.length_append, List.length_map, hBl] at h1
  rw [List.length_append] at hGl
  omega

end Dim

end TermLin
