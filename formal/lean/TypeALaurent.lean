import TypeAChambers

namespace EhrhartCells.TypeA

open PieriAlgebra

theorem sum_int_eq_list_sum (xs : List Int) : sum xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [sum_cons, List.sum_cons, ih]

namespace Laurent

variable {n : Nat}

instance weightDecidableEq : DecidableEq (Weight n) := fun v w =>
  decidable_of_iff (∀ i, v i = w i) ⟨funext, congrFun⟩

@[simp] def add (u v : Weight n) : Weight n := fun i => u i + v i
@[simp] def sub (u v : Weight n) : Weight n := fun i => u i - v i
@[simp] def neg (u : Weight n) : Weight n := fun i => -u i
@[simp] def zero : Weight n := fun _ => 0
@[simp] def nsmul (k : Nat) (u : Weight n) : Weight n := fun i => (k : Int) * u i

def basis (i : Fin n) : Weight n := fun j => if j = i then 1 else 0

local infixl:65 " +ᵥ " => add
local infixl:65 " -ᵥ " => sub
local prefix:75 "-ᵥ" => neg

abbrev Kernel (n : Nat) := Weight n → Int

/-- A finite Laurent sum acts on an arbitrary coefficient function by translations. -/
def actTerms (terms : List (Int × Weight n)) (f : Kernel n) (v : Weight n) : Int :=
  sum (terms.map fun (c, a) => c * f (v -ᵥ a))

structure Polynomial (n : Nat) where
  act : Kernel n → Kernel n
  finite : ∃ terms : List (Int × Weight n), act = actTerms terms

instance : CoeFun (Polynomial n) (fun _ => Kernel n → Kernel n) := ⟨Polynomial.act⟩

@[ext] theorem ext {p q : Polynomial n} (eq : ∀ f v, p f v = q f v) : p = q := by
  cases p
  cases q
  congr
  exact funext fun f => funext (eq f)

private theorem act_add (p : Polynomial n) (f g : Kernel n) (v : Weight n) :
    p (fun a => f a + g a) v = p f v + p g v := by
  obtain ⟨terms, h⟩ := p.finite
  change p.act _ _ = p.act _ _ + p.act _ _
  simp only [h, actTerms, Int.mul_add, sum_add_map]

private theorem act_sub (p : Polynomial n) (f g : Kernel n) (v : Weight n) :
    p (fun a => f a - g a) v = p f v - p g v := by
  obtain ⟨terms, h⟩ := p.finite
  change p.act _ _ = p.act _ _ - p.act _ _
  simp only [h, actTerms, Int.mul_sub, sum_sub_map]

private def plus (p q : Polynomial n) : Polynomial n where
  act f v := p f v + q f v
  finite := by
    obtain ⟨ps, hp⟩ := p.finite
    obtain ⟨qs, hq⟩ := q.finite
    refine ⟨ps ++ qs, ?_⟩
    funext f v
    simp only [actTerms, List.map_append, sum_append, hp, hq]

private def minus (p q : Polynomial n) : Polynomial n where
  act f v := p f v - q f v
  finite := by
    obtain ⟨ps, hp⟩ := p.finite
    obtain ⟨qs, hq⟩ := q.finite
    refine ⟨ps ++ qs.map (fun (c, a) => (-c, a)), ?_⟩
    funext f v
    simp only [actTerms, hp, hq, List.map_append, sum_append, List.map_map]
    have h : ∀ ts : List (Int × Weight n),
        sum ((ts.map fun (c, a) => (-c, a)).map fun (c, a) => c * f (v -ᵥ a)) =
          -sum (ts.map fun (c, a) => c * f (v -ᵥ a)) := by
      intro ts
      induction ts with
      | nil => rfl
      | cons t ts ih =>
        obtain ⟨c, a⟩ := t
        simp only [List.map_cons, sum_cons, Int.neg_mul, ih]
        omega
    rw [← List.map_map, h, Int.sub_eq_add_neg]

private theorem sub_add (v a b : Weight n) : (v -ᵥ a) -ᵥ b = v -ᵥ (a +ᵥ b) := by
  funext i
  simp only [sub, add]
  omega

private theorem add_comm_weight (a b : Weight n) : a +ᵥ b = b +ᵥ a := by
  funext i
  exact Int.add_comm _ _

private theorem actTerms_actTerms (ps qs : List (Int × Weight n)) (f : Kernel n) (v : Weight n) :
    actTerms ps (actTerms qs f) v = sum (ps.map fun (c, a) =>
      sum (qs.map fun (d, b) => (c * d) * f (v -ᵥ (a +ᵥ b)))) := by
  unfold actTerms
  apply congrArg sum
  apply List.map_congr_left
  rintro ⟨c, a⟩ _
  dsimp only
  rw [← sum_mul_map]
  apply congrArg sum
  apply List.map_congr_left
  rintro ⟨d, b⟩ _
  simp only [sub_add, Int.mul_assoc]

private def times (p q : Polynomial n) : Polynomial n where
  act f := p (q f)
  finite := by
    obtain ⟨ps, hp⟩ := p.finite
    obtain ⟨qs, hq⟩ := q.finite
    refine ⟨ps.flatMap (fun (c, a) => qs.map fun (d, b) => (c * d, a +ᵥ b)), ?_⟩
    funext f v
    rw [hp, hq, actTerms_actTerms]
    simp only [actTerms, sum_flatMap, List.map_map, Function.comp_apply]
    rfl

private def constantZero : Polynomial n := ⟨fun _ _ => 0, ⟨[], rfl⟩⟩

private def identity : Polynomial n := ⟨fun f => f, ⟨[(1, zero)], by
  funext f v
  have h : v -ᵥ zero = v := by funext i; simp
  simp [actTerms, h]⟩⟩

private theorem sum_exchange {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    sum (xs.map fun a => sum (ys.map (f a))) =
      sum (ys.map fun b => sum (xs.map fun a => f a b)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons b ys ih =>
      simp only [List.map_nil, sum_nil, List.map_cons, sum_cons, zero_add] at ih ⊢
      exact ih
  | cons a xs ih =>
    simp only [List.map_cons, sum_cons, ih, sum_add_map]

instance : Ring (Polynomial n) where
  add := plus
  sub := minus
  mul := times
  zero := constantZero
  one := identity
  add_assoc p q r := ext fun f v => Int.add_assoc _ _ _
  add_comm p q := ext fun f v => Int.add_comm _ _
  zero_add p := ext fun f v => Int.zero_add _
  sub_zero p := ext fun f v => Int.sub_zero _
  sub_self p := ext fun f v => Int.sub_self _
  sub_sub_cancel p q := ext fun f v => by
    change p f v - (p f v - q f v) = q f v
    omega
  add_sub_add p q r s := ext fun f v => by
    change (p f v + q f v) - (r f v + s f v) = (p f v - r f v) + (q f v - s f v)
    omega
  sub_sub_swap p q r s := ext fun f v => by
    change (p f v - q f v) - (r f v - s f v) = (p f v - r f v) - (q f v - s f v)
    omega
  mul_assoc p q r := ext fun _ _ => rfl
  mul_comm p q := by
    obtain ⟨ps, hp⟩ := p.finite
    obtain ⟨qs, hq⟩ := q.finite
    apply ext
    intro f v
    change p.act (q.act f) v = q.act (p.act f) v
    simp only [hp, hq, actTerms_actTerms]
    rw [sum_exchange]
    apply congrArg sum
    apply List.map_congr_left
    rintro ⟨d, b⟩ _
    apply congrArg sum
    apply List.map_congr_left
    rintro ⟨c, a⟩ _
    rw [Int.mul_comm c d, add_comm_weight a b]
  zero_mul p := ext fun _ _ => rfl
  one_mul p := ext fun _ _ => rfl
  mul_add p q r := ext fun f v => act_add p (q f) (r f) v
  mul_sub p q r := ext fun f v => act_sub p (q f) (r f) v

@[simp] theorem apply_zero (f : Kernel n) (v : Weight n) : (0 : Polynomial n) f v = 0 := rfl
@[simp] theorem apply_one (f : Kernel n) (v : Weight n) : (1 : Polynomial n) f v = f v := rfl
@[simp] theorem apply_add (p q : Polynomial n) (f : Kernel n) (v : Weight n) :
    (p + q) f v = p f v + q f v := rfl
@[simp] theorem apply_sub (p q : Polynomial n) (f : Kernel n) (v : Weight n) :
    (p - q) f v = p f v - q f v := rfl
@[simp] theorem apply_mul (p q : Polynomial n) (f : Kernel n) (v : Weight n) :
    (p * q) f v = p (q f) v := rfl

/-- The monomial x^a acts by inverse translation of the target weight. -/
def monomial (a : Weight n) : Polynomial n := ⟨fun f v => f (v -ᵥ a), ⟨[(1, a)], by
  funext f v
  simp [actTerms]⟩⟩

@[simp] theorem apply_monomial (a : Weight n) (f : Kernel n) (v : Weight n) :
    monomial a f v = f (v -ᵥ a) := rfl

@[simp] theorem monomial_zero : monomial (zero : Weight n) = 1 := by
  apply ext
  intro f v
  have h : v -ᵥ zero = v := by funext i; simp
  simp [h]

@[simp] theorem monomial_mul (a b : Weight n) :
    monomial a * monomial b = monomial (a +ᵥ b) := by
  apply ext
  intro f v
  simp only [apply_mul, apply_monomial, sub_add]

@[simp] theorem monomial_power (a : Weight n) (k : Nat) :
    power (monomial a) k = monomial (nsmul k a) := by
  induction k with
  | zero => simp [show nsmul 0 a = zero by funext i; simp]
  | succ k ih =>
    rw [power_succ, ih, monomial_mul]
    congr 1
    funext i
    simp only [nsmul, add, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

@[simp] theorem apply_sum (xs : List α) (p : α → Polynomial n) (f : Kernel n) (v : Weight n) :
    sum (xs.map p) f v = sum (xs.map fun x => p x f v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sum_cons, apply_add, ih]

@[simp] theorem apply_signed (odd : Bool) (p : Polynomial n) (f : Kernel n) (v : Weight n) :
    GeneralLR.signed odd p f v = GeneralLR.signed odd (p f v) := by
  cases odd <;> rfl

/-- Evaluation on the weight-zero delta extracts the Laurent coefficient at v. -/
def delta (v : Weight n) : Int := if v = zero then 1 else 0

def coefficient (p : Polynomial n) (v : Weight n) : Int := p delta v

@[simp] theorem coefficient_monomial (a v : Weight n) :
    coefficient (monomial a) v = if v = a then 1 else 0 := by
  change (if v -ᵥ a = zero then 1 else 0) = _
  have h : v -ᵥ a = zero ↔ v = a := by
    constructor
    · intro eq
      funext i
      have h := congrFun eq i
      simp only [sub, zero] at h
      omega
    · rintro rfl
      funext i
      simp
  by_cases eq : v = a
  · rw [if_pos (h.mpr eq), if_pos eq]
  · rw [if_neg (fun same => eq (h.mp same)), if_neg eq]

end Laurent
end EhrhartCells.TypeA
