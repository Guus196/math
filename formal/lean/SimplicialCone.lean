import SimplicialCounting

namespace EhrhartCells.Simplicial

open HiveEhrhart HiveDichotomy.LR
open PolynomialGrowth
open TypeA.Kostant (weakInt weakCount factorial rising)

private def vectors (m : Nat) : (r : Nat) → List (Weights r)
  | 0 => [Fin.elim0]
  | r + 1 => (List.range (m + 1)).flatMap fun a =>
      (vectors m r).map fun rest => Fin.cases a rest

private theorem vectors_mem (m r : Nat) (w : Weights r) :
    w ∈ vectors m r ↔ ∀ i, w i ≤ m := by
  induction r with
  | zero =>
    simp only [vectors, List.mem_singleton]
    exact ⟨fun _ i => Fin.elim0 i, fun _ => funext fun i => Fin.elim0 i⟩
  | succ r ih =>
    rw [vectors, List.mem_flatMap]
    constructor
    · rintro ⟨a, ha, entry⟩
      obtain ⟨rest, hr, rfl⟩ := List.mem_map.mp entry
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change a ≤ m
        have := List.mem_range.mp ha
        omega
      · exact (ih rest).mp hr j
    · intro bound
      let rest (j : Fin r) := w j.succ
      refine ⟨w 0, List.mem_range.mpr (by have := bound 0; omega),
        List.mem_map.mpr ⟨rest, (ih rest).mpr (fun j => bound j.succ), ?_⟩⟩
      exact funext fun i => Fin.cases rfl (fun _ => rfl) i

private theorem vectors_nodup (m r : Nat) : (vectors m r).Nodup := by
  induction r with
  | zero => simp [vectors]
  | succ r ih =>
    rw [vectors]
    apply List.pairwise_flatMap.mpr
    refine ⟨fun a _ => List.pairwise_map.mpr (ih.imp (fun ne eq =>
      ne (funext fun j => congrFun eq j.succ))), ?_⟩
    apply List.nodup_range.imp
    intro a b ne u hu v hv eq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    exact ne (congrFun eq 0)

/-- At common ray height `d`, a `k`-simplex has `k+1` barycentric
    coordinates. `modulus` clears the inverse coordinates on the lattice. -/
structure Cone (k : Nat) where
  modulus : Nat
  modulus_pos : 0 < modulus
  rows : List (Fin (k + 1) → Int)
  strict : Fin (k + 1) → Bool
  hasClosed : ∃ i, strict i = false

namespace Cone

variable {k d : Nat} (C : Cone k)

def lower (u : Weights (k + 1)) : Prop :=
  ∀ i, offset (C.strict i) ≤ u i

def upper (u : Weights (k + 1)) : Prop :=
  ∀ i, u i < C.modulus + offset (C.strict i)

def linearValue (row : Fin (k + 1) → Int) (u : Weights (k + 1)) : Int :=
  sumFin (fun i => (u i : Int) * row i)

def integral (u : Weights (k + 1)) : Prop :=
  ∀ row ∈ C.rows, (C.modulus : Int) ∣ linearValue row u

def Cell (d t : Nat) : Type :=
  {u : Weights (k + 1) // C.lower u ∧ C.integral u ∧ C.modulus * t = d * sumFin u}

def Box (d : Nat) : Type :=
  {r : Weights (k + 1) // C.lower r ∧ C.upper r ∧ C.integral r ∧ C.modulus ∣ d * sumFin r}

def height (r : C.Box d) : Nat := d * sumFin r.val / C.modulus

theorem height_eq (r : C.Box d) : C.modulus * C.height r = d * sumFin r.val :=
  Nat.mul_div_cancel' r.property.2.2.2

private theorem box_total_lt (r : C.Box d) : sumFin r.val < C.modulus * (k + 1) := by
  rw [← sumFin_const_nat]
  apply sumFin_nat_lt_at
  · intro i
    have := r.property.2.1 i
    have := offset_le_one (C.strict i)
    omega
  · obtain ⟨i, closed⟩ := C.hasClosed
    have atI := r.property.2.1 i
    exact ⟨i, by simpa [closed, offset] using atI⟩

theorem height_lt (hd : 0 < d) (r : C.Box d) : C.height r < d * (k + 1) := by
  have bound := Nat.mul_lt_mul_of_pos_left (C.box_total_lt r) hd
  rw [← C.height_eq r, Nat.mul_left_comm d C.modulus] at bound
  exact Nat.lt_of_mul_lt_mul_left bound

private instance lowerDecidable (u) : Decidable (C.lower u) :=
  inferInstanceAs (Decidable (∀ i : Fin (k + 1), offset (C.strict i) ≤ u i))

private instance upperDecidable (u) : Decidable (C.upper u) :=
  inferInstanceAs (Decidable (∀ i : Fin (k + 1), u i < C.modulus + offset (C.strict i)))

private instance integralDecidable (u) : Decidable (C.integral u) :=
  inferInstanceAs (Decidable (∀ row ∈ C.rows, (C.modulus : Int) ∣ linearValue row u))

private def boxVectors (d : Nat) : List (Weights (k + 1)) :=
  (vectors C.modulus (k + 1)).filter fun r => decide
    (C.lower r ∧ C.upper r ∧ C.integral r ∧ C.modulus ∣ d * sumFin r)
private theorem mem_boxVectors {r : Weights (k + 1)} :
    r ∈ C.boxVectors d ↔ C.lower r ∧ C.upper r ∧ C.integral r ∧ C.modulus ∣ d * sumFin r := by
  simp only [boxVectors, List.mem_filter, decide_eq_true_eq, vectors_mem]
  refine ⟨And.right, fun spec => ⟨?_, spec⟩⟩
  intro i
  have := spec.2.1 i
  have := offset_le_one (C.strict i)
  omega

def boxList (d : Nat) : List (C.Box d) :=
  (C.boxVectors d).attachWith _ (fun _ mem => C.mem_boxVectors.mp mem)

theorem boxList_nodup (d : Nat) : (C.boxList d).Nodup := by
  have distinct : (C.boxVectors d).Nodup := (vectors_nodup C.modulus (k + 1)).filter _
  have distinct : ((C.boxList d).map Subtype.val).Nodup := by
    simpa only [boxList, List.attachWith_map_subtype_val] using distinct
  exact (List.pairwise_map.mp distinct).imp (fun ne eq => ne (congrArg Subtype.val eq))

theorem mem_boxList (r : C.Box d) : r ∈ C.boxList d :=
  (List.mem_attachWith _ r).mpr (C.mem_boxVectors.mpr r.property)

private def translate (r a : Weights (k + 1)) : Weights (k + 1) :=
  fun i => r i + C.modulus * a i

private def residual (u : Weights (k + 1)) : Weights (k + 1) :=
  fun i => offset (C.strict i) + (u i - offset (C.strict i)) % C.modulus

private def quotient (u : Weights (k + 1)) : Weights (k + 1) :=
  fun i => (u i - offset (C.strict i)) / C.modulus

private theorem translate_split {u : Weights (k + 1)} (lo : C.lower u) :
    C.translate (C.residual u) (C.quotient u) = u := by
  funext i
  have lowerBound := lo i
  have divided := Nat.mod_add_div (u i - offset (C.strict i)) C.modulus
  simp only [translate, residual, quotient]
  omega

private theorem residual_lower (u : Weights (k + 1)) : C.lower (C.residual u) :=
  fun _ => Nat.le_add_right _ _

private theorem residual_upper (u : Weights (k + 1)) : C.upper (C.residual u) := by
  intro i
  have := Nat.mod_lt (u i - offset (C.strict i)) C.modulus_pos
  simp only [residual]
  omega

private theorem recover_residual {r a : Weights (k + 1)} (lo : C.lower r) (hi : C.upper r) :
    C.residual (C.translate r a) = r := by
  funext i
  let o := offset (C.strict i)
  have lt : r i - o < C.modulus := by
    have bound : r i < C.modulus + o := hi i
    have positive := C.modulus_pos
    omega
  have hoi : o ≤ r i := lo i
  change o + (r i + C.modulus * a i - o) % C.modulus = r i
  rw [show r i + C.modulus * a i - o = (r i - o) + C.modulus * a i by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
  omega

private theorem recover_quotient {r a : Weights (k + 1)} (lo : C.lower r) (hi : C.upper r) :
    C.quotient (C.translate r a) = a := by
  funext i
  let o := offset (C.strict i)
  have lt : r i - o < C.modulus := by
    have bound : r i < C.modulus + o := hi i
    have positive := C.modulus_pos
    omega
  have hoi : o ≤ r i := lo i
  change (r i + C.modulus * a i - o) / C.modulus = a i
  rw [show r i + C.modulus * a i - o = (r i - o) + C.modulus * a i by omega,
    Nat.add_mul_div_left _ _ C.modulus_pos, Nat.div_eq_of_lt lt, Nat.zero_add]

private theorem total_translate (r a : Weights (k + 1)) :
    sumFin (C.translate r a) = sumFin r + C.modulus * sumFin a := by
  change sumFin (fun i => r i + C.modulus * a i) = _
  rw [sumFin_nat_add, sumFin_nat_mul]

private theorem integral_translate (r a : Weights (k + 1)) :
    C.integral (C.translate r a) ↔ C.integral r := by
  have expand (row : Fin (k + 1) → Int) :
      linearValue row (C.translate r a) = linearValue row r + (C.modulus : Int) * linearValue row a := by
    simp only [linearValue, translate, Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.mul_assoc,
      sumFin_int_add, sumFin_int_mul]
  constructor
  · intro integral row present
    have h := integral row present
    rw [expand] at h
    have diff := Int.dvd_sub h (show (C.modulus : Int) ∣ (C.modulus : Int) * linearValue row a from
      ⟨linearValue row a, rfl⟩)
    simpa only [Int.add_sub_cancel] using diff
  · intro integral row present
    rw [expand]
    exact Int.dvd_add (integral row present) ⟨linearValue row a, rfl⟩

def Layer (t : Nat) (r : C.Box d) : Type :=
  {a : Weights (k + 1) // C.height r + d * sumFin a = t}

private theorem translate_grade (r : C.Box d) (a : Weights (k + 1)) (t : Nat) :
    C.modulus * t = d * sumFin (C.translate r.val a) ↔ C.height r + d * sumFin a = t := by
  rw [C.total_translate, Nat.mul_add, ← C.height_eq r, Nat.mul_left_comm d C.modulus,
    ← Nat.mul_add, Nat.mul_left_cancel_iff C.modulus_pos]
  exact ⟨Eq.symm, Eq.symm⟩

def realize (t : Nat) (v : Σ r : C.Box d, C.Layer t r) : C.Cell d t :=
  ⟨C.translate v.1.val v.2.val, fun i => Nat.le_trans (v.1.property.1 i) (Nat.le_add_right _ _),
    (C.integral_translate _ _).mpr v.1.property.2.2.1,
    (C.translate_grade v.1 v.2.val t).mpr v.2.property⟩

theorem realize_injective {t : Nat} {u v : Σ r : C.Box d, C.Layer t r}
    (same : C.realize t u = C.realize t v) : u = v := by
  let uv := congrArg Subtype.val same
  have residualEq := congrArg C.residual uv
  have quotientEq := congrArg C.quotient uv
  simp only [realize, C.recover_residual u.1.property.1 u.1.property.2.1,
    C.recover_residual v.1.property.1 v.1.property.2.1] at residualEq
  simp only [realize, C.recover_quotient u.1.property.1 u.1.property.2.1,
    C.recover_quotient v.1.property.1 v.1.property.2.1] at quotientEq
  cases u with
  | mk r a =>
    cases v with
    | mk s b =>
      have eqR : r = s := Subtype.ext residualEq
      subst s
      have eqA : a = b := Subtype.ext quotientEq
      cases eqA
      rfl

theorem realize_surjective {t : Nat} (u : C.Cell d t) :
    ∃ v : Σ r : C.Box d, C.Layer t r, C.realize t v = u := by
  let r := C.residual u.val
  let a := C.quotient u.val
  have split : C.translate r a = u.val := C.translate_split u.property.1
  have degree := u.property.2.2
  rw [← split, C.total_translate, Nat.mul_add, Nat.mul_left_comm d C.modulus] at degree
  have divides : C.modulus ∣ d * sumFin r :=
    ⟨t - d * sumFin a, by rw [Nat.mul_sub]; omega⟩
  let box : C.Box d := ⟨r, C.residual_lower _, C.residual_upper _,
    (C.integral_translate r a).mp (split ▸ u.property.2.1), divides⟩
  have layer : C.height box + d * sumFin a = t :=
    (C.translate_grade box a t).mp (split.symm ▸ u.property.2.2)
  exact ⟨⟨box, ⟨a, layer⟩⟩, Subtype.ext split⟩

end Cone
end EhrhartCells.Simplicial
