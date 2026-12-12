import InteriorLayers

/-!
The opposite of a cell may have no closed coordinate. Work directly
with its integer coordinates and use the all-closed lattice bijection
only after imposing the complementary lower bounds.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Simplicial

variable {k d : Nat} (C : Simplicial.Cone k)

def DualCell (d t : Nat) : Type :=
  {u : Weights (k + 1) // (∀ i, offset (!C.strict i) ≤ u i) ∧
    C.integral u ∧ C.modulus * t = d * sumFin u}

def Balanced (r a u : Weights (k + 1)) : Prop :=
  ∀ i, r i + u i = C.modulus * (1 + a i)

theorem balanced_total {r a u : Weights (k + 1)} (bal : Balanced C r a u) :
    sumFin r + sumFin u = C.modulus * (k + 1 + sumFin a) := by
  rw [← sumFin_nat_add, funext bal, sumFin_nat_mul, sumFin_nat_add,
    sumFin_const_nat, Nat.one_mul]

theorem balanced_integral {r a u : Weights (k + 1)} (bal : Balanced C r a u) :
    C.integral r ↔ C.integral u := by
  have div (row : Fin (k + 1) → Int) :
      (C.modulus : Int) ∣ Simplicial.Cone.linearValue row r + Simplicial.Cone.linearValue row u := by
    refine ⟨sumFin (fun i => ((1 + a i : Nat) : Int) * row i), ?_⟩
    unfold Simplicial.Cone.linearValue
    rw [← sumFin_int_add, ← sumFin_int_mul]
    apply congrArg sumFin
    funext i
    rw [← Int.add_mul, ← Int.natCast_add, bal i, Int.natCast_mul, Int.mul_assoc]
  constructor
  · intro hr row mem
    have := Int.dvd_sub (div row) (hr row mem)
    rw [Int.add_comm, Int.add_sub_cancel] at this
    exact this
  · intro hu row mem
    have := Int.dvd_sub (div row) (hu row mem)
    simpa only [Int.add_sub_cancel] using this

theorem balanced_grade {t : Nat} (r : C.Box d) {a u : Weights (k + 1)}
    (bal : Balanced C r.val a u) :
    C.modulus * t = d * sumFin u ↔ t + C.height r = d * (k + 1 + sumFin a) := by
  rw [Nat.add_comm t, ← show C.modulus * (C.height r + t) = C.modulus *
    (d * (k + 1 + sumFin a)) ↔ C.height r + t = d * (k + 1 + sumFin a) from
      Nat.mul_left_cancel_iff C.modulus_pos,
    Nat.mul_add C.modulus, C.height_eq, Nat.mul_left_comm C.modulus d,
    ← balanced_total C bal, Nat.mul_add]
  omega

theorem split_digit {b : Bool} {M x : Nat} (pos : 0 < M) (lo : offset (!b) ≤ x) :
    ∃ r a : Nat, offset b ≤ r ∧ r < M + offset b ∧ r + x = M * (1 + a) := by
  let z := x - offset (!b)
  have rem := Nat.mod_lt z pos
  have eq := Nat.mod_add_div z M
  refine ⟨M - (z % M + offset (!b)), z / M, ?_, ?_, ?_⟩
  · cases b <;> simp only [offset, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      if_false, if_true] at * <;> omega
  · cases b <;> simp only [offset, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      if_false, if_true] at * <;> omega
  · have hx : z + offset (!b) = x := Nat.sub_add_cancel lo
    have := offset_le_one (!b)
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem join_digit {b : Bool} {M r a : Nat} (hi : r < M + offset b) :
    offset (!b) ≤ M * (1 + a) - r ∧ r + (M * (1 + a) - r) = M * (1 + a) := by
  rw [Nat.mul_add, Nat.mul_one]
  cases b <;> simp [offset] at * <;> omega

theorem balanced_unique {r a s b u : Weights (k + 1)}
    (hr : C.lower r) (hr' : C.upper r) (hs : C.lower s) (hs' : C.upper s)
    (one : Balanced C r a u) (two : Balanced C s b u) : r = s ∧ a = b := by
  have le : ∀ i, a i ≤ b i := by
    intro i
    apply Classical.byContradiction
    intro large
    have bound := Nat.mul_le_mul_left C.modulus (by omega : (1 + b i) + 1 ≤ 1 + a i)
    rw [Nat.mul_add _ (1 + b i), Nat.mul_one, ← one i, ← two i] at bound
    have := hr' i
    have := hs i
    omega
  have eq : a = b := by
    funext i
    apply Nat.le_antisymm (le i)
    apply Classical.byContradiction
    intro large
    have bound := Nat.mul_le_mul_left C.modulus (by omega : (1 + a i) + 1 ≤ 1 + b i)
    rw [Nat.mul_add _ (1 + a i), Nat.mul_one, ← one i, ← two i] at bound
    have := hs' i
    have := hr i
    omega
  subst b
  exact ⟨funext fun i => Nat.add_right_cancel ((one i).trans (two i).symm), rfl⟩

def joinDual (t : Nat) (v : Σ r : C.Box d, DualLayer C t r) : DualCell C d t :=
  let u := fun i => C.modulus * (1 + v.2.val i) - v.1.val i
  have bal : Balanced C v.1.val v.2.val u := fun i =>
    (join_digit (a := v.2.val i) (v.1.property.2.1 i)).2
  ⟨u, fun i => (join_digit (a := v.2.val i) (v.1.property.2.1 i)).1,
    (balanced_integral C bal).mp v.1.property.2.2.1,
    (balanced_grade C v.1 bal).mpr v.2.property⟩

theorem joinDual_balanced {t : Nat} (v : Σ r : C.Box d, DualLayer C t r) :
    Balanced C v.1.val v.2.val (joinDual C t v).val :=
  fun i => (join_digit (a := v.2.val i) (v.1.property.2.1 i)).2

theorem joinDual_injective {t : Nat} {v w : Σ r : C.Box d, DualLayer C t r}
    (eq : joinDual C t v = joinDual C t w) : v = w := by
  have first := joinDual_balanced C v
  rw [eq] at first
  obtain ⟨sameR, sameA⟩ := balanced_unique C v.1.property.1 v.1.property.2.1
    w.1.property.1 w.1.property.2.1 first (joinDual_balanced C w)
  cases v with
  | mk r a =>
    cases w with
    | mk s b =>
      have er : r = s := Subtype.ext sameR
      subst s
      have ea : a = b := Subtype.ext sameA
      subst b
      rfl

theorem joinDual_surjective {t : Nat} (u : DualCell C d t) :
    ∃ v : Σ r : C.Box d, DualLayer C t r, joinDual C t v = u := by
  have each (i) := split_digit C.modulus_pos (u.property.1 i)
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice each
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice hr
  have bal : Balanced C r a u.val := fun i => (ha i).2.2
  have grade := u.property.2.2
  have total := congrArg (d * ·) (balanced_total C bal)
  change d * (sumFin r + sumFin u.val) = d * (C.modulus * (k + 1 + sumFin a)) at total
  rw [Nat.mul_add, ← grade, Nat.mul_left_comm d C.modulus] at total
  have divides : C.modulus ∣ d * sumFin r :=
    ⟨d * (k + 1 + sumFin a) - t, by rw [Nat.mul_sub]; omega⟩
  let box : C.Box d := ⟨r, fun i => (ha i).1, fun i => (ha i).2.1,
    (balanced_integral C bal).mpr u.property.2.1, divides⟩
  let layer : DualLayer C t box := ⟨a, (balanced_grade C box bal).mp grade⟩
  refine ⟨⟨box, layer⟩, Subtype.ext (funext fun i => ?_)⟩
  change C.modulus * (1 + a i) - r i = u.val i
  rw [← bal i]
  omega

theorem count_dual_cell (hd : 0 < d) (t : Nat) :
    HasCount (DualCell C d t) (dualCount C d t) :=
  count_of_bijection (joinDual C t) (fun {_ _} eq => joinDual_injective C eq)
    (joinDual_surjective C) (count_dual C hd t)

section Lattice

variable {n : Nat} {h : Height} (S : HiveSimplex n h k d)
  (strict : Fin (k + 1) → Bool) (hc : ∃ i, strict i = false)

def zeroFlag (_ : Fin (k + 1)) : Bool := false

def forgetStrict {t : Nat} (v : DualCell (S.cone strict hc) d t) :
    (S.cone zeroFlag ⟨0, rfl⟩).Cell d t :=
  ⟨v.val, fun _ => Nat.zero_le _, v.property.2⟩

def atHive {t : Nat} (v : DualCell (S.cone strict hc) d t) : Fiber n h t :=
  (S.toLatticePoint (forgetStrict S strict hc v)).val

theorem atHive_coordinates {t : Nat} (v : DualCell (S.cone strict hc) d t) :
    S.coordinates t (atHive S strict hc v).val = fun i => (v.val i : Int) :=
  S.asFiber_coordinates (forgetStrict S strict hc v)

theorem offset_sign (b : Bool) (x : Nat) :
    offset b ≤ x ↔ if b then 0 < (x : Int) else 0 ≤ (x : Int) := by
  cases b <;> simp [offset] <;> omega

def dualToLattice (t : Nat) (v : DualCell (S.cone strict hc) d t) :
    {y : Fiber n h t // S.Contains (fun i => !strict i) t y.val} := by
  refine ⟨atHive S strict hc v, (S.toLatticePoint (forgetStrict S strict hc v)).property.1, ?_⟩
  rw [atHive_coordinates]
  exact fun i => (offset_sign _ _).mp (v.property.1 i)

theorem count_dual_lattice (hd : 0 < d) (t : Nat) :
    HasCount {y : Fiber n h t // S.Contains (fun i => !strict i) t y.val}
      (dualCount (S.cone strict hc) d t) := by
  refine count_of_bijection (dualToLattice S strict hc t) ?_ ?_ (count_dual_cell _ hd t)
  · intro v w eq
    have same := congrArg Subtype.val eq
    change atHive S strict hc v = atHive S strict hc w at same
    have coords := congrArg (fun z : Fiber n h t => S.coordinates t z.val) same
    change S.coordinates t (atHive S strict hc v).val = S.coordinates t (atHive S strict hc w).val at coords
    rw [atHive_coordinates, atHive_coordinates] at coords
    exact Subtype.ext (funext fun i => Int.ofNat_inj.mp (congrFun coords i))
  · intro y
    have mem : S.Contains zeroFlag t y.val.val := by
      refine ⟨y.property.1, fun i => ?_⟩
      have := y.property.2 i
      cases flag : strict i <;> simp [flag, zeroFlag] at this ⊢ <;> omega
    obtain ⟨u, eq⟩ := (S.lattice_bijection (strict := zeroFlag) (closed := ⟨0, rfl⟩) t).surjective
      ⟨y.val, mem⟩
    have point : (S.toLatticePoint u).val = y.val := congrArg Subtype.val eq
    have signs := y.property.2
    rw [← point, show S.coordinates t (S.toLatticePoint u).val.val =
        fun i => (u.val i : Int) from S.asFiber_coordinates u] at signs
    let v : DualCell (S.cone strict hc) d t :=
      ⟨u.val, fun i => (offset_sign (!strict i) _).mpr (signs i), u.property.2⟩
    exact ⟨v, Subtype.ext point⟩

end Lattice
end InteriorLR

#print axioms InteriorLR.count_dual_cell
#print axioms InteriorLR.count_dual_lattice
