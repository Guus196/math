import SimplicialCone

namespace EhrhartCells.Simplicial

open HiveEhrhart HiveDichotomy.LR
open PolynomialGrowth
open TypeA.Kostant (weakInt weakCount factorial rising)

private theorem rising_zero_below (k : Nat) (x : Int) (lo : -(k : Int) ≤ x) (hi : x < 0) :
    rising k x = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [TypeA.Kostant.rising]
    by_cases h : x = -((k + 1 : Nat) : Int)
    · rw [h, show -((k + 1 : Nat) : Int) + ((k + 1 : Nat) : Int) = 0 by omega, Int.zero_mul]
    · rw [ih (by omega), Int.mul_zero]

private theorem rising_dvd_sub (k : Nat) {m x y : Int} (step : m ∣ x - y) :
    m ∣ rising k x - rising k y := by
  induction k with
  | zero => simp [TypeA.Kostant.rising]
  | succ k ih =>
    simp only [TypeA.Kostant.rising]
    rw [show (x + (k + 1 : Nat)) * rising k x - (y + (k + 1 : Nat)) * rising k y =
      (x - y) * rising k x + (y + (k + 1 : Nat)) * (rising k x - rising k y) by
        simp only [Int.add_mul, Int.sub_mul, Int.mul_sub]; omega]
    exact Int.dvd_add
      (by simpa only [Int.mul_comm (x - y)] using dvd_scale step (rising k x))
      (dvd_scale ih _)

private theorem weakInt_cast (k : Nat) (x : Int) :
    (weakInt k x).toNat = if x < 0 then 0 else weakCount k x.toNat := by
  by_cases neg : x < 0 <;> simp [TypeA.Kostant.weakInt, neg]

private theorem cleared_weakInt (k : Nat) (x : Int) (lo : -(k : Int) ≤ x) :
    factorial k * ((weakInt k x).toNat : Int) = rising k x := by
  rw [weakInt_cast]
  by_cases h : x < 0
  · rw [if_pos h, Int.natCast_zero, Int.mul_zero, rising_zero_below k x lo h]
  · rw [if_neg h, TypeA.Kostant.factorial_weakCount, Int.toNat_of_nonneg (by omega)]

private def quotientDifference (t s d : Nat) : Int :=
  ((t / d : Nat) : Int) - ((s / d : Nat) : Int)

private theorem grade_iff {d t s a : Nat} (hd : 0 < d) :
    s + d * a = t ↔ t % d = s % d ∧ (a : Int) = quotientDifference t s d := by
  constructor
  · intro eq
    subst t
    rw [Nat.add_mul_mod_self_left, quotientDifference, Nat.add_mul_div_left _ _ hd, Int.natCast_add]
    exact ⟨rfl, by omega⟩
  · rintro ⟨same, eq⟩
    have divEq : t / d = s / d + a := by
      unfold quotientDifference at eq
      omega
    calc
      s + d * a = (s % d + d * (s / d)) + d * a := by rw [Nat.mod_add_div]
      _ = t % d + d * (t / d) := by rw [divEq, ← same, Nat.mul_add, Nat.add_assoc]
      _ = t := Nat.mod_add_div t d

private theorem map_finRange {N : Nat} (f : Fin N → α) :
    (List.finRange N).map f = List.ofFn f := by
  induction N with
  | zero => simp [List.ofFn_zero]
  | succ N ih => rw [List.finRange_succ, List.map_cons, List.map_map, List.ofFn_succ, ih]; rfl

private theorem sum_bound {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (bound : ∀ a ∈ xs, f a ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [Nat.add_comm (xs.length * B) B]
    exact Nat.add_le_add (bound a (by simp)) (ih fun b mem => bound b (List.mem_cons_of_mem _ mem))

private theorem weakCount_bound (k q : Nat) : weakCount k q ≤ (q + 1) ^ k := by
  induction k generalizing q with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [TypeA.Kostant.weakCount, Nat.pow_succ, Nat.mul_comm ((q + 1) ^ k)]
    have bound := sum_bound (List.range (q + 1)) (weakCount k) ((q + 1) ^ k) (fun used mem =>
      Nat.le_trans (ih used) (Nat.pow_le_pow_left (List.mem_range.mp mem) k))
    simpa only [List.length_range] using bound
namespace Cone

variable {k d : Nat} (C : Cone k)

def layerCount (t : Nat) (r : C.Box d) : Nat :=
  if t % d = C.height r % d then (weakInt k (quotientDifference t (C.height r) d)).toNat else 0

theorem count_layer (hd : 0 < d) (t : Nat) (r : C.Box d) :
    HasCount (C.Layer t r) (C.layerCount t r) := by
  by_cases same : t % d = C.height r % d
  · rw [layerCount, if_pos same, weakInt_cast]
    let q := quotientDifference t (C.height r) d
    by_cases neg : q < 0
    · rw [if_pos neg]
      refine ⟨[], by simp, fun a => False.elim ?_, rfl⟩
      have impossible : (sumFin a.val : Nat) = q := ((grade_iff hd).mp a.property).2
      omega
    · rw [if_neg neg]
      have cast : (q.toNat : Int) = q := Int.toNat_of_nonneg (by omega)
      let toLayer (a : {u : Weights (k + 1) // sumFin u = q.toNat}) : C.Layer t r :=
        ⟨a.val, (grade_iff hd).mpr ⟨same, by rw [a.property, cast]⟩⟩
      refine count_of_bijection toLayer (fun {_ _} eq => Subtype.ext (congrArg (fun z : C.Layer t r => z.val) eq))
        (fun a => ?_) (count_compositions k q.toNat)
      have grade : ((sumFin a.val : Nat) : Int) = q := ((grade_iff hd).mp a.property).2
      exact ⟨⟨a.val, by omega⟩, Subtype.ext rfl⟩
  · rw [layerCount, if_neg same]
    exact ⟨[], by simp, fun a => False.elim (same ((grade_iff hd).mp a.property).1), rfl⟩

def cellCount (d t : Nat) : Nat := ((C.boxList d).map (C.layerCount t)).sum

theorem count_cell (hd : 0 < d) (t : Nat) : HasCount (C.Cell d t) (C.cellCount d t) :=
  count_of_bijection (C.realize t) (fun {_ _} eq => C.realize_injective eq) (fun z => C.realize_surjective z)
    (count_sigma_of_list (C.boxList_nodup d) C.mem_boxList (C.layerCount t) (C.count_layer hd t))

theorem cell_growth (d t : Nat) :
    C.cellCount d t ≤ (C.boxList d).length * (t + 1) ^ k := by
  apply sum_bound
  intro r _
  unfold layerCount
  split
  · rw [weakInt_cast]
    split
    · exact Nat.zero_le _
    · have qLe : (quotientDifference t (C.height r) d).toNat ≤ t := by
        have le : quotientDifference t (C.height r) d ≤ (t : Int) := by
          calc
            _ ≤ ((t / d : Nat) : Int) :=
              Int.sub_le_self _ (Int.ofNat_nonneg _)
            _ ≤ (t : Int) := by exact_mod_cast Nat.div_le_self t d
        simpa only [Int.toNat_ofNat] using Int.toNat_le_toNat le
      exact Nat.le_trans (weakCount_bound k _) (Nat.pow_le_pow_left (by omega) k)
  · exact Nat.zero_le _
private theorem quotientDifference_bound (hd : 0 < d) (t : Nat) (r : C.Box d) :
    -(k : Int) ≤ quotientDifference t (C.height r) d := by
  have heightBound := C.height_lt hd r
  have quotBound : C.height r / d < k + 1 := (Nat.div_lt_iff_lt_mul hd).mpr (by
    rwa [Nat.mul_comm])
  have castBound : ((C.height r / d : Nat) : Int) ≤ (k : Int) := by
    exact_mod_cast Nat.le_of_lt_succ quotBound
  unfold quotientDifference
  have tNonneg : 0 ≤ ((t / d : Nat) : Int) := Int.ofNat_nonneg _
  exact Int.le_trans (Int.neg_le_neg castBound) (by omega)

private theorem layer_shift_dvd (hd : 0 < d) (t m : Nat) (r : C.Box d) :
    (m : Int) ∣ factorial k * (C.layerCount (t + d * m) r : Int) -
      factorial k * (C.layerCount t r : Int) := by
  unfold layerCount
  rw [Nat.add_mul_mod_self_left]
  by_cases same : t % d = C.height r % d
  · rw [if_pos same, if_pos same,
      cleared_weakInt _ _ (C.quotientDifference_bound hd _ r),
      cleared_weakInt _ _ (C.quotientDifference_bound hd _ r)]
    apply rising_dvd_sub
    refine ⟨1, ?_⟩
    unfold quotientDifference
    rw [Nat.add_mul_div_left _ _ hd, Int.natCast_add, Int.mul_one]
    omega
  · simp [same]

private theorem sum_dvd_difference {α : Type} (xs : List α) (m : Int) (D : Int)
    (f g : α → Nat) (divides : ∀ a ∈ xs, m ∣ D * (f a : Int) - D * (g a : Int)) :
    m ∣ D * ((xs.map f).sum : Nat) - D * ((xs.map g).sum : Nat) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have head := divides a (by simp)
    have tail := ih (fun a mem => divides a (List.mem_cons_of_mem _ mem))
    have sum := Int.dvd_add head tail
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, Int.mul_add]
    rw [show D * (f a : Int) + D * ((xs.map f).sum : Nat) -
      (D * (g a : Int) + D * ((xs.map g).sum : Nat)) =
        D * (f a : Int) - D * (g a : Int) +
          (D * ((xs.map f).sum : Nat) - D * ((xs.map g).sum : Nat)) by omega]
    exact sum

/-- On each arithmetic progression, a cleared cell count has the congruence
    of a polynomial, including before the first occupied layer of a residue. -/
theorem cell_shift_dvd (hd : 0 < d) (t m : Nat) :
    (m : Int) ∣ factorial k * (C.cellCount d (t + d * m) : Int) -
      factorial k * (C.cellCount d t : Int) :=
  sum_dvd_difference (C.boxList d) m (factorial k) _ _
    (fun r _ => C.layer_shift_dvd hd t m r)

theorem family_shift_dvd {N : Nat} (cells : Fin N → Cone k) (hd : 0 < d) (t m : Nat) :
    (m : Int) ∣ factorial k * ((sumFin fun i => (cells i).cellCount d (t + d * m) : Nat) : Int) -
      factorial k * ((sumFin fun i => (cells i).cellCount d t : Nat) : Int) := by
  simp only [sumFin, ← map_finRange]
  exact sum_dvd_difference (List.finRange N) m (factorial k) _ _
    (fun i _ => (cells i).cell_shift_dvd hd t m)

end Cone

private theorem finRange_nodup (N : Nat) : (List.finRange N).Nodup := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨?_, List.pairwise_map.mpr (ih.imp (fun ne eq => ne (Fin.succ_inj.mp eq)))⟩
    intro appears
    obtain ⟨i, _, eq⟩ := List.mem_map.mp appears
    exact Fin.succ_ne_zero i eq
theorem count_fin_sigma {N : Nat} {β : Fin N → Type} (sizes : Weights N)
    (counts : ∀ i, HasCount (β i) (sizes i)) : HasCount (Sigma β) (sumFin sizes) := by
  have complete (i : Fin N) : i ∈ List.finRange N := List.mem_ofFn.mpr ⟨i, rfl⟩
  simpa only [sumFin, map_finRange] using
    count_sigma_of_list (finRange_nodup N) complete sizes counts

/-- The arithmetic part of the arbitrary-dimensional Ehrhart argument.
    A half-open simplicial dissection of a graded lattice fiber and a tail
    polynomial force the same polynomial at every natural scale. -/
theorem exact_of_eventual {k d N : Nat} {α : Nat → Type} {f : Nat → Nat}
    (hd : 0 < d) (cells : Fin N → Cone k)
    (cover : ∀ t, Bijection (Σ i : Fin N, (cells i).Cell d t) (α t))
    (counts : ∀ t, HasCount (α t) (f t))
    (eventual : EventualRationalPolynomialLaw f) : RationalPolynomialLaw f := by
  obtain ⟨D, Dpos, coeffs, start, tail⟩ := eventual
  have agrees (t : Nat) : f t = sumFin (fun i => (cells i).cellCount d t) :=
    count_unique (counts t) ((cover t).count (count_fin_sigma _ (fun i => (cells i).count_cell hd t)))
  refine ⟨D, Dpos, coeffs, fun t => ?_⟩
  let F := factorial k
  let diff := F * evaluate coeffs t - D * (F * (f t : Int))
  let m := diff.natAbs + start + 1
  let u := t + d * m
  have past : start ≤ u := by have := Nat.le_mul_of_pos_left m hd; omega
  have eqTail : F * evaluate coeffs u - D * (F * (f u : Int)) = 0 := by
    rw [tail u past, Int.mul_left_comm F D, Int.sub_self]
  have polyStep : (m : Int) ∣ (t : Int) - (u : Int) := by
    refine ⟨-(d : Int), ?_⟩
    simp only [u, Int.natCast_add, Int.natCast_mul, Int.mul_neg]
    rw [Int.mul_comm (m : Int) (d : Int)]
    omega
  have a := dvd_scale (dvd_evaluate_sub polyStep coeffs) F
  have b : (m : Int) ∣ F * (f u : Int) - F * (f t : Int) := by
    rw [agrees u, agrees t]
    exact Cone.family_shift_dvd cells hd t m
  have sum := Int.dvd_add a (dvd_scale b D)
  simp only [Int.mul_sub] at sum
  have divides : (m : Int) ∣ diff := by
    rw [show diff = F * evaluate coeffs t - F * evaluate coeffs u +
      (D * (F * (f u : Int)) - D * (F * (f t : Int))) by dsimp only [diff]; omega]
    exact sum
  have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs divides (show diff.natAbs < (m : Int).natAbs by
    simp only [Int.natAbs_ofNat, m]; omega)
  dsimp only [diff] at zero
  rw [Int.mul_left_comm D F, ← Int.mul_sub] at zero
  exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp zero).resolve_left
    (Int.ne_of_gt (TypeA.Kostant.factorial_positive k)))

private theorem abs_cast_pow (t j : Nat) : ((t : Int) ^ j).natAbs = t ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Int.pow_succ, Nat.pow_succ, Int.natAbs_mul, ih, Int.natAbs_ofNat]

/-- A polynomial represented by integer coefficients may be trimmed to
    degree `k` whenever its exact count is bounded by a multiple of `t^k`. -/
private theorem trim_to_growth (k C : Nat) {f : Nat → Nat} (D : Int) (coeffs : List Int)
    (growth : ∀ t : Nat, 0 < t → f t ≤ C * t ^ k)
    (law : ∀ t : Nat, evaluate coeffs t = D * (f t : Int)) :
    ∃ cs : List Int, cs.length ≤ k + 1 ∧ ∀ t : Nat, evaluate cs t = D * (f t : Int) := by
  induction coeffs with
  | nil => exact ⟨[], Nat.zero_le _, law⟩
  | cons c cs ih =>
    by_cases small : cs.length ≤ k
    · exact ⟨c :: cs, Nat.succ_le_succ small, law⟩
    · have degree : k ≤ cs.length - 1 := by omega
      have leading : c = 0 := by
        apply Classical.byContradiction
        intro nonzero
        let t := D.natAbs * C + coefficientMass cs + 1
        have positive : 0 < t := by omega
        have large : 1 ≤ c.natAbs := Int.natAbs_pos.mpr nonzero
        have top : c * (t : Int) ^ cs.length = evaluate (c :: cs) t - evaluate cs t := by
          simp only [evaluate, Int.add_sub_cancel]
        have bound : t ^ cs.length ≤ (D.natAbs * C + coefficientMass cs) * t ^ (cs.length - 1) := by
          calc
            _ ≤ c.natAbs * t ^ cs.length := by simpa using Nat.mul_le_mul_right (t ^ cs.length) large
            _ = (c * (t : Int) ^ cs.length).natAbs := by rw [Int.natAbs_mul, abs_cast_pow]
            _ ≤ (evaluate (c :: cs) t).natAbs + (evaluate cs t).natAbs := by
              rw [top]
              exact Int.natAbs_sub_le _ _
            _ ≤ (D.natAbs * C) * t ^ (cs.length - 1) + coefficientMass cs * t ^ (cs.length - 1) := by
              rw [law t, Int.natAbs_mul, Int.natAbs_ofNat]
              apply Nat.add_le_add _ (evaluation_bound cs t positive)
              calc
                _ ≤ D.natAbs * (C * t ^ k) := Nat.mul_le_mul_left _ (growth t positive)
                _ = (D.natAbs * C) * t ^ k := by rw [Nat.mul_assoc]
                _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right positive degree)
            _ = _ := (Nat.add_mul _ _ _).symm
        have power : t ^ cs.length = t * t ^ (cs.length - 1) := by
          rw [show cs.length = cs.length - 1 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          congr 2
        rw [power] at bound
        have := Nat.le_of_mul_le_mul_right bound (Nat.pow_pos positive)
        omega
      exact ih (fun t => by simpa only [evaluate, leading, Int.zero_mul, Int.zero_add] using law t)

/-- The same certificate bounds the polynomial's degree by the dimension of
    its simplices. The constant is controlled by their finite residue boxes. -/
theorem exact_degree_of_eventual {k d N : Nat} {α : Nat → Type} {f : Nat → Nat}
    (hd : 0 < d) (cells : Fin N → Cone k)
    (cover : ∀ t, Bijection (Σ i : Fin N, (cells i).Cell d t) (α t))
    (counts : ∀ t, HasCount (α t) (f t))
    (eventual : EventualRationalPolynomialLaw f) :
    ∃ (D : Int) (cs : List Int), 0 < D ∧ cs.length ≤ k + 1 ∧
      ∀ t : Nat, evaluate cs t = D * (f t : Int) := by
  obtain ⟨D, Dpos, coeffs, law⟩ := exact_of_eventual hd cells cover counts eventual
  let boxes (i : Fin N) := ((cells i).boxList d).length
  have growth (t : Nat) (ht : 0 < t) : f t ≤ (sumFin boxes * 2 ^ k) * t ^ k := by
    have agrees : f t = sumFin (fun i => (cells i).cellCount d t) :=
      count_unique (counts t) ((cover t).count (count_fin_sigma _ (fun i => (cells i).count_cell hd t)))
    rw [agrees]
    calc
      _ ≤ sumFin (fun i => boxes i * (t + 1) ^ k) :=
        sumFin_nat_le (fun i => (cells i).cell_growth d t)
      _ = (t + 1) ^ k * sumFin boxes := by
        simp only [Nat.mul_comm (boxes _) ((t + 1) ^ k), sumFin_nat_mul]
      _ ≤ (2 * t) ^ k * sumFin boxes :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) k)
      _ = _ := by rw [Nat.mul_pow]; ac_rfl
  obtain ⟨cs, length, exactLaw⟩ := trim_to_growth k _ D coeffs growth law
  exact ⟨D, cs, Dpos, length, exactLaw⟩
end EhrhartCells.Simplicial

#print axioms EhrhartCells.Simplicial.Cone.count_cell
#print axioms EhrhartCells.Simplicial.Cone.cell_shift_dvd
#print axioms EhrhartCells.Simplicial.exact_of_eventual

#print axioms EhrhartCells.Simplicial.exact_degree_of_eventual
