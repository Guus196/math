import PolyExact

/-!
For a half-open cell of dimension k and common ray grade d, each residue
r of height h has complementary residue of height d(k+1)-h. Comparing
opposite arguments u+t=dm gives a congruence modulo m after clearing k!.
The dual layer is defined directly, so the completely open case is included.
-/

namespace InteriorLR
open HiveEhrhart HiveDichotomy.LR PolynomialGrowth
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial
open EhrhartCells.TypeA.Kostant (weakInt weakCount factorial rising)

theorem rising_reflect (k : Nat) (x : Int) :
    rising k (-x) = altSign k * rising k (x - (k : Int) - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show x - ((k + 1 : Nat) : Int) - 1 = (x - (k : Int) - 1) - 1 by omega,
      TypeA.Kostant.rising_shift, TypeA.Kostant.rising, ih, altSign]
    rw [show -x + ((k + 1 : Nat) : Int) = -(x - (k : Int) - 1) by omega,
      Int.neg_mul, Int.neg_mul, Int.mul_left_comm]

-- The two small arithmetic lemmas have private counterparts in SimplicialResidues.
theorem rising_congruence (k : Nat) {m x y : Int} (step : m ∣ x - y) :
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

theorem rising_vanish (k : Nat) (x : Int) (lo : -(k : Int) ≤ x) (hi : x < 0) :
    rising k x = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [TypeA.Kostant.rising]
    by_cases h : x = -((k + 1 : Nat) : Int)
    · rw [h, show -((k + 1 : Nat) : Int) + ((k + 1 : Nat) : Int) = 0 by omega, Int.zero_mul]
    · rw [ih (by omega), Int.mul_zero]

theorem cleared_weak (k : Nat) (x : Int) (lo : -(k : Int) ≤ x) :
    factorial k * ((weakInt k x).toNat : Int) = rising k x := by
  by_cases neg : x < 0
  · rw [TypeA.Kostant.weakInt, if_pos neg, rising_vanish k x lo neg]
    simp
  · rw [TypeA.Kostant.weakInt, if_neg neg, Int.toNat_ofNat,
      TypeA.Kostant.factorial_weakCount, Int.toNat_of_nonneg (by omega)]

variable {k d : Nat} (C : Simplicial.Cone k)

def DualLayer (t : Nat) (r : C.Box d) : Type :=
  {a : Weights (k + 1) // t + C.height r = d * (k + 1 + sumFin a)}

def dualLayerCount (t : Nat) (r : C.Box d) : Nat :=
  if d ∣ t + C.height r then
    (weakInt k ((((t + C.height r) / d : Nat) : Int) - (k : Int) - 1)).toNat
  else 0

theorem dual_grade {t : Nat} (hd : 0 < d) (r : C.Box d) (a : Weights (k + 1)) :
    t + C.height r = d * (k + 1 + sumFin a) ↔
      d ∣ t + C.height r ∧
        ((sumFin a : Nat) : Int) = (((t + C.height r) / d : Nat) : Int) - (k : Int) - 1 := by
  constructor
  · intro eq
    refine ⟨⟨_, eq⟩, ?_⟩
    rw [eq, Nat.mul_div_cancel_left _ hd]
    omega
  · rintro ⟨divides, grade⟩
    rw [show k + 1 + sumFin a = (t + C.height r) / d by omega]
    exact (Nat.mul_div_cancel' divides).symm

theorem count_dual_layer (hd : 0 < d) (t : Nat) (r : C.Box d) :
    HasCount (DualLayer C t r) (dualLayerCount C t r) := by
  by_cases same : d ∣ t + C.height r
  · rw [dualLayerCount, if_pos same, TypeA.Kostant.weakInt]
    let q := (((t + C.height r) / d : Nat) : Int) - (k : Int) - 1
    by_cases neg : q < 0
    · rw [if_pos neg]
      refine ⟨[], by simp, fun a => False.elim ?_, rfl⟩
      have impossible : ((sumFin a.val : Nat) : Int) = q :=
        ((dual_grade C hd r _).mp a.property).2
      omega
    · rw [if_neg neg, Int.toNat_ofNat]
      let into (a : {u : Weights (k + 1) // sumFin u = q.toNat}) : DualLayer C t r :=
        ⟨a.val, (dual_grade C hd r _).mpr ⟨same, by
          rw [a.property, Int.toNat_of_nonneg (by omega : 0 ≤ q)]⟩⟩
      refine count_of_bijection into
        (fun {_ _} eq => Subtype.ext (congrArg (fun z : DualLayer C t r => z.val) eq))
        (fun a => ?_) (count_compositions k q.toNat)
      have grade : ((sumFin a.val : Nat) : Int) = q := ((dual_grade C hd r _).mp a.property).2
      exact ⟨⟨a.val, by omega⟩, Subtype.ext rfl⟩
  · rw [dualLayerCount, if_neg same]
    exact ⟨[], by simp, fun a => False.elim (same ((dual_grade C hd r _).mp a.property).1), rfl⟩

theorem residues {t u m h : Nat} (_hd : 0 < d) (pair : t + u = d * m) :
    u % d = h % d ↔ d ∣ t + h := by
  constructor
  · intro same
    have div : d ∣ t + u := ⟨m, pair⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, ← same, ← Nat.add_mod, Nat.mod_eq_zero_of_dvd div]
  · rintro ⟨q, hq⟩
    have eq : u + d * q = h + d * m := by omega
    have congr := congrArg (· % d) eq
    simpa only [Nat.add_mul_mod_self_left] using congr

theorem quotient_pair {t u m h : Nat} (hd : 0 < d) (pair : t + u = d * m)
    (same : u % d = h % d) :
    ((u / d : Nat) : Int) - ((h / d : Nat) : Int) =
      (m : Int) - (((t + h) / d : Nat) : Int) := by
  have full := Nat.mul_div_cancel' ((residues hd pair).mp same)
  have remU := Nat.mod_add_div u d
  have remH := Nat.mod_add_div h d
  have eq : d * (u / d + (t + h) / d) = d * (h / d + m) := by
    simp only [Nat.mul_add]
    omega
  have := Nat.eq_of_mul_eq_mul_left hd eq
  omega

theorem layer_reciprocity (hd : 0 < d) {t u m : Nat} (ht : 0 < t)
    (pair : t + u = d * m) (r : C.Box d) :
    (m : Int) ∣ factorial k * (C.layerCount u r : Int) -
      altSign k * (factorial k * (dualLayerCount C t r : Int)) := by
  change (m : Int) ∣ factorial k *
    ((if u % d = C.height r % d then (weakInt k
      (((u / d : Nat) : Int) - ((C.height r / d : Nat) : Int))).toNat else 0 : Nat) : Int) - _
  unfold dualLayerCount
  by_cases same : u % d = C.height r % d
  · have divides := (residues hd pair).mp same
    have hlt : C.height r / d < k + 1 := (Nat.div_lt_iff_lt_mul hd).mpr (by
      rw [Nat.mul_comm]; exact C.height_lt hd r)
    have pos : 0 < (t + C.height r) / d := by
      have eq := Nat.mul_div_cancel' divides
      apply Classical.byContradiction
      intro neg
      rw [Nat.eq_zero_of_not_pos neg, Nat.mul_zero] at eq
      omega
    have nonneg : 0 ≤ ((u / d : Nat) : Int) := Int.ofNat_nonneg _
    rw [if_pos same, if_pos divides, cleared_weak _ _ (by omega), cleared_weak _ _ (by omega),
      ← rising_reflect, quotient_pair hd pair same]
    exact rising_congruence k ⟨1, by rw [Int.mul_one]; omega⟩
  · rw [if_neg same, if_neg (fun h => same ((residues hd pair).mpr h))]
    simp

def dualCount (d t : Nat) : Nat := ((C.boxList d).map (dualLayerCount C t)).sum

theorem count_dual (hd : 0 < d) (t : Nat) :
    HasCount (Σ r : C.Box d, DualLayer C t r) (dualCount C d t) :=
  count_sigma_of_list (C.boxList_nodup d) C.mem_boxList (dualLayerCount C t)
    (count_dual_layer C hd t)

theorem cell_reciprocity (hd : 0 < d) {t u m : Nat} (ht : 0 < t) (pair : t + u = d * m) :
    (m : Int) ∣ factorial k * (C.cellCount d u : Int) -
      altSign k * (factorial k * (dualCount C d t : Int)) := by
  unfold Simplicial.Cone.cellCount dualCount
  induction C.boxList d with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, Int.mul_add]
    have h := Int.dvd_add (layer_reciprocity C hd ht pair r) ih
    rw [show ∀ a b c e : Int, a + b - (c + e) = a - c + (b - e) from by
      intro a b c e; omega]
    exact h

end InteriorLR

#print axioms InteriorLR.count_dual
#print axioms InteriorLR.cell_reciprocity
