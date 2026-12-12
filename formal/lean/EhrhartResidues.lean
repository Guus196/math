import EhrhartCells

namespace EhrhartCells

open HiveEhrhart

def translateList (C : Cone) (F : Facets) (h q : Nat) : List Weights :=
  (C.boxList F h).flatMap (fun r => (KTT.Triangle.enumerate q).map (translate C.modulus r))

theorem mem_translateList {C : Cone} {F : Facets} {h q : Nat} {u : Weights} :
    u ∈ translateList C F h q ↔
      ∃ (r a : Weights), r ∈ C.boxList F h ∧ total a = q ∧ translate C.modulus r a = u := by
  simp only [translateList, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨r, hr, a, ha, eq⟩
    exact ⟨r, a, hr, (KTT.Triangle.mem_enumerate q a.1 a.2.1 a.2.2).mp ha, eq⟩
  · rintro ⟨r, a, hr, ha, eq⟩
    exact ⟨r, hr, a, (KTT.Triangle.mem_enumerate q a.1 a.2.1 a.2.2).mpr ha, eq⟩

theorem translateList_nodup (C : Cone) (F : Facets) (h q : Nat) :
    (translateList C F h q).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨_, lo, hi⟩ := mem_boxList.mp hr
    exact List.pairwise_map.mpr ((KTT.Triangle.nodup_enumerate q).imp
      (fun ne eq => ne (translate_injective lo hi lo hi eq).2))
  · apply List.Pairwise.imp_of_mem _ (box_list_nodup C F h)
    intro r s hr hs ne x hx y hy eq
    obtain ⟨_, lr, ur⟩ := mem_boxList.mp hr
    obtain ⟨_, ls, us⟩ := mem_boxList.mp hs
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact ne (translate_injective lr ur ls us eq).1

theorem length_translateList (C : Cone) (F : Facets) (h q : Nat) :
    (translateList C F h q).length = C.boxCount F h * triangleCount q := by
  simp [translateList, List.length_flatMap, KTT.Triangle.length_enumerate, Cone.boxCount,
    triangleCount, List.map_const']

def progression (d s k : Nat) : Nat := s + d * k

private def layers (C : Cone) (F : Facets) (s k : Nat) : List Weights :=
  ([0, 1, 2] : List Nat).flatMap
    (fun j => translateList C F (progression C.degree s j) (k - j))

private theorem layers_nodup (C : Cone) (F : Facets) (s k : Nat) :
    (layers C F s k).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun _ _ => translateList_nodup .., ?_⟩
  have distinct : ([0, 1, 2] : List Nat).Nodup := by decide
  apply distinct.imp
  intro i j ne x hx y hy eq
  obtain ⟨r, a, hr, _, rfl⟩ := mem_translateList.mp hx
  obtain ⟨v, b, hv, _, rfl⟩ := mem_translateList.mp hy
  obtain ⟨sr, lr, ur⟩ := mem_boxList.mp hr
  obtain ⟨sv, lv, uv⟩ := mem_boxList.mp hv
  obtain ⟨rfl, _⟩ := translate_injective lr ur lv uv eq
  have height := Nat.eq_of_mul_eq_mul_left C.modulus_pos (sr.2.symm.trans sv.2)
  exact ne (Nat.eq_of_mul_eq_mul_left C.degree_pos (Nat.add_left_cancel height))

private theorem mem_layers {C : Cone} {F : Facets} {s k : Nat} {u : Weights}
    (closed : HasClosed F) (hs : s < C.degree) (hk : 2 ≤ k) :
    u ∈ layers C F s k ↔ C.slice (progression C.degree s k) u ∧ lower F u := by
  rw [layers, List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, hu⟩
    have le : j ≤ k := by simp at hj; omega
    obtain ⟨r, a, hr, hq, rfl⟩ := mem_translateList.mp hu
    obtain ⟨sliced, lo, _⟩ := mem_boxList.mp hr
    have h := slice_translate (a := a) sliced
    rw [hq, progression, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le le] at h
    exact ⟨h, lower_translate lo⟩
  · rintro ⟨hslice, lo⟩
    obtain ⟨h, r, a, hr, lr, ur, grade, eq⟩ := cell_decomposition hslice lo
    have bound := box_height_lt closed hr ur
    have hmod : h % C.degree = s := by
      have residues := congrArg (fun x : Nat => x % C.degree) grade
      simpa [progression, Nat.mod_eq_of_lt hs] using residues.symm
    let j := h / C.degree
    have hj : progression C.degree s j = h := by
      simpa only [progression, j, hmod] using Nat.mod_add_div h C.degree
    have jbound : j < 3 := by
      apply (Nat.mul_lt_mul_left C.degree_pos).mp
      change C.degree * j < C.degree * 3
      rw [Nat.mul_comm C.degree 3]
      unfold progression at hj
      omega
    have k_eq : k = j + total a := by
      apply Nat.eq_of_mul_eq_mul_left C.degree_pos
      rw [Nat.mul_add]
      rw [← hj, progression, progression, Nat.add_assoc] at grade
      exact Nat.add_left_cancel grade
    have jm : j ∈ ([0, 1, 2] : List Nat) := by
      have cases (i : Nat) (hi : i < 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      simpa using cases j jbound
    have aq : total a = k - j := by rw [k_eq, Nat.add_sub_cancel_left]
    exact ⟨j, jm, mem_translateList.mpr
      ⟨r, a, mem_boxList.mpr ⟨hj.symm ▸ hr, lr, ur⟩, aq, eq.symm⟩⟩

/-- In a residue class `s`, the three possible box heights are
    `s`, `s+d`, and `s+2d`. Each lattice residue at height `s+jd`
    contributes one set of triples summing to `k-j`. -/
theorem count_on_progression (C : Cone) (F : Facets) (closed : HasClosed F)
    {s k : Nat} (hs : s < C.degree) (hk : 2 ≤ k) :
    HasCount (Cell C F (progression C.degree s k))
      (C.boxCount F s * triangleCount k +
        C.boxCount F (s + C.degree) * triangleCount (k - 1) +
        C.boxCount F (s + C.degree * 2) * triangleCount (k - 2)) := by
  have enumerated := count_of_list (layers_nodup C F s k) (fun _ => mem_layers closed hs hk)
  simp only [layers, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil,
    Nat.add_zero, length_translateList, progression, Nat.mul_zero, Nat.mul_one, Nat.sub_zero]
    at enumerated
  simpa only [Nat.add_assoc] using enumerated

def sample (d k : Nat) : Nat := progression d (d - 1) k

theorem sample_positive {d : Nat} (hd : 0 < d) {k : Nat} (hk : 0 < k) :
    0 < sample d k := by
  have := Nat.mul_pos hd hk
  unfold sample progression
  omega

/-- The value at `-1` of the degree-two constituent in residue `-1 mod d`
    is the complementary count at scale one. The integer weights interpolate
    at `-1` from the samples `3d-1,4d-1,5d-1`. -/
theorem complementary_count_from_samples (C : Cone) (F : Facets) (closed : HasClosed F) :
    (C.boxCount F (3 * C.degree - 1) : Int) =
      10 * ((C.cellList F (sample C.degree 2)).length : Int) -
      15 * ((C.cellList F (sample C.degree 3)).length : Int) +
       6 * ((C.cellList F (sample C.degree 4)).length : Int) := by
  have hd := C.degree_pos
  have h : C.degree - 1 + C.degree * 2 = 3 * C.degree - 1 := by omega
  have count (k : Nat) (hk : 2 ≤ k) :=
    count_unique (cell_count C F (sample C.degree k))
      (count_on_progression C F closed (s := C.degree - 1) (k := k) (by omega) hk)
  rw [count 2 (by decide), count 3 (by decide), count 4 (by decide), h]
  simp only [Int.natCast_add, Int.natCast_mul]
  change (C.boxCount F (3 * C.degree - 1) : Int) =
    10 * (_ * 6 + _ * 3 + _ * 1) -
    15 * (_ * 10 + _ * 6 + _ * 3) +
     6 * (_ * 15 + _ * 10 + _ * 6)
  simp only [Int.mul_comm _ (1 : Int), Int.mul_comm _ (3 : Int), Int.mul_comm _ (6 : Int),
    Int.mul_comm _ (10 : Int), Int.mul_comm _ (15 : Int), Int.one_mul]
  omega

theorem interpolate_at_neg_one (P : Quadratic) (d : Nat) (hd : 0 < d) :
    P.numerator (-1) =
      10 * P.numerator (sample d 2) - 15 * P.numerator (sample d 3) +
        6 * P.numerator (sample d 4) := by
  have sample_eq (k : Nat) : (sample d k : Int) = ((k : Int) + 1) * (d : Int) - 1 := by
    unfold sample progression
    simp only [Int.natCast_add, Int.ofNat_sub (show 1 ≤ d from hd), Int.natCast_one, Int.natCast_mul,
      Int.add_mul, Int.one_mul, Int.mul_comm (d : Int)]
    omega
  let x : Int := d
  have square (n : Int) : (n * x - 1) * (n * x - 1) =
      n * n * (x * x) - n * x - n * x + 1 := by
    have diagonal : n * x * (n * x) = n * n * (x * x) := by ac_rfl
    simp only [Int.mul_sub, Int.sub_mul, diagonal, Int.one_mul, Int.mul_one]
    omega
  have eval (n : Int) :
      P.numerator (n * x - 1) =
        n * n * (P.quadratic * (x * x)) + n * (P.linear * x - 2 * (P.quadratic * x)) +
          P.numerator (-1) := by
    have degreeTwo : P.quadratic * (n * n * (x * x)) =
        n * n * (P.quadratic * (x * x)) := by ac_rfl
    have degreeOne : P.quadratic * (n * x) = n * (P.quadratic * x) := by ac_rfl
    simp only [Quadratic.numerator, square, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_one,
      Int.mul_add, Int.mul_sub, degreeOne, degreeTwo, Int.mul_left_comm P.linear n,
      Int.mul_left_comm n 2]
    omega
  rw [show (sample d 2 : Int) = 3 * x - 1 from sample_eq 2,
    show (sample d 3 : Int) = 4 * x - 1 from sample_eq 3,
    show (sample d 4 : Int) = 5 * x - 1 from sample_eq 4, eval, eval, eval]
  simp only [Int.reduceMul]
  omega

/-- Reciprocity for one weight cell whose positive-scale count is a single
    quadratic polynomial. For `allClosed`, its opposite is relative interior. -/
theorem cell_reciprocity_at_one (C : Cone) (F : Facets) (closed : HasClosed F) (P : Quadratic)
    (law : ∀ t : Nat, 0 < t → P.numerator t = P.denominator * (C.cellList F t).length) :
    ∃ k : Nat, HasCount (Cell C (opposite F) 1) k ∧ P.numerator (-1) = P.denominator * k := by
  have hd := C.degree_pos
  refine ⟨_, complementary_count_at_one C F closed, ?_⟩
  rw [interpolate_at_neg_one P C.degree hd, complementary_count_from_samples C F closed,
    law _ (sample_positive hd (by decide : 0 < 2)), law _ (sample_positive hd (by decide : 0 < 3)),
    law _ (sample_positive hd (by decide : 0 < 4))]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_left_comm P.denominator]

end EhrhartCells

#print axioms EhrhartCells.mem_translateList
#print axioms EhrhartCells.translateList_nodup
#print axioms EhrhartCells.count_on_progression
#print axioms EhrhartCells.complementary_count_from_samples
#print axioms EhrhartCells.interpolate_at_neg_one
#print axioms EhrhartCells.cell_reciprocity_at_one

