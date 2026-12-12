import HiveEhrhart

namespace EhrhartCells

open HiveEhrhart

abbrev Weights := Nat × Nat × Nat
abbrev Row := Int × Int × Int
abbrev Facets := Bool × Bool × Bool

def allClosed : Facets := (false, false, false)

def opposite (F : Facets) : Facets := (!F.1, !F.2.1, !F.2.2)

def HasClosed (F : Facets) : Prop := F.1 = false ∨ F.2.1 = false ∨ F.2.2 = false

def offset (strict : Bool) : Nat := if strict then 1 else 0

def lower (F : Facets) (u : Weights) : Prop :=
  offset F.1 ≤ u.1 ∧ offset F.2.1 ≤ u.2.1 ∧ offset F.2.2 ≤ u.2.2

def upper (m : Nat) (F : Facets) (u : Weights) : Prop :=
  u.1 < m + offset F.1 ∧ u.2.1 < m + offset F.2.1 ∧ u.2.2 < m + offset F.2.2

/-- All three integral rays have the same positive height. A weight triple
    represents barycentric coordinates with common denominator `modulus`. -/
structure Cone where
  degree : Nat
  degree_pos : 0 < degree
  modulus : Nat
  modulus_pos : 0 < modulus
  rows : List Row

def total (u : Weights) : Nat := u.1 + u.2.1 + u.2.2

def dot (row : Row) (u : Weights) : Int :=
  row.1 * (u.1 : Int) + row.2.1 * (u.2.1 : Int) + row.2.2 * (u.2.2 : Int)

def Cone.integral (C : Cone) (u : Weights) : Prop :=
  ∀ row ∈ C.rows, (C.modulus : Int) ∣ dot row u

instance (C : Cone) (u : Weights) : Decidable (C.integral u) :=
  inferInstanceAs (Decidable (∀ row ∈ C.rows, (C.modulus : Int) ∣ dot row u))

def Cone.slice (C : Cone) (t : Nat) (u : Weights) : Prop :=
  C.integral u ∧ C.degree * total u = C.modulus * t

def Cell (C : Cone) (F : Facets) (t : Nat) := {u : Weights // C.slice t u ∧ lower F u}

def Box (C : Cone) (F : Facets) (h : Nat) :=
  {u : Weights // C.slice h u ∧ lower F u ∧ upper C.modulus F u}

def Cone.sliceList (C : Cone) (t : Nat) : List Weights :=
  (KTT.Triangle.enumerate (C.modulus * t / C.degree)).filter
    (fun u => decide (C.integral u ∧ C.degree * total u = C.modulus * t))

def Cone.cellList (C : Cone) (F : Facets) (t : Nat) : List Weights :=
  (C.sliceList t).filter (fun u => decide
    (offset F.1 ≤ u.1 ∧ offset F.2.1 ≤ u.2.1 ∧ offset F.2.2 ≤ u.2.2))

def Cone.boxList (C : Cone) (F : Facets) (h : Nat) : List Weights :=
  (C.cellList F h).filter (fun u => decide
    (u.1 < C.modulus + offset F.1 ∧ u.2.1 < C.modulus + offset F.2.1 ∧
      u.2.2 < C.modulus + offset F.2.2))

def Cone.boxCount (C : Cone) (F : Facets) (h : Nat) : Nat := (C.boxList F h).length

theorem mem_sliceList {C : Cone} {t : Nat} {u : Weights} :
    u ∈ C.sliceList t ↔ C.slice t u := by
  rw [Cone.sliceList, List.mem_filter, decide_eq_true_eq]
  change u ∈ KTT.Triangle.enumerate (C.modulus * t / C.degree) ∧ C.slice t u ↔ C.slice t u
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  apply (KTT.Triangle.mem_enumerate _ u.1 u.2.1 u.2.2).mpr
  change total u = C.modulus * t / C.degree
  rw [← h.2, Nat.mul_comm, Nat.mul_div_cancel _ C.degree_pos]

theorem mem_cellList {C : Cone} {F : Facets} {t : Nat} {u : Weights} :
    u ∈ C.cellList F t ↔ C.slice t u ∧ lower F u := by
  simp only [Cone.cellList, List.mem_filter, mem_sliceList, decide_eq_true_eq, lower]

theorem mem_boxList {C : Cone} {F : Facets} {h : Nat} {u : Weights} :
    u ∈ C.boxList F h ↔ C.slice h u ∧ lower F u ∧ upper C.modulus F u := by
  simp only [Cone.boxList, List.mem_filter, mem_cellList, decide_eq_true_eq, upper, and_assoc]

theorem count_of_list {α : Type} {p : α → Prop} {xs : List α}
    (nodup : xs.Nodup) (mem : ∀ x, x ∈ xs ↔ p x) :
    HasCount {x : α // p x} xs.length := by
  let hp := fun x hx => (mem x).mp hx
  let listed := xs.attachWith p hp
  have values : (listed.map Subtype.val).Nodup := by
    change ((xs.attachWith p hp).map Subtype.val).Nodup
    rwa [List.attachWith_map_subtype_val]
  refine ⟨listed, (List.pairwise_map.mp values).imp (fun ne eq => ne (congrArg Subtype.val eq)),
    ?_, List.length_attachWith⟩
  intro x
  exact (List.mem_attachWith hp x).mpr ((mem x.val).mpr x.property)

theorem slice_list_nodup (C : Cone) (t : Nat) : (C.sliceList t).Nodup :=
  (KTT.Triangle.nodup_enumerate _).filter _

theorem cell_list_nodup (C : Cone) (F : Facets) (t : Nat) : (C.cellList F t).Nodup :=
  (slice_list_nodup C t).filter _

theorem box_list_nodup (C : Cone) (F : Facets) (h : Nat) : (C.boxList F h).Nodup :=
  (cell_list_nodup C F h).filter _

theorem cell_count (C : Cone) (F : Facets) (t : Nat) :
    HasCount (Cell C F t) (C.cellList F t).length :=
  count_of_list (cell_list_nodup C F t) (fun _ => mem_cellList)

theorem box_count (C : Cone) (F : Facets) (h : Nat) : HasCount (Box C F h) (C.boxCount F h) :=
  count_of_list (box_list_nodup C F h) (fun _ => mem_boxList)

def translate (m : Nat) (r a : Weights) : Weights :=
  (m * a.1 + r.1, m * a.2.1 + r.2.1, m * a.2.2 + r.2.2)

def residue (m : Nat) (F : Facets) (u : Weights) : Weights :=
  ((u.1 - offset F.1) % m + offset F.1,
    (u.2.1 - offset F.2.1) % m + offset F.2.1,
    (u.2.2 - offset F.2.2) % m + offset F.2.2)

def quotient (m : Nat) (F : Facets) (u : Weights) : Weights :=
  ((u.1 - offset F.1) / m, (u.2.1 - offset F.2.1) / m, (u.2.2 - offset F.2.2) / m)

theorem translate_residue_quotient {m : Nat} {F : Facets} {u : Weights} (hu : lower F u) :
    translate m (residue m F u) (quotient m F u) = u := by
  simp [translate, residue, quotient, ← Nat.add_assoc, Nat.div_add_mod,
    Nat.sub_add_cancel hu.1, Nat.sub_add_cancel hu.2.1, Nat.sub_add_cancel hu.2.2]

private theorem offset_lt {m u : Nat} {b : Bool} (h : u < m + offset b) (lo : offset b ≤ u) :
    u - offset b < m := by omega

theorem residue_translate {m : Nat} {F : Facets} {r : Weights}
    (lo : lower F r) (hi : upper m F r) (a : Weights) :
    residue m F (translate m r a) = r := by
  simp [residue, translate, Nat.add_sub_assoc lo.1, Nat.add_sub_assoc lo.2.1,
    Nat.add_sub_assoc lo.2.2, Nat.mod_eq_of_lt (offset_lt hi.1 lo.1),
    Nat.mod_eq_of_lt (offset_lt hi.2.1 lo.2.1), Nat.mod_eq_of_lt (offset_lt hi.2.2 lo.2.2),
    Nat.sub_add_cancel lo.1, Nat.sub_add_cancel lo.2.1, Nat.sub_add_cancel lo.2.2]

theorem quotient_translate {m : Nat} {F : Facets} {r : Weights}
    (lo : lower F r) (hi : upper m F r) (a : Weights) :
    quotient m F (translate m r a) = a := by
  have hm : 0 < m := by have := offset_lt hi.1 lo.1; omega
  simp [quotient, translate, Nat.add_sub_assoc lo.1, Nat.add_sub_assoc lo.2.1,
    Nat.add_sub_assoc lo.2.2, Nat.mul_add_div hm, Nat.div_eq_of_lt (offset_lt hi.1 lo.1),
    Nat.div_eq_of_lt (offset_lt hi.2.1 lo.2.1), Nat.div_eq_of_lt (offset_lt hi.2.2 lo.2.2)]

theorem total_translate (m : Nat) (r a : Weights) :
    total (translate m r a) = m * total a + total r := by
  simp [total, translate, Nat.mul_add]
  ac_rfl

theorem integral_translate_iff (C : Cone) (r a : Weights) :
    C.integral (translate C.modulus r a) ↔ C.integral r := by
  have dot_eq (row : Row) :
      dot row (translate C.modulus r a) = (C.modulus : Int) * dot row a + dot row r := by
    simp only [dot, translate, Int.natCast_add, Int.natCast_mul, Int.mul_add]
    rw [Int.mul_left_comm row.1, Int.mul_left_comm row.2.1, Int.mul_left_comm row.2.2]
    ac_rfl
  simp only [Cone.integral, dot_eq]
  constructor
  · intro h row mem
    exact (Int.dvd_iff_dvd_of_dvd_sub
      (show (C.modulus : Int) ∣
          (C.modulus : Int) * dot row a + dot row r - dot row r by
        rw [Int.add_sub_cancel]
        exact Int.dvd_mul_right ..)).mp (h row mem)
  · intro h row mem
    exact Int.dvd_add (Int.dvd_mul_right ..) (h row mem)

theorem slice_translate {C : Cone} {h : Nat} {r a : Weights}
    (hr : C.slice h r) : C.slice (h + C.degree * total a) (translate C.modulus r a) := by
  refine ⟨(integral_translate_iff C r a).mpr hr.1, ?_⟩
  rw [total_translate, Nat.mul_add, hr.2, Nat.mul_add, Nat.mul_left_comm C.degree C.modulus,
    Nat.add_comm]

theorem offset_le_one (b : Bool) : offset b ≤ 1 := by cases b <;> decide

theorem upper_bounds {m : Nat} {F : Facets} {r : Weights} (hi : upper m F r) :
    r.1 ≤ m ∧ r.2.1 ≤ m ∧ r.2.2 ≤ m := by
  have h₁ := hi.1
  have h₂ := hi.2.1
  have h₃ := hi.2.2
  have le₁ := offset_le_one F.1
  have le₂ := offset_le_one F.2.1
  have le₃ := offset_le_one F.2.2
  exact ⟨by omega, by omega, by omega⟩

theorem residue_bounds {m : Nat} (hm : 0 < m) (F : Facets) (u : Weights) :
    lower F (residue m F u) ∧ upper m F (residue m F u) := by
  have h₁ := Nat.mod_lt (u.1 - offset F.1) hm
  have h₂ := Nat.mod_lt (u.2.1 - offset F.2.1) hm
  have h₃ := Nat.mod_lt (u.2.2 - offset F.2.2) hm
  exact ⟨⟨by simp [residue, Nat.le_add_left], by simp [residue, Nat.le_add_left],
      by simp [residue, Nat.le_add_left]⟩,
    ⟨by simpa [residue] using h₁, by simpa [residue] using h₂, by simpa [residue] using h₃⟩⟩

theorem box_height_lt {C : Cone} {F : Facets} {h : Nat} {r : Weights}
    (closed : HasClosed F) (hr : C.slice h r) (hi : upper C.modulus F r) :
    h < 3 * C.degree := by
  apply (Nat.mul_lt_mul_left C.modulus_pos).mp
  rw [← hr.2, Nat.mul_comm 3 C.degree, ← Nat.mul_assoc, Nat.mul_comm C.modulus C.degree,
    Nat.mul_assoc]
  apply (Nat.mul_lt_mul_left C.degree_pos).mpr
  obtain ⟨hb₁, hb₂, hb₃⟩ := upper_bounds hi
  change r.1 + r.2.1 + r.2.2 < C.modulus * 3
  obtain flag | flag | flag := closed
  · have hb := hi.1
    simp [flag, offset] at hb
    omega
  · have hb := hi.2.1
    simp [flag, offset] at hb
    omega
  · have hb := hi.2.2
    simp [flag, offset] at hb
    omega

theorem lower_translate {m : Nat} {F : Facets} {r a : Weights} (lo : lower F r) :
    lower F (translate m r a) :=
  ⟨Nat.le_trans lo.1 (Nat.le_add_left ..), Nat.le_trans lo.2.1 (Nat.le_add_left ..),
    Nat.le_trans lo.2.2 (Nat.le_add_left ..)⟩

/-- Euclidean division in each barycentric coordinate gives a fundamental
    box residue and a nonnegative integral translation along the rays. -/
theorem cell_decomposition {C : Cone} {F : Facets} {t : Nat} {u : Weights}
    (hu : C.slice t u) (lo : lower F u) :
    ∃ (h : Nat) (r a : Weights), C.slice h r ∧ lower F r ∧ upper C.modulus F r ∧
      t = h + C.degree * total a ∧ u = translate C.modulus r a := by
  let r := residue C.modulus F u
  let a := quotient C.modulus F u
  have eq : translate C.modulus r a = u := translate_residue_quotient lo
  obtain ⟨loR, hiR⟩ := residue_bounds C.modulus_pos F u
  have gr := hu.2
  rw [← eq, total_translate, Nat.mul_add, Nat.mul_left_comm C.degree C.modulus] at gr
  have le : C.degree * total a ≤ t :=
    (Nat.le_of_mul_le_mul_left (show C.modulus * (C.degree * total a) ≤ C.modulus * t by omega)
      C.modulus_pos)
  let h := t - C.degree * total a
  have height : C.degree * total r = C.modulus * h := by
    dsimp [h]
    rw [Nat.mul_sub_left_distrib]
    omega
  refine ⟨h, r, a, ⟨?_, height⟩, loR, hiR, ?_, eq.symm⟩
  · exact (integral_translate_iff C r a).mp (eq ▸ hu.1)
  · dsimp [h]
    omega

theorem translate_injective {m : Nat} {F : Facets} {r s a b : Weights}
    (lr : lower F r) (hr : upper m F r) (ls : lower F s) (hs : upper m F s)
    (eq : translate m r a = translate m s b) :
    r = s ∧ a = b := by
  constructor
  · simpa only [residue_translate lr hr, residue_translate ls hs] using congrArg (residue m F) eq
  · simpa only [quotient_translate lr hr, quotient_translate ls hs] using congrArg (quotient m F) eq

def reflect (m : Nat) (u : Weights) : Weights := (m - u.1, m - u.2.1, m - u.2.2)

theorem reflect_involutive {m : Nat} {u : Weights}
    (h₁ : u.1 ≤ m) (h₂ : u.2.1 ≤ m) (h₃ : u.2.2 ≤ m) :
    reflect m (reflect m u) = u := by
  simp [reflect, Nat.sub_sub_self h₁, Nat.sub_sub_self h₂, Nat.sub_sub_self h₃]

private theorem reflect_interval {m u : Nat} (b : Bool)
    (lo : offset b ≤ u) (hi : u < m + offset b) :
    offset (!b) ≤ m - u ∧ m - u < m + offset (!b) := by
  cases b <;> simp [offset] at lo hi ⊢ <;> omega

theorem reflect_box_bounds {m : Nat} {F : Facets} {u : Weights}
    (lo : lower F u) (hi : upper m F u) :
    lower (opposite F) (reflect m u) ∧ upper m (opposite F) (reflect m u) := by
  obtain ⟨l₁, h₁⟩ := reflect_interval F.1 lo.1 hi.1
  obtain ⟨l₂, h₂⟩ := reflect_interval F.2.1 lo.2.1 hi.2.1
  obtain ⟨l₃, h₃⟩ := reflect_interval F.2.2 lo.2.2 hi.2.2
  exact ⟨⟨l₁, l₂, l₃⟩, h₁, h₂, h₃⟩

theorem reflect_slice {C : Cone} {t t' : Nat} {u : Weights}
    (ht : t + t' = 3 * C.degree) (hu : C.slice t u)
    (h₁ : u.1 ≤ C.modulus) (h₂ : u.2.1 ≤ C.modulus) (h₃ : u.2.2 ≤ C.modulus) :
    C.slice t' (reflect C.modulus u) := by
  constructor
  · intro row mem
    have eq : dot row (reflect C.modulus u) =
        (C.modulus : Int) * (row.1 + row.2.1 + row.2.2) - dot row u := by
      simp only [dot, reflect, Int.ofNat_sub h₁, Int.ofNat_sub h₂, Int.ofNat_sub h₃,
        Int.mul_sub, Int.mul_add]
      rw [Int.mul_comm row.1, Int.mul_comm row.2.1, Int.mul_comm row.2.2]
      omega
    rw [eq]
    exact Int.dvd_sub (Int.dvd_mul_right ..) (hu.1 row mem)
  · have total_eq : total u + total (reflect C.modulus u) = C.modulus * 3 := by
      simp only [total, reflect]
      omega
    have grade_eq :
        C.degree * (total u + total (reflect C.modulus u)) = C.modulus * (t + t') := by
      rw [total_eq, ht, ← Nat.mul_assoc, Nat.mul_comm C.degree C.modulus, Nat.mul_assoc,
        Nat.mul_comm C.degree 3]
    rw [Nat.mul_add, hu.2, Nat.mul_add] at grade_eq
    omega

private theorem opposite_opposite (F : Facets) : opposite (opposite F) = F := by
  simp [opposite]

private theorem small_opposite_at_one {C : Cone} {F : Facets} {u : Weights}
    (closed : HasClosed F) (hu : C.slice 1 u) (lo : lower (opposite F) u) :
    upper C.modulus (opposite F) u := by
  have total_le : total u ≤ C.modulus := by
    have h := Nat.mul_le_mul_right (total u) (show 1 ≤ C.degree from C.degree_pos)
    simpa [hu.2] using h
  have bounded (b : Bool) (x : Nat) (hx : x ≤ C.modulus)
      (strict : b = true → x < C.modulus) : x < C.modulus + offset (!b) := by
    cases b
    · simpa [offset] using (show x < C.modulus + 1 by omega)
    · simpa [offset] using strict rfl
  have x₁ := lo.1
  have x₂ := lo.2.1
  have x₃ := lo.2.2
  simp only [total] at total_le
  refine ⟨bounded F.1 u.1 (by omega) ?_, bounded F.2.1 u.2.1 (by omega) ?_,
    bounded F.2.2 u.2.2 (by omega) ?_⟩
  · intro f
    obtain g | g | g := closed
    · simp [f] at g
    · simp [opposite, g, offset] at x₂
      omega
    · simp [opposite, g, offset] at x₃
      omega
  · intro f
    obtain g | g | g := closed
    · simp [opposite, g, offset] at x₁
      omega
    · simp [f] at g
    · simp [opposite, g, offset] at x₃
      omega
  · intro f
    obtain g | g | g := closed
    · simp [opposite, g, offset] at x₁
      omega
    · simp [opposite, g, offset] at x₂
      omega
    · simp [f] at g

/-- In height one the complementary cell fits inside its box. Reflection
    therefore counts it using a single residue height of the original cell. -/
theorem complementary_count_at_one (C : Cone) (F : Facets) (closed : HasClosed F) :
    HasCount (Cell C (opposite F) 1) (C.boxCount F (3 * C.degree - 1)) := by
  have degree := C.degree_pos
  have grade : 3 * C.degree - 1 + 1 = 3 * C.degree := by omega
  let forward (u : Box C F (3 * C.degree - 1)) : Cell C (opposite F) 1 :=
    ⟨reflect C.modulus u.val, by
      obtain ⟨h₁, h₂, h₃⟩ := upper_bounds u.property.2.2
      exact ⟨reflect_slice grade u.property.1 h₁ h₂ h₃,
        (reflect_box_bounds u.property.2.1 u.property.2.2).1⟩⟩
  apply count_of_bijection forward ?_ ?_ (box_count C F _)
  · intro u v eq
    obtain ⟨u₁, u₂, u₃⟩ := upper_bounds u.property.2.2
    obtain ⟨v₁, v₂, v₃⟩ := upper_bounds v.property.2.2
    apply Subtype.ext
    have reflected := congrArg (fun w : Cell C (opposite F) 1 => reflect C.modulus w.val) eq
    simpa only [forward, reflect_involutive u₁ u₂ u₃, reflect_involutive v₁ v₂ v₃] using reflected
  · intro u
    have hi := small_opposite_at_one closed u.property.1 u.property.2
    obtain ⟨h₁, h₂, h₃⟩ := upper_bounds hi
    have bounds := reflect_box_bounds u.property.2 hi
    rw [opposite_opposite] at bounds
    refine ⟨⟨reflect C.modulus u.val, reflect_slice (by omega) u.property.1 h₁ h₂ h₃,
      bounds.1, bounds.2⟩, Subtype.ext ?_⟩
    exact reflect_involutive h₁ h₂ h₃

end EhrhartCells

#print axioms EhrhartCells.cell_count
#print axioms EhrhartCells.box_count
#print axioms EhrhartCells.cell_decomposition
#print axioms EhrhartCells.box_height_lt
#print axioms EhrhartCells.translate_injective
#print axioms EhrhartCells.reflect_slice
#print axioms EhrhartCells.complementary_count_at_one

