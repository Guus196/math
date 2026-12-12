import InteriorCover

/-!
The degree is the minimum number of sites that distinguish all integral
hives at every scale. The statement here applies to arbitrary lists of
sites, including those chosen by local geometry.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

open GrowthBary (InSpan inSpan_mem inSpan_congr inSpan_mono inSpan_smul inSpan_add)

def Separates (b : PartitionBoundary n) (ps : List Pt) : Prop :=
  ∀ (t : Nat) (Y Z : Fiber n (boundaryHeight b) t),
    (∀ p ∈ ps, Y.val p = Z.val p) → Y = Z

def Displacement (b : PartitionBoundary n) (v : Height) : Prop :=
  ∃ (t : Nat) (X Y : Fiber n (boundaryHeight b) t), ∀ p, v p = X.val p - Y.val p

theorem Displacement.add {v w : Height} (left : Displacement b v) (right : Displacement b w) :
    Displacement b (fun p => v p + w p) := by
  obtain ⟨i, X, Y, eq⟩ := left
  obtain ⟨j, Z, W, eq'⟩ := right
  refine ⟨i+j, GrowthBary.addFiber X Z, GrowthBary.addFiber Y W, fun p => ?_⟩
  change v p + w p = X.val p + Z.val p - (Y.val p + W.val p)
  rw [eq, eq']
  omega

theorem Displacement.mul {v : Height} (h : Displacement b v) (a : Int) :
    Displacement b (fun p => a * v p) := by
  obtain ⟨i, X, Y, eq⟩ := h
  by_cases pos : 0 ≤ a
  · refine ⟨a.toNat * i, dilate a.toNat X, dilate a.toNat Y, fun p => ?_⟩
    dsimp only [dilate]
    rw [eq, Int.mul_sub, show (a.toNat : Int) = a by omega]
  · refine ⟨(-a).toNat * i, dilate (-a).toNat Y, dilate (-a).toNat X, fun p => ?_⟩
    dsimp only [dilate]
    rw [eq, Int.mul_sub, show ((-a).toNat : Int) = -a by omega, Int.neg_mul, Int.neg_mul]
    omega

/-- Eliminate one site at a time, keeping actual differences rather
    than relaxing the integral fibres. -/
theorem span_by_sites (ps : List Pt) (P : Height → Prop)
    (add : ∀ {v w}, P v → P w → P (fun p => v p + w p))
    (mul : ∀ {v}, P v → ∀ a : Int, P (fun p => a * v p))
    (unique : ∀ v, P v → (∀ p ∈ ps, v p = 0) → ∀ p, v p = 0) :
    ∃ vs : List Height, vs.length ≤ ps.length ∧ ∀ v, P v → InSpan vs v := by
  induction ps generalizing P with
  | nil =>
    refine ⟨[], Nat.le_refl _, fun v hv => ?_⟩
    rw [funext (unique v hv (fun p h => absurd h List.not_mem_nil))]
    exact GrowthBary.inSpan_zero _
  | cons p ps ih =>
    let Q (v : Height) := P v ∧ v p = 0
    obtain ⟨vs, len, span⟩ := ih Q (fun h g => ⟨add h.1 g.1, by simp only [h.2, g.2, Int.add_zero]⟩)
      (fun h a => ⟨mul h.1 a, by simp only [h.2, Int.mul_zero]⟩)
      (fun v h zero => unique v h.1 (fun q m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact h.2
        · exact zero _ m))
    by_cases nonzero : ∃ w, P w ∧ w p ≠ 0
    · obtain ⟨w, hw, nz⟩ := nonzero
      refine ⟨w :: vs, Nat.succ_le_succ len, fun v hv => ?_⟩
      have proj : Q (fun q => w p * v q + -(v p) * w q) := by
        refine ⟨add (mul hv (w p)) (mul hw (-(v p))), ?_⟩
        dsimp only
        rw [Int.neg_mul, Int.mul_comm]
        omega
      have first : InSpan (w :: vs) (fun q => w p * v q + -(v p) * w q) :=
        inSpan_mono (fun _ m => inSpan_mem (List.mem_cons_of_mem _ m)) (span _ proj)
      have second : InSpan (w :: vs) (fun q => v p * w q) :=
        inSpan_smul _ (inSpan_mem List.mem_cons_self)
      apply unscale_span (a := w p) nz
      refine inSpan_congr (fun q => ?_) (inSpan_add first second)
      dsimp only
      rw [Int.neg_mul]
      omega
    · exact ⟨vs, Nat.le_succ_of_le len, fun v h => span v
        ⟨h, Classical.byContradiction fun ne => nonzero ⟨v, h, ne⟩⟩⟩

theorem growth_of_sites (pos : 1 ≤ signedStretch b 1)
    {ps : List Pt} (sep : Separates b ps) :
    GrowthDegree (signedStretch b) ps.length := by
  have unique (v : Height) (hv : Displacement b v) (zero : ∀ p ∈ ps, v p = 0) : ∀ p, v p = 0 := by
    obtain ⟨t, X, Y, eq⟩ := hv
    have same := sep t X Y (fun p hp => Int.sub_eq_zero.mp ((eq p).symm.trans (zero p hp)))
    exact fun p => by rw [eq, same, Int.sub_self]
  obtain ⟨vs, len, span⟩ := span_by_sites ps (Displacement b) Displacement.add Displacement.mul unique
  obtain ⟨X⟩ := LeanCycles.base_hive (count_fiber b 1) pos
  apply LeanCycles.growth_mono len
  apply degree_of_span pos vs X.val
  intro t Y
  exact span _ ⟨t, Y, GrowthBary.scaleHive t X, fun _ => rfl⟩

theorem min_sites (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d) :
    (∃ ps, Separates b ps ∧ ps.length = d) ∧ ∀ ps, Separates b ps → d ≤ ps.length := by
  have minimal : ∀ ps, Separates b ps → d ≤ ps.length :=
    fun ps sep => degree.2 _ (growth_of_sites pos sep)
  obtain ⟨ps, len, sep⟩ := fiber_sites pos degree.1
  exact ⟨⟨ps, sep, Nat.le_antisymm len (minimal ps sep)⟩, minimal⟩

/-- There are at most c−1 indispensable sites at scale one. Any single
    site that can change on its own must occur in this list. -/
theorem base_sites (pos : 1 ≤ signedStretch b 1) :
    ∃ ps : List Pt, ps.length ≤ signedStretch b 1 - 1 ∧
      ∀ X Y : Fiber n (boundaryHeight b) 1, (∀ p ∈ ps, X.val p = Y.val p) → X = Y := by
  obtain ⟨X⟩ := LeanCycles.base_hive (count_fiber b 1) pos
  obtain ⟨xs, _, all, len⟩ := count_fiber b 1
  let ws := xs.map fun Y p => Y.val p - X.val p
  have zero : (fun _ : Pt => (0 : Int)) ∈ ws :=
    List.mem_map.mpr ⟨X, all _, funext fun _ => Int.sub_self _⟩
  obtain ⟨vs, size, carry⟩ := GrowthBary.span_length_drop_zero zero (fun _ => rfl)
  obtain ⟨ps, short, unique⟩ := separating_sites vs
  have h (Y : Fiber n (boundaryHeight b) 1) : InSpan vs (fun p => Y.val p - X.val p) :=
    carry _ (inSpan_mem (List.mem_map.mpr ⟨Y, all Y, rfl⟩))
  refine ⟨ps, ?_, fun Y Z agree => ?_⟩
  · simp only [ws, List.length_map] at size
    omega
  · have diff : InSpan vs (fun p => Y.val p - Z.val p) := by
      refine inSpan_congr (fun p => ?_) (GrowthBary.inSpan_sub (h Y) (h Z))
      dsimp only
      omega
    exact Subtype.ext (funext fun p => Int.sub_eq_zero.mp (unique _ diff
      (fun q m => Int.sub_eq_zero.mpr (agree q m)) p))

end InteriorLR

#print axioms InteriorLR.growth_of_sites
#print axioms InteriorLR.min_sites
#print axioms InteriorLR.base_sites
