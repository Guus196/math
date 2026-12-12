import InteriorGeneric

/-!
Comparison of simplex dimensions over the actual hive cone. Apply the
cleared inverse coordinate forms of the first simplex to the generating
columns of the second, then use triangular exchange.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (Tri InSpan inSpan_add inSpan_mem inSpan_congr inSpan_zero inSpan_smul)

variable {n k d j e : Nat} {h : Height}

theorem distinct_indices (r : Nat) : (List.finRange r).Nodup := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨?_, List.pairwise_map.mpr (ih.imp (fun ne eq => ne (Fin.succ_inj.mp eq)))⟩
    intro member
    obtain ⟨i, _, eq⟩ := List.mem_map.mp member
    exact Fin.succ_ne_zero i eq

theorem inSpan_finSum {ι : Type} {r : Nat} {ls : List (ι → Int)}
    (v : Fin r → ι → Int) (mem : ∀ i, InSpan ls (v i)) :
    InSpan ls (fun j => sumFin (fun i => v i j)) := by
  induction r with
  | zero => exact inSpan_zero _
  | succ r ih =>
    refine inSpan_congr (fun i => ?_) (inSpan_add (mem 0)
      (ih (fun i => v i.succ) (fun i => mem i.succ)))
    rw [sumFin_succ]

variable (S : HiveSimplex n h k d)

def column (i : Fin (k + 1)) := S.coordinates d (S.vertex i).val

theorem tri_columns (ls : List (Fin (k + 1))) (distinct : ls.Nodup) :
    Tri (ls.map fun i => (i, column S i)) := by
  induction ls with
  | nil => trivial
  | cons i rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    refine ⟨ih tail, ?_, ?_⟩
    · change (S.form i).value d (S.vertex i).val ≠ 0
      rw [S.inverse_on_vertices, if_pos rfl]
      have := S.modulus_pos
      omega
    · intro r hr
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
      change (S.form u).value d (S.vertex i).val = 0
      rw [S.inverse_on_vertices, if_neg (show i ≠ u from fun eq => fresh (eq ▸ hu))]

theorem rank_columns (ls : List (Fin (k + 1) → Int))
    (span : ∀ i, InSpan ls (column S i)) : k + 1 ≤ ls.length := by
  have bound := GrowthBary.tri_length_le _ ls (tri_columns S _ (distinct_indices _)) (by
    intro q mem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    exact span i)
  simpa only [List.length_map, List.length_finRange] using bound

theorem coordinates_sum (T : HiveSimplex n h j e) (u : Fin (j + 1) → Int) (i : Fin (k + 1)) :
    S.coordinates ((e : Int) * sumFin u) (T.blend u) i =
      sumFin (fun l => u l * S.coordinates e (T.vertex l).val i) := by
  unfold HiveSimplex.coordinates HiveSimplex.blend
  rw [← sumFin_int_mul]
  have commute : (fun l => (e : Int) * u l) = fun l => u l * (e : Int) :=
    funext fun _ => Int.mul_comm _ _
  rw [commute, CoordinateForm.value_sum]
  simp only [CoordinateForm.value_smul]

theorem unscale_span {ι : Type} {ls : List (ι → Int)} {v : ι → Int} {a : Int}
    (nz : a ≠ 0) (span : InSpan ls (fun i => a * v i)) : InSpan ls v := by
  obtain ⟨m, hm, c, hc⟩ := span
  exact ⟨m * a, Int.mul_ne_zero hm nz, c, fun i => by rw [Int.mul_assoc]; exact hc i⟩

theorem dimension_le (T : HiveSimplex n h j e)
    (contained : ∀ i, T.InPlane d (S.vertex i).val) : k ≤ j := by
  let ws := List.ofFn (fun l => S.coordinates e (T.vertex l).val)
  have bound : k + 1 ≤ ws.length := by
    apply rank_columns S
    intro i
    let u := T.coordinates d (S.vertex i).val
    have plane := contained i
    have eq (z : Fin (k + 1)) :
        (T.modulus : Int) * column S i z =
          sumFin (fun l => u l * S.coordinates e (T.vertex l).val z) := by
      unfold column
      rw [← S.coordinates_smul, plane.1, funext plane.2]
      exact coordinates_sum S T _ _
    apply unscale_span (a := (T.modulus : Int)) (by have := T.modulus_pos; omega)
    refine inSpan_congr (fun z => (eq z).symm)
      (inSpan_finSum (fun l z => u l * S.coordinates e (T.vertex l).val z) (fun l =>
        inSpan_smul _ (inSpan_mem (List.mem_ofFn.mpr ⟨l, rfl⟩))))
  simp only [ws, List.length_ofFn] at bound
  omega

theorem wide_dimension (T : HiveSimplex n h j e) (bigS : Wide S) (bigT : Wide T) : k = j :=
  Nat.le_antisymm (dimension_le S T (fun i => bigT _ (S.vertex i)))
    (dimension_le T S (fun i => bigS _ (T.vertex i)))

theorem linear_coordinates (ws : List Height) (c : Nat → Int) (i : Fin (k + 1)) :
    S.coordinates 0 (GrowthBary.comb ws c) i =
      GrowthBary.comb (ws.map (S.coordinates 0)) c i := by
  induction ws generalizing c with
  | nil => exact S.coordinates_zero i
  | cons w ws ih =>
    have eq : GrowthBary.comb (w :: ws) c = fun p =>
        c 0 * w p + GrowthBary.comb ws (fun j => c (j + 1)) p := rfl
    have lin := S.coordinates_add (c 0 * 0) 0 (fun p => c 0 * w p)
      (GrowthBary.comb ws (fun j => c (j + 1))) i
    rw [S.coordinates_smul, Int.mul_zero, Int.add_zero, ih] at lin
    rw [eq]
    exact lin

theorem coordinates_span {ws : List Height} {v : Height} (span : InSpan ws v) :
    InSpan (ws.map (S.coordinates 0)) (S.coordinates 0 v) := by
  obtain ⟨m, hm, c, hc⟩ := span
  refine ⟨m, hm, c, fun i => ?_⟩
  have lin := S.coordinates_smul m 0 v i
  rw [Int.mul_zero, funext hc, linear_coordinates] at lin
  exact lin.symm

include S in
theorem dimension_of_span (ws : List Height) (x : Height)
    (span : ∀ (t : Nat) (y : Fiber n h t), InSpan ws (fun p => y.val p - (t : Int) * x p)) :
    k ≤ ws.length := by
  let ls := S.coordinates 1 x :: ws.map (S.coordinates 0)
  have bound : k + 1 ≤ ls.length := by
    apply rank_columns S
    intro i
    let v := fun p => (S.vertex i).val p - (d : Int) * x p
    have member : InSpan ls (S.coordinates 0 v) := GrowthBary.inSpan_mono
      (fun _ m => inSpan_mem (List.mem_cons_of_mem _ m)) (coordinates_span S (span d (S.vertex i)))
    have anchor : InSpan ls (S.coordinates 1 x) := inSpan_mem List.mem_cons_self
    refine inSpan_congr (fun p => ?_) (inSpan_add (inSpan_smul (d : Int) anchor) member)
    have lin := S.coordinates_add ((d : Int) * 1) 0 (fun z => (d : Int) * x z) v p
    rw [S.coordinates_smul, Int.mul_one, Int.add_zero,
      show (fun z => (d : Int) * x z + v z) = (S.vertex i).val by
        funext z; dsimp [v]; omega] at lin
    exact lin.symm
  simp only [ls, List.length_cons, List.length_map] at bound
  omega

theorem dimension_of_flat {b : PartitionBoundary n} {t : Nat}
    (S : HiveSimplex n (boundaryHeight b) k d) (fix : GrowthBary.FlatFixing b t) :
    k + 1 ≤ signedStretch b t := by
  obtain ⟨x, base, preserves, secure⟩ := fix
  obtain ⟨points, _, all, len⟩ :=
    (littlewood_richardson_hives (boundaryHeight_rim b)).hiveCount t
  let ws := GrowthBary.gens t base.val (points.map Subtype.val)
  have span := GrowthBary.flat_fixing_span x base preserves secure points all
  have zero : (fun _ : Pt => (0 : Int)) ∈ ws := by
    have eq : (fun p => (GrowthBary.scaleHive t base).val p - (t : Int) * base.val p) =
        fun _ => (0 : Int) := funext fun p => Int.sub_self _
    exact List.mem_map.mpr ⟨(GrowthBary.scaleHive t base).val, List.mem_map.mpr
      ⟨_, all _, rfl⟩, eq⟩
  obtain ⟨ws', len', carry⟩ := GrowthBary.span_length_drop_zero zero (fun _ => rfl)
  have le := dimension_of_span S ws' base.val (fun s y => carry _ (span s y))
  simp only [ws, GrowthBary.gens, List.length_map] at len'
  exact Nat.le_trans (Nat.succ_le_succ le) (Nat.le_of_eq (len'.trans len))

end InteriorLR

#print axioms InteriorLR.wide_dimension
#print axioms InteriorLR.dimension_of_span
#print axioms InteriorLR.dimension_of_flat
