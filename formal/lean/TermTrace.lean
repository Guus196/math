import TermJet

/-!
# Terminal case, part 6: no independent transversal, from the trace identity of the transposes

Effective §1.1: the trace identities give `Σ_i det(I + B D_i^*) = m` for every linear map `B`.
"Hence it is impossible to select independent vectors, one in each `U_i = im D_i^*`": if
`x_i = D_i^* y_i` are independent, choose `B` with `B x_i = -y_i`; then `(I + B D_i^*) y_i = 0`
with `y_i ≠ 0` for every `i`, so every determinant vanishes, while `m ≠ 0`.

This module proves the linear algebra of that step for an arbitrary field: linear maps between
two spaces (`LinHom`), the existence of a linear map with prescribed values on an independent
list (extend to a basis, take coordinates, which are unique by independence), and
`no_transversal_of_trace`: if for every linear `B` some `I + B D_i^*` is injective (the
determinant-free content of `Σ_i det(I + B D_i^*) = m ≠ 0`), there is no independent
transversal. `AlbaneseTraceModel` replaces the field `no_transversal` of `AlbaneseModel` by this
trace condition, and `TerminalJetTrace` uses it.
-/

namespace TermLin

section Hom

variable {K : Type} [LField K] {V : Type} [LVec K V] {W : Type} [LVec K W]

/-- A linear map `V → W`. -/
structure LinHom (K : Type) (V W : Type) [LField K] [LVec K V] [LVec K W] where
  toFun : V → W
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul : ∀ (a : K) (x : V), toFun (a • x) = a • toFun x

theorem LinHom.map_zero (f : LinHom K V W) : f.toFun 0 = 0 := by
  have h := f.map_smul 0 0
  rwa [v_zero_smul, v_zero_smul] at h

/-- `Σ_{j<n} c j • f j`. -/
def wsum (c : Nat → K) (f : Nat → W) : Nat → W
  | 0 => 0
  | n + 1 => wsum c f n + c n • f n

theorem wsum_congr (c d : Nat → K) (f : Nat → W) :
    ∀ n, (∀ j, j < n → c j = d j) → wsum c f n = wsum d f n
  | 0, _ => rfl
  | n + 1, h => by
    show wsum c f n + c n • f n = wsum d f n + d n • f n
    rw [wsum_congr c d f n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem wsum_add (c d : Nat → K) (f : Nat → W) :
    ∀ n, wsum (fun j => c j + d j) f n = wsum c f n + wsum d f n
  | 0 => by show (0 : W) = 0 + 0; rw [LVec.zero_add (K := K)]
  | n + 1 => by
    show wsum (fun j => c j + d j) f n + (c n + d n) • f n =
      (wsum c f n + c n • f n) + (wsum d f n + d n • f n)
    rw [wsum_add c d f n, LVec.add_smul, v_add_add_add_comm (K := K)]

theorem wsum_smul (a : K) (c : Nat → K) (f : Nat → W) :
    ∀ n, wsum (fun j => a * c j) f n = a • wsum c f n
  | 0 => by show (0 : W) = a • (0 : W); rw [v_smul_zero]
  | n + 1 => by
    show wsum (fun j => a * c j) f n + (a * c n) • f n = a • (wsum c f n + c n • f n)
    rw [wsum_smul a c f n, LVec.smul_add, LVec.mul_smul]

theorem wsum_eq_zero (c : Nat → K) (f : Nat → W) :
    ∀ n, (∀ i, i < n → c i = 0) → wsum c f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    show wsum c f n + c n • f n = 0
    rw [wsum_eq_zero c f n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n),
      v_zero_smul, LVec.zero_add (K := K)]

theorem wsum_indicator (f : Nat → W) (j : Nat) :
    ∀ n, j < n → wsum (fun i => if i = j then (LField.one : K) else 0) f n = f j
  | 0, h => absurd h (Nat.not_lt_zero j)
  | n + 1, h => by
    show wsum (fun i => if i = j then (LField.one : K) else 0) f n +
      (if n = j then (LField.one : K) else 0) • f n = f j
    by_cases hn : n = j
    · have hz : wsum (fun i => if i = j then (LField.one : K) else 0) f n = 0 :=
        wsum_eq_zero _ f n (fun i hi => by
          show (if i = j then (LField.one : K) else 0) = 0
          rw [if_neg (show ¬ (i = j) by omega)])
      rw [hz, if_pos hn, LVec.one_smul, LVec.zero_add (K := K), hn]
    · have hjn : j < n := by omega
      rw [if_neg hn, v_zero_smul, v_add_zero (K := K), wsum_indicator f j n hjn]

end Hom

section Coord

variable {K : Type} [LField K] {V : Type} [LVec K V] {W : Type} [LVec K W]

/-- The indicator coefficients of index `j` pick the `j`-th member. -/
theorem lcf_indicator : ∀ (l : List V) (j : Nat), j < l.length →
    lcf (fun i => if i = j then (LField.one : K) else 0) l = nth K l j
  | [], j, h => absurd h (Nat.not_lt_zero j)
  | v :: l, 0, _ => by
    show (if (0 : Nat) = 0 then (LField.one : K) else 0) • v +
      lcf (fun i => if i + 1 = 0 then (LField.one : K) else 0) l = v
    have hz : lcf (fun i => if i + 1 = 0 then (LField.one : K) else 0) l = 0 :=
      lcf_eq_zero (fun i _ => if_neg (Nat.succ_ne_zero i))
    rw [if_pos (Eq.refl (0 : Nat)), LVec.one_smul, hz, v_add_zero (K := K)]
  | v :: l, j + 1, h => by
    show (if (0 : Nat) = j + 1 then (LField.one : K) else 0) • v +
      lcf (fun i => if i + 1 = j + 1 then (LField.one : K) else 0) l = nth K l j
    have hj : j < l.length := by rw [List.length_cons] at h; omega
    have hc : lcf (fun i => if i + 1 = j + 1 then (LField.one : K) else 0) l =
        lcf (fun i => if i = j then (LField.one : K) else 0) l :=
      lcf_congr l _ _ (fun i _ => by
        show (if i + 1 = j + 1 then (LField.one : K) else 0) =
          (if i = j then (LField.one : K) else 0)
        by_cases hij : i = j
        · rw [if_pos (show i + 1 = j + 1 by omega), if_pos hij]
        · rw [if_neg (show ¬ (i + 1 = j + 1) by omega), if_neg hij])
    rw [if_neg (show ¬ ((0 : Nat) = j + 1) by omega), v_zero_smul, LVec.zero_add (K := K), hc,
      lcf_indicator l j hj]

/-- Members of an independent list are nonzero. -/
theorem indep_nth_ne_zero {l : List V} (hl : Indep K l) {j : Nat} (hj : j < l.length) :
    nth K l j ≠ 0 := by
  intro h0
  have h := hl (fun i => if i = j then (LField.one : K) else 0)
    (by rw [lcf_indicator l j hj]; exact h0) j hj
  have h1 : (if j = j then (LField.one : K) else 0) = 0 := h
  rw [if_pos (Eq.refl j)] at h1
  exact LField.zero_ne_one h1.symm

theorem nth_append_add : ∀ (G l : List V) (i : Nat), nth K (G ++ l) (G.length + i) = nth K l i
  | [], l, i => by
    show nth K l (0 + i) = nth K l i
    rw [Nat.zero_add]
  | v :: G, l, i => by
    show nth K (v :: (G ++ l)) (G.length + 1 + i) = nth K l i
    rw [Nat.add_right_comm]
    exact nth_append_add G l i

/-- Coordinates in an independent list are unique. -/
theorem coord_unique {l : List V} (hl : Indep K l) {c d : Nat → K} (h : lcf c l = lcf d l) :
    ∀ i, i < l.length → c i = d i := by
  have h0 : lcf (fun i => c i + (-(LField.one : K)) * d i) l = 0 := by
    rw [lcf_add, lcf_smul, h, v_neg_smul, LVec.one_smul, v_add_neg (K := K)]
  intro i hi
  have e : c i + (-(LField.one : K)) * d i = 0 := hl _ h0 i hi
  rw [f_neg_mul, LField.one_mul] at e
  have e2 : d i + -(d i) = 0 := f_add_neg (d i)
  rw [← e2, LField.add_comm (c i), LField.add_comm (d i)] at e
  exact f_add_left_cancel e

/-- Coordinates in a spanning list (a choice). -/
noncomputable def coords (l : List V) (hs : ∀ x : V, InSpan K l x) (x : V) : Nat → K :=
  Classical.choose (hs x)

theorem coords_spec (l : List V) (hs : ∀ x : V, InSpan K l x) (x : V) :
    lcf (coords l hs x) l = x :=
  Classical.choose_spec (hs x)

/-- The linear map sending the `j`-th member of a basis `l` to `f j`. -/
noncomputable def homOfBasis (l : List V) (hi : Indep K l) (hs : ∀ x : V, InSpan K l x)
    (f : Nat → W) : LinHom K V W where
  toFun x := wsum (coords l hs x) f l.length
  map_add x y := by
    show wsum (coords l hs (x + y)) f l.length =
      wsum (coords l hs x) f l.length + wsum (coords l hs y) f l.length
    have h : lcf (coords l hs (x + y)) l =
        lcf (fun i => coords l hs x i + coords l hs y i) l := by
      rw [coords_spec, lcf_add, coords_spec, coords_spec]
    rw [wsum_congr _ _ f l.length (coord_unique hi h), wsum_add]
  map_smul a x := by
    show wsum (coords l hs (a • x)) f l.length = a • wsum (coords l hs x) f l.length
    have h : lcf (coords l hs (a • x)) l = lcf (fun i => a * coords l hs x i) l := by
      rw [coords_spec, lcf_smul, coords_spec]
    rw [wsum_congr _ _ f l.length (coord_unique hi h), wsum_smul]

theorem homOfBasis_nth (l : List V) (hi : Indep K l) (hs : ∀ x : V, InSpan K l x)
    (f : Nat → W) (j : Nat) (hj : j < l.length) :
    (homOfBasis l hi hs f).toFun (nth K l j) = f j := by
  show wsum (coords l hs (nth K l j)) f l.length = f j
  have h : lcf (coords l hs (nth K l j)) l =
      lcf (fun i => if i = j then (LField.one : K) else 0) l := by
    rw [coords_spec, lcf_indicator l j hj]
  rw [wsum_congr _ _ f l.length (coord_unique hi h), wsum_indicator f j l.length hj]

/-- **A linear map with prescribed values on an independent list** (extend it to a basis). -/
theorem exists_hom [FinDim K V] {l : List V} (hl : Indep K l) (t : Nat → W) :
    ∃ B : LinHom K V W, ∀ i, i < l.length → B.toFun (nth K l i) = t i := by
  obtain ⟨G, _, hi, _, hs⟩ := extend (Sub.top : Sub K V) hl (fun _ _ => trivial)
  have hs' : ∀ x : V, InSpan K (G ++ l) x := fun x => hs x trivial
  refine ⟨homOfBasis (G ++ l) hi hs' (fun j => if j < G.length then 0 else t (j - G.length)), ?_⟩
  intro i hil
  have hlen : G.length + i < (G ++ l).length := by rw [List.length_append]; omega
  rw [← nth_append_add G l i, homOfBasis_nth (G ++ l) hi hs' _ (G.length + i) hlen]
  show (if G.length + i < G.length then (0 : W) else t (G.length + i - G.length)) = t i
  rw [if_neg (show ¬ (G.length + i < G.length) by omega), Nat.add_sub_cancel_left]

/-- **No independent transversal, from the trace identity** (effective §1.1, transposes).
    Let `D i : W → V` be the transposes `D_i^*` and `U i ⊆ im (D i)`. If for every linear
    `B : V → W` some `I + B ∘ D i` (`i < m`) is injective, as `Σ_i det(I + B D_i^*) = m ≠ 0`
    gives, then no independent vectors can be selected, one in each `U i`. -/
theorem no_transversal_of_trace [FinDim K V] (U : Nat → Sub K V) (D : Nat → LinHom K W V)
    (m : Nat) (hU : ∀ i, i < m → ∀ x, (U i).mem x → ∃ y, x = (D i).toFun y)
    (htrace : ∀ B : LinHom K V W, ∃ i, i < m ∧ ∀ y, y + B.toFun ((D i).toFun y) = 0 → y = 0) :
    ¬ Transversal U m := by
  intro hT
  obtain ⟨l, hlen, hl, hmem⟩ := hT
  have hpre : ∀ i, ∃ y : W, i < m → nth K l i = (D i).toFun y := by
    intro i
    by_cases hi : i < m
    · obtain ⟨y, hy⟩ := hU i hi _ (hmem i hi)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hi⟩
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice hpre
  obtain ⟨B, hB⟩ := exists_hom hl (fun i => -(y i))
  obtain ⟨i, him, hinj⟩ := htrace B
  have hil : i < l.length := by rw [hlen]; exact him
  have h0 : y i + B.toFun ((D i).toFun (y i)) = 0 := by
    rw [← hy i him, hB i hil]
    exact v_add_neg (K := K) (y i)
  have hy0 : y i = 0 := hinj (y i) h0
  apply indep_nth_ne_zero hl hil
  rw [hy i him, hy0]
  exact LinHom.map_zero (D i)

end Coord

/-- **The cotangent data of effective §1.1 with the trace identity**: as `AlbaneseModel`, but
    with the transposes `D_i^* : W → V` of the Albanese differentials, `U_i ⊆ im D_i^*`, and the
    trace condition (for every `B`, some `I + B D_i^*` is injective) in place of
    `no_transversal`, which is derived. -/
structure AlbaneseTraceModel (m r : Nat) where
  /-- the field `N` -/
  K : Type
  /-- a finite-dimensional space of one-forms containing every `B_i` -/
  V : Type
  /-- the cotangent space of the Albanese translation space -/
  W : Type
  [instField : LField K]
  [instVec : LVec K V]
  [instFin : FinDim K V]
  [instVecW : LVec K W]
  /-- `U i`: the span of the pulled-back global one-forms on sheet `i` -/
  U : Nat → Sub K V
  /-- `dim U_i = r` -/
  dim_U : ∀ i, i < m → dim (U i) = r
  /-- `B i`: the span of all base differentials via sheet `i` -/
  B : Nat → Sub K V
  U_le_B : ∀ i, i < m → ∀ x, (U i).mem x → (B i).mem x
  /-- the pulled-back global one-forms `p^*ω` of sheet `0` -/
  glob : V → Prop
  glob_mem : ∀ x, glob x → (U 0).mem x
  glob_span : ∀ x, (U 0).mem x → ∃ l : List V, (∀ y, y ∈ l → glob y) ∧ InSpan K l x
  /-- (2), for global forms -/
  fold : ∀ x, glob x → (∀ i, 1 ≤ i → i < m → (B i).mem x) → x = 0
  /-- the transposes `D_i^*` of the Albanese differentials -/
  D : Nat → LinHom K W V
  U_le_range : ∀ i, i < m → ∀ x, (U i).mem x → ∃ y, x = (D i).toFun y
  /-- `Σ_i det(I + B D_i^*) = m ≠ 0` for every `B`: some `I + B D_i^*` is injective -/
  trace : ∀ Bm : LinHom K V W, ∃ i, i < m ∧ ∀ y, y + Bm.toFun ((D i).toFun y) = 0 → y = 0

attribute [instance] AlbaneseTraceModel.instField AlbaneseTraceModel.instVec
  AlbaneseTraceModel.instFin AlbaneseTraceModel.instVecW

/-- The Albanese model of a trace model (`no_transversal` derived). -/
def AlbaneseTraceModel.toAlbaneseModel {m r : Nat} (M : AlbaneseTraceModel m r) :
    AlbaneseModel m r where
  K := M.K
  V := M.V
  U := M.U
  dim_U := M.dim_U
  B := M.B
  U_le_B := M.U_le_B
  glob := M.glob
  glob_mem := M.glob_mem
  glob_span := M.glob_span
  fold := M.fold
  no_transversal := no_transversal_of_trace M.U M.D m M.U_le_range M.trace

/-- **Structural terminal data with the trace identity**: a trace model and a jet model with
    the same Albanese image dimension `r`. -/
def TerminalJetTrace (m g : Nat) : Prop :=
  ∃ r, Nonempty (AlbaneseTraceModel m r) ∧ Nonempty (JetModel m r g)

theorem terminalJet_of_trace {m g : Nat} (h : TerminalJetTrace m g) : TerminalJet m g := by
  obtain ⟨r, ⟨MA⟩, hJ⟩ := h
  exact ⟨r, ⟨MA.toAlbaneseModel⟩, hJ⟩

/-- **`EffLean.JetData` from the structural terminal data with the trace identity.** -/
theorem jetData_of_terminal_trace {m g : Nat} (h : TerminalJetTrace m g) :
    EffLean.JetData m g :=
  jetData_of_terminal (terminalJet_of_trace h)

end TermLin
