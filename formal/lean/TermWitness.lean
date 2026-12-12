import TermGeneric

/-!
# Terminal case, part 7: the structural premises are satisfiable with `g > 0`

A concrete instance of `TermLin.TerminalJetTrace 3 1` (hence of `TermLin.TerminalJetIrr 3 1`)
over the field with two elements
(`m = 3` sheets, irregularity `g = 1`, Albanese image dimension `r = 1`):

* Albanese data: `V = K²`, `W = K`, `D_i^* : W → V`, `y ↦ y·v_i` with `v₀ = e₁`, `v₁ = e₂`,
  `v₂ = e₁ + e₂`, so `v₀ + v₁ + v₂ = 0` (the degree-one trace identity in characteristic two),
  `U_i = B_i = K·v_i` three distinct lines, the global forms of sheet `0` the line `U₀`;
* jet data: the algebra `K[t]/(t²)` (length `2 = g + 1`), maximal ideal `(t)`, the family `{t}`,
  every factor of `L_i` equal to `t`.

So the premises of `jetData_of_terminal_trace` are jointly satisfiable with `g = 1 = Q*(3)`,
the extremal value; they are not vacuous. (This checks consistency of the interface only; it is
not a geometric example.)
-/

namespace TermWitness

open TermLin

/-! ## The field with two elements and three small spaces -/

inductive F2 where
  | o
  | l
  deriving DecidableEq

def F2.add : F2 → F2 → F2
  | .o, b => b
  | .l, .o => .l
  | .l, .l => .o

def F2.mul : F2 → F2 → F2
  | .o, _ => .o
  | .l, b => b

instance fieldF2 : LField F2 where
  add := F2.add
  mul := F2.mul
  neg := fun a => a
  zero := F2.o
  one := F2.l
  inv := fun a => a
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  neg_add := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_add := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  inv_mul := by
    intro a h
    cases a
    · exact absurd rfl h
    · rfl
  zero_ne_one := by decide

/-- `K²`. -/
structure P2 where
  x : F2
  y : F2
  deriving DecidableEq

instance vecP2 : LVec F2 P2 where
  add := fun p q => ⟨p.x + q.x, p.y + q.y⟩
  neg := fun p => p
  zero := ⟨F2.o, F2.o⟩
  smul := fun s p => ⟨s * p.x, s * p.y⟩
  add_assoc := by
    intro p q r; rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩; rcases r with ⟨e, f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
  add_comm := by
    intro p q; rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  zero_add := by intro p; rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl
  neg_add := by intro p; rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl
  smul_add := by
    intro s p q; rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
    cases s <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl
  add_smul := by
    intro s t p; rcases p with ⟨a, b⟩
    cases s <;> cases t <;> cases a <;> cases b <;> rfl
  mul_smul := by
    intro s t p; rcases p with ⟨a, b⟩
    cases s <;> cases t <;> cases a <;> cases b <;> rfl
  one_smul := by intro p; rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- `K`, as the one-dimensional space `W`. -/
structure L1 where
  c : F2
  deriving DecidableEq

instance vecL1 : LVec F2 L1 where
  add := fun p q => ⟨p.c + q.c⟩
  neg := fun p => p
  zero := ⟨F2.o⟩
  smul := fun s p => ⟨s * p.c⟩
  add_assoc := by
    intro p q r; rcases p with ⟨a⟩; rcases q with ⟨b⟩; rcases r with ⟨c⟩
    cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro p q; rcases p with ⟨a⟩; rcases q with ⟨b⟩; cases a <;> cases b <;> rfl
  zero_add := by intro p; rcases p with ⟨a⟩; cases a <;> rfl
  neg_add := by intro p; rcases p with ⟨a⟩; cases a <;> rfl
  smul_add := by
    intro s p q; rcases p with ⟨a⟩; rcases q with ⟨b⟩; cases s <;> cases a <;> cases b <;> rfl
  add_smul := by intro s t p; rcases p with ⟨a⟩; cases s <;> cases t <;> cases a <;> rfl
  mul_smul := by intro s t p; rcases p with ⟨a⟩; cases s <;> cases t <;> cases a <;> rfl
  one_smul := by intro p; rcases p with ⟨a⟩; cases a <;> rfl

/-- `K[t]/(t²)`: the pair `(a, b)` is `a + b t`. -/
structure D2 where
  a : F2
  b : F2
  deriving DecidableEq

instance algD2 : LAlg F2 D2 where
  add := fun p q => ⟨p.a + q.a, p.b + q.b⟩
  neg := fun p => p
  zero := ⟨F2.o, F2.o⟩
  smul := fun s p => ⟨s * p.a, s * p.b⟩
  mul := fun p q => ⟨p.a * q.a, p.a * q.b + p.b * q.a⟩
  one := ⟨F2.l, F2.o⟩
  add_assoc := by
    intro p q r; rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩; rcases r with ⟨e, f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
  add_comm := by
    intro p q; rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  zero_add := by intro p; rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl
  neg_add := by intro p; rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl
  smul_add := by
    intro s p q; rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
    cases s <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl
  add_smul := by
    intro s t p; rcases p with ⟨a, b⟩
    cases s <;> cases t <;> cases a <;> cases b <;> rfl
  mul_smul := by
    intro s t p; rcases p with ⟨a, b⟩
    cases s <;> cases t <;> cases a <;> cases b <;> rfl
  one_smul := by intro p; rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl
  mul_assoc := by
    intro p q r; rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩; rcases r with ⟨e, f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
  mul_comm := by
    intro p q; rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  one_mul := by intro p; rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl
  mul_add := by
    intro p q r; rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩; rcases r with ⟨e, f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
  mul_smul_right := by
    intro s p q; rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
    cases s <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

def e1 : P2 := ⟨F2.l, F2.o⟩
def e2 : P2 := ⟨F2.o, F2.l⟩
def e3 : P2 := ⟨F2.l, F2.l⟩
def oneD : D2 := ⟨F2.l, F2.o⟩
def tt : D2 := ⟨F2.o, F2.l⟩

instance finP2 : FinDim F2 P2 where
  gens := [e1, e2]
  spans := fun p => ⟨fun i => if i = 0 then p.x else p.y, by
    rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl⟩

instance finD2 : FinDim F2 D2 where
  gens := [oneD, tt]
  spans := fun p => ⟨fun i => if i = 0 then p.a else p.b, by
    rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl⟩

/-! ## Dimensions -/

theorem dim_line {K V : Type} [LField K] [LVec K V] [FinDim K V] (v : V) (hv : v ≠ 0) :
    dim (Sub.span K [v]) = 1 := by
  have h1 : 1 ≤ dim (Sub.span K [v]) :=
    le_dim ⟨[v], rfl, indep_cons indep_nil (fun h => hv (span_nil h)), fun _ hx => span_mem hx⟩
  have h2 : dim (Sub.span K [v]) ≤ 1 := dim_le_of_span (l := [v]) (fun _ hx => hx)
  omega

theorem indep_D : Indep F2 [oneD, tt] := by
  intro c hc i hi
  have hc' : c 0 • oneD + (c 1 • tt + 0) = (0 : D2) := hc
  have hi' : i < 2 := hi
  cases h0 : c 0 <;> cases h1 : c 1 <;> rw [h0, h1] at hc'
  · match i, hi' with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | n + 2, h => exact absurd h (by omega)
  · exact absurd hc' (by decide)
  · exact absurd hc' (by decide)
  · exact absurd hc' (by decide)

theorem dim_top_D : dim (Sub.top : Sub F2 D2) = 2 := by
  have h1 : 2 ≤ dim (Sub.top : Sub F2 D2) :=
    le_dim ⟨[oneD, tt], rfl, indep_D, fun _ _ => trivial⟩
  have h2 : dim (Sub.top : Sub F2 D2) ≤ 2 :=
    dim_le_of_span (l := [oneD, tt]) (fun x _ => FinDim.spans x)
  omega

theorem princ_tt_iff (x : D2) : (princ F2 tt).mem x ↔ (Sub.span F2 [tt]).mem x := by
  constructor
  · rintro ⟨y, _, rfl⟩
    refine ⟨fun _ => y.a, ?_⟩
    show y.a • tt + 0 = tt * y
    rcases y with ⟨a, b⟩
    cases a <;> cases b <;> rfl
  · rintro ⟨c, rfl⟩
    refine ⟨⟨c 0, F2.o⟩, trivial, ?_⟩
    show c 0 • tt + 0 = tt * ⟨c 0, F2.o⟩
    generalize c 0 = a
    cases a <;> rfl

theorem dim_princ_tt : dim (princ F2 tt) = 1 := by
  rw [dim_congr princ_tt_iff]
  exact dim_line tt (by decide)

theorem colen_princ_tt : colen (princ F2 tt) = 1 := by
  unfold colen
  rw [dim_top_D, dim_princ_tt]

theorem princ_zero_iff (x : D2) : (princ F2 (0 : D2)).mem x ↔ (Sub.bot : Sub F2 D2).mem x := by
  constructor
  · rintro ⟨y, _, rfl⟩
    show (0 : D2) * y = 0
    rcases y with ⟨a, b⟩
    cases a <;> cases b <;> rfl
  · intro h
    refine ⟨0, trivial, ?_⟩
    rw [show x = 0 from h]
    rfl

theorem colen_princ_zero : colen (princ F2 (0 : D2)) = 2 := by
  rw [colen_congr princ_zero_iff, colen_bot, dim_top_D]

/-! ## The jet model -/

theorem genIdeal_tt : ∀ k, 1 ≤ k → ∀ x,
    (genIdeal F2 (fun _ => tt) k).mem x ↔ (princ F2 tt).mem x
  | 0, h, _ => absurd h (by decide)
  | 1, _, x => by
    show ((Sub.bot : Sub F2 D2).sup (princ F2 tt)).mem x ↔ (princ F2 tt).mem x
    constructor
    · rintro ⟨y, z, hy, hz, rfl⟩
      rw [show y = 0 from hy, LVec.zero_add (K := F2)]
      exact hz
    · intro hx
      exact ⟨0, x, rfl, hx, (LVec.zero_add (K := F2) x).symm⟩
  | k + 2, _, x => by
    show ((genIdeal F2 (fun _ => tt) (k + 1)).sup (princ F2 tt)).mem x ↔ (princ F2 tt).mem x
    have ih := genIdeal_tt (k + 1) (Nat.succ_pos k)
    constructor
    · rintro ⟨y, z, hy, hz, rfl⟩
      exact (princ F2 tt).add_mem _ _ ((ih y).mp hy) hz
    · intro hx
      exact ⟨0, x, (genIdeal F2 (fun _ => tt) (k + 1)).zero_mem, hx,
        (LVec.zero_add (K := F2) x).symm⟩

/-- The family `{t}`. -/
def famT (u : D2) : Prop := u = tt

theorem attained_famT (k : Nat) (hk : 1 ≤ k) (e : Nat) (h : Attained F2 famT k e) : e = 1 := by
  obtain ⟨v, hv, rfl⟩ := h
  have hc : genIdeal F2 v k = genIdeal F2 (fun _ => tt) k :=
    genIdeal_congr v _ k (fun a ha => hv a ha)
  rw [hc, colen_congr (genIdeal_tt k hk), colen_princ_tt]

theorem bmin_famT (k : Nat) (hk : 1 ≤ k) : bmin F2 famT k = 1 := by
  have hat : Attained F2 famT k 1 :=
    ⟨fun _ => tt, fun _ _ => rfl, by rw [colen_congr (genIdeal_tt k hk), colen_princ_tt]⟩
  exact bmin_eq hat (fun e' he' => Nat.le_of_eq (attained_famT k hk e' he').symm)

theorem generic_famT : GenericPosition F2 famT := by
  intro n
  refine ⟨fun _ => tt, fun _ _ => rfl, ?_⟩
  intro k σ _ _
  cases k with
  | zero =>
    show colen (genIdeal F2 (fun _ => tt) 0) = bmin F2 famT 0
    rw [bmin_zero]
    exact colen_bot
  | succ k' =>
    show colen (genIdeal F2 (fun _ => tt) (k' + 1)) = bmin F2 famT (k' + 1)
    rw [bmin_famT (k' + 1) (Nat.succ_pos k'), colen_congr (genIdeal_tt (k' + 1) (Nat.succ_pos k')),
      colen_princ_tt]

/-- The jet model: `K[t]/(t²)` with the family `{t}`; `m = 3`, `r = 1`, `g = 1`. -/
def jetWitness : JetModel 3 1 1 where
  K := F2
  A := D2
  length := dim_top_D
  maxIdeal := princ F2 tt
  maxIdeal_isIdeal := isIdeal_princ tt
  maxIdeal_colen := colen_princ_tt
  fam := famT
  fam_maxIdeal := fun u hu => by
    have hu' : u = tt := hu
    rw [hu']
    exact ⟨oneD, trivial, rfl⟩
  spans := ⟨fun _ => tt, fun _ _ => rfl, fun x hx => (genIdeal_tt 1 (Nat.le_refl 1) x).mpr hx⟩
  generic := generic_famT
  factors := fun _ _ => tt
  factor_len := fun _ _ _ _ => by
    show colen (princ F2 tt) ≤ bmin F2 famT 1
    rw [colen_princ_tt, bmin_famT 1 (Nat.le_refl 1)]
    exact Nat.le_refl 1
  trace_count := by
    have c1 := colen_princ_tt
    have c2 := colen_princ_zero
    show 1 + (3 - 1) ≤ 0 + colen (princ F2 tt) + colen (princ F2 (0 : D2))
    omega

/-! ## The Albanese model with the trace identity -/

/-- `v₀ = e₁`, `v₁ = e₂`, `v_i = e₁ + e₂` for `i ≥ 2`. -/
def vv : Nat → P2
  | 0 => e1
  | 1 => e2
  | _ => e3

/-- `D_i^* : y ↦ y·v_i`. -/
def dmap (v : P2) : LinHom F2 L1 P2 where
  toFun y := y.c • v
  map_add y z := LVec.add_smul y.c z.c v
  map_smul s y := LVec.mul_smul s y.c v

theorem inj_of_ne (Bm : LinHom F2 P2 L1) (v : P2) (h : Bm.toFun v ≠ ⟨F2.l⟩) :
    ∀ y, y + Bm.toFun ((dmap v).toFun y) = 0 → y = 0 := by
  intro y hy
  rcases y with ⟨c⟩
  cases c
  · rfl
  · exfalso
    apply h
    have hv : (dmap v).toFun ⟨F2.l⟩ = v := LVec.one_smul v
    rw [hv] at hy
    generalize Bm.toFun v = z at hy ⊢
    rcases z with ⟨d⟩
    cases d
    · exact absurd hy (by decide)
    · rfl

/-- **The trace condition**: for every `B`, some `I + B D_i^*` is injective. If all three failed,
    `B v_i = 1` for all `i`, but `B v₂ = B v₀ + B v₁ = 0`. -/
theorem trace_witness : ∀ Bm : LinHom F2 P2 L1, ∃ i, i < 3 ∧
    ∀ y, y + Bm.toFun ((dmap (vv i)).toFun y) = 0 → y = 0 := by
  intro Bm
  by_cases h0 : Bm.toFun e1 = ⟨F2.l⟩
  · by_cases h1 : Bm.toFun e2 = ⟨F2.l⟩
    · refine ⟨2, by decide, inj_of_ne Bm (vv 2) ?_⟩
      have e : vv 2 = e1 + e2 := rfl
      rw [e, Bm.map_add, h0, h1]
      decide
    · exact ⟨1, by decide, inj_of_ne Bm (vv 1) h1⟩
  · exact ⟨0, by decide, inj_of_ne Bm (vv 0) h0⟩

/-- The Albanese model with the trace identity: three distinct lines in `K²`. -/
def albWitness : AlbaneseTraceModel 3 1 where
  K := F2
  V := P2
  W := L1
  U := fun i => Sub.span F2 [vv i]
  dim_U := fun i hi => by
    match i, hi with
    | 0, _ => exact dim_line e1 (by decide)
    | 1, _ => exact dim_line e2 (by decide)
    | 2, _ => exact dim_line e3 (by decide)
    | n + 3, h => exact absurd h (by omega)
  B := fun i => Sub.span F2 [vv i]
  U_le_B := fun _ _ _ h => h
  glob := (Sub.span F2 [e1]).mem
  glob_mem := fun _ h => h
  glob_span := fun x hx => ⟨[e1], fun y hy => by
    rw [List.mem_singleton.mp hy]
    exact span_mem (List.mem_singleton.mpr rfl), hx⟩
  fold := by
    intro x hx hB
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hB 1 (Nat.le_refl 1) (by decide)
    have e : c 0 • e1 + 0 = d 0 • e2 + 0 := hc.trans hd.symm
    rw [← hc]
    show c 0 • e1 + 0 = 0
    generalize c 0 = a at e ⊢
    generalize d 0 = b at e
    cases a <;> cases b
    · rfl
    · rfl
    · exact absurd e (by decide)
    · exact absurd e (by decide)
  D := fun i => dmap (vv i)
  U_le_range := fun i _ x hx => by
    obtain ⟨c, hc⟩ := hx
    refine ⟨⟨c 0⟩, ?_⟩
    rw [← hc]
    show c 0 • vv i + 0 = c 0 • vv i
    exact v_add_zero (K := F2) _
  trace := trace_witness

/-- **The structural terminal data are satisfiable with `g = 1`** (`m = 3`). -/
theorem terminalJetTrace_witness : TerminalJetTrace 3 1 :=
  ⟨1, ⟨albWitness⟩, ⟨jetWitness⟩⟩

/-- Consequently `JetData 3 1` holds, and `g = 1` meets the bound `Q*(3) = 1`. -/
theorem jetData_witness : EffLean.JetData 3 1 :=
  jetData_of_terminal_trace terminalJetTrace_witness

theorem qbound_three : EffLean.Qbound 3 = 1 := by decide

/-- The premises with an irreducible family (`TermGeneric`) are satisfiable as well. -/
theorem terminalJetIrr_witness : TerminalJetIrr 3 1 :=
  terminalJetIrr_of_trace terminalJetTrace_witness

end TermWitness
