import CyclePattern

/-!
# Independent steps force growth

Let `u₁, …, u_k` be increments of secure steps `x_j → x_j + u_j` at scales `s_j`, linearly
independent over `ℤ` as functions. Hives add and dilate, so for every `K` the heights
`Σ_j (K x_j + i_j u_j)` with `0 ≤ i_j ≤ K` are `(K+1)^k` distinct hives at scale
`K · Σ s_j` (`independent_steps_force_growth`). If moreover `f(t) ≤ C t^d` for large `t`,
then `k ≤ d` (`independent_steps_le_degree`). The statements hold for every rim with finite
fibres; `lr_independent_steps_le_degree` specialises them to LR stretching.
-/

namespace LeanCycles

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR GeneralLR
open EhrhartCells HiveLRArrays

/-- A secure step `start → start + inc` at scale `scale`. -/
structure Witness (n : Nat) (h : Height) where
  scale : Nat
  start : Fiber n h scale
  inc : Height
  next : Feasible n (fun p => start.val p + inc p)
  rimZero : ∀ p, ¬ Interior n p → inc p = 0

def totalScale {n : Nat} {h : Height} : List (Witness n h) → Nat
  | [] => 0
  | w :: ws => w.scale + totalScale ws

/-- `Σ_j (K x_j + min(i_j, K) u_j)`. -/
def boxHeight {n : Nat} {h : Height} (K : Nat) : List (Witness n h) → (Nat → Nat) → Height
  | [], _ => fun _ => 0
  | w :: ws, i => fun p =>
      (K : Int) * w.start.val p + ((min (i 0) K : Nat) : Int) * w.inc p +
        boxHeight K ws (fun j => i (j + 1)) p

/-- `Σ_j c_j u_j`. -/
def incCombo {n : Nat} {h : Height} : List (Witness n h) → (Nat → Int) → Height
  | [], _ => fun _ => 0
  | w :: ws, c => fun p => c 0 * w.inc p + incCombo ws (fun j => c (j + 1)) p

/-- Linear independence over `ℤ` of the increments. -/
def Independent {n : Nat} {h : Height} (ws : List (Witness n h)) : Prop :=
  ∀ c : Nat → Int, (∀ p, incCombo ws c p = 0) → ∀ j, j < ws.length → c j = 0

theorem boxHeight_feasible {n : Nat} {h : Height} (K : Nat) :
    ∀ (ws : List (Witness n h)) (i : Nat → Nat) (e : Segment), DomainRhombus (Inside n) e →
      0 ≤ rh (boxHeight K ws i) e
  | [], _, _, _ => by simp [boxHeight, rh, slack]
  | w :: ws, i, e, dom => by
      have rest := boxHeight_feasible K ws (fun j => i (j + 1)) e dom
      have x0 := w.start.property.1 e dom
      have x1 := w.next e dom
      have lin : rh (boxHeight K (w :: ws) i) e =
          (K : Int) * rh w.start.val e + ((min (i 0) K : Nat) : Int) * rh w.inc e +
            rh (boxHeight K ws (fun j => i (j + 1))) e := by
        simp only [boxHeight, rh, slack, Int.mul_sub, Int.mul_add]
        omega
      have add : rh (fun p => w.start.val p + w.inc p) e = rh w.start.val e + rh w.inc e := by
        simp only [rh, slack]
        omega
      rw [add] at x1
      have mK : min (i 0) K ≤ K := Nat.min_le_right _ _
      have split : (K : Int) * rh w.start.val e + ((min (i 0) K : Nat) : Int) * rh w.inc e =
          ((K : Int) - ((min (i 0) K : Nat) : Int)) * rh w.start.val e +
            ((min (i 0) K : Nat) : Int) * (rh w.start.val e + rh w.inc e) := by
        rw [Int.sub_mul, Int.mul_add]
        omega
      have p1 : 0 ≤ ((K : Int) - ((min (i 0) K : Nat) : Int)) * rh w.start.val e :=
        Int.mul_nonneg (by omega) x0
      have p2 : 0 ≤ ((min (i 0) K : Nat) : Int) * (rh w.start.val e + rh w.inc e) :=
        Int.mul_nonneg (by omega) x1
      rw [lin]
      omega

theorem boxHeight_rim {n : Nat} {h : Height} (K : Nat) :
    ∀ (ws : List (Witness n h)) (i : Nat → Nat) (p : Pt), ¬ Interior n p →
      boxHeight K ws i p = ((K * totalScale ws : Nat) : Int) * h p
  | [], _, _, _ => by simp [boxHeight, totalScale]
  | w :: ws, i, p, out => by
      have rest := boxHeight_rim K ws (fun j => i (j + 1)) p out
      have xs : w.start.val p = (w.scale : Int) * h p := w.start.property.2 p out
      have u0 := w.rimZero p out
      show (K : Int) * w.start.val p + ((min (i 0) K : Nat) : Int) * w.inc p +
          boxHeight K ws (fun j => i (j + 1)) p = ((K * (w.scale + totalScale ws) : Nat) : Int) * h p
      rw [rest, xs, u0, Int.mul_zero, Int.add_zero, Int.natCast_mul, Int.natCast_mul,
        Int.natCast_add, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_assoc]

def boxHive {n : Nat} {h : Height} (K : Nat) (ws : List (Witness n h)) (i : Nat → Nat) :
    Fiber n h (K * totalScale ws) :=
  ⟨boxHeight K ws i, fun e dom => boxHeight_feasible K ws i e dom,
    fun p out => boxHeight_rim K ws i p out⟩

theorem boxHeight_sub {n : Nat} {h : Height} (K : Nat) :
    ∀ (ws : List (Witness n h)) (i i' : Nat → Nat) (p : Pt),
      boxHeight K ws i p - boxHeight K ws i' p =
        incCombo ws (fun j => ((min (i j) K : Nat) : Int) - ((min (i' j) K : Nat) : Int)) p
  | [], _, _, _ => by simp [boxHeight, incCombo]
  | w :: ws, i, i', p => by
      have rest := boxHeight_sub K ws (fun j => i (j + 1)) (fun j => i' (j + 1)) p
      show (K : Int) * w.start.val p + ((min (i 0) K : Nat) : Int) * w.inc p +
            boxHeight K ws (fun j => i (j + 1)) p -
          ((K : Int) * w.start.val p + ((min (i' 0) K : Nat) : Int) * w.inc p +
            boxHeight K ws (fun j => i' (j + 1)) p) =
        (((min (i 0) K : Nat) : Int) - ((min (i' 0) K : Nat) : Int)) * w.inc p +
          incCombo ws (fun j => ((min (i (j + 1)) K : Nat) : Int) -
            ((min (i' (j + 1)) K : Nat) : Int)) p
      rw [← rest, Int.sub_mul]
      omega

/-! ## Lists of coefficients in `[0, K]^k` -/

def prepend : List Nat → List (List Nat) → List (List Nat)
  | [], _ => []
  | d :: ds, box => box.map (d :: ·) ++ prepend ds box

def natBox (K : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => prepend (List.range (K + 1)) (natBox K k)

theorem prepend_length : ∀ (ds : List Nat) (box : List (List Nat)),
    (prepend ds box).length = ds.length * box.length
  | [], _ => by simp [prepend]
  | d :: ds, box => by
      simp only [prepend, List.length_append, List.length_map, prepend_length ds box,
        List.length_cons, Nat.succ_mul]
      omega

theorem natBox_length (K : Nat) : ∀ k, (natBox K k).length = (K + 1) ^ k
  | 0 => rfl
  | k + 1 => by
      simp only [natBox, prepend_length, List.length_range, natBox_length K k, Nat.pow_succ]
      exact Nat.mul_comm _ _

theorem mem_prepend {x : List Nat} : ∀ {ds : List Nat} {box : List (List Nat)},
    x ∈ prepend ds box → ∃ d ∈ ds, ∃ b ∈ box, x = d :: b
  | [], _, mem => by simp [prepend] at mem
  | d :: ds, box, mem => by
      rcases List.mem_append.mp mem with hm | hm
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
        exact ⟨d, by simp, b, hb, rfl⟩
      · obtain ⟨d', hd', b, hb, rfl⟩ := mem_prepend hm
        exact ⟨d', by simp [hd'], b, hb, rfl⟩

theorem nodup_prepend : ∀ {ds : List Nat} {box : List (List Nat)}, ds.Nodup → box.Nodup →
    (prepend ds box).Nodup
  | [], _, _, _ => List.nodup_nil
  | d :: ds, box, nd, nb => by
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
      show (box.map (d :: ·) ++ prepend ds box).Nodup
      refine List.pairwise_append.mpr ⟨?_, nodup_prepend tail nb, ?_⟩
      · exact List.pairwise_map.mpr (nb.imp (fun ne eq => ne (List.cons.inj eq).2))
      · intro a ha b hb eq
        obtain ⟨a', _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨d', hd', b', _, rfl⟩ := mem_prepend hb
        exact fresh ((List.cons.inj eq).1 ▸ hd')

theorem nodup_natBox (K : Nat) : ∀ k, (natBox K k).Nodup
  | 0 => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | k + 1 => nodup_prepend List.nodup_range (nodup_natBox K k)

theorem mem_natBox {K : Nat} : ∀ {k : Nat} {x : List Nat}, x ∈ natBox K k →
    x.length = k ∧ ∀ j, x.getD j 0 ≤ K
  | 0, x, mem => by
      simp only [natBox, List.mem_singleton] at mem
      subst mem
      exact ⟨rfl, fun _ => by simp⟩
  | k + 1, x, mem => by
      obtain ⟨d, hd, b, hb, rfl⟩ := mem_prepend mem
      obtain ⟨len, bd⟩ := mem_natBox hb
      refine ⟨by simp [len], fun j => ?_⟩
      cases j with
      | zero =>
        rw [List.getD_cons_zero]
        have := List.mem_range.mp hd
        omega
      | succ j =>
        rw [List.getD_cons_succ]
        exact bd j

theorem list_ext_getD : ∀ {l l' : List Nat}, l.length = l'.length →
    (∀ j, j < l.length → l.getD j 0 = l'.getD j 0) → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, len, _ => by simp at len
  | _ :: _, [], len, _ => by simp at len
  | a :: l, a' :: l', len, same => by
      have head : a = a' := by
        have := same 0 (by simp)
        simpa only [List.getD_cons_zero] using this
      have tail : l = l' := list_ext_getD (by simpa using len) (fun j hj => by
        have := same (j + 1) (by simp; omega)
        simpa only [List.getD_cons_succ] using this)
      rw [head, tail]

theorem nodup_map_on {α β : Type} {f : α → β} : ∀ {l : List α}, l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, nd, inj => by
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
      show (f a :: l.map f).Nodup
      refine List.nodup_cons.mpr ⟨?_, nodup_map_on tail
        (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))⟩
      intro mem
      obtain ⟨b, hb, eq⟩ := List.mem_map.mp mem
      exact fresh ((inj b (by simp [hb]) a (by simp) eq) ▸ hb)

/-! ## Growth forcing -/

/-- `k` independent steps give `(K+1)^k` hives at scale `K · Σ s_j`. -/
theorem independent_steps_force_growth {n : Nat} {h : Height} {N : Nat → Nat}
    (counts : ∀ t, HasCount (Fiber n h t) (N t)) (ws : List (Witness n h))
    (indep : Independent ws) (K : Nat) :
    (K + 1) ^ ws.length ≤ N (K * totalScale ws) := by
  classical
  let F : List Nat → Fiber n h (K * totalScale ws) := fun x => boxHive K ws (fun j => x.getD j 0)
  have inj : ∀ x ∈ natBox K ws.length, ∀ y ∈ natBox K ws.length, F x = F y → x = y := by
    intro x hx y hy eq
    obtain ⟨lx, bx⟩ := mem_natBox hx
    obtain ⟨ly, byy⟩ := mem_natBox hy
    have zero : ∀ p, incCombo ws (fun j => ((min (x.getD j 0) K : Nat) : Int) -
        ((min (y.getD j 0) K : Nat) : Int)) p = 0 := by
      intro p
      rw [← boxHeight_sub]
      have := congrFun (congrArg Subtype.val eq) p
      change boxHeight K ws (fun j => x.getD j 0) p = boxHeight K ws (fun j => y.getD j 0) p at this
      omega
    apply list_ext_getD (lx.trans ly.symm)
    intro j hj
    have cj := indep _ zero j (lx ▸ hj)
    have mx : min (x.getD j 0) K = x.getD j 0 := Nat.min_eq_left (bx j)
    have my : min (y.getD j 0) K = y.getD j 0 := Nat.min_eq_left (byy j)
    rw [mx, my] at cj
    omega
  obtain ⟨xs, _, all, len⟩ := counts (K * totalScale ws)
  have nodup := nodup_map_on (nodup_natBox K ws.length) inj
  have le := length_le_of_nodup_subset nodup (fun z _ => all z)
  rw [List.length_map, natBox_length] at le
  omega

/-- Under growth `O(t^d)` at most `d` step increments are independent. -/
theorem independent_steps_le_degree {n : Nat} {h : Height} {N : Nat → Nat}
    (counts : ∀ t, HasCount (Fiber n h t) (N t)) (ws : List (Witness n h))
    (indep : Independent ws) {d C M : Nat} (growth : ∀ t, M ≤ t → N t ≤ C * t ^ d) :
    ws.length ≤ d := by
  apply Classical.byContradiction
  intro big
  have hk : d + 1 ≤ ws.length := by omega
  by_cases zeroScale : totalScale ws = 0
  · have g := independent_steps_force_growth counts ws indep (N 0)
    rw [zeroScale, Nat.mul_zero] at g
    have pos : (N 0 + 1) ^ 1 ≤ (N 0 + 1) ^ ws.length :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_one] at pos
    omega
  · let S := totalScale ws
    have S1 : 1 ≤ S := by omega
    let K := M + C * S ^ d + 1
    have g := independent_steps_force_growth counts ws indep K
    have KS : M ≤ K * S := Nat.le_trans (by omega : M ≤ K) (Nat.le_mul_of_pos_right K S1)
    have bound := growth (K * S) KS
    have pw : (K + 1) ^ (d + 1) ≤ (K + 1) ^ ws.length := Nat.pow_le_pow_right (by omega) hk
    have kd : K ^ d ≤ (K + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    have chain : (K + 1) ^ d * (K + 1) ≤ (K + 1) ^ d * (C * S ^ d) := by
      calc (K + 1) ^ d * (K + 1) = (K + 1) ^ (d + 1) := (Nat.pow_succ _ _).symm
        _ ≤ (K + 1) ^ ws.length := pw
        _ ≤ C * (K * S) ^ d := Nat.le_trans g bound
        _ = C * (K ^ d * S ^ d) := by rw [Nat.mul_pow]
        _ ≤ C * ((K + 1) ^ d * S ^ d) := Nat.mul_le_mul_left C (Nat.mul_le_mul_right _ kd)
        _ = (K + 1) ^ d * (C * S ^ d) := by
          rw [Nat.mul_comm C, Nat.mul_assoc, Nat.mul_comm (S ^ d) C]
    have posPow : 0 < (K + 1) ^ d := Nat.pow_pos (by omega)
    have := Nat.le_of_mul_le_mul_left chain posPow
    omega

/-! ## Specialisation to secure steps of LR stretching -/

/-- A secure step of the LR fibre gives a witness with the cycle increment. -/
noncomputable def witnessOf {n : Nat} {h : Height} {t : Nat} (x y : Fiber n h t) (c : Cycle n)
    (step : y.val = fun p => x.val p + c.increment p) : Witness n h :=
  ⟨t, x, c.increment, fun e dom => by
      have := y.property.1 e dom
      rw [step] at this
      exact this,
    fun _ out => c.increment_boundary out⟩

/-- **Growth bound for LR stretching.** If `f(t) = c^{tν}_{tλ,tμ} ≤ C t^d` for `t ≥ M`,
then any family of secure-step witnesses with `ℤ`-independent increments has at most `d`
members. -/
theorem lr_independent_steps_le_degree {n : Nat} (b : PartitionBoundary n)
    (ws : List (Witness n (boundaryHeight b))) (indep : Independent ws) {d C M : Nat}
    (growth : ∀ t, M ≤ t → signedStretch b t ≤ C * t ^ d) : ws.length ≤ d := by
  have model := littlewood_richardson_hives (boundaryHeight_rim b)
  have counts : ∀ t, HasCount (Fiber n (boundaryHeight b) t) (signedStretch b t) :=
    fun t => model.hiveCount t
  exact independent_steps_le_degree counts ws indep growth

end LeanCycles

#print axioms LeanCycles.independent_steps_force_growth
#print axioms LeanCycles.independent_steps_le_degree
#print axioms LeanCycles.lr_independent_steps_le_degree
