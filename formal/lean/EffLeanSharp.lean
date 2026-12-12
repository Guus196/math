import EffLeanInduction
import EffLeanClosed

/-!
# Effective route: the formalized interface is consistent and its bounds are attained

The jet-length inequalities of effective §1.5 (`JetLengths`) and the local reductions of §2.2
(`Reduction`) are the exact unformalized inputs. This module shows by explicit witnesses that
they are satisfiable in a non-trivial way, and that the bounds derived from them cannot be
improved without new geometric input:

* `jetLengths_sharp_4 : JetLengths 4 2 57` and `jetLengths_sharp_5 : JetLengths 5 3 6826`:
  the extremal sequences `b_r = 1`, `b_k = R_{k+1} b_{k+1} - 1`, `b₀ = C(m,2) b₁ - (m-2)`
  (`b = 58, 10, 1` and `6827, 683, 36, 1`, the values of the rounding note), chains
  `L_j = j b_k - C(j,2) b_{k+1}`; so `irregularity_bound` (`g ≤ Q*(m)`) is attained at
  `m = 4, 5`;
* `degree_bound_attained_5`, `degree_bound_attained_6`: one-object systems of reductions
  (terminal case) with `d_A = degreeBound Qbound c` at `c = 5, 6` (61 and 6831).

So the improvements of effective §§3–5 (e.g. `g ≤ 3` at `m = 4`) need input beyond
`JetLengths`; the arithmetic of §§1.5 and 2 is optimal for the stated inequalities.

The last section proves this for **every** `m` and every Albanese rank:

* `jetLengths_sharp : 3 ≤ m → 1 ≤ r → JetLengths m r (Qstar m r)`, so with `jet_bound`
  (`qstar_exact`): for `1 ≤ r ≤ m-2`, `Q*(m,r)` is the largest `g` with `JetLengths m r g`;
* `qbound_exact`: `Qbound m` is the largest `g` with `JetData m g`, for every `m`;
* `terminal_attained`: for every `c ≥ 2` the terminal entry `c - 1 + Q*(c-1)` of the
  recursion (5) is the degree of an object of a system satisfying every hypothesis of
  `effective_degree_bound`;
* `degreeBound_Qbound_eq`: the refined recursion has the closed form
  `degreeBound Qbound c = Dq c = c - 1 + Q*(c-1)` for every `c` (`Dq_growth`,
  `Dq_admissible`, as for (5a) in `EffLeanClosed`), hence `degree_bound_attained`: the degree
  bound of the formal induction is attained for every `c ≥ 2`; and `Dq_le_explicit`:
  `Dq c ≤ 1 + 2^C(c-3,2) · C(c-1,2)^(c-3)` for `c ≥ 3`.
-/

namespace EffLean

/-- Extremal chain: `L j = j·b_k - C(j,2)·b_{k+1}`. -/
def chainL (bk bk1 j : Nat) : Nat := j * bk - pairs j * bk1

/-- Extremal chain: `M j = (j-1)·b_{k+1}`. -/
def chainM (bk1 j : Nat) : Nat := (j - 1) * bk1

/-- The chain conditions of `JetLengths` from a finite check. -/
theorem chain_of_check (bk bk1 bkm s : Nat)
    (check : ∀ j, j < s + 1 → 1 ≤ j →
      chainL bk bk1 j + chainM bk1 j = chainL bk bk1 (j - 1) + bk)
    (last : chainL bk bk1 s ≤ bkm) :
    ∃ L M I : Nat → Nat, L 0 = 0 ∧
      (∀ j, 1 ≤ j → j ≤ s → I j ≤ L j ∧ I j + M j = L (j - 1) + bk ∧ M j ≤ (j - 1) * bk1) ∧
      L s ≤ bkm := by
  refine ⟨chainL bk bk1, chainM bk1, chainL bk bk1, ?_, ?_, last⟩
  · show 0 * bk - pairs 0 * bk1 = 0
    rw [Nat.zero_mul]
    exact Nat.zero_sub _
  · intro j h1 h2
    exact ⟨Nat.le_refl _, check j (by omega) h1, Nat.le_refl _⟩

/-- Four sheets (`c = 5`), Albanese rank two: `g = 57 = Q*(4)` satisfies every inequality. -/
theorem jetLengths_sharp_4 : JetLengths 4 2 57 := by
  refine ⟨fun k => if k = 0 then 58 else if k = 1 then 10 else 1, fun i => (i - 1) * 10,
    rfl, rfl, by decide, ?_, ?_⟩
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · intro k h1 h2
    have : k = 1 := by omega
    subst this
    have hR : R 4 1 = 6 := by decide
    rw [hR]
    exact chain_of_check 10 1 58 12 (by decide) (by decide)

/-- Five sheets (`c = 6`), Albanese rank three: `g = 6826 = Q*(5)` satisfies every inequality
    (`b = 6827, 683, 36, 1`). -/
theorem jetLengths_sharp_5 : JetLengths 5 3 6826 := by
  refine ⟨fun k => if k = 0 then 6827 else if k = 1 then 683 else if k = 2 then 36 else 1,
    fun i => (i - 1) * 683, rfl, rfl, by decide, ?_, ?_⟩
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  · intro k h1 h2
    have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl
    · have hR : R 5 1 = 10 := by decide
      rw [hR]
      exact chain_of_check 683 36 6827 20 (by decide) (by decide)
    · have hR : R 5 2 = 19 := by decide
      rw [hR]
      exact chain_of_check 36 1 683 38 (by decide) (by decide)

theorem jetData_sharp_4 : JetData 4 57 ∧ Qbound 4 = 57 :=
  ⟨⟨2, by decide, by decide, fun _ => jetLengths_sharp_4⟩, by decide⟩

theorem jetData_sharp_5 : JetData 5 6826 ∧ Qbound 5 = 6826 :=
  ⟨⟨3, by decide, by decide, fun _ => jetLengths_sharp_5⟩, by decide⟩

/-- A one-object system: base `c`, degrees `(d, 0)`. -/
def onePair (c d : Nat) : PairData Unit :=
  { base := fun _ => c, degA := fun _ => d, degB := fun _ => 0,
    vertices := fun _ => 0, size := fun _ => 0 }

/-- **The bound `D(5) = 61` is attained** by a system satisfying every hypothesis of
    `effective_degree_bound` (terminal case with the jet data of `jetLengths_sharp_4`). -/
theorem degree_bound_attained_5 : ∃ I : PairData Unit,
    (∀ x, 1 ≤ I.base x → Reduction I JetData x) ∧ I.base () = 5 ∧
      I.degA () = degreeBound Qbound 5 := by
  refine ⟨onePair 5 61, fun x _ => ?_, rfl, by decide⟩
  refine Reduction.terminal 57 0 (by show 2 ≤ 5; decide) (by show 61 ≤ 5 - 1 + 57; decide)
    (by show 0 ≤ 5 - 1 + 0; decide) ?_
  show JetData 4 57
  exact jetData_sharp_4.1

/-- **The bound `D(6) = 6831` is attained** in the same way (`jetLengths_sharp_5`). -/
theorem degree_bound_attained_6 : ∃ I : PairData Unit,
    (∀ x, 1 ≤ I.base x → Reduction I JetData x) ∧ I.base () = 6 ∧
      I.degA () = degreeBound Qbound 6 := by
  refine ⟨onePair 6 6831, fun x _ => ?_, rfl, by decide⟩
  refine Reduction.terminal 6826 0 (by show 2 ≤ 6; decide)
    (by show 6831 ≤ 6 - 1 + 6826; decide) (by show 0 ≤ 6 - 1 + 0; decide) ?_
  show JetData 5 6826
  exact jetData_sharp_5.1

/-! ## Sharpness for every `m` and every Albanese rank -/

/-- The extremal sequence read downwards: `extDown m r j = b_{r-j}` for `j < r`, where
    `b_r = 1` and `b_k = R_{k+1} b_{k+1} - 1`. -/
def extDown (m r : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => R m (r - j) * extDown m r j - 1

theorem extDown_pos {m r : Nat} (hm : 3 ≤ m) : ∀ j, j ≤ r → 1 ≤ extDown m r j
  | 0, _ => Nat.le_refl _
  | j + 1, h => by
    have ih := extDown_pos (r := r) hm j (by omega)
    have hR := R_ge_three hm (r - j) (by omega)
    have hp : 3 * 1 ≤ R m (r - j) * extDown m r j := Nat.mul_le_mul hR ih
    show 1 ≤ R m (r - j) * extDown m r j - 1
    omega

theorem extDown_step {m r k : Nat} (hk : k < r) :
    extDown m r (r - k) = R m (k + 1) * extDown m r (r - (k + 1)) - 1 := by
  have e : r - k = (r - (k + 1)) + 1 := by omega
  rw [e]
  show R m (r - (r - (k + 1))) * extDown m r (r - (k + 1)) - 1 = _
  rw [show r - (r - (k + 1)) = k + 1 by omega]

/-- The invariant `P_k b_k + S_r = P_r + S_k` (`1 ≤ k ≤ r`, `k = r - j`). -/
theorem extDown_invariant {m r : Nat} (hm : 3 ≤ m) : ∀ j, j < r →
    P m (r - j) * extDown m r j + S m r = P m r + S m (r - j)
  | 0, _ => by
    show P m (r - 0) * 1 + S m r = P m r + S m (r - 0)
    rw [Nat.sub_zero, Nat.mul_one]
  | j + 1, h => by
    have ih := extDown_invariant (r := r) hm j (by omega)
    obtain ⟨k, hk⟩ : ∃ k, r - j = k + 1 := ⟨r - j - 1, by omega⟩
    have hk' : r - (j + 1) = k := by omega
    have hd := extDown_pos (r := r) hm j (by omega)
    have hR := R_ge_three hm (k + 1) (by omega)
    have hp : 3 * 1 ≤ R m (k + 1) * extDown m r j := Nat.mul_le_mul hR hd
    rw [hk] at ih
    rw [hk']
    show P m k * (R m (r - j) * extDown m r j - 1) + S m r = P m r + S m k
    rw [hk]
    obtain ⟨Y, hY⟩ : ∃ Y, R m (k + 1) * extDown m r j = Y + 1 :=
      ⟨R m (k + 1) * extDown m r j - 1, by omega⟩
    rw [hY, Nat.add_sub_cancel]
    have e1 : P m (k + 1) * extDown m r j = P m k * Y + P m k := by
      show P m k * R m (k + 1) * extDown m r j = P m k * Y + P m k
      rw [Nat.mul_assoc, hY, Nat.mul_add, Nat.mul_one]
    have e2 : S m (k + 1) = S m k + P m k := rfl
    omega

/-- The extremal jet lengths: `b₀ = C(m,2)·b₁ - (m-2)` and `b_k = extDown m r (r-k)`. -/
def extB (m r k : Nat) : Nat :=
  if k = 0 then pairs m * extDown m r (r - 1) - (m - 2) else extDown m r (r - k)

theorem extB_zero (m r : Nat) : extB m r 0 = pairs m * extDown m r (r - 1) - (m - 2) := by
  unfold extB
  rw [if_pos rfl]

theorem extB_pos (m r : Nat) {k : Nat} (hk : k ≠ 0) : extB m r k = extDown m r (r - k) := by
  unfold extB
  rw [if_neg hk]

theorem two_mul_pairs_eq (j : Nat) : 2 * pairs j = j * (j - 1) := by
  cases j with
  | zero => rfl
  | succ i =>
    have := two_mul_pairs i
    show 2 * (pairs i + i) = (i + 1) * (i + 1 - 1)
    rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
    omega

/-- The extremal chain `L_j = j b_k - C(j,2) b_{k+1}`, `M_j = (j-1) b_{k+1}` satisfies the chain
    conditions of `JetLengths` for `s = 2q` as soon as `b_k + 1 = (2q-1) b_{k+1}`, `b_k ≥ 1`
    and `q b_k - q ≤ b_{k-1}`. -/
theorem chain_extremal (q bk bk1 bkm : Nat) (hbk : 1 ≤ bk)
    (hrel : bk + 1 = (2 * q - 1) * bk1) (hlast : q * bk - q ≤ bkm) :
    ∃ L M I : Nat → Nat, L 0 = 0 ∧
      (∀ j, 1 ≤ j → j ≤ 2 * q →
        I j ≤ L j ∧ I j + M j = L (j - 1) + bk ∧ M j ≤ (j - 1) * bk1) ∧
      L (2 * q) ≤ bkm := by
  have key : ∀ j, j ≤ 2 * q → pairs j * bk1 ≤ j * bk := by
    intro j hj
    have e1 : 2 * (pairs j * bk1) = j * ((j - 1) * bk1) := by
      rw [← Nat.mul_assoc 2, two_mul_pairs_eq, Nat.mul_assoc]
    have e2 : (j - 1) * bk1 ≤ (2 * q - 1) * bk1 := Nat.mul_le_mul_right _ (by omega)
    have e3 : j * ((j - 1) * bk1) ≤ j * (bk + 1) := by
      rw [hrel]
      exact Nat.mul_le_mul_left _ e2
    have e4 : j * (bk + 1) ≤ j * (2 * bk) := Nat.mul_le_mul_left _ (by omega)
    have e5 : j * (2 * bk) = 2 * (j * bk) := Nat.mul_left_comm _ _ _
    omega
  have check : ∀ j, j < 2 * q + 1 → 1 ≤ j →
      chainL bk bk1 j + chainM bk1 j = chainL bk bk1 (j - 1) + bk := by
    intro j hj h1
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have k1 := key (i + 1) (by omega)
    have k0 := key i (by omega)
    have a1 : (i + 1) * bk = i * bk + bk := by rw [Nat.add_mul, Nat.one_mul]
    have a2 : pairs (i + 1) * bk1 = pairs i * bk1 + i * bk1 := by
      show (pairs i + i) * bk1 = pairs i * bk1 + i * bk1
      rw [Nat.add_mul]
    show (i + 1) * bk - pairs (i + 1) * bk1 + (i + 1 - 1) * bk1 =
      (i + 1 - 1) * bk - pairs (i + 1 - 1) * bk1 + bk
    rw [Nat.add_sub_cancel]
    omega
  have last : chainL bk bk1 (2 * q) ≤ bkm := by
    have f1 : pairs (2 * q) * bk1 = q * bk + q := by
      rw [pairs_double, Nat.mul_assoc, ← hrel, Nat.mul_add, Nat.mul_one]
    have f2 : 2 * q * bk = 2 * (q * bk) := Nat.mul_assoc _ _ _
    show 2 * q * bk - pairs (2 * q) * bk1 ≤ bkm
    rw [f1, f2]
    omega
  exact chain_of_check bk bk1 bkm (2 * q) check last

/-- **Sharpness of the jet bound for every `m ≥ 3` and every rank `r ≥ 1`**: the extremal
    sequence satisfies all inequalities of `JetLengths` with `g = Q*(m,r)`. -/
theorem jetLengths_sharp {m r : Nat} (hm : 3 ≤ m) (hr : 1 ≤ r) : JetLengths m r (Qstar m r) := by
  have hm2 : 2 ≤ m := by omega
  have inv1 := extDown_invariant (r := r) hm (r - 1) (by omega)
  rw [show r - (r - 1) = 1 by omega] at inv1
  have hP1 : P m 1 = pairs m := by
    show 1 * R m 1 = pairs m
    exact Nat.one_mul _
  have hS1 : S m 1 = 1 := rfl
  rw [hP1, hS1] at inv1
  have hb1 := extDown_pos (r := r) hm (r - 1) (by omega)
  have hpairs : m - 1 ≤ pairs m := pred_le_pairs m
  have hpb : pairs m * 1 ≤ pairs m * extDown m r (r - 1) := Nat.mul_le_mul_left _ hb1
  have hQ : Qstar m r = P m r - (S m r + (m - 2)) := by
    unfold Qstar
    rw [if_neg (show r ≠ 0 by omega)]
  refine ⟨extB m r, fun i => (i - 1) * extDown m r (r - 1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [extB_zero, hQ]
    omega
  · rw [extB_pos m r (by omega : r ≠ 0), Nat.sub_self]
    rfl
  · show Qstar m r + (m - 1) ≤ sumBelow (fun j => (j + 2 - 1) * extDown m r (r - 1)) (m - 1)
    have e : (fun j => (j + 2 - 1) * extDown m r (r - 1)) =
        fun j => (j + 1) * extDown m r (r - 1) := by
      funext j
      rw [show j + 2 - 1 = j + 1 by omega]
    rw [e, sumBelow_linear, show m - 1 + 1 = m by omega, hQ]
    omega
  · intro j _
    show (j + 2 - 1) * extDown m r (r - 1) ≤ (j + 1) * extB m r 1
    rw [extB_pos m r (by decide : (1 : Nat) ≠ 0)]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro k hk1 hkr
    have hRk : 1 ≤ R m k := R_pos hm2 k
    have hR3 : 3 ≤ R m (k + 1) := R_ge_three hm (k + 1) (by omega)
    have hRs : R m (k + 1) + 1 = 2 * R m k := R_succ hm2 k hk1
    have hstep : extDown m r (r - k) = R m (k + 1) * extDown m r (r - (k + 1)) - 1 :=
      extDown_step hkr
    have hd1 : 1 ≤ extDown m r (r - (k + 1)) := extDown_pos hm _ (by omega)
    have hdk : 1 ≤ extDown m r (r - k) := extDown_pos hm _ (by omega)
    have hp : 3 * 1 ≤ R m (k + 1) * extDown m r (r - (k + 1)) := Nat.mul_le_mul hR3 hd1
    have hrel : extB m r k + 1 = (2 * R m k - 1) * extB m r (k + 1) := by
      rw [extB_pos m r (by omega : k ≠ 0), extB_pos m r (by omega : k + 1 ≠ 0), hstep,
        show 2 * R m k - 1 = R m (k + 1) by omega]
      omega
    have hlast : R m k * extB m r k - R m k ≤ extB m r (k - 1) := by
      rw [extB_pos m r (by omega : k ≠ 0)]
      by_cases hk : k = 1
      · subst hk
        show R m 1 * extDown m r (r - 1) - R m 1 ≤ extB m r 0
        rw [extB_zero]
        have hR1 : R m 1 = pairs m := rfl
        rw [hR1]
        have hpd : pairs m * 1 ≤ pairs m * extDown m r (r - 1) := Nat.mul_le_mul_left _ hdk
        omega
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
        rw [show k' + 2 - 1 = k' + 1 by omega, extB_pos m r (by omega : k' + 1 ≠ 0)]
        have hs2 : extDown m r (r - (k' + 1)) =
            R m (k' + 2) * extDown m r (r - (k' + 2)) - 1 := extDown_step (by omega)
        rw [hs2]
        have hq : 1 * 1 ≤ R m (k' + 2) * extDown m r (r - (k' + 2)) := Nat.mul_le_mul hRk hdk
        omega
    exact chain_extremal (R m k) (extB m r k) (extB m r (k + 1)) (extB m r (k - 1))
      (by rw [extB_pos m r (by omega : k ≠ 0)]; exact hdk) hrel hlast

/-- `JetData m (Q*(m))` for **every** `m`. -/
theorem jetData_sharp (m : Nat) : JetData m (Qbound m) := by
  by_cases hm : 3 ≤ m
  · exact ⟨m - 2, Nat.le_refl _, fun h => by omega, fun h => jetLengths_sharp hm h⟩
  · refine ⟨0, Nat.zero_le _, fun _ => ?_, fun h => absurd h (by decide)⟩
    show Qstar m (m - 2) = 0
    rw [show m - 2 = 0 by omega]
    rfl

/-- **`Q*(m)` is exactly the largest irregularity allowed by the jet-length inequalities.** -/
theorem qbound_exact (m : Nat) : JetData m (Qbound m) ∧ ∀ g, JetData m g → g ≤ Qbound m :=
  ⟨jetData_sharp m, fun _ h => irregularity_bound h⟩

/-- For every Albanese rank `1 ≤ r ≤ m-2`, `Q*(m,r)` is the largest `g` with
    `JetLengths m r g`. -/
theorem qstar_exact {m r : Nat} (hr : 1 ≤ r) (hrm : r ≤ m - 2) :
    JetLengths m r (Qstar m r) ∧ ∀ g, JetLengths m r g → g ≤ Qstar m r :=
  ⟨jetLengths_sharp (by omega) hr, fun _ h => jet_bound hr hrm h⟩

/-- For every `c ≥ 2` the terminal entry `c - 1 + Q*(c-1)` of the recursion (5) is attained by
    a one-object system satisfying every hypothesis of `effective_degree_bound`. -/
theorem terminal_attained (c : Nat) (hc : 2 ≤ c) : ∃ I : PairData Unit,
    (∀ x, 1 ≤ I.base x → Reduction I JetData x) ∧ I.base () = c ∧
      I.degA () = c - 1 + Qbound (c - 1) := by
  refine ⟨onePair c (c - 1 + Qbound (c - 1)), fun x _ => ?_, rfl, rfl⟩
  exact Reduction.terminal (Qbound (c - 1)) 0 hc (Nat.le_refl _) (Nat.zero_le _)
    (jetData_sharp (c - 1))

/-! ## The refined table in closed form, and its attainment for every `c` -/

/-- The first entry `c - 1 + Q*(c-1)` of (5) with the refined bound of the rounding note. -/
def Dq (c : Nat) : Nat := c - 1 + Qbound (c - 1)

theorem Dq_values : [Dq 0, Dq 1, Dq 2, Dq 3, Dq 4, Dq 5, Dq 6, Dq 7] =
    [0, 0, 1, 2, 4, 61, 6831, 2776591] := by
  decide

theorem S_le_P {m : Nat} (hm : 3 ≤ m) : ∀ k, 1 ≤ k → S m k ≤ P m k
  | 0, h => absurd h (by decide)
  | 1, _ => by
    show 0 + 1 ≤ 1 * pairs m
    have := pairs_ge_three hm
    omega
  | k + 2, _ => by
    have ih := S_le_P hm (k + 1) (by omega)
    have hR := R_ge_three hm (k + 2) (by omega)
    have h : P m (k + 1) * 2 ≤ P m (k + 1) * R m (k + 2) := Nat.mul_le_mul_left _ (by omega)
    show S m (k + 1) + P m (k + 1) ≤ P m (k + 1) * R m (k + 2)
    omega

theorem one_le_S {m : Nat} (hm : 2 ≤ m) : ∀ k, 1 ≤ k → 1 ≤ S m k
  | 0, h => absurd h (by decide)
  | k + 1, _ => by
    have := P_pos hm k
    show 1 ≤ S m k + P m k
    omega

/-- The last factor with room: `m² + 2 ≤ 1 + 2^(m-3) (C(m,2) - 1)` for `m = j + 5 ≥ 5`. -/
theorem sq_add_two_le_R_last (j : Nat) :
    (j + 5) * (j + 5) + 2 ≤ 1 + 2 ^ (j + 2) * (pairs (j + 5) - 1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have e1 : 2 ^ (j + 1 + 2) = 2 * 2 ^ (j + 2) := by
      rw [show j + 1 + 2 = (j + 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have e2 : pairs (j + 1 + 5) = pairs (j + 5) + (j + 5) := rfl
    have e3 : (j + 1 + 5) * (j + 1 + 5) = (j + 5 + 1) * (j + 5 + 1) := rfl
    rw [e1, e2, e3, sq_succ]
    have hp : pairs (j + 5) - 1 ≤ pairs (j + 5) + (j + 5) - 1 := by omega
    have h3 : 2 * 2 ^ (j + 2) * (pairs (j + 5) - 1) ≤
        2 * 2 ^ (j + 2) * (pairs (j + 5) + (j + 5) - 1) := Nat.mul_le_mul_left _ hp
    have h4 : 2 * 2 ^ (j + 2) * (pairs (j + 5) - 1) = 2 * (2 ^ (j + 2) * (pairs (j + 5) - 1)) :=
      Nat.mul_assoc _ _ _
    have h6 : 3 * (j + 5) ≤ (j + 5) * (j + 5) := Nat.mul_le_mul_right _ (by omega)
    omega

/-- **The growth step of the refined table**: `D(c) - 1 ≥ (c-1)² (D(c-1) - 1)` for `c ≥ 6`. -/
theorem Dq_growth (c : Nat) (hc : 6 ≤ c) : 1 + (c - 1) * (c - 1) * (Dq (c - 1) - 1) ≤ Dq c := by
  obtain ⟨j, rfl⟩ : ∃ j, c = j + 6 := ⟨c - 6, by omega⟩
  have e1 : j + 6 - 1 = j + 5 := by omega
  have eP : P (j + 5) (j + 3) = P (j + 5) (j + 2) * R (j + 5) (j + 3) := rfl
  have eS : S (j + 5) (j + 3) = S (j + 5) (j + 2) + P (j + 5) (j + 2) := rfl
  have hq1 : Dq (j + 6) = j + 5 + (P (j + 5) (j + 2) * R (j + 5) (j + 3) -
      (S (j + 5) (j + 2) + P (j + 5) (j + 2) + (j + 3))) := by
    show j + 6 - 1 + Qstar (j + 6 - 1) (j + 6 - 1 - 2) = _
    rw [e1, show j + 5 - 2 = j + 3 by omega]
    unfold Qstar
    rw [if_neg (show j + 3 ≠ 0 by omega), show j + 5 - 2 = j + 3 by omega, eP, eS]
  have hq0 : Dq (j + 5) = j + 4 + (P (j + 4) (j + 2) - (S (j + 4) (j + 2) + (j + 2))) := by
    show j + 5 - 1 + Qstar (j + 5 - 1) (j + 5 - 1 - 2) = _
    rw [show j + 5 - 1 = j + 4 by omega, show j + 4 - 2 = j + 2 by omega]
    unfold Qstar
    rw [if_neg (show j + 2 ≠ 0 by omega), show j + 4 - 2 = j + 2 by omega]
  rw [e1]
  have hA : P (j + 4) (j + 2) ≤ P (j + 5) (j + 2) := P_mono_m (by omega) (by omega) (j + 2)
  have hSA : 1 ≤ S (j + 4) (j + 2) := one_le_S (by omega) (j + 2) (by omega)
  have hA1 := pairs_le_P (m := j + 4) (by omega) (j + 2) (by omega)
  have hA2 := pred_le_pairs (j + 4)
  have hS : S (j + 5) (j + 2) ≤ P (j + 5) (j + 2) := S_le_P (by omega) (j + 2) (by omega)
  have hRc : R (j + 5) (j + 3) = 1 + 2 ^ (j + 2) * (pairs (j + 5) - 1) :=
    R_closed (m := j + 5) (by omega) (j + 2)
  have hR : (j + 5) * (j + 5) + 2 ≤ R (j + 5) (j + 3) := by
    rw [hRc]
    exact sq_add_two_le_R_last j
  have hX : Dq (j + 5) - 1 ≤ P (j + 5) (j + 2) := by
    rw [hq0]
    omega
  have m1 : (j + 5) * (j + 5) * (Dq (j + 5) - 1) ≤ (j + 5) * (j + 5) * P (j + 5) (j + 2) :=
    Nat.mul_le_mul_left _ hX
  have m2 : P (j + 5) (j + 2) * ((j + 5) * (j + 5) + 2) ≤
      P (j + 5) (j + 2) * R (j + 5) (j + 3) := Nat.mul_le_mul_left _ hR
  have m3 : P (j + 5) (j + 2) * ((j + 5) * (j + 5) + 2) =
      P (j + 5) (j + 2) * ((j + 5) * (j + 5)) + P (j + 5) (j + 2) * 2 := Nat.mul_add _ _ _
  have m4 : P (j + 5) (j + 2) * ((j + 5) * (j + 5)) = (j + 5) * (j + 5) * P (j + 5) (j + 2) :=
    Nat.mul_comm _ _
  omega

theorem Dq_step (c : Nat) : Dq c ≤ Dq (c + 1) := by
  by_cases hc : 5 ≤ c
  · have g := Dq_growth (c + 1) (by omega)
    have e : c + 1 - 1 = c := by omega
    rw [e] at g
    have : 1 * 1 * (Dq c - 1) ≤ c * c * (Dq c - 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    omega
  · have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

theorem Dq_mono : ∀ a b, a ≤ b → Dq a ≤ Dq b := mono_of_step Dq Dq_step

theorem two_le_Dq (c : Nat) (hc : 3 ≤ c) : 2 ≤ Dq c :=
  Nat.le_trans (by decide : 2 ≤ Dq 3) (Dq_mono 3 c hc)

theorem Dq_split_small : ∀ p < 5, ∀ q < 5, 2 ≤ p → 2 ≤ q → p + q - 1 ≤ 5 →
    Dq p + Dq q ≤ Dq (p + q - 1) := by
  decide

theorem Dq_div_small : ∀ c < 6, ∀ t < 6, 2 ≤ t → t + 1 ≤ c →
    1 + t * t * (Dq (1 + (c - 1) / t) - 1) ≤ Dq c := by
  decide

/-- **The refined table is admissible** for the refined terminal bound `Q*`. -/
theorem Dq_admissible : Admissible Qbound Dq where
  one := by decide
  mono := Dq_mono
  terminal := fun _ _ => Nat.le_refl _
  split := by
    intro p q hp hq
    by_cases hc : p + q - 1 ≤ 5
    · exact Dq_split_small p (by omega) q (by omega) hp hq hc
    · have g := Dq_growth (p + q - 1) (by omega)
      have hpD := Dq_mono p (p + q - 1 - 1) (by omega)
      have hqD := Dq_mono q (p + q - 1 - 1) (by omega)
      have h2 := two_le_Dq (p + q - 1 - 1) (by omega)
      have h25 : 5 * 5 ≤ (p + q - 1 - 1) * (p + q - 1 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h3 := Nat.mul_le_mul_right (Dq (p + q - 1 - 1) - 1) h25
      omega
  divisible := by
    intro c t ht htc
    by_cases hc : c ≤ 5
    · exact Dq_div_small c (by omega) t (by omega) ht htc
    · have g := Dq_growth c (by omega)
      have hq : (c - 1) / t * 2 ≤ c - 1 :=
        Nat.le_trans (Nat.mul_le_mul_left _ ht) (Nat.div_mul_le_self _ _)
      have hD := Dq_mono (1 + (c - 1) / t) (c - 1) (by omega)
      have htt : t * t ≤ (c - 1) * (c - 1) := Nat.mul_le_mul (by omega) (by omega)
      have hm := Nat.mul_le_mul htt (Nat.sub_le_sub_right hD 1)
      omega

/-- **The refined recursion is exactly the first entry**: `degreeBound Qbound c = c - 1 + Q*(c-1)`
    for every `c` (values 0, 1, 2, 4, 61, 6831, 2776591, ...). -/
theorem degreeBound_Qbound_eq (c : Nat) : degreeBound Qbound c = Dq c :=
  degreeBound_eq_of_admissible Dq_admissible (by decide) (fun _ _ => Nat.le_refl _) c

/-- The refined table lies below (5a). -/
theorem Dq_le_D5a (c : Nat) : Dq c ≤ D5a c :=
  Nat.add_le_add_left (Qstar_le_Q1a (c - 1)) _

/-- **Explicit size of the refined table**: `D(c) ≤ 1 + 2^C(c-3,2) · C(c-1,2)^(c-3)` for `c ≥ 3`. -/
theorem Dq_le_explicit (c : Nat) (hc : 3 ≤ c) :
    Dq c ≤ 1 + 2 ^ pairs (c - 3) * pairs (c - 1) ^ (c - 3) :=
  Nat.le_trans (Dq_le_D5a c) (D5a_le_explicit c hc)

/-- **The degree bound of the formal induction is attained for every `c ≥ 2`**: some system
    satisfying every hypothesis of `effective_degree_bound` has an object with base `c` and
    `d_A = degreeBound Qbound c`. So no better bound follows from the formalized interface. -/
theorem degree_bound_attained (c : Nat) (hc : 2 ≤ c) : ∃ I : PairData Unit,
    (∀ x, 1 ≤ I.base x → Reduction I JetData x) ∧ I.base () = c ∧
      I.degA () = degreeBound Qbound c := by
  rw [degreeBound_Qbound_eq c]
  exact terminal_attained c hc

end EffLean
