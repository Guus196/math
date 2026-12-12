/-!
# Triangular chains inside a rational span (Lean 4.19.0, standard library only)

Vectors are functions `ι → Int`. `comb ws c = Σ_j c_j • ws[j]` and
`InSpan ws u` means `m • u = comb ws c` for some integer `m ≠ 0`, i.e. `u` lies in the
rational span of the list `ws`.

A *triangular chain* (`Tri`, newest element first) is a list of pairs `(e_k, u_k)` such that
every vector is nonzero at its own coordinate `e_k` and vanishes at the coordinates of all
older pairs. The main result `tri_length_le` is the exchange bound

  `Tri chain → (∀ q ∈ chain, InSpan ws q.2) → chain.length ≤ ws.length`.

Proof: project every vector along the newest one, `w ↦ u(e)•w − w(e)•u`. The older chain
stays triangular, the projected generators satisfy a nontrivial relation coming from
`u ∈ span ws`, and one generator can be dropped (`drop_dependent`). Induction.
-/

namespace GrowthBary

/-- `comb ws c i = Σ_j c j * ws[j] i`. -/
def comb {ι : Type} : List (ι → Int) → (Nat → Int) → ι → Int
  | [], _, _ => 0
  | w :: ws, c, i => c 0 * w i + comb ws (fun j => c (j + 1)) i

theorem comb_lin {ι : Type} (a b : Int) :
    ∀ (ws : List (ι → Int)) (c d : Nat → Int) (i : ι),
      comb ws (fun j => a * c j + b * d j) i = a * comb ws c i + b * comb ws d i
  | [], _, _, _ => by simp only [comb]; omega
  | w :: ws, c, d, i => by
      have ih := comb_lin a b ws (fun j => c (j + 1)) (fun j => d (j + 1)) i
      simp only [comb]
      rw [ih]
      simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
      omega

theorem comb_zero_coeffs {ι : Type} :
    ∀ (ws : List (ι → Int)) (c : Nat → Int) (i : ι),
      (∀ j, j < ws.length → c j = 0) → comb ws c i = 0
  | [], _, _, _ => rfl
  | w :: ws, c, i, zero => by
      have h0 : c 0 = 0 := zero 0 (by simp only [List.length_cons]; omega)
      have rest := comb_zero_coeffs ws (fun j => c (j + 1)) i
        (fun j hj => zero (j + 1) (by simp only [List.length_cons]; omega))
      simp only [comb, h0, Int.zero_mul, Int.zero_add]
      exact rest

theorem comb_vanish_at {ι : Type} :
    ∀ (ws : List (ι → Int)) (c : Nat → Int) (i : ι),
      (∀ w ∈ ws, w i = 0) → comb ws c i = 0
  | [], _, _, _ => rfl
  | w :: ws, c, i, zero => by
      have h0 : w i = 0 := zero w List.mem_cons_self
      have rest := comb_vanish_at ws (fun j => c (j + 1)) i
        (fun v hv => zero v (List.mem_cons_of_mem _ hv))
      simp only [comb, h0, Int.mul_zero, Int.zero_add]
      exact rest

/-- Projection along `u` with pivot coordinate `e`: `w ↦ u e • w − w e • u`. -/
def proj {ι : Type} (u : ι → Int) (e : ι) (w : ι → Int) : ι → Int :=
  fun i => u e * w i - w e * u i

theorem comb_proj {ι : Type} (u : ι → Int) (e : ι) :
    ∀ (ws : List (ι → Int)) (c : Nat → Int) (i : ι),
      comb (ws.map (proj u e)) c i = u e * comb ws c i - comb ws c e * u i
  | [], _, _ => by simp only [List.map_nil, comb]; omega
  | w :: ws, c, i => by
      have ih := comb_proj u e ws (fun j => c (j + 1)) i
      simp only [List.map_cons, comb]
      rw [ih]
      simp only [proj, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul]
      simp only [Int.mul_assoc, Int.mul_left_comm (c 0)]
      omega

/-- `u` lies in the rational span of `ws`. -/
def InSpan {ι : Type} (ws : List (ι → Int)) (u : ι → Int) : Prop :=
  ∃ m : Int, m ≠ 0 ∧ ∃ c : Nat → Int, ∀ i, m * u i = comb ws c i

theorem inSpan_congr {ι : Type} {ws : List (ι → Int)} {u v : ι → Int}
    (same : ∀ i, u i = v i) (hu : InSpan ws u) : InSpan ws v := by
  obtain ⟨m, hm, c, hc⟩ := hu
  exact ⟨m, hm, c, fun i => by rw [← same i]; exact hc i⟩

theorem inSpan_zero {ι : Type} (ws : List (ι → Int)) : InSpan ws (fun _ => 0) :=
  ⟨1, by decide, fun _ => 0, fun i => by
    rw [comb_zero_coeffs ws (fun _ => 0) i (fun _ _ => rfl)]
    rfl⟩

theorem inSpan_neg {ι : Type} {ws : List (ι → Int)} {u : ι → Int} (hu : InSpan ws u) :
    InSpan ws (fun i => - u i) := by
  obtain ⟨m, hm, c, hc⟩ := hu
  refine ⟨-m, fun z => hm (by omega), c, fun i => ?_⟩
  rw [Int.neg_mul_neg]
  exact hc i

theorem inSpan_add {ι : Type} {ws : List (ι → Int)} {u v : ι → Int}
    (hu : InSpan ws u) (hv : InSpan ws v) : InSpan ws (fun i => u i + v i) := by
  obtain ⟨m, hm, c, hc⟩ := hu
  obtain ⟨m', hm', c', hc'⟩ := hv
  refine ⟨m * m', Int.mul_ne_zero hm hm', fun j => m' * c j + m * c' j, fun i => ?_⟩
  rw [comb_lin, ← hc i, ← hc' i]
  simp only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm m'] <;> omega

theorem inSpan_sub {ι : Type} {ws : List (ι → Int)} {u v : ι → Int}
    (hu : InSpan ws u) (hv : InSpan ws v) : InSpan ws (fun i => u i - v i) :=
  inSpan_congr (fun _ => (Int.sub_eq_add_neg).symm) (inSpan_add hu (inSpan_neg hv))

theorem inSpan_listSum {ι α : Type} {ws : List (ι → Int)} (f : α → ι → Int) :
    ∀ (l : List α), (∀ a ∈ l, InSpan ws (f a)) →
      InSpan ws (fun i => (l.map fun a => f a i).sum)
  | [], _ => inSpan_congr (fun _ => by simp) (inSpan_zero ws)
  | a :: l, all => by
      have rest := inSpan_listSum f l (fun x hx => all x (List.mem_cons_of_mem _ hx))
      have head := all a List.mem_cons_self
      exact inSpan_congr (fun i => by simp) (inSpan_add head rest)

/-- Coefficient list with a new first entry. -/
def shiftIn (a : Int) (c : Nat → Int) : Nat → Int
  | 0 => a
  | j + 1 => c j

theorem comb_shiftIn {ι : Type} (w : ι → Int) (ws : List (ι → Int)) (a : Int)
    (c : Nat → Int) (i : ι) : comb (w :: ws) (shiftIn a c) i = a * w i + comb ws c i := rfl

theorem inSpan_mem {ι : Type} : ∀ {ws : List (ι → Int)} {w : ι → Int}, w ∈ ws → InSpan ws w
  | [], _, mem => absurd mem List.not_mem_nil
  | v :: ws, w, mem => by
      rcases List.mem_cons.mp mem with rfl | tail
      · refine ⟨1, by decide, shiftIn 1 (fun _ => 0), fun i => ?_⟩
        rw [comb_shiftIn, comb_zero_coeffs ws (fun _ => 0) i (fun _ _ => rfl)]
        omega
      · obtain ⟨m, hm, c, hc⟩ := inSpan_mem tail
        refine ⟨m, hm, shiftIn 0 c, fun i => ?_⟩
        rw [comb_shiftIn, hc i]
        omega

/-- Every combination of `ws` is, after a nonzero scalar, a combination of `ws'`. -/
def Reduces {ι : Type} (ws ws' : List (ι → Int)) : Prop :=
  ∀ c : Nat → Int, ∃ m : Int, m ≠ 0 ∧ ∃ c' : Nat → Int, ∀ i, m * comb ws c i = comb ws' c' i

theorem inSpan_of_reduces {ι : Type} {ws ws' : List (ι → Int)} (red : Reduces ws ws')
    {u : ι → Int} (hu : InSpan ws u) : InSpan ws' u := by
  obtain ⟨m, hm, c, hc⟩ := hu
  obtain ⟨m', hm', c', hc'⟩ := red c
  refine ⟨m' * m, Int.mul_ne_zero hm' hm, c', fun i => ?_⟩
  rw [Int.mul_assoc, hc i, hc' i]

theorem reduces_cons {ι : Type} (w : ι → Int) {ws ws' : List (ι → Int)}
    (red : Reduces ws ws') : Reduces (w :: ws) (w :: ws') := by
  intro c
  obtain ⟨m, hm, c', hc'⟩ := red (fun j => c (j + 1))
  refine ⟨m, hm, shiftIn (m * c 0) c', fun i => ?_⟩
  rw [comb_shiftIn, ← hc' i]
  show m * (c 0 * w i + comb ws (fun j => c (j + 1)) i) =
    m * c 0 * w i + m * comb ws (fun j => c (j + 1)) i
  rw [Int.mul_add, Int.mul_assoc]

theorem reduces_head {ι : Type} {w : ι → Int} {ws : List (ι → Int)} {k : Int} (hk : k ≠ 0)
    {d : Nat → Int} (rel : ∀ i, k * w i + comb ws d i = 0) : Reduces (w :: ws) ws := by
  intro c
  refine ⟨k, hk, fun j => k * c (j + 1) + (-c 0) * d j, fun i => ?_⟩
  rw [comb_lin k (-c 0) ws (fun j => c (j + 1)) d i]
  have r := rel i
  have kw : k * w i = - comb ws d i := by omega
  show k * (c 0 * w i + comb ws (fun j => c (j + 1)) i) =
    k * comb ws (fun j => c (j + 1)) i + -c 0 * comb ws d i
  rw [Int.mul_add, Int.mul_left_comm, kw, Int.mul_neg, Int.neg_mul]
  omega

/-- A nontrivial relation lets one generator be dropped. -/
theorem drop_dependent {ι : Type} :
    ∀ (ws : List (ι → Int)) (κ : Nat → Int), (∀ i, comb ws κ i = 0) →
      (∃ j, j < ws.length ∧ κ j ≠ 0) → ∃ ws', ws'.length + 1 = ws.length ∧ Reduces ws ws'
  | [], _, _, ⟨j, hj, _⟩ => by simp at hj
  | w :: ws, κ, rel, ⟨j, hj, hκ⟩ => by
      by_cases h0 : κ 0 = 0
      · have relTail : ∀ i, comb ws (fun j => κ (j + 1)) i = 0 := by
          intro i
          have this := rel i
          simp only [comb, h0, Int.zero_mul, Int.zero_add] at this
          exact this
        have nz : ∃ j, j < ws.length ∧ κ (j + 1) ≠ 0 := by
          cases j with
          | zero => exact absurd h0 hκ
          | succ j => exact ⟨j, by simp only [List.length_cons] at hj; omega, hκ⟩
        obtain ⟨ws', len, red⟩ := drop_dependent ws (fun j => κ (j + 1)) relTail nz
        exact ⟨w :: ws', by simp only [List.length_cons]; omega, reduces_cons w red⟩
      · exact ⟨ws, by simp only [List.length_cons],
          reduces_head h0 (d := fun j => κ (j + 1)) (fun i => rel i)⟩

theorem inSpan_proj {ι : Type} (u : ι → Int) (e : ι) {ws : List (ι → Int)} {v : ι → Int}
    (hv : InSpan ws v) : InSpan (ws.map (proj u e)) (proj u e v) := by
  obtain ⟨m, hm, c, hc⟩ := hv
  refine ⟨m, hm, c, fun i => ?_⟩
  rw [comb_proj, ← hc i, ← hc e]
  simp only [proj, Int.mul_sub]
  simp only [Int.mul_assoc, Int.mul_left_comm m]

/-- Triangular chains, newest first: the newest vector is nonzero at its own coordinate and
vanishes at the coordinates of all older pairs. -/
def Tri {ι : Type} : List (ι × (ι → Int)) → Prop
  | [] => True
  | q :: rest => Tri rest ∧ q.2 q.1 ≠ 0 ∧ ∀ r ∈ rest, q.2 r.1 = 0

theorem tri_proj {ι : Type} (u : ι → Int) (e : ι) (hue : u e ≠ 0) :
    ∀ rest : List (ι × (ι → Int)), Tri rest → (∀ r ∈ rest, u r.1 = 0) →
      Tri (rest.map fun r => (r.1, proj u e r.2))
  | [], _, _ => trivial
  | q :: rest, tri, van => by
      obtain ⟨triRest, nz, old⟩ := tri
      refine ⟨tri_proj u e hue rest triRest (fun r hr => van r (List.mem_cons_of_mem _ hr)),
        ?_, ?_⟩
      · show u e * q.2 q.1 - q.2 e * u q.1 ≠ 0
        rw [van q List.mem_cons_self, Int.mul_zero, Int.sub_zero]
        exact Int.mul_ne_zero hue nz
      · intro r hr
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
        show u e * q.2 r0.1 - q.2 e * u r0.1 = 0
        rw [old r0 hr0, van r0 (List.mem_cons_of_mem _ hr0), Int.mul_zero, Int.mul_zero,
          Int.sub_zero]

theorem tri_length_le_of {ι : Type} :
    ∀ (k : Nat) (chain : List (ι × (ι → Int))) (ws : List (ι → Int)), chain.length = k →
      Tri chain → (∀ q ∈ chain, InSpan ws q.2) → chain.length ≤ ws.length
  | _, [], _, _, _, _ => Nat.zero_le _
  | 0, _ :: _, _, len, _, _ => by simp at len
  | k + 1, q :: rest, ws, len, tri, span => by
      obtain ⟨triRest, nz, van⟩ := tri
      obtain ⟨m, hm, κ, hκ⟩ := span q List.mem_cons_self
      have dep : ∀ i, comb (ws.map (proj q.2 q.1)) κ i = 0 := by
        intro i
        rw [comb_proj, ← hκ i, ← hκ q.1, Int.mul_left_comm, ← Int.mul_assoc, Int.sub_self]
      have some : ∃ j, j < (ws.map (proj q.2 q.1)).length ∧ κ j ≠ 0 := by
        apply Classical.byContradiction
        intro none
        apply nz
        have zero : comb ws κ q.1 = 0 := comb_zero_coeffs ws κ q.1 (fun j hj => by
          apply Classical.byContradiction
          intro hne
          exact none ⟨j, by rw [List.length_map]; exact hj, hne⟩)
        have this := hκ q.1
        rw [zero] at this
        rcases Int.mul_eq_zero.mp this with h | h
        · exact absurd h hm
        · exact h
      obtain ⟨ws', len', red⟩ := drop_dependent _ κ dep some
      have ih := tri_length_le_of k (rest.map fun r => (r.1, proj q.2 q.1 r.2)) ws'
        (by simp only [List.length_map]; simp only [List.length_cons] at len; omega)
        (tri_proj q.2 q.1 nz rest triRest van)
        (fun r hr => by
          obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
          exact inSpan_of_reduces red (inSpan_proj q.2 q.1 (span r0 (List.mem_cons_of_mem _ hr0))))
      simp only [List.length_map, List.length_cons] at ih len' ⊢
      omega

/-- **Exchange bound.** A triangular chain inside the rational span of `ws` has at most
`ws.length` members. -/
theorem tri_length_le {ι : Type} (chain : List (ι × (ι → Int))) (ws : List (ι → Int))
    (tri : Tri chain) (span : ∀ q ∈ chain, InSpan ws q.2) : chain.length ≤ ws.length :=
  tri_length_le_of chain.length chain ws rfl tri span

/-- Dropping a zero generator: a list containing the zero vector reduces to a shorter one. -/
theorem drop_zero {ι : Type} :
    ∀ (ws : List (ι → Int)), (∃ w ∈ ws, ∀ i, w i = 0) →
      ∃ ws', ws'.length + 1 = ws.length ∧ Reduces ws ws'
  | [], ⟨_, mem, _⟩ => by simp at mem
  | w :: ws, ⟨v, mem, zero⟩ => by
      by_cases hw : ∀ i, w i = 0
      · refine ⟨ws, by simp only [List.length_cons], ?_⟩
        apply reduces_head (k := 1) (by decide) (d := fun _ => 0)
        intro i
        have z := comb_zero_coeffs ws (fun _ => 0) i (fun _ _ => rfl)
        have hwi := hw i
        omega
      · have tail : v ∈ ws := by
          rcases List.mem_cons.mp mem with h | t
          · rw [h] at zero
            exact absurd zero hw
          · exact t
        obtain ⟨ws', len, red⟩ := drop_zero ws ⟨v, tail, zero⟩
        exact ⟨w :: ws', by simp only [List.length_cons]; omega, reduces_cons w red⟩

/-- Vectors in the span of a list that contains the zero vector lie in the span of a list
with one element fewer. -/
theorem span_length_drop_zero {ι : Type} {ws : List (ι → Int)} {z : ι → Int} (mem : z ∈ ws)
    (zero : ∀ i, z i = 0) :
    ∃ ws', ws'.length + 1 = ws.length ∧ ∀ u, InSpan ws u → InSpan ws' u := by
  obtain ⟨ws', len, red⟩ := drop_zero ws ⟨z, mem, zero⟩
  exact ⟨ws', len, fun u hu => inSpan_of_reduces red hu⟩

end GrowthBary

#print axioms GrowthBary.comb_lin
#print axioms GrowthBary.drop_dependent
#print axioms GrowthBary.tri_length_le
#print axioms GrowthBary.span_length_drop_zero
