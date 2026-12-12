import TermLinAlg

/-!
# Terminal case, part 2: lengths of quotients of a finite-dimensional commutative algebra

For an Artin algebra `B` (a finite-dimensional commutative algebra over a field) effective §1.5
uses three facts about the lengths `ℓ(B/J) = dim B - dim J` of quotients by ideals:

* **monotonicity**: `J ⊆ J'` gives `ℓ(B/J') ≤ ℓ(B/J)` (`colen_anti`);
* the **two-ideal exact sequence** `0 → B/(I∩J) → B/I ⊕ B/J → B/(I+J) → 0`, i.e.
  `ℓ(B/(I∩J)) + ℓ(B/(I+J)) = ℓ(B/I) + ℓ(B/J)` (`colen_grassmann`);
* **subadditivity for products**: multiplication by `u` maps `B/(v)` onto `(u)/(uv)` with
  cokernel `B/(u)`, so `ℓ(B/(uv)) ≤ ℓ(B/(u)) + ℓ(B/(v))` (`colen_sup_mul`), relative to any
  ideal `J` (that is, in `B/J`), and by induction for products of `n` factors (`colen_prod_le`).

All three are proved here from the linear-algebra kernel, for an arbitrary field. The quotient
`B = A/J0` of effective §1.5 is handled inside `A` by working with ideals containing `J0`.
`chain_lengths` then produces exactly the lengths `L_j, M_j, I_j` of the proof of (4c), with all
the identities and inequalities the numerical certificate `EffLean.JetLengths` asks for.
-/

namespace TermLin

/-- A commutative algebra over `K` (with unit), by its axioms. -/
class LAlg (K : Type) (A : Type) [LField K] extends LVec K A, Mul A where
  one : A
  mul_assoc : ∀ x y z : A, x * y * z = x * (y * z)
  mul_comm : ∀ x y : A, x * y = y * x
  one_mul : ∀ x : A, one * x = x
  mul_add : ∀ x y z : A, x * (y + z) = x * y + x * z
  mul_smul_right : ∀ (a : K) (x y : A), x * smul a y = smul a (x * y)

section Bot

variable {K : Type} [LField K] {V : Type} [LVec K V]

/-- The zero subspace. -/
def Sub.bot : Sub K V where
  mem x := x = 0
  zero_mem := rfl
  add_mem x y hx hy := by
    show x + y = 0
    rw [hx, hy, LVec.zero_add (K := K)]
  smul_mem a x hx := by
    show a • x = 0
    rw [hx, v_smul_zero]

/-- Length of the quotient by a subspace (its codimension). -/
noncomputable def colen [FinDim K V] (J : Sub K V) : Nat := dim (Sub.top : Sub K V) - dim J

theorem colen_anti [FinDim K V] {J J' : Sub K V} (h : ∀ x, J.mem x → J'.mem x) :
    colen J' ≤ colen J := by
  have h1 := dim_mono h
  unfold colen
  omega

theorem colen_congr [FinDim K V] {J J' : Sub K V} (h : ∀ x, J.mem x ↔ J'.mem x) :
    colen J = colen J' := by
  unfold colen; rw [dim_congr h]

theorem colen_le_top [FinDim K V] (J : Sub K V) : colen J ≤ dim (Sub.top : Sub K V) := by
  unfold colen; omega

/-- The two-ideal exact sequence, as an identity of lengths. -/
theorem colen_grassmann [FinDim K V] (X Y : Sub K V) :
    colen (X.inf Y) + colen (X.sup Y) = colen X + colen Y := by
  have g := grassmann X Y
  have t1 := dim_le_top (X.inf Y)
  have t2 := dim_le_top (X.sup Y)
  have t3 := dim_le_top X
  have t4 := dim_le_top Y
  unfold colen
  omega

theorem colen_bot_sup [FinDim K V] (X : Sub K V) : colen ((Sub.bot : Sub K V).sup X) = colen X := by
  apply colen_congr
  intro x
  constructor
  · intro hx
    obtain ⟨y, z, hy, hz, rfl⟩ := hx
    have hy' : y = 0 := hy
    rw [hy', LVec.zero_add (K := K)]
    exact hz
  · intro hx
    exact ⟨0, x, rfl, hx, (LVec.zero_add (K := K) x).symm⟩

end Bot

section Alg

variable {K : Type} [LField K] {A : Type} [LAlg K A]

theorem a_mul_zero (x : A) : x * (0 : A) = 0 := by
  have h : x * (0 : A) + x * (0 : A) = x * (0 : A) + 0 := by
    rw [← LAlg.mul_add (K := K), LVec.zero_add (K := K), v_add_zero (K := K)]
  exact v_add_left_cancel (K := K) h

/-- Multiplication by `u`, a linear map. -/
def mulMap (K : Type) {A : Type} [LField K] [LAlg K A] (u : A) : LinMap K A where
  toFun x := u * x
  map_add x y := LAlg.mul_add (K := K) u x y
  map_smul a x := LAlg.mul_smul_right a u x

/-- `J` is an ideal. -/
def IsIdeal (J : Sub K A) : Prop := ∀ x y : A, J.mem y → J.mem (x * y)

/-- The principal ideal `(u) = u·A`, the image of multiplication by `u`. -/
def princ (K : Type) {A : Type} [LField K] [LAlg K A] (u : A) : Sub K A :=
  (Sub.top : Sub K A).image (mulMap K u)

theorem princ_mul (u y : A) : (princ K u).mem (u * y) := ⟨y, trivial, rfl⟩

theorem isIdeal_bot : IsIdeal (Sub.bot : Sub K A) := by
  intro x y hy
  show x * y = 0
  rw [show y = 0 from hy, a_mul_zero (K := K)]

theorem isIdeal_princ (u : A) : IsIdeal (princ K u) := by
  intro x y hy
  obtain ⟨z, _, rfl⟩ := hy
  refine ⟨x * z, trivial, ?_⟩
  show x * (u * z) = u * (x * z)
  rw [← LAlg.mul_assoc (K := K), LAlg.mul_comm (K := K) x u, LAlg.mul_assoc (K := K)]

theorem isIdeal_sup {X Y : Sub K A} (hX : IsIdeal X) (hY : IsIdeal Y) : IsIdeal (X.sup Y) := by
  intro x y hy
  obtain ⟨a, b, ha, hb, rfl⟩ := hy
  exact ⟨x * a, x * b, hX x a ha, hY x b hb, LAlg.mul_add (K := K) x a b⟩

/-- The unit ideal: `J + (1)` is everything, so its quotient has length `0`. -/
theorem colen_sup_one [FinDim K A] (J : Sub K A) :
    colen (J.sup (princ K (LAlg.one (K := K)))) = 0 := by
  have h : ∀ x : A, (J.sup (princ K (LAlg.one (K := K)))).mem x := fun x =>
    ⟨0, LAlg.one (K := K) * x, J.zero_mem, princ_mul _ x, by
      rw [LAlg.one_mul (K := K), LVec.zero_add (K := K)]⟩
  have h1 := dim_mono (W := (Sub.top : Sub K A)) (W' := J.sup (princ K (LAlg.one (K := K))))
    (fun x _ => h x)
  have h2 := dim_le_top (J.sup (princ K (LAlg.one (K := K))))
  unfold colen
  omega

/-- **Subadditivity of quotient lengths for products**, relative to an ideal `J`:
    `ℓ(B/(uv)) ≤ ℓ(B/(u)) + ℓ(B/(v))` in `B = A/J`. Multiplication by `u` maps `J + (v)` into
    `J + (uv)`, and the image bound applies to it. -/
theorem colen_sup_mul [FinDim K A] {J : Sub K A} (hJ : IsIdeal J) (u v : A) :
    colen (J.sup (princ K (u * v))) ≤ colen (J.sup (princ K u)) + colen (J.sup (princ K v)) := by
  have hb := image_bound J (mulMap K u) (X := J.sup (princ K v)) (Y := Sub.top)
    (fun _ _ => trivial)
  have hsub : ∀ x, (J.sup ((J.sup (princ K v)).image (mulMap K u))).mem x →
      (J.sup (princ K (u * v))).mem x := by
    intro x hx
    obtain ⟨j, w, hj, ⟨z, ⟨j', w', hj', ⟨y, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hx
    refine ⟨j + u * j', (u * v) * y, J.add_mem _ _ hj (hJ u j' hj'), princ_mul _ y, ?_⟩
    show j + u * (j' + v * y) = j + u * j' + u * v * y
    rw [LAlg.mul_add (K := K), LAlg.mul_assoc (K := K), LVec.add_assoc (K := K)]
  have hm := dim_mono hsub
  have t1 := dim_le_top (J.sup (princ K (u * v)))
  have t2 := dim_le_top (J.sup (princ K u))
  have t3 := dim_le_top (J.sup (princ K v))
  have e : dim (J.sup ((Sub.top : Sub K A).image (mulMap K u))) = dim (J.sup (princ K u)) := rfl
  unfold colen
  omega

/-- The product `u 0 * u 1 * ⋯ * u (j-1)`. -/
def prodF (K : Type) {A : Type} [LField K] [LAlg K A] (u : Nat → A) : Nat → A
  | 0 => LAlg.one (K := K)
  | j + 1 => prodF K u j * u j

/-- `Σ_{i<n} f i`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_const (f : Nat → Nat) (c : Nat) : ∀ n, (∀ i, i < n → f i = c) → sumTo f n = n * c
  | 0, _ => by simp [sumTo]
  | n + 1, h => by
    show sumTo f n + f n = (n + 1) * c
    rw [sumTo_const f c n (fun i hi => h i (by omega)), h n (by omega), Nat.succ_mul]

/-- Subadditivity over a product of `j` factors, relative to an ideal `J`. -/
theorem colen_prod_le [FinDim K A] {J : Sub K A} (hJ : IsIdeal J) (u : Nat → A) :
    ∀ j, colen (J.sup (princ K (prodF K u j))) ≤ sumTo (fun i => colen (J.sup (princ K (u i)))) j
  | 0 => by
    show colen (J.sup (princ K (LAlg.one (K := K)))) ≤ 0
    exact Nat.le_of_eq (colen_sup_one J)
  | j + 1 => by
    have h := colen_sup_mul hJ (prodF K u j) (u j)
    have ih := colen_prod_le hJ u j
    show colen (J.sup (princ K (prodF K u j * u j))) ≤
      sumTo (fun i => colen (J.sup (princ K (u i)))) j + colen (J.sup (princ K (u j)))
    omega

/-- **(4b) input**: a product of `n` elements, each of quotient length `b₁`, has quotient
    length at most `n·b₁`. -/
theorem product_colen_le [FinDim K A] (u : Nat → A) (n b1 : Nat)
    (h : ∀ i, i < n → colen (princ K (u i)) = b1) : colen (princ K (prodF K u n)) ≤ n * b1 := by
  have hp := colen_prod_le (isIdeal_bot (K := K) (A := A)) u n
  rw [colen_bot_sup] at hp
  have hs : sumTo (fun i => colen ((Sub.bot : Sub K A).sup (princ K (u i)))) n = n * b1 :=
    sumTo_const _ b1 n (fun i hi => by rw [colen_bot_sup]; exact h i hi)
  omega

/-- **The lengths in the proof of (4c).** Let `J0` be an ideal (the `k-1` general members, so
    `B = A/J0`) and `u 0, …, u (s-1)` elements whose singletons give length `bk` and whose
    pairs give length `bk1` on `B`. With `L_j = ℓ(B/(u₁⋯u_j))`, `I_j = ℓ(B/((u₁⋯u_{j-1}) ∩ (u_j)))`
    and `M_j = ℓ(B/(u₁⋯u_{j-1}, u_j))`: `L₀ = 0`, `I_j ≤ L_j` (surjection), `I_j + M_j = L_{j-1} + bk`
    (two-ideal exact sequence), `M_j ≤ (j-1)·bk1` (subadditivity in `B/(u_j)`) and
    `L_s ≤ ℓ(B)`. -/
theorem chain_lengths [FinDim K A] {J0 : Sub K A} (hJ0 : IsIdeal J0) (u : Nat → A)
    (s bk bk1 : Nat)
    (hsing : ∀ i, i < s → colen (J0.sup (princ K (u i))) = bk)
    (hpair : ∀ i i', i < i' → i' < s →
      colen ((J0.sup (princ K (u i'))).sup (princ K (u i))) = bk1) :
    ∃ L M I : Nat → Nat, L 0 = 0 ∧
      (∀ j, 1 ≤ j → j ≤ s → I j ≤ L j ∧ I j + M j = L (j - 1) + bk ∧ M j ≤ (j - 1) * bk1) ∧
      L s ≤ colen J0 := by
  refine ⟨fun j => colen (J0.sup (princ K (prodF K u j))),
    fun j => colen ((J0.sup (princ K (prodF K u (j - 1)))).sup (J0.sup (princ K (u (j - 1))))),
    fun j => colen ((J0.sup (princ K (prodF K u (j - 1)))).inf (J0.sup (princ K (u (j - 1))))),
    colen_sup_one J0, ?_, ?_⟩
  · intro j hj1 hjs
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    refine ⟨?_, ?_, ?_⟩
    · -- I_j ≤ L_j: (u₁⋯u_j) ⊆ (u₁⋯u_{j-1}) ∩ (u_j)
      apply colen_anti
      intro x hx
      obtain ⟨a, w, ha, ⟨y, _, rfl⟩, rfl⟩ := hx
      refine ⟨⟨a, prodF K u j' * (u j' * y), ha, princ_mul _ _, ?_⟩,
        ⟨a, u j' * (prodF K u j' * y), ha, princ_mul _ _, ?_⟩⟩
      · show a + prodF K u j' * u j' * y = a + prodF K u j' * (u j' * y)
        rw [LAlg.mul_assoc (K := K)]
      · show a + prodF K u j' * u j' * y = a + u j' * (prodF K u j' * y)
        rw [LAlg.mul_comm (K := K) (prodF K u j') (u j'), LAlg.mul_assoc (K := K)]
    · -- two-ideal exact sequence
      rw [colen_grassmann, hsing j' (by omega)]
    · -- M_j ≤ (j-1)·bk1, by subadditivity in B/(u_j)
      have hcongr : colen ((J0.sup (princ K (prodF K u j'))).sup (J0.sup (princ K (u j')))) =
          colen ((J0.sup (princ K (u j'))).sup (princ K (prodF K u j'))) := by
        apply colen_congr
        intro x
        constructor
        · intro hx
          obtain ⟨y, z, ⟨a, p, ha, hp, rfl⟩, ⟨a', q, ha', hq, rfl⟩, rfl⟩ := hx
          refine ⟨(a + a') + q, p, ⟨a + a', q, J0.add_mem _ _ ha ha', hq, rfl⟩, hp, ?_⟩
          rw [v_add_add_add_comm (K := K), LVec.add_comm (K := K) p q,
            ← LVec.add_assoc (K := K)]
        · intro hx
          obtain ⟨y, p, ⟨a, q, ha, hq, rfl⟩, hp, rfl⟩ := hx
          refine ⟨0 + p, a + q, ⟨0, p, J0.zero_mem, hp, rfl⟩, ⟨a, q, ha, hq, rfl⟩, ?_⟩
          rw [LVec.zero_add (K := K), LVec.add_comm (K := K) (a + q) p]
      rw [hcongr]
      have hJ' : IsIdeal (J0.sup (princ K (u j'))) := isIdeal_sup hJ0 (isIdeal_princ _)
      have hle := colen_prod_le hJ' u j'
      have hs : sumTo (fun i => colen ((J0.sup (princ K (u j'))).sup (princ K (u i)))) j' =
          j' * bk1 := sumTo_const _ bk1 j' (fun i hi => hpair i j' hi (by omega))
      omega
  · show colen (J0.sup (princ K (prodF K u s))) ≤ colen J0
    exact colen_anti (fun x hx => ⟨x, 0, hx, (princ K _).zero_mem, (v_add_zero (K := K) x).symm⟩)

end Alg

end TermLin
