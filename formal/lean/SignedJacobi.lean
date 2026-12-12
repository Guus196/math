import JacobiTrudi

namespace GeneralLR

open HiveFlowTransport PieriAlgebra PieriPartitions JacobiSeries

variable {R : Type u} [Ring R]

/-- `true` records a negative term. -/
def signed (odd : Bool) (a : R) : R := if odd then 0 - a else a

theorem zero_sub_add (a b : R) : 0 - (a + b) = (0 - a) + (0 - b) := by
  rw [← add_sub_add, zero_add]

theorem add_zero_sub (a b : R) : a + (0 - b) = a - b := by
  have h := add_sub_add a 0 0 b
  simpa only [add_zero, zero_add, sub_zero] using h.symm

@[simp] theorem signed_zero (odd : Bool) : signed odd (0 : R) = 0 := by
  cases odd <;> simp [signed]

theorem signed_toggle (odd : Bool) (a : R) : signed (!odd) a = 0 - signed odd a := by
  cases odd <;> simp [signed, sub_sub_cancel]

theorem signed_add (odd : Bool) (a b : R) :
    signed odd (a + b) = signed odd a + signed odd b := by
  cases odd <;> simp [signed, zero_sub_add]

theorem signed_mul (odd : Bool) (a b : R) : signed odd (a * b) = a * signed odd b := by
  cases odd <;> simp [signed, mul_sub]

theorem signed_xor (a b : Bool) (v : R) : signed (a ^^ b) v = signed a (signed b v) := by
  cases a <;> cases b <;> simp [signed, sub_sub_cancel]

theorem signed_sum (odd : Bool) (l : List α) (f : α → R) :
    signed odd (sum (l.map f)) = sum (l.map fun a => signed odd (f a)) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, sum_cons, signed_add, ih]

theorem nodup_flatMap {f : α → List β} {l : List α} (distinct : l.Nodup)
    (each : ∀ a ∈ l, (f a).Nodup)
    (separate : ∀ a ∈ l, ∀ b ∈ l, ∀ x ∈ f a, x ∈ f b → a = b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    rw [List.flatMap_cons, List.Nodup, List.pairwise_append]
    refine ⟨each a (by simp), ih tail (fun b hb => each b (by simp [hb])) ?_, ?_⟩
    · exact fun b hb c hc x hx hy => separate b (by simp [hb]) c (by simp [hc]) x hx hy
    · intro x hx y hy eq
      subst y
      obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp hy
      exact fresh ((separate a (by simp) b (by simp [hb]) x hx hm) ▸ hb)

theorem perm_eq_of_ordered [DecidableEq α] {rel : α → α → Prop}
    (asymm : ∀ a c, rel a c → ¬rel c a) {xs ys : List α} (p : xs.Perm ys)
    (xOrd : xs.Pairwise rel) (yOrd : ys.Pairwise rel) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.nil_perm.mp p).symm
  | cons a xs ih =>
    cases ys with
    | nil => exact False.elim (List.not_perm_cons_nil p)
    | cons c ys =>
      have ac : a = c := by
        apply Decidable.byContradiction
        intro ne
        have aMem : a ∈ ys := (List.mem_cons.mp (p.mem_iff.mp (by simp))).resolve_left ne
        have cMem : c ∈ xs := (List.mem_cons.mp (p.mem_iff.mpr (by simp))).resolve_left (Ne.symm ne)
        exact asymm a c ((List.pairwise_cons.mp xOrd).1 c cMem) ((List.pairwise_cons.mp yOrd).1 a aMem)
      subst c
      exact congrArg (a :: ·) (ih p.cons_inv xOrd.of_cons yOrd.of_cons)

/-- Select one row, retain the order of the other rows, and record the
parity of the number of skipped rows. -/
def picks : List α → List (α × List α × Bool)
  | [] => []
  | a :: as => (a, as, false) :: (picks as).map (fun (b, bs, odd) => (b, a :: bs, !odd))

/-- Choose the rows in column order. Each selection contributes its Laplace sign. -/
def orders : Nat → List α → List (List α × Bool)
  | 0, [] => [([], false)]
  | 0, _ :: _ => []
  | k + 1, as => (picks as).flatMap fun (a, rest, odd) =>
      (orders k rest).map fun (tail, oddTail) => (a :: tail, odd ^^ oddTail)

private theorem pick_perm {as : List α} {a : α} {rest : List α} {odd : Bool}
    (h : (a, rest, odd) ∈ picks as) : (a :: rest).Perm as := by
  induction as generalizing a rest odd with
  | nil => simp [picks] at h
  | cons b bs ih =>
    simp only [picks, List.mem_cons, List.mem_map] at h
    rcases h with eq | ⟨⟨c, cs, sign⟩, mem, eq⟩
    · cases eq
      exact List.Perm.refl _
    · cases eq
      exact (List.Perm.swap _ _ _).trans ((ih mem).cons _)

theorem order_perm {as path : List α} {k : Nat} {odd : Bool}
    (h : (path, odd) ∈ orders k as) : path.Perm as := by
  induction k generalizing as path odd with
  | zero =>
    cases as with
    | nil => simpa [orders] using congrArg Prod.fst (List.mem_singleton.mp h)
    | cons a as => simp [orders] at h
  | succ k ih =>
    simp only [orders, List.mem_flatMap, List.mem_map] at h
    obtain ⟨⟨a, rest, parity⟩, pick, ⟨tail, tailParity⟩, ord, eq⟩ := h
    cases eq
    exact ((ih ord).cons _).trans (pick_perm pick)

private theorem pick_spec [DecidableEq α] {as : List α} (distinct : as.Nodup) {a : α} :
    a ∈ as ↔ ∃ odd, (a, as.erase a, odd) ∈ picks as := by
  constructor
  · intro mem
    induction as with
    | nil => simp at mem
    | cons b bs ih =>
      by_cases eq : a = b
      · subst b
        exact ⟨false, by simp [picks]⟩
      · have tail : a ∈ bs := (List.mem_cons.mp mem).resolve_left eq
        obtain ⟨odd, h⟩ := ih (List.nodup_cons.mp distinct).2 tail
        refine ⟨!odd, ?_⟩
        rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using Ne.symm eq)]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, h, rfl⟩)
  · rintro ⟨odd, h⟩
    exact (pick_perm h).mem_iff.mp (by simp)

private theorem pick_unique [DecidableEq α] {as : List α} (distinct : as.Nodup)
    {a : α} {rest tail : List α} {odd parity : Bool}
    (h : (a, rest, odd) ∈ picks as) (g : (a, tail, parity) ∈ picks as) :
    rest = tail ∧ odd = parity := by
  induction as generalizing rest tail odd parity with
  | nil => simp [picks] at h
  | cons b bs ih =>
    obtain ⟨fresh, tailDistinct⟩ := List.nodup_cons.mp distinct
    simp only [picks, List.mem_cons, List.mem_map] at h g
    rcases h with eq | ⟨⟨c, cs, s⟩, hc, eq⟩ <;>
      rcases g with eq' | ⟨⟨d, ds, t⟩, hd, eq'⟩ <;> cases eq <;> cases eq'
    · exact ⟨rfl, rfl⟩
    · exact False.elim (fresh ((pick_perm hd).mem_iff.mp (by simp)))
    · exact False.elim (fresh ((pick_perm hc).mem_iff.mp (by simp)))
    · obtain ⟨rfl, rfl⟩ := ih tailDistinct hc hd
      exact ⟨rfl, rfl⟩

private theorem picks_nodup [DecidableEq α] {as : List α} (distinct : as.Nodup) :
    ((picks as).map Prod.fst).Nodup := by
  induction as with
  | nil => simp [picks]
  | cons a as ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    simp only [picks, List.map_cons, List.map_map, List.nodup_cons]
    refine ⟨?_, ih tail⟩
    intro mem
    obtain ⟨⟨b, bs, odd⟩, pick, eq⟩ := List.mem_map.mp mem
    change b = a at eq
    exact fresh ((pick_perm pick).mem_iff.mp (by simp [eq]))

theorem orders_nodup [DecidableEq α] (k : Nat) {as : List α} (distinct : as.Nodup) :
    (orders k as).Nodup := by
  induction k generalizing as with
  | zero => cases as <;> simp [orders]
  | succ k ih =>
    rw [orders]
    have nd : (picks as).Nodup :=
      (picks_nodup distinct).of_map _ (fun _ _ h eq => h (congrArg Prod.fst eq))
    apply nodup_flatMap nd
    · rintro ⟨a, rest, odd⟩ pick
      have tail := (List.nodup_cons.mp ((pick_perm pick).nodup_iff.mpr distinct)).2
      apply (ih tail).map
      rintro ⟨l, s⟩ ⟨l', s'⟩ ne eq
      apply ne
      simp only [Prod.mk.injEq, List.cons.injEq, Prod.fst, Prod.snd] at eq ⊢
      refine ⟨eq.1.2, ?_⟩
      cases odd <;> cases s <;> cases s' <;> simp_all
    · rintro ⟨a, rest, odd⟩ ha ⟨a', rest', odd'⟩ ha' x hx hx'
      obtain ⟨⟨l, s⟩, _, eq⟩ := List.mem_map.mp hx
      obtain ⟨⟨l', s'⟩, _, eq'⟩ := List.mem_map.mp hx'
      have first := congrArg Prod.fst (eq.trans eq'.symm)
      change a :: l = a' :: l' at first
      have same := (List.cons.inj first).1
      subst a'
      obtain ⟨rfl, rfl⟩ := pick_unique distinct ha ha'
      rfl

theorem order_complete [DecidableEq α] {as path : List α} (distinct : as.Nodup)
    (permutation : path.Perm as) : ∃ odd, (path, odd) ∈ orders as.length as := by
  induction path generalizing as with
  | nil =>
    have eq := List.nil_perm.mp permutation
    subst as
    exact ⟨false, by simp [orders]⟩
  | cons a path ih =>
    have mem : a ∈ as := permutation.mem_iff.mp (by simp)
    obtain ⟨odd, pick⟩ := (pick_spec distinct).mp mem
    have rest : path.Perm (as.erase a) := by
      simpa using permutation.erase a
    obtain ⟨tailOdd, ord⟩ := ih (distinct.erase a) rest
    have len : as.length = (as.erase a).length + 1 := by
      have := List.length_erase_of_mem mem
      have := List.length_pos_of_mem mem
      omega
    refine ⟨odd ^^ tailOdd, ?_⟩
    rw [len]
    exact List.mem_flatMap.mpr ⟨_, pick, List.mem_map.mpr ⟨_, ord, rfl⟩⟩

theorem identity_order (as : List α) : (as, false) ∈ orders as.length as := by
  induction as with
  | nil => simp [orders]
  | cons a as ih =>
    exact List.mem_flatMap.mpr ⟨_, List.mem_cons_self, List.mem_map.mpr ⟨_, ih, rfl⟩⟩

theorem order_parity_unique [DecidableEq α] {as path : List α} {k : Nat}
    {odd parity : Bool} (distinct : as.Nodup)
    (h : (path, odd) ∈ orders k as) (g : (path, parity) ∈ orders k as) : odd = parity := by
  induction k generalizing as path odd parity with
  | zero => cases as <;> simp_all [orders]
  | succ k ih =>
    simp only [orders, List.mem_flatMap, List.mem_map] at h g
    obtain ⟨⟨a, rest, sign⟩, pick, ⟨tail, tailSign⟩, ord, eq⟩ := h
    simp only [Prod.fst, Prod.snd] at eq ord
    cases eq
    obtain ⟨⟨b, rest', sign'⟩, pick', ⟨tail', tailSign'⟩, ord', eq⟩ := g
    simp only [Prod.fst, Prod.snd, Prod.mk.injEq, List.cons.injEq] at eq ord'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eq
    obtain ⟨rfl, rfl⟩ := pick_unique distinct pick pick'
    have restDistinct := (List.nodup_cons.mp ((pick_perm pick).nodup_iff.mpr distinct)).2
    rw [ih restDistinct ord ord']

private theorem laplace_picks (u : Column α R) (F : List α → R) (as : List α) :
    laplace u F as = sum ((picks as).map fun (a, rest, odd) => signed odd (u a * F rest)) := by
  induction as generalizing F with
  | nil => rfl
  | cons a as ih =>
    simp only [laplace, picks, List.map_cons, sum_cons, List.map_map, Function.comp_def]
    rw [ih, ← add_zero_sub]
    change u a * F as + signed true (sum _) = _
    rw [signed_sum true]
    congr 1
    apply congrArg sum
    apply List.map_congr_left
    rintro ⟨b, rest, odd⟩ _
    exact (signed_toggle odd _).symm

theorem det_signed_orders {β : Type v} (entry : α → β → R) (cs : List β) (as : List α) :
    det (cs.map fun c a => entry a c) as = sum ((orders cs.length as).map fun (perm, odd) =>
      signed odd (product (List.zipWith entry perm cs))) := by
  induction cs generalizing as with
  | nil => cases as <;> simp [det, orders, signed]
  | cons c cs ih =>
    simp only [List.map_cons, det, laplace_picks, List.length_cons, orders, sum_flatMap]
    congr 1
    apply List.map_congr_left
    rintro ⟨a, rest, odd⟩ _
    simp only [Prod.fst, Prod.snd]
    rw [ih]
    rw [← sum_mul_map (orders cs.length rest) (fun (perm, s) =>
      signed s (product (List.zipWith entry perm cs))) (entry a c), signed_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨tail, tailOdd⟩ _
    change signed odd (entry a c * signed tailOdd (product (List.zipWith entry tail cs))) =
      signed (odd ^^ tailOdd) (entry a c * product (List.zipWith entry tail cs))
    rw [signed_xor, signed_mul tailOdd]

def weight (mu : Partition n) (r c : Fin n) : Int := (mu.part r : Int) - r.val + c.val

def weights (mu : Partition n) (order : List (Fin n)) : List Int :=
  List.zipWith (weight mu) order (rows n)

def determinantOrders (n : Nat) : List (List (Fin n) × Bool) := orders n (rows n)

theorem rows_increasing (n : Nat) : (rows n).Pairwise (fun i j => i.val < j.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j _ _ lt
  simpa [rows] using lt

theorem determinantOrders_nodup (n : Nat) : (determinantOrders n).Nodup :=
  orders_nodup n ((rows_increasing n).imp fun lt eq => (Nat.ne_of_lt lt) (congrArg Fin.val eq))

theorem determinant_identity (n : Nat) : (rows n, false) ∈ determinantOrders n := by
  simpa only [rows, List.length_finRange, determinantOrders] using identity_order (rows n)

theorem determinantOrder_complete {order : List (Fin n)} (h : order.Perm (rows n)) :
    ∃ odd, (order, odd) ∈ determinantOrders n := by
  have distinct := (rows_increasing n).imp (fun lt eq => (Nat.ne_of_lt lt) (congrArg Fin.val eq))
  simpa only [rows, List.length_finRange, determinantOrders] using order_complete distinct h

def oddNat (k : Nat) : Bool := k % 2 == 1

private theorem oddNat_succ (k : Nat) : oddNat (k + 1) = !oddNat k := by
  by_cases h : k % 2 = 1
  · have eq : (k + 1) % 2 = 0 := by omega
    simp [oddNat, h, eq]
  · have eq : (k + 1) % 2 = 1 := by omega
    simp [oddNat, h, eq]

private theorem oddNat_add (a b : Nat) : oddNat (a + b) = (oddNat a ^^ oddNat b) := by
  induction b with
  | zero => rw [Nat.add_zero, show oddNat 0 = false from rfl]; cases oddNat a <;> rfl
  | succ b ih =>
    rw [← Nat.add_assoc, oddNat_succ, ih, oddNat_succ]
    cases oddNat a <;> cases oddNat b <;> rfl

def inversions (key : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => as.countP (fun b => decide (key b < key a)) + inversions key as

private theorem pick_rest_sublist {as : List α} {a : α} {rest : List α} {odd : Bool}
    (h : (a, rest, odd) ∈ picks as) : rest.Sublist as := by
  induction as generalizing a rest odd with
  | nil => simp [picks] at h
  | cons b bs ih =>
    simp only [picks, List.mem_cons, List.mem_map] at h
    rcases h with eq | ⟨⟨c, cs, sign⟩, mem, eq⟩
    · cases eq
      exact List.Sublist.cons _ (List.Sublist.refl _)
    · cases eq
      exact List.Sublist.cons₂ _ (ih mem)

private theorem pick_sign (key : α → Nat) {as : List α}
    (sorted : as.Pairwise fun a b => key a < key b) {a : α} {rest : List α} {odd : Bool}
    (h : (a, rest, odd) ∈ picks as) : odd = oddNat (rest.countP fun b => decide (key b < key a)) := by
  induction as generalizing a rest odd with
  | nil => simp [picks] at h
  | cons b bs ih =>
    obtain ⟨increasing, tail⟩ := List.pairwise_cons.mp sorted
    simp only [picks, List.mem_cons, List.mem_map] at h
    rcases h with eq | ⟨⟨c, cs, sign⟩, mem, eq⟩
    · cases eq
      have zero : bs.countP (fun c => decide (key c < key b)) = 0 :=
        List.countP_eq_zero.mpr (fun c hc => by simp [Nat.not_lt_of_ge (Nat.le_of_lt (increasing c hc))])
      simp [zero, oddNat]
    · cases eq
      have aMem : c ∈ bs := (pick_perm mem).mem_iff.mp (by simp)
      have lt := increasing c aMem
      simp [List.countP_cons, lt, oddNat_succ, ih tail mem]

theorem order_inversion_sign (key : α → Nat) {as order : List α} {k : Nat} {odd : Bool}
    (sorted : as.Pairwise fun a b => key a < key b) (h : (order, odd) ∈ orders k as) :
    odd = oddNat (inversions key order) := by
  induction k generalizing as order odd with
  | zero =>
    cases as with
    | nil =>
      have eq := List.mem_singleton.mp h
      cases eq
      rfl
    | cons a as => simp [orders] at h
  | succ k ih =>
    simp only [orders, List.mem_flatMap, List.mem_map] at h
    obtain ⟨⟨a, rest, sign⟩, pick, ⟨tail, tailSign⟩, ord, eq⟩ := h
    simp only [Prod.fst, Prod.snd] at ord eq
    cases eq
    rw [pick_sign key sorted pick, ih (sorted.sublist (pick_rest_sublist pick)) ord,
      inversions, oddNat_add, (order_perm ord).countP_eq]

theorem determinant_inversion_sign {order : List (Fin n)} {odd : Bool}
    (h : (order, odd) ∈ determinantOrders n) : odd = oddNat (inversions Fin.val order) :=
  order_inversion_sign Fin.val (rows_increasing n) h

private theorem inversions_swap (key : α → Nat) (pre tail : List α) (a b : α) (ne : key a ≠ key b) :
    oddNat (inversions key (pre ++ b :: a :: tail)) =
      !oddNat (inversions key (pre ++ a :: b :: tail)) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, inversions, List.countP_cons]
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · have notGt := Nat.not_lt_of_ge (Nat.le_of_lt lt)
      simp [lt, notGt]
      rw [show (tail.countP (fun x => decide (key x < key b)) + 1) +
        (tail.countP (fun x => decide (key x < key a)) + inversions key tail) =
        tail.countP (fun x => decide (key x < key a)) +
        (tail.countP (fun x => decide (key x < key b)) + inversions key tail) + 1 by omega, oddNat_succ]
    · have notLt := Nat.not_lt_of_ge (Nat.le_of_lt gt)
      simp [gt, notLt]
      rw [show (tail.countP (fun x => decide (key x < key a)) + 1) +
        (tail.countP (fun x => decide (key x < key b)) + inversions key tail) =
        tail.countP (fun x => decide (key x < key b)) +
        (tail.countP (fun x => decide (key x < key a)) + inversions key tail) + 1 by omega, oddNat_succ]
      simp
  | cons c pre ih =>
    simp only [List.cons_append, inversions, oddNat_add]
    rw [(List.Perm.append_left pre (List.Perm.swap a b tail)).countP_eq, ih]
    cases oddNat ((pre ++ a :: b :: tail).countP (fun x => decide (key x < key c))) <;>
      cases oddNat (inversions key (pre ++ a :: b :: tail)) <;> rfl

/-- Swapping adjacent entries in a determinant order toggles its enumerated sign. -/
theorem determinant_adjacent_swap (pre tail : List (Fin n)) (a b : Fin n) (odd : Bool)
    (h : (pre ++ a :: b :: tail, odd) ∈ determinantOrders n) :
    (pre ++ b :: a :: tail, !odd) ∈ determinantOrders n := by
  have perm := order_perm h
  have distinct := perm.nodup_iff.mpr ((rows_increasing n).imp
    fun lt eq => (Nat.ne_of_lt lt) (congrArg Fin.val eq))
  have ne : a.val ≠ b.val := by
    intro eq
    have nd := (List.pairwise_append.mp distinct).2.1
    exact (List.nodup_cons.mp nd).1 (by simp [Fin.ext eq])
  obtain ⟨s, hs⟩ := determinantOrder_complete ((List.Perm.append_left pre (List.Perm.swap a b tail)).trans perm)
  have eq := (determinant_inversion_sign hs).trans ((inversions_swap Fin.val pre tail a b ne).trans
    (congrArg Bool.not (determinant_inversion_sign h).symm))
  exact eq ▸ hs

theorem jacobi_signed_products (x : Fin n → R) (mu : Partition n) :
    JacobiTrudi.jacobiDet x mu = sum ((determinantOrders n).map fun (order, odd) =>
      signed odd (product ((weights mu order).map (completeInt x (rows n))))) := by
  unfold JacobiTrudi.jacobiDet
  rw [det_signed_orders, show (rows n).length = n by simp [rows]]
  congr 1
  apply List.map_congr_left
  rintro ⟨order, odd⟩ _
  change signed odd (product (List.zipWith (JacobiTrudi.entry x mu) order (rows n))) =
    signed odd (product ((weights mu order).map (completeInt x (rows n))))
  rw [weights, List.map_zipWith]
  rfl

end GeneralLR
