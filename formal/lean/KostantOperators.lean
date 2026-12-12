import Lean

namespace EhrhartCells.TypeA.Kostant

abbrev Lattice (n : Nat) := Fin n → Int

abbrev Coeff (n : Nat) := Lattice n → Int

def zero : Lattice n := fun _ => 0
def add (u v : Lattice n) : Lattice n := fun i => u i + v i
def neg (u : Lattice n) : Lattice n := fun i => -u i
def sub (u v : Lattice n) : Lattice n := fun i => u i - v i
def multiples (q : Nat) (a : Lattice n) : Lattice n := fun i => (q : Int) * a i

theorem zero_add (v : Lattice n) : add zero v = v := by
  funext i
  simp [add, zero]

theorem add_neg (v : Lattice n) : add v (neg v) = zero := by
  funext i
  simp only [add, neg, zero]
  omega

theorem add_comm (u v : Lattice n) : add u v = add v u := by
  funext i
  exact Int.add_comm _ _

theorem add_assoc (u v w : Lattice n) : add (add u v) w = add u (add v w) := by
  funext i
  exact Int.add_assoc _ _ _

theorem sub_eq_add_neg (u v : Lattice n) : sub u v = add u (neg v) := by
  funext i
  exact Int.sub_eq_add_neg

theorem neg_neg (v : Lattice n) : neg (neg v) = v := by
  funext i
  exact Int.neg_neg _

theorem sub_sub (u v w : Lattice n) : sub (sub u v) w = sub u (add v w) := by
  funext i
  simp only [sub, add]
  omega

theorem sub_multiple_succ (v a : Lattice n) (q : Nat) :
    sub (sub v a) (multiples q a) = sub v (multiples (q + 1) a) := by
  funext i
  simp only [sub, multiples, Int.natCast_succ, Int.add_mul, Int.one_mul]
  omega

structure Grading (n : Nat) where
  height : Lattice n → Int
  add_height : ∀ u v, height (add u v) = height u + height v

theorem Grading.zero_height (g : Grading n) : g.height zero = 0 := by
  have h := g.add_height zero zero
  rw [zero_add] at h
  omega

theorem Grading.neg_height (g : Grading n) (v : Lattice n) : g.height (neg v) = -g.height v := by
  have h := g.add_height v (neg v)
  rw [add_neg, g.zero_height] at h
  omega

theorem Grading.sub_height (g : Grading n) (u v : Lattice n) :
    g.height (sub u v) = g.height u - g.height v := by
  rw [sub_eq_add_neg, g.add_height, g.neg_height, Int.sub_eq_add_neg]

theorem Grading.multiple_height (g : Grading n) (q : Nat) (v : Lattice n) :
    g.height (multiples q v) = (q : Int) * g.height v := by
  induction q with
  | zero =>
    have eq : multiples 0 v = zero := by funext i; simp [multiples, zero]
    rw [eq, g.zero_height]
    simp
  | succ q ih =>
    have eq : multiples (q + 1) v = add (multiples q v) v := by
      funext i
      simp [multiples, add, Int.add_mul]
    rw [eq, g.add_height, ih]
    simp [Int.add_mul]

def VanishesBelow (g : Grading n) (B : Int) (f : Coeff n) : Prop :=
  ∀ v, g.height v < B → f v = 0

def T (a : Lattice n) (f : Coeff n) : Coeff n := fun v => f (sub v a)
def D (a : Lattice n) (f : Coeff n) : Coeff n := fun v => f v - T a f v

theorem T_zero (f : Coeff n) : T zero f = f := by
  funext v
  unfold T
  congr 1
  funext i
  simp [sub, zero]

theorem T_add (a b : Lattice n) (f : Coeff n) : T (add a b) f = T a (T b f) := by
  funext v
  unfold T
  rw [sub_sub]

theorem T_comm (a b : Lattice n) (f : Coeff n) : T a (T b f) = T b (T a f) := by
  rw [← T_add, ← T_add, add_comm]

theorem D_T (a b : Lattice n) (f : Coeff n) : D a (T b f) = T b (D a f) := by
  funext v
  have h := congrFun (T_comm a b f) v
  change T b f v - T a (T b f) v = T b f v - T b (T a f) v
  rw [h]

theorem D_comm (a b : Lattice n) (f : Coeff n) : D a (D b f) = D b (D a f) := by
  funext v
  have h := congrFun (T_comm a b f) v
  change (f v - T b f v) - (T a f v - T a (T b f) v) =
    (f v - T a f v) - (T b f v - T b (T a f) v)
  omega

theorem T_below {g : Grading n} {B : Int} {a : Lattice n} {f : Coeff n}
    (hf : VanishesBelow g B f) : VanishesBelow g (B + g.height a) (T a f) := by
  intro v hv
  apply hf
  rw [g.sub_height]
  omega

theorem D_below {g : Grading n} {B : Int} {a : Lattice n} {f : Coeff n}
    (ha : 0 ≤ g.height a) (hf : VanishesBelow g B f) : VanishesBelow g B (D a f) := by
  intro v hv
  have hshift : g.height (sub v a) < B := by rw [g.sub_height]; omega
  simp [D, T, hf _ hv, hf _ hshift]

def partialSum (a : Lattice n) (f : Coeff n) : Nat → Coeff n
  | 0 => fun _ => 0
  | k + 1 => fun v => f v + partialSum a f k (sub v a)

theorem partialSum_succ_last (a : Lattice n) (f : Coeff n) (k : Nat) (v : Lattice n) :
    partialSum a f (k + 1) v = partialSum a f k v + f (sub v (multiples k a)) := by
  induction k generalizing v with
  | zero =>
    have eq : sub v (multiples 0 a) = v := by funext i; simp [sub, multiples]
    simp [partialSum, eq]
  | succ k ih =>
    change f v + partialSum a f (k + 1) (sub v a) = _
    rw [ih (sub v a), sub_multiple_succ]
    rw [← Int.add_assoc]
    rfl

theorem sum_append (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_assoc]

theorem partialSum_as_list (a : Lattice n) (f : Coeff n) (k : Nat) (v : Lattice n) :
    partialSum a f k v =
      ((List.range k).map (fun q => f (sub v (multiples q a)))).sum := by
  induction k with
  | zero => rfl
  | succ k ih => rw [partialSum_succ_last, ih, List.range_succ, List.map_append, sum_append]; simp

theorem partialSum_stable {g : Grading n} {B : Int} {a : Lattice n} {f : Coeff n}
    (ha : 0 ≤ g.height a) (hf : VanishesBelow g B f) (v : Lattice n) {k l : Nat}
    (hkl : k ≤ l) (hk : g.height (sub v (multiples k a)) < B) :
    partialSum a f l v = partialSum a f k v := by
  induction l with
  | zero =>
    have eq : k = 0 := by omega
    rw [eq]
  | succ l ih =>
    by_cases eq : k = l + 1
    · rw [eq]
    · have hkl' : k ≤ l := by omega
      rw [partialSum_succ_last, ih hkl', hf, Int.add_zero]
      rw [g.sub_height, g.multiple_height] at hk ⊢
      have hm := Int.mul_le_mul_of_nonneg_right (show (k : Int) ≤ l by omega) ha
      omega

theorem partialSum_below {g : Grading n} {B : Int} {a : Lattice n} {f : Coeff n}
    (ha : 0 ≤ g.height a) (hf : VanishesBelow g B f) (k : Nat) :
    VanishesBelow g B (partialSum a f k) := by
  intro v hv
  rw [partialSum_stable ha hf v (Nat.zero_le k)]
  · rfl
  · simpa [g.sub_height, g.multiple_height]

def cutoff (g : Grading n) (B : Int) (v : Lattice n) : Nat :=
  (g.height v - B + 1).toNat

def S (g : Grading n) (B : Int) (a : Lattice n) (f : Coeff n) : Coeff n :=
  fun v => partialSum a f (cutoff g B v) v

theorem cutoff_sufficient {g : Grading n} {a : Lattice n} (ha : 0 < g.height a)
    (B : Int) (v : Lattice n) : g.height (sub v (multiples (cutoff g B v) a)) < B := by
  rw [g.sub_height, g.multiple_height]
  have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ g.height a by omega)
    (Int.ofNat_zero_le (cutoff g B v))
  simp only [Int.mul_one] at h
  have hk : g.height v - B + 1 ≤ (cutoff g B v : Int) := by unfold cutoff; omega
  omega

theorem S_eq_partialSum {g : Grading n} {B : Int} {a : Lattice n} {f : Coeff n}
    (ha : 0 < g.height a) (hf : VanishesBelow g B f) (v : Lattice n) (k : Nat)
    (hk : g.height (sub v (multiples k a)) < B) :
    S g B a f v = partialSum a f k v := by
  unfold S
  rcases Nat.le_total k (cutoff g B v) with h | h
  · exact partialSum_stable (Int.le_of_lt ha) hf v h hk
  · exact (partialSum_stable (Int.le_of_lt ha) hf v h (cutoff_sufficient ha B v)).symm

theorem S_below {g : Grading n} {B : Int} {a : Lattice n} {f : Coeff n}
    (ha : 0 ≤ g.height a) (hf : VanishesBelow g B f) : VanishesBelow g B (S g B a f) :=
  fun v hv => partialSum_below ha hf _ v hv

theorem D_S {g : Grading n} {B : Int} {a : Lattice n} {f : Coeff n}
    (ha : 0 < g.height a) (hf : VanishesBelow g B f) : D a (S g B a f) = f := by
  funext v
  let k := cutoff g B (sub v a)
  have hk := cutoff_sufficient ha B (sub v a)
  have hk' : g.height (sub v (multiples (k + 1) a)) < B := by
    rw [← sub_multiple_succ]
    exact hk
  change S g B a f v - S g B a f (sub v a) = f v
  rw [S_eq_partialSum ha hf v (k + 1) hk', S_eq_partialSum ha hf (sub v a) k hk]
  simp [partialSum]

theorem D_injective_below {g : Grading n} {B : Int} {a : Lattice n} {f h : Coeff n}
    (ha : 0 < g.height a) (hf : VanishesBelow g B f) (hh : VanishesBelow g B h)
    (eq : D a f = D a h) : f = h := by
  have go (k : Nat) (v : Lattice n) (hv : g.height v < B + (k : Int)) : f v = h v := by
    induction k generalizing v with
    | zero =>
      have hv' : g.height v < B := by omega
      rw [hf v hv', hh v hv']
    | succ k ih =>
      have hv' : g.height (sub v a) < B + (k : Int) := by rw [g.sub_height]; omega
      have he := congrFun eq v
      have hr := ih (sub v a) hv'
      simp only [D, T] at he
      omega
  funext v
  exact go (cutoff g B v) v (by unfold cutoff; omega)

theorem S_comm {g : Grading n} {B : Int} {a b : Lattice n} {f : Coeff n}
    (ha : 0 < g.height a) (hb : 0 < g.height b) (hf : VanishesBelow g B f) :
    S g B a (S g B b f) = S g B b (S g B a f) := by
  have ha' := Int.le_of_lt ha
  have hb' := Int.le_of_lt hb
  have left := S_below ha' (S_below hb' hf)
  have right := S_below hb' (S_below ha' hf)
  apply D_injective_below hb left right
  apply D_injective_below ha (D_below hb' left) (D_below hb' right)
  rw [D_comm a b (S g B a _), D_S ha (S_below hb' hf), D_S hb hf,
    D_S hb (S_below ha' hf), D_S ha hf]

end EhrhartCells.TypeA.Kostant
