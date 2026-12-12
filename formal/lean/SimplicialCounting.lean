import EhrhartPartitions
import KostantWeakCompositions
import EhrhartResiduesAll

namespace EhrhartCells.Simplicial

open HiveEhrhart HiveDichotomy.LR
open PolynomialGrowth
open TypeA.Kostant (weakCount weakInt factorial rising)

abbrev Weights (r : Nat) := Fin r → Nat

def sumFin [Add α] [Zero α] {r : Nat} (w : Fin r → α) : α :=
  (List.ofFn w).sum

@[simp] theorem sumFin_zero [Add α] [Zero α] (w : Fin 0 → α) :
    sumFin w = 0 := rfl

theorem sumFin_succ [Add α] [Zero α] {r : Nat} (w : Fin (r + 1) → α) :
    sumFin w = w 0 + sumFin (fun i : Fin r => w i.succ) := by
  simp only [sumFin, List.ofFn_succ, List.sum_cons]

theorem sumFin_nat_add {r : Nat} (u v : Weights r) :
    sumFin (fun i => u i + v i) = sumFin u + sumFin v := by
  induction r with
  | zero => simp
  | succ r ih => simp only [sumFin_succ, ih]; ac_rfl

theorem sumFin_nat_mul {r : Nat} (m : Nat) (u : Weights r) :
    sumFin (fun i => m * u i) = m * sumFin u := by
  induction r with
  | zero => simp
  | succ r ih => simp only [sumFin_succ, ih, Nat.mul_add]

theorem sumFin_nat_le {r : Nat} {u v : Weights r} (le : ∀ i, u i ≤ v i) :
    sumFin u ≤ sumFin v := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [sumFin_succ]
    exact Nat.add_le_add (le 0) (ih (fun i => le i.succ))

theorem sumFin_nat_lt_at {r : Nat} {u v : Weights r} (le : ∀ i, u i ≤ v i)
    (strict : ∃ j, u j < v j) : sumFin u < sumFin v := by
  induction r with
  | zero => obtain ⟨j, _⟩ := strict; exact Fin.elim0 j
  | succ r ih =>
    obtain ⟨j, hj⟩ := strict
    simp only [sumFin_succ]
    refine Fin.cases ?_ (fun i => ?_) j hj
    · exact fun hz => Nat.add_lt_add_of_lt_of_le hz (sumFin_nat_le (fun i => le i.succ))
    · exact fun hi => Nat.add_lt_add_of_le_of_lt (le 0) (ih (fun j => le j.succ) ⟨i, hi⟩)

theorem sumFin_const_nat (r m : Nat) : sumFin (fun _ : Fin r => m) = m * r := by
  induction r with
  | zero => simp
  | succ r ih => rw [sumFin_succ, ih, Nat.mul_succ, Nat.add_comm]

theorem sumFin_int_add {r : Nat} (u v : Fin r → Int) :
    sumFin (fun i => u i + v i) = sumFin u + sumFin v := by
  induction r with
  | zero => simp
  | succ r ih => simp only [sumFin_succ, ih]; ac_rfl

theorem sumFin_int_mul {r : Nat} (m : Int) (u : Fin r → Int) :
    sumFin (fun i => m * u i) = m * sumFin u := by
  induction r with
  | zero => simp
  | succ r ih => simp only [sumFin_succ, ih, Int.mul_add]

theorem sumFin_int_nonneg {r : Nat} {u : Fin r → Int} (nonneg : ∀ i, 0 ≤ u i) :
    0 ≤ sumFin u := by
  induction r with
  | zero => simp
  | succ r ih => rw [sumFin_succ]; exact Int.add_nonneg (nonneg 0) (ih (fun i => nonneg i.succ))

theorem sumFin_cast {r : Nat} (u : Weights r) :
    ((sumFin u : Nat) : Int) = sumFin (fun i => (u i : Int)) := by
  induction r with
  | zero => simp
  | succ r ih => simp only [sumFin_succ, Int.natCast_add, ih]

/-- Number of extensions of each entry of a duplicateless finite list. -/
theorem count_sigma_of_list {α : Type} {β : α → Type}
    {xs : List α} (distinct : xs.Nodup) (complete : ∀ a : α, a ∈ xs)
    (sizes : α → Nat) (counts : ∀ a, HasCount (β a) (sizes a)) :
    HasCount (Sigma β) (xs.map sizes).sum := by
  classical
  let entries (a : α) : List (β a) := Classical.choose (counts a)
  have spec (a : α) := Classical.choose_spec (counts a)
  let embed (a : α) : β a → Sigma β := Sigma.mk a
  refine ⟨xs.flatMap (fun a => (entries a).map (embed a)), ?_, ?_, ?_⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨?_, ?_⟩
    · exact fun a _ => List.pairwise_map.mpr ((spec a).1.imp (fun ne eq => ne (by
        cases eq
        rfl)))
    · apply distinct.imp
      intro a b ne x hx y hy eq
      obtain ⟨xi, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨yi, _, rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Sigma.fst eq)
  · rintro ⟨a, x⟩
    exact List.mem_flatMap.mpr ⟨a, complete a, List.mem_map.mpr ⟨x, (spec a).2.1 x, rfl⟩⟩
  · rw [List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro a _
    exact (List.length_map _).trans (spec a).2.2

private def compositions : (k : Nat) → Nat → List (Weights (k + 1))
  | 0, q => [fun _ => q]
  | k + 1, q => (List.range (q + 1)).flatMap fun used =>
      (compositions k used).map fun rest => Fin.cases (q - used) rest

private theorem compositions_mem (k q : Nat) (u : Weights (k + 1)) :
    u ∈ compositions k q ↔ sumFin u = q := by
  induction k generalizing q with
  | zero =>
    simp only [compositions, List.mem_singleton, sumFin_succ, sumFin_zero, Nat.add_zero]
    constructor
    · exact fun eq => congrFun eq 0
    · intro atZero
      funext i
      refine Fin.cases atZero (fun j => Fin.elim0 j) i
  | succ k ih =>
    rw [compositions, List.mem_flatMap, sumFin_succ]
    constructor
    · rintro ⟨used, hu, mem⟩
      obtain ⟨rest, hr, rfl⟩ := List.mem_map.mp mem
      have usedLe := List.mem_range.mp hu
      have totalRest := (ih used rest).mp hr
      change q - used + sumFin rest = q
      omega
    · intro total
      let rest (i : Fin (k + 1)) := u i.succ
      let used := sumFin rest
      refine ⟨used, List.mem_range.mpr (by change u 0 + used = q at total; omega),
        List.mem_map.mpr ⟨rest, (ih used rest).mpr rfl, ?_⟩⟩
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      change q - used = u 0
      change u 0 + used = q at total
      omega

private theorem compositions_nodup (k q : Nat) : (compositions k q).Nodup := by
  induction k generalizing q with
  | zero => simp [compositions]
  | succ k ih =>
    rw [compositions]
    apply List.pairwise_flatMap.mpr
    refine ⟨?_, ?_⟩
    · intro used _
      exact List.pairwise_map.mpr ((ih used).imp (fun ne eq => ne (funext fun i =>
        congrFun eq i.succ)))
    · apply (List.nodup_range).imp
      intro used used' ne x hx y hy eq
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
      have same : u = v := funext fun i => congrFun eq i.succ
      rw [← (compositions_mem k used u).mp hu, ← (compositions_mem k used' v).mp hv, same] at ne
      exact ne rfl

private theorem compositions_length (k q : Nat) : (compositions k q).length = weakCount k q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [compositions, List.length_flatMap, TypeA.Kostant.weakCount]
    congr 1
    apply List.map_congr_left
    intro used _
    simp only [List.length_map, ih]

theorem count_compositions (k q : Nat) :
    HasCount {u : Weights (k + 1) // sumFin u = q} (weakCount k q) := by
  rw [← compositions_length]
  exact count_of_list (compositions_nodup k q) (compositions_mem k q)

end EhrhartCells.Simplicial
