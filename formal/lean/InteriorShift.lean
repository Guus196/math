import InteriorSites

/-!
Subtraction of a fixed integral hive pattern cuts out another genuine LR
fibre. A strictly larger realisable slack on the support of the pattern
preserves the growth degree. Strict loss at the base then leads to induction
on the multiplicity. The auxiliary rim need not be normalized at the origin.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Shift

variable {b' : PartitionBoundary n} {s t : Nat} {A : Height}

def rimMinus (b : PartitionBoundary n) (A : Height) : Height :=
  fun p => boundaryHeight b p - A p

def Holds (A : Height) (t : Nat) (Y : Height) : Prop :=
  ∀ e, DomainRhombus (Inside n) e → (t : Int)*rh A e ≤ rh Y e

abbrev Section (b : PartitionBoundary n) (A : Height) (t : Nat) :=
  {Y : Fiber n (boundaryHeight b) t // Holds (n := n) A t Y.val}

def restore (ok : Feasible n A) (V : Fiber n (rimMinus b A) t) : Section b A t := by
  let W := fun p => V.val p + (t : Int)*A p
  have above : Holds (n := n) A t W := by
    intro e dom
    dsimp only [W]
    rw [GrowthBary.rh_add, GrowthBary.rh_smul]
    have := V.property.1 e dom
    omega
  refine ⟨⟨W, fun e dom => Int.le_trans (Int.mul_nonneg (by omega) (ok e dom)) (above e dom), ?_⟩,
    above⟩
  intro p out
  dsimp only [W]
  rw [V.property.2 p out, scaled, rimMinus, Int.mul_sub, scaled]
  omega

def sectionEquiv (ok : Feasible n A) (t : Nat) :
    Bijection (Fiber n (rimMinus b A) t) (Section b A t) where
  map := restore ok
  injective := by
    intro U V eq
    apply Subtype.ext
    funext p
    have same := congrArg (fun Z : Section b A t => Z.val.val p) eq
    change U.val p + (t : Int)*A p = V.val p + (t : Int)*A p at same
    omega
  surjective := by
    intro Y
    let V : Fiber n (rimMinus b A) t := ⟨fun p => Y.val.val p - (t : Int)*A p,
      fun e dom => by
        rw [GrowthBary.rh_sub, GrowthBary.rh_smul]
        have := Y.property e dom
        omega,
      fun p out => by simp only [Y.val.property.2 p out, scaled, rimMinus, Int.mul_sub]⟩
    refine ⟨V, Subtype.ext (Subtype.ext (funext fun p => ?_))⟩
    change Y.val.val p - (t : Int)*A p + (t : Int)*A p = Y.val.val p
    omega

theorem section_count (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    (t : Nat) : HasCount (Section b A t) (signedStretch b' t) :=
  (sectionEquiv ok t).count ((littlewood_richardson_hives rim).hiveCount t)

theorem subcount (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    (t : Nat) : signedStretch b' t ≤ signedStretch b t :=
  AllCPositivity.count_le_of_injection Subtype.val (fun _ _ h => Subtype.ext h)
    (section_count ok rim t) (count_fiber b t)

theorem count_option {α : Type} {a : Nat} (count : HasCount α a) :
    HasCount (Option α) (a+1) := by
  obtain ⟨xs, nd, all, rfl⟩ := count
  refine ⟨none :: xs.map some, List.nodup_cons.mpr ⟨by simp, ?_⟩, ?_, by simp⟩
  · exact List.pairwise_map.mpr (nd.imp (fun ne eq => ne (Option.some.inj eq)))
  · intro y
    cases y with
    | none => exact List.mem_cons_self
    | some y => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, all y, rfl⟩)

theorem strict_subcount {α : Type} {P : α → Prop} {a b : Nat}
    (cut : HasCount {x // P x} a) (whole : HasCount α b) {x : α} (out : ¬P x) : a < b := by
  let f : Option {x // P x} → α
    | none => x
    | some z => z.val
  refine AllCPositivity.count_le_of_injection f ?_ (count_option cut) whole
  rintro (_ | y) (_ | z) same
  · rfl
  · exact absurd ((show x = z.val from same).symm ▸ z.property) out
  · exact absurd ((show y.val = x from same) ▸ y.property) out
  · exact congrArg some (Subtype.ext same)

theorem strict_loss (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    {X : Fiber n (boundaryHeight b) t} (out : ¬Holds (n := n) A t X.val) :
    signedStretch b' t < signedStretch b t :=
  strict_subcount (section_count ok rim t) (count_fiber b t) (x := X) out

/-- At scale (s+1)t the smaller boundary carries a translated copy of
    the original scale-t fibre. The witness may occur at any scale s. -/
theorem transfer (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    (Y : Fiber n (boundaryHeight b) s) (margin : Holds (n := n) A (s+1) Y.val)
    (t : Nat) : signedStretch b t ≤ signedStretch b' (t + t*s) := by
  let f (X : Fiber n (boundaryHeight b) t) : Section b A (t+t*s) :=
    ⟨GrowthBary.addFiber X (dilate t Y), fun e dom => by
      change ((t+t*s : Nat) : Int)*rh A e ≤
        rh (fun p => X.val p + (t : Int)*Y.val p) e
      rw [GrowthBary.rh_add, GrowthBary.rh_smul,
        show t+t*s = t*(s+1) by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm],
        Int.natCast_mul, Int.mul_assoc]
      have := Int.mul_le_mul_of_nonneg_left (margin e dom) (Int.ofNat_nonneg t)
      have := X.property.1 e dom
      omega⟩
  refine AllCPositivity.count_le_of_injection f ?_ (count_fiber b t) (section_count ok rim _)
  intro X Z same
  apply Subtype.ext
  funext p
  have h := congrArg (fun W : Section b A (t+t*s) => W.val.val p) same
  change X.val p + (t : Int)*Y.val p = Z.val p + (t : Int)*Y.val p at h
  omega

theorem degree_iff (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    (Y : Fiber n (boundaryHeight b) s) (margin : Holds (n := n) A (s+1) Y.val) (d : Nat) :
    GrowthDegree (signedStretch b) d ↔ GrowthDegree (signedStretch b') d := by
  constructor
  · rintro ⟨C, M, growth⟩
    exact ⟨C, M, fun t ht => Nat.le_trans (subcount ok rim t) (growth t ht)⟩
  · rintro ⟨C, M, growth⟩
    refine ⟨C * (s+1)^d, M, fun t ht => ?_⟩
    have le := Nat.le_trans (transfer ok rim Y margin t) (growth (t+t*s) (by omega))
    rw [show t+t*s = (s+1)*t by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm s, Nat.add_comm],
      Nat.mul_pow, ← Nat.mul_assoc] at le
    exact le

theorem exact_degree (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    (Y : Fiber n (boundaryHeight b) s) (margin : Holds (n := n) A (s+1) Y.val)
    (degree : ExactDegree b d) : ExactDegree b' d :=
  ⟨(degree_iff ok rim Y margin _).mp degree.1,
    fun j h => degree.2 j ((degree_iff ok rim Y margin j).mpr h)⟩

end Shift
end InteriorLR

#print axioms InteriorLR.Shift.section_count
#print axioms InteriorLR.Shift.strict_loss
#print axioms InteriorLR.Shift.transfer
#print axioms InteriorLR.Shift.degree_iff
#print axioms InteriorLR.Shift.exact_degree
