import InteriorLocal
import InteriorSamples

/-!
Repeatedly infer a missing label from three known corners of a forced
rhombus, or by a difference constant on the interior-scale fibre.
These are finite local tests. The resulting bound is independent of
the ambient rank and of the scale used to read the forced equalities.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Half

variable {r : Nat}

def Tied (b : PartitionBoundary n) (r : Nat) (p q : Pt) : Prop :=
  ∀ X Y : Fiber n (boundaryHeight b) r, X.val p - X.val q = Y.val p - Y.val q

theorem tied_all (fix : FlatFixing b r) {p q : Pt} (tied : Tied b r p q) (t : Nat) :
    Tied b t p q := by
  obtain ⟨S, X, flat, secure⟩ := fix
  obtain ⟨xs, _, all, _⟩ := count_fiber b r
  let ws := GrowthBary.gens r X.val (xs.map Subtype.val)
  have gen : ∀ v ∈ ws, v p = v q := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨W, _, rfl⟩ := List.mem_map.mp hw
    have eq := tied W (GrowthBary.scaleHive r X)
    change W.val p - W.val q = (r : Int) * X.val p - (r : Int) * X.val q at eq
    dsimp only
    omega
  have linear (ys : List Height) (a : Nat → Int) (same : ∀ v ∈ ys, v p = v q) :
      GrowthBary.comb ys a p = GrowthBary.comb ys a q := by
    induction ys generalizing a with
    | nil => rfl
    | cons v ys ih =>
      rw [GrowthBary.comb, GrowthBary.comb, same v List.mem_cons_self,
        ih _ (fun w h => same w (List.mem_cons_of_mem _ h))]
  have point (Y : Fiber n (boundaryHeight b) t) :
      Y.val p - (t : Int)*X.val p = Y.val q - (t : Int)*X.val q := by
    obtain ⟨m, hm, a, eq⟩ := GrowthBary.flat_fixing_span S X flat secure xs all t Y
    exact Int.eq_of_mul_eq_mul_left hm ((eq p).trans ((linear ws a gen).trans (eq q).symm))
  intro Y Z
  have := point Y
  have := point Z
  omega

/-- Starting with the rim, locally mobile patches and E, close under
    known differences and the equations of the forced flat rhombi. -/
inductive Known (b : PartitionBoundary n) {r : Nat}
    (S : Fiber n (boundaryHeight b) r) (E : List Pt) : Pt → Prop where
  | rim {p} : ¬ Interior n p → Known b S E p
  | extra {p} : p ∈ E → Known b S E p
  | free {p} : FreeAt b p → Known b S E p
  | clear {p} : Exposed b p → Known b S E p
  | tied {p q} : Tied b r p q → Known b S E q → Known b S E p
  | src {e} : DomainRhombus (Inside n) e → rh S.val e = 0 →
      Known b S E e.dst → Known b S E e.tips.1 → Known b S E e.tips.2 → Known b S E e.src
  | dst {e} : DomainRhombus (Inside n) e → rh S.val e = 0 →
      Known b S E e.src → Known b S E e.tips.1 → Known b S E e.tips.2 → Known b S E e.dst
  | tip₁ {e} : DomainRhombus (Inside n) e → rh S.val e = 0 →
      Known b S E e.src → Known b S E e.dst → Known b S E e.tips.2 → Known b S E e.tips.1
  | tip₂ {e} : DomainRhombus (Inside n) e → rh S.val e = 0 →
      Known b S E e.src → Known b S E e.dst → Known b S E e.tips.1 → Known b S E e.tips.2

variable {E : List Pt} {S : Fiber n (boundaryHeight b) r}

theorem agrees (pos : 1 ≤ signedStretch b 1) (inner : RelInterior b S)
    {t : Nat} {Y Z : Fiber n (boundaryHeight b) t}
    (given : ∀ p ∈ E, Y.val p = Z.val p)
    (free : ∀ p, FreeAt b p → Y.val p = Z.val p)
    (clear : ∀ p, Exposed b p → Y.val p = Z.val p)
    {p : Pt} (known : Known b S E p) : Y.val p = Z.val p := by
  obtain ⟨X⟩ := LeanCycles.base_hive (count_fiber b 1) pos
  have fix := GrowthBary.flatFixing_of_relInterior inner X
  induction known with
  | rim out => rw [Y.property.2 _ out, Z.property.2 _ out]
  | extra h => exact given _ h
  | free h => exact free _ h
  | clear h => exact clear _ h
  | tied h _ ih =>
    have := tied_all fix h t Y Z
    omega
  | src dom flat _ _ _ a b c | dst dom flat _ _ _ a b c |
    tip₁ dom flat _ _ _ a b c | tip₂ dom flat _ _ _ a b c =>
    have y := inner _ dom flat t Y
    have z := inner _ dom flat t Z
    simp only [rh, slack] at y z
    omega

/-- A rank-free linear growth bound using locally chosen base pairs and
    an arbitrary set of exceptional sites. No bound on r is assumed. -/
theorem local_growth (pos : 1 ≤ signedStretch b 1) (inner : RelInterior b S)
    (full : ∀ p, Known b S E p) :
    GrowthDegree (signedStretch b) (7 * (signedStretch b 1 - 1) + E.length) := by
  obtain ⟨qs, size, includeFree⟩ := free_sites pos
  have length (xs : List Pt) : (xs.flatMap star).length = 7 * xs.length := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, show (star p).length = 7 by rfl]
      omega
  let ps := qs.flatMap star ++ E
  have bound : ps.length ≤ 7 * (signedStretch b 1 - 1) + E.length := by
    rw [show ps = _ from rfl, List.length_append, length]
    omega
  apply LeanCycles.growth_mono bound
  apply growth_of_sites pos
  intro t Y Z same
  have localEq (p q : Pt) (near : q = p ∨ Adj p q) (free : FreeAt b q) : Y.val p = Z.val p :=
    same p (List.mem_append.mpr (.inl
      (List.mem_flatMap.mpr ⟨q, includeFree q free, star_member near⟩)))
  apply Subtype.ext
  funext p
  refine agrees pos inner (fun z hz => same z (List.mem_append.mpr (.inr hz)))
    (fun z free => localEq z z (.inl rfl) free) ?_ (full p)
  intro z exposure
  obtain ⟨q, near, free⟩ := exposed_free exposure
  exact localEq z q near free

/-- The extra sites need only be bounded as a function of c for the
    finite list to be shared by all ranks and all interior scales. -/
theorem local_laws (c a : Nat) (hc : 1 ≤ c) (base : signedStretch b 1 = c)
    (inner : RelInterior b S) (full : ∀ p, Known b S E p) (size : E.length ≤ a) :
    ∃ F ∈ Samples.candidates c (7 * (c-1) + a) 1, ∀ t, signedStretch b t = F t := by
  have bound := local_growth (by omega : 1 ≤ signedStretch b 1) inner full
  rw [base] at bound
  exact Samples.candidates_cover base hc (LeanCycles.growth_mono (Nat.add_le_add_left size _) bound)
    (Nat.le_refl _) (fun _ h _ => h)

end Half
end InteriorLR

#print axioms InteriorLR.Half.tied_all
#print axioms InteriorLR.Half.local_growth
#print axioms InteriorLR.Half.local_laws
