import InteriorSide

/-!
Quantitative cost of a feasible cut at the first interior scale and
thereafter. Losing k degrees excludes at least 2k integral hives per
fibre. A single cut inequality violated by an interior point gives a
stronger statement, with a term counting all such interior points.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays GeneralLR
open GrowthBary (RelInterior FlatFixing)
open PolynomialGrowth
open LeanCycles (GrowthDegree)
variable {n k d j : Nat} {b : PartitionBoundary n}

namespace Shift
open GrowthBary (InSpan inSpan_mem inSpan_congr inSpan_mono)
variable {b' : PartitionBoundary n} {t : Nat} {A : Height}
  {F : Height → Int} {S : Fiber n (boundaryHeight b) t}

theorem neg_additive (add : Additive F) : Additive (fun v => -F v) := by
  intro u v
  dsimp only
  rw [add]
  omega

theorem affine_below (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d)
    (inner : RelInterior b S) (add : Additive F)
    (inj : ∀ x y : Fiber n (boundaryHeight b) t, F x.val = F y.val → x = y)
    (R : Fiber n (boundaryHeight b) t → Prop) (ws : List Height)
    (span : ∀ x y, R x → R y → InSpan ws (fun p => x.val p - y.val p))
    {xs : List (Fiber n (boundaryHeight b) t)} (all : ∀ y, y ∈ xs) :
    (d : Int) ≤ (xs.map fun y => hit (F y.val < F S.val ∧ ¬R y)).sum + ws.length + 1 := by
  by_cases some : ∃ z, R z
  · obtain ⟨z, hz⟩ := some
    let v := fun p => z.val p - S.val p
    have lifts (x) (hx : R x) : InSpan (v :: ws) (fun p => x.val p - S.val p) := by
      have u : InSpan (v :: ws) (fun p => x.val p - z.val p) :=
        inSpan_mono (fun _ m => inSpan_mem (List.mem_cons_of_mem _ m)) (span x z hx hz)
      refine inSpan_congr (fun p => ?_) (GrowthBary.inSpan_add u (inSpan_mem List.mem_cons_self))
      dsimp only [v]
      omega
    have := below_mod pos degree inner add inj R (v :: ws) lifts all
    rw [List.length_cons] at this
    omega
  · have := below_mod pos degree inner add inj R ws (fun x hx => absurd ⟨x,hx⟩ some) all
    omega

/-- Count a specified nonempty set of interior points strictly separated
    from a cut by an additive functional. The other side may intersect
    the cut in a family of affine dimension j. -/
theorem separated_gap (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d)
    {R P : Fiber n (boundaryHeight b) t → Prop} {N M : Nat}
    (cut : HasCount {x // R x} M) (points : HasCount {x // P x} N)
    (inh : Nonempty {x // P x}) (inside : ∀ x, P x → RelInterior b x)
    (ws : List Height) (span : ∀ x y, R x → R y → InSpan ws (fun p => x.val p - y.val p))
    {G : Height → Int} (lin : Additive G) (order : ∀ x y, P x → R y → G x.val < G y.val) :
    M + 2*d + N ≤ signedStretch b t + ws.length + 1 := by
  obtain ⟨xs, nd, all, len⟩ := count_fiber b t
  obtain ⟨F, add, inj, refine⟩ := refine_order b t G lin
  obtain ⟨lo, hlo⟩ := finite_min points inh (fun x => F x.val.val)
  obtain ⟨hi, hhi⟩ := finite_min points inh (fun x => -F x.val.val)
  have lower := lower_neighbors pos degree (inside _ lo.property) add inj all
  have upper := affine_below pos degree (inside _ hi.property) (neg_additive add)
    (fun x y eq => inj x y (Int.neg_inj.mp eq)) R ws span all
  have out (y) (hy : R y) : ¬P y := fun hp => (Int.lt_irrefl _) (order y y hp hy)
  have total := shell_residue_sum (fun y : Fiber n (boundaryHeight b) t => F y.val)
    P R (F lo.val.val) (F hi.val.val) (hlo hi)
    (fun y hy => ⟨hlo ⟨y, hy⟩, Int.le_of_neg_le_neg (hhi ⟨y, hy⟩)⟩) out xs
  have lowEq (y : Fiber n (boundaryHeight b) t) :
      hit (F y.val < F lo.val.val ∧ ¬R y) = hit (F y.val < F lo.val.val) := by
    exact hit_congr ⟨And.left, fun lt => ⟨lt, fun h =>
      Int.lt_irrefl _ (Int.lt_trans lt (refine _ _ (order _ _ lo.property h)))⟩⟩
  rw [sum_map_congr _ lowEq, ← count_hits nd all points, ← count_hits nd all cut, len] at total
  omega

theorem kept_gap (pos : 1 ≤ signedStretch b 1) (degree : ExactDegree b d)
    (inner : RelInterior b S) {R : Fiber n (boundaryHeight b) t → Prop} {M : Nat}
    (cut : HasCount {x // R x} M) (ws : List Height)
    (span : ∀ x, R x → InSpan ws (fun p => x.val p - S.val p)) :
    M + 2*d ≤ signedStretch b t + 2*ws.length := by
  obtain ⟨xs, nd, all, len⟩ := count_fiber b t
  obtain ⟨F, add, inj⟩ := separate_fiber b t
  have lower := below_mod pos degree inner add inj R ws span all
  have upper := below_mod pos degree inner (neg_additive add)
    (fun x y eq => inj x y (Int.neg_inj.mp eq)) R ws span all
  have total := shell_residue_sum (fun y : Fiber n (boundaryHeight b) t => F y.val)
    (fun _ => False) R (F S.val) (F S.val) (Int.le_refl _) (fun _ h => False.elim h)
    (fun _ _ h => h) xs
  have eq : hit False = 0 := hit_neg id
  rw [← count_hits nd all cut, len, eq, sum_map_zero] at total
  omega

/-- If one cut inequality separates a group of relatively interior hives,
    the price includes that group's size and the dimension of the cut. -/
theorem violated_gap (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    (pos' : 1 ≤ signedStretch b' 1) (degree : ExactDegree b d)
    (growth : GrowthDegree (signedStretch b') j)
    {P : Fiber n (boundaryHeight b) t → Prop} {N : Nat}
    (points : HasCount {x // P x} N) (inh : Nonempty {x // P x})
    (inside : ∀ x, P x → RelInterior b x)
    {e : Segment} (dom : DomainRhombus (Inside n) e)
    (miss : ∀ x, P x → rh x.val e < (t : Int)*rh A e) :
    signedStretch b' t + 2*d + N ≤ signedStretch b t + j + 1 := by
  obtain ⟨ws, len, span⟩ := displacement_basis pos' growth
  have bound := separated_gap (Nat.le_trans pos' (subcount ok rim 1)) degree
    (section_count ok rim t) points inh inside ws
    (fun _ _ hx hy => span _ (section_diff ok rim hx hy))
    (G := fun v => rh v e) (fun a c => GrowthBary.rh_add a c e)
    (fun x _ hx hy => Int.lt_of_lt_of_le (miss x hx) (hy e dom))
  omega

/-- Losing any interior point has a stronger cost than losing boundary
    points alone. This holds for every scale at which it happens. -/
theorem missed_interior (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    (pos' : 1 ≤ signedStretch b' 1) (degree : ExactDegree b d)
    (growth : GrowthDegree (signedStretch b') j)
    (inner : RelInterior b S) (miss : ¬Holds (n := n) A t S.val) :
    signedStretch b' t + 2*d ≤ signedStretch b t + j := by
  obtain ⟨e, dom, lt⟩ : ∃ e, DomainRhombus (Inside n) e ∧ rh S.val e < (t : Int)*rh A e := by
    apply Classical.byContradiction
    intro no
    exact miss (fun e dom => Int.le_of_not_gt fun h => no ⟨e, dom, h⟩)
  have count : HasCount {x : Fiber n (boundaryHeight b) t // x = S} 1 :=
    singleton ⟨S, rfl⟩ (fun x => Subtype.ext x.property)
  have bound := violated_gap ok rim pos' degree growth count ⟨⟨S, rfl⟩⟩
    (fun x h => h.symm ▸ inner) dom (fun x h => h.symm ▸ lt)
  omega

/-- Every lost degree costs two points in every fibre starting at the
    first interior scale, independent of rank and of all boundary parts. -/
theorem gap (ok : Feasible n A) (rim : HasPartitionBoundary (rimMinus b A) b')
    (pos' : 1 ≤ signedStretch b' 1) (degree : ExactDegree b d)
    (growth : GrowthDegree (signedStretch b') j) (fix : FlatFixing b t) :
    signedStretch b' t + 2*d ≤ signedStretch b t + 2*j := by
  obtain ⟨S, inner⟩ := GrowthBary.relInterior_of_flatFixing fix
  by_cases hx : Holds (n := n) A t S.val
  · obtain ⟨ws, len, span⟩ := displacement_basis pos' growth
    have bound := kept_gap (Nat.le_trans pos' (subcount ok rim 1)) degree inner
      (section_count ok rim t) ws (fun _ h => span _ (section_diff ok rim h hx))
    omega
  · have bound := missed_interior ok rim pos' degree growth inner hx
    omega

end Shift
end InteriorLR

#print axioms InteriorLR.Shift.separated_gap
#print axioms InteriorLR.Shift.violated_gap
#print axioms InteriorLR.Shift.missed_interior
#print axioms InteriorLR.Shift.gap
