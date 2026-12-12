import PolyBound
import GrowthSteps

namespace RankSharp
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open GeneralLR EhrhartCells EhrhartCells.Poly LeanCycles

def ramp (rank offset : Nat) : Partition rank where
  part index := 2 * (offset + rank - 2 * index.val - 1)
  decreasing left right order := by
    change left.val ≤ right.val at order
    omega

theorem ramp_part {rank offset : Nat} (large : rank ≤ offset) (index : Fin rank) :
    ((ramp rank offset).part index : Int) = 2 * ((offset : Int) + rank - 2 * index.val - 1) := by
  have within := index.isLt
  simp only [ramp]
  omega

theorem ramp_size {rank offset : Nat} (large : rank ≤ offset) :
    (ramp rank offset).size = 2 * (rank : Int) * offset := by
  have prefixSum (count : Nat) (within : count ≤ rank) :
      Primitive.total count (ramp rank offset).atIndex =
        2 * (count : Int) * ((offset : Int) + rank - count) := by
    induction count with
    | zero => simp [Primitive.total]
    | succ count previous =>
      have lt : count < rank := by omega
      rw [Primitive.total, previous (by omega)]
      have entry : (ramp rank offset).atIndex count =
          2 * ((offset : Int) + rank - 2 * count - 1) := by
        rw [Partition.atIndex, dif_pos lt]
        exact ramp_part large ⟨count, lt⟩
      rw [entry]
      simp only [Int.natCast_succ, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,
        Int.mul_one, Int.one_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega
  rw [Partition.size, prefixSum rank (Nat.le_refl _), Int.add_sub_cancel]

def exampleBoundary (rank : Nat) : PartitionBoundary rank where
  lambda := ramp rank rank
  mu := ramp rank rank
  nu := ramp rank (rank + rank)
  balance := by
    rw [ramp_size (by omega : rank ≤ rank + rank), ramp_size (Nat.le_refl rank),
      Int.natCast_add, Int.mul_add]

def bowl (rank : Nat) (site : Pt) : Int :=
  2 * (((rank : Int) + rank) * site.1 + ((rank : Int) + rank + rank) * site.2 -
    site.1 * site.1 - site.1 * site.2 - site.2 * site.2)

theorem slack_two (rank : Nat) (edge : Segment) : rh (bowl rank) edge = 2 := by
  obtain ⟨⟨row, col⟩, axis⟩ := edge
  cases axis <;>
    simp only [rh, slack, Segment.src, Segment.dst, Segment.tips, neighbor, bowl,
      Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega

theorem bowl_rim (rank : Nat) : HasPartitionBoundary (bowl rank) (exampleBoundary rank) := by
  intro index
  simp only [exampleBoundary, ramp_part (Nat.le_refl rank),
    ramp_part (show rank ≤ rank + rank by omega), diff, rightRimSide, bottomRimSide,
    leftRimSide, eastSide, northSide, diagonal, Segment.src, Segment.dst, neighbor, bowl,
    Int.natCast_add, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_one,
    Int.one_mul, Int.mul_zero, Int.zero_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

def origin (rank : Nat) : Fiber rank (bowl rank) 1 :=
  ⟨bowl rank, fun edge _ => by rw [slack_two]; decide, fun _ _ => by simp [scaled]⟩

theorem example_positive (rank : Nat) : 0 < signedMultiplicity (exampleBoundary rank) := by
  have count : HasCount (Fiber rank (bowl rank) 1) (signedStretch (exampleBoundary rank) 1) :=
    (littlewood_richardson_hives (bowl_rim rank)).hiveCount 1
  rw [AllCPositivity.stretch_at_one] at count
  obtain ⟨points, _, allPts, size⟩ := count
  rw [← size]
  exact List.length_pos_of_mem (allPts (origin rank))

def point (index : Nat × Nat) : Pt :=
  ((index.1 : Int) - index.2, (index.2 : Int) + 1)

theorem index_inside {limit : Nat} {index : Nat × Nat} (member : index ∈ freeIndex limit) :
    index.2 < index.1 ∧ index.1 < limit := by
  induction limit with
  | zero => simp [freeIndex] at member
  | succ limit previous =>
    simp only [freeIndex, List.mem_append, List.mem_map, List.mem_range] at member
    rcases member with old | ⟨col, smaller, rfl⟩
    · have := previous old
      omega
    · exact ⟨smaller, Nat.lt_succ_self _⟩

theorem distinct_indices (limit : Nat) : (freeIndex limit).Nodup := by
  induction limit with
  | zero => exact List.nodup_nil
  | succ limit previous =>
    rw [freeIndex]
    refine List.pairwise_append.mpr ⟨previous, ?_, ?_⟩
    · exact List.pairwise_map.mpr (List.nodup_range.imp (fun ne eq => ne (Prod.mk.inj eq).2))
    · intro old member fresh added same
      have before := index_inside member
      obtain ⟨col, _, rfl⟩ := List.mem_map.mp added
      subst old
      exact Nat.lt_irrefl _ before.2

def sites (rank : Nat) := (freeIndex (rank - 1)).map point

theorem sites_distinct (rank : Nat) : (sites rank).Nodup := by
  apply List.pairwise_map.mpr
  apply (distinct_indices (rank - 1)).imp
  intro first second different same
  apply different
  change point first = point second at same
  simp only [point, Prod.mk.injEq] at same
  exact Prod.ext (by omega) (by omega)

theorem sites_inside (rank : Nat) (site : Pt) (member : site ∈ sites rank) :
    Interior rank site := by
  obtain ⟨index, inside, rfl⟩ := List.mem_map.mp member
  have := index_inside inside
  simp only [point, Interior]
  omega

def digit (scale : Nat) : List Pt → List Nat → Pt → Int
  | [], _, _ => 0
  | _, [], _ => 0
  | site :: rest, value :: more, query =>
    if query = site then (min value scale : Nat) else digit scale rest more query

theorem digit_bound (scale : Nat) (query : Pt) :
    ∀ positions values, 0 ≤ digit scale positions values query ∧
      digit scale positions values query ≤ (scale : Int)
  | [], _ => by simp [digit]
  | _ :: _, [] => by simp [digit]
  | site :: rest, value :: more => by
    simp only [digit]
    split
    · omega
    · exact digit_bound scale query rest more

theorem digit_zero (scale : Nat) (query : Pt) :
    ∀ positions values, query ∉ positions → digit scale positions values query = 0
  | [], _, _ => by simp [digit]
  | _ :: _, [], _ => rfl
  | site :: rest, _ :: more, away => by
    simp only [List.mem_cons, not_or] at away
    rw [digit, if_neg away.1]
    exact digit_zero scale query rest more away.2

theorem digit_inj {scale : Nat} :
    ∀ (positions : List Pt) (first second : List Nat), positions.Nodup →
      first.length = positions.length → second.length = positions.length →
      (∀ value ∈ first, value ≤ scale) → (∀ value ∈ second, value ≤ scale) →
      (∀ query ∈ positions, digit scale positions first query =
        digit scale positions second query) → first = second := by
  intro positions
  induction positions with
  | nil =>
    intro first second _ lenA lenB _ _ _
    simp at lenA lenB
    rw [lenA, lenB]
  | cons site rest previous =>
    intro first second distinct lenA lenB boundA boundB same
    cases first with
    | nil => simp at lenA
    | cons valA tailA =>
      cases second with
      | nil => simp at lenB
      | cons valB tailB =>
        have head := same site List.mem_cons_self
        simp [digit, Nat.min_eq_left (boundA valA List.mem_cons_self),
          Nat.min_eq_left (boundB valB List.mem_cons_self)] at head
        have fresh := List.nodup_cons.mp distinct
        refine List.cons.injEq _ _ _ _ |>.mpr ⟨by omega, ?_⟩
        refine previous tailA tailB fresh.2 (by simpa using lenA) (by simpa using lenB)
          (fun value mem => boundA value (List.mem_cons_of_mem _ mem))
          (fun value mem => boundB value (List.mem_cons_of_mem _ mem)) ?_
        intro query mem
        have different : query ≠ site := fun eq => fresh.1 (eq ▸ mem)
        simpa only [digit, if_neg different] using same query (List.mem_cons_of_mem _ mem)

def grid (rank scale : Nat) (values : List Nat) : Fiber rank (bowl rank) scale :=
  ⟨fun site => (scale : Int) * bowl rank site + digit scale (sites rank) values site,
    fun edge _ => by
      have scaledSlack := congrArg (fun value => (scale : Int) * value) (slack_two rank edge)
      have lo := (digit_bound scale edge.src (sites rank) values).1
      have hi := (digit_bound scale edge.dst (sites rank) values).1
      have tipA := (digit_bound scale edge.tips.1 (sites rank) values).2
      have tipB := (digit_bound scale edge.tips.2 (sites rank) values).2
      simp only [rh, slack, Int.mul_sub, Int.mul_add] at scaledSlack ⊢
      omega,
    fun site outside => by
      have away : site ∉ sites rank := fun member => outside (sites_inside rank site member)
      simp only [digit_zero scale site _ values away, Int.add_zero, scaled]⟩

theorem grid_lower (rank scale : Nat) :
    (scale + 1) ^ tri (rank - 1) ≤ signedStretch (exampleBoundary rank) scale := by
  classical
  have valid (values : List Nat) (member : values ∈ natBox scale (sites rank).length) :
      ∀ value ∈ values, value ≤ scale := by
    intro value mem
    obtain ⟨index, inside, eq⟩ := List.mem_iff_getElem.mp mem
    have le := (mem_natBox member).2 index
    simpa [List.getD, List.getElem?_eq_getElem inside, eq] using le
  have inj : (List.map (grid rank scale) (natBox scale (sites rank).length)).Nodup := by
    refine nodup_map_on (nodup_natBox _ _) ?_
    intro first memberA second memberB eq
    refine digit_inj (sites rank) first second (sites_distinct rank)
      (mem_natBox memberA).1 (mem_natBox memberB).1 (valid first memberA) (valid second memberB) ?_
    intro query _
    exact Int.add_left_cancel (congrFun (congrArg Subtype.val eq) query)
  obtain ⟨allHives, _, cover, len⟩ :=
    (littlewood_richardson_hives (bowl_rim rank)).hiveCount scale
  have bound := nodup_length_le_cover _ allHives inj (fun hive _ => cover hive)
  simpa only [List.length_map, natBox_length, sites, freeIndex_length, len] using bound

theorem sharp_growth (rank degree : Nat) :
    (∃ coeff start : Nat, ∀ scale, start ≤ scale →
      signedStretch (exampleBoundary rank) scale ≤ coeff * scale ^ degree) ↔
      tri (rank - 1) ≤ degree := by
  constructor
  · rintro ⟨coeff, start, upper⟩
    apply Classical.byContradiction
    intro smaller
    let scale := coeff + start + 1
    have pos : 0 < scale := by unfold scale; omega
    have strict : coeff < scale := by unfold scale; omega
    have enough : start ≤ scale := by unfold scale; omega
    have large : coeff * scale ^ degree < coeff * scale ^ degree := by
      calc
        coeff * scale ^ degree < scale * scale ^ degree :=
          Nat.mul_lt_mul_of_pos_right strict (Nat.pow_pos pos)
        _ = scale ^ (degree + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ scale ^ tri (rank - 1) := Nat.pow_le_pow_right pos (by omega)
        _ ≤ (scale + 1) ^ tri (rank - 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ signedStretch (exampleBoundary rank) scale := grid_lower rank scale
        _ ≤ coeff * scale ^ degree := upper scale enough
    exact Nat.lt_irrefl _ large
  · intro order
    refine ⟨(((exampleBoundary rank).nu.atIndex 0).natAbs + 1) ^ tri (rank - 1), 1,
      fun scale pos => ?_⟩
    exact Nat.le_trans (stretch_growth (exampleBoundary rank) scale pos)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos order))

theorem sharp_polynomial (rank degree : Nat) :
    (∃ denominator : Int, 0 < denominator ∧ ∃ coefficients : List Int,
      coefficients.length ≤ degree + 1 ∧
      (∀ scale : Nat, PolynomialGrowth.evaluate coefficients scale =
        denominator * (signedStretch (exampleBoundary rank) scale : Int)) ∧
      PolynomialGrowth.evaluate coefficients 0 = denominator) ↔ tri (rank - 1) ≤ degree :=
  (signed_lr_degree_iff (exampleBoundary rank) (example_positive rank) degree).symm.trans
    (sharp_growth rank degree)

theorem maximal_degree (rank : Nat) :
    ∃ boundary : PartitionBoundary rank, 0 < signedMultiplicity boundary ∧
      (∀ scale, (scale + 1) ^ tri (rank - 1) ≤ signedStretch boundary scale) ∧
      ∀ degree : Nat, (∃ coeff start : Nat, ∀ scale, start ≤ scale →
        signedStretch boundary scale ≤ coeff * scale ^ degree) ↔ tri (rank - 1) ≤ degree :=
  ⟨exampleBoundary rank, example_positive rank, grid_lower rank, sharp_growth rank⟩

end RankSharp

#check @RankSharp.maximal_degree
#print axioms RankSharp.maximal_degree
#check @RankSharp.sharp_polynomial
#print axioms RankSharp.sharp_polynomial
#print axioms RankSharp.bowl_rim
#print axioms RankSharp.slack_two
#print axioms RankSharp.grid_lower
