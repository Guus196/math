import KostantForest
import KostantPivot

namespace EhrhartCells.TypeA.Kostant

def removeEdge (roots : List (Root n)) (a : Root n) : List (Root n) :=
  roots.filter (fun b => decide (b ≠ a))

theorem mem_removeEdge {roots : List (Root n)} {a b : Root n} :
    b ∈ removeEdge roots a ↔ b ∈ roots ∧ b ≠ a := by
  simp [removeEdge]

inductive Reach (roots : List (Root n)) (start : Fin n) : Fin n → Prop where
  | refl : Reach roots start start
  | forward (a : Root n) (mem : a ∈ roots) : Reach roots start a.source → Reach roots start a.sink
  | backward (a : Root n) (mem : a ∈ roots) : Reach roots start a.sink → Reach roots start a.source

/-- Every edge of the undirected support is a bridge. Equal copies in
    the denominator represent the same undirected edge. -/
def ForestSupport (roots : List (Root n)) : Prop :=
  ∀ a ∈ roots, ¬ Reach (removeEdge roots a) a.source a.sink

open Classical in
noncomputable def cutNormal (roots : List (Root n)) (a : Root n) : Lattice n :=
  fun i => if Reach (removeEdge roots a) a.source i then 1 else 0

theorem cutNormal_self (roots : List (Root n)) (forest : ForestSupport roots)
    (a : Root n) (ha : a ∈ roots) : weightedSum (cutNormal roots a) a.vector = 1 := by
  rw [weightedSum_root]
  simp [cutNormal, Reach.refl, forest a ha]

theorem cutNormal_other (roots : List (Root n)) (a b : Root n)
    (hb : b ∈ roots) (hne : b ≠ a) : weightedSum (cutNormal roots a) b.vector = 0 := by
  rw [weightedSum_root]
  have mem := mem_removeEdge.mpr ⟨hb, hne⟩
  have eq : Reach (removeEdge roots a) a.source b.source ↔
      Reach (removeEdge roots a) a.source b.sink :=
    ⟨Reach.forward b mem, Reach.backward b mem⟩
  by_cases h : Reach (removeEdge roots a) a.source b.source
  · simp [cutNormal, h, eq.mp h]
  · have hn : ¬ Reach (removeEdge roots a) a.source b.sink := fun hs => h (eq.mpr hs)
    simp [cutNormal, h, hn]

open Classical in
noncomputable def cutSum (roots : List (Root n)) (a : Root n) (v : Lattice n) : Int :=
  ((List.finRange n).map (fun i =>
    if Reach (removeEdge roots a) a.source i then v i else 0)).sum

theorem cutSum_eq (roots : List (Root n)) (a : Root n) (v : Lattice n) :
    cutSum roots a v = weightedSum (cutNormal roots a) v := by
  unfold cutSum weightedSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases h : Reach (removeEdge roots a) a.source i <;> simp [cutNormal, h]

private theorem edge_mem_expand (blocks : List (CutBlock n)) (b : CutBlock n) (hb : b ∈ blocks) :
    b.edge ∈ expand blocks := by
  induction blocks with
  | nil => simp at hb
  | cons a as ih =>
    rcases List.mem_cons.mp hb with rfl | tail
    · simp [expand]
    · exact List.mem_append.mpr (Or.inr (ih tail))

/-- Every recovered edge flow is a cut sum of the original weight.
    A shift is included by using the shifted weight as the argument. -/
theorem forestFlows_eq_cutSums (roots : List (Root n)) (blocks : List (CutBlock n))
    (cert : CutCertificate blocks)
    (normals : ∀ b ∈ blocks, b.normal = cutNormal roots b.edge ∧ b.edge ∈ roots)
    (v : Lattice n) :
    forestFlows blocks v = blocks.map (fun b => cutSum roots b.edge v) := by
  induction blocks generalizing v with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨sep, tail⟩ := cert
    obtain ⟨norm, hroot⟩ := normals b (by simp)
    have tailNormals (c : CutBlock n) (hc : c ∈ bs) := normals c (List.mem_cons_of_mem _ hc)
    have head : b.flow v = cutSum roots b.edge v := by
      rw [CutBlock.flow, norm, cutSum_eq]
    simp only [forestFlows, List.map_cons, head, ih tail tailNormals]
    apply congrArg (List.cons (cutSum roots b.edge v))
    apply List.map_congr_left
    intro c hc
    have ne : b.edge ≠ c.edge := by
      intro eq
      have h := sep.2 c.edge (edge_mem_expand bs c hc)
      rw [← eq, sep.1] at h
      contradiction
    rw [cutSum_eq, cutSum_eq, CutBlock.remainder, weightedSum_sub, weightedSum_scale,
      cutNormal_other roots c.edge b.edge hroot ne, Int.mul_zero, Int.sub_zero]

private theorem vector_coordinates (a : Root n) :
    a.vector = sub (coordinateNormal a.source) (coordinateNormal a.sink) := rfl

private theorem sub_chain (a b c : Lattice n) : add (sub a b) (sub b c) = sub a c := by
  funext i
  simp only [add, sub]
  omega

private theorem neg_sub (a b : Lattice n) : neg (sub a b) = sub b a := by
  funext i
  simp only [neg, sub]
  omega

private theorem sub_self (a : Lattice n) : sub a a = zero := by
  funext i
  simp [sub, zero]

theorem walkEnd_append (p : Lattice n) (xs ys : List (OrientedStep n)) :
    walkEnd p (xs ++ ys) = walkEnd (walkEnd p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons s xs ih => exact ih (add p s.weight)

theorem Reach.to_walk {roots : List (Root n)} {i j : Fin n} (reach : Reach roots i j) :
    ∃ steps : List (OrientedStep n),
      (∀ s ∈ steps, s.root ∈ roots) ∧
      ∀ p, walkEnd p steps = add p (sub (coordinateNormal i) (coordinateNormal j)) := by
  induction reach with
  | refl =>
    refine ⟨[], fun _ h => False.elim (List.not_mem_nil h), fun p => ?_⟩
    rw [walkEnd, sub_self, add_comm, zero_add]
  | forward a mem _ ih =>
    obtain ⟨steps, belongs, endAt⟩ := ih
    refine ⟨steps ++ [⟨a, true⟩], ?_, fun p => ?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with previous | last
      · exact belongs s previous
      · obtain rfl := List.mem_singleton.mp last
        exact mem
    · rw [walkEnd_append, endAt]
      change add (add p (sub (coordinateNormal i) (coordinateNormal a.source))) a.vector = _
      rw [vector_coordinates a, add_assoc, sub_chain]
  | backward a mem _ ih =>
    obtain ⟨steps, belongs, endAt⟩ := ih
    refine ⟨steps ++ [⟨a, false⟩], ?_, fun p => ?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with previous | last
      · exact belongs s previous
      · obtain rfl := List.mem_singleton.mp last
        exact mem
    · rw [walkEnd_append, endAt]
      change add (add p (sub (coordinateNormal i) (coordinateNormal a.sink))) (neg a.vector) = _
      rw [vector_coordinates a, neg_sub, add_assoc, sub_chain]

theorem graph_forest_or_signed_cycle (roots : List (Root n)) :
    ForestSupport roots ∨ ∃ c : PivotCycle n, c.present roots := by
  classical
  by_cases forest : ForestSupport roots
  · exact Or.inl forest
  · right
    have cyclic : ∃ a ∈ roots, Reach (removeEdge roots a) a.source a.sink := by
      apply Classical.byContradiction
      intro absent
      exact forest (fun a ha h => absent ⟨a, ha, h⟩)
    obtain ⟨a, ha, reach⟩ := cyclic
    obtain ⟨trail, used, endAt⟩ := reach.to_walk
    let c : PivotCycle n :=
      ⟨⟨a, false⟩, trail, by
        intro h
        obtain ⟨s, hs, eq⟩ := List.mem_map.mp h
        exact (mem_removeEdge.mp (used s hs)).2 eq,
        by
          change walkEnd (add zero (neg a.vector)) trail = zero
          rw [endAt, zero_add, ← vector_coordinates a, add_comm, add_neg]⟩
    exact ⟨c, ha, fun s hs => (mem_removeEdge.mp (used s hs)).1⟩

/-- A forest supplies its actual source-side cut indicator for each
    distinct denominator edge. Every copy is retained in the expansion. -/
theorem graph_forest_has_cut_certificate (roots : List (Root n)) (forest : ForestSupport roots) :
    ∃ blocks : List (CutBlock n), CutCertificate blocks ∧ roots.Perm (expand blocks) ∧
      ∀ b ∈ blocks, b.normal = cutNormal roots b.edge ∧ b.edge ∈ roots := by
  have go (k : Nat) : ∀ remaining : List (Root n), remaining.length = k → remaining ⊆ roots →
      ∃ blocks : List (CutBlock n), CutCertificate blocks ∧ remaining.Perm (expand blocks) ∧
        ∀ b ∈ blocks, b.normal = cutNormal roots b.edge ∧ b.edge ∈ roots := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro remaining hk sub
      cases remaining with
      | nil => exact ⟨[], trivial, List.Perm.nil, fun _ h => False.elim (List.not_mem_nil h)⟩
      | cons a rest =>
        let remaining := a :: rest
        let tail := removeEdge remaining a
        have ha : a ∈ remaining := List.mem_cons_self
        have perm : remaining.Perm (List.replicate (remaining.count a) a ++ tail) :=
          group_occurrences a remaining
        have pos := List.count_pos_iff.mpr ha
        have smaller : tail.length < k := by
          have len := perm.length_eq
          rw [List.length_append, List.length_replicate, hk] at len
          omega
        have inRoots (b : Root n) (hb : b ∈ tail) : b ∈ roots :=
          sub (mem_removeEdge.mp hb).1
        obtain ⟨bs, cb, pb, hb⟩ := ih tail.length smaller tail rfl (fun b => inRoots b)
        let b : CutBlock n := ⟨a, remaining.count a - 1, cutNormal roots a⟩
        have degree : b.degree + 1 = remaining.count a := by
          change remaining.count a - 1 + 1 = _
          omega
        refine ⟨b :: bs, ⟨⟨cutNormal_self roots forest a (sub ha), ?_⟩, cb⟩, ?_, ?_⟩
        · intro e he
          have present : e ∈ tail := pb.symm.subset he
          exact cutNormal_other roots a e (inRoots e present) (mem_removeEdge.mp present).2
        · change remaining.Perm (List.replicate (b.degree + 1) a ++ expand bs)
          rw [degree]
          exact perm.trans (pb.append_left _)
        · intro e he
          rcases List.mem_cons.mp he with rfl | inTail
          · exact ⟨rfl, sub ha⟩
          · exact hb e inTail
  exact go roots.length roots rfl (fun _ h => h)

/-- The two nested reductions end on forest supports. The outer induction
    counts distinct roots, and the fixed-pivot induction counts occurrences. -/
theorem finite_cut_forest_expansion (roots : List (Root n)) :
    ∃ terms : List (Fraction n),
      (∀ t ∈ terms, ForestSupport t.roots ∧ t.roots.length = roots.length) ∧
      ∀ v, coefficient roots v = fractionSum terms v := by
  have go (k : Nat) : ∀ roots : List (Root n), distinctRoots roots = k →
      ∃ terms : List (Fraction n),
        (∀ t ∈ terms, ForestSupport t.roots ∧ t.roots.length = roots.length) ∧
        ∀ v, coefficient roots v = fractionSum terms v := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro roots hk
      rcases graph_forest_or_signed_cycle roots with forest | ⟨cycle, present⟩
      · refine ⟨[⟨1, zero, roots⟩], ?_, fun v => (fractionSum_identity roots v).symm⟩
        intro t ht
        obtain rfl := List.mem_singleton.mp ht
        exact ⟨forest, rfl⟩
      · obtain ⟨ts, p, exp⟩ := cycle.exhaust_strict roots present
        obtain ⟨cs, done, eq⟩ := substitute_fractions ts
          (fun support => ForestSupport support ∧ support.length = roots.length)
          (fun t ht => by
            obtain ⟨len, decrease⟩ := p t ht
            rw [hk] at decrease
            obtain ⟨parts, hparts, hvalue⟩ := ih _ decrease t.roots rfl
            exact ⟨parts, fun u hu => ⟨(hparts u hu).1, (hparts u hu).2.trans len⟩, hvalue⟩)
        exact ⟨cs, done, fun v => (exp v).trans (eq v)⟩
  exact go (distinctRoots roots) roots rfl

end EhrhartCells.TypeA.Kostant
