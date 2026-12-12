import BaryExists
import PolyExact
import HiveSimplicialTriangulation

/-!
Generic integral references for a finite collection of rational hive simplices.
The collection need not be a triangulation. Plane tests remove all pieces
whose homogenized spans are proper, even when their dimensions vary.
-/
namespace InteriorLR
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells EhrhartCells.Poly EhrhartCells.Simplicial HiveLRArrays
open HiveTriangle (combination)

/-- A homogeneous linear subspace, specified by what is needed for avoidance. -/
structure Test where
  holds : Int → Height → Prop
  scale : ∀ {a t : Int} {y : Height}, a ≠ 0 →
    (holds (a * t) (fun p => a * y p) ↔ holds t y)
  add : ∀ {t s : Int} {x y : Height}, holds s y →
    (holds (t + s) (fun p => x p + y p) ↔ holds t x)

variable {n k d : Nat} {h : Height}

def Test.plane (S : HiveSimplex n h k d) : Test where
  holds := S.InPlane
  scale := fun a => S.inPlane_smul_iff a
  add := fun mem => S.inPlane_add_iff mem

def Test.form (L : CoordinateForm) : Test where
  holds := fun t x => L.value t x = 0
  scale := by
    intro a t y nz
    rw [L.value_smul]
    exact ⟨fun eq => (Int.mul_eq_zero.mp eq).resolve_left nz,
      fun eq => by rw [eq, Int.mul_zero]⟩
  add := by
    intro t s x y mem
    rw [L.value_add, mem, Int.add_zero]

def Test.slack (e : Segment) : Test := Test.form (slackForm e)
theorem slack_iff (e : Segment) (t : Int) (y : Height) :
    (Test.slack e).holds t y ↔ rh y e = 0 := by
  change (slackForm e).value t y = 0 ↔ _
  rw [slackForm_value]

def Wide (S : HiveSimplex n h k d) : Prop :=
  ∀ (t : Nat) (y : Fiber n h t), S.InPlane t y.val

theorem Test.walk (T : Test) {s t : Int} {x z : Height} {m l : Nat} (diff : m ≠ l)
    (one : T.holds ((m : Int) * t + s) (fun p => (m : Int) * x p + z p))
    (two : T.holds ((l : Int) * t + s) (fun p => (l : Int) * x p + z p)) :
    T.holds t x ∧ T.holds s z := by
  have between : T.holds (((m : Int) - l) * t) (fun p => ((m : Int) - l) * x p) := by
    apply (T.add two).mp
    rw [show ((m : Int) - l) * t + ((l : Int) * t + s) = (m : Int) * t + s by
      rw [Int.sub_mul]; omega]
    rw [show (fun p => ((m : Int) - l) * x p + ((l : Int) * x p + z p)) =
        fun p => (m : Int) * x p + z p by funext p; rw [Int.sub_mul]; omega]
    exact one
  have first := (T.scale (show (m : Int) - l ≠ 0 by omega)).mp between
  have last : ∀ (a : Nat), a ≠ 0 →
      T.holds ((a : Int) * t + s) (fun p => (a : Int) * x p + z p) → T.holds s z := by
    intro a nz val
    have old := (T.scale (a := (a : Int)) (by omega)).mpr first
    apply (T.add old).mp
    rw [Int.add_comm s, show (fun p => z p + (a : Int) * x p) =
      fun p => (a : Int) * x p + z p by funext p; rw [Int.add_comm]]
    exact val
  refine ⟨first, ?_⟩
  by_cases zero : m = 0
  · exact last l (by omega) two
  · exact last m zero one

/-- All sufficiently late points of a line avoid a subspace unless the
    whole line is contained. -/
theorem Test.eventual (T : Test) {s t : Int} {x z : Height}
    (outside : ¬ (T.holds t x ∧ T.holds s z)) :
    ∃ B : Nat, ∀ m : Nat, B < m →
      ¬ T.holds ((m : Int) * t + s) (fun p => (m : Int) * x p + z p) := by
  by_cases hit : ∃ l : Nat, T.holds ((l : Int) * t + s) (fun p => (l : Int) * x p + z p)
  · obtain ⟨l, hl⟩ := hit
    exact ⟨l, fun m hm h => outside (T.walk (by omega) h hl)⟩
  · exact ⟨0, fun m _ h => hit ⟨m, h⟩⟩

theorem finite_eventual {α : Type} (ls : List α) (P : α → Nat → Prop)
    (each : ∀ x ∈ ls, ∃ B : Nat, ∀ m : Nat, B < m → P x m) :
    ∃ B : Nat, ∀ m : Nat, B < m → ∀ x ∈ ls, P x m := by
  induction ls with
  | nil => exact ⟨0, fun _ _ _ mem => nomatch mem⟩
  | cons a xs ih =>
    obtain ⟨b, hb⟩ := each a List.mem_cons_self
    obtain ⟨c, hrest⟩ := ih (fun x mem => each x (List.mem_cons_of_mem _ mem))
    refine ⟨b + c, fun m large x mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | rest
    · exact hb m (by omega)
    · exact hrest m (by omega) x rest

def GlobalTest (n : Nat) (h : Height) (T : Test) : Prop :=
  ∀ (s : Nat) (z : Fiber n h s), T.holds s z.val

theorem generic_exists (base : Fiber n h 1) (ls : List Test) :
    ∃ (s : Nat) (z : Fiber n h s), 0 < s ∧
      ∀ T ∈ ls, T.holds s z.val → GlobalTest n h T := by
  induction ls with
  | nil => exact ⟨1, base, Nat.one_pos, by simp⟩
  | cons A rest ih =>
    obtain ⟨s, z, pos, ok⟩ := ih
    by_cases good : A.holds s z.val → GlobalTest n h A
    · refine ⟨s, z, pos, fun T mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | tail
      · exact good
      · exact ok T tail
    have outside : ∃ (j : Nat) (v : Fiber n h j), ¬ A.holds j v.val := by
      apply Classical.byContradiction
      intro none
      exact good fun _ j v => Classical.byContradiction fun bad => none ⟨j, v, bad⟩
    obtain ⟨j, v, out⟩ := outside
    have each (T) (mem : T ∈ A :: rest) : ∃ B : Nat, ∀ m : Nat, B < m →
        (T.holds ((m : Int) * s + j) (fun p => (m : Int) * z.val p + v.val p) →
          GlobalTest n h T) := by
      by_cases all : GlobalTest n h T
      · exact ⟨0, fun _ _ _ => all⟩
      have fail : ¬ (T.holds s z.val ∧ T.holds j v.val) := by
        intro both
        rcases List.mem_cons.mp mem with rfl | tail
        · exact out both.2
        · exact all (ok T tail both.1)
      obtain ⟨B, past⟩ := T.eventual fail
      exact ⟨B, fun m large yes => absurd yes (past m large)⟩
    obtain ⟨B, past⟩ := finite_eventual (A :: rest) (fun T m =>
        (T.holds ((m : Int) * s + j) (fun p => (m : Int) * z.val p + v.val p) →
          GlobalTest n h T)) each
    refine ⟨(B + 1) * s + j, towardHive z v (B + 1), ?_, fun T mem valid => ?_⟩
    · have : 0 < (B + 1) * s := Nat.mul_pos (Nat.succ_pos B) pos
      omega
    · apply past (B + 1) (by omega) T mem
      change T.holds (↑((B + 1) * s + j : Nat))
        (fun p => (↑(B + 1 : Nat) : Int) * z.val p + 1 * v.val p) at valid
      simp only [Int.natCast_add, Int.natCast_mul, Int.one_mul] at valid ⊢
      exact valid

abbrev Pieces (n : Nat) (h : Height) := List (Int × Chain n h [])

def testsFor (c : Chain n h []) : List Test :=
  Test.plane c.simplex :: (List.ofFn c.simplex.form).map Test.form

/-- Genericity for all plane and facet choices, plus relative interiority
    for the actual hive boundary. -/
structure Reference {n : Nat} (b : PartitionBoundary n) (cs : Pieces n (boundaryHeight b)) where
  s : Nat
  z : Fiber n (boundaryHeight b) s
  pos : 0 < s
  inside : GrowthBary.RelInterior b z
  wide : ∀ c ∈ cs, c.2.simplex.InPlane s z.val → Wide c.2.simplex
  regular : ∀ c ∈ cs, ∀ i, c.2.simplex.coordinates s z.val i ≠ 0

theorem reference_exists {b : PartitionBoundary n}
    (base : Fiber n (boundaryHeight b) 1) (cs : Pieces n (boundaryHeight b)) :
    Nonempty (Reference b cs) := by
  let tests := (rhombi n).map Test.slack ++ cs.flatMap (fun c => testsFor c.2)
  obtain ⟨s, z, pos, ok⟩ := generic_exists base tests
  refine ⟨⟨s, z, pos, ?_, ?_, ?_⟩⟩
  · intro e dom flat t y
    have mem : Test.slack e ∈ tests := List.mem_append_left _ (List.mem_map.mpr
      ⟨e, mem_rhombi.mpr dom, rfl⟩)
    exact (slack_iff e t y.val).mp (ok _ mem ((slack_iff e s z.val).mpr flat) t y)
  · intro c mem plane
    have inside : Test.plane c.2.simplex ∈ tests := List.mem_append_right _
      (List.mem_flatMap.mpr ⟨c, mem, List.mem_cons_self⟩)
    exact ok _ inside plane
  · intro c mem i zero
    have inside : Test.form (c.2.simplex.form i) ∈ tests := List.mem_append_right _
      (List.mem_flatMap.mpr ⟨c, mem, List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨c.2.simplex.form i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩)⟩)
    have impossible := ok _ inside zero _ (c.2.simplex.vertex i)
    change (c.2.simplex.form i).value _ (c.2.simplex.vertex i).val = 0 at impossible
    rw [c.2.simplex.inverse_on_vertices, if_pos rfl] at impossible
    have := c.2.simplex.modulus_pos
    omega

end InteriorLR

#print axioms InteriorLR.generic_exists
#print axioms InteriorLR.reference_exists
