import RealizeHyp
import FlatsCode
import InteriorRankTest

namespace StrictSections
open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy.LR
open EhrhartCells HiveLRArrays GeneralLR InteriorLR InteriorLR.Shift
open GrowthBary (FlatFixing rhVec)
open LeanCycles (GrowthDegree growth_mono)
variable {n d t c : Nat} {b : PartitionBoundary n}

def Remaining (b : PartitionBoundary n) : Prop :=
  Realize.RowReduced b ∧ 3 ≤ n ∧
  b.lambda.atIndex (n-1) = 0 ∧ b.mu.atIndex (n-1) = 0 ∧
  0 < b.nu.atIndex (n-1) ∧ b.nu.atIndex (n-1) < b.lambda.atIndex 0 ∧
  b.nu.atIndex (n-1) < b.mu.atIndex 0 ∧ b.lambda.atIndex 0 < b.nu.atIndex 0 ∧
  b.mu.atIndex 0 < b.nu.atIndex 0 ∧
  b.nu.atIndex 0 < b.lambda.atIndex 0 + b.mu.atIndex 0 ∧
  ¬ FlatsCode.BaseVisible b ∧
  (¬ ∃ S : Fiber n (boundaryHeight b) 2, Half.Strict n S.val) ∧
  ∀ k, ExactDegree b k → ¬ ∃ X : Fiber n (boundaryHeight b) (k-2), Thin b X

def SectionBound (b : PartitionBoundary n) (t H : Nat) : Prop :=
  ∃ (A : Height) (m : Nat), Feasible n A ∧ HasCount (Section b A 1) m ∧
    1 ≤ m ∧ m < signedStretch b 1 ∧
    ((∃ ws, SpansTight b A t ws ∧ ws.length ≤ H) ∨
     (∃ M, HasCount (Section b A t) M ∧ signedStretch b t ≤ M + 2*H))

theorem base_section (X : Fiber n (boundaryHeight b) 1) :
    HasCount (Section b X.val 1) 1 := by
  have self : Holds (n := n) X.val 1 X.val := fun e _ => by simp
  apply Shift.singleton (α := Section b X.val 1) ⟨X, self⟩
  rintro ⟨Y, above⟩
  let zero : Fiber n (boundaryHeight b) 0 := by
    refine ⟨fun p => Y.val p - X.val p, ?_, ?_⟩
    · intro e dom
      rw [GrowthBary.rh_sub]
      have h := above e dom
      simp only [Int.natCast_one, Int.one_mul] at h
      omega
    · intro p out
      change Y.val p - X.val p = scaled 0 (boundaryHeight b) p
      rw [Y.property.2 p out, X.property.2 p out, Int.sub_self]
      simp [scaled]
  apply Subtype.ext
  apply Subtype.ext
  funext p
  have h := congrFun (HiveDichotomy.zero_scale_unique zero) p
  change Y.val p - X.val p = 0 at h
  change Y.val p = X.val p
  omega

theorem section_of_growth (two : 2 ≤ signedStretch b 1)
    (bound : GrowthDegree (signedStretch b) d) (t : Nat) :
    SectionBound b t d := by
  have pos : 1 ≤ signedStretch b 1 := by omega
  obtain ⟨X⟩ := LeanCycles.base_hive (count_fiber b 1) pos
  obtain ⟨vs, len, span⟩ := displacement_basis pos bound
  refine ⟨X.val, 1, X.property.1, base_section X, Nat.le_refl _, two, Or.inl ?_⟩
  refine ⟨(vs.map rhVec).map (mask (Tight b X.val t)), ?_, by simpa using len⟩
  intro Y Z
  exact mask_span _ (GrowthBary.inSpan_rh (span _ ⟨t, Y, Z, fun _ => rfl⟩))

theorem degree_of_section {H E : Nat} (deg : ExactDegree b d) (fix : FlatFixing b t)
    (lower : ∀ a : PartitionBoundary n, 1 ≤ signedStretch a 1 →
      signedStretch a 1 < signedStretch b 1 → GrowthDegree (signedStretch a) E)
    (sec : SectionBound b t H) : d ≤ E + H := by
  obtain ⟨A, m, ok, one, pos, lt, loss⟩ := sec
  obtain ⟨⟨X, above⟩⟩ := (count_pos_iff one).mp pos
  obtain ⟨B, a, eq, rim⟩ := normalize_cut X above
  have feas : Feasible n B := fun e dom => by rw [eq]; exact ok e dom
  have first := count_unique (count_same_rows b eq 1 m one) (section_count feas rim 1)
  have good : 1 ≤ signedStretch a 1 := by omega
  have bd := lower a good (by omega)
  rcases loss with ⟨ws, span, len⟩ | ⟨M, many, le⟩
  · have same : Tight b B t = Tight b A t := by
      funext e
      unfold Tight Holds
      simp only [eq]
    have span' : SpansTight b B t ws := by
      unfold SpansTight
      rw [same]
      exact span
    obtain ⟨j, small⟩ := exact_degree_exists good
    have := small.2 E bd
    have := tight_loss feas rim good deg small fix span'
    omega
  · have := count_unique (count_same_rows b eq t M many) (section_count feas rim t)
    have := gap feas rim good deg bd fix
    omega

theorem lower_uniform (below : ∀ m, 1 ≤ m → m < c → Realize.Bounded m) :
    ∃ E, ∀ (rank : Nat) (a : PartitionBoundary rank), 1 ≤ signedStretch a 1 →
      signedStretch a 1 < c → GrowthDegree (signedStretch a) E := by
  induction c with
  | zero => exact ⟨0, fun _ _ _ h => False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨E, less⟩ := ih (fun m p h => below m p (by omega))
    by_cases p : 1 ≤ k
    · obtain ⟨D, atK⟩ := below k p (by omega)
      refine ⟨D+E, fun rank a pos lt => ?_⟩
      by_cases eq : signedStretch a 1 = k
      · exact growth_mono (by omega : D ≤ D+E) (atK rank a eq)
      · exact growth_mono (by omega : E ≤ D+E) (less rank a pos (by omega))
    · exact ⟨E, fun _ _ pos lt => False.elim (by omega)⟩

theorem unbounded_sections (fail : ¬ EffLean.KTT33) :
    ∃ c, 2 ≤ c ∧ (∀ m, 1 ≤ m → m < c → Realize.Bounded m) ∧
    ∀ H, ∃ (n : Nat) (b : PartitionBoundary n) (d : Nat),
      signedStretch b 1 = c ∧ Remaining b ∧ ExactDegree b d ∧ H < d ∧
      ∀ t, FlatFixing b t → ¬ SectionBound b t H := by
  obtain ⟨c, two, below, _, high⟩ := Realize.minimal_counterexample_strict fail
  obtain ⟨E, lower⟩ := lower_uniform below
  obtain ⟨g, visible⟩ := FlatsCode.degree_bound_baseVisible
  refine ⟨c, two, below, fun H => ?_⟩
  let L := E + H + g c + 60*c + 6
  obtain ⟨n, b, red, base, ng, _, rank, zl, zm, pos, l, m, ll, mm, hi⟩ := high L
  have good : 1 ≤ signedStretch b 1 := by omega
  obtain ⟨d, deg⟩ := exact_degree_exists good
  have large : L < d := Nat.lt_of_not_ge (fun le => ng (growth_mono le deg.1))
  dsimp only [L] at large
  refine ⟨n, b, d, base, ⟨red, rank, zl, zm, pos, l, m, ll, mm, hi, ?_, ?_, ?_⟩,
    deg, by omega, ?_⟩
  · intro vis
    have bound : GrowthDegree (signedStretch b) (g (signedStretch b 1)) := visible n b vis
    rw [base] at bound
    have := deg.2 _ bound
    omega
  · rintro ⟨S, strict⟩
    have := deg.2 _ (Half.strict_growth (u := 1) S strict good)
    omega
  · rintro k dk thin
    have := deg.2 _ dk.1
    have := Thin.explicit good dk (fun _ => thin)
    omega
  · intro t fix sec
    have := degree_of_section (E := E) deg fix (fun a ha lt => lower n a ha (by omega)) sec
    omega

theorem ktt33_iff_sections :
    EffLean.KTT33 ↔ ∀ c, 2 ≤ c → ∃ H, ∀ (n : Nat) (b : PartitionBoundary n),
      signedStretch b 1 = c → Remaining b →
      ∃ t, 1 ≤ t ∧ FlatFixing b t ∧ SectionBound b t H := by
  constructor
  · intro finite c two
    obtain ⟨D, uniform⟩ := Realize.bounded_of_ktt33 finite c (by omega)
    refine ⟨D, fun n b base _ => ?_⟩
    obtain ⟨r, hr, fix, _⟩ := GrowthBary.codegree_exists b (by omega)
    exact ⟨r, hr, fix, section_of_growth (by omega) (uniform n b base) r⟩
  · intro condition
    apply Classical.byContradiction
    intro fail
    obtain ⟨c, two, _, bad⟩ := unbounded_sections fail
    obtain ⟨H, test⟩ := condition c two
    obtain ⟨n, b, _, base, remaining, _, _, no⟩ := bad H
    obtain ⟨t, _, fix, witness⟩ := test n b base remaining
    exact no t fix witness

end StrictSections

#print axioms StrictSections.base_section
#print axioms StrictSections.section_of_growth
#print axioms StrictSections.degree_of_section
#print axioms StrictSections.unbounded_sections
#print axioms StrictSections.ktt33_iff_sections
