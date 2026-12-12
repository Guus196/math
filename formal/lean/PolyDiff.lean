import PolyTwoRow

/-!
# Finite certificates: forward differences and values at small scales

An integer polynomial with at most `L` coefficients that vanishes at `0, …, L - 1` vanishes
at every natural number (`zero_of_polyLe`). The proof is the forward difference: it lowers
the number of coefficients by one (`polyLe_diff`). No interpolation or determinant is
needed.

With the exact laws of this round this gives, for every boundary with `c ≥ 1` and growth
degree `d` (for instance `d = tri (n - 1)` in rank `n`, `tri (N - 1)` when `ν` has at most
`N` nonzero parts, and `c - 1` when `μ` has at most two):

* `stretch_difference_zero`: the `(d + 1)`-st forward difference of `t ↦ f(t)` vanishes at
  every natural `t`, including `t = 0`;
* `stretch_eq_of_agree`: two such boundaries (of any ranks) whose stretches agree at
  `t = 1, …, d` have the same stretch at every scale.

So the whole stretch function is certified by `d` LR coefficients.
-/

namespace EhrhartCells.Poly

open HiveLocal HiveRigidity HiveFlowTransport HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR PolynomialGrowth HiveLRArrays

/-- `g` agrees at every natural number with an integer polynomial with at most `L`
    coefficients (degree below `L`). -/
def PolyLe (g : Nat → Int) (L : Nat) : Prop :=
  ∃ cs : List Int, cs.length ≤ L ∧ ∀ t : Nat, g t = evaluate cs t

/-- Forward difference. -/
def diff (g : Nat → Int) : Nat → Int := fun t => g (t + 1) - g t

/-- `k`-fold forward difference. -/
def diffIter : Nat → (Nat → Int) → (Nat → Int)
  | 0, g => g
  | k + 1, g => diffIter k (diff g)

theorem polyLe_mono {g : Nat → Int} {L L' : Nat} (hg : PolyLe g L) (le : L ≤ L') :
    PolyLe g L' := by
  obtain ⟨cs, len, eq⟩ := hg
  exact ⟨cs, by omega, eq⟩

theorem polyLe_congr {g h : Nat → Int} {L : Nat} (same : ∀ t, g t = h t) (hg : PolyLe g L) :
    PolyLe h L := by
  obtain ⟨cs, len, eq⟩ := hg
  exact ⟨cs, len, fun t => by rw [← same t]; exact eq t⟩

theorem evaluate_pad (m : Nat) (cs : List Int) (x : Int) :
    evaluate (List.replicate m 0 ++ cs) x = evaluate cs x := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.replicate_succ, List.cons_append]
      simp only [evaluate, Int.zero_mul, Int.zero_add]
      exact ih

theorem polyLe_exact {g : Nat → Int} {L : Nat} (hg : PolyLe g L) :
    ∃ cs : List Int, cs.length = L ∧ ∀ t : Nat, g t = evaluate cs t := by
  obtain ⟨cs, len, eq⟩ := hg
  refine ⟨List.replicate (L - cs.length) 0 ++ cs, ?_, fun t => by rw [evaluate_pad]; exact eq t⟩
  rw [List.length_append, List.length_replicate]
  omega

/-- Coefficientwise sum of two lists of equal length. -/
def addCoeffs : List Int → List Int → List Int
  | a :: as, b :: bs => (a + b) :: addCoeffs as bs
  | _, _ => []

theorem addCoeffs_length : ∀ (as bs : List Int), as.length = bs.length →
    (addCoeffs as bs).length = as.length
  | [], [], _ => rfl
  | a :: as, b :: bs, len => by
      simp only [addCoeffs, List.length_cons]
      rw [addCoeffs_length as bs (by simpa using len)]
  | [], _ :: _, len => by simp at len
  | _ :: _, [], len => by simp at len

theorem evaluate_addCoeffs : ∀ (as bs : List Int), as.length = bs.length → ∀ x : Int,
    evaluate (addCoeffs as bs) x = evaluate as x + evaluate bs x
  | [], [], _, x => by simp [addCoeffs, evaluate]
  | a :: as, b :: bs, len, x => by
      have len' : as.length = bs.length := by simpa using len
      simp only [addCoeffs, evaluate]
      rw [addCoeffs_length as bs len', evaluate_addCoeffs as bs len' x, len', Int.add_mul]
      omega
  | [], _ :: _, len, _ => by simp at len
  | _ :: _, [], len, _ => by simp at len

theorem polyLe_add {g h : Nat → Int} {L : Nat} (hg : PolyLe g L) (hh : PolyLe h L) :
    PolyLe (fun t => g t + h t) L := by
  obtain ⟨as, la, ea⟩ := polyLe_exact hg
  obtain ⟨bs, lb, eb⟩ := polyLe_exact hh
  refine ⟨addCoeffs as bs, ?_, fun t => ?_⟩
  · rw [addCoeffs_length as bs (by omega)]
    omega
  · show g t + h t = _
    rw [evaluate_addCoeffs as bs (by omega), ea t, eb t]

theorem evaluate_scale (a : Int) : ∀ (cs : List Int) (x : Int),
    evaluate (cs.map (a * ·)) x = a * evaluate cs x
  | [], x => by simp [evaluate]
  | c :: cs, x => by
      simp only [List.map_cons, evaluate, List.length_map]
      rw [evaluate_scale a cs x, Int.mul_add, Int.mul_assoc]

theorem polyLe_scale {g : Nat → Int} {L : Nat} (a : Int) (hg : PolyLe g L) :
    PolyLe (fun t => a * g t) L := by
  obtain ⟨cs, len, eq⟩ := hg
  refine ⟨cs.map (a * ·), by rw [List.length_map]; exact len, fun t => ?_⟩
  show a * g t = _
  rw [evaluate_scale, eq t]

theorem evaluate_shift : ∀ (cs : List Int) (x : Int),
    evaluate (cs ++ [0]) x = x * evaluate cs x
  | [], x => by simp [evaluate]
  | c :: cs, x => by
      simp only [List.cons_append, evaluate, List.length_append, List.length_cons,
        List.length_nil, Nat.zero_add]
      rw [evaluate_shift cs x, Int.pow_succ, Int.mul_add]
      have e : c * (x ^ cs.length * x) = x * (c * x ^ cs.length) := by
        rw [Int.mul_comm x (c * x ^ cs.length), Int.mul_assoc]
      rw [e]

theorem polyLe_mulX {g : Nat → Int} {L : Nat} (hg : PolyLe g L) :
    PolyLe (fun t => (t : Int) * g t) (L + 1) := by
  obtain ⟨cs, len, eq⟩ := hg
  refine ⟨cs ++ [0], ?_, fun t => ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · show (t : Int) * g t = _
    rw [evaluate_shift, eq t]

theorem polyLe_const (a : Int) : PolyLe (fun _ => a) 1 :=
  ⟨[a], by simp, fun t => by simp [evaluate]⟩

theorem polyLe_succ_pow : ∀ k : Nat, PolyLe (fun t => ((t : Int) + 1) ^ k) (k + 1)
  | 0 => polyLe_congr (fun t => by simp) (polyLe_const 1)
  | k + 1 => by
      have a := polyLe_mulX (polyLe_succ_pow k)
      have b := polyLe_mono (polyLe_succ_pow k) (Nat.le_succ (k + 1))
      refine polyLe_congr (fun t => ?_) (polyLe_add a b)
      show (t : Int) * ((t : Int) + 1) ^ k + ((t : Int) + 1) ^ k = ((t : Int) + 1) ^ (k + 1)
      rw [Int.pow_succ, Int.mul_add, Int.mul_one, Int.mul_comm (t : Int) (((t : Int) + 1) ^ k)]

theorem polyLe_pow_diff : ∀ k : Nat, PolyLe (fun t => ((t : Int) + 1) ^ k - (t : Int) ^ k) k
  | 0 => ⟨[], by simp, fun t => by simp [evaluate]⟩
  | k + 1 => by
      have a := polyLe_mulX (polyLe_pow_diff k)
      have b := polyLe_succ_pow k
      refine polyLe_congr (fun t => ?_) (polyLe_add a b)
      show (t : Int) * (((t : Int) + 1) ^ k - (t : Int) ^ k) + ((t : Int) + 1) ^ k =
        ((t : Int) + 1) ^ (k + 1) - (t : Int) ^ (k + 1)
      rw [Int.pow_succ, Int.pow_succ, Int.mul_sub, Int.mul_add, Int.mul_one,
        Int.mul_comm ((t : Int) ^ k) (t : Int), Int.mul_comm (((t : Int) + 1) ^ k) (t : Int)]
      omega

theorem polyLe_diff_evaluate : ∀ cs : List Int,
    PolyLe (fun t => evaluate cs ((t : Int) + 1) - evaluate cs (t : Int)) (cs.length - 1)
  | [] => ⟨[], by simp, fun t => by simp [evaluate]⟩
  | c :: cs => by
      refine polyLe_mono (L := cs.length) ?_ (by simp)
      have a := polyLe_scale c (polyLe_pow_diff cs.length)
      have b := polyLe_mono (polyLe_diff_evaluate cs) (by omega : cs.length - 1 ≤ cs.length)
      refine polyLe_congr (fun t => ?_) (polyLe_add a b)
      show c * (((t : Int) + 1) ^ cs.length - (t : Int) ^ cs.length) +
          (evaluate cs ((t : Int) + 1) - evaluate cs (t : Int)) =
        evaluate (c :: cs) ((t : Int) + 1) - evaluate (c :: cs) (t : Int)
      simp only [evaluate]
      rw [Int.mul_sub]
      omega

/-- The forward difference lowers the number of coefficients by one. -/
theorem polyLe_diff {g : Nat → Int} {L : Nat} (hg : PolyLe g (L + 1)) : PolyLe (diff g) L := by
  obtain ⟨cs, len, eq⟩ := hg
  refine polyLe_congr (fun t => ?_)
    (polyLe_mono (polyLe_diff_evaluate cs) (by omega : cs.length - 1 ≤ L))
  show evaluate cs ((t : Int) + 1) - evaluate cs (t : Int) = g (t + 1) - g t
  have cast : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
  rw [eq (t + 1), eq t, cast]

theorem polyLe_diffIter : ∀ (k L : Nat) {g : Nat → Int}, PolyLe g (L + k) →
    PolyLe (diffIter k g) L
  | 0, _, _, hg => hg
  | k + 1, L, _, hg => polyLe_diffIter k L (polyLe_diff (L := L + k) hg)

/-- **Vanishing.** An integer polynomial with at most `L` coefficients that vanishes at
    `0, …, L - 1` vanishes at every natural number. -/
theorem zero_of_polyLe : ∀ (L : Nat) {g : Nat → Int}, PolyLe g L →
    (∀ t, t < L → g t = 0) → ∀ t, g t = 0
  | 0, g, hg, _ => by
      obtain ⟨cs, len, eq⟩ := hg
      have nil : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
      intro t
      rw [eq t, nil]
      simp [evaluate]
  | L + 1, g, hg, zero => by
      have step := zero_of_polyLe L (polyLe_diff hg) (fun t ht => by
        show g (t + 1) - g t = 0
        rw [zero (t + 1) (by omega), zero t (by omega)]
        simp)
      intro t
      induction t with
      | zero => exact zero 0 (by omega)
      | succ t ih =>
          have d : g (t + 1) - g t = 0 := step t
          omega

theorem diffIter_scale (a : Int) : ∀ (k : Nat) (g : Nat → Int) (t : Nat),
    diffIter k (fun s => a * g s) t = a * diffIter k g t
  | 0, _, _ => rfl
  | k + 1, g, t => by
      have same : diff (fun s => a * g s) = fun s => a * diff g s := by
        funext s
        show a * g (s + 1) - a * g s = a * (g (s + 1) - g s)
        rw [Int.mul_sub]
      show diffIter k (diff (fun s => a * g s)) t = a * diffIter k (diff g) t
      rw [same, diffIter_scale a k (diff g) t]

theorem cross_cancel (D D' x y : Int) :
    D' * (D * x) + -D * (D' * y) = D * D' * (x - y) := by
  rw [Int.neg_mul, Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm D' D]
  omega

/-- **Exact finite-difference identity.** For `c ≥ 1` and growth degree `d`, the
    `(d + 1)`-st forward difference of the stretch vanishes at every natural scale. -/
theorem stretch_difference_zero {n d : Nat} (b : PartitionBoundary n)
    (positive : 0 < signedMultiplicity b)
    (growth : LeanCycles.GrowthDegree (signedStretch b) d) :
    ∀ t : Nat, diffIter (d + 1) (fun s => (signedStretch b s : Int)) t = 0 := by
  obtain ⟨D, hD, cs, len, law, _⟩ := (signed_lr_degree_iff b positive d).mp growth
  have p : PolyLe (fun s => D * (signedStretch b s : Int)) (0 + (d + 1)) :=
    ⟨cs, by omega, fun s => (law s).symm⟩
  have z := zero_of_polyLe 0 (polyLe_diffIter (d + 1) 0 p)
    (fun t ht => absurd ht (Nat.not_lt_zero t))
  intro t
  have v : D * diffIter (d + 1) (fun s => (signedStretch b s : Int)) t = D * 0 :=
    (diffIter_scale D (d + 1) (fun s => (signedStretch b s : Int)) t).symm.trans
      ((z t).trans (Int.mul_zero D).symm)
  exact Int.eq_of_mul_eq_mul_left (by omega) v

/-- **Values certify the stretch.** Two boundaries, of any ranks, with `c ≥ 1` and growth
    degree `d`, whose stretches agree at `t = 1, …, d`, agree at every natural scale. -/
theorem stretch_eq_of_agree {n n' d : Nat} (b : PartitionBoundary n)
    (b' : PartitionBoundary n') (positive : 0 < signedMultiplicity b)
    (positive' : 0 < signedMultiplicity b')
    (growth : LeanCycles.GrowthDegree (signedStretch b) d)
    (growth' : LeanCycles.GrowthDegree (signedStretch b') d)
    (agree : ∀ t, 1 ≤ t → t ≤ d → signedStretch b t = signedStretch b' t) :
    ∀ t, signedStretch b t = signedStretch b' t := by
  obtain ⟨D, hD, cs, len, law, _⟩ := (signed_lr_degree_iff b positive d).mp growth
  obtain ⟨D', hD', cs', len', law', _⟩ := (signed_lr_degree_iff b' positive' d).mp growth'
  have z : signedStretch b 0 = 1 := signed_lr_stretch_zero (boundaryHeight_rim b)
  have z' : signedStretch b' 0 = 1 := signed_lr_stretch_zero (boundaryHeight_rim b')
  have p : PolyLe (fun t => D' * (D * (signedStretch b t : Int)) +
      -D * (D' * (signedStretch b' t : Int))) (d + 1) :=
    polyLe_add (polyLe_scale D' ⟨cs, len, fun t => (law t).symm⟩)
      (polyLe_scale (-D) ⟨cs', len', fun t => (law' t).symm⟩)
  have vanish := zero_of_polyLe (d + 1) p (fun t ht => by
    show D' * (D * (signedStretch b t : Int)) + -D * (D' * (signedStretch b' t : Int)) = 0
    have e : signedStretch b t = signedStretch b' t := by
      by_cases t0 : t = 0
      · rw [t0, z, z']
      · exact agree t (by omega) (by omega)
    rw [cross_cancel, e, Int.sub_self, Int.mul_zero])
  intro t
  have key : D * D' * ((signedStretch b t : Int) - (signedStretch b' t : Int)) = D * D' * 0 := by
    rw [Int.mul_zero, ← cross_cancel]
    exact vanish t
  have pos : 0 < D * D' := Int.mul_pos hD hD'
  have d0 := Int.eq_of_mul_eq_mul_left (by omega) key
  omega

/-- Values certify the stretch when `ν` has at most `N` nonzero parts, in every rank:
    agreement at `t = 1, …, (N - 1)(N - 2)/2` suffices. -/
theorem length_stretch_eq_of_agree {n n' N : Nat} (b : PartitionBoundary n)
    (b' : PartitionBoundary n') (length : ∀ r, N ≤ r → b.nu.atIndex r = 0)
    (length' : ∀ r, N ≤ r → b'.nu.atIndex r = 0) (positive : 0 < signedMultiplicity b)
    (positive' : 0 < signedMultiplicity b')
    (agree : ∀ t, 1 ≤ t → t ≤ tri (N - 1) → signedStretch b t = signedStretch b' t) :
    ∀ t, signedStretch b t = signedStretch b' t :=
  stretch_eq_of_agree b b' positive positive' (growth_degree_of_length b length)
    (growth_degree_of_length b' length') agree

/-- Values certify the stretch when `μ` has at most two nonzero parts, in every rank:
    for one `c ≥ 1`, agreement at `t = 2, …, c - 1` suffices. -/
theorem two_letter_stretch_eq_of_agree {n n' : Nat} (b : PartitionBoundary n)
    (b' : PartitionBoundary n') (mu : ∀ i, 2 ≤ i → SchurBridge.partD b.mu i = 0)
    (mu' : ∀ i, 2 ≤ i → SchurBridge.partD b'.mu i = 0) (positive : 0 < signedMultiplicity b)
    (same : signedMultiplicity b' = signedMultiplicity b)
    (agree : ∀ t, 2 ≤ t → t ≤ signedMultiplicity b - 1 →
      signedStretch b t = signedStretch b' t) :
    ∀ t, signedStretch b t = signedStretch b' t := by
  have growth' := two_letter_growth_degree b' mu' (by omega)
  rw [same] at growth'
  refine stretch_eq_of_agree b b' positive (by omega) (two_letter_growth_degree b mu positive)
    growth' (fun t one le => ?_)
  by_cases t1 : t = 1
  · rw [t1, stretch_one, stretch_one, same]
  · exact agree t (by omega) le

/-- For `μ` with at most two nonzero parts and `c ≥ 1`, the `c`-th forward difference of
    the stretch vanishes at every natural scale, in every rank. -/
theorem two_letter_difference_zero {n : Nat} (b : PartitionBoundary n)
    (mu : ∀ i, 2 ≤ i → SchurBridge.partD b.mu i = 0) (positive : 0 < signedMultiplicity b) :
    ∀ t, diffIter (signedMultiplicity b) (fun s => (signedStretch b s : Int)) t = 0 := by
  have e : signedMultiplicity b = (signedMultiplicity b - 1) + 1 := by omega
  rw [e]
  exact stretch_difference_zero b positive (two_letter_growth_degree b mu positive)

end EhrhartCells.Poly

#print axioms EhrhartCells.Poly.zero_of_polyLe
#print axioms EhrhartCells.Poly.polyLe_diff
#print axioms EhrhartCells.Poly.stretch_difference_zero
#print axioms EhrhartCells.Poly.stretch_eq_of_agree
#print axioms EhrhartCells.Poly.length_stretch_eq_of_agree
#print axioms EhrhartCells.Poly.two_letter_stretch_eq_of_agree
#print axioms EhrhartCells.Poly.two_letter_difference_zero
