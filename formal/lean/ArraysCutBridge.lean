import ArraysCut

/-!
# Full-cut factorization of the actual stretched LR coefficient (day 12, `arrays`)

`ContentCut b K`: `K ≤ n` and `Σ_{l<K} μ_l = Σ_{l<K} depthProfile b l`, i.e. the first `K`
letters fill all cells of `ν/λ` that have fewer than `K` cells of `ν/λ` above them.

**Main result** (`cut_factorization`). If `ContentCut b K` and `c^ν_{λμ} ≥ 1`, then there are
boundaries `b₁, b₂` of the same rank, with

* `λ₁ = λ`, `ν₁ = depthEnd b · K`, `μ₁ = (μ_0, …, μ_{K-1}, 0, …)`,
* `λ₂ = depthEnd b · K`, `ν₂ = ν`, `μ₂ = (μ_K, μ_{K+1}, …)`,

such that `signedStretch b t = signedStretch b₁ t * signedStretch b₂ t` for **every** `t`.
-/

namespace ArraysWindow

open GeneralLR (Skew dilate)
open TwoLetter (Good wd rsum)
open TwoLetterStretch (base scaled)
open AnyContent (Valid)
open HiveEhrhart (HasCount count_of_bijection count_unique)
open HiveFlowTransport (Partition PartitionBoundary)
open SchurBridge (partD Represents lamL muL nuL getD_ofFn partD_of_lt partD_of_ge)

/-! ## Scaling the cut -/

theorem top_scaled (lam nu : List Nat) (t K : Nat) :
    topShape (scaled lam nu t) K = scaled lam (capList (base lam nu) K) t := by
  show Skew.mk (capList (scaled lam nu t) K) (dilate t lam) =
    Skew.mk (dilate t (capList (base lam nu) K)) (dilate t lam)
  rw [capList_scaled]

theorem bot_scaled (lam nu : List Nat) (t K : Nat) :
    botShape (scaled lam nu t) K = scaled (capList (base lam nu) K) nu t := by
  show Skew.mk (dilate t nu) (capList (scaled lam nu t) K) =
    Skew.mk (dilate t nu) (dilate t (capList (base lam nu) K))
  rw [capList_scaled]

theorem headList_dilate (μ : List Nat) (t K : Nat) :
    headList (dilate t μ) K = dilate t (headList μ K) := by
  apply list_ext_getD
  · rw [length_headList, length_dilate, length_headList]
  · intro l
    have e1 : (headList (dilate t μ) K).getD l 0 = if l < K then t * μ.getD l 0 else 0 := by
      rw [getD_headList, SchurBridge.getD_dilate]
    have e2 : (dilate t (headList μ K)).getD l 0 = t * (if l < K then μ.getD l 0 else 0) := by
      rw [SchurBridge.getD_dilate, getD_headList]
    rw [e1, e2]
    by_cases h : l < K
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, Nat.mul_zero]

theorem tailList_dilate (μ : List Nat) (t K : Nat) :
    tailList (dilate t μ) K = dilate t (tailList μ K) := by
  apply list_ext_getD
  · rw [length_tailList, length_dilate, length_dilate, length_tailList]
  · intro l
    have e1 : (tailList (dilate t μ) K).getD l 0 =
        if l < μ.length - K then t * μ.getD (l + K) 0 else 0 := by
      rw [getD_tailList, length_dilate, SchurBridge.getD_dilate]
    have e2 : (dilate t (tailList μ K)).getD l 0 =
        t * (if l < μ.length - K then μ.getD (l + K) 0 else 0) := by
      rw [SchurBridge.getD_dilate, getD_tailList]
    rw [e1, e2]
    by_cases h : l < μ.length - K
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, Nat.mul_zero]

theorem cut_scaled {lam nu μ : List Nat} {K : Nat} (h : Cut (base lam nu) μ K) (t : Nat) :
    Cut (scaled lam nu t) (dilate t μ) K := by
  unfold Cut at h ⊢
  have e1 : rsum (fun l => ((dilate t μ).getD l 0 : Int)) K =
      (t : Int) * rsum (fun l => (μ.getD l 0 : Int)) K := by
    rw [← TwoLetter.rsum_mul]
    exact rs_congr K (fun l _ => by rw [SchurBridge.getD_dilate, Int.natCast_mul])
  have e2 : rsum (fun l => depthCount (scaled lam nu t) l) K =
      (t : Int) * rsum (fun l => depthCount (base lam nu) l) K := by
    rw [← TwoLetter.rsum_mul]
    exact rs_congr K (fun l _ => depthCount_scaled lam nu t l)
  rw [e1, e2, h]

/-! ## The cut on a partition boundary -/

/-- **Full cut of a boundary at `K`.** -/
def ContentCut {n : Nat} (b : PartitionBoundary n) (K : Nat) : Prop :=
  K ≤ n ∧ rsum (fun l => (partD b.mu l : Int)) K = rsum (fun l => depthProfile b l) K

theorem getD_muL {n : Nat} (b : PartitionBoundary n) (i : Nat) :
    (muL b).getD i 0 = partD b.mu i := getD_ofFn b.mu i

theorem getD_lamL {n : Nat} (b : PartitionBoundary n) (i : Nat) :
    (lamL b).getD i 0 = partD b.lambda i := getD_ofFn b.lambda i

theorem getD_nuL {n : Nat} (b : PartitionBoundary n) (i : Nat) :
    (nuL b).getD i 0 = partD b.nu i := getD_ofFn b.nu i

theorem cut_of_content {n : Nat} {b : PartitionBoundary n} {K : Nat} (h : ContentCut b K) :
    Cut (base (lamL b) (nuL b)) (muL b) K := by
  show rsum (fun l => ((muL b).getD l 0 : Int)) K =
    rsum (fun l => depthCount (base (lamL b) (nuL b)) l) K
  have e1 : rsum (fun l => ((muL b).getD l 0 : Int)) K = rsum (fun l => (partD b.mu l : Int)) K :=
    rs_congr K (fun l _ => by rw [getD_muL])
  have e2 : rsum (fun l => depthCount (base (lamL b) (nuL b)) l) K =
      rsum (fun l => depthProfile b l) K :=
    rs_congr K (fun l _ => depthCount_base b l)
  rw [e1, e2]
  exact h.2

theorem partD_anti_le {n : Nat} (p : Partition n) {a c : Nat} (h : a ≤ c) :
    partD p c ≤ partD p a := by
  obtain ⟨d, rfl⟩ : ∃ d, c = a + d := ⟨c - a, by omega⟩
  clear h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    show partD p (a + d + 1) ≤ partD p a
    exact Nat.le_trans (LeanUniform.partD_anti' p (a + d)) ih

/-- The first `K` content parts as a partition of rank `n`. -/
def headPart {n : Nat} (b : PartitionBoundary n) (K : Nat) : Partition n where
  part i := if (i : Nat) < K then partD b.mu i else 0
  decreasing i i' h := by
    have h' : (i : Nat) ≤ i' := h
    show (if (i' : Nat) < K then partD b.mu i' else 0) ≤ (if (i : Nat) < K then partD b.mu i else 0)
    by_cases c : (i' : Nat) < K
    · rw [if_pos c, if_pos (by omega)]
      exact partD_anti_le b.mu h'
    · rw [if_neg c]
      exact Nat.zero_le _

/-- The content parts from index `K` on, as a partition of rank `n`. -/
def tailPart {n : Nat} (b : PartitionBoundary n) (K : Nat) : Partition n where
  part i := partD b.mu (i + K)
  decreasing i i' h :=
    partD_anti_le b.mu (Nat.add_le_add_right (show (i : Nat) ≤ i' from h) K)

theorem partD_headPart {n : Nat} (b : PartitionBoundary n) {K : Nat} (hK : K ≤ n) (i : Nat) :
    partD (headPart b K) i = (headList (muL b) K).getD i 0 := by
  rw [getD_headList, getD_muL]
  by_cases h : i < n
  · rw [partD_of_lt _ h]
    rfl
  · rw [partD_of_ge _ h, if_neg (by omega)]

theorem partD_tailPart {n : Nat} (b : PartitionBoundary n) (K i : Nat) :
    partD (tailPart b K) i = (tailList (muL b) K).getD i 0 := by
  rw [getD_tailList, length_muL, getD_muL]
  by_cases h : i < n - K
  · rw [if_pos h, partD_of_lt _ (show i < n by omega)]
    rfl
  · rw [if_neg h]
    by_cases h' : i < n
    · rw [partD_of_lt _ h']
      exact partD_of_ge b.mu (show ¬ (i + K < n) by omega)
    · exact partD_of_ge _ h'

/-! ## Size balance from one valid array -/

theorem rs_trunc {f : Nat → Int} {m : Nat} (hf : ∀ x, m ≤ x → f x = 0) (n : Nat) (h : m ≤ n) :
    rsum f n = rsum f m := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this
    rfl
  | succ n ih =>
    by_cases h' : m ≤ n
    · show rsum f n + f n = rsum f m
      rw [ih h', hf n h']
      omega
    · have : m = n + 1 := by omega
      subst this
      rfl

theorem balance_of_valid {n : Nat} (lam' mu' nu' : Partition n) {ll ml nl : List Nat}
    (hrows : nl.length = n) (hl : ∀ i, ll.getD i 0 = partD lam' i)
    (hm : ∀ i, ml.getD i 0 = partD mu' i) (hnu : ∀ i, nl.getD i 0 = partD nu' i)
    (hlen : ml.length ≤ n) (hG : Good (base ll nl)) {v : Nat × Nat → Int}
    (hv : Valid (base ll nl) ml v) : nu'.size = lam'.size + mu'.size := by
  rw [size_eq_rsum, size_eq_rsum, size_eq_rsum]
  have tot := total_pre hv ml.length
  rw [show (base ll nl).rows = n from hrows] at tot
  have e1 : rsum (fun i => pre v i ml.length) n =
      rsum (fun i => (partD nu' i : Int)) n - rsum (fun i => (partD lam' i : Int)) n := by
    rw [← rs_sub']
    refine rs_congr n (fun i _ => ?_)
    rw [show pre v i ml.length = wd (base ll nl) i from hv.rowsum i, wd_eq hG]
    show ((nl.getD i 0 : Nat) : Int) - (ll.getD i 0 : Nat) = _
    rw [hnu i, hl i]
  have e2 : rsum (fun l => (ml.getD l 0 : Int)) ml.length =
      rsum (fun i => (partD mu' i : Int)) n := by
    rw [← rs_trunc (f := fun l => (ml.getD l 0 : Int)) (m := ml.length) (fun x hx => by
      show ((ml.getD x 0 : Nat) : Int) = 0
      rw [getD_beyond hx]
      rfl) n hlen]
    exact rs_congr n (fun i _ => by rw [hm i])
  omega

/-! ## The two boundaries of a cut -/

def topBoundary {n : Nat} (b : PartitionBoundary n) (hG : Good (base (lamL b) (nuL b))) (K : Nat)
    (bal : (cutPart b hG K).size = b.lambda.size + (headPart b K).size) : PartitionBoundary n where
  lambda := b.lambda
  mu := headPart b K
  nu := cutPart b hG K
  balance := bal

def botBoundary {n : Nat} (b : PartitionBoundary n) (hG : Good (base (lamL b) (nuL b))) (K : Nat)
    (bal : b.nu.size = (cutPart b hG K).size + (tailPart b K).size) : PartitionBoundary n where
  lambda := cutPart b hG K
  mu := tailPart b K
  nu := b.nu
  balance := bal

theorem cut_factorization {n : Nat} (b : PartitionBoundary n) {K : Nat}
    (hK : ContentCut b K) (hc : 1 ≤ EhrhartCells.signedStretch b 1) :
    ∃ b₁ b₂ : PartitionBoundary n,
      (∀ i, partD b₁.lambda i = partD b.lambda i) ∧ (∀ i, partD b₁.nu i = depthEnd b i K) ∧
      (∀ i, partD b₁.mu i = if i < K then partD b.mu i else 0) ∧
      (∀ i, partD b₂.lambda i = depthEnd b i K) ∧ (∀ i, partD b₂.nu i = partD b.nu i) ∧
      (∀ i, partD b₂.mu i = partD b.mu (i + K)) ∧
      ∀ t, EhrhartCells.signedStretch b t =
        EhrhartCells.signedStretch b₁ t * EhrhartCells.signedStretch b₂ t := by
  have hcont := LeanUniform.contained_of_pos hc
  have hG := LeanUniform.good_base hcont
  have hKn := hK.1
  have hC := cut_of_content hK
  have pos : 1 ≤ GeneralLR.signedMultiplicity b := by
    rw [← LeanUniform.signed_at_one']
    exact hc
  obtain ⟨pts, _, _, len⟩ := SchurBridge.pilot_count (SchurBridge.represents_canonical b) hcont
  obtain ⟨T, _⟩ : ∃ T, T ∈ pts := by
    cases pts with
    | nil =>
      rw [List.length_nil] at len
      omega
    | cons T _ => exact ⟨T, by simp⟩
  have hv := (AnyContent.toVec hG T).property
  have hKμ : K ≤ (muL b).length := by rw [length_muL]; exact hKn
  have hc0 := cut_prefix hG hKμ hC hv
  have hGt : Good (base (lamL b) (capList (base (lamL b) (nuL b)) K)) := top_good hG K
  have hGb : Good (base (capList (base (lamL b) (nuL b)) K) (nuL b)) := bot_good hG K
  have hv₁ : Valid (base (lamL b) (capList (base (lamL b) (nuL b)) K)) (headList (muL b) K)
      (lowPart K (AnyContent.toVec hG T).val) := low_valid hG hKμ hv hc0
  have hv₂ : Valid (base (capList (base (lamL b) (nuL b)) K) (nuL b)) (tailList (muL b) K)
      (highPart K (AnyContent.toVec hG T).val) := high_valid hG hKμ hv hc0
  have hcap : ∀ i, (capList (base (lamL b) (nuL b)) K).getD i 0 = partD (cutPart b hG K) i :=
    fun i => by rw [getD_capList, partD_cutPart]
  have bal₁ : (cutPart b hG K).size = b.lambda.size + (headPart b K).size :=
    balance_of_valid b.lambda (headPart b K) (cutPart b hG K)
      (by rw [length_capList, rows_base]) (getD_lamL b)
      (fun i => (partD_headPart b hKn i).symm) hcap
      (by rw [length_headList]; exact hKn) hGt hv₁
  have bal₂ : b.nu.size = (cutPart b hG K).size + (tailPart b K).size :=
    balance_of_valid (cutPart b hG K) (tailPart b K) b.nu (length_nuL b) hcap
      (fun i => (partD_tailPart b K i).symm) (getD_nuL b)
      (by rw [length_tailList, length_muL]; omega) hGb hv₂
  have hr₁ : Represents (topBoundary b hG K bal₁) (lamL b) (headList (muL b) K)
      (capList (base (lamL b) (nuL b)) K) :=
    ⟨by rw [length_capList, rows_base], getD_lamL b, fun i => (partD_headPart b hKn i).symm,
      hcap⟩
  have hr₂ : Represents (botBoundary b hG K bal₂) (capList (base (lamL b) (nuL b)) K)
      (tailList (muL b) K) (nuL b) :=
    ⟨length_nuL b, hcap, fun i => (partD_tailPart b K i).symm, getD_nuL b⟩
  have hc₁ : HiveLRCells.Contained (topBoundary b hG K bal₁) := fun r => by
    have h := inn_le_cap hG r.val K
    rw [LeanUniform.inn_base', partD_of_lt _ r.isLt] at h
    exact h
  have hc₂ : HiveLRCells.Contained (botBoundary b hG K bal₂) := fun r => by
    have h := cap_le_out (base (lamL b) (nuL b)) r.val K
    rw [LeanUniform.out_base', partD_of_lt _ r.isLt] at h
    exact h
  refine ⟨topBoundary b hG K bal₁, botBoundary b hG K bal₂, fun i => rfl,
    fun i => ?_, fun i => ?_, fun i => ?_, fun i => rfl, fun i => ?_, fun t => ?_⟩
  · show partD (cutPart b hG K) i = depthEnd b i K
    rw [partD_cutPart, cap_base]
  · show partD (headPart b K) i = if i < K then partD b.mu i else 0
    rw [partD_headPart b hKn i, getD_headList, getD_muL]
  · show partD (cutPart b hG K) i = depthEnd b i K
    rw [partD_cutPart, cap_base]
  · show partD (tailPart b K) i = partD b.mu (i + K)
    by_cases h : i < n
    · exact partD_of_lt _ h
    · rw [partD_of_ge _ h, partD_of_ge _ (show ¬ (i + K < n) by omega)]
  · have hSt := TwoLetterStretch.good_scaled hG t
    have hKt : K ≤ (dilate t (muL b)).length := by
      rw [length_dilate, length_muL]
      exact hKn
    have A := valid_count hSt
      (SchurBridge.stretched_count (SchurBridge.represents_canonical b) hcont t)
    have B₁ := valid_count (TwoLetterStretch.good_scaled hGt t)
      (SchurBridge.stretched_count hr₁ hc₁ t)
    have B₂ := valid_count (TwoLetterStretch.good_scaled hGb t)
      (SchurBridge.stretched_count hr₂ hc₂ t)
    rw [← top_scaled, ← headList_dilate] at B₁
    rw [← bot_scaled, ← tailList_dilate] at B₂
    exact count_unique A (cut_count hSt hKt (cut_scaled hC t) B₁ B₂)

end ArraysWindow

#print axioms ArraysWindow.balance_of_valid
#print axioms ArraysWindow.cut_factorization
