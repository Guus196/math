import ArraysRows

/-!
# Row-cut factorization of the actual stretched LR coefficient (day 12, `arrays`)

`ContentRowCut b K`: `K ≤ n` and `Σ_{l<K} μ_l = Σ_{i<K} (ν_i - λ_i)`, i.e. the letters `< K`
exactly fill the rows `< K` of `ν/λ` (this is the row form of the factorization theorem of
King, Tollu and Toumazet).

**Main result** (`rowcut_factorization`). If `ContentRowCut b K` and `c^ν_{λμ} ≥ 1`, then there
are boundaries `b₁, b₂` of the same rank with

* `λ₁, ν₁, μ₁` = the first `K` parts of `λ, ν, μ` (the other parts `0`),
* `λ₂, ν₂, μ₂` = the parts from index `K` on (`λ₂ i = λ (i + K)`, …),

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

/-! ## Scaling -/

theorem topOut_scaled (lam nu : List Nat) (t K : Nat) :
    topOut (scaled lam nu t) K = dilate t (topOut (base lam nu) K) := by
  apply list_ext_getD
  · simp [topOut, length_dilate, TwoLetterStretch.rows_scaled, rows_base']
  · intro i
    have e1 : (topOut (scaled lam nu t) K).getD i 0 =
        if i < (scaled lam nu t).rows then (if i < K then (scaled lam nu t).out i else 0) else 0 :=
      getD_ofFn_fun (fun x => if x < K then (scaled lam nu t).out x else 0) i
    have e2 : (topOut (base lam nu) K).getD i 0 =
        if i < (base lam nu).rows then (if i < K then (base lam nu).out i else 0) else 0 :=
      getD_ofFn_fun (fun x => if x < K then (base lam nu).out x else 0) i
    rw [e1, SchurBridge.getD_dilate, e2, TwoLetterStretch.rows_scaled, rows_base',
      TwoLetterStretch.out_scaled]
    by_cases h : i < nu.length
    · by_cases h' : i < K
      · rw [if_pos h, if_pos h', if_pos h, if_pos h']
      · rw [if_pos h, if_neg h', if_pos h, if_neg h', Nat.mul_zero]
    · rw [if_neg h, if_neg h, Nat.mul_zero]

theorem topInn_scaled (lam nu : List Nat) (t K : Nat) :
    topInn (scaled lam nu t) K = dilate t (topInn (base lam nu) K) := by
  apply list_ext_getD
  · simp [topInn, length_dilate, TwoLetterStretch.rows_scaled, rows_base']
  · intro i
    have e1 : (topInn (scaled lam nu t) K).getD i 0 =
        if i < (scaled lam nu t).rows then (if i < K then (scaled lam nu t).inn i else 0) else 0 :=
      getD_ofFn_fun (fun x => if x < K then (scaled lam nu t).inn x else 0) i
    have e2 : (topInn (base lam nu) K).getD i 0 =
        if i < (base lam nu).rows then (if i < K then (base lam nu).inn i else 0) else 0 :=
      getD_ofFn_fun (fun x => if x < K then (base lam nu).inn x else 0) i
    rw [e1, SchurBridge.getD_dilate, e2, TwoLetterStretch.rows_scaled, rows_base',
      TwoLetterStretch.inn_scaled]
    by_cases h : i < nu.length
    · by_cases h' : i < K
      · rw [if_pos h, if_pos h', if_pos h, if_pos h']
      · rw [if_pos h, if_neg h', if_pos h, if_neg h', Nat.mul_zero]
    · rw [if_neg h, if_neg h, Nat.mul_zero]

theorem botOut_scaled (lam nu : List Nat) (t K : Nat) :
    botOut (scaled lam nu t) K = dilate t (botOut (base lam nu) K) := by
  apply list_ext_getD
  · simp [botOut, length_dilate, TwoLetterStretch.rows_scaled, rows_base']
  · intro i
    have e1 : (botOut (scaled lam nu t) K).getD i 0 =
        if i < (scaled lam nu t).rows then (scaled lam nu t).out (i + K) else 0 :=
      getD_ofFn_fun (fun x => (scaled lam nu t).out (x + K)) i
    have e2 : (botOut (base lam nu) K).getD i 0 =
        if i < (base lam nu).rows then (base lam nu).out (i + K) else 0 :=
      getD_ofFn_fun (fun x => (base lam nu).out (x + K)) i
    rw [e1, SchurBridge.getD_dilate, e2, TwoLetterStretch.rows_scaled, rows_base',
      TwoLetterStretch.out_scaled]
    by_cases h : i < nu.length
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, Nat.mul_zero]

theorem botInn_scaled (lam nu : List Nat) (t K : Nat) :
    botInn (scaled lam nu t) K = dilate t (botInn (base lam nu) K) := by
  apply list_ext_getD
  · simp [botInn, length_dilate, TwoLetterStretch.rows_scaled, rows_base']
  · intro i
    have e1 : (botInn (scaled lam nu t) K).getD i 0 =
        if i < (scaled lam nu t).rows then (scaled lam nu t).inn (i + K) else 0 :=
      getD_ofFn_fun (fun x => (scaled lam nu t).inn (x + K)) i
    have e2 : (botInn (base lam nu) K).getD i 0 =
        if i < (base lam nu).rows then (base lam nu).inn (i + K) else 0 :=
      getD_ofFn_fun (fun x => (base lam nu).inn (x + K)) i
    rw [e1, SchurBridge.getD_dilate, e2, TwoLetterStretch.rows_scaled, rows_base',
      TwoLetterStretch.inn_scaled]
    by_cases h : i < nu.length
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, Nat.mul_zero]

theorem rowTop_scaled (lam nu : List Nat) (t K : Nat) :
    rowTop (scaled lam nu t) K = scaled (topInn (base lam nu) K) (topOut (base lam nu) K) t := by
  show Skew.mk (topOut (scaled lam nu t) K) (topInn (scaled lam nu t) K) =
    Skew.mk (dilate t (topOut (base lam nu) K)) (dilate t (topInn (base lam nu) K))
  rw [topOut_scaled, topInn_scaled]

theorem rowBot_scaled (lam nu : List Nat) (t K : Nat) :
    rowBot (scaled lam nu t) K = scaled (botInn (base lam nu) K) (botOut (base lam nu) K) t := by
  show Skew.mk (botOut (scaled lam nu t) K) (botInn (scaled lam nu t) K) =
    Skew.mk (dilate t (botOut (base lam nu) K)) (dilate t (botInn (base lam nu) K))
  rw [botOut_scaled, botInn_scaled]

theorem wd_scaled {lam nu : List Nat} (hG : Good (base lam nu)) (t i : Nat) :
    wd (scaled lam nu t) i = (t : Int) * wd (base lam nu) i := by
  rw [wd_eq (TwoLetterStretch.good_scaled hG t), wd_eq hG, TwoLetterStretch.out_scaled,
    TwoLetterStretch.inn_scaled, Int.natCast_mul, Int.natCast_mul, Int.mul_sub]

theorem rowcut_scaled {lam nu μ : List Nat} (hG : Good (base lam nu)) {K : Nat}
    (h : RowCut (base lam nu) μ K) (t : Nat) : RowCut (scaled lam nu t) (dilate t μ) K := by
  unfold RowCut at h ⊢
  have e1 : rsum (fun l => ((dilate t μ).getD l 0 : Int)) K =
      (t : Int) * rsum (fun l => (μ.getD l 0 : Int)) K := by
    rw [← TwoLetter.rsum_mul]
    exact rs_congr K (fun l _ => by rw [SchurBridge.getD_dilate, Int.natCast_mul])
  have e2 : rsum (fun i => wd (scaled lam nu t) i) K = (t : Int) * rsum (fun i => wd (base lam nu) i) K := by
    rw [← TwoLetter.rsum_mul]
    exact rs_congr K (fun i _ => wd_scaled hG t i)
  rw [e1, e2, h]

theorem anti_dilate {μ : List Nat} (hμ : ∀ k, μ.getD (k + 1) 0 ≤ μ.getD k 0) (t : Nat) :
    ∀ k, (dilate t μ).getD (k + 1) 0 ≤ (dilate t μ).getD k 0 := fun k => by
  rw [SchurBridge.getD_dilate, SchurBridge.getD_dilate]
  exact Nat.mul_le_mul_left t (hμ k)

/-! ## The row cut on a partition boundary -/

/-- **Row cut of a boundary at `K`.** -/
def ContentRowCut {n : Nat} (b : PartitionBoundary n) (K : Nat) : Prop :=
  K ≤ n ∧ rsum (fun l => (partD b.mu l : Int)) K =
    rsum (fun i => (partD b.nu i : Int) - partD b.lambda i) K

theorem rowcut_of_content {n : Nat} {b : PartitionBoundary n} (hG : Good (base (lamL b) (nuL b)))
    {K : Nat} (h : ContentRowCut b K) : RowCut (base (lamL b) (nuL b)) (muL b) K := by
  show rsum (fun l => ((muL b).getD l 0 : Int)) K = rsum (fun i => wd (base (lamL b) (nuL b)) i) K
  have e1 : rsum (fun l => ((muL b).getD l 0 : Int)) K = rsum (fun l => (partD b.mu l : Int)) K :=
    rs_congr K (fun l _ => by rw [getD_muL])
  have e2 : rsum (fun i => wd (base (lamL b) (nuL b)) i) K =
      rsum (fun i => (partD b.nu i : Int) - partD b.lambda i) K :=
    rs_congr K (fun i _ => by rw [wd_eq hG, LeanUniform.out_base', LeanUniform.inn_base'])
  rw [e1, e2]
  exact h.2

/-- The first `K` parts of a partition. -/
def truncP {n : Nat} (p : Partition n) (K : Nat) : Partition n where
  part i := if (i : Nat) < K then partD p i else 0
  decreasing i i' h := by
    have h' : (i : Nat) ≤ i' := h
    show (if (i' : Nat) < K then partD p i' else 0) ≤ (if (i : Nat) < K then partD p i else 0)
    by_cases c : (i' : Nat) < K
    · rw [if_pos c, if_pos (by omega)]
      exact partD_anti_le p h'
    · rw [if_neg c]
      exact Nat.zero_le _

/-- The parts of a partition from index `K` on. -/
def shiftP {n : Nat} (p : Partition n) (K : Nat) : Partition n where
  part i := partD p (i + K)
  decreasing i i' h := partD_anti_le p (Nat.add_le_add_right (show (i : Nat) ≤ i' from h) K)

theorem partD_truncP {n : Nat} (p : Partition n) (K i : Nat) :
    partD (truncP p K) i = if i < K then partD p i else 0 := by
  by_cases h : i < n
  · exact partD_of_lt _ h
  · rw [partD_of_ge _ h, partD_of_ge _ h]
    by_cases h' : i < K
    · rw [if_pos h']
    · rw [if_neg h']

theorem partD_shiftP {n : Nat} (p : Partition n) (K i : Nat) :
    partD (shiftP p K) i = partD p (i + K) := by
  by_cases h : i < n
  · exact partD_of_lt _ h
  · rw [partD_of_ge _ h, partD_of_ge _ (show ¬ (i + K < n) by omega)]

/-! ## The two boundaries of a row cut -/

def rowTopBoundary {n : Nat} (b : PartitionBoundary n) (K : Nat)
    (bal : (truncP b.nu K).size = (truncP b.lambda K).size + (headPart b K).size) :
    PartitionBoundary n where
  lambda := truncP b.lambda K
  mu := headPart b K
  nu := truncP b.nu K
  balance := bal

def rowBotBoundary {n : Nat} (b : PartitionBoundary n) (K : Nat)
    (bal : (shiftP b.nu K).size = (shiftP b.lambda K).size + (tailPart b K).size) :
    PartitionBoundary n where
  lambda := shiftP b.lambda K
  mu := tailPart b K
  nu := shiftP b.nu K
  balance := bal

theorem rowcut_factorization {n : Nat} (b : PartitionBoundary n) {K : Nat}
    (hK : ContentRowCut b K) (hc : 1 ≤ EhrhartCells.signedStretch b 1) :
    ∃ b₁ b₂ : PartitionBoundary n,
      (∀ i, partD b₁.lambda i = if i < K then partD b.lambda i else 0) ∧
      (∀ i, partD b₁.nu i = if i < K then partD b.nu i else 0) ∧
      (∀ i, partD b₁.mu i = if i < K then partD b.mu i else 0) ∧
      (∀ i, partD b₂.lambda i = partD b.lambda (i + K)) ∧
      (∀ i, partD b₂.nu i = partD b.nu (i + K)) ∧
      (∀ i, partD b₂.mu i = partD b.mu (i + K)) ∧
      ∀ t, EhrhartCells.signedStretch b t =
        EhrhartCells.signedStretch b₁ t * EhrhartCells.signedStretch b₂ t := by
  have hcont := LeanUniform.contained_of_pos hc
  have hG := LeanUniform.good_base hcont
  have hKn := hK.1
  have hC := rowcut_of_content hG hK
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
  have hR : K ≤ (base (lamL b) (nuL b)).rows := by rw [rows_base]; exact hKn
  have hμ : ∀ k, (muL b).getD (k + 1) 0 ≤ (muL b).getD k 0 := fun k => by
    rw [getD_muL, getD_muL]
    exact LeanUniform.partD_anti' b.mu k
  have hlow : ∀ i, K ≤ i → pre (AnyContent.toVec hG T).val i K = 0 :=
    fun _ hi => rowcut_low hv hKμ hC hi
  have hGt : Good (base (topInn (base (lamL b) (nuL b)) K) (topOut (base (lamL b) (nuL b)) K)) :=
    rt_good hG K
  have hGb : Good (base (botInn (base (lamL b) (nuL b)) K) (botOut (base (lamL b) (nuL b)) K)) :=
    rb_good hG K
  have hv₁ : Valid (base (topInn (base (lamL b) (nuL b)) K) (topOut (base (lamL b) (nuL b)) K))
      (headList (muL b) K) (topRows K (AnyContent.toVec hG T).val) :=
    top_rows_valid hG hKμ hv hlow
  have hv₂ : Valid (base (botInn (base (lamL b) (nuL b)) K) (botOut (base (lamL b) (nuL b)) K))
      (tailList (muL b) K) (botRows K (AnyContent.toVec hG T).val) :=
    bot_rows_valid hG hKμ hv hlow
  have tIn : ∀ i, (topInn (base (lamL b) (nuL b)) K).getD i 0 = partD (truncP b.lambda K) i :=
    fun i => by
      have e : (topInn (base (lamL b) (nuL b)) K).getD i 0 = (rowTop (base (lamL b) (nuL b)) K).inn i :=
        rfl
      rw [e, rt_inn hG, LeanUniform.inn_base', partD_truncP]
  have tOut : ∀ i, (topOut (base (lamL b) (nuL b)) K).getD i 0 = partD (truncP b.nu K) i :=
    fun i => by
      have e : (topOut (base (lamL b) (nuL b)) K).getD i 0 = (rowTop (base (lamL b) (nuL b)) K).out i :=
        rfl
      rw [e, rt_out, LeanUniform.out_base', partD_truncP]
  have bIn : ∀ i, (botInn (base (lamL b) (nuL b)) K).getD i 0 = partD (shiftP b.lambda K) i :=
    fun i => by
      have e : (botInn (base (lamL b) (nuL b)) K).getD i 0 = (rowBot (base (lamL b) (nuL b)) K).inn i :=
        rfl
      rw [e, rb_inn hG, LeanUniform.inn_base', partD_shiftP]
  have bOut : ∀ i, (botOut (base (lamL b) (nuL b)) K).getD i 0 = partD (shiftP b.nu K) i :=
    fun i => by
      have e : (botOut (base (lamL b) (nuL b)) K).getD i 0 = (rowBot (base (lamL b) (nuL b)) K).out i :=
        rfl
      rw [e, rb_out, LeanUniform.out_base', partD_shiftP]
  have lenT : (topOut (base (lamL b) (nuL b)) K).length = n := by
    rw [show (topOut (base (lamL b) (nuL b)) K).length = (rowTop (base (lamL b) (nuL b)) K).rows
      from rfl, rt_rows, rows_base]
  have lenB : (botOut (base (lamL b) (nuL b)) K).length = n := by
    rw [show (botOut (base (lamL b) (nuL b)) K).length = (rowBot (base (lamL b) (nuL b)) K).rows
      from rfl, rb_rows, rows_base]
  have bal₁ : (truncP b.nu K).size = (truncP b.lambda K).size + (headPart b K).size :=
    balance_of_valid (truncP b.lambda K) (headPart b K) (truncP b.nu K) lenT tIn
      (fun i => (partD_headPart b hKn i).symm) tOut
      (by rw [length_headList]; exact hKn) hGt hv₁
  have bal₂ : (shiftP b.nu K).size = (shiftP b.lambda K).size + (tailPart b K).size :=
    balance_of_valid (shiftP b.lambda K) (tailPart b K) (shiftP b.nu K) lenB bIn
      (fun i => (partD_tailPart b K i).symm) bOut
      (by rw [length_tailList, length_muL]; omega) hGb hv₂
  have hr₁ : Represents (rowTopBoundary b K bal₁) (topInn (base (lamL b) (nuL b)) K)
      (headList (muL b) K) (topOut (base (lamL b) (nuL b)) K) :=
    ⟨lenT, tIn, fun i => (partD_headPart b hKn i).symm, tOut⟩
  have hr₂ : Represents (rowBotBoundary b K bal₂) (botInn (base (lamL b) (nuL b)) K)
      (tailList (muL b) K) (botOut (base (lamL b) (nuL b)) K) :=
    ⟨lenB, bIn, fun i => (partD_tailPart b K i).symm, bOut⟩
  have hc₁ : HiveLRCells.Contained (rowTopBoundary b K bal₁) := fun r => by
    have h := hGt.inn_le r.val
    change (topInn (base (lamL b) (nuL b)) K).getD r.val 0 ≤
      (topOut (base (lamL b) (nuL b)) K).getD r.val 0 at h
    rw [tIn, tOut, partD_of_lt _ r.isLt, partD_of_lt _ r.isLt] at h
    exact h
  have hc₂ : HiveLRCells.Contained (rowBotBoundary b K bal₂) := fun r => by
    have h := hGb.inn_le r.val
    change (botInn (base (lamL b) (nuL b)) K).getD r.val 0 ≤
      (botOut (base (lamL b) (nuL b)) K).getD r.val 0 at h
    rw [bIn, bOut, partD_of_lt _ r.isLt, partD_of_lt _ r.isLt] at h
    exact h
  refine ⟨rowTopBoundary b K bal₁, rowBotBoundary b K bal₂, fun i => partD_truncP _ K i,
    fun i => partD_truncP _ K i, fun i => ?_, fun i => partD_shiftP _ K i,
    fun i => partD_shiftP _ K i, fun i => ?_, fun t => ?_⟩
  · show partD (headPart b K) i = if i < K then partD b.mu i else 0
    rw [partD_headPart b hKn i, getD_headList, getD_muL]
  · show partD (tailPart b K) i = partD b.mu (i + K)
    by_cases h : i < n
    · exact partD_of_lt _ h
    · rw [partD_of_ge _ h, partD_of_ge _ (show ¬ (i + K < n) by omega)]
  · have hSt := TwoLetterStretch.good_scaled hG t
    have hKt : K ≤ (dilate t (muL b)).length := by
      rw [length_dilate, length_muL]
      exact hKn
    have hRt : K ≤ (scaled (lamL b) (nuL b) t).rows := by
      rw [TwoLetterStretch.rows_scaled, length_nuL]
      exact hKn
    have A := valid_count hSt
      (SchurBridge.stretched_count (SchurBridge.represents_canonical b) hcont t)
    have B₁ := valid_count (TwoLetterStretch.good_scaled hGt t)
      (SchurBridge.stretched_count hr₁ hc₁ t)
    have B₂ := valid_count (TwoLetterStretch.good_scaled hGb t)
      (SchurBridge.stretched_count hr₂ hc₂ t)
    rw [← rowTop_scaled, ← headList_dilate] at B₁
    rw [← rowBot_scaled, ← tailList_dilate] at B₂
    exact count_unique A (rowcut_count hSt hKt hRt (anti_dilate hμ t) (rowcut_scaled hG hC t) B₁ B₂)

end ArraysWindow

#print axioms ArraysWindow.rowcut_factorization
