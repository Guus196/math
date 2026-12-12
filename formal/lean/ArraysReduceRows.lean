import ArraysFulton
import ArraysRowsBridge

/-!
# The reduction with row cuts as well (day 12, `arrays`)

`ArraysReduce`/`ArraysFulton` reduce KTT 3.3 to boundaries without a **full cut**.  With the
row-cut factorization `rowcut_factorization` (`ArraysRowsBridge`) the same induction on the
support of `μ` also splits at **row cuts** `Σ_{l<K} μ_l = Σ_{i<K} (ν_i - λ_i)`.  Hence the
hypotheses are needed only for `CutRowIrreducible` boundaries: no full cut and no row cut
strictly inside the support of `μ`, and (by Fulton/KTW in every rank) `c ≥ 2`.

* `reduce_rows_at`: per-`c` reduction;
* `ktt33_at_of_cutrow_irreducible`: KTT 3.3 at `c₀` from any uniform degree bound `D` on the
  `CutRowIrreducible` boundaries whose coefficient is a divisor `≥ 2` of `c₀`;
* `ktt33_of_cutrow_irreducible`: KTT 3.3 for every `c` from a growth bound `C · t^g(c)` on the
  `CutRowIrreducible` boundaries with `c ≥ 2`, for any `g` with `g c₁ + g c₂ ≤ g (c₁ c₂)`.
-/

namespace ArraysWindow

open HiveFlowTransport (PartitionBoundary)
open SchurBridge (partD partD_of_ge)

/-- No full cut and no row cut strictly inside the support `0 < K < m` of the content. -/
def CutRowIrreducible {n : Nat} (b : PartitionBoundary n) (m : Nat) : Prop :=
  (∀ l, m ≤ l → partD b.mu l = 0) ∧
    ∀ K, 0 < K → K < m → ¬ ContentCut b K ∧ ¬ ContentRowCut b K

theorem CutRowIrreducible.cut {n : Nat} {b : PartitionBoundary n} {m : Nat}
    (h : CutRowIrreducible b m) : CutIrreducible b m :=
  ⟨h.1, fun K h0 hK => (h.2 K h0 hK).1⟩

/-- One splitting step of the induction, for either kind of cut. -/
theorem split_bound (g : Nat → Nat)
    (hg : ∀ c₁ c₂, 1 ≤ c₁ → 1 ≤ c₂ → g c₁ + g c₂ ≤ g (c₁ * c₂)) (c₀ N : Nat)
    (ih : ∀ (m n : Nat) (b : PartitionBoundary n), m ≤ N →
      (∀ l, m ≤ l → partD b.mu l = 0) → 1 ≤ EhrhartCells.signedStretch b 1 →
      EhrhartCells.signedStretch b 1 ∣ c₀ →
        ∃ C : Nat, ∀ t, 1 ≤ t →
          EhrhartCells.signedStretch b t ≤ C * t ^ g (EhrhartCells.signedStretch b 1))
    {m n K : Nat} (b b₁ b₂ : PartitionBoundary n) (hm : m ≤ N + 1) (h0 : 0 < K) (hKm : K < m)
    (hs : ∀ l, m ≤ l → partD b.mu l = 0) (pos : 1 ≤ EhrhartCells.signedStretch b 1)
    (hd : EhrhartCells.signedStretch b 1 ∣ c₀)
    (m1 : ∀ i, partD b₁.mu i = if i < K then partD b.mu i else 0)
    (m2 : ∀ i, partD b₂.mu i = partD b.mu (i + K))
    (fac : ∀ t, EhrhartCells.signedStretch b t =
      EhrhartCells.signedStretch b₁ t * EhrhartCells.signedStretch b₂ t) :
    ∃ C : Nat, ∀ t, 1 ≤ t →
      EhrhartCells.signedStretch b t ≤ C * t ^ g (EhrhartCells.signedStretch b 1) := by
  obtain ⟨p1, p2⟩ := factor_pos (fac 1) pos
  have d1 : EhrhartCells.signedStretch b₁ 1 ∣ c₀ :=
    Nat.dvd_trans (by rw [fac 1]; exact Nat.dvd_mul_right _ _) hd
  have d2 : EhrhartCells.signedStretch b₂ 1 ∣ c₀ :=
    Nat.dvd_trans (by rw [fac 1]; exact Nat.dvd_mul_left _ _) hd
  obtain ⟨C₁, h₁⟩ := ih K n b₁ (by omega)
    (fun l hl => by rw [m1 l, if_neg (by omega)]) p1 d1
  obtain ⟨C₂, h₂⟩ := ih (m - K) n b₂ (by omega)
    (fun l hl => by rw [m2 l]; exact hs (l + K) (by omega)) p2 d2
  have hG : g (EhrhartCells.signedStretch b₁ 1) + g (EhrhartCells.signedStretch b₂ 1) ≤
      g (EhrhartCells.signedStretch b 1) := by
    rw [fac 1]
    exact hg _ _ p1 p2
  exact ⟨C₁ * C₂, growth_mul g fac hG h₁ h₂⟩

theorem reduce_rows_aux (g : Nat → Nat)
    (hg : ∀ c₁ c₂, 1 ≤ c₁ → 1 ≤ c₂ → g c₁ + g c₂ ≤ g (c₁ * c₂)) (c₀ : Nat)
    (hirr : ∀ (n : Nat) (b : PartitionBoundary n) (m : Nat), CutRowIrreducible b m →
      1 ≤ EhrhartCells.signedStretch b 1 → EhrhartCells.signedStretch b 1 ∣ c₀ →
        ∃ C : Nat, ∀ t, 1 ≤ t →
          EhrhartCells.signedStretch b t ≤ C * t ^ g (EhrhartCells.signedStretch b 1))
    (N : Nat) : ∀ (m n : Nat) (b : PartitionBoundary n), m ≤ N →
      (∀ l, m ≤ l → partD b.mu l = 0) → 1 ≤ EhrhartCells.signedStretch b 1 →
      EhrhartCells.signedStretch b 1 ∣ c₀ →
        ∃ C : Nat, ∀ t, 1 ≤ t →
          EhrhartCells.signedStretch b t ≤ C * t ^ g (EhrhartCells.signedStretch b 1) := by
  induction N with
  | zero =>
    intro m n b hm hs pos hd
    exact hirr n b m ⟨hs, fun K h0 hK => absurd hK (by omega)⟩ pos hd
  | succ N ih =>
    intro m n b hm hs pos hd
    by_cases hcut : ∃ K, 0 < K ∧ K < m ∧ ContentCut b K
    · obtain ⟨K, h0, hKm, hK⟩ := hcut
      obtain ⟨b₁, b₂, _, _, m1, _, _, m2, fac⟩ := cut_factorization b hK pos
      exact split_bound g hg c₀ N ih b b₁ b₂ hm h0 hKm hs pos hd m1 m2 fac
    · by_cases hrow : ∃ K, 0 < K ∧ K < m ∧ ContentRowCut b K
      · obtain ⟨K, h0, hKm, hK⟩ := hrow
        obtain ⟨b₁, b₂, _, _, m1, _, _, m2, fac⟩ := rowcut_factorization b hK pos
        exact split_bound g hg c₀ N ih b b₁ b₂ hm h0 hKm hs pos hd m1 m2 fac
      · exact hirr n b m ⟨hs, fun K h0 hK =>
          ⟨fun hc => hcut ⟨K, h0, hK, hc⟩, fun hc => hrow ⟨K, h0, hK, hc⟩⟩⟩ pos hd

/-- **Per-`c` reduction to boundaries without full cuts and row cuts.** -/
theorem reduce_rows_at (g : Nat → Nat)
    (hg : ∀ c₁ c₂, 1 ≤ c₁ → 1 ≤ c₂ → g c₁ + g c₂ ≤ g (c₁ * c₂)) (c₀ : Nat)
    (hirr : ∀ (n : Nat) (b : PartitionBoundary n) (m : Nat), CutRowIrreducible b m →
      1 ≤ EhrhartCells.signedStretch b 1 → EhrhartCells.signedStretch b 1 ∣ c₀ →
        ∃ C : Nat, ∀ t, 1 ≤ t →
          EhrhartCells.signedStretch b t ≤ C * t ^ g (EhrhartCells.signedStretch b 1)) :
    ∀ (n : Nat) (b : PartitionBoundary n), EhrhartCells.signedStretch b 1 = c₀ → 1 ≤ c₀ →
      ∃ C : Nat, ∀ t, 1 ≤ t → EhrhartCells.signedStretch b t ≤ C * t ^ g c₀ := by
  intro n b base hc
  obtain ⟨C, hC⟩ := reduce_rows_aux g hg c₀ hirr n n n b (Nat.le_refl n)
    (fun l hl => partD_of_ge _ (by omega)) (by omega) (by rw [base]; exact Nat.dvd_refl _)
  exact ⟨C, fun t ht => by rw [← base]; exact hC t ht⟩

/-- **KTT 3.3 at one value `c₀`, reduced to `CutRowIrreducible` boundaries with
`2 ≤ c ∣ c₀`.** -/
theorem ktt33_at_of_cutrow_irreducible (c₀ : Nat) (hc₀ : 1 ≤ c₀) (D : Nat)
    (hirr : ∀ (n : Nat) (b : PartitionBoundary n) (m : Nat), CutRowIrreducible b m →
      2 ≤ EhrhartCells.signedStretch b 1 → EhrhartCells.signedStretch b 1 ∣ c₀ →
        ∃ C : Nat, ∀ t, 1 ≤ t → EhrhartCells.signedStretch b t ≤ C * t ^ D) :
    ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      EhrhartCells.signedStretch b 1 = c₀ →
        ∃ F ∈ laws, ∀ t : Nat, EhrhartCells.signedStretch b t = F t := by
  have hirr' : ∀ (n : Nat) (b : PartitionBoundary n) (m : Nat), CutRowIrreducible b m →
      1 ≤ EhrhartCells.signedStretch b 1 → EhrhartCells.signedStretch b 1 ∣ c₀ →
        ∃ C : Nat, ∀ t, 1 ≤ t →
          EhrhartCells.signedStretch b t ≤ C * t ^ (D * (EhrhartCells.signedStretch b 1 - 1)) := by
    intro n b m hI pos hd
    by_cases h1 : EhrhartCells.signedStretch b 1 = 1
    · refine ⟨1, fun t ht => ?_⟩
      rw [stretch_eq_one b h1 t, Nat.one_mul]
      exact one_le_pow_of ht _
    · obtain ⟨C, hC⟩ := hirr n b m hI (by omega) hd
      have hD : D ≤ D * (EhrhartCells.signedStretch b 1 - 1) := by
        have : 1 ≤ EhrhartCells.signedStretch b 1 - 1 := by omega
        calc D = D * 1 := (Nat.mul_one D).symm
          _ ≤ D * (EhrhartCells.signedStretch b 1 - 1) := Nat.mul_le_mul_left D this
      exact ⟨C, fun t ht =>
        Nat.le_trans (hC t ht) (Nat.mul_le_mul_left C (Nat.pow_le_pow_right ht hD))⟩
  obtain ⟨laws, hl⟩ := LeanCycles.lr_finite_laws_bounded_degree (D * (c₀ - 1)) c₀ hc₀
  refine ⟨laws, fun n b base => hl n b base ?_⟩
  obtain ⟨C, hC⟩ := reduce_rows_at (fun c => D * (c - 1)) (linear_superadditive D) c₀ hirr' n b
    base hc₀
  exact ⟨C, 1, fun t ht => hC t ht⟩

/-- **KTT 3.3 from `CutRowIrreducible` boundaries with `c ≥ 2`.** -/
theorem ktt33_of_cutrow_irreducible (g : Nat → Nat)
    (hg : ∀ c₁ c₂, 1 ≤ c₁ → 1 ≤ c₂ → g c₁ + g c₂ ≤ g (c₁ * c₂))
    (hirr : ∀ (n : Nat) (b : PartitionBoundary n) (m : Nat), CutRowIrreducible b m →
      2 ≤ EhrhartCells.signedStretch b 1 →
        ∃ C : Nat, ∀ t, 1 ≤ t →
          EhrhartCells.signedStretch b t ≤ C * t ^ g (EhrhartCells.signedStretch b 1)) :
    ∀ c, 1 ≤ c → ∃ laws : List (Nat → Nat), ∀ (n : Nat) (b : PartitionBoundary n),
      EhrhartCells.signedStretch b 1 = c → ∃ F ∈ laws, ∀ t, EhrhartCells.signedStretch b t = F t :=
  LeanCycles.ktt33_iff_degree_bound.mpr ⟨g, fun n b pos => by
    obtain ⟨C, hC⟩ := reduce_rows_at g hg (EhrhartCells.signedStretch b 1)
      (fun n' b' m' hI p _ => by
        by_cases h1 : EhrhartCells.signedStretch b' 1 = 1
        · exact ⟨1, fun t ht => by
            rw [stretch_eq_one b' h1 t, Nat.one_mul]; exact one_le_pow_of ht _⟩
        · exact hirr n' b' m' hI (by omega)) n b rfl pos
    exact ⟨C, 1, fun t ht => hC t ht⟩⟩

end ArraysWindow

#check @ArraysWindow.RowCut
#check @ArraysWindow.rowcut_bijection
#check @ArraysWindow.rowcut_count
#check @ArraysWindow.CutRowIrreducible
#check @ArraysWindow.ContentRowCut
#check @ArraysWindow.rowcut_factorization
#check @ArraysWindow.reduce_rows_at
#check @ArraysWindow.ktt33_at_of_cutrow_irreducible
#check @ArraysWindow.ktt33_of_cutrow_irreducible
#print axioms ArraysWindow.rowcut_factorization
#print axioms ArraysWindow.reduce_rows_at
#print axioms ArraysWindow.ktt33_at_of_cutrow_irreducible
#print axioms ArraysWindow.ktt33_of_cutrow_irreducible
