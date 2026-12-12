import TriContentFixture
import TriContentScope

namespace Day12Sign

open GeneralLR TwoLetter TwoLetterStretch
open HiveFlowTransport (Partition PartitionBoundary)
open SchurBridge (partD partD_of_lt partD_of_ge)
open LeanSigns (nonemptyRows evalNat fact size_eq_rsum getD_addList getD_map_mul)

def StrictCoeffs (coeffs : List Nat) : Prop :=
  ∀ index, index < coeffs.length → 0 < coeffs.getD index 0

theorem strict_one : StrictCoeffs [1] := by
  intro index bound
  have : index = 0 := by simp at bound; omega
  subst index
  exact Nat.zero_lt_one

theorem strict_mulAff {slope offset : Nat} {coeffs : List Nat}
    (hs : 0 < slope) (ho : 0 < offset) (positive : StrictCoeffs coeffs)
    (nonempty : 0 < coeffs.length) : StrictCoeffs (mulAff slope offset coeffs) := by
  intro index bound
  rw [length_mulAff] at bound
  rw [mulAff, getD_addList, getD_map_mul]
  by_cases inside : index < coeffs.length
  · have right := Nat.mul_pos ho (positive index inside)
    omega
  · cases index with
    | zero => omega
    | succ prev =>
      rw [List.getD_cons_succ, getD_map_mul]
      have left := Nat.mul_pos hs (positive prev (by omega))
      omega

theorem strict_affOn {slope offset : Nat} {coeffs : List Nat}
    (hs : 0 < slope) (ho : 0 < offset) (positive : StrictCoeffs coeffs)
    (nonempty : 0 < coeffs.length) (steps : Nat) :
    StrictCoeffs (affOn slope offset steps coeffs) := by
  induction steps with
  | zero => exact positive
  | succ steps prev =>
    exact strict_mulAff hs (by omega : 0 < offset + steps) prev (by rw [length_affOn]; omega)

theorem tri_content_strict {rank steps first second : Nat} (boundary : PartitionBoundary rank)
    (wide : WideTriContent first second boundary) (rows : nonemptyRows boundary = steps + 3)
    (third : 0 < second) :
    1 ≤ signedMultiplicity boundary ∧ 0 < fact (steps + 1) * fact steps ∧
    ∃ coeffs : List Nat, StrictCoeffs coeffs ∧
      coeffs.length = 2 * steps + 1 + (if first = second then 0 else 1) ∧
      ∀ scale : Nat, fact (steps + 1) * fact steps * EhrhartCells.signedStretch boundary scale =
        evalNat coeffs scale := by
  obtain ⟨baseCount, _, len, _, cert⟩ := tri_content_positivity boundary wide rows
  have order := wide.le
  refine ⟨baseCount, Nat.mul_pos (fact_pos' _) (fact_pos' _), ?_⟩
  by_cases equal : first = second
  · subst first
    refine ⟨affOn second 1 steps (affOn second 2 steps [1]), ?_, ?_, ?_⟩
    · exact strict_affOn third (by decide) (strict_affOn third (by decide) strict_one
        (by decide) steps) (by rw [length_affOn]; simp; omega) steps
    · simp [length_affOn]
      omega
    · intro scale
      rw [cert, evalNat_triCoeffs, evalNat_affOn, evalNat_affOn]
      simp [evalNat]
  · refine ⟨triCoeffs first second steps, ?_, by rw [len, if_neg equal], cert⟩
    have seed := strict_mulAff (by omega : 0 < first - second) Nat.zero_lt_one strict_one
      (by decide)
    have middle := strict_affOn (by omega : 0 < first) (by decide : 0 < 2) seed
      (by rw [length_mulAff]; omega) steps
    exact strict_affOn third Nat.zero_lt_one middle
      (by rw [length_affOn, length_mulAff]; omega) steps

def muEven (steps : Nat) : Partition (steps + 3) where
  part index := if index.val = 0 then 2 * steps + 2 else if index.val < 3 then 2 else 0
  decreasing left right order := by
    change left.val ≤ right.val at order
    repeat' first | omega | split

theorem muEven_rest (steps index : Nat) (later : 3 ≤ index) :
    partD (muEven steps) index = 0 := by
  by_cases inside : index < steps + 3
  · rw [partD_of_lt _ inside]
    simp [muEven, show index ≠ 0 by omega, Nat.not_lt.mpr later]
  · exact partD_of_ge _ inside

theorem muEven_size (steps : Nat) : (muEven steps).size = (muT steps).size := by
  rw [size_eq_rsum, size_eq_rsum]
  have evenSum := rsum_head_three (f := fun index => (partD (muEven steps) index : Int))
    (fun index later => by simp [muEven_rest steps index later]) steps
  have oddSum := rsum_head_three (f := fun index => (partD (muT steps) index : Int))
    (fun index later => by simp [partD_muT_rest steps index later]) steps
  rw [evenSum, oddSum, partD_muT_zero, partD_muT_one, partD_muT_two,
    partD_of_lt (i := 0) _ (by omega), partD_of_lt (i := 1) _ (by omega),
    partD_of_lt (i := 2) _ (by omega)]
  simp [muEven]
  omega

def evenFix (steps : Nat) : PartitionBoundary (steps + 3) where
  lambda := lamT steps
  nu := nuT steps
  mu := muEven steps
  balance := by rw [muEven_size, triFix_balance]

theorem evenFix_wide (steps : Nat) : WideTriContent 2 2 (evenFix steps) where
  strip := (triFix_wide steps).strip
  contained := (triFix_wide steps).contained
  wide := (triFix_wide steps).wide
  mu_one := by rw [partD_of_lt (i := 1) _ (by omega)]; rfl
  mu_two := by rw [partD_of_lt (i := 2) _ (by omega)]; rfl
  mu_rest := muEven_rest steps

theorem every_degree_from_two (degree : Nat) (lower : 2 ≤ degree) :
    ∃ boundary : PartitionBoundary (degree / 2 + 3),
      (1 ≤ partD boundary.lambda 2 ∧ 1 ≤ partD boundary.mu 2 ∧ 1 ≤ partD boundary.nu 2) ∧
      1 ≤ signedMultiplicity boundary ∧ 0 < fact (degree / 2 + 1) * fact (degree / 2) ∧
      ∃ coeffs : List Nat, StrictCoeffs coeffs ∧ coeffs.length = degree + 1 ∧
        ∀ scale : Nat, fact (degree / 2 + 1) * fact (degree / 2) *
          EhrhartCells.signedStretch boundary scale = evalNat coeffs scale := by
  let steps := degree / 2
  have enough : 4 ≤ steps + 3 := by unfold steps; omega
  by_cases parity : degree % 2 = 0
  · have wide := evenFix_wide steps
    have rows : nonemptyRows (evenFix steps) = steps + 3 := triFix_rows steps
    obtain ⟨positive, denominator, coeffs, strict, len, cert⟩ :=
      tri_content_strict _ wide rows (by decide)
    refine ⟨evenFix steps, wide.three_parts (rows.symm ▸ enough) (by decide),
      positive, denominator, coeffs, strict, ?_, cert⟩
    simp [steps] at len
    omega
  · have wide := triFix_wide steps
    have rows := triFix_rows steps
    obtain ⟨positive, denominator, coeffs, strict, len, cert⟩ :=
      tri_content_strict _ wide rows (by decide)
    refine ⟨triFix steps, wide.three_parts (rows.symm ▸ enough) (by decide),
      positive, denominator, coeffs, strict, ?_, cert⟩
    simp [steps] at len
    omega

end Day12Sign

#print Day12Sign.StrictCoeffs
#check @Day12Sign.tri_content_strict
#print axioms Day12Sign.tri_content_strict
#check @Day12Sign.every_degree_from_two
#print axioms Day12Sign.every_degree_from_two
