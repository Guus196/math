import TypeAAlternant

namespace EhrhartCells.TypeA

open GeneralLR HiveEhrhart HiveFlowTransport Laurent PieriAlgebra PieriPartitions

variable {n : Nat}

/-- The weight of a pair of alternant terms after extracting ν+ρ and shifting by ρ. -/
def kostantArgument (b : PartitionBoundary n) (σ τ : List (Fin n)) : Weight n :=
  sub (add (orderedWeight b.lambda σ) (orderedWeight b.mu τ))
    (add (dominantWeight b.nu) staircase)

/-- After multiplying through by the Weyl denominator, the two alternants
act on the inverse kernel to give the coefficient in the K103 Schur product. -/
theorem cleared_product_convolution (b : PartitionBoundary n) :
    (laurentAlternant b.lambda * laurentAlternant b.mu)
      (fun v => (kostant (neg v) : Int)) (add (dominantWeight b.nu) staircase) =
    coefficient (laurentAlternant b.lambda * integralSchur b.mu) (dominantWeight b.nu) := by
  have factor : laurentAlternant b.mu =
      (monomial (staircase : Weight n) * denominator (positiveRoots n)) * integralSchur b.mu := by
    change partitionAlternant (variables n) b.mu = _
    rw [JacobiTrudi.jacobi_trudi, weyl_denominator_laurent]
  have productEq : laurentAlternant b.lambda * laurentAlternant b.mu =
      (monomial (staircase : Weight n) * (laurentAlternant b.lambda * integralSchur b.mu)) *
        denominator (positiveRoots n) := by
    calc
      _ = laurentAlternant b.lambda *
          ((monomial (staircase : Weight n) * denominator (positiveRoots n)) * integralSchur b.mu) :=
        congrArg (laurentAlternant b.lambda * ·) factor
      _ = _ := by
        simp only [mul_assoc]
        rw [mul_left_comm (laurentAlternant b.lambda), mul_comm (denominator (positiveRoots n))]
  rw [productEq]
  simp only [apply_mul, apply_monomial, kostant_inverse]
  have shift : sub (add (dominantWeight b.nu) staircase) staircase = dominantWeight b.nu := by
    funext i
    simp only [add, sub]
    omega
  rw [shift]
  rfl

private theorem signed_as_mul (odd : Bool) (a : Int) : signed odd a = signed odd (1 : Int) * a := by
  cases odd <;> simp [signed, Int.neg_one_mul]

private theorem sum_flatMap_int (xs : List α) (f : α → List Int) :
    sum (xs.flatMap f) = sum (xs.map fun x => sum (f x)) := by
  simpa only [List.map_id_fun, id] using (sum_flatMap xs f id)

/-- The integral coefficient identity for a single arbitrary partition boundary. -/
theorem steinberg_unscaled (b : PartitionBoundary n) :
    (signedMultiplicity b : Int) =
      sum ((determinantOrders n).flatMap (fun σ => (determinantOrders n).map fun τ =>
        signed (σ.2 ^^ τ.2) (1 : Int) * (kostant (kostantArgument b σ.1 τ.1) : Int))) := by
  rw [← coefficient_cleared_schur_product b, ← cleared_product_convolution b]
  rw [laurentAlternant_orders b.lambda, laurentAlternant_orders b.mu]
  simp only [apply_mul, apply_sum, sum_flatMap_int, List.map_map]
  apply congrArg sum
  apply List.map_congr_left
  rintro ⟨σ, oddσ⟩ _
  simp only [Function.comp_apply, apply_signed, apply_monomial, apply_sum, signed_sum]
  apply congrArg sum
  apply List.map_congr_left
  rintro ⟨τ, oddτ⟩ _
  simp only [apply_signed, apply_monomial, ← signed_xor]
  rw [signed_as_mul]
  congr 2
  apply congrArg (fun v : Weight n => kostant v)
  funext i
  simp only [kostantArgument, neg, add, sub]
  omega

/-- Scaling the partitions leaves the staircase fixed and gives K126's affine argument. -/
theorem kostantArgument_scale (b : PartitionBoundary n) (σ τ : List (Fin n)) (t : Nat) :
    kostantArgument (b.scale t) σ τ = (steinbergRay b σ τ).at t := by
  funext i
  simp only [kostantArgument, sub, add, orderedWeight, dominantWeight, PartitionBoundary.scale,
    HiveFlowTransport.Partition.scale, Int.natCast_mul, steinbergRay, AffineRay.at, rows_getD,
    Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_comm (t : Int)]
  omega

/-- The desired affine-ray formula, including the zero scale. -/
theorem signedStretch_eq_steinberg_sum (b : PartitionBoundary n) (t : Nat) :
    (signedStretch b t : Int) =
      ((steinbergTerms b).map (fun term => term.1 * (kostant (term.2.at t) : Int))).sum := by
  unfold signedStretch HiveDichotomy.LR.stretch
  rw [steinberg_unscaled, steinbergTerms, ← sum_int_eq_list_sum, List.map_flatMap]
  simp only [List.map_map, Function.comp_apply, kostantArgument_scale, Prod.fst, Prod.snd]
  rfl

/-- K126's `TypeA.SteinbergExpansion` for the concrete Kostant function. -/
theorem steinbergExpansion (b : PartitionBoundary n) : SteinbergExpansion b (@kostant n) :=
  fun t _ => signedStretch_eq_steinberg_sum b t

/-- Any cardinality function for the prescribed K126 fibers gives the same expansion. -/
theorem steinbergExpansion_of_counts (b : PartitionBoundary n) {K : Weight n → Nat}
    (counts : ∀ v, HasCount (RootDecomposition v) (K v)) : SteinbergExpansion b K := by
  have eq : K = kostant := funext (fun v => count_unique (counts v) (kostant_count v))
  rw [eq]
  exact steinbergExpansion b

end EhrhartCells.TypeA
