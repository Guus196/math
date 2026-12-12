import BaryExists

/-!
# Endpoints of the day-12 growth package

Full statements (`#check @…`, all implicit arguments shown) and axiom reports of the main
results, followed by the two earlier statements they connect to.
-/

#check @GrowthBary.bary_span
#check @GrowthBary.fulton_all_ranks
#check @GrowthBary.BaryClosed
#check @GrowthBary.bary_closed_span
#check @GrowthBary.baryClosed_of_sums
#check @GrowthBary.tri_length_le
#check @GrowthBary.chain_le_of_span_zero
#check @GrowthBary.steps_le_pow_of_chain_bound
#check @GrowthBary.stepCount_le_of_bary
#check @GrowthBary.stepCount_le_of_baryClosed
#check @GrowthBary.lr_finite_laws_baryClosed
#check @GrowthBary.lr_finite_laws_sumset
#check @GrowthBary.BaryCertificate
#check @GrowthBary.lr_finite_laws_certificate
#check @GrowthBary.degree_bound_of_class
#check @GrowthBary.degree_bound_baryClosed
#check @GrowthBary.degree_bound_certificate
#check @GrowthBary.FlatOn
#check @GrowthBary.span_of_secure
#check @GrowthBary.FlatFixing
#check @GrowthBary.RelInterior
#check @GrowthBary.flat_fixing_span
#check @GrowthBary.flat_fixing_faces
#check @GrowthBary.flatFixing_of_relInterior
#check @GrowthBary.relInterior_of_flatFixing
#check @GrowthBary.stepCount_le_of_flatFixing
#check @GrowthBary.lr_finite_laws_flatFixing
#check @GrowthBary.degree_bound_flatFixing
#check @GrowthBary.lr_finite_laws_flatFixing_some
#check @GrowthBary.ktt33_of_interior_bound
#check @GrowthBary.degree_bound_flatFixing_some
#check @GrowthBary.relInterior_span
#check @GrowthBary.stepCount_le_of_relInterior
#check @GrowthBary.lr_finite_laws_relInterior
#check @GrowthBary.degree_bound_relInterior
#check @GrowthBary.flatFixing_of_interiorSlack
#check @GrowthBary.interiorLattice_span
#check @GrowthBary.stepCount_le_of_interiorLattice
#check @GrowthBary.lr_finite_laws_interiorLattice
#check @GrowthBary.degree_bound_interiorLattice
#check @GrowthBary.flatFixing_of_baryClosed
#check @GrowthBary.addFiber
#check @GrowthBary.exists_relInterior
#check @GrowthBary.exists_flatFixing
#check @GrowthBary.codegree_exists
#check @GrowthBary.ktt33_of_codegree_bound
#check @GrowthBary.relInterior_add
#check @GrowthBary.flatFixing_succ
#check @GrowthBary.flatFixing_iff_fiber
#check @GrowthBary.flatFixing_of_scaleOne_flats
#check @GrowthBary.stepCount_le_of_scaleOne_flats

-- Earlier definitions and results used here (unchanged):
#check @LeanPlane.secure_sums_of_fixed_flats
#check @LeanCycles.ktt33_iff_degree_bound
#check @HiveEhrhart.InteriorSlack
#check @HiveEhrhart.InteriorLattice

#print axioms GrowthBary.bary_span
#print axioms GrowthBary.fulton_all_ranks
#print axioms GrowthBary.bary_closed_span
#print axioms GrowthBary.baryClosed_of_sums
#print axioms GrowthBary.tri_length_le
#print axioms GrowthBary.chain_le_of_span_zero
#print axioms GrowthBary.steps_le_pow_of_chain_bound
#print axioms GrowthBary.stepCount_le_of_bary
#print axioms GrowthBary.stepCount_le_of_baryClosed
#print axioms GrowthBary.lr_finite_laws_baryClosed
#print axioms GrowthBary.lr_finite_laws_sumset
#print axioms GrowthBary.lr_finite_laws_certificate
#print axioms GrowthBary.degree_bound_of_class
#print axioms GrowthBary.degree_bound_baryClosed
#print axioms GrowthBary.degree_bound_certificate
#print axioms GrowthBary.span_of_secure
#print axioms GrowthBary.flat_fixing_span
#print axioms GrowthBary.flat_fixing_faces
#print axioms GrowthBary.flatFixing_of_relInterior
#print axioms GrowthBary.relInterior_of_flatFixing
#print axioms GrowthBary.stepCount_le_of_flatFixing
#print axioms GrowthBary.lr_finite_laws_flatFixing
#print axioms GrowthBary.degree_bound_flatFixing
#print axioms GrowthBary.lr_finite_laws_flatFixing_some
#print axioms GrowthBary.ktt33_of_interior_bound
#print axioms GrowthBary.degree_bound_flatFixing_some
#print axioms GrowthBary.relInterior_span
#print axioms GrowthBary.stepCount_le_of_relInterior
#print axioms GrowthBary.lr_finite_laws_relInterior
#print axioms GrowthBary.degree_bound_relInterior
#print axioms GrowthBary.flatFixing_of_interiorSlack
#print axioms GrowthBary.interiorLattice_span
#print axioms GrowthBary.stepCount_le_of_interiorLattice
#print axioms GrowthBary.lr_finite_laws_interiorLattice
#print axioms GrowthBary.degree_bound_interiorLattice
#print axioms GrowthBary.flatFixing_of_baryClosed
#print axioms GrowthBary.addFiber
#print axioms GrowthBary.exists_relInterior
#print axioms GrowthBary.exists_flatFixing
#print axioms GrowthBary.codegree_exists
#print axioms GrowthBary.ktt33_of_codegree_bound
#print axioms GrowthBary.relInterior_add
#print axioms GrowthBary.flatFixing_succ
#print axioms GrowthBary.flatFixing_iff_fiber
#print axioms GrowthBary.flatFixing_of_scaleOne_flats
#print axioms GrowthBary.stepCount_le_of_scaleOne_flats
