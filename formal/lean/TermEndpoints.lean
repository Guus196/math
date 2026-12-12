import TermMain
import TermWitness

/-!
# Endpoints of the day-12 `terminal` round

Prints the exact hypotheses (`#print` of the interface definitions and of the two models), the
endpoint types (`#check @`) and their axioms (`#print axioms`). The replay of record
(`build.sh`) fails on any axiom other than `propext`, `Classical.choice`, `Quot.sound`, and if
the number of axiom reports differs from the number of `#print axioms` lines.
-/

/-! ## Interface: the algebraic language (all proved from these definitions) -/

#print TermLin.LField
#print TermLin.LVec
#print TermLin.LAlg
#print TermLin.lcf
#print TermLin.InSpan
#print TermLin.Indep
#print TermLin.Sub
#print TermLin.FinDim
#print TermLin.dim
#print TermLin.colen
#print TermLin.IsIdeal
#print TermLin.princ
#print TermLin.prodF
#print TermLin.genIdeal
#print TermLin.Attained
#print TermLin.bmin
#print TermLin.GenericPosition
#print TermLin.Transversal

/-! ## Interface: the structural terminal data (the unformalized geometry enters here) -/

#print TermLin.JetModel
#print TermLin.AlbaneseModel
#print TermLin.TerminalJet
#print TermLin.LinHom
#print TermLin.AlbaneseTraceModel
#print TermLin.TerminalJetTrace
#print TermLin.Pts
#print TermLin.IrreducibleFamily
#print TermLin.JetModelIrr
#print TermLin.TerminalJetIrr

/-! ## Interface of the effective-lean round used here -/

#print EffLean.JetLengths
#print EffLean.JetData
#print EffLean.Reduction

/-! ## Linear algebra kernel (`TermLinAlg`) -/

#check @TermLin.steinitz
#print axioms TermLin.steinitz
#check @TermLin.extend
#print axioms TermLin.extend
#check @TermLin.grassmann
#print axioms TermLin.grassmann
#check @TermLin.image_bound
#print axioms TermLin.image_bound

/-! ## Lengths of quotients of an Artin algebra (`TermAlgebra`) -/

#check @TermLin.colen_grassmann
#print axioms TermLin.colen_grassmann
#check @TermLin.colen_sup_mul
#print axioms TermLin.colen_sup_mul
#check @TermLin.colen_prod_le
#print axioms TermLin.colen_prod_le
#check @TermLin.product_colen_le
#print axioms TermLin.product_colen_le
#check @TermLin.chain_lengths
#print axioms TermLin.chain_lengths

/-! ## The Albanese rank bound (`TermRank`) -/

#check @TermLin.sub_union
#print axioms TermLin.sub_union
#check @TermLin.transversal_of_large
#print axioms TermLin.transversal_of_large
#check @TermLin.transversal_of_distinct
#print axioms TermLin.transversal_of_distinct
#check @TermLin.rank_bound
#print axioms TermLin.rank_bound

/-! ## The jet certificate (`TermJet`) -/

#check @TermLin.bmin_zero
#print axioms TermLin.bmin_zero
#check @TermLin.product_colen_le'
#print axioms TermLin.product_colen_le'
#check @TermLin.JetModel.b_zero
#print axioms TermLin.JetModel.b_zero
#check @TermLin.JetModel.b_rank
#print axioms TermLin.JetModel.b_rank
#check @TermLin.JetModel.g_zero
#print axioms TermLin.JetModel.g_zero
#check @TermLin.JetModel.factor_bound
#print axioms TermLin.JetModel.factor_bound
#check @TermLin.JetModel.sections
#print axioms TermLin.JetModel.sections
#check @TermLin.JetModel.jetLengths
#print axioms TermLin.JetModel.jetLengths
#check @TermLin.AlbaneseModel.rank_le
#print axioms TermLin.AlbaneseModel.rank_le
#check @TermLin.jetData_of_terminal
#print axioms TermLin.jetData_of_terminal
#check @TermLin.terminal_irregularity_bound
#print axioms TermLin.terminal_irregularity_bound

/-! ## No independent transversal from the trace identity (`TermTrace`) -/

#check @TermLin.coord_unique
#print axioms TermLin.coord_unique
#check @TermLin.exists_hom
#print axioms TermLin.exists_hom
#check @TermLin.no_transversal_of_trace
#print axioms TermLin.no_transversal_of_trace
#check @TermLin.terminalJet_of_trace
#print axioms TermLin.terminalJet_of_trace
#check @TermLin.jetData_of_terminal_trace
#print axioms TermLin.jetData_of_terminal_trace

/-! ## Generic position from an irreducible family (`TermGeneric`) -/

#check @TermLin.pigeonhole
#print axioms TermLin.pigeonhole
#check @TermLin.exists_least
#print axioms TermLin.exists_least
#check @TermLin.ball_open_ne
#print axioms TermLin.ball_open_ne
#check @TermLin.allCodes_spec
#print axioms TermLin.allCodes_spec
#check @TermLin.bmin_attained
#print axioms TermLin.bmin_attained
#check @TermLin.generic_of_irreducible
#print axioms TermLin.generic_of_irreducible
#check @TermLin.irreducible_of_generic
#print axioms TermLin.irreducible_of_generic
#check @TermLin.JetModel.toJetModelIrr
#print axioms TermLin.JetModel.toJetModelIrr
#check @TermLin.terminalJetTrace_of_irr
#print axioms TermLin.terminalJetTrace_of_irr
#check @TermLin.terminalJetIrr_of_trace
#print axioms TermLin.terminalJetIrr_of_trace
#check @TermLin.jetData_of_terminal_irr
#print axioms TermLin.jetData_of_terminal_irr

/-! ## Main endpoints (`TermMain`) -/

#check @TermMain.reduction_mono
#print axioms TermMain.reduction_mono
#check @TermMain.ktt33_terminal_structural
#print axioms TermMain.ktt33_terminal_structural
#check @TermMain.ktt33_terminal_trace
#print axioms TermMain.ktt33_terminal_trace
#check @TermMain.ktt33_terminal_irreducible
#print axioms TermMain.ktt33_terminal_irreducible
#check @EffLean.ktt33_effective_refined
#print axioms EffLean.ktt33_effective_refined

/-! ## Non-vacuity of the structural terminal data (`TermWitness`) -/

#check @TermWitness.jetWitness
#check @TermWitness.albWitness
#check @TermWitness.trace_witness
#print axioms TermWitness.trace_witness
#check @TermWitness.terminalJetTrace_witness
#print axioms TermWitness.terminalJetTrace_witness
#check @TermWitness.jetData_witness
#print axioms TermWitness.jetData_witness
#check @TermWitness.qbound_three
#print axioms TermWitness.qbound_three
#check @TermWitness.terminalJetIrr_witness
#print axioms TermWitness.terminalJetIrr_witness
