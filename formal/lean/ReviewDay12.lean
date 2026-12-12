import ArraysBlocks
import ArraysBridge
import ArraysCore
import ArraysCut
import ArraysCutBridge
import ArraysEndpoints
import ArraysFulton
import ArraysReduce
import ArraysReduceRows
import ArraysRows
import ArraysRowsBridge
import ArraysWindow
import BaryChain
import BaryCore
import BaryEndpoints
import BaryExists
import BaryFlat
import BarySteps
import CodegreeBridge
import CoreVisibility
import EffLeanArith
import EffLeanClosed
import EffLeanEndpoints
import EffLeanFulton
import EffLeanInduction
import EffLeanJet
import EffLeanLR
import EffLeanMain
import EffLeanSharp
import EffLeanSumset
import FlatsCode
import FlatsMid
import FlatsPair
import FourResidues
import FourThree
import FourTwo
import InteriorAlternative
import InteriorApprox
import InteriorBasis
import InteriorBoxes
import InteriorCodim
import InteriorComplement
import InteriorCorner
import InteriorCoset
import InteriorCover
import InteriorDegree
import InteriorDilation
import InteriorEndpoints
import InteriorGeneric
import InteriorHalf
import InteriorHidden
import InteriorImage
import InteriorLate
import InteriorLayers
import InteriorLocal
import InteriorLoss
import InteriorLossTest
import InteriorMotion
import InteriorObstruction
import InteriorPacking
import InteriorPerturb
import InteriorRadix
import InteriorRank
import InteriorRankTest
import InteriorReciprocity
import InteriorReduce
import InteriorResidues
import InteriorResolve
import InteriorReversible
import InteriorRim
import InteriorRing
import InteriorRound
import InteriorSamples
import InteriorSectionGap
import InteriorShell
import InteriorShift
import InteriorSide
import InteriorSites
import InteriorStrict
import InteriorTerminal
import InteriorThin
import InteriorThinDegree
import InteriorThree
import InteriorToggle
import InteriorTotals
import InteriorVolume
import PairLaw
import PolyAllC
import PolyBound
import PolyCone
import PolyDegree
import PolyDiff
import PolyEndpoints
import PolyExact
import PolyKTT
import PolyNewton
import PolyPulling
import PolyRows
import PolyShift
import PolyTwoRow
import RankSharp
import RealizeCol
import RealizeCol2
import RealizeCore
import RealizeDiag
import RealizeEndpoints
import RealizeFlat
import RealizeHorn
import RealizeHyp
import RealizeLR
import RealizeRow
import RealizeRow2
import SixSamples
import StrictSections
import TermAlgebra
import TermEndpoints
import TermGeneric
import TermJet
import TermLinAlg
import TermMain
import TermRank
import TermTrace
import TermWitness
import ThreeShortest
import ThreeStack
import TriContentAlg
import TriContentBridge
import TriContentEndpoints
import TriContentEven
import TriContentFixture
import TriContentLaw
import TriContentPairs
import TriContentScope

#print EffLean.KTT33
#print CoreVisibility.Residual
#print ArraysWindow.CoreBoundary
#print FlatsCode.BaseVisible
#print StrictSections.Remaining
#print StrictSections.SectionBound
#print InteriorLR.ExactDegree
#print InteriorLR.Shift.SpansTight
#print EffLean.JetData
#check @EhrhartCells.Poly.signed_lr_polynomial_all_scales
#print axioms EhrhartCells.Poly.signed_lr_polynomial_all_scales
#check @EhrhartCells.Poly.signed_lr_law_iff
#print axioms EhrhartCells.Poly.signed_lr_law_iff
#check @EhrhartCells.Poly.signed_lr_degree_bound_length
#print axioms EhrhartCells.Poly.signed_lr_degree_bound_length
#check @EhrhartCells.Poly.ktt33_iff_exact_degree_bound
#print axioms EhrhartCells.Poly.ktt33_iff_exact_degree_bound
#check @EhrhartCells.Poly.lr_finite_laws_bounded_length
#print axioms EhrhartCells.Poly.lr_finite_laws_bounded_length
#check @EhrhartCells.Poly.two_letter_exact_degree
#print axioms EhrhartCells.Poly.two_letter_exact_degree
#check @EhrhartCells.Poly.stretch_newton
#print axioms EhrhartCells.Poly.stretch_newton
#check @RankSharp.sharp_polynomial
#print axioms RankSharp.sharp_polynomial
#check @RankSharp.grid_lower
#print axioms RankSharp.grid_lower
#check @SixSamples.six_law
#print axioms SixSamples.six_law
#check @SixSamples.five_rows
#print axioms SixSamples.five_rows
#check @Day12Sign.tri_content_strict
#print axioms Day12Sign.tri_content_strict
#check @Day12Sign.every_degree_from_two
#print axioms Day12Sign.every_degree_from_two
#check @GrowthBary.fulton_all_ranks
#print axioms GrowthBary.fulton_all_ranks
#check @GrowthBary.flatFixing_iff_fiber
#print axioms GrowthBary.flatFixing_iff_fiber
#check @CodegreeBridge.ktt33_iff_codegree
#print axioms CodegreeBridge.ktt33_iff_codegree
#check @ThreeStack.c3_gap
#print axioms ThreeStack.c3_gap
#check @ThreeStack.c3_shortest_obstruction
#print axioms ThreeStack.c3_shortest_obstruction
#check @FourSplit.split_two
#print axioms FourSplit.split_two
#check @FourSplit.split_three
#print axioms FourSplit.split_three
#check @PairLaw.rank_four_small
#print axioms PairLaw.rank_four_small
#check @FlatsPair.c2_gap_quadratic
#print axioms FlatsPair.c2_gap_quadratic
#check @FlatsCode.lr_finite_laws_baseVisible
#print axioms FlatsCode.lr_finite_laws_baseVisible
#check @ArraysWindow.cut_factorization
#print axioms ArraysWindow.cut_factorization
#check @ArraysWindow.rowcut_factorization
#print axioms ArraysWindow.rowcut_factorization
#check @ArraysWindow.twoBlocks_finite_laws
#print axioms ArraysWindow.twoBlocks_finite_laws
#check @ArraysWindow.ktt33_at_of_core
#print axioms ArraysWindow.ktt33_at_of_core
#check @EffLean.stretch_linear_lower
#print axioms EffLean.stretch_linear_lower
#check @EffLean.ktt33_effective_refined
#print axioms EffLean.ktt33_effective_refined
#check @CoreVisibility.ktt33_iff_residual_growth
#print axioms CoreVisibility.ktt33_iff_residual_growth
#check @LeanPlane.c3_two_laws_iff_three
#print axioms LeanPlane.c3_two_laws_iff_three
#check @InteriorLR.codegree_le
#print axioms InteriorLR.codegree_le
#check @InteriorLR.signed_reciprocity
#print axioms InteriorLR.signed_reciprocity
#check @InteriorLR.improved_sandwich
#print axioms InteriorLR.improved_sandwich
#check @InteriorLR.three_degree_le_three
#print axioms InteriorLR.three_degree_le_three
#check @InteriorLR.three_length_four
#print axioms InteriorLR.three_length_four
#check @InteriorLR.Half.strict_two_laws
#print axioms InteriorLR.Half.strict_two_laws
#check @InteriorLR.linear_cover
#print axioms InteriorLR.linear_cover
#check @InteriorLR.canonical_cover
#print axioms InteriorLR.canonical_cover
#check @InteriorLR.Shift.terminal_exists
#print axioms InteriorLR.Shift.terminal_exists
#check @InteriorLR.Shift.thin_laws
#print axioms InteriorLR.Shift.thin_laws
#check @InteriorLR.Shift.tight_loss
#print axioms InteriorLR.Shift.tight_loss
#check @InteriorLR.Shift.tight_descend
#print axioms InteriorLR.Shift.tight_descend
#check @TermLin.jetData_of_terminal_irr
#print axioms TermLin.jetData_of_terminal_irr
#check @TermMain.ktt33_terminal_irreducible
#print axioms TermMain.ktt33_terminal_irreducible
#check @TermWitness.terminalJetIrr_witness
#print axioms TermWitness.terminalJetIrr_witness
#check @Realize.lrFlag
#print axioms Realize.lrFlag
#check @Realize.stretch_dropRow2
#print axioms Realize.stretch_dropRow2
#check @Realize.stretch_dropCol2
#print axioms Realize.stretch_dropCol2
#check @Realize.stretch_dropHyp
#print axioms Realize.stretch_dropHyp
#check @Realize.minimal_counterexample_strict
#print axioms Realize.minimal_counterexample_strict
#check @Realize.ktt33_strict
#print axioms Realize.ktt33_strict
#check @StrictSections.base_section
#print axioms StrictSections.base_section
#check @StrictSections.section_of_growth
#print axioms StrictSections.section_of_growth
#check @StrictSections.degree_of_section
#print axioms StrictSections.degree_of_section
#check @StrictSections.unbounded_sections
#print axioms StrictSections.unbounded_sections
#check @StrictSections.ktt33_iff_sections
#print axioms StrictSections.ktt33_iff_sections
