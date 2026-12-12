import TriContentFixture
import TriContentScope

/-!
# Day 12 · endpoint audit

`#check` and `#print axioms` of the main endpoints, for the replay log. Only
`propext`, `Classical.choice` and `Quot.sound` may appear.
-/

-- existing definitions the endpoints are stated with
#check @EhrhartCells.signedStretch
#check @GeneralLR.signedMultiplicity
#check @GeneralLR.StretchedTableau
#check @LeanSigns.nonemptyRows
#check @LeanSigns.evalNat
-- new definitions
#check @Day12Sign.WideTriContent
#check @Day12Sign.gt2
#check @Day12Sign.rf
#check @Day12Sign.triCoeffs
-- endpoints
#check @Day12Sign.gt2_closed
#check @Day12Sign.pairs_count
#check @Day12Sign.tri_tableau_count
#check @Day12Sign.tri_content_stretch
#check @Day12Sign.tri_content_positivity
#check @Day12Sign.WideTriContent.three_parts
#check @Day12Sign.tri_content_degree
#check @Day12Sign.tri_content_beyond
#check @Day12Sign.tri_content_ktt
#check @Day12Sign.every_odd_degree
#check @Day12Sign.cubic_instance

#print axioms Day12Sign.gt2_closed
#print axioms Day12Sign.pairs_count
#print axioms Day12Sign.tri_tableau_count
#print axioms Day12Sign.tri_content_stretch
#print axioms Day12Sign.tri_content_positivity
#print axioms Day12Sign.WideTriContent.three_parts
#print axioms Day12Sign.tri_content_degree
#print axioms Day12Sign.tri_content_beyond
#print axioms Day12Sign.tri_content_ktt
#print axioms Day12Sign.every_odd_degree
#print axioms Day12Sign.cubic_instance
