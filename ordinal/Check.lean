import BHMOrdinal

#check IHMS2.BM4Bridge.std
#check IHMS2.BM4Bridge.ltOfEarlier
#check IHMS2.History.onto
#check IHMS2.Internal.Chart.Inner.historyDerivation
#check IHMS2.History.boundedRank
#check BHM.OrdinalComparison.boundedSegment
#check BHM.OrdinalComparison.segment_lt
#check BHM.OrdinalComparison.lower
#check BHM.OrdinalComparison.upper
#check BHM.OrdinalComparison.bhm_eq_z2
#check BHM.OrdinalComparison.bhm_eq_bm4
#check BHM.OrdinalComparison.bm4Proper
#check BHM.OrdinalComparison.array_eq_z2

#print axioms IHMS2.Internal.Chart.Inner.historyDerivation
#print axioms IHMS2.History.boundedRank
#print axioms BHM.OrdinalComparison.lower
#print axioms BHM.OrdinalComparison.upper
#print axioms BHM.OrdinalComparison.bhm_eq_z2
#print axioms BHM.OrdinalComparison.bhm_eq_bm4
#print axioms BHM.OrdinalComparison.bm4Proper
#print axioms BHM.OrdinalComparison.array_eq_z2

example : BHM.OrdinalComparison.bhmOrdinal = Z2BM4.z2Ordinal :=
  BHM.OrdinalComparison.bhm_eq_z2
