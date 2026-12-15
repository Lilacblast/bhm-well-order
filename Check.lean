import BHM

#check BHM.FS.totalUnique
#check BHM.FS.descends
#check BHM.leastStandard
#check BHM.standardWellOrder
#check BHM.Engine.reachIff
#check BHM.Engine.arrayWellOrder
#check BHM.Engine.fsExact
#check BHM.Engine.fsLess
#check BHM.Ordinary.standard
#check BHM.Ordinary.embedding

#print axioms BHM.FS.totalUnique
#print axioms BHM.FS.descends
#print axioms BHM.standardWellOrder
#print axioms BHM.Engine.reachIff
#print axioms BHM.Engine.rawNoDescent
#print axioms BHM.Engine.arrayWellOrder
#print axioms BHM.Engine.fsExact
#print axioms BHM.Engine.fsLess
#print axioms BHM.Ordinary.standard
#print axioms BHM.Ordinary.embedding
#print axioms BHM.Pick.hits_selected
#print axioms BHM.zeroReturnExample
#check BHM.Engine.mixedReach
#check BHM.Engine.mixedStep
#check BHM.zeroReturnStandard
#check BHM.zeroReturnNotOrdinary
#print axioms BHM.Engine.mixedReach
#print axioms BHM.Engine.mixedStep
#print axioms BHM.zeroReturnStandard
#print axioms BHM.zeroReturnNotOrdinary

open BHM.Engine

example : step (some [[0,0],[1,1],[1,0],[2,0]]) 3 =
    some [[0,0],[1,1],[1,0],[1,1],[1,0],[1,1],[1,0],[1,1],[1,0]] := by decide

example : step (some [[0,0],[1,1],[1,0],[2,1],[2,0]]) 1 =
    some [[0,0],[1,1],[1,0],[2,1],[1,1],[1,0],[2,1]] := by decide
