import BNJump
import BNShort
import BNSeed
import BNPaint
import BNBalance
import BNLayers
import BNMove
import BNEnd
import BNOrder
import BNNew
import BNTrace
import BNBase
import BNFit
import BNGap
import BNRetry
import BNStart
import BNLoose
import BNFirst
import BNDual
import BNLong
import BNAll
import BNUnified
open BurrP1.Twin.Spine
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
#print Wide.Edge
#print Wide.Link
#print Tier.tips
#print ContainsSubdigraph
#print Cross.Single
#print Fresh.Group
#print Fresh.Base
#print Fresh.Fund
#print Fresh.Layers
#print Fresh.Eligible
#print Fresh.C
#print Fresh.P
#print Trio.FitsHere
#print Fresh.Family
#check @BurrP1.Twin.Spine.Packing.jumpOver
#print axioms BurrP1.Twin.Spine.Packing.jumpOver
#check @BurrP1.Twin.Spine.Packing.shortJump
#print axioms BurrP1.Twin.Spine.Packing.shortJump
#check @BurrP1.Twin.Spine.Rigid.exactTail
#print axioms BurrP1.Twin.Spine.Rigid.exactTail
#check @BurrP1.Twin.Spine.Rigid.shortForced
#print axioms BurrP1.Twin.Spine.Rigid.shortForced
#check @BurrP1.Twin.Spine.Fresh.span
#print axioms BurrP1.Twin.Spine.Fresh.span
#check @BurrP1.Twin.Spine.Fresh.bound
#print axioms BurrP1.Twin.Spine.Fresh.bound
#check @BurrP1.Twin.Spine.Fresh.attained
#print axioms BurrP1.Twin.Spine.Fresh.attained
#check @BurrP1.Twin.Spine.Fresh.high
#print axioms BurrP1.Twin.Spine.Fresh.high
#check @BurrP1.Twin.Spine.Fresh.rise
#print axioms BurrP1.Twin.Spine.Fresh.rise
#check @BurrP1.Twin.Spine.Fresh.two
#print axioms BurrP1.Twin.Spine.Fresh.two
#check @BurrP1.Twin.Spine.Fresh.prev
#print axioms BurrP1.Twin.Spine.Fresh.prev
#check @BurrP1.Twin.Spine.Fresh.walkRise
#print axioms BurrP1.Twin.Spine.Fresh.walkRise
#check @BurrP1.Twin.Spine.Fresh.seed
#print axioms BurrP1.Twin.Spine.Fresh.seed
#check @BurrP1.Twin.Spine.Fresh.bill
#print axioms BurrP1.Twin.Spine.Fresh.bill
#check @BurrP1.Twin.Spine.Fresh.indep
#print axioms BurrP1.Twin.Spine.Fresh.indep
#check @BurrP1.Twin.Spine.Fresh.unit
#print axioms BurrP1.Twin.Spine.Fresh.unit
#check @BurrP1.Twin.Spine.Fresh.unitWalk
#print axioms BurrP1.Twin.Spine.Fresh.unitWalk
#check @BurrP1.Twin.Spine.Fresh.gap
#print axioms BurrP1.Twin.Spine.Fresh.gap
#check @BurrP1.Twin.Spine.Fresh.proper
#print axioms BurrP1.Twin.Spine.Fresh.proper
#check @BurrP1.Twin.Spine.Fresh.earlyFee
#print axioms BurrP1.Twin.Spine.Fresh.earlyFee
#check @BurrP1.Twin.Spine.Fresh.quiet
#print axioms BurrP1.Twin.Spine.Fresh.quiet
#check @BurrP1.Twin.Spine.Fresh.paint
#print axioms BurrP1.Twin.Spine.Fresh.paint
#check @BurrP1.Twin.Spine.Fresh.choose
#print axioms BurrP1.Twin.Spine.Fresh.choose
#check @BurrP1.Twin.Spine.Fresh.indexCost
#print axioms BurrP1.Twin.Spine.Fresh.indexCost
#check @BurrP1.Twin.Spine.Fresh.lowerCost
#print axioms BurrP1.Twin.Spine.Fresh.lowerCost
#check @BurrP1.Twin.Spine.Fresh.tip
#print axioms BurrP1.Twin.Spine.Fresh.tip
#check @BurrP1.Twin.Spine.Fresh.backLink
#print axioms BurrP1.Twin.Spine.Fresh.backLink
#check @BurrP1.Twin.Spine.Fresh.freezeZone
#print axioms BurrP1.Twin.Spine.Fresh.freezeZone
#check @BurrP1.Twin.Spine.Fresh.grow
#print axioms BurrP1.Twin.Spine.Fresh.grow
#check @BurrP1.Twin.Spine.Fresh.untie
#print axioms BurrP1.Twin.Spine.Fresh.untie
#check @BurrP1.Twin.Spine.Fresh.enroll
#print axioms BurrP1.Twin.Spine.Fresh.enroll
#check @BurrP1.Twin.Spine.Fresh.launch
#print axioms BurrP1.Twin.Spine.Fresh.launch
#check @BurrP1.Twin.Spine.Fresh.advance
#print axioms BurrP1.Twin.Spine.Fresh.advance
#check @BurrP1.Twin.Spine.Fresh.stages
#print axioms BurrP1.Twin.Spine.Fresh.stages
#check @BurrP1.Twin.Spine.Fresh.reach
#print axioms BurrP1.Twin.Spine.Fresh.reach
#check @BurrP1.Twin.Spine.Fresh.lifted
#print axioms BurrP1.Twin.Spine.Fresh.lifted
#check @BurrP1.Twin.Spine.Fresh.transfer
#print axioms BurrP1.Twin.Spine.Fresh.transfer
#check @BurrP1.Twin.Spine.Fresh.newCost
#print axioms BurrP1.Twin.Spine.Fresh.newCost
#check @BurrP1.Twin.Spine.Fresh.trace
#print axioms BurrP1.Twin.Spine.Fresh.trace
#check @BurrP1.Twin.Spine.Fresh.exitPair
#print axioms BurrP1.Twin.Spine.Fresh.exitPair
#check @BurrP1.Twin.Spine.Fresh.build
#print axioms BurrP1.Twin.Spine.Fresh.build
#check @BurrP1.Twin.Spine.Fresh.assemble
#print axioms BurrP1.Twin.Spine.Fresh.assemble
#check @BurrP1.Twin.Spine.Fresh.fit
#print axioms BurrP1.Twin.Spine.Fresh.fit
#check @BurrP1.Twin.Spine.Retry.stopExact
#print axioms BurrP1.Twin.Spine.Retry.stopExact
#check @BurrP1.Twin.Spine.Retry.pastCut
#print axioms BurrP1.Twin.Spine.Retry.pastCut
#check @BurrP1.Twin.Spine.Retry.payGap
#print axioms BurrP1.Twin.Spine.Retry.payGap
#check @BurrP1.Twin.Spine.Retry.lastGap
#print axioms BurrP1.Twin.Spine.Retry.lastGap
#check @BurrP1.Twin.Spine.Retry.lowerGap
#print axioms BurrP1.Twin.Spine.Retry.lowerGap
#check @BurrP1.Twin.Spine.Retry.newBands
#print axioms BurrP1.Twin.Spine.Retry.newBands
#check @BurrP1.Twin.Spine.Retry.refineLine
#print axioms BurrP1.Twin.Spine.Retry.refineLine
#check @BurrP1.Twin.Spine.Retry.forbidTrail
#print axioms BurrP1.Twin.Spine.Retry.forbidTrail
#check @BurrP1.Twin.Spine.Retry.firstBand
#print axioms BurrP1.Twin.Spine.Retry.firstBand
#check @BurrP1.Twin.Spine.Rebook.twoBands
#print axioms BurrP1.Twin.Spine.Rebook.twoBands
#check @BurrP1.Twin.Spine.Rebook.lowerBand
#print axioms BurrP1.Twin.Spine.Rebook.lowerBand
#check @BurrP1.Twin.Spine.Retry.freeRestart
#print axioms BurrP1.Twin.Spine.Retry.freeRestart
#check @BurrP1.Twin.Spine.Fresh.occupied
#print axioms BurrP1.Twin.Spine.Fresh.occupied
#check @BurrP1.Twin.Spine.Fresh.cover
#print axioms BurrP1.Twin.Spine.Fresh.cover
#check @BurrP1.Twin.Spine.Fresh.contain
#print axioms BurrP1.Twin.Spine.Fresh.contain
#check @BurrP1.Twin.Spine.Fresh.containDual
#print axioms BurrP1.Twin.Spine.Fresh.containDual
#check @BurrP1.Twin.Spine.Fresh.allForks
#print axioms BurrP1.Twin.Spine.Fresh.allForks
#check @BurrP1.Twin.Spine.Fresh.allForksDual
#print axioms BurrP1.Twin.Spine.Fresh.allForksDual
