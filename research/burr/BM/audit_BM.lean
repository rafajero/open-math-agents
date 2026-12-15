import BMLocate
import BMPath
import BMHeight
import BMExit
import BMList
import BMArm
import BMCut
import BMDegree
import BMHoles
import BMPack
import BMRestore
import BMFan4
import BMFan3
import BMFit
import BMFree
import BMGroup
open BurrP1.Twin.Spine
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
#print Wide.Edge
#print Wide.Link
#print Tier.tips
#print ContainsSubdigraph
#print Cross.Single
#print Sparse.Allowed
#print Sparse.Band
#print Sparse.Free
#print Sparse.Group
#print Rigid.DegreeGap
#print Rigid.NoFan
#print Rigid.EdgeCase
#check @BurrP1.Twin.Spine.DualRank.ranked
#print axioms BurrP1.Twin.Spine.DualRank.ranked
#check @BurrP1.Twin.Spine.BridgeRank.rankedPath
#print axioms BurrP1.Twin.Spine.BridgeRank.rankedPath
#check @BurrP1.Twin.Spine.Packing.stockHeight
#print axioms BurrP1.Twin.Spine.Packing.stockHeight
#check @BurrP1.Twin.Spine.Packing.twoFreeRanks
#print axioms BurrP1.Twin.Spine.Packing.twoFreeRanks
#check @BurrP1.Twin.Spine.Packing.pivotExit
#print axioms BurrP1.Twin.Spine.Packing.pivotExit
#check @BurrP1.Twin.Spine.Packing.noExternal
#print axioms BurrP1.Twin.Spine.Packing.noExternal
#check @BurrP1.Twin.Spine.Packing.rebranch
#print axioms BurrP1.Twin.Spine.Packing.rebranch
#check @BurrP1.Twin.Spine.Packing.upperOnly
#print axioms BurrP1.Twin.Spine.Packing.upperOnly
#check @BurrP1.Twin.Spine.Rigid.maximumCut
#print axioms BurrP1.Twin.Spine.Rigid.maximumCut
#check @BurrP1.Twin.Spine.Rigid.byDegree
#print axioms BurrP1.Twin.Spine.Rigid.byDegree
#check @BurrP1.Twin.Spine.Rigid.byDegreeDual
#print axioms BurrP1.Twin.Spine.Rigid.byDegreeDual
#check @BurrP1.Twin.Spine.Rigid.holes
#print axioms BurrP1.Twin.Spine.Rigid.holes
#check @BurrP1.Twin.Spine.Rigid.packedHoles
#print axioms BurrP1.Twin.Spine.Rigid.packedHoles
#check @BurrP1.Twin.Spine.Rigid.sixRoom
#print axioms BurrP1.Twin.Spine.Rigid.sixRoom
#check @BurrP1.Twin.Spine.Rigid.restoreHoles
#print axioms BurrP1.Twin.Spine.Rigid.restoreHoles
#check @BurrP1.Twin.Spine.Rigid.restoreHolesMany
#print axioms BurrP1.Twin.Spine.Rigid.restoreHolesMany
#check @BurrP1.Twin.Spine.Rigid.restoreHoles4
#print axioms BurrP1.Twin.Spine.Rigid.restoreHoles4
#check @BurrP1.Twin.Spine.Rigid.restoreHoles3
#print axioms BurrP1.Twin.Spine.Rigid.restoreHoles3
#check @BurrP1.Twin.Spine.Sparse.occupied
#print axioms BurrP1.Twin.Spine.Sparse.occupied
#check @BurrP1.Twin.Spine.Sparse.free
#print axioms BurrP1.Twin.Spine.Sparse.free
#check @BurrP1.Twin.Spine.Sparse.cover
#print axioms BurrP1.Twin.Spine.Sparse.cover
#check @BurrP1.Twin.Spine.Sparse.contain
#print axioms BurrP1.Twin.Spine.Sparse.contain
#check @BurrP1.Twin.Spine.Sparse.containDual
#print axioms BurrP1.Twin.Spine.Sparse.containDual
