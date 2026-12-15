import BIChoice
import BIReserve
import BIEarly
import BITail
import BIFit
import BISolo
import BIExclude
import BIJoin
import BIFree
import BIGroup
open BurrP1.Twin.Spine
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
#print Wide.Edge
#print Wide.Link
#print Tier.tips
#print ContainsSubdigraph
#print Cross.Single
#print Solo.Extra
#print Solo.Range
#print Solo.Scope
#print Solo.Free
#print Solo.Covered
#print Solo.Group
#check @BurrP1.Twin.Spine.Reserve.earlier
#print axioms BurrP1.Twin.Spine.Reserve.earlier
#check @BurrP1.Twin.Spine.Cross.reserveScarce
#print axioms BurrP1.Twin.Spine.Cross.reserveScarce
#check @BurrP1.Twin.Spine.Reserve.crowded
#print axioms BurrP1.Twin.Spine.Reserve.crowded
#check @BurrP1.Twin.Spine.Reserve.avoid
#print axioms BurrP1.Twin.Spine.Reserve.avoid
#check @BurrP1.Twin.Spine.Solo.occupied
#print axioms BurrP1.Twin.Spine.Solo.occupied
#check @BurrP1.Twin.Spine.Solo.combined
#print axioms BurrP1.Twin.Spine.Solo.combined
#check @BurrP1.Twin.Spine.Packing.solo
#print axioms BurrP1.Twin.Spine.Packing.solo
#check @BurrP1.Twin.Spine.Packing.outSolo
#print axioms BurrP1.Twin.Spine.Packing.outSolo
#check @BurrP1.Twin.Spine.Solo.rangeIff
#print axioms BurrP1.Twin.Spine.Solo.rangeIff
#check @BurrP1.Twin.Spine.Solo.included
#print axioms BurrP1.Twin.Spine.Solo.included
#check @BurrP1.Twin.Spine.Solo.free
#print axioms BurrP1.Twin.Spine.Solo.free
#check @BurrP1.Twin.Spine.Solo.cover
#print axioms BurrP1.Twin.Spine.Solo.cover
#check @BurrP1.Twin.Spine.Solo.contain
#print axioms BurrP1.Twin.Spine.Solo.contain
#check @BurrP1.Twin.Spine.Solo.containDual
#print axioms BurrP1.Twin.Spine.Solo.containDual
