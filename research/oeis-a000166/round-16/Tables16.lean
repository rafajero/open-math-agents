import Part0
import Part1
import Part2
import Part3
import Part4
namespace A000166.Quad.R16
open R13 R14 R15
def allRows : List (Filter × Tables) := [
(f1260q29,line0),
(f1260q43,line1),
(f1260q71,line2),
(f1260q113,line3),
(f1260q127,line4),
(f1260q211,line5),
(f1260q281,line6),
(f1260q337,line7),
(f1260q379,line8),
(f1260q421,line9),
(f1260q631,line10),
(f1260q673,line11),
(f1260q757,line12),
(f1260q883,line13),
(f1260q1009,line14),
(f1260q1051,line15),
(f1260q2017,line16),
(f1260q2521,line17),
(f1260q3361,line18),
(f1260q3529,line19),
(f1260q4201,line20),
(f1260q5881,line21),
(f1260q6301,line22),
(f1260q7561,line23),
(f1260q8821,line24),
(f1260q12601,line25),
(f1260q15121,line26),
(f1260q20161,line27),
(f1260q30241,line28),
(f1260q35281,line29)]
theorem allRowsEq : preparedBlock allRows = block := by
  apply preparedEq
  simp only [allRows,rules1260,List.map_cons,List.map_nil,certified0,certified1,certified2,certified3,certified4,certified5,certified6,certified7,certified8,certified9,certified10,certified11,certified12,certified13,certified14,certified15,certified16,certified17,certified18,certified19,certified20,certified21,certified22,certified23,certified24,certified25,certified26,certified27,certified28,certified29]
end A000166.Quad.R16
