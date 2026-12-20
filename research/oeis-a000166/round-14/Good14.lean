import Data13
import G2520x0
import G2520x1
import G2520x2
import G2520x3
import G2520x4
import G2520x5
import G2520x6
import G2520x7
import G7560x0
import G7560x1
import G7560x2
import G7560x3
import G7560x4
import G7560x5
import G7560x6
import G83160x0
import G83160x1
import G83160x2
import G83160x3
import G83160x4
import G83160x5
import G83160x6
import G83160x7
import G83160x8
import G83160x9
import G83160x10
import G83160x11
import G83160x12
import G83160x13
import G83160x14
import G83160x15
import G83160x16
import G83160x17
namespace A000166.Quad.R14
open R13
theorem valid2520 : data2520.all (RuleData.ok 2520) = true := by
  change (G2520x0 ++ G2520x1 ++ G2520x2 ++ G2520x3 ++ G2520x4 ++ G2520x5 ++ G2520x6 ++ G2520x7).all (RuleData.ok 2520) = true
  simp only [List.all_append,okG2520x0,okG2520x1,okG2520x2,okG2520x3,okG2520x4,okG2520x5,okG2520x6,okG2520x7,Bool.and_true]
theorem valid7560 : data7560.all (RuleData.ok 7560) = true := by
  change (G7560x0 ++ G7560x1 ++ G7560x2 ++ G7560x3 ++ G7560x4 ++ G7560x5 ++ G7560x6).all (RuleData.ok 7560) = true
  simp only [List.all_append,okG7560x0,okG7560x1,okG7560x2,okG7560x3,okG7560x4,okG7560x5,okG7560x6,Bool.and_true]
theorem valid83160 : data83160.all (RuleData.ok 83160) = true := by
  change (G83160x0 ++ G83160x1 ++ G83160x2 ++ G83160x3 ++ G83160x4 ++ G83160x5 ++ G83160x6 ++ G83160x7 ++ G83160x8 ++ G83160x9 ++ G83160x10 ++ G83160x11 ++ G83160x12 ++ G83160x13 ++ G83160x14 ++ G83160x15 ++ G83160x16 ++ G83160x17).all (RuleData.ok 83160) = true
  simp only [List.all_append,okG83160x0,okG83160x1,okG83160x2,okG83160x3,okG83160x4,okG83160x5,okG83160x6,okG83160x7,okG83160x8,okG83160x9,okG83160x10,okG83160x11,okG83160x12,okG83160x13,okG83160x14,okG83160x15,okG83160x16,okG83160x17,Bool.and_true]

abbrev path14 := lastPath data2520 data7560 data83160
theorem good14 : Good 1260 path14 83160 :=
  Good.step (by decide) (by decide) (verified 2520 data2520 valid2520)
    (Good.step (by decide) (by decide) (verified 7560 data7560 valid7560)
      (Good.step (by decide) (by decide) (verified 83160 data83160 valid83160) (Good.done _)))

def at2520 := region 1260 2 (data2520.map RuleData.out) at1260
def at7560 := region 2520 3 (data7560.map RuleData.out) at2520
def at83160 := region 7560 11 (data83160.map RuleData.out) at7560
theorem reach2520 : covers 2520 at2520 :=
  enlarge (M := 1260) (t := 2) (by decide) (by decide) (verified 2520 _ valid2520) reach1260
theorem reach7560 : covers 7560 at7560 :=
  enlarge (M := 2520) (t := 3) (by decide) (by decide) (verified 7560 _ valid7560) reach2520
theorem reach83160 : covers 83160 at83160 :=
  enlarge (M := 7560) (t := 11) (by decide) (by decide) (verified 83160 _ valid83160) reach7560
theorem byTail (h : TailOK path14) : FrontCover := finish1260 good14 h
end A000166.Quad.R14
