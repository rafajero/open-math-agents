import NewRoot
import Result18
namespace A000166.Quad.R19
open QuadLift R13 R14 R15 R16 R17 R18

def pick (gs : List Group) (a b c d : ℕ) := (parents gs).contains (a,b,c,d)

theorem viaGroups (w : Bool) (gs : List Group) (h : gs.all (good w) = true)
    (i j k l : ℕ) (hc : Candidate i j k l)
    (hl : here 36 i j k l (levels (pick gs))) : False := by
  have e := reachBatch _ _ _ _ _ hc hl
  simp only [here,pick,List.contains_eq_mem,decide_eq_true_eq] at e
  exact noParent _ _ h i j k l hc e

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem certRoot : levels (pick setsNewRoot) 16 32 28 4 = true := by decide +kernel

theorem root_cut (i j k l : ℕ) (hc : Candidate i j k l) :
    (i%36,j%36,k%36,l%36) ≠ (16,32,28,4) := by
  intro h
  simp only [Prod.mk.injEq] at h
  apply viaGroups _ _ validNewRoot i j k l hc
  simpa only [here,h.1,h.2.1,h.2.2.1,h.2.2.2] using certRoot
end A000166.Quad.R19
