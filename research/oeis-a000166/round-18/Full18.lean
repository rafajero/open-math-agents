import Support18
namespace A000166.Quad.R18
open QuadLift R13 R14 R15 R16 R17

def flat (r : Filter) (p : ℕ) :=
  select 11 (tab r 11) (fun h => r.keep.testBit ((p+30240*h)%r.d))

def pos4 (i j k l : ℕ) := code 11 (i%11) (j%11) (k%11) (l%11)

theorem flat_hit (r : Filter) (hr : r.d ∣ 83160 ∧ Sound 83160 r)
    (i j k l : ℕ) (hc : Candidate i j k l) :
    (flat r (tag11 r i j k l)).testBit (pos4 i j k l) = true := by
  let z := dot r (i%11) (j%11) (k%11) (l%11)
  have hz : z%11 ≡ dot r i j k l [MOD 11] := by
    unfold Nat.ModEq z dot
    rw [Nat.mod_mod]
    simp only [← Nat.add_assoc]
    exact reduceDot 11 11 _ _ _ _ _ _ _ _ (dvd_refl _)
  have e := crt11 r hr.1 i j k l _ hz
  have hs := hr.2 _ _ _ _ hc
  unfold Filter.test at hs
  rw [reduceDot 83160 _ _ _ _ _ _ _ _ _ hr.1] at hs
  unfold flat select
  apply union_hit _ _ (z%11) _ (Nat.mod_lt _ (by decide))
  simp only [e,dot,← Nat.add_assoc,hs,if_true]
  exact tab_hit r 11 _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

def real4 (a b c d : ℕ) (u : Item) := flat (rf u.1) (tag11 (rf u.1) a b c d)
def ref4 (u : Item) := flat (rf u.1) u.2

theorem exclude4 (i j k l : ℕ) (hc : Candidate i j k l) (us : List Item)
    (h : drive (real4 (i%7560) (j%7560) (k%7560) (l%7560)) ref4 us (2^14641-1) = true) :
    False := by
  apply drive_false _ _ us _ (pos4 i j k l) _ _ h
  · intro u _
    have hr : rf u.1 ∈ data83160.map RuleData.out := List.getElem_mem _
    have hv := verified 83160 _ valid83160 _ hr
    unfold real4
    rw [tag11_mod _ hv.1]
    exact flat_hit _ hv i j k l hc
  · rw [Nat.testBit_two_pow_sub_one]
    apply decide_eq_true
    unfold pos4 code
    omega
end A000166.Quad.R18
