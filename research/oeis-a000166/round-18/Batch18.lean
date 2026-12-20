import Full18
namespace A000166.Quad.R18
open QuadLift R13 R14 R15 R16 R17

def levels (q : Check4) (a b c d : ℕ) :=
  checkChildren 36 5 a b c d (pack 5 rules180)
    (gated (join180 (visit 1260 2 set2 (visit 2520 3 set3 q))))

theorem lookup180 (q : Check4) (a b c d : ℕ) :
    join180 q a b c d = checkChildren 180 7 a b c d (pack 7 rules1260) q := by
  have hrows : allRows = rules1260.map (fun r => (r,prepare r)) := by
    simp only [allRows,rules1260,List.map_cons,List.map_nil,certified0,certified1,certified2,certified3,certified4,certified5,certified6,certified7,certified8,certified9,certified10,certified11,certified12,certified13,certified14,certified15,certified16,certified17,certified18,certified19,certified20,certified21,certified22,certified23,certified24,certified25,certified26,certified27,certified28,certified29]
  have e : scan a b c d allRows (2^2401-1) % 2^2401 =
      mask 180 7 a b c d (pack 7 rules1260) (2^2401-1) % 2^2401 := by
    rw [hrows,scanEq]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases h : j < 2401
    · rw [quickBit 3 a b c d j (by decide) h rules1260 ok1260 _ (2^2401-1) rfl]
    · simp only [decide_eq_false h,Bool.false_and]
  unfold join180 checkChildren
  rw [show (7:ℕ)^4 = 2401 by decide,e]

theorem reachBatch (q : Check4) (i j k l : ℕ) (hc : Candidate i j k l)
    (h : here 36 i j k l (levels q)) : here 7560 i j k l q := by
  unfold levels at h
  rw [eq2,eq3,visit_eq 1260 2 (by decide) _ (verified 2520 _ valid2520),
      visit_eq 2520 3 (by decide) _ (verified 7560 _ valid7560)] at h
  have h1 := oneStep (M:=36) (t:=5) rules180 (by decide) (by decide) ok180 _ hc h
  have g : pass9 (i%(36*5)) (j%(36*5)) (k%(36*5)) (l%(36*5)) = true :=
    (reach180Nine i j k l hc).2
  simp only [here,gated,g,if_true,lookup180] at h1
  have h2 := oneStep (M:=180) (t:=7) rules1260 (by decide) (by decide) ok1260 _ hc h1
  have h3 := oneStep (M:=1260) (t:=2) _ (by decide) (by decide)
    (verified 2520 _ valid2520) _ hc h2
  exact oneStep (M:=2520) (t:=3) _ (by decide) (by decide) (verified 7560 _ valid7560) q hc h3

def leaf18 (ps : List Point4) (a b c d : ℕ) :=
  ps.contains (a,b,c,d) || mask 7560 11 a b c d pre11 (2^14641-1) == 0

theorem batch_excludes (ps : List Point4) (hp : ∀ p ∈ ps, p ∈ listed)
    (i j k l : ℕ) (hc : Candidate i j k l)
    (h : here 36 i j k l (levels (leaf18 ps))) : False := by
  have e := reachBatch _ _ _ _ _ hc h
  simp only [here,leaf18,Bool.or_eq_true,List.contains_eq_mem,decide_eq_true_eq,beq_iff_eq] at e
  have h1 := localBack (i%7560) (j%7560) (k%7560) (l%7560)
    (fun hn => e.resolve_left (fun hh => hn (hp _ hh)))
  have h2 := oneStep (M:=7560) (t:=11) _ (by decide) (by decide)
    (verified 83160 _ valid83160) dest hc h1
  apply front_excludes i j k l _ hc
  simpa only [here,dest,List.contains_eq_mem,decide_eq_true_eq] using h2
end A000166.Quad.R18
