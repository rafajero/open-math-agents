import Mid13
namespace A000166.Quad.R13
structure RuleData where
  rule : MixedRule
  c : ℕ
  e : ℕ

def RuleData.out (x : RuleData) : Filter :=
  ⟨x.rule.alpha,x.rule.beta,x.c,x.e,x.rule.d,x.rule.keep⟩

def RuleData.ok (N : ℕ) (x : RuleData) : Bool :=
  let R := x.rule
  R.valid 25 49 && decide ((R.g : ZMod R.q) ^ x.c = 169) &&
    decide ((R.g : ZMod R.q) ^ x.e = 289) && decide (R.d ∣ N)

theorem verified (N : ℕ) (xs : List RuleData) (h : xs.all (RuleData.ok N) = true) :
    valid N (xs.map RuleData.out) := by
  intro r hr
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  have hk := List.all_eq_true.mp h x hx
  refine ⟨?_, checked N x.rule x.c x.e hk⟩
  simp only [RuleData.ok,Bool.and_eq_true,decide_eq_true_eq] at hk
  exact hk.2

def lastPath (a b c : List RuleData) : List Step :=
  [(2,a.map RuleData.out),(3,b.map RuleData.out),(11,c.map RuleData.out)]

def certificate (a b c : List RuleData) : Bool :=
  a.all (RuleData.ok 2520) && b.all (RuleData.ok 7560) && c.all (RuleData.ok 83160) &&
  run dest 1 (beginPath ++ ((7,rules1260)::lastPath a b c)) 0 0 0 0

theorem certifiedCover (a b c : List RuleData) (h : certificate a b c = true) :
    FrontCover := by
  simp only [certificate,Bool.and_eq_true] at h
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,ht⟩ := h
  have g : Good 180 ((7,rules1260)::lastPath a b c) 83160 :=
    Good.step (by decide) (by decide) ok1260
      (Good.step (by decide) (by decide) (verified 2520 a ha)
        (Good.step (by decide) (by decide) (verified 7560 b hb)
          (Good.step (by decide) (by decide) (verified 83160 c hc) (Good.done _))))
  exact closePath g ht

theorem iffOfCertificate (a b c : List RuleData) (h : certificate a b c = true)
    (u : ℕ) (hu : 0 < u) (hp : ∀ p : ℕ, p.Prime → p ∣ u → p ≤ 17) :
    (∃ z : ℕ, numDerangements (3 * u ^ 2 + 1) = z ^ 2) ↔ u = 1 :=
  iffFromFront (certifiedCover a b c h) u hu hp

theorem primeOfCertificate (a b c : List RuleData) (h : certificate a b c = true)
    (u z : ℕ) (hu : 1 < u) (hs : numDerangements (3 * u ^ 2 + 1) = z ^ 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ 19 ≤ p :=
  primeFromFront (certifiedCover a b c h) u z hu hs
end A000166.Quad.R13
