import Family0
import Family1
import Family2
import Family3
import Family4
import Sparse17

namespace A000166.Quad.R17
open QuadLift R13 R14 R15 R16

def layer17 := psFamily0 ++ psFamily1 ++ psFamily2 ++ psFamily3 ++ psFamily4
theorem layer17_ok : layer17.all (atPoint block) = true := by
  rw [← block17_eq]
  simp only [layer17,List.all_append,okFamily0,okFamily1,okFamily2,okFamily3,okFamily4]
  rfl

def screen (a b c d : ℕ) :=
  !(early a b c d) || decide ((a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ d = 0) ∨
  (a = 0 ∧ c = 0 ∧ d = 0) ∨ (b = 0 ∧ c = 0 ∧ d = 0)) || layer17.contains (a,b,c,d)

theorem screen_ok : (∀ x : Fin 36, screen x x x x = true) ∧
    ∀ a b c d : Fin 2, screen (18*a.val) (18*b.val) (18*c.val) (18*d.val) = true := by
  decide +kernel

def strata (a b c d : ℕ) := axis a b c d ∨ (a=b ∧ a=c ∧ a=d) ∨
    (a%18=0 ∧ b%18=0 ∧ c%18=0 ∧ d%18=0)

theorem noStrata (i j k l : ℕ) (hc : Candidate i j k l) :
    ¬ strata (i%36) (j%36) (k%36) (l%36) := by
  have cut := avoidAxis _ _ _ _ hc
  intro h
  have hh : screen (i%36) (j%36) (k%36) (l%36) = true := by
    rcases h with ha | ⟨b,c,d⟩ | ⟨a,b,c,d⟩
    · exact False.elim (cut ha)
    · rw [← b,← c,← d]
      exact screen_ok.1 ⟨_,Nat.mod_lt i (by decide)⟩
    · have e := screen_ok.2 ⟨i%36/18,by omega⟩ ⟨j%36/18,by omega⟩
        ⟨k%36/18,by omega⟩ ⟨l%36/18,by omega⟩
      dsimp only at e
      rwa [show 18*(i%36/18) = i%36 by omega,show 18*(j%36/18) = j%36 by omega,
        show 18*(k%36/18) = k%36 by omega,show 18*(l%36/18) = l%36 by omega] at e
  simp only [screen,early_hit _ _ _ _ hc,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    List.contains_eq_mem,decide_eq_true_eq] at hh
  exact excludeBlock hc (point_get block layer17 layer17_ok _ _ _ _ (hh.resolve_left cut))

def family (i j k l : ℕ) := strata (i%36) (j%36) (k%36) (l%36) ∨
    special i j k l ∧ i%11 = j%11 ∧ i%11 = k%11 ∧ i%11 = l%11

theorem noFamily (i j k l : ℕ) (hc : Candidate i j k l) : ¬ family i j k l := by
  rintro (h|⟨hp,h⟩)
  · exact noStrata _ _ _ _ hc h
  · exact noDiagonal11 _ _ _ _ hc hp h

def covered17 (u : ℕ) :=
  family (u.factorization 5) (u.factorization 7) (u.factorization 13) (u.factorization 17)

theorem square_iff_family (u : ℕ) (hu : 0 < u)
    (hp : ∀ p : ℕ, p.Prime → p ∣ u → p ≤ 17) (ha : covered17 u) :
    (∃ a : ℕ, numDerangements (3 * u ^ 2 + 1) = a ^ 2) ↔ u = 1 := by
  constructor
  · rintro ⟨a,hs⟩
    by_contra ne
    have hf := factor17 u a (by omega) hs (fun p h hd => by have := hp p h hd; omega)
    have ht : 1 < product17 u := by omega
    have he : numDerangements (3 * (product17 u)^2 + 1) = a^2 := by rw [← hf,hs]
    unfold product17 at ht he
    exact noFamily _ _ _ _ (candidate17 _ _ _ _ a ht he) ha
  · rintro rfl
    exact ⟨3,by decide⟩

end A000166.Quad.R17
