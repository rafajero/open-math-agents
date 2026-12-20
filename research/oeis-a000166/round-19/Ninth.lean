import Result18
import Nine0
import Nine1
import Nine2
import Nine3
import Nine4
import Nine5
import Nine6
import Nine7
namespace A000166.Quad.R19
open QuadLift R13 R14 R15 R16 R17 R18

def blocks9 := ns0 ++ ns1 ++ ns2 ++ ns3 ++ ns4 ++ ns5 ++ ns6 ++ ns7
theorem blocks9_ok : blocks9.all (atPoint (levels (leaf18 []))) = true := by
  simp only [blocks9,List.all_append,ns0_ok,ns1_ok,ns2_ok,ns3_ok,ns4_ok,ns5_ok,ns6_ok,ns7_ok]
  rfl

def multiples9 (a b c d : ℕ) := a%9 = 0 ∧ b%9 = 0 ∧ c%9 = 0 ∧ d%9 = 0

def gate9 (a b c d : ℕ) := screen a b c d || blocks9.contains (a,b,c,d)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem gate9_ok : ∀ a b c d : Fin 4,
    gate9 (9*a.val) (9*b.val) (9*c.val) (9*d.val) = true := by decide +kernel

theorem not9 (i j k l : ℕ) (hc : Candidate i j k l) : ¬ multiples9 i j k l := by
  rintro ⟨a,b,c,d⟩
  have e := gate9_ok ⟨i%36/9,by omega⟩ ⟨j%36/9,by omega⟩
    ⟨k%36/9,by omega⟩ ⟨l%36/9,by omega⟩
  dsimp only at e
  rw [show 9*(i%36/9) = i%36 by omega,show 9*(j%36/9) = j%36 by omega,
      show 9*(k%36/9) = k%36 by omega,show 9*(l%36/9) = l%36 by omega] at e
  simp only [gate9,screen,early_hit _ _ _ _ hc,Bool.not_true,Bool.false_or,
    Bool.or_eq_true,List.contains_eq_mem,decide_eq_true_eq] at e
  rcases e with (h|h)|h
  · exact avoidAxis _ _ _ _ hc h
  · exact excludeBlock hc (point_get block layer17 layer17_ok _ _ _ _ h)
  · exact batch_excludes [] (by simp) _ _ _ _ hc (point_get _ _ blocks9_ok _ _ _ _ h)

def family19 (i j k l : ℕ) := family18 i j k l ∨ multiples9 i j k l

theorem noFamily19 (i j k l : ℕ) (hc : Candidate i j k l) : ¬ family19 i j k l := by
  rintro (h|h)
  · exact noFamily18 _ _ _ _ hc h
  · exact not9 _ _ _ _ hc h

def covered19 (u : ℕ) :=
  family19 (u.factorization 5) (u.factorization 7) (u.factorization 13) (u.factorization 17)

theorem square_iff_family19 (u : ℕ) (hu : 0 < u)
    (hp : ∀ p : ℕ, p.Prime → p ∣ u → p ≤ 17) (ha : covered19 u) :
    (∃ a : ℕ, numDerangements (3 * u ^ 2 + 1) = a ^ 2) ↔ u = 1 := by
  constructor
  · rintro ⟨a,hs⟩
    by_contra ne
    have hf := factor17 u a (by omega) hs (fun p h hd => by have := hp p h hd; omega)
    have ht : 1 < product17 u := by omega
    have he : numDerangements (3 * (product17 u)^2 + 1) = a^2 := by rw [← hf,hs]
    unfold product17 at ht he
    exact noFamily19 _ _ _ _ (candidate17 _ _ _ _ a ht he) ha
  · rintro rfl
    exact ⟨3,by decide⟩

theorem ninth_power (x : ℕ) (hx : 0 < x)
    (hp : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ 17) :
    (∃ a : ℕ, numDerangements (3 * (x^9)^2 + 1) = a^2) ↔ x = 1 := by
  have h : covered19 (x^9) := by
    apply Or.inr
    simp [multiples9,Nat.factorization_pow]
  have hq : ∀ p : ℕ, p.Prime → p ∣ x^9 → p ≤ 17 :=
    fun p h1 h2 => hp p h1 (h1.dvd_of_dvd_pow h2)
  rw [square_iff_family19 _ (by positivity) hq h]
  constructor
  · intro e
    have hl : x ≤ x^9 := Nat.le_self_pow (by decide) _
    omega
  · rintro rfl; simp
end A000166.Quad.R19
