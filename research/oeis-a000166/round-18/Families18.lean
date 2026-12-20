import Arithmetic18
import Pilot
import LiftBlock0
import LiftBlock1
import LiftBlock2
import LiftBlock3
import LiftBlock4
import LiftBlock5
namespace A000166.Quad.R18
open QuadLift R13 R14 R15 R16 R17

def multiples12 (a b c d : ℕ) := a%12 = 0 ∧ b%12 = 0 ∧ c%12 = 0 ∧ d%12 = 0

def blocks12 := psLiftBlock0 ++ psLiftBlock1 ++ psLiftBlock2 ++ psLiftBlock3 ++ psLiftBlock4 ++ psLiftBlock5

theorem blocks12_ok : blocks12.all (atPoint (levels (leaf18 []))) = true := by
  simp only [blocks12,List.all_append,okLiftBlock0,okLiftBlock1,okLiftBlock2,
    okLiftBlock3,okLiftBlock4,okLiftBlock5]
  rfl

theorem pilot_cut (i j k l : ℕ) (hc : Candidate i j k l) :
    (i%36,j%36,k%36,l%36) ∉ psPilot := by
  intro hm
  have h : ∀ p ∈ livePilot, p ∈ listed := by
    simp only [livePilot,List.mem_singleton]
    rintro _ rfl
    decide +kernel
  exact batch_excludes _ h _ _ _ _ hc (point_get _ _ okPilot _ _ _ _ hm)

def gate12 (a b c d : ℕ) := screen a b c d || blocks12.contains (a,b,c,d)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem gate12_ok : ∀ a b c d : Fin 3,
    gate12 (12*a.val) (12*b.val) (12*c.val) (12*d.val) = true := by decide +kernel

theorem not12 (i j k l : ℕ) (hc : Candidate i j k l) : ¬ multiples12 i j k l := by
  rintro ⟨a,b,c,d⟩
  have e := gate12_ok ⟨i%36/12,by omega⟩ ⟨j%36/12,by omega⟩
    ⟨k%36/12,by omega⟩ ⟨l%36/12,by omega⟩
  dsimp only at e
  rw [show 12*(i%36/12) = i%36 by omega,show 12*(j%36/12) = j%36 by omega,
      show 12*(k%36/12) = k%36 by omega,show 12*(l%36/12) = l%36 by omega] at e
  simp only [gate12,screen,early_hit _ _ _ _ hc,Bool.not_true,Bool.false_or,
    Bool.or_eq_true,List.contains_eq_mem,decide_eq_true_eq] at e
  rcases e with (h|h)|h
  · exact avoidAxis _ _ _ _ hc h
  · exact excludeBlock hc (point_get block layer17 layer17_ok _ _ _ _ h)
  · exact batch_excludes [] (by simp) _ _ _ _ hc (point_get _ _ blocks12_ok _ _ _ _ h)

def family18 (i j k l : ℕ) := family i j k l ∨ multiples12 i j k l ∨ violates i j k l ∨
    (i%36,j%36,k%36,l%36) ∈ psPilot

theorem noFamily18 (i j k l : ℕ) (hc : Candidate i j k l) : ¬ family18 i j k l := by
  rintro (h|h|h|h)
  · exact noFamily _ _ _ _ hc h
  · exact not12 _ _ _ _ hc h
  · exact arithmetic_cut _ _ _ _ hc h
  · exact pilot_cut _ _ _ _ hc h

def covered18 (u : ℕ) :=
  family18 (u.factorization 5) (u.factorization 7) (u.factorization 13) (u.factorization 17)

theorem square_iff_family18 (u : ℕ) (hu : 0 < u)
    (hp : ∀ p : ℕ, p.Prime → p ∣ u → p ≤ 17) (ha : covered18 u) :
    (∃ a : ℕ, numDerangements (3 * u ^ 2 + 1) = a ^ 2) ↔ u = 1 := by
  constructor
  · rintro ⟨a,hs⟩
    by_contra ne
    have hf := factor17 u a (by omega) hs (fun p h hd => by have := hp p h hd; omega)
    have ht : 1 < product17 u := by omega
    have he : numDerangements (3 * (product17 u)^2 + 1) = a^2 := by rw [← hf,hs]
    unfold product17 at ht he
    exact noFamily18 _ _ _ _ (candidate17 _ _ _ _ a ht he) ha
  · rintro rfl
    exact ⟨3,by decide⟩

theorem twelfth_power (x : ℕ) (hx : 0 < x)
    (hp : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ 17) :
    (∃ a : ℕ, numDerangements (3 * (x^12)^2 + 1) = a^2) ↔ x = 1 := by
  have h : covered18 (x^12) := by
    apply Or.inr
    apply Or.inl
    simp [multiples12,Nat.factorization_pow]
  have hq : ∀ p : ℕ, p.Prime → p ∣ x^12 → p ≤ 17 :=
    fun p h1 h2 => hp p h1 (h1.dvd_of_dvd_pow h2)
  rw [square_iff_family18 _ (by positivity) hq h]
  constructor
  · intro e
    have hl : x ≤ x^12 := Nat.le_self_pow (by decide) _
    omega
  · rintro rfl; simp
end A000166.Quad.R18
