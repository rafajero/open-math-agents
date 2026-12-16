import SharePin
import ModuleTest
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628 P66. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Shared
open Finset E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]

theorem threshold (sys : System G W 5 3 P F)
    (all : ∀ T ∈ L, Target G W 3 T ∧ h ∈ F T) (big : 22 ≤ L.card) :
    ((∀ T ∈ L, ∀ R ∈ L, T ≠ R → (T ∩ R).card ≤ 1) →
      10 ≤ (region G W h L).card) ∧
    ((∀ T ∈ L, ∀ R ∈ L, T ≠ R → Disjoint T R) →
      17 ≤ (region G W h L).card) := by
  constructor
  · intro lin
    have a := packed G sys all (k:=3) fun T i R j ne =>
      Nat.add_le_add_right (lin _ i _ j ne) 2
    by_contra! low
    have c := a.trans (Nat.choose_le_choose 3 (show (region G W h L).card ≤ 9 by omega))
    rw [show Nat.choose 4 3 = 4 by decide,show Nat.choose 9 3 = 84 by decide] at c
    omega
  intro matching
  have a := packed G sys all (k:=2) fun T i R j ne => by
    rw [disjoint_iff_inter_eq_empty.mp (matching T i R j ne),card_empty]
  by_contra! low
  have c := a.trans (Nat.choose_le_choose 2 (show (region G W h L).card ≤ 16 by omega))
  rw [show Nat.choose 4 2 = 6 by decide,show Nat.choose 16 2 = 120 by decide] at c
  omega

/-- The P65 side, with multiplicity already tested against the
mixed-vertex bound and geometric capacity of each possible edge. -/
theorem sideCapacity (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    {f : V → Fin 5} {S : Finset (Fin 5)}
    (side : Side G W K u f S h L) (big : 22 ≤ L.card) :
    ∃ P F, System G W 5 3 P F ∧ (∀ T ∈ L, h ∈ F T) ∧
    ((∀ T ∈ L, ∀ R ∈ L, T ≠ R → (T ∩ R).card ≤ 1) → 10 ≤ (region G W h L).card) ∧
    ((∀ T ∈ L, ∀ R ∈ L, T ≠ R → Disjoint T R) → 17 ≤ (region G W h L).card) ∧
    (∀ c : Finset V → ℕ,
      (∀ A ∈ powersetCard 3 (region G W h L), ∀ m, Allows G W (insert h A) m → m ≤ c A) →
      88 ≤ ∑ A ∈ powersetCard 3 (region G W h L), c A) := by
  obtain ⟨P,B,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  obtain ⟨F,s,p⟩ := pin G sys h
  have all : ∀ T ∈ L, Target G W 3 T ∧ h ∈ F T := by
    intro T i
    obtain ⟨t,_,e⟩ := side T i
    have j : h ∈ common G W T ∩ K := by rw [e];simp
    exact ⟨t,p T t (mem_inter.mp j).1⟩
  obtain ⟨a,b⟩ := threshold G s all big
  refine ⟨P,F,s,fun _ i => (all _ i).2,a,b,?_⟩
  intro c q
  have lo := incidence G s all 3
  rw [show Nat.choose 4 3 = 4 by decide] at lo
  refine le_trans (show 88 ≤ L.card * 4 by omega) (lo.symm.le.trans (sum_le_sum ?_))
  intro A j
  let J := L.filter fun T => A ⊆ (F T).erase h
  change J.card ≤ c A
  apply q A j
  by_cases small : J.card ≤ 1
  · exact Or.inl small
  obtain ⟨T,t⟩ := card_pos.mp (show 0 < J.card by omega)
  have no : h ∉ A := fun i => notMem_erase _ _ ((mem_filter.mp t).2 i)
  have four : (insert h A).card = 4 := by rw [card_insert_of_notMem no,(mem_powersetCard.mp j).2]
  obtain ⟨D,d,st,_,r⟩ := quota G rank ns cap s four (lt_of_not_ge small) (fun Q v =>
    ⟨(all Q (mem_filter.mp v).1).1,insert_subset (all Q (mem_filter.mp v).1).2
      ((mem_filter.mp v).2.trans (erase_subset _ _))⟩)
  exact Or.inr ⟨D,d,st,r⟩

#print axioms threshold
#print axioms sideCapacity
end E628.Shared
