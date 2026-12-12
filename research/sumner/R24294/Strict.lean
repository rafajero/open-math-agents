import Bonus
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.GreedyPool
open Degrees
variable {V : Type} [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

def Certificate (G : Digraph V) [DecidableRel G.Adj] (S U : Finset V) (a : V) : Prop :=
  ∀ P ⊆ U, P.Nonempty → ∀ W ⊆ S, Disjoint P W →
    (∀ x ∈ P, out G.Adj S x ⊆ P ∪ W) →
    S.card + (if 2 ≤ P.card ∨ a ∈ W then 1 else 0) ≤ U.card + W.card + (W \ U).card

theorem prefix_strict (tour : G.IsTournament) (r : ℕ) (S : Finset V) (b : V)
    (room : r + 3 ≤ S.card) :
    ∃ U ⊆ S, U.card = r+1 ∧ ∃ a ∈ U, Good G S b a ∧ Certificate G S U a := by
  induction r using Nat.strong_induction_on generalizing S b with
  | h r ih =>
    obtain ⟨a,ha⟩ := choose_good tour S b (by omega)
    have mem := ha.1
    have er := card_erase_of_mem mem
    obtain ⟨B,bs,bc,step⟩ : ∃ B ⊆ S.erase a, B.card = r ∧
        (B.Nonempty → ∃ x ∈ B, Good G (S.erase a) a x ∧ Certificate G (S.erase a) B x) := by
      cases r with
      | zero => exact ⟨∅,empty_subset _,rfl,fun h => (not_nonempty_empty h).elim⟩
      | succ t =>
        obtain ⟨B,hb,hc,hg⟩ := ih t (by omega) (S.erase a) a (by omega)
        exact ⟨B,hb,hc,fun _ => hg⟩
    have na : a ∉ B := fun h => notMem_erase _ _ (bs h)
    have card : (insert a B).card = r+1 := by rw [card_insert_of_notMem na,bc]
    refine ⟨insert a B,insert_subset mem (bs.trans (erase_subset _ _)),card,
      a,mem_insert_self _ _,ha,?_⟩
    intro P pu pn W ws dis cover
    have pe : P.erase a ⊆ B := by
      intro y hy
      obtain ⟨ne,h⟩ := mem_erase.mp hy
      exact (mem_insert.mp (pu h)).resolve_left ne
    have tally := card_sdiff_add_card_inter W (insert a B)
    have bound : P.card + (W ∩ insert a B).card ≤ (insert a B).card := by
      rw [← card_union_of_disjoint (dis.mono_right (inter_subset_left : W ∩ insert a B ⊆ W))]
      exact card_le_card (union_subset pu inter_subset_right)
    by_cases non : (P.erase a).Nonempty
    · obtain ⟨x,hx,hg,cert⟩ := step (non.mono pe)
      have reduced := cert (P.erase a) pe non (W.erase a) (erase_subset_erase _ ws)
        (dis.mono (erase_subset _ _) (erase_subset _ _)) (by
          intro y hy z hz
          obtain ⟨mz,ar⟩ := mem_filter.mp hz
          obtain ⟨ne,hz⟩ := mem_erase.mp mz
          rcases mem_union.mp (cover y (mem_erase.mp hy).2 (mem_filter.mpr ⟨hz,ar⟩)) with h|h
          · exact mem_union_left _ (mem_erase.mpr ⟨ne,h⟩)
          · exact mem_union_right _ (mem_erase.mpr ⟨ne,h⟩))
      have eq : W.erase a \ B = W \ insert a B := by
        ext y
        simp [and_assoc,and_left_comm,and_comm]
      rw [eq] at reduced
      by_cases aw : a ∈ W
      · rw [card_erase_of_mem aw] at reduced
        have := card_pos.mpr (show W.Nonempty from ⟨a,aw⟩)
        split_ifs at * <;> omega
      rw [erase_eq_of_notMem aw] at reduced
      by_cases ap : a ∈ P
      · rw [card_erase_of_mem ap] at reduced
        by_cases xw : x ∈ W
        · simp only [xw,or_true, if_true] at reduced
          split <;> omega
        by_cases many : 3 ≤ P.card
        · split_ifs at * <;> omega
        have pc := card_pos.mpr non
        rw [card_erase_of_mem ap] at pc
        obtain ⟨v,ev⟩ := card_eq_one.mp (show (P.erase a).card = 1 by
          rw [card_erase_of_mem ap]; omega)
        have pair : P = insert a {v} := by rw [← ev,insert_erase ap]
        have vm : v ∈ P.erase a := ev.symm ▸ mem_singleton_self _
        have va := (mem_erase.mp vm).1
        by_contra! fail
        have tight : 2*W.card+2 ≤ S.card := by
          split_ifs at * <;> omega
        have wc : 1 ≤ W.card := by split_ifs at * <;> omega
        apply break_pair (W:=W) tour mem va.symm ha.2.1 hg tight wc _ _ xw
        · intro xv
          have nx : x ∉ P := by simp [pair,(mem_erase.mp (bs hx)).1,xv]
          have sub : insert x (P ∪ W ∩ insert a B) ⊆ insert a B :=
            insert_subset (mem_insert_of_mem hx) (union_subset pu inter_subset_right)
          have le := card_le_card sub
          rw [card_insert_of_notMem (by simp [nx,xw]),
            card_union_of_disjoint (dis.mono_right inter_subset_left)] at le
          split_ifs at * <;> omega
        · intro z hz
          rcases mem_union.mp (cover a ap hz) with y|y
          · rw [pair] at y
            rcases mem_insert.mp y with e|e
            · exact (tour.1 a (e ▸ (mem_filter.mp hz).2)).elim
            · exact mem_insert.mpr (.inl (mem_singleton.mp e))
          · exact mem_insert_of_mem y
        · intro z hz
          obtain ⟨mz,ar⟩ := mem_filter.mp hz
          obtain ⟨ne,ms⟩ := mem_erase.mp mz
          have zz := mem_union.mp (cover v (mem_erase.mp vm).2 (mem_filter.mpr ⟨ms,ar⟩))
          rcases zz with y|y
          · have zv := mem_erase.mpr ⟨ne,y⟩
            rw [ev] at zv
            exact (tour.1 v (mem_singleton.mp zv ▸ ar)).elim
          · exact y
      · rw [erase_eq_of_notMem ap] at reduced
        simp only [aw,or_false] 
        by_cases hp : 2 ≤ P.card
        · simp only [hp,true_or,if_true] at reduced ⊢; omega
        · simp only [hp, if_false]; split at reduced <;> omega
    · obtain ⟨v,hv⟩ := pn
      have only (z : V) (hz : z ∈ P) : z = a := by
        by_contra e
        exact non ⟨z,mem_erase.mpr ⟨e,hz⟩⟩
      have ap : a ∈ P := only v hv ▸ hv
      have pc : P.card = 1 := card_eq_one.mpr ⟨a,Subset.antisymm
        (fun z hz => mem_singleton.mpr (only z hz)) (singleton_subset_iff.mpr ap)⟩
      have aw : a ∉ W := disjoint_left.mp dis ap
      have sub : out G.Adj S a ⊆ W := by
        intro z hz
        exact (mem_union.mp (cover a ap hz)).resolve_left (fun h =>
          tour.1 a (only z h ▸ (mem_filter.mp hz).2))
      obtain ⟨y,hy,h⟩ := half_vertex tour S (by omega)
      have := (ha.2.1 y hy).trans (card_le_card sub)
      simp only [pc,aw,or_false,show ¬ (2:ℕ) ≤ 1 by decide, if_false]; omega
#print axioms prefix_strict
end SumnerLowDegree.GreedyPool
