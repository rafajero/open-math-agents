import Front21
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FanChain
open Degrees Run
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

def Trapped (G : Digraph V) [DecidableRel G.Adj] (k m a : ℕ) : Prop :=
  ∀ Z : Finset V, Z.card ≤ 2*k+4+m → ∃ z ∉ Z, ∀ c ∈ Z, G.Adj z c →
    (m ≤ #(inc G.Adj Z c) ∨ a+m ≤ #(inc G.Adj univ c)) → #(out G.Adj Z c) < k

def Ready (G : Digraph V) [DecidableRel G.Adj] (m a : ℕ) (P : Finset V) : Prop :=
  ∀ c ∈ P, m ≤ #(inc G.Adj P c) ∨ a+m ≤ #(inc G.Adj univ c)

theorem evade (tour : G.IsTournament) {k m a : ℕ} (bad : Trapped G k m a)
    {P J : Finset V} (ready : Ready G m a P) (fits : P.card+J.card ≤ 2*k+4+m)
    (covered : Common G.Adj univ P ⊆ J) :
    ∃ c ∈ P, #(out G.Adj (P ∪ J) c) < k := by
  obtain ⟨z,hz,fail⟩ := bad (P ∪ J) ((card_union_le _ _).trans fits)
  obtain ⟨np,nj⟩ := not_or.mp (mt mem_union.mpr hz)
  by_contra! all
  apply nj
  apply covered
  simp only [Common,mem_filter]
  refine ⟨mem_univ _,?_⟩
  intro c hc
  apply (tour.2 c z (fun e => np (e ▸ hc))).mpr
  intro edge
  apply (fail c (mem_union_left _ hc) edge ?_).not_ge (all c hc)
  exact (ready c hc).imp_left fun h => h.trans (card_le_card (filter_subset_filter _ subset_union_left))
#print axioms evade

set_option maxHeartbeats 1200000 in
theorem initial (tour : G.IsTournament) {k m a : ℕ} (bad : Trapped G k m a)
    (space : 2*k+5+m ≤ Fintype.card V)
    (P : Finset V) (size : P.card ≤ m)
    (safe : ∀ c ∈ P, k ≤ #(out G.Adj univ c) ∧ a+m ≤ #(inc G.Adj univ c)) :
    2*k+5+m ≤ #(Common G.Adj univ P)+P.card := by
  induction P using Finset.induction_on with
  | empty => simpa [Common] using space
  | @insert p P np ih =>
    have pc := card_insert_of_notMem np
    have big := ih (by omega) (fun c hc => safe c (mem_insert_of_mem hc))
    let L := Common G.Adj univ P
    change 2*k+5+m ≤ L.card+P.card at big
    have eq : Common G.Adj univ (insert p P) = L ∩ out G.Adj univ p := by
      ext v
      simp only [L,Common,out,mem_inter,mem_filter,forall_mem_insert]
      tauto
    rw [eq]
    by_contra! small
    obtain ⟨J,sub,left,right,bound⟩ := Run.twoPools (show k ≤ L.card by omega)
      (safe p (mem_insert_self _ _)).1
    obtain ⟨c,hc,fail⟩ := evade tour bad (P:=insert p P) (J:=J)
      (fun v hv => Or.inr (safe v hv).2) (by omega) (eq ▸ sub)
    apply fail.not_ge
    rcases mem_insert.mp hc with rfl|old
    · exact right.trans (card_le_card fun y hy => mem_filter.mpr
        ⟨mem_union_right _ (mem_inter.mp hy).2,(mem_filter.mp (mem_inter.mp hy).1).2⟩)
    exact left.trans (card_le_card fun y hy => mem_filter.mpr
      ⟨mem_union_right _ (mem_inter.mp hy).2,dominates (mem_inter.mp hy).1 c old⟩)
#print axioms initial
end SumnerLowDegree.FanChain
