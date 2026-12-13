import Step8
import SingleAllOrders
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_induced_forest_of_ih)
namespace SumnerLowDegree.FanChain
open Degrees Run TerminalFanGlue FanResidual

variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
def Blocked (G : Digraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ Z : Finset V, Z.card ≤ 2*k+2 → ∃ z ∉ Z, ∀ q ∈ Z, G.Adj z q → #(out G.Adj Z q) < k

theorem blocked {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    {n k : ℕ} (ih : Induction.SmallerSumner n) (pat : Fintype.card W = n)
    (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (p : W) (fan : IsTerminalParent D p) (children : #(out D.Adj univ p) = k)
    (one : #(inc D.Adj univ p) = 1) (room : k+3 ≤ n) (bad : ¬ Embeds D G) :
    Blocked G k := by
  intro Z size
  let U := univ \ Z
  have mass := le_card_sdiff Z univ
  rw [card_univ,host] at mass
  change 2*n-2-Z.card ≤ U.card at mass
  obtain ⟨q, hq, unique⟩ := exists_predecessor_mem_pruned tree fan one
  have prunedSize : #(pruned D p) = n-k-1 := by rw [pruned_card tree p, pat,children]
  obtain ⟨f, hf⟩ := embeds_induced_forest_of_ih ih tree
    (A := pruned D p) (by omega) (by omega) tour (U := U) (by omega) (by omega)
  refine ⟨_,(mem_sdiff.mp (f ⟨q,hq⟩).property).2,?_⟩
  intro y hy qy
  by_contra! supply
  apply bad
  rw [← children] at supply
  exact extend_pruned fan hq (fun w h => (unique w).mp h) f hf
      y (fun h => (mem_sdiff.mp h).2 hy) qy (out G.Adj Z y) supply
      (fun _ h => (mem_filter.mp h).2)
      (fun z hz => ⟨fun eq => tour.1 y (eq ▸ (mem_filter.mp hz).2),
        fun h => (mem_sdiff.mp h).2 (mem_filter.mp hz).1⟩)
#print axioms blocked

omit [Fintype V] [DecidableEq V] in
theorem dominates {S P : Finset V} {p : V} (hp : p ∈ Common G.Adj S P) : ∀ q ∈ P, G.Adj q p := (mem_filter.mp hp).2
#print axioms dominates

theorem forceLarge (T : G.IsTournament) {k : ℕ} (bad : Blocked G k)
    (P : Finset V) (p : V) (hp : p ∈ Common G.Adj univ P)
    (big : k+1 ≤ #(Common G.Adj univ P)) (many : k ≤ #(out G.Adj univ p))
    (gap : P.card ≤ #(out G.Adj (Common G.Adj univ P) p)+2) :
    2*k+3 ≤ #(Common G.Adj univ (insert p P)) + #(insert p P) := by
  let L := Common G.Adj univ P
  have np : p ∉ P := fun e => T.1 p ((dominates hp) p e)
  have qc := card_insert_of_notMem np
  have eq : Common G.Adj univ (insert p P) = out G.Adj L p := by
    ext v
    simp only [Common,L,out,mem_filter,forall_mem_insert]
    tauto
  rw [eq]
  by_contra! small
  change p ∈ L at hp
  change k+1 ≤ L.card at big
  change P.card ≤ #(out G.Adj L p)+2 at gap
  have ot : (L.erase p) ∩ out G.Adj univ p = out G.Adj L p := by
    ext z
    by_cases h : z=p
    · subst z; simp [out,T.1]
    simp only [out,mem_inter,mem_erase,mem_filter]
    exact ⟨fun u => ⟨u.1.2,u.2.2⟩,fun u => ⟨⟨h,u.1⟩,mem_univ _,u.2⟩⟩
  obtain ⟨J,sj,jl,jo,jc⟩ := Leaves.pools (show k ≤ (L.erase p).card by
    have := card_erase_add_one hp; omega) many
  rw [ot] at sj jc
  let Z := insert p P ∪ J
  obtain ⟨z,nz,hz⟩ := bad Z (by unfold Z; have := card_union_le (insert p P) J; omega)
  obtain ⟨a,b⟩ := not_or.mp (mt mem_union.mpr nz)
  obtain ⟨q,hq,rq⟩ := hit G.Adj T hp (mem_univ z) a (fun e => b (sj e))
  apply (hz q (mem_union_left _ hq) rq).not_ge
  rcases mem_insert.mp hq with rfl|old
  · exact jo.trans (card_le_card fun w hw => mem_filter.mpr
      ⟨mem_union_right _ (mem_inter.mp hw).2,(mem_filter.mp (mem_inter.mp hw).1).2⟩)
  have pp : p ∉ (L.erase p) ∩ J := fun h => (mem_erase.mp (mem_inter.mp h).1).1 rfl
  rw [← card_insert_of_notMem pp] at jl
  apply jl.trans
  apply card_le_card
  intro w hw
  rcases mem_insert.mp hw with rfl|hw
  · exact mem_filter.mpr ⟨mem_union_left _ (mem_insert_self _ _),(dominates hp) q old⟩
  obtain ⟨w',j⟩ := mem_inter.mp hw
  exact mem_filter.mpr ⟨mem_union_right _ j,(dominates (mem_erase.mp w').2) q old⟩
#print axioms forceLarge
end SumnerLowDegree.FanChain
