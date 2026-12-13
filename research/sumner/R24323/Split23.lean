import Halve23
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FanChain
open Degrees Run TerminalFanGlue FanResidual AbsorbingPairs
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n k : ℕ} (ih : Induction.SmallerSumner n) (pat : Fintype.card W = n)
    (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (exc : NoSinkAbsorption G D n)
def Mid23 (G : Digraph V) [DecidableRel G.Adj] (n k : ℕ) :=
  univ.filter fun c => k ≤ #(out G.Adj univ c) ∧ #(out G.Adj univ c) < n-3

def Alternative (n k m h : ℕ) : Prop :=
  (m ≤ h ∧ ∀ i : ℕ, 5 ≤ i → 3*i ≤ k+19 → 2^i*(k+22-3*i)+k ≤ n+96) ∨
  (h < m ∧ 2^(k+8-fee23 (m-h))+k ≤ n)

include ih pat tree host tour exc
set_option maxHeartbeats 1800000 in
theorem split23 (p : W) (fan : IsTerminalParent D p) (children : #(out D.Adj univ p) = k)
    (five : 5 ≤ k) (two : 2 ≤ #(inc D.Adj univ p))
    {A B : Finset W} (parts : A ∪ B = pruned D p) (disj : Disjoint A B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, ¬ D.Adj x y ∧ ¬ D.Adj y x)
    (q : W) (hq : q ∈ A) (unique : ∀ a ∈ A, D.Adj a p → a = q)
    (large : 2 ≤ A.card) (bpos : 2 ≤ B.card) (width : B.card ≤ k+4)
    (pay : fee23 (2*B.card-2-#(Mid23 G n k)) ≤ k+4)
    (bad : ¬ Embeds D G) :
    Alternative n k (2*B.card-2) #(Mid23 G n k) := by
  let m := 2*B.card-2
  have count : A.card+B.card = n-k-1 := by
    rw [← card_union_of_disjoint disj, parts,pruned_card tree p,pat,children]
  have med := many_medium_scores_of_nonembedding ih pat tree host tour p fan (k-5) (by omega)
    (by omega) exc bad
  let S := Mid23 G n k
  have ms : k+4 ≤ S.card := by
    refine (show k+4 ≤ k-5+9 by omega).trans (med.trans (card_le_card ?_))
    intro c hc
    obtain ⟨u,l,h⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨u,by omega,by omega⟩
  have safe (c : V) (hc : c ∈ S) : k ≤ #(out G.Adj univ c) ∧
      A.card+m ≤ #(inc G.Adj univ c) := by
    obtain ⟨_,lo,hi⟩ := mem_filter.mp hc
    have d := Degrees.split G.Adj tour (mem_univ c)
    rw [card_univ,host] at d
    unfold m
    omega
  have trap : TwoWays G k m A.card := by
    intro Z size
    have e : m = max 1 (2*B.card-2) := by unfold m; omega
    rw [e]
    exact deferBoth ih pat tree host tour p fan children parts disj cross q hq unique large
      (by omega) bad Z (by unfold m at size;omega)
  have sink := TerminalFive.fan_card_le_sink_leaves fan
  have few := GreedyAbsorption.few_global_scores_le_succ host tour (by omega : 0 < k-2)
    (by omega) (by omega) exc
  have eq : (univ.filter fun x => #(out G.Adj univ x) < k) =
        (univ.filter fun x => #(out G.Adj univ x) ≤ k-2+1) := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    omega
  rw [← eq] at few
  have upper (P : Finset V) (sub : P ⊆ S) (pos : 0 < P.card) :
      #(Common G.Adj univ P)+4 ≤ n := by
    obtain ⟨x,hx⟩ := card_pos.mp pos
    obtain ⟨_,_,hi⟩ := mem_filter.mp (sub hx)
    have bound : Common G.Adj univ P ⊆ out G.Adj univ x :=
      fun z hz => mem_filter.mpr ⟨mem_univ _,dominates hz x hx⟩
    have := card_le_card bound
    omega
  have space : 2*k+5+m ≤ Fintype.card V := by unfold m;omega
  by_cases plenty : m ≤ S.card
  · obtain ⟨P,sub,sz⟩ := exists_subset_card_eq plenty
    refine Or.inl ⟨plenty,?_⟩
    intro i start limit
    have res := commonGap tour (oneWay trap) five (by omega) space P sz
      (fun c h => safe c (sub h)) i start limit
    have := upper P sub (by unfold m at sz;omega)
    omega
  refine Or.inr ⟨lt_of_not_ge plenty,?_⟩
  have rest (c : V) (hc : c ∉ S) (lo : k ≤ #(out G.Adj univ c)) :
      A.card+k ≤ #(out G.Adj univ c) := by
    by_contra! low
    exact hc (mem_filter.mpr ⟨mem_univ _,lo,by omega⟩)
  have res := shortage tour trap five (by omega) space S (by omega) safe rest pay
  exact res.trans (upper S Subset.rfl (by omega))
#print axioms split23
end SumnerLowDegree.FanChain
