import Realize
open Digraph SimpleGraph Finset SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open private adj_or_rev_orient core_isTree leaf_parent_exists from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Round55
instance revDec (b : Bool) (D : Digraph W) [DecidableRel D.Adj] : DecidableRel (reverseIf b D).Adj :=
  fun x y => inferInstanceAs (Decidable (ite _ _ _))
instance coreDec {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (D : Digraph W) [DecidableRel D.Adj] : DecidableRel (coreGraph T D).Adj :=
  fun x y => inferInstanceAs (Decidable (D.Adj x.val y.val))

theorem tagChange {W : Type} [Fintype W] [DecidableEq W] {T : SimpleGraph W} [DecidableRel T.Adj]
    {D : Digraph W} [DecidableRel D.Adj] (ho : D.IsOrientation T) {m E F}
    (s : Label (coreGraph T D) m E) (p : Move) (ok : p.valid m E F=true)
    (parent : Leaf T → Interior T) (adj : ∀ l,T.Adj l.val (parent l).val) (l : Leaf T) :
    leafTag (D:=reverseIf p.flip D) (s.change p ok) parent l=p.key (leafTag s parent l) := by
  change 2*p.atV (s.num (parent l)) + (decide (if p.flip then D.Adj l.val (parent l).val else D.Adj (parent l).val l.val)).toNat = p.key (leafTag s parent l)
  have a := ho.2 _ _ (adj l)
  by_cases d : D.Adj (parent l).val l.val
  · have no := (ho.2 _ _ (adj l).symm).mp d
    cases b : p.flip <;> simp [leafTag,Move.key,b,d,no,show (2*s.num (parent l)+1)/2=s.num (parent l) by omega,show (2*s.num (parent l)+1)%2=1 by omega]
  · have yes := a.mpr d
    cases b : p.flip <;> simp [leafTag,reverseIf,Move.key,Label.change,b,d,yes]

def IsRow {W : Type} (D : Digraph W) (m : ℕ) (bk : Book) (v : ℕ) : Prop :=
  ∃ (b : Bool) (f : W ≃ (Fin m ⊕ Fin 5)), ∀ x y,(reverseIf b D).Adj x y ↔ (rowGraph m bk.arcs v).Adj (f x) (f y)

theorem coverOf {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (tree : IsOrientedTree D) {k : ℕ} (size : Fintype.card W=(k+1)+5)
    (five : (leaves D).card=5) {Good : Book → Prop} (chooseBook : ∀ E∈coreWords k,
      ∃ (bk : Book) (p : Move), p.valid (k+1) E bk.arcs=true ∧ bk.covers (k+1)=true ∧ Good bk) :
    ∃ (bk : Book) (v : ℕ), Good bk ∧ bk.rows.find v=some v ∧ IsRow D (k+1) bk v := by
  classical
  obtain ⟨T,ht,ho⟩ := tree
  have leaf (w : W) : w∈leaves D ↔ T.degree w=1 := by
    have degree : T.degree w=(univ.filter fun z => D.Adj w z ∨ D.Adj z w).card := by
      rw [←SimpleGraph.card_neighborFinset_eq_degree];congr 1;ext z
      simp only [SimpleGraph.mem_neighborFinset,mem_filter,mem_univ,true_and]
      exact ⟨adj_or_rev_orient ho,fun h => h.elim (ho.1 _ _) (fun a => (ho.1 _ _ a).symm)⟩
    simp [leaves,degree]
  have nl : Fintype.card (Leaf T)=5 := (Fintype.card_of_subtype _ leaf).trans five
  have nc : Fintype.card (Interior T)=k+1 := by
    change Fintype.card {x : W // ¬T.degree x=1}=_
    rw [Fintype.card_subtype_compl,size];change _-Fintype.card (Leaf T)=_;omega
  have alive := Fintype.card_pos_iff.mp (by omega : 0<Fintype.card (Interior T))
  haveI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  choose parent adj using leaf_parent_exists T ht alive
  have tc : IsOrientedTree (coreGraph T D) := ⟨T.induce _,core_isTree T ht alive,fun _ _ a => ho.1 _ _ a,fun _ _ a => ho.2 _ _ a⟩
  obtain ⟨E,mem,⟨s⟩⟩ := orderedCore k _ nc tc
  obtain ⟨bk,p,op,cert,good⟩ := chooseBook E mem
  let D' := reverseIf p.flip D
  let s' : Label (coreGraph T D') (k+1) bk.arcs := s.change p op
  let tag := leafTag s' parent
  have old (l : Leaf T) : tag l / 2=s'.num (parent l) := by
    dsimp [tag,leafTag];cases decide (D'.Adj (parent l).val l.val) <;> simp <;> omega
  have ho' := orientRev ho p.flip
  obtain ⟨q,oq,v,hv,f,fit⟩ := leafRows (Fintype.equivFinOfCardEq nl).symm tag cert
    (fun l => by have := old l;have := s'.lt (parent l);omega)
    (fun i hi => by obtain ⟨l,eq⟩ := tipParent ht ho' parent adj s' hi;exact ⟨l,(old l).trans eq⟩)
  let D'' := reverseIf q.flip D'
  let s'' : Label (coreGraph T D'') (k+1) bk.arcs := s'.change q oq
  have goodFit : List.ofFn (fun i => leafTag s'' parent (f i))=unpackKeys v := by
    rw [←fit];congr 1;funext i
    exact tagChange ho' s' q oq parent adj _
  obtain ⟨e,matchE⟩ := realize ht (orientRev ho' q.flip) s'' parent adj f goodFit alive
  exact ⟨bk,v,good,hv,q.flip^^p.flip,e,by simpa only [D'',D',reverseTwice] using matchE⟩
end Sumner.Round55
