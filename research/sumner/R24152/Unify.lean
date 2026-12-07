import Entry
import Parents
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated
open private adj_or_rev_orient leaf_parent_exists unique_neighbor from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Round52
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}

def Exhaustive : Prop := ∀ m, 2≤m → m≤5 → ∀ s ∈ pool m 6, ∃ row : Entry, row.tag=s

theorem embedFromCatalogue (book : Exhaustive) (hW : Fintype.card W=n) (tree : IsOrientedTree D)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hk : (leaves D).card=6)
    (hn : 11≤n) (cap : n≤14) (hs : semi G (n-5)) : Embeds D G := by
  classical
  have hc : 2≤n-(leaves D).card := by omega
  obtain ⟨T,hT,hO⟩ := tree
  have degree (w : W) : T.degree w = (univ.filter fun z => D.Adj w z ∨ D.Adj z w).card := by
    rw [←SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset,mem_filter,mem_univ,true_and]
    exact ⟨adj_or_rev_orient hO,fun h => h.elim (hO.1 _ _) (fun a => (hO.1 _ _ a).symm)⟩
  have leaf (w : W) : w∈leaves D ↔ T.degree w=1 := by simp [leaves,degree]
  have internal (w : W) : w∈core D ↔ T.degree w≠1 := by simp [core,degree]
  let P := ({w : W | T.degree w ≠ 1} : Set W)
  let L := ({w : W | T.degree w = 1} : Set W)
  have cl : Fintype.card L = (leaves D).card := Fintype.card_of_subtype _ leaf
  have cp : Fintype.card P = (core D).card := Fintype.card_of_subtype _ internal
  have order : Fintype.card P+Fintype.card L=n := by
    rw [cl,cp,Nat.add_comm,←hW,←card_univ]
    exact card_filter_add_card_filter_not (s:=univ) _
  have alive : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  choose parent adj using leaf_parent_exists T hT alive
  let A : Finset P := univ.image parent
  let ap (l : L) : A := ⟨parent l,mem_image_of_mem parent (mem_univ _)⟩
  let k (l : L) := (ap l,decide (D.Adj (parent l).val l.val))
  have two := twoParents T hT (show 2≤Fintype.card P by omega) parent adj
  obtain ⟨u,v,ne⟩ := two
  have lower : 2≤A.card := one_lt_card.mpr ⟨parent u,(ap u).property,parent v,(ap v).property,ne⟩
  have upper := card_image_le (s:=univ) (f:=parent)
  change A.card≤_ at upper
  rw [card_univ] at upper
  change A.card ≤ Fintype.card L at upper
  by_cases full : A.card=6
  · have inj : Function.Injective parent := by
      have h : Set.InjOn parent (univ : Finset L) := card_image_iff.mp (by change A.card=univ.card; rw [card_univ]; exact full.trans (cl.trans hk).symm)
      exact fun i j eq => h (mem_univ i) (mem_univ j) eq
    apply embeds_distinct_six hW ⟨T,hT,hO⟩ hV t hc hk (by omega) hs
    intro p hp
    let plus := (leaves D).filter (D.Adj p)
    let minus := (leaves D).filter (fun l => D.Adj l p)
    have dis : Disjoint plus minus := by
      apply Finset.disjoint_left.mpr
      intro l a b
      have f := (mem_filter.mp a).2
      have g := (mem_filter.mp b).2
      exact (hO.2 _ _ (hO.1 _ _ f)).mp f g
    change plus.card+minus.card≤1
    rw [←card_union_of_disjoint dis]
    apply card_le_one.mpr
    have atParent (l : W) (h : l∈plus∪minus) : ∃ a : L, a.val=l ∧ (parent a).val=p := by
      have pair : l∈leaves D ∧ T.Adj l p := by
        rcases mem_union.mp h with h|h
        · exact ⟨(mem_filter.mp h).1,(hO.1 _ _ (mem_filter.mp h).2).symm⟩
        · exact ⟨(mem_filter.mp h).1,hO.1 _ _ (mem_filter.mp h).2⟩
      let a : L := ⟨l,(leaf l).mp pair.1⟩
      exact ⟨a,rfl,unique_neighbor T a.property (adj a) pair.2⟩
    intro l hl r hr
    obtain ⟨a,rfl,ha⟩ := atParent l hl
    obtain ⟨b,rfl,hb⟩ := atParent r hr
    exact congrArg Subtype.val (inj (Subtype.ext (ha.trans hb.symm)))
  have posw : ∀ w ∈ shape k, 0 < total w := by
    intro w hw
    obtain ⟨p,_,rfl⟩ := Multiset.mem_map.mp hw
    obtain ⟨l,_,eq⟩ := mem_image.mp p.property
    have eqa : ap l = p := Subtype.ext eq
    have hh : 0<tally k (p,(k l).2) := card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,Prod.ext eqa rfl⟩⟩
    cases h : (k l).2 <;> rw [h] at hh <;> dsimp only [total,weight] <;> omega
  have mem := memPool (shape k) posw
  rw [totalShape,cl,hk] at mem
  have card : (shape k).card=A.card := by
    rw [shape,Multiset.card_map]; exact Fintype.card_coe A
  rw [card] at mem
  obtain ⟨row,eq⟩ := book A.card lower (by omega) _ mem
  obtain ⟨perm,e,fit⟩ := matchShape row.key k (row.agrees.trans eq)
  let emb : Fin row.arity ↪ P := perm.toEmbedding.trans (Function.Embedding.subtype _)
  refine row.solve hW T hT hO hV t hc hk hs parent adj e emb ?_ hn cap
  intro i
  exact congrArg (fun q : A × Bool => (q.1.val,q.2)) (fit i)
end Sumner.Round52
