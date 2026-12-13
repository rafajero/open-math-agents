import Bridge
open Finset SimpleGraph SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Sequence
variable {W : Type} [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]

def edges (D : Digraph W) [DecidableRel D.Adj] (S : Finset W) :=
  (S ×ˢ S).filter fun z => D.Adj z.1 z.2

omit [DecidableEq W] in
theorem sparse (tree : IsOrientedTree D) {S : Finset W} (ne : S.Nonempty) :
    (edges D S).card < S.card := by
  classical
  let : Nonempty S := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  obtain ⟨G,tr,ori⟩ := tree
  have top : (⊤ : SimpleGraph S).Connected := SimpleGraph.connected_top
  obtain ⟨F,sub,_,ft⟩ := top.exists_isTree_le_of_le_of_isAcyclic le_top (tr.isAcyclic.induce (S : Set W))
  let : Fintype F.edgeSet := Fintype.ofFinite _
  let E := edges D S
  have m (p : E) := mem_product.mp (mem_filter.mp p.property).1
  have a (p : E) : D.Adj p.val.1 p.val.2 := (mem_filter.mp p.property).2
  let f (p : E) : F.edgeSet := ⟨s((⟨p.val.1,(m p).1⟩ : S),(⟨p.val.2,(m p).2⟩ : S)),sub (ori.1 _ _ (a p))⟩
  have inj : Function.Injective f := by
    intro p q e
    have z := congrArg Subtype.val e
    rcases Sym2.eq_iff.mp z with u|u
    · exact Subtype.ext (Prod.ext (congrArg Subtype.val u.1) (congrArg Subtype.val u.2))
    have x : p.val.1 = q.val.2 := congrArg Subtype.val u.1
    have y : p.val.2 = q.val.1 := congrArg Subtype.val u.2
    exact ((ori.2 _ _ (ori.1 _ _ (a p))).mp (a p) (by rw [x,y]; exact a q)).elim
  have h := Fintype.card_le_of_injective f inj
  rw [card_edgeSet,Fintype.card_coe] at h
  have b := ft.card_edgeFinset
  rw [Fintype.card_coe] at b
  change E.card < S.card
  omega

theorem boundary (tree : IsOrientedTree D) {S : Finset W} (ne : S.Nonempty) :
    (∃ y ∈ S, ∀ x ∈ S, ¬D.Adj x y) ∧ (∃ x ∈ S, ∀ y ∈ S, ¬D.Adj x y) := by
  have h := sparse tree ne
  constructor
  · by_contra! no
    have e : S ⊆ (edges D S).image Prod.snd := by
      intro y hy
      obtain ⟨x,hx,a⟩ := no y hy
      exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,a⟩,rfl⟩
    exact h.not_ge ((card_le_card e).trans card_image_le)
  by_contra! no
  have e : S ⊆ (edges D S).image Prod.fst := by
    intro x hx
    obtain ⟨y,hy,a⟩ := no x hx
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,a⟩,rfl⟩
  exact h.not_ge ((card_le_card e).trans card_image_le)

structure Rooted (D : Digraph W) (S : Finset W) (o : W) : Prop where
  root : o ∈ S
  prev : ∀ y ∈ S, y ≠ o → ∃ x ∈ S, D.Adj x y
  first : ∀ x ∈ S, ¬D.Adj x o
  uniq : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, D.Adj x z → D.Adj y z → x=y

theorem rooted (tree : IsOrientedTree D) {S : Finset W} {o : W} (ho : o ∈ S)
    (prev : ∀ y ∈ S, y ≠ o → ∃ x ∈ S, D.Adj x y) : Rooted D S o := by
  have small := sparse tree (show S.Nonempty from ⟨o,ho⟩)
  have sub : S.erase o ⊆ (edges D S).image Prod.snd := by
    intro y hy
    obtain ⟨e,z⟩ := mem_erase.mp hy
    obtain ⟨x,hx,a⟩ := prev y z e
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,z⟩,a⟩,rfl⟩
  have eq := card_erase_add_one ho
  have s := card_le_card sub
  have t : ((edges D S).image Prod.snd).card ≤ (edges D S).card := card_image_le
  have inj := (card_image_iff (s:=edges D S) (f:=Prod.snd)).mp (by omega)
  have e := eq_of_subset_of_card_le sub (by omega)
  refine ⟨ho,prev,?_,?_⟩
  · intro x hx a
    have m : o ∈ (edges D S).image Prod.snd :=
      mem_image.mpr ⟨(x,o),mem_filter.mpr ⟨mem_product.mpr ⟨hx,ho⟩,a⟩,rfl⟩
    rw [← e] at m
    exact (mem_erase.mp m).1 rfl
  intro x hx y hy z hz a b
  have g : (x,z) ∈ edges D S := mem_filter.mpr ⟨mem_product.mpr ⟨hx,hz⟩,a⟩
  have i : (y,z) ∈ edges D S := mem_filter.mpr ⟨mem_product.mpr ⟨hy,hz⟩,b⟩
  exact congrArg Prod.fst (inj g i rfl)

#print axioms sparse
#print axioms boundary
#print axioms rooted
end SumnerLowDegree.Sequence
