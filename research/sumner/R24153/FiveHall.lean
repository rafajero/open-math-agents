import FiveTight
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Round49
open private highExists from SelectCore
open private degree_sum_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
open private tour splitCount from CopyHall
namespace Sumner.Round53
variable {P L V : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]
  {C : Digraph P} [DecidableRel C.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}

def Witness (C : Digraph P) [DecidableRel C.Adj] (key : L → P × Bool) (pin : P × Bool) (S : Finset L) : Prop :=
  Obstruction key pin S ∧ ∀ l∈S, 2+(univ.filter fun z => (signed C (key l).2).Adj z (key l).1).card ≤ S.card

theorem readFive (key : L → P × Bool) (f : Copy C G)
    (order : Fintype.card P+5=n) (host : Fintype.card V=2*n-2) (hk : Fintype.card L=5)
    (t : G.IsTournament) (hs : semi G (n-5)) (pin : P × Bool)
    (hi : n-1≤degreeS G pin.2 (f.val pin.1)) (S : Finset L)
    (fail : (S.biUnion (choices G key f.val)).card<S.card) : Witness C key pin S := by
  classical
  refine ⟨(readObstruction G key _ f.property (by omega) host (by omega) t hs pin hi S fail).1,?_⟩
  intro l hl
  let p := (key l).1
  let b := (key l).2
  let K := used f.val
  let A := signed G b
  have ip : f.val p∈K := mem_image_of_mem _ (mem_univ p)
  have m : K.card=Fintype.card P := by rw [show K=univ.image f.val from rfl,card_image_of_injective _ f.property,card_univ]
  have pos := card_pos.mpr ⟨_,ip⟩
  have sum := degree_sum_finset (tour t b) K _ ip
  have split := splitCount K (A.Adj (f.val p))
  have supply : n-5≤degreeS G b (f.val p) := by cases h : b <;> first | exact (hs _).1 | exact (hs _).2
  have emb : (univ.filter fun z => (signed C b).Adj z p).image f.val ⊆ K.filter (fun z => A.Adj z (f.val p)) := by
    rintro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ z),?_⟩
    have a := (mem_filter.mp hz).2
    cases h : b <;> simp [h,signed,A] at a ⊢ <;> exact f.val.map_adj' a
  have bound := card_le_card emb
  rw [card_image_of_injective _ f.property] at bound
  have ext := card_le_card (subset_biUnion_of_mem (choices G key f.val) hl)
  change ((univ\K).filter (A.Adj (f.val p))).card≤_ at ext
  change _+_=degreeS G b (f.val p) at split
  change (K.filter (A.Adj (f.val p))).card+(K.filter (fun z => A.Adj z (f.val p))).card=K.card-1 at sum
  change 2+(univ.filter fun z => (signed C b).Adj z p).card≤_
  omega

def Pass (C : Digraph P) [DecidableRel C.Adj] (key : L → P × Bool) : Prop :=
  ∃ pin : P × Bool, ∃ link : P → P → Prop,
    (∀ i, ¬link i i) ∧ (∀ i j, link i j → link j i) ∧ (∀ i j k, link i j → link i k → j=k) ∧
    ∀ S, Witness C key pin S → S.card≤2 ∧ ∃ x y, link x y ∧ (x,true)∈S.image key ∧ (y,false)∈S.image key

theorem selectFive (tree : IsOrientedTree C) (key : L → P × Bool)
    (order : Fintype.card P+5=n) (host : Fintype.card V=2*n-2) (hk : Fintype.card L=5)
    (t : G.IsTournament) (hs : semi G (n-5)) (pass : Pass C key) :
    ∃ f : Copy C G, score C G key f=0 := by
  classical
  obtain ⟨pin,link,irr,sym,uniq,test⟩ := pass
  obtain ⟨v,hv⟩ := highExists (by omega) host t pin.2
  obtain ⟨g,gi,root,safe⟩ := Sumner.Eight.rootedAvoidBudget 1 _ (Fintype.card_pos_iff.mpr ⟨pin.1⟩)
    C rfl tree pin.1 G t.1 (n-5) (by omega) hs v link irr sym uniq
    (fun z => univ.filter (TightPair G (n-5) z)) (tightOne t host (by omega))
    (fun _ _ h => mem_filter.mpr ⟨mem_univ _,tightSym t (mem_filter.mp h).2⟩)
  let f : Copy C G := ⟨g,gi⟩
  refine ⟨f,(zero_iff_hall _).mpr (fun S => ?_)⟩
  by_contra! fail
  obtain ⟨sz,x,y,edge,hx,hy⟩ := test S (readFive key f order host hk t hs pin (root ▸ hv) S fail)
  have xy : x≠y := fun e => irr y (e ▸ edge)
  let K := used g
  let U := S.biUnion (choices G key g)
  have m : K.card=Fintype.card P := by rw [show K=univ.image g from rfl,card_image_of_injective _ gi,card_univ]
  apply safe y x (sym _ _ edge)
  apply mem_filter.mpr
  refine ⟨mem_univ _,fiveTight K U (gi.ne xy) (mem_image_of_mem _ (mem_univ x)) (mem_image_of_mem _ (mem_univ y))
    t (by change U.card<S.card at fail; omega) (by omega) hs ?_ ?_⟩
  · obtain ⟨l,hl,e⟩ := mem_image.mp hx
    intro z hz a
    exact mem_biUnion.mpr ⟨l,hl,by simpa [choices,free,e,signed,K] using And.intro hz a⟩
  · obtain ⟨l,hl,e⟩ := mem_image.mp hy
    intro z hz a
    exact mem_biUnion.mpr ⟨l,hl,by simpa [choices,free,e,signed,K] using And.intro hz a⟩
end Sumner.Round53
