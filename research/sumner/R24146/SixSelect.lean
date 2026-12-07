import SixMiddle
import SixHall
import BalancedSeed
import MajorSeed
import Initial
import SevenFrontier
import TwoFive
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Eight
open private degree_sum_finset two_mul_sum_outDeg_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
open private tour splitCount from CopyHall
open private highExists from SelectCore
open private partition sidePartition from Families
namespace Sumner.Repeated
variable {P L V : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
  [Fintype V] [DecidableEq V] {C : Digraph P} [DecidableRel C.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
theorem selectDistinctSix (tree : IsOrientedTree C) (key : L → P × Bool)
    (order : Fintype.card P+Fintype.card L=n) (host : Fintype.card V=2*n-2)
    (hk : Fintype.card L=6) (t : G.IsTournament) (hs : semi G (n-5)) (up : Fintype.card P≤8)
    (pi : Function.Injective (fun l => (key l).1)) : ∃ f : Copy C G, score C G key f=0 := by
  classical
  let M (b : Bool) := side key univ b
  have ki : Function.Injective key := fun _ _ e => pi (congrArg Prod.fst e)
  have cnt (b : Bool) : (M b).card=(univ.filter fun l => (key l).2=b).card := by
    exact card_image_of_injective _ pi
  have split (b : Bool) : (M b).card+(M (!b)).card=6 := by
    rw [cnt,cnt,←hk]
    simpa using sidePartition key univ b
  have apart {b i} (a : i∈M b) (c : i∈M (!b)) : False := by
    obtain ⟨x,_,hx⟩ := mem_image.mp ((sideMem _ _ _ _).mp a)
    obtain ⟨y,_,hy⟩ := mem_image.mp ((sideMem _ _ _ _).mp c)
    obtain rfl := pi ((congrArg Prod.fst hx).trans (congrArg Prod.fst hy).symm)
    have q := congrArg Prod.snd (hx.symm.trans hy)
    cases b <;> contradiction
  have alive : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  by_cases small : ∃ c, (M c).card≤1
  · obtain ⟨c,sm⟩ := small
    let S := univ.filter fun l => (key l).2=c
    have sc : S.card≤1 := (cnt c) ▸ sm
    obtain ⟨r,sole⟩ : ∃ r : L, ∀ l∈S, l=r := by
      by_cases has : S.Nonempty
      · obtain ⟨r,hr⟩ := has; exact ⟨r,fun l hl => card_le_one.mp sc l hl r hr⟩
      · exact ⟨Classical.choice alive,fun l hl => (has ⟨l,hl⟩).elim⟩
    apply selectSixEdge tree key order host hk t hs pi r (!c)
    intro l ne
    have hn : (key l).2 ≠ c := fun eq => ne (sole _ (mem_filter.mpr ⟨mem_univ _,eq⟩))
    exact (show ∀ x y : Bool, x≠y → x=(!y) by decide) _ _ hn
  have low (b : Bool) : 2≤(M b).card := by by_contra! bad; exact small ⟨b,by omega⟩
  have tree' := tree
  obtain ⟨T,ht,ho⟩ := tree'
  have semiCore : semi G (Fintype.card P+1) := by simpa [show Fintype.card P+1=n-5 by omega] using hs
  by_cases eq : (M true).card=3
  · obtain ⟨b,hb⟩ : ∃ b : Bool, 10≤(highSet G n b).card := by
      have c := highCover host (by omega) t true
      have mc := Fintype.card_le_of_injective _ pi
      by_cases h : 10≤(highSet G n true).card
      · exact ⟨true,h⟩
      · exact ⟨false,by change 2*n-2≤(highSet G n true).card+(highSet G n false).card at c; omega⟩
    have mb (a : Bool) : (M a).card=3 := by have s := split true; change (M true).card+(M false).card=6 at s; cases a <;> omega
    obtain ⟨a,c,d,ha,hc,hd,ac,ad,cd⟩ := two_lt_card_iff.mp (show 2<(M (!b)).card by rw [mb]; decide)
    obtain ⟨i,hi,j,hj,ij,g,gi,vi,vj,guard⟩ := Sumner.Seven.Repair.seedBalancedSix ht ho t (M b)
      (mb b).ge up a c d ac ad cd ⟨fun h => apart h ha,fun h => apart h hc,fun h => apart h hd⟩ (highSet G n b) hb semiCore
    let f : Copy C G := ⟨g,gi⟩
    refine ⟨f,(zero_iff_hall _).mpr (fun S => ?_)⟩
    by_contra! fail
    obtain ⟨sc,left,_⟩ := fourAfterTwo key f order host hk t hs pi b hi hj ij vi vj fail
    have sel (x : P) (hx : x∈M (!b)) : (x,!b)∈S.image key :=
      left ((sideMem _ _ _ _).mp hx) (fun e => apart hi (e ▸ hx)) (fun e => apart hj (e ▸ hx))
    have tri := (readObstruction G key _ gi order host (by omega) t hs (i,b) (mem_filter.mp vi).2 S fail).2
    exact guard (tri (by omega) (!b) a c d ac ad cd (sel _ ha) (sel _ hc) (sel _ hd))
  obtain ⟨b,mb⟩ : ∃ b : Bool, (M b).card=4 := by
    have s := split true
    change (M true).card+(M false).card=6 at s
    have := low true; have := low false
    by_cases four : (M true).card=4
    · exact ⟨true,four⟩
    · exact ⟨false,by omega⟩
  by_cases big : 6≤(highSet G n b).card
  · obtain ⟨i,hi,j,hj,ij,a,ha,c,hc,ai,aj,ci,cj,ac,g,gi,vi,vj,safe⟩ :=
      Sumner.Seven.Repair.seedMajorSix ht ho t b (M b) mb up (highSet G n b) big semiCore
    let f : Copy C G := ⟨g,gi⟩
    refine ⟨f,(zero_iff_hall _).mpr (fun S => ?_)⟩
    by_contra! fail
    obtain ⟨sc,left,_⟩ := fourAfterTwo key f order host hk t hs pi b hi hj ij vi vj fail
    have ia := left ((sideMem _ _ _ _).mp ha) ai aj
    have ic := left ((sideMem _ _ _ _).mp hc) ci cj
    rcases safe with high|safe
    · exact (readObstruction G key _ gi order host (by omega) t hs (a,b) (mem_filter.mp high).2 S fail).1.omitted ia
    · exact safe (blockAtFour key f (by omega) t hs b ac sc fail ia ic)
  · let H := highSet G n (!b)
    have cov := highCover host (by omega) t b
    have enough : 3*Fintype.card P-3 ≤ Fintype.card ↥H := by rw [Fintype.card_coe]; dsimp only [H]; omega
    let A : Digraph ↥H := ⟨fun x y => G.Adj x.val y.val⟩
    let _ : DecidableRel A.Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.val y.val))
    have atour : A.IsTournament := ⟨fun x => t.1 _,fun x y ne => t.2 _ _ (fun h => ne (Subtype.ext h))⟩
    have mc := Fintype.card_le_of_injective _ pi
    obtain ⟨g,gi⟩ := OMAPort_Sumner.SumnerFC.q31 C ht ho (by omega) A enough atour
    let f : Copy C G := ⟨⟨fun x => (g x).val,fun {_ _} e => g.map_adj' e⟩,fun _ _ eq => gi (Subtype.ext eq)⟩
    obtain ⟨i,j,hi,hj,ij⟩ := one_lt_card_iff.mp (show 1<(M (!b)).card by have := low (!b); omega)
    refine ⟨f,(zero_iff_hall _).mpr (fun S => ?_)⟩
    by_contra! fail
    obtain ⟨sc,_,obs⟩ := fourAfterTwo key f order host hk t hs pi (!b) hi hj ij (g i).property (g j).property fail
    have same (l) (hl : l∈S) : (key l).2=b := by
      by_contra ne
      have q : (key l).2=(!b) := (show ∀ x y : Bool, x≠y → x=(!y) by decide) _ _ ne
      have high : f.val (key l).1∈highSet G n (key l).2 := q ▸ (g (key l).1).property
      exact (readObstruction G key _ f.property order host (by omega) t hs (key l) (mem_filter.mp high).2 S fail).1.omitted (mem_image_of_mem key hl)
    have group : groups key S b=S.image key := by
      apply filter_eq_self.mpr
      rintro _ h; obtain ⟨l,hl,rfl⟩ := mem_image.mp h
      exact same l hl
    have cap := obs.capacity b
    rw [group,card_image_of_injective _ ki,sc,hk] at cap
    omega
end Sumner.Repeated
