import BAComplete
namespace BurrP1.Twin.Spine.Cross
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}

theorem external (ori : ∀ x y,A x y → ¬ A y x) (good : Wide.Good A f)
    (full : Unified.Full A m f) (bd : c+d=m+2)
    (hr : 4≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (tt : (tips u).card=t) (few : t<d) (no : ¬Trio.FitsHere A r u)
    (b : Frame A f r p w) (opt : Prefix.Optimal A f r p w)
    (low : f w<r.val) (h : ℕ) (he : h=(r.val-1)/2-(d-t)) (hp : 1≤h) :
    (inc A univ w \ insert w (univ.image p)).card < t ∧
    c+t ≤ (univ.filter (fun j => A (p j) w)).card+h+1+
      (inc A univ w \ insert w (univ.image p)).card := by
  have bad : (inc A univ w \ insert w (univ.image p)).card < t := by
    by_contra! enough
    obtain ⟨x,i,h,l⟩ := src
    apply no
    apply ArmFree.assemble b ⟨x,i,h,by omega⟩ _ (by omega)
    intro j
    split
    next lo => exact Side.anyLower ori good full bd b opt j lo
    exact ArmFree.upper ori full bd b (by omega) _ (by omega)
  refine ⟨bad,?_⟩
  obtain ⟨q,D,S,cut,pos,_,_,_,hit,_,limit⟩ :=
    Side.count (n:=d-1-(inc A univ w \ insert w (univ.image p)).card) ori full bd b (by omega) (by omega)
  have le : S ⊆ univ.filter (fun j => A (p j) w) :=
    fun j h => mem_filter.mpr ⟨mem_univ _,(hit j h).2⟩
  have := card_le_card le
  omega


theorem reserves (g : Fin c → V) (j : Fin c) (h : ℕ) (le : r.val≤ i.val)
    (je : j.val=r.val+s)
    (prior : (univ.filter fun i => A (g i) w ∧ i.val<j.val).card=r.val+t)
    (total : c+t ≤ (univ.filter fun i => A (g i) w).card+h+1+
       (inc A univ w \ insert w (univ.image g)).card) :
    (∃ Z : Finset (Fin c), Z.card=t ∧ ∀ l∈Z,l.val<s ∧ A (g l) w) ∧
    c ≤ i.val+h+2+(univ.filter fun l => i.val+s<l.val ∧ A (g l) w).card+
      (inc A univ w \ insert w (univ.image g)).card := by
  let D := univ.filter fun i => A (g i) w ∧ i.val<j.val
  change D.card=_ at prior
  constructor
  · let E := D.filter fun v => v.val<s
    have small := Ascent.width (D \ E) s j.val (by
      intro k hk;obtain ⟨a,e⟩ := mem_sdiff.mp hk
      exact ⟨le_of_not_gt (fun l => e (mem_filter.mpr ⟨a,l⟩)),(mem_filter.mp a).2.2⟩)
    have := card_sdiff_add_card_eq_card (show E⊆D from filter_subset _ _)
    obtain ⟨Z,hz,n⟩ := exists_subset_card_eq (s:=E) (n:=t) (by omega)
    exact ⟨Z,n,fun k a => ⟨(mem_filter.mp (hz a)).2,(mem_filter.mp (mem_filter.mp (hz a)).1).2.1⟩⟩
  let M := univ.filter fun l : Fin c => j.val≤l.val ∧ l.val≤ i.val+s
  let B := univ.filter fun l => i.val+s<l.val ∧ A (g l) w
  have sub : (univ.filter fun l => A (g l) w) ⊆ D ∪ M ∪ B := by
    intro l a
    simp only [mem_filter,mem_union,D,M,B] at *
    grind
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le D M
  have := Ascent.width M j.val (i.val+s+1) (fun l a => by have := (mem_filter.mp a).2;omega)
  change c ≤ i.val+h+2+B.card+_
  omega
#print axioms external
#print axioms reserves

end BurrP1.Twin.Spine.Cross
