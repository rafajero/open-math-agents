import BNBase
import BNNew
import BNEnd
namespace BurrP1.Twin.Spine.Fresh
open Ascent Finset SimpleGraph Thirteen Wide Tier
open scoped Classical
variable {V : Type} [Fintype V] (A : V → V → Prop) [DecidableRel A]
  {c m a d t s : ℕ} {f L : V → ℕ} {r : Fin c} {u : Fin d → Wide.Base c}
  {p : Fin c → V} {w : V}

set_option maxHeartbeats 5000000

theorem assemble (tr : Fresh.Base A f r p w)
    (src : ∃ z i,u z=Sum.inl i ∧ i.val+1=c)
    (top : ∀ i : Fin c,i.val+1=c → d≤(inc A univ (p i) \ insert w (univ.image p)).card)
    (path : ∀ i : Fin c,d≤(inc A univ (p i) \ insert w (univ.image p)).card+(tips u).card+1)
    (pay : d≤(inc A univ w \ insert w (univ.image p)).card+1) :
    Trio.FitsHere A r u := by
  let F (z : Fin d) := inc A univ (Sum.elim p (fun _ => w) (u z)) \ insert w (univ.image p)
  obtain ⟨z,i,e,last⟩ := src
  have cost (J : Finset (Fin d)) : J.card≤(J.biUnion F).card := by
    have cap : J.card ≤ d := by simpa using card_le_univ J
    have reach (v) (hv : v∈J) : (F v).card ≤ (J.biUnion F).card :=
      card_le_card (subset_biUnion_of_mem F hv)
    by_cases h : z∈J
    · apply (cap.trans _).trans (reach z h)
      simpa only [F,e,Sum.elim_inl] using top i last
    have less : J.card+1≤d := by
      have := card_le_univ (insert z J)
      rwa [card_insert_of_notMem h,Fintype.card_fin] at this
    by_cases meet : (J ∩ tips u).Nonempty
    · obtain ⟨v,hv⟩ := meet
      obtain ⟨j,k⟩ := mem_inter.mp hv
      have := reach v j
      unfold F
      simp only [F,(mem_filter.mp k).2,Sum.elim_inr] at this
      omega
    have dis : Disjoint J (tips u) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp meet)
    have bound := card_le_univ (insert z (J ∪ tips u))
    have miss : z∉J ∪ tips u := by simp [h,tips,e]
    rw [card_insert_of_notMem miss,card_union_of_disjoint dis,Fintype.card_fin] at bound
    by_cases ne : J.Nonempty
    · obtain ⟨v,hv⟩ := ne
      have price := reach v hv
      unfold F
      cases k : u v with
      | inl j => simp only [F,k,Sum.elim_inl] at price;have := path j;omega
      | inr t => simp only [F,k,Sum.elim_inr] at price;omega
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨l,li,le⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp cost
  exact ⟨p,w,l,tr.inj,tr.sep,tr.path,tr.br,li,le⟩
#print axioms assemble
theorem fit (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (size : r.val+a+1=c) (hr : 4≤r.val) (arm : 2≤a)
    (src : ∃ z i,u z=Sum.inl i ∧ i.val+1=c)
    (band : a≤r.val+2*(tips u).card+3) : Trio.FitsHere A r u := by
  let m := c+d-2
  have bd : c+d=m+2 := by unfold m;omega
  obtain ⟨f,peak⟩ := seed A ori r.val a m
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*(m+1)+2=2*(c+d) by omega]
  have all (x) (hx : 0<f x) : Fund A m r.val f x := by
    obtain ⟨t,b,h,cost⟩ := bill A peak hr x hx
    exact ⟨t,by omega,h,cost⟩
  by_cases ex : ∃ x y w, Ascent.Forked A f r.val a x y w
  · obtain ⟨p,w,tr⟩ := choose A ori r peak.1.path size hr arm ex
    apply assemble A tr src
    · intro i e;exact indexCost A ori size tr bd i (by omega) (all _ (tr.positive i))
    · intro i
      by_cases lo : i.val<r.val
      · have := lowerCost A ori size tr bd i lo (all _ (tr.positive i));omega
      have := indexCost A ori size tr bd i (by omega) (all _ (tr.positive i));omega
    exact tip A ori size tr bd (all _ (by have := tr.wp;omega))
  obtain ⟨s,L,x,st,hit⟩ := reach A ori peak hr arm size (by omega) ex ch
  obtain ⟨p,w,tr,low,tw,lev⟩ := build A peak.1.path st size hr hit
  have upper (i : Fin c) (hi : r.val ≤ i.val) (z : f (p i)=0) :=
    newCost A ori st tr low tw lev size bd i hi z
  have fund := transfer A peak hr st
  apply assemble A tr src
  · intro i e
    by_cases z : f (p i)=0
    · have := upper i (by omega) z;omega
    exact indexCost A ori size tr bd i (by omega) (fund _ (by omega))
  · intro i
    by_cases h : i.val<r.val
    · have := lowerCost A ori size tr bd i h (fund _ (low _ h).1);omega
    by_cases z : f (p i)=0
    · have := upper i (by omega) z;omega
    have := indexCost A ori size tr bd i (by omega) (fund _ (by omega));omega
  exact tip A ori size tr bd (fund _ tw.1)
#print axioms fit
end BurrP1.Twin.Spine.Fresh
