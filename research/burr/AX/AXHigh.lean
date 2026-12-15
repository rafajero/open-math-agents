import AWFull
namespace BurrP1.Twin.Spine.Side
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000

/- A lower sender to a high tip has rank at most one above the tip.
    A unit descent and the tip would otherwise move the pivot down. -/
omit [DecidableRel A] in
theorem ceiling (good : Wide.Good A f) (hr : 4≤r.val) (b : Frame A f r p w)
    (best : Best A f r p) (high : r.val≤f w) (j : Fin c) (early : j.val<r.val)
    (ed : A (p j) w) : f (p j)≤f w+1 := by
  by_contra! lt
  obtain ⟨y,ey,fy⟩ := (good (p j) (by omega)).1
  apply changePivot good hr b best j early w y ed ey
    (fun e => by rw [← e] at fy;omega) high (by omega) (by omega) (by have := b.cap j;omega)
  intro i le _ eq
  have e : f (p j)≤f (p i) := by
    by_cases h : j=i
    · rw [h]
    exact (b.mono _ _ (by omega)).le
  rw [eq] at e;omega
#print axioms ceiling

/-- A quantitative obstruction at the tip. Among the r lower positions
    only senders ranked strictly above the tip escape the debit. -/
theorem count (ori : ∀ x y,A x y → ¬ A y x) (full : Unified.Full A m f)
    (budget : c+d=m+2) (b : Frame A f r p w) {n : ℕ}
    (bad : (inc A univ w \ insert w (univ.image p)).card+n<d) (one : 1≤n) :
    ∃ q : ℕ, ∃ D S : Finset (Fin c), q<f w ∧ 0<q ∧
      (∀ j∈D, (j : Fin c).val<r.val ∧ f w<f (p j) ∧ A (p j) w) ∧
      2*n+r.val+(q+2-r.val) ≤ q+1+D.card ∧ 2*n≤q+1 ∧
      (∀ j∈S, q<f (p j) ∧ A (p j) w) ∧ S.card≤c ∧
      2*n+2*c+(S.filter fun j => f (p j)≤f w).card≤q+1+2*S.card := by
  obtain ⟨q,cut,cert⟩ := full _ b.wp
  let I := inc A (pool f q) w
  let B := insert w (univ.image p)
  let J := I ∩ B
  let S := univ.filter fun j : Fin c => p j∈J
  let D := S.filter fun j => j.val<r.val ∧ f w<f (p j)
  have what (j) (h : j∈S) : q<f (p j) ∧ A (p j) w := by
    obtain ⟨m,e⟩ := mem_filter.mp (mem_inter.mp (mem_filter.mp h).2).1
    exact ⟨(mem_filter.mp m).2.resolve_left (b.pos j).ne',e⟩
  have sub : J ⊆ S.image p := by
    intro v hv
    obtain ⟨u,k⟩ := mem_inter.mp hv
    rcases mem_insert.mp k with e|e
    · subst v;have g := (mem_filter.mp u).2;exact False.elim (ori _ _ g g)
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,hv⟩)
  have bound : J.card ≤ S.card := (card_le_card sub).trans card_image_le
  have dc : S.card≤c := by simpa using card_le_univ S
  have part : (I \ B).card+J.card=I.card := card_sdiff_add_card_inter _ _
  have ext : (I \ B).card≤(inc A univ w \ B).card :=
    card_le_card (sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  change (inc A univ w \ B).card+n<d at bad
  have bill := cert.1.1.1
  change 2*m+1≤2*I.card+q at bill
  have pos : 0<q := by omega
  have hit : ∀ j∈D, j.val<r.val ∧ f w<f (p j) ∧ A (p j) w := by
    intro j hj
    obtain ⟨s,l,h⟩ := mem_filter.mp hj
    exact ⟨l,h,(what _ s).2⟩
  let T := S.filter fun j => r.val≤j.val
  let L := S.filter fun j => f (p j)≤f w
  have debit : L.card ≤ Terminal.debit A f q w := by
    rw [←card_image_of_injective L (Function.Injective.of_comp b.base.inj : Function.Injective p)]
    apply card_le_card
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨a,l⟩ := mem_filter.mp hj
    obtain ⟨rank,e⟩ := what j a
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rank⟩,e⟩,l⟩
  have tc := Ascent.width T r.val c (fun j h => ⟨(mem_filter.mp h).2,j.isLt⟩)
  have sub' : S ⊆ (D ∪ T) ∪ L := by
    intro j hj
    by_cases h : f (p j)≤f w
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,h⟩)
    apply mem_union_left
    rcases lt_or_ge j.val r.val with u|u
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,u,by omega⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hj,u⟩)
  have := (card_le_card sub').trans (card_union_le _ _)
  have := card_union_le D T
  have cap : ((both A f q w).image f).card≤q := by
    have range' : (both A f q w).image f ⊆ Icc 1 q := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have h : x∈Rich.Low f q := by
        rcases mem_union.mp hx with t|t <;> exact (mem_filter.mp t).1
      exact mem_Icc.mpr (mem_filter.mp h).2
    have ct := card_le_card range'
    rw [Nat.card_Icc] at ct;omega
  have bd : S.image (f ∘ p) ⊆ Ioc q (r.val+c-2) := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact mem_Ioc.mpr ⟨(what _ hj).1,by dsimp;have := b.cap j;have := b.pos (⟨0,by omega⟩);have v := b.cap (⟨0,by omega⟩);dsimp only at v;omega⟩
  have len := card_le_card bd
  rw [card_image_of_injective _ b.base.inj,Nat.card_Ioc] at len
  have := b.wh
  have paid := cert.2 pos
  change 2*m+1+Terminal.debit A f q w≤2*I.card+_ at paid
  refine ⟨q,D,S,cut,pos,hit,by omega,by omega,what,dc,?_⟩
  change 2*n+2*c+L.card≤q+1+2*S.card
  omega
#print axioms count

theorem highTip (ori : ∀ x y,A x y → ¬ A y x) (good : Wide.Good A f)
    (full : Unified.Full A m f) (budget : c+d=m+2)
    (hr : 4≤r.val) (b : Frame A f r p w) (best : Best A f r p) (high : r.val≤f w) :
    d ≤ (inc A univ w \ insert w (univ.image p)).card+1 := by
  by_contra! bad
  obtain ⟨q,D,S,cut,pos,hit,credit,_⟩ := count ori full budget b bad le_rfl
  have one : D.card≤1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨u,v,e⟩ := hit i hi
    obtain ⟨a,z,g⟩ := hit j hj
    have := ceiling good hr b best high i u e
    have := ceiling good hr b best high j a g
    exact b.base.inj (by simp only [Function.comp_apply];omega)
  omega
#print axioms highTip
end BurrP1.Twin.Spine.Side
