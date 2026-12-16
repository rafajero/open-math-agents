import ExitCapacity
/- Erdős 628 P59. Rafael Jerônimo (@rafajero) with Codex. Auxiliary. -/
namespace E628.Link
open Finset E628.Block E628.Partners E628.Escape E628.ShortSide E628.PinnedEdge
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {R T A B H : Finset V} {u v z x y : V}
theorem remote14 (h : Rich G R 6) (thin : Thin G R)
    (zr : z ∈ R) (size : R.card ≤ 14) (small : (R \ nb G R z).card ≤ 7) :
    ∃ s ∈ R, s ≠ z ∧ ¬ G.Adj z s ∧ Disjoint (nb G R z) (nb G R s) := by
  obtain ⟨x,xr,zx,_⟩ := anotherNeighbor G (by decide : 3 ≤ 6) h zr z
  obtain ⟨t,tr,xt,n⟩ := anotherNeighbor G (by decide : 3 ≤ 6) h xr z
  obtain ⟨s,hs,zs⟩ := (h t tr).2 z zr n.symm
  obtain ⟨sr,ts⟩ := (nbMem G).mp hs
  have zt := thin x xr z zr t tr zx.symm xt
  refine ⟨s,sr,fun e => zt (e ▸ ts.symm),zs,?_⟩
  have p := reach G h thin zr small tr
    ⟨x,mem_inter.mpr ⟨(nbMem G).mpr ⟨xr,xt.symm⟩,(nbMem G).mpr ⟨xr,zx⟩⟩⟩
  apply disjoint_left.mpr
  intro y ya yb
  have q := reach G h thin zr small sr ⟨y,mem_inter.mpr ⟨yb,ya⟩⟩
  have dis : Disjoint (nb G R t ∩ nb G R z) (nb G R s ∩ nb G R z) :=
    (apart G thin tr sr ts).mono inter_subset_left inter_subset_left
  have c := card_le_card (union_subset
    (show nb G R t ∩ nb G R z ⊆ nb G R z from inter_subset_right)
    (show nb G R s ∩ nb G R z ⊆ nb G R z from inter_subset_right))
  rw [card_union_of_disjoint dis] at c
  have a := seven G h thin zr
  omega
theorem obstruction14 (h : Rich G R 6) (thin : Thin G R)
    (zr : z ∈ R) (size : R.card ≤ 14) (small : (R \ nb G R z).card ≤ 7)
    (f : V → Fin 5) (hf : TihanySeparator.Proper G (R.erase z) f)
    (all : ∀ i, ∃ x ∈ R, G.Adj z x ∧ f x = i) : False := by
  obtain ⟨s,sr,sz,zs,dis⟩ := remote14 G h thin zr size small
  obtain ⟨y,yr,zy,fy⟩ := all (f s)
  have ys : y ≠ s := fun e => zs (e ▸ zy)
  obtain ⟨b,hb,yb⟩ := (h s sr).2 y yr ys
  obtain ⟨br,sb⟩ := (nbMem G).mp hb
  have bz : b ≠ z := fun e => zs (e ▸ sb.symm)
  have off := hf s (mem_erase.mpr ⟨sz,sr⟩) b (mem_erase.mpr ⟨bz,br⟩) sb
  obtain ⟨x,xr,zx,fx⟩ := all (f b)
  have xb : ¬ G.Adj x b := fun e => hf x (mem_erase.mpr ⟨zx.ne.symm,xr⟩)
    b (mem_erase.mpr ⟨bz,br⟩) e fx
  let T := R \ nb G R z
  have st : s ∈ T := mem_sdiff.mpr ⟨sr,fun e => zs ((nbMem G).mp e).2⟩
  have bt : b ∈ T.erase s := mem_erase.mpr ⟨sb.ne.symm,mem_sdiff.mpr
    ⟨br,fun e => disjoint_left.mp dis e hb⟩⟩
  have few : ((T.erase s).erase b).card ≤ 5 := by
    rw [card_erase_of_mem bt,card_erase_of_mem st]
    change T.card ≤ 7 at small
    omega
  have inc : ∀ w ∈ R, G.Adj z w → ¬ G.Adj w b →
      nb G R w ⊆ (T.erase s).erase b := by
    intro w wr zw wb p hp
    have wp := ((nbMem G).mp hp).2
    have ps : p ≠ s := by
      rintro rfl
      exact disjoint_left.mp dis ((nbMem G).mpr ⟨wr,zw⟩) ((nbMem G).mpr ⟨wr,wp.symm⟩)
    exact mem_erase.mpr ⟨fun e => wb (e ▸ wp),mem_erase.mpr ⟨ps,
      mem_sdiff.mpr ⟨included G hp,fun e => disjoint_left.mp (apart G thin zr wr zw) e hp⟩⟩⟩
  have eq := ShortSide.unique G h xr yr (inc x xr zx xb) (inc y yr zy yb) few
  exact off (fy.symm.trans ((congrArg f eq.symm).trans fx))

def Paint (R : Finset V) := ∀ z ∈ R, ∃ f : V → Fin 5,
  TihanySeparator.Proper G (R.erase z) f ∧ ∀ i, ∃ x ∈ R, G.Adj z x ∧ f x = i

noncomputable def high (R T : Finset V) := T.filter fun v => 6 ≤ (nb G R v).card

theorem ceiling (h : Rich G R 6) (thin : Thin G R) (p : Paint G R)
    (zr : z ∈ R) (size : R.card ≤ 14) : (nb G R z).card ≤ 6 := by
  obtain ⟨f,hf,s⟩ := p z zr
  have l : 7 < (R \ nb G R z).card := lt_of_not_ge
    (fun b => obstruction14 G h thin zr size b f hf s)
  rw [card_sdiff_of_subset (included G)] at l
  omega

omit [DecidableEq V] in
theorem anti (h : Rich G R 6) (ur : u ∈ R) (vr : v ∈ R)
    (sub : nb G R u ⊆ nb G R v) : u = v := by
  by_contra n
  obtain ⟨t,ht,vt⟩ := (h u ur).2 v vr (Ne.symm n)
  exact vt ((nbMem G).mp (sub ht)).2

omit [DecidableEq V] in
theorem oneHigh (h : Rich G R 6) (ar : A ⊆ R) (small : T.card ≤ 6)
    (sub : ∀ i ∈ A, nb G R i ⊆ T) : (high G R A).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨ia,_⟩ := mem_filter.mp hi
  obtain ⟨ja,jd⟩ := mem_filter.mp hj
  have eq := eq_of_subset_of_card_le (sub j ja) (small.trans jd)
  exact anti G h (ar ia) (ar ja) (eq.symm ▸ sub i ia : nb G R i ⊆ nb G R j)

#print axioms remote14
#print axioms obstruction14
#print axioms ceiling
#print axioms anti
#print axioms oneHigh
end E628.Link
