import BLAdj
namespace BurrP1.Twin.Spine.Packing
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook Cross
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}


variable {Q : Finset V} {h l δ v : ℕ} {prices : Fin d → ℕ}

/-- Na igualdade do total da ponta, o corte deixa fora do estoque os
postos um e dois. -/
theorem sendersHigh (rich : PairStage.Full A m f) (bd : c+d=m+2)
    (fr : Loose A f s r p w) (hr : 6≤r.val)
    (few : (inc A univ w).card+r.val/2≤c+d) :
    2<f w ∧ ∀ y, A y w → 0<f y → 2<f y := by
  obtain ⟨q,cut,cert⟩ := rich _ fr.wp
  have paid := cert.2
  have low := fr.wh
  have sub : inc A (pool f q) w ⊆ inc A univ w := filter_subset_filter _ (subset_univ _)
  have size := card_le_card sub
  have eq : inc A (pool f q) w = inc A univ w := eq_of_subset_of_card_le sub (by omega)
  refine ⟨by omega,?_⟩
  intro y e pos
  have h : y∈inc A (pool f q) w := by rw [eq];exact mem_filter.mpr ⟨mem_univ _,e⟩
  have := (mem_filter.mp (mem_filter.mp h).1).2.resolve_left pos.ne'
  omega

#print axioms sendersHigh

theorem twoRanks {x : V} {q : ℕ} (adj : q≤((both A f q x).image f).card+1)
    (hq : 2≤q) (low : ∀ y, A y x → 0<f y → 2<f y) :
    ∃ v, A x v ∧ 0<f v ∧ f v≤2 := by
  by_contra! no
  have sub : (both A f q x).image f ⊆ Icc 3 q := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    apply mem_Icc.mpr
    rcases mem_union.mp hy with a|a
    · obtain ⟨h,e⟩ := mem_filter.mp a
      obtain ⟨pos,hi⟩ := (mem_filter.mp h).2
      exact ⟨no y e pos,hi⟩
    obtain ⟨h,e⟩ := mem_filter.mp a
    obtain ⟨pos,hi⟩ := (mem_filter.mp h).2
    exact ⟨low y e pos,hi⟩
  have := card_le_card sub
  rw [Nat.card_Icc] at this
  omega

#print axioms twoRanks

theorem lowList {v : V} (ori : ∀ x y,A x y → ¬ A y x)
    (rich : PairStage.Full A m f) (bd : c+d=m+2)
    (pos : 0<f v) (low : f v≤2) (p : Fin c → V) :
    d ≤ (inc A univ v \ insert v (univ.image p)).card+1 := by
  obtain ⟨q,cut,cert⟩ := rich v pos
  have cover : inc A (pool f q) v ⊆ (inc A univ v \ insert v (univ.image p)) ∪ univ.image p := by
    intro x hx
    by_cases mem : x∈univ.image p
    · exact mem_union_right _ mem
    have edge := (mem_filter.mp hx).2
    refine mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,edge⟩,?_⟩)
    intro hm
    have eq := (mem_insert.mp hm).resolve_right mem
    subst x
    exact ori _ _ edge edge
  have := (card_le_card cover).trans (card_union_le _ _)
  have len := card_image_le (s:=univ) (f:=p)
  rw [card_univ,Fintype.card_fin] at len
  have bill := cert.2
  omega

#print axioms lowList

/-- Em deslocamento par, se a lista do pivô e a conta da ponta saturam,
uma única folha no pivô força saída para o posto um ou dois. -/
theorem pivotLow (ori : ∀ x y,A x y → ¬ A y x)
    (rich : PairStage.Full A m f) (bd : c+d=m+2)
    (_hr : 4≤r.val) (tt : (tips u).card=t)
    (fr : Loose A f s r p w) (st : Stock A f r p w t Q)
    (high : ∀ (i : Fin c) (j : Fin n),j.val=i.val+s → p i=P j)
    (prior : ∀ i, ∀ x∈Q, f x<f (p i))
    (no : ¬Trio.FitsHere A r u) (one : Cross.Single r u)
    (src : ∃ z i,u z=Sum.inl i ∧ i.val+1=c)
    (mc : ArcBand.copies u r+a=d-t) (pos : 1≤a) (used : a<d-t)
    (x : Fin n) (xe : x.val=r.val+s) (sm : x.val+1<c) (length : c+s≤n)
    (unit : d=t+a+1) (even : s%2=0) (ts : t≤s) (tp : 1≤t) (hr5 : 6≤r.val)
    (few : (inc A univ w).card+r.val/2≤c+d)
    (tight : (univ.filter fun j : Fin n =>
      x.val+1≤j.val ∧ j.val<c+s ∧ A (P j) (P x)).card ≤ (c-1-x.val)+(t+a+2+(s+1)/2)) :
    ∃ v, A (P x) v ∧ 0<f v ∧ f v≤2 := by
  have poor : (inc A univ (p r) \ (insert w (univ.image p) ∪ Q)).card+t+a<d := by
    by_contra! paid
    obtain ⟨l,prices,price,_⟩ := splitPrice r u tt one (by omega) src mc pos used
    apply no
    apply Rebook.sorted ori fr st tt l
    intro z i e
    refine ⟨?_,(prices z i e).1⟩
    by_cases inner : i.val+1<c
    · have eq := one z i e inner
      subst i
      rw [price z e]
      exact paid
    exact (topPlus ori (PairStage.original A rich) bd fr st i (by omega) (by omega)).trans
      (Nat.le_add_right _ _)
  obtain ⟨q,cut,cert⟩ := rich _ (fr.pos r)
  have strict : 0<q := by
    have thin := Cross.smallList (p:=p) (w:=w) ori r Q st.size
      (d:=d) (by unfold Cross.used; rw [Finset.sdiff_sdiff_left',← Finset.sdiff_union_distrib]; omega)
    have := cert.2
    have : (inc A (pool f q) (p r)).card ≤ (inc A univ (p r)).card :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    omega
  let T := univ.filter fun j : Fin c => r.val<j.val ∧ A (p j) (p r)
  let k : Fin c := ⟨r.val-1,by omega⟩
  have kr : k.val+1=r.val := by unfold k;dsimp only;omega
  have pay := chargePrev ori fr st.pos st.fresh st.inj bd cut strict cert k kr (prior k)
    (c-T.card) (if r=r ∨ f w≤q then 0 else 1) (later ori fr r q)
  have zero : (Q.filter fun h => f (p r)<f h)=∅ := by
    apply eq_empty_of_forall_notMem
    intro h hh
    obtain ⟨a,e⟩ := mem_filter.mp hh
    exact (prior r h a).not_gt e
  rw [zero,card_empty,if_pos (Or.inl rfl)] at pay
  let idx (i : Fin c) : Fin n := ⟨i.val+s,by omega⟩
  have inj : Function.Injective idx := by
    intro i j e
    have eq : i.val+s=j.val+s := congrArg Fin.val e
    exact Fin.ext (by omega)
  have top : T.image idx ⊆ (univ.filter fun j : Fin n =>
      x.val+1≤j.val ∧ j.val<c+s ∧ A (P j) (P x)) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨_,ri,arc⟩ := mem_filter.mp hi
    have ix : (idx i).val=i.val+s := rfl
    exact mem_filter.mpr ⟨mem_univ _,by omega,by omega,by rw [←high i _ ix,←high r _ xe]; exact arc⟩
  have capT := (card_le_card top).trans tight
  rw [card_image_of_injective _ inj] at capT
  have cap := fr.cap r
  have highR : f (p r)=r.val-1+r.val+s := by omega
  have ct := later ori fr r q
  rw [if_pos (Or.inl rfl),Nat.add_zero] at ct
  obtain ⟨adj,cutbound,_⟩ := tightPrev ori fr st.pos st.fresh st.inj bd cut strict cert k kr
    (prior k) (fun j _ => prior j) (c-T.card) ct (by omega)
  rw [st.size] at cutbound
  obtain ⟨hw,good⟩ := sendersHigh rich bd fr hr5 few
  obtain ⟨h,hh⟩ := card_pos.mp (show 0<Q.card by rw [st.size];omega)
  have lo : 2<f h := good h (st.send h hh) (st.pos h hh)
  rw [←high r x xe]
  apply twoRanks adj (by omega)
  intro y edge positive
  by_contra! tiny
  have inside : y∈insert w (univ.image p) ∪ Q := by
    by_contra out
    have many := card_pos.mpr (show (inc A univ (p r) \ (insert w (univ.image p) ∪ Q)).Nonempty from
      ⟨y,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,edge⟩,out⟩⟩)
    omega
  rcases mem_union.mp inside with hi|hi
  · rcases mem_insert.mp hi with e|e
    · subst y;omega
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    have := prior i h hh
    omega
  exact tiny.not_gt (good y (st.send y hi) positive)
#print axioms pivotLow

end BurrP1.Twin.Spine.Packing
