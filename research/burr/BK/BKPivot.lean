import BKJump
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

/-- A cobrança do antecessor no pivô arredonda s/2 para cima. Aqui a
é o preço do pivô, igual à multiplicidade dos pedidos na origem. -/
theorem pivotEntries (ori : ∀ x y,A x y → ¬ A y x)
    (rich : PairStage.Full A m f) (bd : c+d=m+2)
    (hr : 4≤r.val) (tt : (tips u).card=t)
    (fr : Loose A f s r p w) (st : Stock A f r p w t Q)
    (high : ∀ (i : Fin c) (j : Fin n),j.val=i.val+s → p i=P j)
    (prior : ∀ i, ∀ x∈Q, f x<f (p i))
    (no : ¬Trio.FitsHere A r u) (one : Cross.Single r u)
    (src : ∃ z i,u z=Sum.inl i ∧ i.val+1=c)
    (mc : ArcBand.copies u r+a=d-t) (pos : 1≤a) (used : a<d-t)
    (x : Fin n) (xe : x.val=r.val+s) (sm : x.val+1<c) (length : c+s≤n) :
    (c-1-x.val)+(t+a+2+(s+1)/2) ≤ (univ.filter fun j : Fin n =>
      x.val+1≤j.val ∧ j.val<c+s ∧ A (P j) (P x)).card := by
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
  have many : (c-1-x.val)+(t+a+2+(s+1)/2)≤T.card := by
    have cap := fr.cap r
    omega
  let idx (i : Fin c) : Fin n := ⟨i.val+s,by omega⟩
  have inj : Function.Injective idx := by
    intro i j e
    have eq : i.val+s=j.val+s := congrArg Fin.val e
    exact Fin.ext (by omega)
  rw [←card_image_of_injective _ inj] at many
  refine many.trans (card_le_card ?_)
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  obtain ⟨_,ri,arc⟩ := mem_filter.mp hi
  have ix : (idx i).val=i.val+s := rfl
  exact mem_filter.mpr ⟨mem_univ _,by omega,by omega,by rw [←high i _ ix,←high r _ xe]; exact arc⟩

#print axioms pivotEntries
end BurrP1.Twin.Spine.Packing
