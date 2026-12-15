import BMHeight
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

/- A primeira parte conserva os dados numéricos da prova de
   B184 (pivotLow). Depois de excluir as entradas externas, repete-se
   a cobrança de tightPrev sem descontar o estoque. -/
theorem pivotExit (ori : ∀ x y,A x y → ¬ A y x)
    (rich : PairStage.Full A m f) (bd : c+d=m+2)
    (_hr : 4≤r.val) (tt : (tips u).card=t)
    (fr : Loose A f s r p w) (st : Stock A f r p w t Q)
    (high : ∀ (i : Fin c) (j : Fin n),j.val=i.val+s → p i=P j)
    (prior : ∀ i, ∀ x∈Q, f x<f (p i))
    (no : ¬Trio.FitsHere A r u) (one : Cross.Single r u)
    (src : ∃ z i,u z=Sum.inl i ∧ i.val+1=c)
    (mc : ArcBand.copies u r+a=d-t) (pos : 1≤a) (used : a<d-t)
    (x : Fin n) (xe : x.val=r.val+s) (sm : x.val+1<c) (length : c+s≤n)
    (unit : d=t+a+1) (even : s%2=0) (ts : t≤s) (tp : 19≤t) (hr5 : 6≤r.val)
    (few : (inc A univ w).card+r.val/2≤c+d)
    (tight : (univ.filter fun j : Fin n =>
      x.val+1≤j.val ∧ j.val<c+s ∧ A (P j) (P x)).card ≤ (c-1-x.val)+(t+a+2+(s+1)/2)) :
    f (p r)=r.val-1+r.val+s ∧ (∀ i, r.val+3<f (p i)) ∧
    (∃ v, A (p r) v ∧ 0<f v ∧ f v≤2) ∧
    ((∀ y, A y (p r) → ∃ i, p i=y) →
      ∃ z, A (p r) z ∧ r.val+2≤f z ∧ f z≤r.val+3) := by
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
  have height (i) : r.val+3<f (p i) := by
    have := stockHeight rich bd fr st prior (by omega) few i
    clear * - this tp
    omega
  refine ⟨highR,height,?_,?_⟩
  · rw [high r x xe]
    exact pivotLow ori rich bd _hr tt fr st high prior no one src mc pos used x xe sm length
      unit even ts (by omega) hr5 few tight
  intro inside
  have empty : (inc A univ (p r) \ (insert w (univ.image p) ∪ (∅ : Finset V))).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨yinc,yout⟩ := mem_sdiff.mp hy
    obtain ⟨i,rfl⟩ := inside y (mem_filter.mp yinc).2
    exact yout (mem_union_left _ (mem_insert_of_mem (mem_image_of_mem p (mem_univ _))))
  obtain ⟨adj,bound,_⟩ := tightPrev (Q:=∅) ori fr (by simp) (by simp) (by simp)
    bd cut strict cert k kr (by simp) (by simp) (c-T.card) ct (by rw [empty];omega)
  rw [card_empty] at bound
  have lim : r.val+3≤q := by clear * - highR bound ts tp hr5;omega
  have free (y) (e : A y (p r)) : f y≠r.val+2 ∧ f y≠r.val+3 := by
    obtain ⟨i,rfl⟩ := inside y e
    have := height i
    clear * - this
    omega
  obtain ⟨z,edge,v⟩ := twoFreeRanks adj (a:=r.val+2) (by omega) (by omega) lim free
  exact ⟨z,edge,by omega,by omega⟩

#print axioms pivotExit
end BurrP1.Twin.Spine.Packing
