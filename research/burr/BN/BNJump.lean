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


variable {Q : Finset V}

/-- Adaptação de capPrev. O arco pode terminar em qualquer posição a partir
    do pivô, desde que pule os doadores e preceda o antecessor da origem.
    O comprimento disponível e o limite de custo são independentes. -/
theorem jumpOver (ori : ∀ x y,A x y → ¬ A y x)
    (full : PairStage.Full A m f) (bd : c+d=m+2) (b : Frame A f R P w)
    (rv : R.val=r.val) (tt : (tips u).card=t)
    (fr : Loose A f s r p w) (st : Stock A f r p w t Q)
    (high : ∀ (i : Fin c) (j : Fin n),j.val=i.val+s → p i=P j)
    (prior : ∀ i, ∀ x∈Q, f x<f (p i))
    (no : ¬Trio.FitsHere A r u) (one : Cross.Single r u)
    (mc : ArcBand.copies u r=a)
    (x y : Fin n) (rx : r.val+s≤x.val) (xc : x.val+2<c+s) (xy : x.val<y.val)
    (size : c+s+y.val≤n+x.val+1) (cost : r.val+s+y.val≤c+2*(t+a)+3+x.val)
    (S : Finset (Fin n)) (sc : S.card=a)
    (loc : ∀ j∈S, x.val<j.val ∧ j.val<y.val ∧ A (P j) (p r)) :
    ¬ A (P y) (P x) := by
  intro arc
  let i : Fin c := ⟨x.val-s,by omega⟩
  have xe : x.val=i.val+s := by dsimp only [i];omega
  let v := y.val-x.val-1
  have ye : y.val=x.val+1+v := by unfold v;omega
  obtain ⟨idx,_,step,new,stock,before⟩ :=
    shift b rv fr st high prior (by omega : r.val ≤ i.val) (by omega) x y xe ye arc
  have eq : p r=P (idx r) := high r _ (by rw [step];split <;> omega)
  let Z := S.image P
  have pi : Function.Injective P := Function.Injective.of_comp b.base.inj
  have zc : Z.card=a := (card_image_of_injective _ pi).trans sc
  have qlo (h) (hq : h∈Q) : f h<f (P (idx r)) := before r h hq
  have zhi (h) (hz : h∈Z) : f (P (idx r))<f h := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    apply b.mono
    have := (loc _ hj).1
    rw [step];split <;> omega
  have dis : Disjoint Q Z := disjoint_left.mpr fun _ hq hz => (qlo _ hq).asymm (zhi _ hz)
  have away (j) (hj : j∈S) (i : Fin c) : j≠idx i := by
    obtain ⟨lo,hi,_⟩ := loc _ hj
    intro e
    have h := congrArg Fin.val e
    rw [step] at h
    split at h <;> omega
  apply no
  apply splitStock new tt one mc (by omega) Z stock.size zc dis
  · intro h hq
    have send := stock.send h hq
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,send⟩,fun hit => ?_⟩
    rcases mem_insert.mp hit with e|e
    · subst h;exact ori _ _ send send
    obtain ⟨i,_,e⟩ := mem_image.mp e
    exact stock.fresh _ hq i (congrArg f e.symm)
  · intro h hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,fun hit => ?_⟩
    · simp only [Function.comp_apply,←eq];exact (loc _ hj).2.2
    obtain ⟨i,_,e⟩ := mem_image.mp ((mem_insert.mp hit).resolve_left (b.sep j))
    exact away j hj i (pi e.symm)
  intro u last
  let k : Fin c := ⟨u.val-1,by omega⟩
  have ki : k.val+1=u.val := by unfold k;dsimp only;omega
  apply topPrev ori full bd new u last k ki
  · rw [card_union_of_disjoint dis,stock.size,zc]
  · intro h hh
    rcases mem_union.mp hh with hq|hz
    · exact stock.pos _ hq
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact b.pos _
  · intro h hh k
    rcases mem_union.mp hh with hq|hz
    · exact stock.fresh _ hq k
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact fun e => away j hj k (b.base.inj e)
  · intro h hh k hk e
    rcases mem_union.mp hh with hq|hz <;> rcases mem_union.mp hk with kq|kz
    · exact stock.inj hq kq e
    · have := qlo h hq;have := zhi k kz;omega
    · have := zhi h hz;have := qlo k kq;omega
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    obtain ⟨l,_,rfl⟩ := mem_image.mp kz
    exact congrArg P (b.base.inj e)
  · intro h hh
    rcases mem_union.mp hh with hq|hz
    · exact before k _ hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have := (loc j hj).2.1
    apply b.mono
    rw [step,if_pos (show i.val < k.val by omega)]
    omega
  omega
#print axioms jumpOver

/-- Um único doador entre as extremidades basta com uma folha no pivô.
    Não há restrição de multiplicidade na origem. -/
theorem shortJump (ori : ∀ x y,A x y → ¬ A y x)
    (full : PairStage.Full A m f) (bd : c+d=m+2) (b : Frame A f R P w)
    (rv : R.val=r.val) (tt : (tips u).card=t)
    (fr : Loose A f s r p w) (st : Stock A f r p w t Q)
    (high : ∀ (i : Fin c) (j : Fin n),j.val=i.val+s → p i=P j)
    (prior : ∀ i, ∀ x∈Q, f x<f (p i))
    (no : ¬Trio.FitsHere A r u) (one : Cross.Single r u)
    (mc : ArcBand.copies u r=1)
    (k z l : Fin n) (rk : r.val+s≤k.val) (kc : k.val+2<c+s)
    (kl : k.val<l.val) (lz : l.val<z.val)
    (size : c+s+z.val≤n+k.val+1) (cost : r.val+s+z.val≤c+2*(t+1)+3+k.val)
    (send : A (P l) (p r)) : ¬ A (P z) (P k) := by
  apply jumpOver ori full bd b rv tt fr st high prior no one mc k z rk kc
    (kl.trans lz) size cost {l} (card_singleton _)
  intro j hj
  rw [mem_singleton.mp hj]
  exact ⟨kl,lz,send⟩
#print axioms shortJump

end BurrP1.Twin.Spine.Packing
