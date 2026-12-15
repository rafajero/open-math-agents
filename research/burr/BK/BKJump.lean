import BKTop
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

/-- Mais de a arcos ao pivô permitem saltar pelo último, reservar a folhas
do pivô entre os anteriores e ainda satisfazer todos os pedidos na origem. -/
theorem capPrev (ori : ∀ x y,A x y → ¬ A y x)
    (full : PairStage.Full A m f) (bd : c+d=m+2) (b : Frame A f R P w)
    (a : ℕ) (len : n=c+(c-r.val-1)+2*(t+a)+3)
    (rv : R.val=r.val) (_hr : 4≤r.val) (tt : (tips u).card=t)
    (fr : Loose A f s r p w) (st : Stock A f r p w t Q)
    (high : ∀ (i : Fin c) (j : Fin n),j.val=i.val+s → p i=P j)
    (prior : ∀ i, ∀ x∈Q, f x<f (p i))
    (no : ¬Trio.FitsHere A r u) (one : Cross.Single r u)
    (mc : ArcBand.copies u r=a) (pos : 1≤a) (_used : t+a<d)
    (x : Fin n) (xe : x.val=r.val+s) (_sm : x.val+1<c) (room : r.val+2<c) :
    (univ.filter fun y : Fin n =>
      x.val<y.val ∧ y.val≤c+2*(t+a)+3 ∧ A (P y) (P x)).card ≤ a := by
  let C := univ.filter fun y : Fin n =>
    x.val<y.val ∧ y.val≤c+2*(t+a)+3 ∧ A (P y) (P x)
  change C.card≤a
  by_contra! many
  obtain ⟨y,hy,maxy⟩ := C.exists_max_image Fin.val (card_pos.mp (by omega))
  obtain ⟨_,xy,cap,arc⟩ := mem_filter.mp hy
  have := card_erase_add_one hy
  obtain ⟨S,ss,sc⟩ := exists_subset_card_eq (s:=C.erase y) (n:=a) (by omega)
  have loc (j) (hj : j∈S) : x.val<j.val ∧ j.val<y.val ∧ A (P j) (P x) := by
    obtain ⟨ne,mem⟩ := mem_erase.mp (ss hj)
    have := maxy j mem
    obtain ⟨_,lt,_,edge⟩ := mem_filter.mp mem
    exact ⟨lt,by omega,edge⟩
  let v := y.val-x.val-1
  have ye : y.val=x.val+1+v := by unfold v;omega
  obtain ⟨idx,_,step,new,stock,before⟩ :=
    shift b rv fr st high prior le_rfl (by omega) x y xe ye arc
  have eq : idx r=x := Fin.ext (by rw [step,if_neg (lt_irrefl _)];omega)
  let Z := S.image P
  have pi : Function.Injective P := Function.Injective.of_comp b.base.inj
  have zc : Z.card=a := (card_image_of_injective _ pi).trans sc
  have qlo (h) (hq : h∈Q) : f h<f (P x) := by rw [←eq];exact before r h hq
  have zhi (h) (hz : h∈Z) : f (P x)<f h := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact b.mono _ _ (loc _ hj).1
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
    · simp only [Function.comp_apply,eq];exact (loc _ hj).2.2
    obtain ⟨i,_,e⟩ := mem_image.mp ((mem_insert.mp hit).resolve_left (b.sep j))
    exact away j hj i (pi e.symm)
  intro i last
  let k : Fin c := ⟨i.val-1,by omega⟩
  have ki : k.val+1=i.val := by unfold k;dsimp only;omega
  apply topPrev ori full bd new i last k ki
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
    rw [step,if_pos (show r.val < k.val by omega)]
    omega
  omega
#print axioms capPrev

end BurrP1.Twin.Spine.Packing
