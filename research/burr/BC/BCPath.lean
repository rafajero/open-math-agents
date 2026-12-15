import BCLocate
/- Adapted from BAPath.lean for the extended path. -/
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

theorem longPath (C : ℕ → ℕ) (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 4≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (tt : (tips u).card=t) (few : t<d)
    (len : L=t+((r.val-1)/2-(d-t))) (space : r.val+L<c)
    (no : ¬Trio.FitsHere A r u) :
    ∃ (f : V → ℕ) (w : V) (P : Fin (c+(c-r.val-1)+2*t) → V) (R : Fin (c+(c-r.val-1)+2*t))
      (g p : Fin c → V) (s : ℕ) (Q : Finset V),
     Wide.Good A f ∧ Unified.Full A (c+d-2) f ∧
     Frame A f R P w ∧ R.val=r.val ∧ Frame A f r g w ∧ Prefix.Optimal A f r g w ∧
     (∀ (i : Fin (c+(c-r.val-1)+2*t)) (j : Fin c), i.val=j.val → P i=g j) ∧
     Loose A f s r p w ∧ Optimal A f s (C s) r p w ∧ Stock A f r p w t Q ∧
     t≤s ∧ s≤L ∧ (∀ (i : Fin c) (j : Fin (c+(c-r.val-1)+2*t)), (r.val≤ i.val ∨ C s<f (p i)) → j.val=i.val+s → p i=P j) ∧
     (∀ i, (r.val≤ i.val ∨ C s<f (p i)) → ∀ x∈Q, f x<f (p i)) ∧
     ∃ j : Fin c,j.val=r.val+s ∧
      (univ.filter fun l => A (g l) w ∧ l.val<j.val).card=r.val+t := by
  obtain ⟨f,v,g,R,p,s,j,good,full,bg,rv,b,opt,old,st,sl,je,edge,pr,lowW⟩ :=
    longLocate ori chi hr src tt few len space no
  let n := c+(c-r.val-1)+2*t
  have le : c≤n := by unfold n;omega
  let h := Fin.castLE le
  let S := univ.filter (fun i => A (p i) v)
  have prior : (S.filter fun l => l.val<j.val).card=r.val+t := by
    simpa only [S,filter_filter] using pr
  let idx (i : Fin c) : Fin n := ⟨i.val+s,by omega⟩
  have step (i : Fin c) : (idx i).val=i.val+s := rfl
  have pivot : idx r=h j := Fin.ext je.symm
  have init : Loose A f s r (g ∘ idx) v := by
    refine ⟨b.wp,lowW,?_,fun _ => bg.pos _,fun i j e => bg.mono _ _ (by rw [step,step];omega),
      fun _ => bg.sep _,fun i j e => bg.path _ _ (by rw [step,step];omega),?_⟩
    · intro i;have := bg.cap (idx i);simp only [Function.comp_apply];rw [step,rv] at this;omega
    simp only [Function.comp_apply,pivot];rw [old (h j) j rfl];exact edge
  obtain ⟨z,fr,hold,fixed,lex⟩ := improve (C:=C s) v _ init r.val le_rfl
  have high (i : Fin c) (k : Fin n) (a : r.val≤ i.val ∨ C s<f (z i)) (e : k.val=i.val+s) : z i=g k := by
    have eq : z i=(g ∘ idx) i := a.elim (hold i) (fixed i)
    rw [eq];exact congrArg g (show idx i=k from Fin.ext e.symm)
  let U := univ.filter fun i : Fin c => r.val≤ i.val ∨ C s<f (z i)
  obtain ⟨l,hl,mn⟩ := U.exists_min_image Fin.val ⟨r,mem_filter.mpr ⟨mem_univ _,.inl le_rfl⟩⟩
  have lr : l.val≤r.val := mn r (mem_filter.mpr ⟨mem_univ _,.inl le_rfl⟩)
  let W := S.filter fun i => i.val<l.val+s
  let F := S.filter fun i => i.val<j.val
  have sub : W⊆F := by
    intro i hi;obtain ⟨a,v⟩ := mem_filter.mp hi; exact mem_filter.mpr ⟨a,by omega⟩
  have upper := Ascent.width (F \ W) (l.val+s) j.val (by
    intro k hk
    obtain ⟨a,u⟩ := mem_sdiff.mp hk
    obtain ⟨a,b⟩ := mem_filter.mp a
    exact ⟨le_of_not_gt fun e => u (mem_filter.mpr ⟨a,e⟩),b⟩)
  change F.card=r.val+t at prior
  have := card_sdiff_add_card_eq_card sub
  have eq : z l=p ⟨l.val+s,by omega⟩ := (high l (idx l) (mem_filter.mp hl).2 rfl).trans (old _ _ rfl)
  obtain ⟨T,stk,below⟩ := reserve (t:=t) fr b.base.inj l lr W (by omega) (by
    intro i hi
    obtain ⟨a,v⟩ := mem_filter.mp hi
    rw [eq];exact ⟨(mem_filter.mp a).2,b.pos i,b.mono i _ v⟩)
  refine ⟨f,v,g,R,p,z,s,T,good,full,bg,rv,b,opt,old,fr,lex,stk,st,by omega,high,?_,?_⟩
  · intro i hi x hx
    have h := mn i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    rcases h.eq_or_lt with e|e
    · rw [←Fin.ext e];exact below x hx
    exact (below x hx).trans (fr.mono _ _ e)
  exact ⟨j,je,pr⟩
#print axioms longPath

end BurrP1.Twin.Spine.Packing
