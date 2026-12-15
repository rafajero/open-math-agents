import OpenAll
namespace BurrP1.Twin.Spine.Prefix
open Finset SimpleGraph Wide Notch Tier Reach
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L j q R M s : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f g : V → ℕ} {w : V} {P : ℕ → V}
variable {r i top : Fin c} {u : Fin d → Wide.Base c} {y z : Fin d} {p : Fin c → V}
set_option maxHeartbeats 4400000
variable (good : Wide.Good A f) (rr : 7≤r.val) (b : Frame A f r p w)

def Optimal (A : V → V → Prop) (f : V → ℕ) (r : Fin c) (p : Fin c → V) (w : V) :=
  ∀ j : Fin c, j.val<r.val → ∀ z, Frame A f r z w →
    (∀ k : Fin c, j.val<k.val → z k=p k) → f (p j)≤f (z j)

omit [DecidableRel A] in
theorem improve (w : V) (P : Fin c → V) (bp : Frame A f r P w)
    (n : ℕ) (lim : n≤r.val) :

    ∃ p, Frame A f r p w ∧ (∀ j : Fin c, n≤j.val → p j=P j) ∧
      ∀ j : Fin c, j.val<n → ∀ z, Frame A f r z w →
       (∀ k : Fin c, j.val<k.val → z k=p k) → f (p j)≤f (z j) := by
  induction n generalizing P with
  | zero => exact ⟨P,bp,fun j _ => rfl,by intros;omega⟩
  | succ n ih =>
    let j : Fin c := ⟨n,by omega⟩
    have jv : j.val=n := rfl
    let S := univ.filter fun v : Fin c → V => Frame A f r v w ∧
      ∀ k : Fin c, n<k.val → v k=P k
    obtain ⟨v,hv,mn⟩ := S.exists_min_image (fun v => f (v j))
      ⟨P,mem_filter.mpr ⟨mem_univ _,bp,fun _ _ => rfl⟩⟩
    obtain ⟨fr,rest⟩ := (mem_filter.mp hv).2
    obtain ⟨p,g,fix,small⟩ := ih v fr (by omega)
    refine ⟨p,g,fun k h => (fix k (by omega)).trans (rest k h),?_⟩
    intro i l z h same
    by_cases less : i.val<n
    · exact small i less z h same
    rw [show i=j by omega] at same ⊢
    rw [fix j jv.ge]
    exact mn z (mem_filter.mpr ⟨mem_univ _,h,fun k u =>
      (same k (by omega)).trans ((fix k (by omega)).trans (rest k u))⟩)
#print axioms improve

omit [DecidableRel A] in
include good rr in
theorem select (reach : ∃ v, c+r.val-2≤f v) :
    ∃ p w, Frame A f r p w ∧ Best A f r p ∧ Optimal (A:=A) (f:=f) r p w := by
  obtain ⟨P,w,bp,bst,_⟩ := Tier.selectLex good rr reach
  obtain ⟨p,b,fx,sm⟩ := improve w P bp r.val le_rfl
  refine ⟨p,w,b,?_,sm⟩
  intro t y fr
  rw [fx r le_rfl]
  exact bst _ _ fr
#print axioms select

omit [Fintype V] [DecidableRel A] in
include b in
theorem replaceBelow (lex : Optimal A f r p w) (j h : Fin c) (lim : j.val<r.val)
    (eq : j.val+1=h.val) (q : ℕ → V) (po : ∀ i, i≤j.val → 0<f (q i))
    (st : ∀ i l, i<l → l≤j.val → f (q i)<f (q l))
    (sk : ∀ i, i<j.val → A (q (i+1)) (q i))
    (sep : ∀ i, i≤j.val → q i≠w) (br : A (p h) (q j.val))
    (lt : f (q j.val)<f (p j)) : False := by
  let z (l : Fin c) := if l.val≤j.val then q l.val else p l
  have lower (l : Fin c) (le : l.val≤j.val) : f (q l.val)<f (p j) := by
    rcases lt_or_eq_of_le le with u|u
    · exact (st _ _ u le_rfl).trans lt
    rwa [u]
  have high (l : Fin c) (le : j.val<l.val) : z l=p l := if_neg (by omega)
  have fr : Frame A f r z w := by
    refine ⟨b.wp,b.wh,?_,?_,?_,?_,?_,by rw [high r (by omega)];exact b.br⟩
    · intro l;unfold z;split
      next v =>
        have := Descent.gap st l.val j.val v le_rfl
        have := b.cap j
        omega
      exact b.cap _
    · intro l;unfold z;split
      next v => exact po _ v
      exact b.pos _
    · intro l m le;unfold z;split_ifs
      · exact st _ _ le (by omega)
      · exact (lower _ (by omega)).trans (b.mono _ _ (by omega))
      · omega
      exact b.mono _ _ le
    · intro l;unfold z;split
      next v => exact sep _ v
      exact b.sep _
    intro l m e;unfold z;split_ifs
    · rw [← e];exact sk _ (by omega)
    · omega
    · rw [show m=h by omega,show l=j by omega];exact br
    exact b.path _ _ e
  have v := lex _ lim z fr high
  rw [show z j=q j.val by simp [z]] at v
  omega
#print axioms replaceBelow


end BurrP1.Twin.Spine.Prefix
