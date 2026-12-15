import AXCovered
namespace BurrP1.Twin.Spine.Rebook
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 4500000

open Nine Reach
variable {s C : ℕ}
structure Loose (A : V → V → Prop) (f : V → ℕ) (s : ℕ) (r : Fin c) (p : Fin c → V) (w : V) : Prop where
  wp : 0 < f w
  wh : f w < r.val
  cap : ∀ i, f (p i) ≤ r.val-1+i.val+s
  pos : ∀ i, 0 < f (p i)
  mono : ∀ i j : Fin c, i.val < j.val → f (p i) < f (p j)
  sep : ∀ i, p i ≠ w
  path : ∀ i j, i.val+1=j.val → A (p j) (p i)
  br : A (p r) w

omit [Fintype V] [DecidableRel A] in
theorem Loose.inj (b : Loose A f s r p w) : Function.Injective (f ∘ p) := by
  intro x y h
  simp only [Function.comp_apply] at h
  rcases lt_trichotomy x.val y.val with l|l|l
  · have := b.mono _ _ l;omega
  · exact Fin.ext l
  have := b.mono _ _ l;omega

def Optimal (A : V → V → Prop) (f : V → ℕ) (s C : ℕ) (r : Fin c) (p : Fin c → V) (w : V) :=
  ∀ j : Fin c, j.val<r.val → ∀ z, Loose A f s r z w → f (z j)≤C →
    (∀ k : Fin c, j.val<k.val → z k=p k) → f (p j)≤f (z j)

omit [DecidableRel A] in
theorem improve (w : V) (P : Fin c → V) (bp : Loose A f s r P w)
    (n : ℕ) (lim : n≤r.val) :

    ∃ p, Loose A f s r p w ∧ (∀ j : Fin c, n≤j.val → p j=P j) ∧
      (∀ j, C<f (p j) → p j=P j) ∧
      ∀ j : Fin c, j.val<n → ∀ z, Loose A f s r z w → f (z j)≤C →
       (∀ k : Fin c, j.val<k.val → z k=p k) → f (p j)≤f (z j) := by
  induction n generalizing P with
  | zero => exact ⟨P,bp,fun j _ => rfl,fun _ _ => rfl,by intros;omega⟩
  | succ n ih =>
    let j : Fin c := ⟨n,by omega⟩
    have jv : j.val=n := rfl
    let S := univ.filter fun v : Fin c → V => Loose A f s r v w ∧
      (∀ k, C<f (v k) → v k=P k) ∧ ∀ k : Fin c, n<k.val → v k=P k
    obtain ⟨v,hv,mn⟩ := S.exists_min_image (fun v => f (v j))
      ⟨P,mem_filter.mpr ⟨mem_univ _,bp,fun _ _ => rfl,fun _ _ => rfl⟩⟩
    obtain ⟨fr,shield,rest⟩ := (mem_filter.mp hv).2
    obtain ⟨p,g,fix,keep,small⟩ := ih v fr (by omega)
    refine ⟨p,g,fun k h => (fix k (by omega)).trans (rest k h),?_,?_⟩
    · intro k hk
      have e := keep k hk
      exact e.trans (shield k (by rwa [←e]))
    intro i l z h cost same
    by_cases less : i.val<n
    · exact small i less z h cost same
    rw [show i=j by omega] at same cost ⊢
    rw [fix j jv.ge]
    have safe (k) (hk : C<f (z k)) : z k=P k := by
      by_cases l : j.val<k.val
      · exact (same k l).trans ((fix k (by omega)).trans (rest k l))
      rcases lt_or_eq_of_le (le_of_not_gt l) with e|e
      · have := h.mono _ _ e;omega
      rw [Fin.ext e] at hk;omega
    exact mn z (mem_filter.mpr ⟨mem_univ _,h,safe,fun k u =>
      (same k (by omega)).trans ((fix k (by omega)).trans (rest k u))⟩)

variable (b : Loose A f s r p w)
omit [Fintype V] [DecidableRel A] in
include b in
theorem replaceBelow (lex : Optimal A f s C r p w) (j h : Fin c) (lim : j.val<r.val)
    (eq : j.val+1=h.val) (q : ℕ → V) (po : ∀ i, i≤j.val → 0<f (q i))
    (st : ∀ i l, i<l → l≤j.val → f (q i)<f (q l))
    (sk : ∀ i, i<j.val → A (q (i+1)) (q i))
    (sep : ∀ i, i≤j.val → q i≠w) (br : A (p h) (q j.val))
    (cheap : f (q j.val)≤C) (lt : f (q j.val)<f (p j)) : False := by
  let z (l : Fin c) := if l.val≤j.val then q l.val else p l
  have lower (l : Fin c) (le : l.val≤j.val) : f (q l.val)<f (p j) := by
    rcases lt_or_eq_of_le le with u|u
    · exact (st _ _ u le_rfl).trans lt
    rwa [u]
  have high (l : Fin c) (le : j.val<l.val) : z l=p l := if_neg (by omega)
  have fr : Loose A f s r z w := by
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
  have v := lex _ lim z fr (by simpa [z] using cheap) high
  rw [show z j=q j.val by simp [z]] at v
  omega

#print axioms Loose.inj
#print axioms improve
#print axioms replaceBelow

end BurrP1.Twin.Spine.Rebook
