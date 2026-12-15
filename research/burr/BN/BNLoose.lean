import AYLoose
namespace BurrP1.Twin.Spine.Retry
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5500000

open Nine Reach Rebook
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}

omit [DecidableRel A] in
/-- Variante de Rebook.improve. A condição de admissibilidade é comum
    a todas as posições, o que permite mover vértices da trilha inicial. -/
theorem refineLine (allow : V → Prop) (g : Fin c → V) (bp : Loose A f s r g w)
    (accept : ∀ j, allow (g j)) (k : ℕ) (lim : k≤r.val) :
    ∃ p, Loose A f s r p w ∧ (∀ j : Fin c, k≤j.val → p j=g j) ∧
      (∀ j, allow (p j)) ∧
      ∀ j : Fin c, j.val<k → ∀ z, Loose A f s r z w → (∀ l, allow (z l)) →
       (∀ l : Fin c, j.val<l.val → z l=p l) → f (p j)≤f (z j) := by
  induction k generalizing g with
  | zero => exact ⟨g,bp,fun _ _ => rfl,accept,by intros;omega⟩
  | succ k ih =>
    let j : Fin c := ⟨k,by omega⟩
    have jv : j.val=k := rfl
    let S := univ.filter fun v : Fin c → V => Loose A f s r v w ∧
      (∀ l, allow (v l)) ∧ ∀ l : Fin c,k<l.val → v l=g l
    obtain ⟨v,hv,mn⟩ := S.exists_min_image (fun v => f (v j))
      ⟨g,mem_filter.mpr ⟨mem_univ _,bp,accept,fun _ _ => rfl⟩⟩
    obtain ⟨fr,shield,rest⟩ := (mem_filter.mp hv).2
    obtain ⟨p,fp,fix,keep,small⟩ := ih v fr shield (by omega)
    refine ⟨p,fp,fun l h => (fix l (by omega)).trans (rest l h),keep,?_⟩
    intro i l z h safe same
    by_cases less : i.val<k
    · exact small i less z h safe same
    rw [show i=j by omega] at same ⊢
    rw [fix j jv.ge]
    exact mn z (mem_filter.mpr ⟨mem_univ _,h,safe,fun l u =>
      (same l (by omega)).trans ((fix l (by omega)).trans (rest l u))⟩)
#print axioms refineLine

omit [Fintype V] [DecidableRel A] in
/-- Uma corda até o pivô permitiria antecipar o trecho de P que
    termina em x. A escolha lexicográfica impede essa substituição. -/
theorem forbidTrail (b : Frame A f R P w) (fr : Loose A f s r p w)
    (allow : V → Prop) (ap : ∀ i, allow (p i)) (aP : ∀ x, allow (P x))
    (best : ∀ j : Fin c, j.val<r.val → ∀ z, Loose A f s r z w → (∀ l, allow (z l)) →
       (∀ l : Fin c, j.val<l.val → z l=p l) → f (p j)≤f (z j))
    (x : Fin n) (xr : r.val≤x.val) (xe : p i=P x)
    (j : Fin c) (gap : i.val+2≤j.val) (jr : j.val≤r.val) : ¬ A (p j) (p i) := by
  intro edge
  let h : Fin c := ⟨j.val-1,by omega⟩
  have hj : h.val+1=j.val := by dsimp only [h];omega
  let idx (u : ℕ) : Fin n := ⟨x.val-h.val+min u h.val,by omega⟩
  have iv (u) (le : u≤h.val) : (idx u).val=x.val-h.val+u := by
    dsimp only [idx];rw [min_eq_left le]
  let q := P ∘ idx
  have endq : q h.val=p i := by
    unfold q;rw [xe,Function.comp_apply,show idx h.val=x from Fin.ext (by rw [iv _ le_rfl];omega)]
  have st (u v) (lt : u<v) (le : v≤h.val) : f (q u)<f (q v) := by
    apply b.mono
    rw [iv u (by omega),iv v le];omega
  have lt : f (q h.val)<f (p h) := by rw [endq];exact fr.mono _ _ (by omega)
  let z (l : Fin c) := if l.val≤h.val then q l.val else p l
  have lower (l : Fin c) (le : l.val≤h.val) : f (q l.val)<f (p h) := by
    rcases lt_or_eq_of_le le with u|u
    · exact (st _ _ u le_rfl).trans lt
    rwa [u]
  have high (l : Fin c) (le : h.val<l.val) : z l=p l := if_neg (by omega)
  have new : Loose A f s r z w := by
    refine ⟨fr.wp,fr.wh,?_,?_,?_,?_,?_,by rw [high r (by omega)];exact fr.br⟩
    · intro l;unfold z;split
      next v =>
        have := Descent.gap st l.val h.val v le_rfl
        have := fr.cap h
        omega
      exact fr.cap _
    · intro l;unfold z;split
      · exact b.pos _
      exact fr.pos _
    · intro l m le;unfold z;split_ifs
      · exact st _ _ le (by omega)
      · exact (lower _ (by omega)).trans (fr.mono _ _ (by omega))
      · omega
      exact fr.mono _ _ le
    · intro l;unfold z;split
      · exact b.sep _
      exact fr.sep _
    intro l m e;unfold z;split_ifs
    · apply b.path;rw [iv _ (by omega),iv _ (by omega)];omega
    · omega
    · rw [show m=j by omega,show l=h by omega,endq];exact edge
    exact fr.path _ _ e
  have ok (l) : allow (z l) := by unfold z;split;exact aP _;exact ap _
  have v := best h (by omega) z new ok high
  rw [show z h=q h.val by simp [z]] at v
  omega
#print axioms forbidTrail
end BurrP1.Twin.Spine.Retry
