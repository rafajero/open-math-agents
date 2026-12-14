import ArmHall
namespace BurrP1.Twin.Spine.Relay
open Finset SimpleGraph Wide
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L a : ℕ}

-- Keep L upper edges available. Protect only the nearest a from the tip.
-- Moving to a lower pivot keeps the continuation even if it runs through the new tip.
def Candidate (a : ℕ) (A : V → V → Prop) (f : V → ℕ) (r : Fin c) (v : V) : Prop :=
  f v ≤ 2*r.val ∧ ∃ (p : Fin c → V) (w : V), p r=v ∧ 0 < f w ∧ f w ≤ r.val+c-1 ∧ (∀ i, f (p i) ≤ r.val+i.val) ∧
    (∀ j, 0 < f (p j)) ∧ (∀ i j : Fin c, i.val < j.val → f (p i) < f (p j)) ∧
    (∀ j, j.val ≤ r.val+a → p j ≠ w) ∧ (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A v w

set_option maxHeartbeats 1600000 in
theorem switch (A : V → V → Prop) {f : V → ℕ} (ok : Wide.Good A f)
    (r : Fin c) (len : c=r.val+1+L) (p : Fin c → V)
    (mono : ∀ i j : Fin c, i.val < j.val → f (p i) < f (p j))
    (path : ∀ i j, i.val+1=j.val → A (p j) (p i)) (lim : f (p r) ≤ 2*r.val)
    (ceil : ∀ i, f (p i) ≤ r.val+i.val)
    (z' j : Fin c) (early : j.val < r.val) (far : j.val+a<z'.val) (enough : r.val < f (p j)) (e : A (p j) (p z')) :
    Candidate a A f r (p j) := by
  have valid : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f := by
    intro z a
    refine ⟨mem_univ _,by omega,fun b => ?_⟩
    obtain ⟨v,g,k⟩ := (ok z b).1
    exact ⟨v,g,by omega⟩
  obtain ⟨q,qx,qr,qe⟩ := traceRank _ _ _ _ valid (f (p j)-1) (p j) (by omega)
  let u (i : Fin c) : Fin c := ⟨j.val+(i.val-r.val),by omega⟩
  let z := fun i : Fin c =>
    if i.val ≤ r.val then q (f (p j)-1-r.val+i.val) else p (u i)
  have low (i : Fin c) (a : i.val ≤ r.val) :
      f (z i)=f (p j)-1-r.val+i.val+1 := by
    unfold z;rw [if_pos a,qr _ (by omega)]
  have high (i : Fin c) (a : r.val ≤ i.val) : z i=p (u i) := by
    unfold z
    split
    · rw [show f (p j)-1-r.val+i.val=f (p j)-1 by omega,qx,
        show u i=j by apply Fin.ext;dsimp [u];omega]
    rfl
  have up := mono j r (by omega)
  have mid (i : Fin c) (a : r.val < i.val) : f (p j) < f (z i) := by
    rw [high i a.le]
    exact mono _ _ (by dsimp [u];omega)
  have lt' := mono j z' (by omega)
  refine ⟨by omega,z,p z',?_,by omega,by have := ceil z';omega,?_,?_,?_,?_,?_,e⟩
  · rw [high r le_rfl,show u r=j by apply Fin.ext;dsimp [u];omega]
  · intro i
    by_cases h : i.val ≤ r.val
    · rw [low i h];have := ceil j;omega
    rw [high i (by omega)];exact (ceil (u i)).trans (by dsimp [u];omega)
  · intro i
    by_cases b : i.val ≤ r.val
    · rw [low i b];omega
    have := mid i (by omega);omega
  · intro i k lt
    by_cases b : k.val ≤ r.val
    · rw [low k b,low i (by omega)];omega
    by_cases a : i.val ≤ r.val
    · rw [low i a];have := mid k (by omega);omega
    rw [high i (by omega),high k (by omega)]
    exact mono _ _ (by dsimp [u];omega)
  · intro i kept eq
    have lt : f (z i) < f (p z') := by
      by_cases b : i.val ≤ r.val
      · rw [low i b];omega
      rw [high i (by omega)]
      exact mono _ _ (by dsimp [u];omega)
    exact lt.ne (congrArg f eq)
  intro i k eq
  by_cases b : k.val ≤ r.val
  · unfold z
    rw [if_pos b,if_pos (by omega),← eq,← Nat.add_assoc]
    exact qe _ (by omega)
  rw [high k (by omega),high i (by omega)]
  exact path _ _ (by dsimp [u];omega)

theorem ranked (A : V → V → Prop) [DecidableRel A]
    (r : Fin c) (len : c=r.val+1+L) (pos : 0 < r.val) (a : ℕ)
    (f : V → ℕ) (ok : Wide.Stage A m s f) (reach : ∃ v, c+r.val-1 ≤ f v) :
    ∃ (p : Fin c → V) (w : V), Function.Injective p ∧ (∀ j, j.val ≤ r.val+a → p j ≠ w) ∧
      (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A (p r) w ∧
      0 < f w ∧ f w ≤ r.val+c-1 ∧
      (∀ i, f (p i) ≤ r.val+i.val) ∧ (∀ i, 0 < f (p i)) ∧
      (∀ i j : Fin c, i.val < j.val → f (p i) < f (p j)) ∧
      Function.Injective (f ∘ p) ∧
      ∀ j K, j.val < r.val → j.val+a<K.val → A (p j) (p K) → f (p j) ≤ r.val := by
  let S := univ.filter (Candidate a A f r)
  have ex : S.Nonempty := by
    obtain ⟨p,w,_,sep,path,br,bd,wp,wh,mono,_⟩ := Jump.forkTrace A ok.path r pos reach
    exact ⟨p r,mem_filter.mpr ⟨mem_univ _,(bd r).2.1.trans (by omega),p,w,rfl,wp,by omega,
      fun i => (bd i).2.1.trans (by omega),fun j => (bd j).1,mono,(fun j _ => sep j),path,br⟩⟩
  obtain ⟨x,hx,mn⟩ := S.exists_min_image f ex
  obtain ⟨top,p,w,eq,wp,wh,ceil,positive,mono,sep,path,branch⟩ := (mem_filter.mp hx).2
  subst x
  have pi : Function.Injective (f ∘ p) := by
    intro i j h
    change f (p i)=f (p j) at h
    rcases lt_trichotomy i.val j.val with b|b|b
    · exact False.elim ((mono i j b).ne h)
    · exact Fin.ext b
    exact False.elim ((mono j i b).ne h.symm)
  refine ⟨p,w,Function.Injective.of_comp pi,sep,path,branch,wp,wh,ceil,positive,mono,pi,?_⟩
  intro j K early far e
  by_contra! no
  have hit : p j ∈ S := mem_filter.mpr ⟨mem_univ _,switch A ok.path r len p mono path top ceil K j
    (by omega) far no e⟩
  exact (mono j r (by omega)).not_ge (mn _ hit)
#print axioms ranked

#print axioms switch
end BurrP1.Twin.Spine.Relay
