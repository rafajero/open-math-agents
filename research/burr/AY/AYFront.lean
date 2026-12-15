import AYWitness
namespace BurrP1.Twin.Spine.Rebook
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 4500000

open Nine Reach
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}
omit [Fintype V] [DecidableRel A] in
theorem splice {P : Fin n → V} {R : Fin n} (b : Frame A f R P w)
    (rv : R.val=r.val) (le : c≤n)
    (small : Frame A f r p w)
    (agree : ∀ j : Fin c, r.val≤j.val → p j=P (Fin.castLE le j)) :
    ∃ g, Frame A f R g w ∧ (∀ i : Fin c, g (Fin.castLE le i)=p i) ∧ ∀ i, R.val≤ i.val → g i=P i := by
  let g (i : Fin n) := if h : i.val<c then p ⟨i.val,h⟩ else P i
  have left (j : Fin c) : g (Fin.castLE le j)=p j := by simp [g]
  have right (i : Fin n) (high : R.val≤ i.val) : g i=P i := by
    unfold g;split
    next h => exact agree ⟨i.val,h⟩ (by dsimp;omega)
    rfl
  refine ⟨g,⟨b.wp,b.wh,?_,?_,?_,?_,?_,by rw [right R le_rfl];exact b.br⟩,left,right⟩
  · intro i
    rw [rv];unfold g;split
    next h => exact small.cap ⟨i.val,h⟩
    rw [←rv];exact b.cap _
  · intro i;unfold g;split
    · exact small.pos _
    exact b.pos _
  · intro i j lt
    by_cases h : j.val<c
    · rw [show g i=p ⟨i.val,by omega⟩ from left ⟨i.val,by omega⟩,show g j=p ⟨j.val,h⟩ from left ⟨j.val,h⟩]
      exact small.mono _ _ lt
    rw [right j (by omega)]
    by_cases hi : R.val≤ i.val
    · rw [right i hi];exact b.mono i j lt
    have eq : p r=P R := by rw [agree r le_rfl];congr 1;apply Fin.ext;simpa using rv.symm
    rw [show g i=p ⟨i.val,by omega⟩ from left ⟨i.val,by omega⟩]
    have v := small.mono ⟨i.val,by omega⟩ r (by dsimp;omega)
    rw [eq] at v
    exact v.trans (b.mono R j (by omega))
  · intro i;unfold g;split
    · exact small.sep _
    exact b.sep _
  intro i j ij
  by_cases h : j.val<c
  · rw [show g i=p ⟨i.val,by omega⟩ from left ⟨i.val,by omega⟩,show g j=p ⟨j.val,h⟩ from left ⟨j.val,h⟩]
    exact small.path _ _ ij
  rw [right i (by omega),right j (by omega)];exact b.path i j ij

theorem prefixPay (ori : ∀ x y,A x y → ¬ A y x) (good : Wide.Good A f) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (hr : 1≤R.val)
    (low : f w<2*R.val-1) (i : Fin c)
    (k : ℕ) (hi : i.val<k) (pos : R.val<k) (lim : k≤c)
    (lex : Prefix.Optimal A f R P w)
    (le : c≤n) (B : Finset V) (size : B.card≤c+1+t) (tip : w∈B)
    (left : ∀ j : Fin n, j.val<k → P j∈B) :
    d≤(inc A univ (P (Fin.castLE le i)) \ B).card+t+1 := by
  let J : Fin k := ⟨R.val,by omega⟩
  let I : Fin k := ⟨i.val,by omega⟩
  have ji : J.val=R.val := rfl
  have ii : I.val=i.val := rfl
  let emb := Fin.castLE (by omega : k≤n)
  let Q := P ∘ emb
  have frame : Frame A f J Q w := Side.trim b (by omega) ji low
  have est : d+(c-k)≤(inc A univ (Q I) \ insert w (univ.image Q)).card+1 := by
    by_cases h : J.val≤ I.val
    · exact Nat.le.step (ArmFree.upper ori full (by omega) frame (by omega) I h)
    apply Side.anyLower ori good full (by omega) frame _ I (by omega)
    intro j hj z bz fixes
    obtain ⟨v,fv,same,agree⟩ := splice (r:=J) b ji (by omega) bz (by
      intro l hl;exact fixes l (by omega))
    have m := lex (emb j) (show j.val<R.val by omega) v fv (by
      intro l hl
      by_cases lk : l.val<k
      · let a : Fin k := ⟨l.val,lk⟩
        have eq : emb a=l := Fin.ext rfl
        rw [←eq,same a,fixes a (show j.val<l.val from hl)];rfl
      exact agree l (by omega))
    rw [same j] at m
    exact m
  let C := insert w (univ.image Q)
  have sub : C⊆B := by
    apply insert_subset tip
    intro v hv;obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact left (emb j) (show j.val<k from by omega)
  have ct : C.card=k+1 := by
    have ne : w∉univ.image Q := by
      intro h;obtain ⟨j,_,eq⟩ := mem_image.mp h;exact frame.sep j eq
    unfold C;rw [card_insert_of_notMem ne,card_image_of_injective _ (Function.Injective.of_comp
      frame.base.inj : Function.Injective Q),card_univ,Fintype.card_fin]
  let X := inc A univ (Q I)
  have sd : X \ C ⊆ (X \ B) ∪ (B \ C) := by
    intro v hv
    obtain ⟨a,e⟩ := mem_sdiff.mp hv
    by_cases h : v∈B
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,e⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨a,h⟩)
  have := (card_le_card sd).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card sub
  change d+(c-k)≤(X \ C).card+1 at est
  change d≤(X \ B).card+t+1
  omega

#print axioms splice
#print axioms prefixPay

end BurrP1.Twin.Spine.Rebook
