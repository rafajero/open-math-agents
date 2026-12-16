import BRTour
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 1800000

include ori in
theorem discharge (S : Finset V) (ne : S.Nonempty)
    (hc : 2≤c) (deg : ∀ x ∈ S, (inc A S x).card=c)
    (tour : ∀ x ∈ S,∀ y ∈ S,x≠y → A x y ∨ A y x)
    (up : ∀ x ∈ S, (out A univ x).card=c+1)
    (high : ∀ x ∈ S, c+2+2 ≤ (inc A univ x).card)
    (a : Fin 2 → Fin c) (w : Fin 2 → Fin 2)
    (ai : Function.Injective a) (onto : Function.Surjective w) : Placed A a w := by
  obtain _|c := c
  · omega
  obtain ⟨P',sub,sz,free⟩ := dominates A ori S ne hc deg tour
  obtain ⟨p,pi,image,path⟩ := tourPath A ori P' sz (by omega)
    (fun _ h _ k => tour _ (sub h) _ (sub k))
  have ps (i) : p i∈S := sub (image ▸ mem_image_of_mem p (mem_univ i))
  have ok (i) : 1 ≤ (options A S (univ.image p) (p i)).card ∧
      (i.val+1<c+1 → 2 ≤ (options A S (univ.image p) (p i)).card) := by
    have cmp : inc A S (p i) \ univ.image p ⊆ options A S (univ.image p) (p i) := by
      intro y hy
      rw [image] at hy ⊢
      exact mem_filter.mpr ⟨hy,free y (mem_filter.mp (mem_sdiff.mp hy).1).1 (mem_sdiff.mp hy).2⟩
    have := card_le_card cmp
    have := outside A ori S p i
    have := deg _ (ps i)
    refine ⟨by omega,fun live => ?_⟩
    have := regSpare A ori S p pi path (b:=0)
      (fun l => by have := deg _ (ps l);omega) i live
    omega
  obtain ⟨g,gi,att,loss⟩ := matchPair A S p ok a ai
  let P := univ.image p
  have pc : P.card ≤ c+1 := card_image_le.trans (by simp)
  obtain ⟨l,seats⟩ := globalSeats A ori S P pc (b:=2) (fun x hx => by have := up x hx;omega) g gi loss w onto
  let o : Fin (c+1) := 0
  let K := univ.image g ∪ univ.image l
  have small : K.card ≤ 2+2 := (card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp)))
  have big := outside A ori univ p o
  have := high _ (ps o)
  obtain ⟨v,hv,off⟩ := exists_mem_notMem_of_card_lt_card
    (show K.card < (inc A univ (p o) \ P).card by unfold P;omega)
  obtain ⟨incoming,miss⟩ := mem_sdiff.mp hv
  exact fromParts A p pi a w Fin.elim0 path g l v gi att seats o rfl (mem_filter.mp incoming).2 miss
    (fun j h => off (mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,h⟩)))
    (fun j h => off (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,h⟩)))

include ori in
theorem excludeSmall (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (hc : 6≤c) (ai : Function.Injective a) (onto : Function.Surjective w)
    (S : Finset V) (gap : Gap A (b+c-1) S) (sz : S.card < 2*(b+c-1)) :
    Placed A a w := by
  have hb : 2≤b := by simpa using Fintype.card_le_of_surjective w onto
  have e : b+c-1 = b+c-2+1 := by omega
  rw [e] at gap
  obtain ⟨data,tour⟩ := smallest A ori S gap (by omega)
  have high (x) (hx : x∈S) : c+2+b ≤ (inc A univ x).card := by
    have := (gap.2 x hx).2.2
    have := (data _ hx).2
    omega
  by_cases two : b=2
  · subst b
    exact discharge A ori S gap.1 (by omega) (fun x hx => by have := (data x hx).1;omega)
      tour (fun x hx => by have := (data x hx).2;omega) high a w ai onto
  exact freePair A S gap.1 (by omega) (fun x hx => by have := (data x hx).1;omega)
    (fun x hx => by have := (data x hx).2;omega) high a w ai onto ori

include ori in
theorem strict (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (hc : 0<c) (ai : Function.Injective a) (onto : Function.Surjective w)
    (pos : ∀ z,(a z).val < 7+s)
    (chi : ((2*(c+2+b+1)-2+s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Placed A a w ∨ ∃ U, Residual A c b U ∧ 2*(b+c-1) ≤ U.card := by
  by_cases sm : c≤6
  · exact .inl (widened A ori a w hc ai onto (fun z => by have := (a z).isLt;omega) chi)
  rcases seven A ori a w hc ai onto pos chi with done|⟨U,g⟩
  · exact .inl done
  by_cases sz : U.card < 2*(b+c-1)
  · exact .inl (excludeSmall A ori a w (by omega) ai onto U g.1 sz)
  exact .inr ⟨U,g,by omega⟩
#print axioms discharge
#print axioms excludeSmall
#print axioms strict
end BurrP1.Twin.Spine.Multi.Seven
