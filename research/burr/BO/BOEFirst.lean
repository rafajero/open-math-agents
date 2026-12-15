import BOEFPath
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {c b m : ℕ}
set_option maxHeartbeats 2500000

include ori in
theorem fanSeats (S P : Finset V) (size : P.card ≤ c+1)
    (deg : ∀ x ∈ S, b+c ≤ (out A S x).card)
    (g : Fin 2 → V) (gi : Function.Injective g)
    (loss : ∀ z, g z ∈ S ∧ ∃ w ∈ P, ¬ A (g z) w)
    (w : Fin b → Fin 2) (onto : Function.Surjective w) :
    ∃ l : Fin b → V, Seats A P g w l := by
  let R := fun x y => A x y ∧ y ∉ P
  have ro : ∀ x y,R x y → ¬R y x := fun x y a h => ori _ _ a.1 h.1
  let G := univ.image g
  have large (x) (hx : x ∈ G) : b ≤ (out R univ x).card := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    obtain ⟨gs,v,vp,no⟩ := loss z
    have sub : out A S (g z) ⊆ P.erase v ∪ out R univ (g z) := by
      intro y hy
      have e := (mem_filter.mp hy).2
      by_cases hp : y ∈ P
      · exact mem_union_left _ (mem_erase.mpr ⟨by rintro rfl;exact no e,hp⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e,hp⟩)
    have := (deg _ gs).trans ((card_le_card sub).trans (card_union_le _ _))
    have := card_erase_add_one vp
    omega
  have hb : 2≤b := by simpa using Fintype.card_le_of_surjective w onto
  have exp : Expand (Thirteen.flip R) (b+0+0-1) 2 G :=
    seed R ro G (fun x hx => by have := large _ hx;omega)
  have sz : G.card ≤ 0+2+0 := card_image_le.trans (by simp)
  have inG (z) : g z ∈ G := mem_image_of_mem _ (mem_univ _)
  obtain ⟨l,li,ok⟩ := privateLeaves R (d:=0) (c:=0) exp sz g gi inG inG w onto
  refine ⟨l,li,fun i => ⟨?_,(ok i).2.1⟩⟩
  exact fun h => (ok i).1 ((mem_union.mp h).resolve_left (ok i).2.2)
#print axioms fanSeats

include ori in
theorem firstRegular (S : Finset V) (ne : S.Nonempty)
    (deg : ∀ x ∈ S, b+c-1 ≤ (inc A S x).card ∧ b+c-1 ≤ (out A S x).card)
    (high : ∀ x ∈ S, m < (inc A univ x).card) (sz : m+2=c+2+b+1)
    (a : Fin 2 → Fin c) (w : Fin b → Fin 2) (u : Fin 0 → Fin (c+1))
    (ai : Function.Injective a) (hc : 3≤c)
    (onto : Function.Surjective w)
    (up : ∀ x ∈ S, (out A univ x).card ≤ b+c-1) :
    ∃ f : Tree (c+1) 2 0 b → V, Function.Injective f ∧
      ∀ x y, Edge (fun z => (a z).succ) u w x y → A (f x) (f y) := by
  by_cases pos : ∀ z,0<(a z).val
  · exact regularPlus A ori S ne deg high sz a w u ai pos onto
  push Not at pos
  obtain ⟨i,zero⟩ := pos
  obtain _|c := c
  · omega
  have hb : 2≤b := by simpa using Fintype.card_le_of_surjective w onto
  rw [show b+(c+1)-1=b+c by omega] at deg up
  obtain ⟨p,g,pi,gi,ps,path,att,loss⟩ := fanPath A ori S ne (fun x h => (deg x h).1)
    up a ai (by omega) hb i (by omega)
  let P := univ.image p
  have pc : P.card ≤ c+1 := card_image_le.trans (by simp)
  obtain ⟨l,seats⟩ := fanSeats A ori S P pc (fun x hx => (deg x hx).2) g gi loss w onto
  let o : Fin (c+1) := 0
  let K := univ.image g ∪ univ.image l
  have small : K.card ≤ 2+b := (card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp)))
  have big := outside A ori univ p o
  have := high _ (ps o)
  obtain ⟨v,hv,off⟩ := exists_mem_notMem_of_card_lt_card
    (show K.card < (inc A univ (p o) \ P).card by unfold P;omega)
  obtain ⟨incoming,miss⟩ := mem_sdiff.mp hv
  exact fromParts A p pi a w u path g l v gi att seats o rfl (mem_filter.mp incoming).2 miss
    (fun j h => off (mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,h⟩)))
    (fun j h => off (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,h⟩)))
#print axioms firstRegular
end BurrP1.Twin.Spine.Multi
