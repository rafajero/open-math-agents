import BRPick
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 1800000
include ori in
theorem globalSeats (S P : Finset V) (size : P.card ≤ c+1)
    (deg : ∀ x ∈ S, b+c ≤ (out A univ x).card)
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
    have sub : out A univ (g z) ⊆ P.erase v ∪ out R univ (g z) := by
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
#print axioms globalSeats


/-- Both parents can be placed without requiring internal outdegree.
Their free successors are counted in the whole host. -/
theorem freePair (S : Finset V) (ne : S.Nonempty)
    (hc : 2≤c) (deg : ∀ x ∈ S, max (c+1) (b+2) ≤ (inc A S x).card)
    (up : ∀ x ∈ S, (out A univ x).card = b+c-1)
    (high : ∀ x ∈ S, c+2+b ≤ (inc A univ x).card)
    (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (ai : Function.Injective a) (onto : Function.Surjective w)
    (ori' : ∀ x y,A x y → ¬ A y x) : Placed A a w := by
  obtain _|c := c
  · omega
  rw [show b+(c+1)-1=b+c by omega] at up
  obtain ⟨p,pi,ps,path,ok⟩ := anchorPath A ori' S ne (by omega) deg (fun x hx => (up x hx).le)
  obtain ⟨g,gi,att,loss⟩ := matchPair A S p ok a ai
  let P := univ.image p
  have pc : P.card ≤ c+1 := card_image_le.trans (by simp)
  obtain ⟨l,seats⟩ := globalSeats A ori' S P pc (fun x hx => (up x hx).ge) g gi loss w onto
  let o : Fin (c+1) := 0
  let K := univ.image g ∪ univ.image l
  have small : K.card ≤ 2+b := (card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp)))
  have big := outside A ori' univ p o
  have := high _ (ps o)
  obtain ⟨v,hv,off⟩ := exists_mem_notMem_of_card_lt_card
    (show K.card < (inc A univ (p o) \ P).card by unfold P;omega)
  obtain ⟨incoming,miss⟩ := mem_sdiff.mp hv
  exact fromParts A p pi a w Fin.elim0 path g l v gi att seats o rfl (mem_filter.mp incoming).2 miss
    (fun j h => off (mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,h⟩)))
    (fun j h => off (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,h⟩)))
#print axioms freePair
end BurrP1.Twin.Spine.Multi.Seven
