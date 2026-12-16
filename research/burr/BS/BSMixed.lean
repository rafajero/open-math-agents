import BRSharp
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 2200000
/- Each parent has b outgoing options outside the spine. The asymmetric
edge relation saves the cost of excluding the other parent by Hall. -/
include ori in
theorem buildMixed (p : Fin c → V) (pi : Function.Injective p)
    (path : ∀ i j,i.val+1=j.val → A (p i) (p j))
    (big : ∀ i, c+b+2 ≤ (inc A univ (p i)).card)
    (a : Fin 2 → Fin c) (w : Fin b → Fin 2) (onto : Function.Surjective w)
    (g : Fin 2 → V) (gi : Function.Injective g)
    (att : ∀ z, A (g z) (p (a z)) ∧ g z ∉ univ.image p)
    (large : ∀ z,b ≤ (out A univ (g z) \ univ.image p).card) :
    Placed A a w := by
  let P := univ.image p
  let R := fun x y => A x y ∧ y ∉ P
  have ro : ∀ x y,R x y → ¬R y x := fun x y a h => ori _ _ a.1 h.1
  let G := univ.image g
  have many (x) (hx : x ∈ G) : b ≤ (out R univ x).card := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    apply (large z).trans
    apply card_le_card
    intro y hy
    obtain ⟨mem,off⟩ := mem_sdiff.mp hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mem).2,off⟩
  have hb : 2≤b := by simpa using Fintype.card_le_of_surjective w onto
  have exp : Expand (Thirteen.flip R) (b+0+0-1) 2 G :=
    seed R ro G (fun x hx => by have := many _ hx;omega)
  have sz : G.card ≤ 0+2+0 := card_image_le.trans (by simp)
  have inG (z) : g z ∈ G := mem_image_of_mem _ (mem_univ _)
  obtain ⟨l,li,ok⟩ := privateLeaves R (d:=0) (c:=0) exp sz g gi inG inG w onto
  have seats : Seats A P g w l := ⟨li,fun i =>
    ⟨fun h => (ok i).1 ((mem_union.mp h).resolve_left (ok i).2.2),(ok i).2.1⟩⟩
  have hc := (a 0).isLt
  let o : Fin c := ⟨0,by omega⟩
  let K := univ.image g ∪ univ.image l
  have small : K.card ≤ 2+b := (card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp)))
  have := outside A ori univ p o
  have := big o
  obtain ⟨v,hv,off⟩ := exists_mem_notMem_of_card_lt_card
    (show K.card < (inc A univ (p o) \ P).card by unfold P;omega)
  obtain ⟨incoming,miss⟩ := mem_sdiff.mp hv
  exact fromParts A p pi a w Fin.elim0 path g l v gi att seats o rfl (mem_filter.mp incoming).2 miss
    (fun j h => off (mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,h⟩)))
    (fun j h => off (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,h⟩)))
#print axioms buildMixed

/- A usable internal parent at position 7 leaves all earlier demands
to F. Positions 1 through 5 have two options and position 6 needs one. -/
include ori in
theorem mixedPair (p : Fin c → V) (pi : Function.Injective p)
    (path : ∀ i j,i.val+1=j.val → A (p i) (p j))
    (big : ∀ i, c+b+2 ≤ (inc A univ (p i)).card)
    (a : Fin 2 → Fin c) (ai : Function.Injective a) (pos : ∀ j, (a j).val < 7)
    (w : Fin b → Fin 2) (onto : Function.Surjective w)
    (F : Finset V) (exp : Expand (Thirteen.flip A) (b+c-1) 2 F)
    (off : ∀ i,p i ∉ F)
    (rich : ∀ i, i.val < 6 → 1 ≤ (inc A F (p i)).card ∧
      (i.val < 5 → 2 ≤ (inc A F (p i)).card))
    (z : V) (zf : z ∉ F) (zoff : z ∉ univ.image p)
    (hit : ∀ i, i.val=6 → A z (p i))
    (spare : b ≤ (out A univ z \ univ.image p).card) :
    Placed A a w := by
  let L (j : Fin 2) := if (a j).val=6 then {z} else inc A F (p (a j))
  have hall (J : Finset (Fin 2)) : J.card ≤ (J.biUnion L).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨i,hi,low⟩ := J.exists_min_image (fun z => (a z).val) ne
      have sz : J.card ≤ 2 := by simpa using card_le_univ J
      have sub : L i ⊆ J.biUnion L := fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩
      by_cases live : (a i).val<6
      · have le : L i = inc A F (p (a i)) := if_neg (by omega)
        rw [le] at sub
        obtain ⟨one,two⟩ := rich _ live
        by_cases later : ∃ j∈J,(a j).val=6
        · obtain ⟨j,hj,je⟩ := later
          have add : insert z (inc A F (p (a i))) ⊆ J.biUnion L :=
            insert_subset (mem_biUnion.mpr ⟨j,hj,by simp [L,je]⟩) sub
          have zno : z ∉ inc A F (p (a i)) := fun h => zf (mem_filter.mp h).1
          have := card_le_card add
          rw [card_insert_of_notMem zno] at this
          omega
        by_cases first : (a i).val < 5
        · exact sz.trans ((two first).trans (card_le_card sub))
        have sm : J ⊆ {i} := by
          intro j hj
          have := low j hj
          have nj : (a j).val ≠ 6 := fun e => later ⟨_,hj,e⟩
          have := pos j
          exact mem_singleton.mpr (ai (Fin.ext (by omega)))
        exact (card_le_card sm).trans (by rw [card_singleton];exact one.trans (card_le_card sub))
      have sm : J ⊆ {i} := by
        intro j hj
        have := low j hj
        have := pos j
        exact mem_singleton.mpr (ai (Fin.ext (by omega)))
      have eq : (a i).val=6 := by have := pos i;omega
      exact (card_le_card sm).trans (le_trans (by simp [L,eq]) (card_le_card sub))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,good⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have ok (j) : A (g j) (p (a j)) ∧ g j ∉ univ.image p ∧ b ≤ (out A univ (g j) \ univ.image p).card := by
    have h := good j
    dsimp [L] at h
    split_ifs at h with v
    · rw [mem_singleton.mp h]
      exact ⟨hit _ v,zoff,spare⟩
    obtain ⟨inside,e⟩ := mem_filter.mp h
    refine ⟨e,?_,?_⟩
    · intro got
      obtain ⟨i,_,eq⟩ := mem_image.mp got
      exact off i (eq.symm ▸ inside)
    obtain ⟨u,hu,d⟩ := exp {g j} (singleton_subset_iff.mpr inside)
      (singleton_nonempty _) (by simp)
    rw [mem_singleton.mp hu] at d
    have ub : (univ.image p).card ≤ c := card_image_le.trans (by simp)
    have full : b+c-1 < (out A univ (g j)).card := d.trans_le (card_le_card sdiff_subset)
    have := card_sdiff_add_card_inter (out A univ (g j)) (univ.image p)
    have := card_le_card (inter_subset_right (s₁:=out A univ (g j)) (s₂:=univ.image p))
    omega
  exact buildMixed A ori p pi path big a w onto g gi
    (fun z => ⟨(ok z).1,(ok z).2.1⟩) (fun z => (ok z).2.2)
#print axioms mixedPair
end BurrP1.Twin.Spine.Multi.Seven
