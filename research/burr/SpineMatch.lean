import SpineSelect
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {c t d m : ℕ}

/-- At least i active parents attach before spine position i (zero based). -/
def Front (a : Fin t → Fin c) :=
  ∀ i : Fin c, (univ.filter (fun z => i.val ≤ (a z).val)).card + i.val ≤ t

abbrev Branch (t d : ℕ) := Fin t ⊕ Fin d

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem early (a : Fin t → Fin c) (u : Fin d → Fin c) (front : Front a)
    (J : Finset (Branch t d)) (ne : J.Nonempty) :
    ∃ z ∈ J, J.card + (Sum.elim a u z).val ≤ t+d ∧
      ((∀ j : Fin d, Sum.inr j ∉ J) → J.card + (Sum.elim a u z).val ≤ t) := by
  obtain ⟨z,hz,low⟩ := J.exists_min_image (fun z => (Sum.elim a u z).val) ne
  let i := Sum.elim a u z
  let S := univ.filter fun w => i.val ≤ (a w).val
  let P := S.image (Sum.inl : Fin t → Branch t d)
  let Q := univ.image (Sum.inr : Fin d → Branch t d)
  have sz : P.card + i.val ≤ t := by
    have e : P.card ≤ S.card := card_image_le
    have z : S.card + i.val ≤ t := front i
    omega
  have de : Q.card ≤ d := card_image_le.trans (by simp)
  have left (w) (h : Sum.inl w ∈ J) : Sum.inl w ∈ P :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,low _ h⟩)
  refine ⟨z,hz,?_,?_⟩
  · have sub : J ⊆ P ∪ Q := by
      rintro (w|w) h
      · exact mem_union_left _ (left w h)
      exact mem_union_right _ (mem_image_of_mem _ (mem_univ w))
    change J.card + i.val ≤ _
    have := (card_le_card sub).trans (card_union_le _ _)
    omega
  intro absent
  have sub : J ⊆ P := by
    rintro (w|w) h
    · exact left w h
    exact (absent w h).elim
  change J.card+i.val ≤ _
  have := card_le_card sub
  omega

def Chosen (F : Finset V) (a : Fin t → Fin c) (u : Fin d → Fin c) :=
  ∃ p : Fin c → V, ∃ g : Branch t d → V,
    Function.Injective p ∧ Function.Injective g ∧
    (∀ i z, p i ≠ g z) ∧
    (∀ i j, i.val+1=j.val → A (p i) (p j)) ∧
    (∀ z, A (g z) (p (Sum.elim a u z))) ∧
    ∀ w, g (.inl w) ∈ F

theorem pickSlots (F : Finset V) (a : Fin t → Fin c) (u : Fin d → Fin c)
    (p : Fin c → V) (pi : Function.Injective p)
    (path : ∀ i j, i.val+1=j.val → A (p i) (p j))
    (L : Branch t d → Finset V)
    (sub : ∀ z, L z ⊆ inc A univ (p (Sum.elim a u z)) \ univ.image p)
    (active : ∀ z, L (.inl z) ⊆ F)
    (hall : ∀ J : Finset (Branch t d), J.Nonempty → ∃ z ∈ J, J.card ≤ (L z).card) :
    Chosen A F a u := by
  have all (J : Finset (Branch t d)) : J.card ≤ (J.biUnion L).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz,sz⟩ := hall J ne
      exact sz.trans (card_le_card (fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp all
  refine ⟨p,g,pi,gi,?_,path,fun z => (mem_filter.mp (mem_sdiff.mp (sub z (gl z))).1).2,
    fun w => active w (gl _)⟩
  intro i z e
  exact (mem_sdiff.mp (sub z (gl z))).2 (mem_image.mpr ⟨i,mem_univ _,e⟩)

omit [Fintype V] in
include ori in
theorem outside (F : Finset V) (p : Fin c → V) (i : Fin c) :
    (inc A F (p i)).card + 1 ≤ (inc A F (p i) \ univ.image p).card+c := by
  let I := inc A F (p i)
  let P := univ.image p
  have sub : I ∩ P ⊆ P.erase (p i) := by
    intro v hv
    obtain ⟨x,y⟩ := mem_inter.mp hv
    have h := (mem_filter.mp x).2
    exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ h h,y⟩
  have e : p i ∈ P := mem_image_of_mem _ (mem_univ _)
  have z : P.card ≤ c := card_image_le.trans (by simp)
  have := card_erase_add_one e
  have := card_le_card sub
  have := card_sdiff_add_card_inter I P
  change I.card + 1 ≤ (I \ P).card+c
  omega

set_option maxHeartbeats 1000000 in
include ori in
theorem matchRoute (F Z : Finset V) (a : Fin t → Fin c) (u : Fin d → Fin c)
    (front : Front a) (room : c+t+d ≤ m+2) (high : ∀ x ∈ Z \ F, m < (inc A univ x).card)
    (route : Route A Z F c t d) : Chosen A F a u := by
  rcases route with ⟨p,pi,b,path⟩|⟨p,pi,b,path⟩
  · let L := fun z : Branch t d => inc A (Sum.elim (fun _ => F) (fun _ => univ) z)
        (p (Sum.elim a u z)) \ univ.image p
    refine pickSlots A F a u p pi path L (fun _ => sdiff_subset_sdiff
      (filter_subset_filter _ (subset_univ _)) Subset.rfl)
      (fun _ => sdiff_subset.trans (filter_subset _ _)) ?_
    intro J ne
    by_cases direct : ∃ j : Fin d, Sum.inr j ∈ J
    · obtain ⟨j,hj⟩ := direct
      refine ⟨.inr j,hj,?_⟩
      have s := high _ (b (u j)).1
      have := outside A ori univ p (u j)
      have all : J.card ≤ t+d := by simpa [Branch] using card_le_univ J
      change J.card ≤ (inc A univ (p (u j)) \ univ.image p).card
      omega
    push Not at direct
    obtain ⟨z,hz,_,w⟩ := early a u front J ne
    rcases z with v|j
    · refine ⟨.inl v,hz,?_⟩
      have upper : J.card+(a v).val ≤ t := w direct
      have lower : t ≤ (inc A F (p (a v))).card+(a v).val := (b _).2
      have sub : inc A F (p (a v)) ⊆ L (.inl v) := by
        intro y hy
        refine mem_sdiff.mpr ⟨hy,?_⟩
        intro e
        obtain ⟨i,_,rfl⟩ := mem_image.mp e
        exact (mem_sdiff.mp (b i).1).2 (mem_filter.mp hy).1
      exact le_trans (by omega) (card_le_card sub)
    exact (direct j hz).elim
  let L := fun z => inc A F (p (Sum.elim a u z)) \ univ.image p
  refine pickSlots A F a u p pi path L (fun _ => sdiff_subset_sdiff
    (filter_subset_filter _ (subset_univ _)) Subset.rfl)
    (fun _ => sdiff_subset.trans (filter_subset _ _)) ?_
  intro J ne
  obtain ⟨z,hz,upper,_⟩ := early a u front J ne
  refine ⟨z,hz,?_⟩
  let i := Sum.elim a u z
  have lower : t+d+c-1 ≤ (inc A F (p i)).card+i.val := (b i).2
  have := outside A ori F p i
  change J.card+i.val ≤ _ at upper
  change J.card ≤ (inc A F (p i) \ univ.image p).card
  omega
#print axioms early
#print axioms pickSlots
#print axioms outside
#print axioms matchRoute
end BurrP1.Twin.Spine
