import DriftBound
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

-- Across the jump, count only the vertices of the upper segment when
-- the cutoff is high. At a low cutoff the old prefix estimate survives.
set_option maxHeartbeats 2100000 in
theorem gap (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (f : V → ℕ) (safe : Wide.Reserve A m s f)
    (B W : Finset V) (bs : B.card ≤ j+1+1) (ws : W.card ≤ a)
    (cap : ∀ q, q < j+1+R → (B ∩ pool f q).card+q ≤ j+1+R)
    (lo : ∀ x ∈ B, 0 < f x ∧ f x < j+1+R)
    (hi : ∀ x ∈ W, 0 < f x ∧ f x < c+R+n)
    (wi : Set.InjOn f W)
    (len : c=j+1+a) (budget : c+d ≤ m+2)
    (support : R+1 ≤ 2*l) (dist : R+n ≤ j+2*l+2)
    (x : V) (hx : x ∈ B ∪ W) : d ≤ (inc A univ x \ (B ∪ W)).card+l := by
  have pos : 0 < f x ∧ f x < c+R+n := by
    rcases mem_union.mp hx with e|e
    · have := lo _ e;omega
    exact hi _ e
  obtain ⟨q,_,lt,cnt⟩ := safe x pos.1
  let T := B ∪ W
  let C := T ∩ pool f q
  let I := inc A (pool f q) x
  have cx : x ∈ C := mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,.inr lt⟩⟩
  have sub : I ∩ T ⊆ C.erase x := by
    intro y h
    obtain ⟨a,b⟩ := mem_inter.mp h
    obtain ⟨k,e⟩ := mem_filter.mp a
    exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e e,mem_inter.mpr ⟨b,k⟩⟩
  have u := card_le_card sub
  have v := card_erase_add_one cx
  have rem := card_sdiff_add_card_inter I T
  have cmp := card_le_card (show I \ T ⊆ inc A univ x \ T from
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  change 2*m+1 ≤ 2*I.card+q at cnt
  change d ≤ (inc A univ x \ T).card+l
  by_cases low : q < j+1+R
  · have wide : C ⊆ (B ∩ pool f q) ∪ W := by
      intro y h
      obtain ⟨b,g⟩ := mem_inter.mp h
      exact (mem_union.mp b).elim (fun e => mem_union_left _ (mem_inter.mpr ⟨e,g⟩)) (mem_union_right _)
    have := (card_le_card wide).trans (card_union_le _ _)
    have := cap q low
    have := card_le_card (show B ∩ pool f q ⊆ B from inter_subset_left)
    omega
  have small : C ⊆ W := by
    intro y h
    obtain ⟨b,g⟩ := mem_inter.mp h
    refine (mem_union.mp b).resolve_left ?_
    intro e
    have := lo _ e
    have := (mem_filter.mp g).2
    omega
  have ranks : C.image f ⊆ Ioo q (c+R+n) := by
    intro y h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    have z' := hi _ (small hz)
    have := (mem_filter.mp (mem_inter.mp hz).2).2
    exact mem_Ioo.mpr (by omega)
  have ci : Set.InjOn f C := fun _ b _ e => wi (small b) (small e)
  have := card_le_card small
  have b := card_le_card ranks
  rw [card_image_of_injOn ci,Nat.card_Ioo] at b
  omega
#print axioms gap

end BurrP1.Twin.Spine.Drift
