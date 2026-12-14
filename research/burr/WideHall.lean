import WideFork
namespace BurrP1.Twin.Spine.Wide
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x) {m s c d h r : ℕ}

omit [DecidableRel A] in
theorem capPool (f : V → ℕ) (p : Fin c → V) (w : V)
    (pi : Function.Injective (f ∘ p))
    (bound : ∀ i, 0 < f (p i) ∧ f (p i) ≤ c+r-1)
    (t : ℕ) (ht : t < c+r) :
    ((insert w (univ.image p)) ∩ pool f t).card + t ≤ c+r := by
  let S := univ.filter fun i => t < f (p i)
  have sub : (insert w (univ.image p)) ∩ pool f t ⊆ insert w (S.image p) := by
    intro z hz
    obtain ⟨a,b⟩ := mem_inter.mp hz
    rcases mem_insert.mp a with eq|u
    · exact mem_insert.mpr (.inl eq)
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    exact mem_insert_of_mem (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ i,
      (mem_filter.mp b).2.resolve_left (bound i).1.ne'⟩ : i ∈ S))
  have ranks : S.image (f ∘ p) ⊆ Ioo t (c+r) := by
    intro z hz
    obtain ⟨i,k,rfl⟩ := mem_image.mp hz
    exact mem_Ioo.mpr ⟨(mem_filter.mp k).2,by simp only [Function.comp_apply];have := bound i;omega⟩
  have a := card_le_card ranks
  rw [card_image_of_injective _ pi,Nat.card_Ioo] at a
  have := (card_le_card sub).trans (card_insert_le _ _)
  have : (S.image p).card ≤ S.card := card_image_le
  omega

set_option maxHeartbeats 1000000 in
theorem load (f : V → ℕ) (safe : Reserve A m s f) (B S U : Finset V)
    (bs : B.card ≤ c+1) (sub : S ⊆ B)
    (hi : ∀ x ∈ B, 0 < f x ∧ f x < c+r)
    (cap : ∀ t, t < c+r → (B ∩ pool f t).card + t ≤ c+r)
    (free : ∀ x ∈ S, inc A univ x \ B ⊆ U) (x : V) (hx : x ∈ S) :
    2*m + S.card ≤ 2*U.card + 2*c + r + (inc A S x).card := by
  obtain ⟨a,b⟩ := hi x (sub hx)
  obtain ⟨t,_,l,cnt⟩ := safe x a
  let I := inc A (pool f t) x
  have split := card_sdiff_add_card_inter I B
  have u := card_le_card (show I \ B ⊆ U from
    (sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl).trans (free _ hx))
  have cost := cap t (by omega)
  have small := card_le_card (show I ∩ B ⊆ B ∩ pool f t from fun y e =>
    mem_inter.mpr ⟨(mem_inter.mp e).2,(mem_filter.mp (mem_inter.mp e).1).1⟩)
  have thin : I ∩ B ⊆ (B \ S) ∪ inc A S x := by
    intro y e
    obtain ⟨p,q⟩ := mem_inter.mp e
    by_cases g : y ∈ S
    · exact mem_union_right _ (mem_filter.mpr ⟨g,(mem_filter.mp p).2⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨q,g⟩)
  have upper := (card_le_card thin).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card sub
  change 2*m+1 ≤ 2*I.card+t at cnt
  omega

set_option maxHeartbeats 1200000 in
include ori in
theorem room (f : V → ℕ) (safe : Reserve A m s f) (B S U : Finset V)
    (bs : B.card ≤ c+1) (sub : S ⊆ B) (ne : S.Nonempty)
    (hi : ∀ x ∈ B, 0 < f x ∧ f x < c+r)
    (cap : ∀ t, t < c+r → (B ∩ pool f t).card + t ≤ c+r)
    (free : ∀ x ∈ S, inc A univ x \ B ⊆ U) :
    4*m + S.card + 1 ≤ 4*U.card + 4*c + 2*r := by
  have budget := internalBudget A ori S
  have some : ∃ x ∈ S, 2*(inc A S x).card+1 ≤ S.card := by
    by_contra! no
    have h := sum_lt_sum_of_nonempty ne no
    rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one] at h
    omega
  obtain ⟨x,hx,l⟩ := some
  have := load A f safe B S U bs sub hi cap free x hx
  omega

abbrev Base (c : ℕ) := Fin c ⊕ Unit

set_option maxHeartbeats 1200000 in
include ori in
theorem fill (f : V → ℕ) (safe : Reserve A m s f) (p : Fin c → V) (w : V)
    (pi : Function.Injective (f ∘ p)) (sep : ∀ i, p i ≠ w)
    (bound : ∀ i, 0 < f (p i) ∧ f (p i) ≤ c+r-1) (fw : 0 < f w) (rw1 : f w < c+r)
    (u : Fin d → Base c) (size : c+d+h ≤ m+2)
    (spread : 2*r+4 ≤ (univ.image u).card+4*h) :
    ∃ l : Fin d → V, Function.Injective l ∧
      ∀ z, l z ∈ inc A univ (Sum.elim p (fun _ : Unit => w) (u z)) \ insert w (univ.image p) := by
  let g : Base c → V := Sum.elim p (fun _ => w)
  have gi : Function.Injective g :=
    Thirteen.joinInj (Function.Injective.of_comp pi) (fun _ _ _ => Subsingleton.elim _ _) (fun i _ => sep i)
  let B := insert w (univ.image p)
  have bs : B.card ≤ c+1 := (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (by simp : (univ : Finset (Fin c)).card ≤ c)) _)
  have hi (x) (a : x ∈ B) : 0 < f x ∧ f x < c+r := by
    rcases mem_insert.mp a with e|e
    · subst x;exact ⟨fw,rw1⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    have := bound i;omega
  let L := fun z => inc A univ (g (u z)) \ B
  apply (all_card_le_biUnion_card_iff_existsInjective' L).mp
  intro J
  by_cases n : J.Nonempty
  · let S := (J.image u).image g
    have sub : S ⊆ B := by
      intro x a
      obtain ⟨i,_,rfl⟩ := mem_image.mp a
      rcases i with i|i
      · exact mem_insert_of_mem (mem_image_of_mem p (mem_univ i))
      exact mem_insert_self _ _
    have free (x) (a : x ∈ S) : inc A univ x \ B ⊆ J.biUnion L := by
      obtain ⟨i,b,rfl⟩ := mem_image.mp a
      obtain ⟨z,hz,rfl⟩ := mem_image.mp b
      exact fun _ e => mem_biUnion.mpr ⟨z,hz,e⟩
    have cnt := room A ori f safe B S (J.biUnion L) bs sub ((n.image u).image g) hi
      (capPool f p w pi bound) free
    have eq : S.card=(J.image u).card := card_image_of_injective _ gi
    have cov : univ.image u ⊆ J.image u ∪ (univ \ J).image u := by
      intro i a
      obtain ⟨z,b,rfl⟩ := mem_image.mp a
      by_cases x : z ∈ J
      · exact mem_union_left _ (mem_image_of_mem _ x)
      exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨b,x⟩))
    have := (card_le_card cov).trans (card_union_le _ _)
    have : ((univ \ J).image u).card ≤ (univ \ J).card := card_image_le
    have := card_sdiff_add_card_eq_card (subset_univ J)
    rw [card_univ,Fintype.card_fin] at this
    omega
  simp [not_nonempty_iff_eq_empty.mp n]
#print axioms capPool
#print axioms load
#print axioms room
#print axioms fill
end BurrP1.Twin.Spine.Wide
