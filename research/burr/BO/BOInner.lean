import BNUnified
import AllLoads
namespace BurrP1.Twin.Spine.Multi
open Thirteen SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c t d b m : ℕ}

include ori in
omit [Fintype V] [DecidableRel A] in
theorem restrictedChi (F : Finset V) {n : ℕ} (hn : 0 < n) (bad : ¬ Density.colours A F n) :
    ((n+1 : ℕ) : ℕ∞) ≤ (fromRel (fun x y : ↥F => A x.val y.val)).chromaticNumber := by
  by_contra! low
  rw [ENat.natCast_add, Nat.cast_one, ENat.lt_add_one_iff (by simp)] at low
  obtain ⟨g⟩ := chromaticNumber_le_iff_colorable.mp low
  refine bad ⟨fun v => if h : v ∈ F then g ⟨v,h⟩ else ⟨0,hn⟩,?_⟩
  intro x hx y hy a
  simp only [dif_pos hx,dif_pos hy]
  apply g.valid
  rw [fromRel_adj]
  exact ⟨by intro e;have : x=y := congrArg Subtype.val e;subst y;exact ori _ _ a a,.inl a⟩

include ori in
omit [Fintype V] in
theorem inner (F : Finset V) (a : Fin t → Fin c) (u : Fin d → Fin c)
    (hc : 0<c) (ht : 0<t) (bad : ¬ Density.colours A F (2*(c+t+d)-3)) :
    Chosen A F a u := by
  let R := fun x y : ↥F => A x.val y.val
  have chi := restrictedChi A ori F (by omega) bad
  rw [show 2*(c+t+d)-3+1=2*(c+t+d-2)+2 by omega] at chi
  obtain ⟨p,pi,path,slots⟩ := stocked R (fun x y => ori x.val y.val) hc (by omega) chi
  let idx := Sum.elim a u
  let L := fun z : Branch t d => inc R univ (p (idx z).rev) \ univ.image p
  have hall (J : Finset (Branch t d)) : J.card ≤ (J.biUnion L).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz⟩ := ne
      have ct : J.card ≤ t+d := by simpa [Branch] using card_le_univ J
      have sz : J.card ≤ (L z).card := by
        unfold L
        have := slots (idx z).rev
        omega
      exact sz.trans (card_le_card (fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  refine ⟨fun i => (p i.rev).val, fun z => (g z).val, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j eq;exact Fin.rev_injective (pi (Subtype.ext eq))
  · intro z w eq;exact gi (Subtype.ext eq)
  · intro i z eq;exact (mem_sdiff.mp (gl z)).2 (mem_image.mpr ⟨_,mem_univ i.rev,Subtype.ext eq⟩)
  · intro i j eq; exact path j.rev i.rev (by simp only [Fin.val_rev];omega)
  · intro z;exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
  · intro z;exact (g (.inl z)).property
#print axioms restrictedChi
#print axioms inner
end BurrP1.Twin.Spine.Multi
