import BDBalance
namespace BurrP1.Twin.Spine.DualRank
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}

/-- Each requested path site is at the pivot or above it. -/
def Upper (r : Fin c) (u : Fin d → Wide.Base c) :=
  ∀ z i, u z=Sum.inl i → r.val≤ i.val

theorem shortage (ori : ∀ x y,A x y → ¬ A y x) (up : Upper r u)
    (full : Unified.Full A m f) (bd : c+d=m+2)
    (hr : 4≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (tt : (tips u).card=t) (few : t<d) (no : ¬Trio.FitsHere A r u)
    (b : Frame A f r p w) 
    (bal : f w<r.val ∨ ∀ j : Fin c, j.val<r.val → f (p j)≤f w) :
    (inc A univ w \ insert w (univ.image p)).card < t ∧ f w<r.val ∧ c ≤ (univ.filter (fun j => A (p j) w)).card + ((r.val-1)/2-(d-t)) := by
  have bad : (inc A univ w \ insert w (univ.image p)).card < t := by
    by_contra! enough
    apply no
    apply Cross.complete (Function.Injective.of_comp b.base.inj) b.sep b.path b.br src
    · intro z j e
      exact (ArmFree.upper ori full bd b (by omega) j (up z j e)).trans (Nat.le_add_right _ _)
    omega
  obtain ⟨q,D,S,cut,pos,earlier,credit,_,hit,_,limit⟩ :=
    Side.count (n:=d-t) ori full bd b (by omega) (by omega)
  have low : f w<r.val := by
    rcases bal with e|e
    · exact e
    have ep : D=∅ := eq_empty_of_forall_notMem fun j h =>
      (earlier j h).2.1.not_ge (e j (earlier j h).1)
    rw [ep,card_empty] at credit
    omega
  refine ⟨bad,low,?_⟩
  have le : S ⊆ univ.filter (fun j => A (p j) w) :=
    fun j h => mem_filter.mpr ⟨mem_univ _,(hit j h).2⟩
  have := card_le_card le
  omega

#print axioms shortage

/-- The stronger bill improves the former loss by one for odd pivots. -/
theorem stock (ori : ∀ x y,A x y → ¬ A y x)
    (bd : c+d=m+2) (b : Frame A f r p w) (low : f w<r.val)
    (bill : ∀ x, 0<f x → ∃ q, q<f x ∧ 2*m+2≤2*(inc A (pool f q) x).card+q) :
    c+d ≤ (univ.filter (fun j => A (p j) w)).card+r.val/2+
      (inc A univ w \ insert w (univ.image p)).card := by
  obtain ⟨q,cut,credit⟩ := bill _ b.wp
  let I := inc A (pool f q) w
  let B := insert w (univ.image p)
  let S := univ.filter fun j => A (p j) w
  have sub : I ∩ B ⊆ S.image p := by
    intro v hv
    obtain ⟨u,k⟩ := mem_inter.mp hv
    rcases mem_insert.mp k with e|e
    · subst v;have g := (mem_filter.mp u).2;exact False.elim (ori _ _ g g)
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp u).2⟩)
  have bound := (card_le_card sub).trans card_image_le
  have ext : (I \ B).card≤(inc A univ w \ B).card :=
    card_le_card (sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  have := card_sdiff_add_card_inter I B
  change 2*m+2≤2*I.card+q at credit
  change c+d≤S.card+r.val/2+(inc A univ w \ B).card
  omega
#print axioms stock
end BurrP1.Twin.Spine.DualRank
