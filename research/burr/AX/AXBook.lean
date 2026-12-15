import AWFull
import BurrMixedReserve
namespace BurrP1.Twin.Spine.Side
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000
/- A common set of t vertices can be booked for the tip. Artificially
    adding them to every other list is harmless since all are taken. -/
omit [Fintype V] in
theorem book {I : Type} [Fintype I] [DecidableEq I] (F : I → Finset V)
    (T : Finset I) (B : Finset V) (size : B.card=T.card)
    (tip : ∀ i∈T,F i=B) (away : ∀ i∉T,Disjoint (F i) B)
    (slots : ∀ i∉T,Fintype.card I ≤ (F i).card+T.card+1)
    (top : ∃ i, i∉T ∧ Fintype.card I ≤ (F i).card+T.card) :
    ∃ l : I → V, Function.Injective l ∧ ∀ i, l i∈F i := by
  let C (i : I) := F i ∪ B
  have free (i) (h : i∉T) : (C i).card=(F i).card+T.card := by
    unfold C;rw [card_union_of_disjoint (away i h),size]
  have same (i) (h : i∈T) : C i=B := by simp [C,tip i h]
  have path (i) (h : i∉T) : Fintype.card I-1≤(C i).card := by
    rw [free i h];have := slots i h;omega
  obtain ⟨x,hx,s⟩ := top
  have total : Fintype.card I ≤ (univ.biUnion C).card :=
    le_trans (by rwa [free x hx] : Fintype.card I≤(C x).card)
      (card_le_card (subset_biUnion_of_mem C (mem_univ x)))
  obtain ⟨l,li,mem⟩ := (BurrMixedReserve.tipIff C T B same path).mpr ⟨size.ge,total⟩
  have cover : T.image l=B := eq_of_subset_of_card_le (by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rw [← same i hi];exact mem i) (by rw [card_image_of_injective _ li,size])
  refine ⟨l,li,fun i => ?_⟩
  by_cases h : i∈T
  · rw [tip i h,←cover]
    exact mem_image_of_mem l h
  refine (mem_union.mp (mem i)).resolve_right ?_
  intro e
  rw [←cover] at e
  obtain ⟨j,hj,z⟩ := mem_image.mp e
  exact h (li z ▸ hj)
#print axioms book
end BurrP1.Twin.Spine.Side
