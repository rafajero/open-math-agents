import BCCharge
namespace BurrP1.Twin.Spine.Packing
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook Cross
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}


omit [Fintype V] in
/-- Transfer later entries to the original extended path. Restrict
starts to [c,c+L) to preserve the requests after the jump. -/
theorem starts (idx : Fin c → Fin n) (inj : Function.Injective idx)
    (P : Fin n → V) (i : Fin c) (x : Fin n) (xe : x.val=i.val+s)
    (eq : p i=P x) (v : ℕ) (lv : L≤v)
    (after : ∀ j : Fin c, i.val<j.val → x.val<(idx j).val ∧
      (idx j).val<c+v ∧ p j=P (idx j))
    (many : (c-1-(i.val+s))+a ≤
      (univ.filter fun j : Fin c => i.val<j.val ∧ A (p j) (p i)).card) :
    ∃ Y : Finset (Fin n), (∀ y∈Y, c≤y.val ∧ y.val<c+L ∧ A (P y) (P x)) ∧
      a≤Y.card+(v-L) := by
  let T := univ.filter fun j : Fin c => i.val<j.val ∧ A (p j) (p i)
  let Y := univ.filter fun y : Fin n => c≤y.val ∧ y.val<c+L ∧ A (P y) (P x)
  let F := univ.filter fun y : Fin n => x.val<y.val ∧ y.val<c
  let H := univ.filter fun y : Fin n => c+L≤y.val ∧ y.val<c+v
  have fsz := Ascent.width F (x.val+1) c (fun _ h => (mem_filter.mp h).2)
  have hsz := Ascent.width H (c+L) (c+v) (fun _ h => (mem_filter.mp h).2)
  have sub : T.image idx ⊆ F ∪ Y ∪ H := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨_,ij,arc⟩ := mem_filter.mp hj
    obtain ⟨lo,hi,ej⟩ := after j ij
    by_cases h : (idx j).val<c
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,lo,h⟩))
    by_cases k : (idx j).val<c+L
    · rw [ej,eq] at arc
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega,k,arc⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega,hi⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ inj] at bound
  have := card_union_le F Y
  change (c-1-(i.val+s))+a≤T.card at many
  exact ⟨Y,fun _ h => (mem_filter.mp h).2,by omega⟩
#print axioms starts

def Window (r i : Fin c) (u : Fin d → Wide.Base c) (s t h W : ℕ) :=
  let x := i.val+s
  let M := max r.val i.val
  let g := c-(M+h+1+t)
  r.val≤x ∧ x+1<c ∧
    (s<W ∨ ∃ L : ℕ, L≤s ∧ r.val+L≤x+1 ∧
      Enough (c-1-x) g t (W-(s-L)) ∧
      ∀ z j,u z=Sum.inl j → j.val+1<c → x<j.val → r.val+c+L≤j.val+x+4)

theorem Enough.mono {N g t W Y : ℕ} (ok : Enough N g t W) (le : W≤Y) :
    Enough N g t Y := by
  obtain ⟨pos,h⟩ := ok
  refine ⟨pos.trans_le le,?_⟩
  rcases h with short|⟨m,mpos,bill,left,room⟩
  · exact .inl short
  exact .inr ⟨m,mpos,bill,left,by omega⟩
#print axioms Enough.mono

end BurrP1.Twin.Spine.Packing
