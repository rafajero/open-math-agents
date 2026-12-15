import BKPath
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
theorem strongGap {K h : ℕ} (P : Fin n → V) (x : Fin n) (sm : x.val+1<c)
    (early : (univ.filter fun y : Fin n => x.val<y.val ∧ y.val≤c+2*(t+h)+3 ∧ A (P y) (P x)).card≤h)
    (avoid : ∀ z : Fin n, c+s≤z.val+K → z.val<c+s → c≤z.val → ¬ A (P z) (P x))
    (many : (c-1-x.val)+a≤(univ.filter fun z : Fin n =>
         x.val+1≤z.val ∧ z.val<c+s ∧ A (P z) (P x)).card)
    (ha : h<a) :
    a+(c-1-x.val)+2*(t+h)+3+K≤s+(h-1) := by
  let E := univ.filter fun y : Fin n => x.val<y.val ∧ y.val≤c+2*(t+h)+3 ∧ A (P y) (P x)
  let F := univ.filter fun z : Fin n => c+2*(t+h)+3<z.val ∧ z.val+K<c+s
  let T := univ.filter fun z : Fin n => x.val+1≤z.val ∧ z.val<c+s ∧ A (P z) (P x)
  have sub : T⊆E ∪ F := by
    intro z hz
    obtain ⟨_,xz,ze,az⟩ := mem_filter.mp hz
    by_cases le : z.val≤c+2*(t+h)+3
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by omega,le,az⟩)
    have : z.val+K<c+s := lt_of_not_ge fun u => avoid z u ze (by omega) az
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega,this⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := Ascent.width F (c+2*(t+h)+4) (c+s-K) (fun _ h => by have := (mem_filter.mp h).2;omega)
  change E.card≤h at early
  change (c-1-x.val)+a≤T.card at many
  omega
#print axioms strongGap
omit [Fintype V] in
theorem strongStarts {L h : ℕ} (P : Fin n → V) (x : Fin n) (ls : L≤s)
    (early : (univ.filter fun y : Fin n => x.val<y.val ∧ y.val≤c+2*(t+h)+3 ∧ A (P y) (P x)).card≤h)
    (many : (c-1-x.val)+a≤(univ.filter fun z : Fin n =>
         x.val+1≤z.val ∧ z.val<c+s ∧ A (P z) (P x)).card)
    :
    ∃ Y : Finset (Fin n), (∀ y∈Y, c≤y.val ∧ y.val<c+L ∧ A (P y) (P x)) ∧
      (c-1-x.val)+a-h≤Y.card+(s-L) := by
  let Y := univ.filter fun z : Fin n => c≤z.val ∧ z.val<c+L ∧ A (P z) (P x)
  let E := univ.filter fun y : Fin n => x.val<y.val ∧ y.val≤c+2*(t+h)+3 ∧ A (P y) (P x)
  let F := univ.filter fun z : Fin n => c+L≤z.val ∧ z.val<c+s
  let T := univ.filter fun z : Fin n => x.val+1≤z.val ∧ z.val<c+s ∧ A (P z) (P x)
  have sub : T⊆E ∪ Y ∪ F := by
    intro z hz
    obtain ⟨_,xz,ze,az⟩ := mem_filter.mp hz
    by_cases le : z.val≤c+2*(t+h)+3
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by omega,le,az⟩))
    by_cases late : z.val<c+L
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega,late,az⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega,ze⟩)
  have := card_union_le E Y
  have := (card_le_card sub).trans (card_union_le _ _)
  have := Ascent.width F (c+L) (c+s) (fun _ h => by have := (mem_filter.mp h).2;omega)
  change E.card≤h at early
  change (c-1-x.val)+a≤T.card at many
  exact ⟨Y,fun _ h => (mem_filter.mp h).2,by omega⟩
#print axioms strongStarts
end BurrP1.Twin.Spine.Packing
