import BKGroup
import BKFour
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
theorem missedGap {K h : ℕ} (P : Fin n → V) (x : Fin n) (sm : x.val+1<c)
    (early : (univ.filter fun y : Fin n => x.val<y.val ∧ y.val≤c+2*(t+h)+3 ∧ A (P y) (P x)).card≤h)
    (avoid : ∀ z : Fin n, c+s≤z.val+K → z.val<c+s → c≤z.val → ¬ A (P z) (P x))
    (many : (c-1-x.val)+a≤(univ.filter fun z : Fin n =>
         x.val+1≤z.val ∧ z.val<c+s ∧ A (P z) (P x)).card)
    (ha : h<a) :
    let F := univ.filter fun z : Fin n => c+2*(t+h)+3<z.val ∧ z.val+K<c+s
    (F.filter fun z => ¬ A (P z) (P x)).card+a+(c-1-x.val)+2*(t+h)+3+K≤s+(h-1) := by
  have non := strongGap P x sm early avoid many ha
  let E := univ.filter fun y : Fin n => x.val<y.val ∧ y.val≤c+2*(t+h)+3 ∧ A (P y) (P x)
  let F := univ.filter fun z : Fin n => c+2*(t+h)+3<z.val ∧ z.val+K<c+s
  let T := univ.filter fun z : Fin n => x.val+1≤z.val ∧ z.val<c+s ∧ A (P z) (P x)
  let O := F.filter fun z => A (P z) (P x)
  have sub : T⊆E ∪ O := by
    intro z hz
    obtain ⟨_,xz,ze,az⟩ := mem_filter.mp hz
    by_cases le : z.val≤c+2*(t+h)+3
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by omega,le,az⟩)
    have : z.val+K<c+s := lt_of_not_ge fun u => avoid z u ze (by omega) az
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega,this⟩,az⟩)
  have cr := (card_le_card sub).trans (card_union_le _ _)
  have len := Ascent.width F (c+2*(t+h)+4) (c+s-K) (fun _ h => by have := (mem_filter.mp h).2;omega)
  have split : O.card+(F.filter fun z => ¬ A (P z) (P x)).card=F.card :=
    card_filter_add_card_filter_not _
  change E.card≤h at early
  change (c-1-x.val)+a≤T.card at many
  dsimp only
  change (F.filter fun z => ¬ A (P z) (P x)).card+a+(c-1-x.val)+2*(t+h)+3+K≤s+(h-1)
  by_cases pos : h=0
  · omega
  omega
#print axioms missedGap
end BurrP1.Twin.Spine.Packing
