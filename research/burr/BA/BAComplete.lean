import BALocate
namespace BurrP1.Twin.Spine.Cross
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

theorem complete (pi : Function.Injective p) (sep : ∀ i, p i≠w)
    (path0 : ∀ i j : Fin c, i.val+1=j.val → A (p j) (p i)) (br : A (p r) w) (hit : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (ready : ∀ z i, u z=Sum.inl i → d ≤ (inc A univ (p i) \ insert w (univ.image p)).card +
      (if i.val+1<c then 1 else 0))
    (hw : (tips u).card≤(inc A univ w \ insert w (univ.image p)).card) :
    Trio.FitsHere A r u := by
  let S := univ \ tips u
  let F (z : Fin d) := inc A univ (Sum.elim p (fun _ => w) (u z)) \ insert w (univ.image p)
  let L (z : Fin d) := Sum.elim (fun i : Fin c => if i.val+1<c then 1 else 0) (fun _ => 0) (u z)
  have path (z) (hz : z∈S) : ∃ i, u z=Sum.inl i := by
    cases e : u z with
    | inl i => exact ⟨i,rfl⟩
    | inr a => exact False.elim ((mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _,e⟩))
  have av (z) (hz : z∈S) : d ≤ (F z).card+L z := by
    obtain ⟨i,eq⟩ := path z hz
    unfold F L;rw [eq];exact ready z i eq
  have cheaper (z) (hz : z∈S) : L z≤(S.filter fun j => L j<L z).card := by
    obtain ⟨i,eq⟩ := path z hz
    obtain ⟨x,j,e,gt⟩ := hit
    have zero : L x=0 := by simp only [L,e,Sum.elim_inl,if_neg (show ¬j.val+1<c by omega)]
    have small : L z≤1 := by simp only [L,eq,Sum.elim_inl];split <;> omega
    by_cases pos : 0<L z
    · exact small.trans (card_pos.mpr ⟨x,mem_filter.mpr ⟨by simp [S,tips,e],by omega⟩⟩)
    omega
  have rest (J : Finset (Fin d)) (dis : Disjoint J S) : J.card ≤ (J.biUnion F).card := by
    have sub : J⊆tips u := by
      intro z hz
      by_contra h
      exact Finset.disjoint_left.mp dis hz (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    by_cases h : J.Nonempty
    · obtain ⟨z,hz⟩ := h
      have eq := (mem_filter.mp (sub hz)).2
      have a : (tips u).card≤(F z).card := by unfold F;rw [eq,Sum.elim_inr];exact hw
      have := card_le_card sub
      exact le_trans (by omega : J.card≤(F z).card) (card_le_card (subset_biUnion_of_mem F hz))
    simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨l,li,le⟩ := Ascent.restore F S L av cheaper rest
  exact ⟨p,w,l,pi,sep,path0,br,li,le⟩
#print axioms complete


end BurrP1.Twin.Spine.Cross
