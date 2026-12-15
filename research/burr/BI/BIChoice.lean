import BGGap
namespace BurrP1.Twin.Spine.Reserve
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


variable {g : Fin c → V}

omit [Fintype V] in
theorem earlier (z : ℕ) (pos : 1≤z) (lo : z≤t) (j : Fin c)
    (send : A (g j) w)
    (prior : (univ.filter fun l => A (g l) w ∧ l.val<j.val).card=r.val+t) :
    ∃ s : ℕ, t-z≤s ∧ ∃ x : Fin c, x.val=r.val+s ∧ x.val<j.val ∧ A (g x) w ∧
      (univ.filter fun l => A (g l) w ∧ l.val<x.val).card=r.val+(t-z) ∧
      z≤(univ.filter fun l : Fin c => x.val<l.val ∧ l.val≤j.val ∧ A (g l) w).card := by
  let S := univ.filter fun l => A (g l) w
  let B := S.filter fun l => l.val<j.val
  have bb : B.card=r.val+t := by simpa only [B,S,filter_filter] using prior
  have := card_le_card (show B⊆S from filter_subset _ _)
  obtain ⟨s,ts,_,x,xs,xe,small,_⟩ := Rebook.choose (r:=r) (t:=t-z) S (by omega)
  let D := S.filter fun l => l.val<x.val
  change D.card=r.val+(t-z) at small
  have lt : x.val<j.val := by
    by_contra! nx
    have sub : B ⊆ D := by
      intro l hl
      exact mem_filter.mpr ⟨(mem_filter.mp hl).1,lt_of_lt_of_le (mem_filter.mp hl).2 nx⟩
    have := card_le_card sub
    omega
  refine ⟨s,ts,x,xe,lt,(mem_filter.mp xs).2,by simpa only [D,S,filter_filter] using small,?_⟩
  let F := univ.filter fun l : Fin c => x.val<l.val ∧ l.val≤j.val ∧ A (g l) w
  have sub : insert j B ⊆ insert x (D ∪ F) := by
    intro l hl
    rcases mem_insert.mp hl with e|h
    · subst l;exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,lt,le_rfl,send⟩))
    obtain ⟨ls,lj⟩ := mem_filter.mp h
    rcases lt_trichotomy l.val x.val with a|a|a
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨ls,a⟩))
    · exact mem_insert.mpr (.inl (Fin.ext a))
    exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a,lj.le,(mem_filter.mp ls).2⟩))
  have subcard := card_le_card sub
  rw [card_insert_of_notMem (show j∉B from fun h => (lt_irrefl _) (mem_filter.mp h).2)] at subcard
  have := card_insert_le x (D ∪ F)
  have := card_union_le D F
  change z≤F.card
  omega
#print axioms earlier
end BurrP1.Twin.Spine.Reserve
