import AXRegion
namespace BurrP1.Twin.Spine.Side
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000

/-- Take the sender of zero-based rank r+t. Enough senders remain
    on both sides, independently of the locations of all missing arcs. -/
theorem splitHits (S : Finset (Fin c)) (hr : r.val+t<S.card) :
    ∃ s : ℕ, t≤s ∧ s+S.card≤c+t ∧
    (∃ j∈S, j.val=r.val+s) ∧
    (∃ Z : Finset (Fin c), Z.card=t ∧ ∀ i∈Z,i∈S ∧ i.val<s) ∧
    ∀ i : Fin c, r.val≤ i.val → i.val+2*t<S.card →
    ∃ Z : Finset (Fin c), Z.card=t ∧ ∀ j∈Z,j∈S ∧ i.val+s<j.val := by
  let prior (i : Fin c) := S.filter fun j => j.val< i.val
  let C := S.filter (fun j => (prior j).card≤r.val+t)
  obtain ⟨y,hy,my⟩ := S.exists_min_image Fin.val (card_pos.mp (by omega))
  have zero : prior y=∅ := eq_empty_of_forall_notMem (by
    intro z h;obtain ⟨k,v⟩ := mem_filter.mp h;exact v.not_ge (my _ k))
  obtain ⟨j,hj,mj⟩ := C.exists_max_image Fin.val
    ⟨y,mem_filter.mpr ⟨hy,by rw [zero];simp⟩⟩
  obtain ⟨jm,cap⟩ := mem_filter.mp hj
  let A := prior j
  let B := S.filter (fun k => j.val<k.val)
  have first (v) (h : v∈A) : v∈S ∧ v.val<j.val := mem_filter.mp h
  have last (v) (h : v∈B) : v∈S ∧ j.val<v.val := mem_filter.mp h
  have total : A.card+B.card+1=S.card := by
    have e : insert j (A ∪ B)=S := by
      ext v
      simp only [A,prior,B,mem_insert,mem_union,mem_filter]
      constructor
      · rintro (rfl|h|h)
        · exact jm
        · exact h.1
        exact h.1
      intro h;by_cases z : v=j
      · exact .inl z
      exact .inr (if e : v.val<j.val then .inl ⟨h,e⟩ else .inr ⟨h,by omega⟩)
    have dis : Disjoint A B := disjoint_left.mpr fun v l h => (first v l).2.asymm (last v h).2
    have ne : j∉A ∪ B := by simp [A,prior,B]
    rw [←e,card_insert_of_notMem ne,card_union_of_disjoint dis]
  have ac : A.card=r.val+t := by
    change A.card≤_ at cap
    by_contra bad
    obtain ⟨v,hv,sm⟩ := B.exists_min_image Fin.val (card_pos.mp (by omega))
    have sub : prior v ⊆ insert j A := by
      intro u hu
      obtain ⟨a,l⟩ := mem_filter.mp hu
      by_cases ge : j.val<u.val
      · exact False.elim (l.not_ge (sm _ (mem_filter.mpr ⟨a,ge⟩)))
      by_cases z : u=j
      · exact mem_insert.mpr (.inl z)
      exact mem_insert_of_mem (mem_filter.mpr ⟨a,by omega⟩)
    have := (card_le_card sub).trans (card_insert_le _ _)
    exact (last v hv).2.not_ge (mj _ (mem_filter.mpr ⟨(last v hv).1,by omega⟩))
  have := Ascent.width A 0 j.val (fun k h => ⟨by omega,(first k h).2⟩)
  have := Ascent.width B (j.val+1) c (fun k h => ⟨(last k h).2,k.isLt⟩)
  let s := j.val-r.val
  have eq : j.val=r.val+s := by unfold s;omega
  refine ⟨s,by omega,by omega,⟨j,jm,eq⟩,?_,?_⟩
  · let E := A.filter (fun v => v.val<s)
    have small := Ascent.width (A \ E) s j.val (by
      intro k hk;obtain ⟨a,e⟩ := mem_sdiff.mp hk
      exact ⟨le_of_not_gt (fun l => e (mem_filter.mpr ⟨a,l⟩)),(first k a).2⟩)
    have := card_sdiff_add_card_eq_card (show E⊆A from filter_subset _ _)
    obtain ⟨Z,hz,n⟩ := exists_subset_card_eq (s:=E) (n:=t) (by omega)
    exact ⟨Z,n,fun k h => ⟨(first _ (mem_filter.mp (hz h)).1).1,(mem_filter.mp (hz h)).2⟩⟩
  intro i le size
  let H := B.filter (fun v => i.val+s<v.val)
  have small := Ascent.width (B \ H) (j.val+1) (i.val+s+1) (by
    intro k hk;obtain ⟨a,e⟩ := mem_sdiff.mp hk
    have : ¬ i.val+s<k.val := fun l => e (mem_filter.mpr ⟨a,l⟩)
    exact ⟨(last k a).2,by omega⟩)
  have := card_sdiff_add_card_eq_card (show H⊆B from filter_subset _ _)
  obtain ⟨Z,hz,n⟩ := exists_subset_card_eq (s:=H) (n:=t) (by omega)
  exact ⟨Z,n,fun k h => ⟨(last _ (mem_filter.mp (hz h)).1).1,(mem_filter.mp (hz h)).2⟩⟩
#print axioms splitHits
end BurrP1.Twin.Spine.Side
