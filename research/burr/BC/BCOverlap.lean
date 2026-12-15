import BCPack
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


/-- One pair of intervals may overlap by the unused part of the
loss estimate. -/
def Enough (N g t W : ℕ) :=
  0<W ∧ (N<g ∨ ∃ m : ℕ, 1≤m ∧ t≤m*g ∧ m*g-t≤N ∧ (m-1)*N<W+(m*g-t))

omit [Fintype V] in
/-- Cropping the last δ positions of the first interval saves δ
candidate starts and costs at most δ distinct elements. -/
theorem overlap (P : Fin n → V) (inj : Function.Injective P) (N g t : ℕ)
    (E : Finset V) (Y : Finset (Fin n)) (many : Enough N g t Y.card)
    (hit : ∀ y∈Y, ∃ T : Finset V, g≤(E ∩ T).card ∧
      ∀ v∈T, ∃ j : Fin n,y.val≤j.val ∧ j.val<y.val+N ∧ P j=v) :
    t≤E.card := by
  obtain ⟨ne,ok⟩ := many
  obtain ⟨y,hy,mn⟩ := Y.exists_min_image Fin.val (card_pos.mp ne)
  obtain ⟨T,loss,cover⟩ := hit y hy
  rcases ok with short|⟨m,pos,bill,left,room⟩
  · let H := univ.filter fun j : Fin n => y.val≤j.val ∧ j.val<y.val+N
    have sz := Ascent.width H y.val (y.val+N) (fun j hj => (mem_filter.mp hj).2)
    have sub : T ⊆ H.image P := by
      intro v hv
      obtain ⟨j,a,b,e⟩ := cover v hv
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,a,b⟩,e⟩
    have := loss.trans (card_le_card (show E ∩ T ⊆ T from inter_subset_right))
    have := (card_le_card sub).trans card_image_le
    omega
  cases m with
  | zero => omega
  | succ m =>
    rw [Nat.add_sub_cancel] at room
    by_cases zero : m=0
    · simp [zero] at bill
      exact bill.trans (loss.trans (card_le_card inter_subset_left))
    let k := N-((m+1)*g-t)
    let U := T.filter fun v => ∃ j : Fin n,j.val<y.val+k ∧ P j=v
    have pay : g≤(E ∩ U).card+(N-k) := by
      let F := univ.filter fun j : Fin n => y.val+k≤j.val ∧ j.val<y.val+N
      have sz := Ascent.width F (y.val+k) (y.val+N) (fun j hj => (mem_filter.mp hj).2)
      have sub : E ∩ T ⊆ (E ∩ U) ∪ F.image P := by
        intro v hv
        obtain ⟨ve,vt⟩ := mem_inter.mp hv
        obtain ⟨j,_,hi,eq⟩ := cover v vt
        by_cases low : j.val<y.val+k
        · exact mem_union_left _ (mem_inter.mpr ⟨ve,mem_filter.mpr ⟨vt,j,low,eq⟩⟩)
        exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by omega,hi⟩,eq⟩)
      have := (card_le_card sub).trans (card_union_le _ _)
      have : (F.image P).card≤F.card := card_image_le
      omega
    let H := Y.filter fun z => z.val<y.val+k
    have size := Ascent.width H y.val (y.val+k)
      (fun j hj => ⟨mn j (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)
    have enough : (m-1)*N<(Y \ H).card := by
      have := card_sdiff_add_card_eq_card (show H⊆Y from filter_subset _ _)
      have eq : m*N=(m-1)*N+N := by
        rw [← Nat.succ_mul,show (m-1).succ=m by omega]
      have : k=N-((m+1)*g-t) := rfl
      omega
    have total : m*g≤(E \ U).card := by
      apply packed P inj N g m _ _ enough
      intro z hz
      obtain ⟨zy,out⟩ := mem_sdiff.mp hz
      have gap : y.val+k≤z.val := le_of_not_gt (fun h => out (mem_filter.mpr ⟨zy,h⟩))
      obtain ⟨F,paid,mem⟩ := hit z zy
      refine ⟨F,paid.trans (card_le_card ?_),mem⟩
      intro v hv
      obtain ⟨ve,vf⟩ := mem_inter.mp hv
      refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨ve,fun vu => ?_⟩,vf⟩
      obtain ⟨j,hi,ej⟩ := (mem_filter.mp vu).2
      obtain ⟨l,lo,_,el⟩ := mem _ vf
      have := congrArg Fin.val (inj (ej.trans el.symm))
      omega
    have := card_sdiff_add_card_inter E U
    have eq : k=N-((m+1)*g-t) := rfl
    rw [Nat.add_mul, Nat.one_mul] at eq bill left
    omega
#print axioms overlap

end BurrP1.Twin.Spine.Packing
