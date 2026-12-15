import AXReach
namespace BurrP1.Twin.Spine.Side
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000

theorem sorted (size : r.val+a+1=c) (hr : 4≤r.val)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (short : 2*a≤r.val+2*(tips u).card+4) : Secure.Sorted r a u := by
  obtain ⟨x,i,hx,l⟩ := src
  have zero : Secure.loss r a (u x)=0 := by
    simp only [hx,Secure.loss,Sum.elim_inl]
    split_ifs <;> omega
  intro z
  let S := univ.filter fun j => Secure.loss r a (u j)<Secure.loss r a (u z)
  change Secure.loss r a (u z) ≤ S.card
  by_cases h : Secure.loss r a (u z)=0
  · omega
  have mem : x∈S := mem_filter.mpr ⟨mem_univ _,by omega⟩
  by_cases j : Secure.loss r a (u z)≤1
  · exact j.trans (card_pos.mpr ⟨x,mem⟩)
  have cap : Secure.loss r a (u z) ≤ (tips u).card+1 := by
    cases v : u z with
    | inl k =>
      simp only [Secure.loss,Sum.elim_inl]
      split_ifs <;> omega
    | inr v => simp [Secure.loss]
  have sub : insert x (tips u) ⊆ S := by
    apply insert_subset mem
    intro y hy
    have tip := (mem_filter.mp hy).2
    have e : Secure.loss r a (u y)=1 := by simp [tip,Secure.loss]
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have zt : x∉tips u := by simp [tips,hx]
  have b := card_le_card sub
  rw [card_insert_of_notMem zt] at b
  omega
#print axioms sorted

theorem tipCount (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) : (tips u).card<d := by
  obtain ⟨x,i,e,_⟩ := src
  have no : x∉tips u := by simp [tips,e]
  have ss := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨subset_univ (tips u),by intro h;rw [h] at no;exact no (mem_univ _)⟩)
  simpa using ss
#print axioms tipCount

/-- The first alternative is independent of the arm length. The
    second is available with any number of path requests. -/
def Range (r : Fin c) (u : Fin d → Wide.Base c) :=
  r.val≤2*(d-(tips u).card)+3 ∨ 2*(c-r.val-1)≤r.val+2*(tips u).card+4

theorem occupied (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (scope : Range r u) : Trio.FitsHere A r u := by
  by_cases easy : r.val=3 ∨ c≤r.val+2
  · exact Chord.fit A ori r hr u chi (by unfold Chord.eligible;omega)
  by_cases zero : (tips u).card=0
  · exact ArmFree.fit ori chi hr (.inl zero)
  let a := c-r.val-1
  have size : r.val+a+1=c := by unfold a;omega
  by_cases h : 2*a≤r.val+2*(tips u).card+4
  · exact Secure.fitLists ori chi size (by omega) (by omega)
      (Secure.sorted.mpr (sorted size (by omega) src h))
  exact long ori chi (by omega) src rfl (by omega) (tipCount src) (by omega) (scope.resolve_right h)
#print axioms occupied

theorem fit (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (scope : Range r u) : Trio.FitsHere A r u := by
  by_cases easy : c≤r.val+1
  · exact Chord.fit A ori r hr u chi (by unfold Chord.eligible;omega)
  by_cases src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c
  · exact occupied ori chi hr src scope
  apply Notch.crop A r u 0 chi (by omega) _ (fun z i e h => src ⟨z,i,e,h⟩)
  intro n eq R he v ch first same
  have le := ArmFree.cropCount eq first same
  have ge : (tips u).card≤(tips v).card := by
    rw [←card_image_of_injective _ (Fin.succ_injective d)]
    apply card_le_card
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have a := same y
    rw [(mem_filter.mp hy).2] at a
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    cases e : v y.succ with
    | inl i => rw [e] at a;contradiction
    | inr z => rfl
  obtain ⟨j,h,l⟩ := first
  apply occupied (r:=R) (u:=v) (d:=d+1) ori ch (by omega) ⟨0,j,h,l⟩
  unfold Range at *
  omega
#print axioms fit
end BurrP1.Twin.Spine.Side
