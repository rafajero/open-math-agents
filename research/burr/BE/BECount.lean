import BEGap
namespace BurrP1.Twin.Spine.ArcBand
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 9000000

def copies (u : Fin d → Wide.Base c) (i : Fin c) :=
  (univ.filter fun z => u z=Sum.inl i).card

def budget (i : Fin c) (u : Fin d → Wide.Base c) (bonus : ℕ) :=
  let t := (tips u).card
  t+3*copies u i ≤ 6*(d-t)+9+bonus

/-- Requests at the later protected sites can pay zero in the only
    short-arm regime where the new bound is needed. -/
theorem countFit (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (src : ∃ z i,u z=Sum.inl i ∧ i.val+1=c)
    (one : Sites r i u) (pay : budget i u 0) : Trio.FitsHere A r u := by
  by_cases old : Side.Range r u
  · exact Side.fit ori chi hr old
  by_cases ok : Focus r u
  · exact ArcBand.focus ori chi hr ok
  have away : ¬ (i.val<r.val ∨ 2*(c-1-i.val)≤r.val+2*(tips u).card+4 ∨
      3*(i.val+(r.val/2-(d-(tips u).card)))+4*(tips u).card≤3*c) :=
    fun eq => ok ⟨i,one,eq⟩
  unfold Side.Range at old
  by_cases enough : r.val+((r.val-1)/2-(d-(tips u).card))≤ i.val+(tips u).card+2
  · apply Side.combined ori chi hr (.inr ⟨src,.inl ?_⟩)
    unfold Side.Bridge
    dsimp only
    intro z j e non
    have := one z j e non
    exact .inl (by omega)
  have few := Side.tipCount src
  unfold budget at pay
  dsimp only at pay
  let a := c-r.val-1
  have eq : a=c-r.val-1 := rfl
  have lim : Rebate.loss r a (Sum.inl i) ≤ d-copies u i := by
    simp only [Rebate.loss,Sum.elim_inl,if_neg (by omega : ¬i.val<r.val)]
    omega
  have free (z : Fin d) (j : Fin c) (ez : u z=Sum.inl j) (ne : j≠i) :
      Rebate.loss r a (u z)=0 := by
    have diff : j.val≠i.val := fun h => ne (Fin.ext h)
    have alt : j.val+1=c ∨ (i.val<j.val ∧ r.val+c≤ i.val+j.val+3) := by
      by_cases la : j.val+1<c
      · exact .inr ((one z j ez la).resolve_left ne)
      omega
    simp only [ez,Rebate.loss,Sum.elim_inl]
    split <;> omega
  obtain ⟨x,j,hx,last⟩ := src
  have zero := free x j hx (by intro e;subst j;omega)
  apply Rebate.fitLists (a:=a) ori chi (by omega) (by omega) (by omega)
  apply Rebate.sorted.mpr
  intro z
  let S := univ.filter fun j => Rebate.loss r a (u j)<Rebate.loss r a (u z)
  change Rebate.loss r a (u z)≤S.card
  by_cases pos : Rebate.loss r a (u z)=0
  · omega
  have sp := card_pos.mpr (show S.Nonempty from ⟨x,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)
  by_cases small : Rebate.loss r a (u z)≤1
  · omega
  have high (v : Fin d) (h : ¬ Rebate.loss r a (u v)≤1) : u v=Sum.inl i := by
    cases e : u v with
    | inl l =>
      by_cases same : l=i
      · rw [same]
      have := free v l e same
      omega
    | inr l => simp [e,Rebate.loss] at h
  let T := univ.filter fun v => u v=Sum.inl i
  have sub : univ ⊆ S ∪ T := by
    intro v _
    apply mem_union.mpr
    by_cases low : Rebate.loss r a (u v)≤1
    · exact .inl (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    exact .inr (mem_filter.mpr ⟨mem_univ _,high v low⟩)
  have tot := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at tot
  change d≤S.card+copies u i at tot
  rw [high z small]
  omega
#print axioms countFit
end BurrP1.Twin.Spine.ArcBand
