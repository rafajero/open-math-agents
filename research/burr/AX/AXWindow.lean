import AXAny
namespace BurrP1.Twin.Spine.Side
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000

/-- If a balanced frame fails after local optimization, all but h
    positions must send to the tip. No global minimality is needed. -/
theorem dense (ori : ∀ x y,A x y → ¬ A y x) (good : Wide.Good A f)
    (full : Unified.Full A m f) (bd : c+d=m+2)
    (hr : 4≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (tt : (tips u).card=t) (few : t<d) (no : ¬Trio.FitsHere A r u)
    (b : Frame A f r p w) (opt : Prefix.Optimal A f r p w)
    (bal : f w<r.val ∨ ∀ j : Fin c, j.val<r.val → f (p j)≤f w) :
    c ≤ (univ.filter (fun j => A (p j) w)).card + ((r.val-1)/2-(d-t)) := by
  have bad : (inc A univ w \ insert w (univ.image p)).card < t := by
    by_contra! enough
    obtain ⟨x,i,h,l⟩ := src
    apply no
    apply ArmFree.assemble b ⟨x,i,h,by omega⟩ _ (by omega)
    intro j
    split
    next lo => exact anyLower ori good full bd b opt j lo
    exact ArmFree.upper ori full bd b (by omega) _ (by omega)
  obtain ⟨q,D,S,cut,pos,earlier,credit,_,hit,_,limit⟩ :=
    count (n:=d-t) ori full bd b (by omega) (by omega)
  have low : f w<r.val := by
    rcases bal with e|e
    · exact e
    have ep : D=∅ := eq_empty_of_forall_notMem fun j h =>
      (earlier j h).2.1.not_ge (e j (earlier j h).1)
    rw [ep,card_empty] at credit
    omega
  have le : S ⊆ univ.filter (fun j => A (p j) w) :=
    fun j h => mem_filter.mpr ⟨mem_univ _,(hit j h).2⟩
  have := card_le_card le
  omega
#print axioms dense

/-- The last sending pivot leaves at least t earlier senders free.
    The missed pivots lie strictly beyond the initial block. -/
theorem window (S : Finset (Fin c)) (br : r∈S) (room : r.val+L<c)
    (hits : c+t≤S.card+L) :
    ∃ s : ℕ, s≤L ∧ ∃ j∈S, j.val=r.val+s ∧
      ∃ Z : Finset (Fin c), Z.card=t ∧ ∀ i∈Z,i∈S ∧ i.val<s := by
  let M := S.filter fun i => i.val≤r.val+L
  have mem : r∈M := mem_filter.mpr ⟨br,by omega⟩
  obtain ⟨j,hj,maxj⟩ := M.exists_max_image Fin.val ⟨r,mem⟩
  obtain ⟨js,lim⟩ := mem_filter.mp hj
  have := maxj _ mem
  let s := j.val-r.val
  have eq : j.val=r.val+s := by dsimp [s];omega
  let U := S.filter fun i => i.val<s
  let V := S.filter fun i => s≤ i.val ∧ i.val≤j.val
  let W := S.filter fun i => r.val+L< i.val
  have sub : S⊆(U∪V)∪W := by
    intro i hi
    by_cases u : r.val+L< i.val
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,u⟩)
    apply mem_union_left
    rcases lt_or_ge i.val s with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,h,maxj _ (mem_filter.mpr ⟨hi,by omega⟩)⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le U V
  have := Ascent.width V s (j.val+1) (fun i h => by have := (mem_filter.mp h).2;omega)
  have := Ascent.width W (r.val+L+1) c (fun i h => ⟨(mem_filter.mp h).2,i.isLt⟩)
  obtain ⟨Z,hz,sz⟩ := exists_subset_card_eq (s:=U) (n:=t) (by omega)
  exact ⟨s,by omega,j,js,eq,Z,sz,fun _ h => mem_filter.mp (hz h)⟩
#print axioms window
end BurrP1.Twin.Spine.Side
