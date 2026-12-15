import AYHall
namespace BurrP1.Twin.Spine.Rebook
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 4500000

open Nine Reach
variable {s : ℕ}
theorem shortage (ori : ∀ x y,A x y → ¬ A y x) (good : Wide.Good A f)
    (full : Unified.Full A m f) (bd : c+d=m+2)
    (hr : 4≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (tt : (tips u).card=t) (few : t<d) (no : ¬Trio.FitsHere A r u)
    (b : Frame A f r p w) (opt : Prefix.Optimal A f r p w)
    (bal : f w<r.val ∨ ∀ j : Fin c, j.val<r.val → f (p j)≤f w) :
    f w<r.val ∧ c ≤ (univ.filter (fun j => A (p j) w)).card + ((r.val-1)/2-(d-t)) := by
  have bad : (inc A univ w \ insert w (univ.image p)).card < t := by
    by_contra! enough
    obtain ⟨x,i,h,l⟩ := src
    apply no
    apply ArmFree.assemble b ⟨x,i,h,by omega⟩ _ (by omega)
    intro j
    split
    next lo => exact Side.anyLower ori good full bd b opt j lo
    exact ArmFree.upper ori full bd b (by omega) _ (by omega)
  obtain ⟨q,D,S,cut,pos,earlier,credit,_,hit,_,limit⟩ :=
    Side.count (n:=d-t) ori full bd b (by omega) (by omega)
  have low : f w<r.val := by
    rcases bal with e|e
    · exact e
    have ep : D=∅ := eq_empty_of_forall_notMem fun j h =>
      (earlier j h).2.1.not_ge (e j (earlier j h).1)
    rw [ep,card_empty] at credit
    omega
  refine ⟨low,?_⟩
  have le : S ⊆ univ.filter (fun j => A (p j) w) :=
    fun j h => mem_filter.mpr ⟨mem_univ _,(hit j h).2⟩
  have := card_le_card le
  omega

theorem choose (S : Finset (Fin c)) (hr : r.val+t<S.card) :
    ∃ s : ℕ, t≤s ∧ s+S.card≤c+t ∧
    ∃ j∈S, j.val=r.val+s ∧
    (S.filter fun i => i.val<j.val).card=r.val+t ∧
    ∀ i : Fin c, ∀ h : ℕ, c≤S.card+h →
    min (i.val+s+t) (max i.val r.val+2*t)+h<c →
    ∃ Z : Finset (Fin c), Z.card=t ∧ ∀ j∈Z,j∈S ∧ i.val+s<j.val ∧
      j.val≤min (i.val+s+t) (max i.val r.val+2*t)+h := by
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
  refine ⟨s,by omega,by omega,j,jm,eq,ac,?_⟩
  intro i h big size
  let k := min (i.val+s+t) (max i.val r.val+2*t)+h
  let O := S.filter fun v => v.val≤ i.val+s
  let X := S.filter fun v => k<v.val
  let H := S.filter fun v => i.val+s<v.val ∧ v.val≤k
  have sub : S ⊆ O ∪ X ∪ H := by
    intro v hv
    simp only [O,X,H,mem_union,mem_filter]
    grind
  have x := Ascent.width X (k+1) c (fun v hv => ⟨(mem_filter.mp hv).2,v.isLt⟩)
  have o := Ascent.width O 0 (i.val+s+1) (fun v hv => ⟨by omega,by have := (mem_filter.mp hv).2;omega⟩)
  have o' : O.card ≤ r.val+t+1+(i.val-r.val) := by
    have z := Ascent.width (O \ insert j A) (j.val+1) (i.val+s+1) (by
      intro v hv
      obtain ⟨a,e⟩ := mem_sdiff.mp hv
      obtain ⟨a,l⟩ := mem_filter.mp a
      have h : j.val<v.val := by
        rcases lt_trichotomy j.val v.val with h|h|h
        · exact h
        · exact False.elim (e (mem_insert.mpr (.inl (Fin.ext h.symm))))
        exact False.elim (e (mem_insert_of_mem (mem_filter.mpr ⟨a,h⟩)))
      omega)
    have := card_sdiff_add_card_inter O (insert j A)
    have := (card_le_card (show O ∩ insert j A ⊆ insert j A from inter_subset_right)).trans (card_insert_le _ _)
    omega
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le O X
  obtain ⟨Z,hz,n⟩ := exists_subset_card_eq (s:=H) (n:=t) (by unfold k at *;omega)
  exact ⟨Z,n,fun k h => mem_filter.mp (hz h)⟩

#print axioms shortage
#print axioms choose

end BurrP1.Twin.Spine.Rebook
