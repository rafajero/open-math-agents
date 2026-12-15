import BOERegular
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {c b m : ℕ}
set_option maxHeartbeats 2500000

include ori in
theorem fan (S B : Finset V) (bs : B ⊆ S) (len : B.card=c) (hc : 2≤c) (hb : 2≤b)
    (deg : ∀ x ∈ S, b+c ≤ (inc A S x).card)
    (up : ∀ x ∈ S, (out A univ x).card ≤ b+c)
    (u v : V) (hu : u∈B) (hv : v∈B) :
    ∃ x ∈ S \ B, A x u ∧ ∃ y ∈ S \ insert x B, ∃ z ∈ S \ insert x B,
      y≠z ∧ A y x ∧ A z v ∧ (∃ w ∈ B, ¬A y w) ∧ (∃ w ∈ insert x B, ¬A z w) := by
  let C := (S \ B).filter fun x => ∀ w ∈ B, A x w
  have spare (j) (hj : j∈S) : b ≤ (inc A S j \ B).card := by
    have := card_sdiff_add_card_inter (inc A S j) B
    have := card_le_card (inter_subset_right (s₁:=inc A S j) (s₂:=B))
    have := deg j hj
    omega
  have pick : ∃ x ∈ S \ B, A x u ∧
      2 ≤ ((inc A S x \ B) \ C).card ∧
      ∃ z ∈ S \ insert x B, A z v ∧ (∃ w ∈ insert x B, ¬A z w) := by
    by_cases ne : C.Nonempty
    · obtain ⟨x,hx,low⟩ := C.exists_min_image (fun x => (inc A C x).card) ne
      obtain ⟨xin,dom⟩ := mem_filter.mp hx
      have ub (j) (h : j ∈ C) : (out A C j).card ≤ b := by
        obtain ⟨s,all⟩ := mem_filter.mp h
        have dis : Disjoint B (out A C j) := Finset.disjoint_left.mpr fun _ h1 h2 =>
          (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h2).1).1).2 h1
        have sub : B ∪ out A C j ⊆ out A univ j := by
          apply union_subset _ (filter_subset_filter _ (subset_univ _))
          exact fun y hy => mem_filter.mpr ⟨mem_univ _,all y hy⟩
        have l := (card_le_card sub).trans (up j (mem_sdiff.mp s).1)
        rw [card_union_of_disjoint dis] at l
        omega
      have le : (inc A C x).card ≤ b := by
        by_contra! no
        have := balance A C (inc A C x).card
          (fun j h => ⟨low j h,(ub j h).trans no.le⟩) x hx
        have := ub _ hx
        omega
      have half : 2*(inc A C x).card < C.card := by
        apply BurrP1.Batch.LocalMove.pressure (⟨A⟩ : Digraph V) false ori C ne
        intro j hj
        exact (low j hj).trans (card_le_card fun y hy =>
          mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2⟩)
      refine ⟨x,xin,dom u hu,?_,?_⟩
      · have eq : inc A S x \ B = inc A S x := by
          exact sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr fun y hy yb =>
            ori _ _ (dom _ yb) (mem_filter.mp hy).2)
        rw [eq]
        have e := card_sdiff_add_card_inter (inc A S x) C
        have sub : inc A S x ∩ C ⊆ inc A C x := fun y h =>
          mem_filter.mpr ⟨(mem_inter.mp h).2,(mem_filter.mp (mem_inter.mp h).1).2⟩
        have := card_le_card sub
        have := deg x (mem_sdiff.mp xin).1
        omega
      by_cases many : 2 ≤ C.card
      · have small := card_insert_le x (inc A C x)
        obtain ⟨z,hz,off⟩ := exists_mem_notMem_of_card_lt_card
          (show (insert x (inc A C x)).card < C.card by omega)
        obtain ⟨inZ,zd⟩ := mem_filter.mp hz
        have nx : z ≠ x := fun e => off (mem_insert.mpr (.inl e))
        exact ⟨z,mem_sdiff.mpr ⟨(mem_sdiff.mp inZ).1,fun a => (mem_sdiff.mp inZ).2
          ((mem_insert.mp a).resolve_left nx)⟩,zd _ hv,x,mem_insert_self _ _,
          fun zx => off (mem_insert_of_mem (mem_filter.mpr ⟨hz,zx⟩))⟩
      obtain ⟨z,hz,off⟩ := exists_mem_notMem_of_card_lt_card
        ((show C.card < b by omega).trans_le (spare v (bs hv)))
      obtain ⟨incv,outB⟩ := mem_sdiff.mp hz
      obtain ⟨zs,edge⟩ := mem_filter.mp incv
      refine ⟨z,mem_sdiff.mpr ⟨zs,fun k => outB ((mem_insert.mp k).resolve_left
        (fun e => off (e.symm ▸ hx)))⟩,edge,?_⟩
      by_contra! all
      exact off (mem_filter.mpr ⟨mem_sdiff.mpr ⟨zs,outB⟩,fun w hw => all w (mem_insert_of_mem hw)⟩)
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (show 0<b by omega) (spare u (bs hu)))
    obtain ⟨ix,xb⟩ := mem_sdiff.mp hx
    obtain ⟨xs,xu⟩ := mem_filter.mp ix
    refine ⟨x,mem_sdiff.mpr ⟨xs,xb⟩,xu,?_,?_⟩
    · rw [not_nonempty_iff_eq_empty.mp ne,sdiff_empty]
      exact hb.trans (spare x xs)
    obtain ⟨z,hz,off⟩ := exists_mem_notMem_of_card_lt_card
      ((show ({x} : Finset V).card < b by rw [card_singleton];omega).trans_le (spare v (bs hv)))
    obtain ⟨iv,zb⟩ := mem_sdiff.mp hz
    obtain ⟨zs,zv⟩ := mem_filter.mp iv
    refine ⟨z,mem_sdiff.mpr ⟨zs,fun k => zb ((mem_insert.mp k).resolve_left
      (fun e => off (mem_singleton.mpr e)))⟩,zv,?_⟩
    by_contra! all
    exact ne ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr ⟨zs,zb⟩,fun w hw => all w (mem_insert_of_mem hw)⟩⟩
  obtain ⟨x,xs,xu,sz,z,zs,zv,nz⟩ := pick
  obtain ⟨y,hy,off⟩ := exists_mem_notMem_of_card_lt_card
    ((show ({z} : Finset V).card < 2 by simp).trans_le sz)
  obtain ⟨h,ny⟩ := mem_sdiff.mp hy
  obtain ⟨i,yb⟩ := mem_sdiff.mp h
  obtain ⟨ys,yx⟩ := mem_filter.mp i
  have diff : y≠x := by rintro rfl;exact ori _ _ yx yx
  refine ⟨x,xs,xu,y,mem_sdiff.mpr ⟨ys,fun k => yb ((mem_insert.mp k).resolve_left diff)⟩,
    z,zs,fun e => off (mem_singleton.mpr e),yx,zv,?_,nz⟩
  by_contra! all
  exact ny (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ys,yb⟩,all⟩)
#print axioms fan
end BurrP1.Twin.Spine.Multi
