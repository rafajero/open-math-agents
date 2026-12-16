import BRLedger
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 1800000

def options (S P : Finset V) (y : V) :=
  (inc A S y \ P).filter fun z => ∃ v ∈ P, ¬A z v

def cover (S P : Finset V) := (S \ P).filter fun z => ∀ v ∈ P,A z v

/- Pick a first vertex before the fixed tail B. Either at most one
candidate covers the new path or there are already two valid choices
for every vertex of that path. -/
include ori in
theorem anchor (S B : Finset V) (bs : B ⊆ S) (len : B.card=c)
    (deg : ∀ x ∈ S, max (c+2) (b+2) ≤ (inc A S x).card)
    (up : ∀ x ∈ S, (out A univ x).card ≤ b+c)
    (u : V) (hu : u∈B) :
    ∃ x ∈ S \ B, A x u ∧
      ((cover A S (insert x B)).card ≤ 1 ∨
       ∀ v ∈ insert x B, 2 ≤ (options A S (insert x B) v).card) := by
  let C := cover A S B
  have sub (x) : cover A S (insert x B) ⊆ inc A C x := by
    intro z hz
    obtain ⟨p,a⟩ := mem_filter.mp hz
    obtain ⟨zs,zb⟩ := mem_sdiff.mp p
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨zs,fun e => zb (mem_insert_of_mem e)⟩,
      fun w h => a _ (mem_insert_of_mem h)⟩,a _ (mem_insert_self ..)⟩
  by_cases ne : C.Nonempty
  swap
  · have d := deg _ (bs hu)
    obtain ⟨x,hx,xb⟩ := exists_mem_notMem_of_card_lt_card
      (show B.card < (inc A S u).card by omega)
    refine ⟨x,mem_sdiff.mpr ⟨(mem_filter.mp hx).1,xb⟩,(mem_filter.mp hx).2,.inl ?_⟩
    have bound := card_le_card ((sub x).trans (filter_subset _ _))
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty] at bound
    omega
  obtain ⟨x,hx,low⟩ := C.exists_min_image (fun x => (inc A C x).card) ne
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
  refine ⟨x,xin,dom u hu,?_⟩
  by_cases lowcost : (inc A C x).card ≤ 1
  · exact .inl ((card_le_card (sub x)).trans lowcost)
  right
  intro v hv
  rcases mem_insert.mp hv with rfl|vin
  · have cut : inc A S v \ inc A C v ⊆ options A S (insert v B) v := by
      intro y hy
      obtain ⟨incY,no⟩ := mem_sdiff.mp hy
      obtain ⟨ys,e⟩ := mem_filter.mp incY
      have yb : y ∉ B := fun h => ori _ _ (dom _ h) e
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨incY,?_⟩,?_⟩
      · intro h
        rcases mem_insert.mp h with rfl|h
        · exact ori _ _ e e
        exact yb h
      by_contra! all
      exact no (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨ys,yb⟩,
        fun w hw => all _ (mem_insert_of_mem hw)⟩,e⟩)
    have := card_le_card cut
    have := card_le_card (inter_subset_right (s₁:=inc A S v) (s₂:=inc A C v))
    have := card_sdiff_add_card_inter (inc A S v) (inc A C v)
    have := deg _ (mem_sdiff.mp xin).1
    omega
  have cut : C \ insert x (inc A C x) ⊆ options A S (insert x B) v := by
    intro y hy
    obtain ⟨yc,off⟩ := mem_sdiff.mp hy
    obtain ⟨p,a⟩ := mem_filter.mp yc
    obtain ⟨ys,yb⟩ := mem_sdiff.mp p
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨ys,a _ vin⟩,
      fun h => yb ((mem_insert.mp h).resolve_left (fun e => off (mem_insert.mpr (.inl e))))⟩,
      x,mem_insert_self ..,fun e => off (mem_insert_of_mem (mem_filter.mpr ⟨yc,e⟩))⟩
  have := card_le_card cut
  have := card_le_card (inter_subset_right (s₁:=C) (s₂:=insert x (inc A C x)))
  have := card_sdiff_add_card_inter C (insert x (inc A C x))
  have := card_insert_le x (inc A C x)
  omega

theorem bill (S P : Finset V) (v : V) :
    (inc A S v \ P).card ≤ (options A S P v).card + (cover A S P).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y h
  by_cases misses : ∃ x ∈ P, ¬ A y x
  · exact mem_union_left _ (mem_filter.mpr ⟨h,misses⟩)
  push Not at misses
  exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr
    ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩,misses⟩)
#print axioms anchor
#print axioms bill
end BurrP1.Twin.Spine.Multi.Seven
