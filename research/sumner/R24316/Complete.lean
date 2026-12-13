import Pass
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Sequence
open Windows
variable {W : Type} {D : Digraph W} {S : Finset W} {o : W}

noncomputable def parents (D : Digraph W) (S : Finset W) : Finset W := by
  classical
  exact S.filter fun x => ∃ y ∈ S, D.Adj x y

theorem par {x : W} : x ∈ parents D S ↔ x ∈ S ∧ ∃ y ∈ S, D.Adj x y := by
  classical
  simp [parents]

set_option maxHeartbeats 2200000 in
theorem complete (tree : IsOrientedTree D) (root : Rooted D S o)
    {win : ℕ → ℕ → Prop} [DecidableRel win] {N : ℕ} (pos : 0<N)
    (half : ∀ l i, l < i → i < N → (Ioc l i).card ≤ 2*((Ioc l i).filter (win l)).card)
    (cap : 2*S.card ≤ N+(parents D S).card+1)
    {f : W → ℕ} (st : State D S o win N N f) : ∀ y ∈ S, f y<N := by
  classical
  let B := S.filter fun x => f x < N
  let H := B.image f
  let J := parents D S
  let A := (B ∩ J).image f
  have inj : Set.InjOn f (↑B : Set W) := by
    intro x hx y hy
    exact st.inj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (mem_filter.mp hx).2
  have who (i : ℕ) : ∃ u : ℕ, ∀ x ∈ S, ∀ y ∈ S, D.Adj x y → f y=i → i<N → u=f x := by
    by_cases e : ∃ x ∈ S, ∃ y ∈ S, D.Adj x y ∧ f y=i
    · obtain ⟨x,hx,y,hy,a,b⟩ := e
      refine ⟨f x,?_⟩
      intro z hz t ht g h l
      have eq := st.inj y hy t ht (by omega) (b.trans h.symm)
      subst t
      rw [root.uniq x hx z hz y hy a g]
    exact ⟨0,fun x hx y hy a b _ => (e ⟨x,hx,y,hy,a,b⟩).elim⟩
  choose owner ow using who
  have last (i : ℕ) : ∃ k : ℕ, i ∈ A → ∃ x ∈ S, f x=i ∧ i<N ∧
      ∃ y ∈ S, D.Adj x y ∧ f y=k ∧ ∀ z ∈ S, D.Adj x z → f z ≤ k := by
    by_cases e : i ∈ A
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp e
      obtain ⟨m,n⟩ := mem_inter.mp hx
      obtain ⟨u,v⟩ := mem_filter.mp m
      obtain ⟨_,y,hy,a⟩ := par.mp n
      obtain ⟨z,hz,best⟩ := exists_max_image (S.filter (D.Adj x)) f
        ⟨y,mem_filter.mpr ⟨hy,a⟩⟩
      obtain ⟨t,g⟩ := mem_filter.mp hz
      exact ⟨f z,fun _ => ⟨x,u,rfl,v,z,t,g,rfl,fun w hw r => best w (mem_filter.mpr ⟨hw,r⟩)⟩⟩
    exact ⟨0,fun h => (e h).elim⟩
  choose d spec using last
  have tr : Trace N 1 {0} H A d owner win := by
    constructor
    · apply singleton_subset_iff.mpr
      exact mem_inter.mpr ⟨by simp,mem_image.mpr ⟨o,mem_filter.mpr ⟨root.root,by rw [st.zero];omega⟩,st.zero⟩⟩
    · exact image_mono f inter_subset_left
    · intro i hi
      obtain ⟨x,hx,a,b,y,hy,e,l,_⟩ := spec i hi
      by_cases u : f y<N
      · have := (st.arc x hx y hy e u).1; omega
      omega
    · intro i hi sm
      obtain ⟨x,hx,a,b,y,hy,e,l,_⟩ := spec i hi
      have := (st.arc x hx y hy e (by omega)).1
      exact ⟨mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,by omega⟩,l⟩,by simp only [mem_singleton];omega,
        (ow _ x hx y hy e l sm).trans a⟩
    · intro j hj ne
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      obtain ⟨t,l⟩ := mem_filter.mp hy
      have no : y≠o := fun e => ne (mem_singleton.mpr ((congrArg f e).trans st.zero))
      obtain ⟨x,hx,g⟩ := root.prev y t no
      have h := (st.arc x hx y t g l).1
      have m : f x ∈ A := mem_image.mpr ⟨x,mem_inter.mpr ⟨mem_filter.mpr ⟨hx,by omega⟩,
        par.mpr ⟨hx,y,t,g⟩⟩,rfl⟩
      obtain ⟨a,ha,eq,_,_,_,_,_,best⟩ := spec _ m
      have ex := st.inj a ha x hx (by omega) eq
      subst a
      rw [ow _ x hx y t g rfl l]
      exact ⟨m,h,best y t g⟩
    intro i hi j lt dj js w
    obtain ⟨x,hx,a,_,y,hy,e,l,_⟩ := spec i hi
    obtain ⟨p,hp,q,hq,u,v,g⟩ := st.early x hx y hy e j (by omega) (by omega) js (a.symm ▸ w)
    exact ⟨mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,by omega⟩,v⟩,Or.inr
      ((ow _ p hp q hq u v js).le.trans (g.trans a.le))⟩
  intro y hy
  by_contra! no
  have miss : (S \ B).Nonempty := ⟨y,mem_sdiff.mpr ⟨hy,fun e => no.not_gt (mem_filter.mp e).2⟩⟩
  have loss : H.card < S.card ∧ (H \ A).card + J.card < S.card := by
    have hs : H.card < S.card := by
      unfold H
      rw [card_image_of_injOn inj]
      exact card_lt_card ⟨filter_subset _ _,fun e => no.not_gt (mem_filter.mp (e hy)).2⟩
    obtain ⟨x,hx,leaf⟩ := (boundary tree miss).2
    obtain ⟨t,b⟩ := mem_sdiff.mp hx
    have nx : x ∉ J := by
      intro q
      obtain ⟨_,z,hz,a⟩ := par.mp q
      by_cases w : z ∈ B
      · have l := (mem_filter.mp w).2
        exact b (mem_filter.mpr ⟨t,lt_trans (st.arc x t z hz a l).1 l⟩)
      exact leaf z (mem_sdiff.mpr ⟨hz,w⟩) a
    have jj : J ⊆ S := fun _ h => (par.mp h).1
    have small : (B \ J).card < (S \ J).card := card_lt_card
      ⟨fun _ h => mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩,
        fun e => b (mem_sdiff.mp (e (mem_sdiff.mpr ⟨t,nx⟩))).1⟩
    have sub : H \ A ⊆ (B \ J).image f := by
      intro z hz
      obtain ⟨m,n⟩ := mem_sdiff.mp hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨w,mem_sdiff.mpr ⟨hw,fun u => n (mem_image_of_mem f (mem_inter.mpr ⟨hw,u⟩))⟩,rfl⟩
    have := (card_le_card sub).trans card_image_le
    have := card_sdiff_add_card_eq_card jj
    exact ⟨hs,by omega⟩
  apply pass_complete tr half S.card J.card (by rw [card_singleton];unfold J;omega) (fun _ => loss)
  obtain ⟨z,hz,src⟩ := (boundary tree miss).1
  obtain ⟨sz,bz⟩ := mem_sdiff.mp hz
  have zn : z ≠ o := fun e => bz (mem_filter.mpr ⟨sz,by rw [e,st.zero];omega⟩)
  obtain ⟨x,hx,a⟩ := root.prev z sz zn
  have xb : x ∈ B := by
    by_contra h
    exact src x (mem_sdiff.mpr ⟨hx,h⟩) a
  have m : f x ∈ A := mem_image.mpr ⟨x,mem_inter.mpr ⟨xb,par.mpr ⟨hx,z,sz,a⟩⟩,rfl⟩
  obtain ⟨t,ht,e,l,w,hw,_,eq,best⟩ := spec _ m
  have u := st.inj t ht x hx (by omega) e
  subst t
  have c := best z sz a
  have s := st.used w hw
  have n : ¬ f z<N := fun r => bz (mem_filter.mpr ⟨sz,r⟩)
  exact ⟨_,m,by omega⟩

#print axioms par
#print axioms complete
end SumnerLowDegree.Sequence

open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Sequence
theorem outward {V W : Type} [Fintype V] [DecidableEq V] {D : Digraph W} {G : Digraph V}
    (tree : IsOrientedTree D) (tour : G.IsTournament)
    {S : Finset W} {o : W} (root : Rooted D S o) {U : Finset V} (pos : 0<U.card)
    (cap : 2*S.card ≤ U.card+(parents D S).card+1) :
    ∃ f : W → V, (∀ i ∈ S, f i ∈ U) ∧
      (∀ i ∈ S, ∀ j ∈ S, f i=f j → i=j) ∧
      (∀ i ∈ S, ∀ j ∈ S, D.Adj i j → G.Adj (f i) (f j)) := by
  classical
  obtain ⟨F,fm,fi,half⟩ := order G.Adj tour U pos
  let win (i j : ℕ) := G.Adj (F i) (F j)
  obtain ⟨g,st⟩ := scan root win U.card pos le_rfl
  have all := complete tree root pos half cap st
  refine ⟨fun x => F (g x),fun x hx => fm _ (all x hx),?_,?_⟩
  · intro i hi j hj e
    exact st.inj i hi j hj (all i hi) (fi (mem_range.mpr (all i hi)) (mem_range.mpr (all j hj)) e)
  exact fun i hi j hj a => (st.arc i hi j hj a (all j hj)).2

#print axioms outward
end SumnerLowDegree.Sequence
