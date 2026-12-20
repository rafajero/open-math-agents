import P248
/- Loebl–Komlós–Sós, partial result. Rafael Jerônimo de Lima e Silva (@rafajero)
with Codex. Requires P248 and its research dependencies. Lean 4.33.1.
Adapted from the bipartite five-anchor machinery of earlier rounds.
Previous minimum-host deletion due to @PhantasticUniverse.
See LKS.Round88.excessNear, excessReduction and excessSparse.
The unrestricted one-trivalent-column theorem remains open. -/

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
namespace LKS.Round88
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}

theorem dichotomy (ex : (∑ i ∈ Aᶜ, (T.degree i-2)) ≤ 1) :
    (∀ i ∉ A, T.degree i ≤ 2) ∨
    ∃ z ∉ A, T.degree z = 3 ∧ ∀ i ∉ A, i ≠ z → T.degree i ≤ 2 := by
  by_cases h : ∀ i ∉ A, T.degree i ≤ 2
  · exact .inl h
  push Not at h
  obtain ⟨v,vo,d⟩ := h
  have eq := sum_erase_add _ (fun i => T.degree i-2) (mem_compl.mpr vo)
  refine .inr ⟨v,vo,by omega,?_⟩
  intro i io ine
  have le := single_le_sum (f:=fun i => T.degree i-2) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨ine,mem_compl.mpr io⟩)
  omega

theorem tight (hn : 0 < n) (med : n ≤ 2 * (high G k).card) (ht : T.IsTree)
    (ac : A.card=a) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (many : a-3 ≤ (univ.filter fun i => T.degree i=1).card)
    (bad : ¬ Nonempty (T.Copy G)) : (univ.filter fun i => T.degree i=1).card + 3 = a := by
  by_contra no
  exact bad (Old73LKS.Boundary.leavesPlus (G:=G) hn ht med part (by omega))

set_option maxHeartbeats 3000000 in
theorem sizes (ht : T.IsTree) (ka : k=2*a) (ac : A.card=a)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (zo : z ∉ A) (dz : T.degree z=3) (two : ∀ b ∉ A, b ≠ z → T.degree b ≤ 2)
    (eq : (univ.filter fun i => T.degree i=1).card+3=a) :
    (Aᶜ.filter fun i => T.degree i≠1).card + 2=a ∧
    (Aᶜ.filter fun i => T.degree i=1).card=3 ∧
    (A.filter fun i => T.degree i=1).card+6=a ∧ (A.filter fun i => T.degree i ≠ 1).card=6 := by
  have cnt := tree77 ht (by omega) part
  have s : (∑ y ∈ Aᶜ, (T.degree y-1)) =
      (Aᶜ.filter fun i => T.degree i≠1).card + 1 := by
    have inst : Nontrivial (Fin (k+1)) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
    have one : (∑ y ∈ Aᶜ, if y=z then 1 else 0 : ℕ) = 1 := by simp [zo]
    rw [← Nat.cast_id (Aᶜ.filter fun i => T.degree i≠1).card,←sum_boole]
    conv_rhs => rhs; rw [←one]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i mi
    obtain ⟨u,hu⟩ := ht.connected.preconnected.exists_adj_of_nontrivial i
    have lo : 0 < T.degree i := by
      rw [← card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨u,(T.mem_neighborFinset _ _).mpr hu⟩
    by_cases h : i=z
    · subst i; norm_num [dz]
    have := two i (mem_compl.mp mi) h
    simp only [if_neg h]
    split <;> omega
  have m := card_add_card_compl A
  rw [Fintype.card_fin] at m
  have b := card_filter_add_card_filter_not (s:=Aᶜ) (fun i => T.degree i=1)
  change _ + (Aᶜ.filter fun i => T.degree i≠1).card = _ at b
  have a := card_filter_add_card_filter_not (s:=A) (fun i => T.degree i=1)
  have all : (univ.filter fun i => T.degree i=1) =
      (A.filter fun i => T.degree i=1) ∪ (Aᶜ.filter fun i => T.degree i=1) := by
    rw [←filter_union,union_compl]
  have dis : Disjoint (A.filter fun i => T.degree i=1) (Aᶜ.filter fun i => T.degree i=1) :=
    disjoint_left.mpr fun _ g h => mem_compl.mp (mem_filter.mp h).1 (mem_filter.mp g).1
  rw [all,card_union_of_disjoint dis] at eq
  change _ + (A.filter fun i => T.degree i ≠ 1).card = A.card at a
  omega
set_option maxHeartbeats 3000000 in
theorem peel (ht : T.IsTree) (ka : 3 ≤ k)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ b ∉ A, b ≠ z → T.degree b ≤ 2) (x : Fin (k+1)) (no : ¬T.Adj x z) (mx : x ∈ A) (dx : T.degree x=1) :
    ∃ b ∉ A, ∃ y ∈ A, T.degree y ≠ 1 ∧ T.degree b=2 ∧ T.Adj x b ∧
      T.neighborFinset b={x,y} ∧ Arm T y {b,x} 2 := by
  obtain ⟨b,xb,only⟩ := degree_eq_one_iff_existsUnique_adj.mp dx
  have out := (part x b xb).mp mx
  have other : ∃ y, T.Adj b y ∧ y ≠ x := by
    by_contra! bad
    apply exitsParam79 ht ka {x,b} ((card_insert_le _ _).trans (by simp)) (x:=x) (by simp)
    intro i m j e
    simp only [mem_insert,mem_singleton] at m ⊢
    rcases m with rfl|rfl
    · exact .inr (only j e)
    exact .inl (bad j e)
  obtain ⟨y,by1,yx⟩ := other
  have my := (part y b by1.symm).mpr out
  have sub : ({x,y} : Finset _) ⊆ T.neighborFinset b := insert_subset
    ((T.mem_neighborFinset _ _).mpr xb.symm) (singleton_subset_iff.mpr ((T.mem_neighborFinset _ _).mpr by1))
  have cn : T.neighborFinset b={x,y} := (eq_of_subset_of_card_le sub (by
    rw [card_neighborFinset_eq_degree,card_insert_of_notMem (by simp [yx.symm]),card_singleton]
    exact two b out (fun h => no (h ▸ xb)))).symm
  have db : T.degree b=2 := by rw [←card_neighborFinset_eq_degree,cn];simp [yx.symm]
  refine ⟨b,out,y,my,?_,db,xb,cn,Arm.more by1.symm db (by simp [xb.ne.symm]) (Arm.last xb.symm dx)⟩
  intro dy
  obtain ⟨c,_,cy⟩ := degree_eq_one_iff_existsUnique_adj.mp dy
  apply exitsParam79 ht ka {x,b,y} (three78 x b y) (x:=x) (by simp)
  intro i m j e
  simp only [mem_insert,mem_singleton] at m ⊢
  rcases m with rfl|rfl|rfl
  · exact .inr (.inl (only j e))
  · have := (T.mem_neighborFinset _ _).mpr e
    rw [cn,mem_insert,mem_singleton] at this
    exact this.elim Or.inl (fun h => .inr (.inr h))
  exact .inr (.inl ((cy j e).trans (cy b by1.symm).symm))

theorem branches (ht : T.IsTree) (hk : 4 ≤ k)
    (_part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (_zo : z ∉ A) (dz : T.degree z=3) :
    let E := (A.filter fun i => T.degree i=1).filter (fun i => T.Adj i z)
    E.card ≤ 2 ∧ ((T.neighborFinset z) \ E).card + E.card = 3 := by
  intro E
  have sub : E ⊆ T.neighborFinset z := fun _ h =>
    (T.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.symm
  have sz : (T.neighborFinset z).card = 3 := by rwa [card_neighborFinset_eq_degree]
  refine ⟨?_,(card_sdiff_add_card_eq_card sub).trans sz⟩
  by_contra! big
  have eq := eq_of_subset_of_card_le sub (by omega)
  let S := insert z E
  have step (i) (m : i ∈ S) (j) (e : T.Adj i j) : j ∈ S := by
    rcases mem_insert.mp m with rfl|t
    · exact mem_insert_of_mem (eq.symm ▸ (T.mem_neighborFinset _ _).mpr e)
    obtain ⟨_,h⟩ := mem_filter.mp t
    obtain ⟨_,_,u⟩ := degree_eq_one_iff_existsUnique_adj.mp (mem_filter.mp (mem_filter.mp t).1).2
    exact mem_insert.mpr (.inl ((u j e).trans (u _ h).symm))
  have go {i j} (p : T.Walk i j) : i ∈ S → j ∈ S := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun m => ih (step _ m _ h)
  have all : univ ⊆ S := by
    intro i _
    obtain ⟨p⟩ := ht.connected.preconnected z i
    exact go p (mem_insert_self ..)
  have b := (card_le_card all).trans (card_insert_le ..)
  rw [card_univ,Fintype.card_fin,eq] at b
  omega

end LKS.Round88


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
namespace LKS.Round88
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}

structure Frame (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj]
    (A : Finset (Fin (k+1))) (z : Fin (k+1)) (a r t : ℕ) where
  J : Finset (Fin (k+1))
  C : Finset (Fin (k+1))
  jsub : J ⊆ A
  csub : C ⊆ Aᶜ
  jc : J.card=6+r
  cc : C.card=4+r
  special : z ∈ C
  bound : r ≤ 2
  total : t+6+r=a
  children : ((A.filter fun i => T.degree i=1).filter (fun i => T.Adj i z)).card=r
  links : ∀ b ∈ C, b ≠ z → T.degree b=2 ∧ T.neighborFinset b ⊆ (A.filter fun i => T.degree i ≠ 1)
  u : Fin t → Fin (k+1)
  mid : Fin t → Fin (k+1)
  l : Fin t → Fin (k+1)
  root : ∀ i, u i ∈ J
  arms : ∀ i, Arm T (u i) {mid i,l i} 2
  hood : ∀ i, T.neighborFinset (mid i)={l i,u i}
  only : ∀ i w, T.Adj (l i) w → w=mid i
  sep : ∀ i, Disjoint (J ∪ C) {mid i,l i}
  apart : ∀ i j, i ≠ j → Disjoint ({mid i,l i} : Finset _) {mid j,l j}
  rest : ∀ i ∉ J ∪ C, (∀ j, i ∉ ({mid j,l j} : Finset _)) →
    ∃ v ∈ J, ∀ w, T.Adj i w → w=v

set_option maxHeartbeats 5000000 in
theorem extract (ht : T.IsTree) (ka : k=2*a) (ac : A.card=a)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (zo : z ∉ A) (dz : T.degree z=3) (two : ∀ b ∉ A, b ≠ z → T.degree b ≤ 2)
    (eq : (univ.filter fun i => T.degree i=1).card+3=a) :
    ∃ r t, Nonempty (Frame T A z a r t) := by
  obtain ⟨bs,_,ls,_⟩ := sizes ht ka ac part zo dz two eq
  let L := A.filter fun i => T.degree i=1
  let D := L.filter fun i => ¬T.Adj i z
  let E := L.filter fun i => T.Adj i z
  let J := A \ D
  let B := Aᶜ.filter fun i => T.degree i ≠ 1
  have lim : E.card ≤ 2 := (branches ht (by omega) part zo dz).1
  have cnt : E.card + D.card = L.card := card_filter_add_card_filter_not (s:=L) _
  have ds : D ⊆ A := (filter_subset ..).trans (filter_subset ..)
  have sz : D.card + 6 + E.card = a := by unfold L at cnt;omega
  let e := (equivFinOfCardEq (show D.card=D.card from rfl)).symm
  let l : Fin D.card → Fin (k+1) := fun i => (e i).val
  have li : Injective l := Subtype.val_injective.comp e.injective
  have lm (i) : l i ∈ D := (e i).property
  have ld (i) : T.degree (l i)=1 := (mem_filter.mp (mem_filter.mp (lm i)).1).2
  have find (v) (m : v ∈ D) : ∃ i, l i=v := by
    obtain ⟨i,h⟩ := e.surjective ⟨v,m⟩
    exact ⟨i,congrArg Subtype.val h⟩
  have get (i) := peel ht (by omega) part two _ (mem_filter.mp (lm i)).2 (ds (lm i)) (ld i)
  choose mid ao rest using get
  choose u ua prop using rest
  have ai : Injective mid := by
    intro i t h
    have m := (T.mem_neighborFinset _ _).mpr (prop i).2.2.1.symm
    rw [h,(prop t).2.2.2.1,mem_insert,mem_singleton] at m
    exact li (m.resolve_right (fun q => (prop t).1 (q ▸ ld i)))
  have al (i t) : mid i ≠ l t := fun h => ao i (h.symm ▸ ds (lm t))
  have only (i w) (adj : T.Adj (l i) w) : w=mid i := by
    obtain ⟨_,_,h⟩ := degree_eq_one_iff_existsUnique_adj.mp (ld i)
    exact (h _ adj).trans (h _ (prop i).2.2.1).symm
  let M := univ.image mid
  have ms : M ⊆ B := by
    intro b m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨mem_compl.mpr (ao i),by rw [(prop i).2.1];decide⟩
  have mc : M.card = D.card := by rw [show M=univ.image mid from rfl,card_image_of_injective _ ai,card_univ,Fintype.card_fin]
  let C := B \ M
  have cs : C ⊆ Aᶜ := sdiff_subset.trans (filter_subset ..)
  have near (b) (out : b ∉ M) (v) (adj : T.Adj v b) : v ∉ D := by
    intro h
    obtain ⟨j,rfl⟩ := find v h
    exact out (mem_image.mpr ⟨j,mem_univ _,(only _ _ adj).symm⟩)
  refine ⟨E.card,D.card,⟨J,C,sdiff_subset,cs,?_,?_,?_,lim,sz,rfl,?_,u,mid,l,?_,
    fun i => (prop i).2.2.2.2,fun i => (prop i).2.2.2.1,only,?_,?_,?_⟩⟩
  · unfold J; rw [card_sdiff_of_subset ds]; omega
  · unfold C; rw [card_sdiff_of_subset ms];change B.card+2=a at bs; omega
  · refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_compl.mpr zo,by omega⟩,?_⟩
    intro h
    obtain ⟨i,_,he⟩ := mem_image.mp h
    have := (prop i).2.1
    rw [he] at this
    omega
  · intro b m ne
    have bo := mem_compl.mp (cs m)
    obtain ⟨bb,o⟩ := mem_sdiff.mp m
    obtain ⟨_,d⟩ := mem_filter.mp bb
    have inst : Nontrivial (Fin (k+1)) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
    obtain ⟨v,h⟩ := ht.connected.preconnected.exists_adj_of_nontrivial b
    have lo : 0 < T.degree b := by
      rw [← card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨v,(T.mem_neighborFinset _ _).mpr h⟩
    have := two b bo ne
    refine ⟨by omega,?_⟩
    intro x xm
    have g := ((T.mem_neighborFinset _ _).mp xm).symm
    have xa := (part _ _ g).mpr bo
    refine mem_filter.mpr ⟨xa,fun dx => near b o x g (mem_filter.mpr ⟨mem_filter.mpr ⟨xa,dx⟩,?_⟩)⟩
    intro xz
    obtain ⟨_,_,p⟩ := degree_eq_one_iff_existsUnique_adj.mp dx
    exact ne ((p _ g).trans (p _ xz).symm)
  · intro i
    exact mem_sdiff.mpr ⟨ua i,fun h => (prop i).1 (mem_filter.mp (mem_filter.mp h).1).2⟩
  · intro i
    rw [disjoint_insert_right,disjoint_singleton_right]
    constructor
    · intro m
      exact (mem_union.mp m).elim (fun q => ao i (mem_sdiff.mp q).1)
        (fun q => (mem_sdiff.mp q).2 (mem_image_of_mem _ (mem_univ i)))
    intro m
    exact (mem_union.mp m).elim (fun q => (mem_sdiff.mp q).2 (lm i))
      (fun q => mem_compl.mp (cs q) (ds (lm i)))
  · intro i j h
    simp [ai.eq_iff,li.eq_iff,Ne.symm h,al,Ne.symm (al i j)]
  intro i out away
  have io : i ∉ A := by
    intro h
    by_cases m : i ∈ D
    · obtain ⟨j,rfl⟩ := find i m
      exact away j (by simp)
    exact out (mem_union_left _ (mem_sdiff.mpr ⟨h,m⟩))
  have off : i ∉ M := by
    intro m
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    exact away j (by simp)
  have di : T.degree i=1 := by
    by_contra no
    exact out (mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_compl.mpr io,no⟩,off⟩))
  obtain ⟨v,h,p⟩ := degree_eq_one_iff_existsUnique_adj.mp di
  exact ⟨v,mem_sdiff.mpr ⟨(part _ _ h.symm).mpr io,near _ off _ h.symm⟩,p⟩
end LKS.Round88


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
namespace LKS.Round88
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}
variable {r t : ℕ} {X Y H Q F : Finset (Fin n)}
set_option maxHeartbeats 2400000 in
theorem connected (ht : T.IsTree) (b : Frame T A z a r t)
    (U : Finset (Fin (k+1))) (sub : U ⊆ b.J ∪ b.C) (ne : U.Nonempty)
    (closed : ∀ i ∈ U, ∀ w ∈ b.J ∪ b.C, T.Adj i w → w ∈ U) : U = b.J ∪ b.C := by
  let P (i : Fin (k+1)) := i ∈ U ∨
    (∃ j, b.u j ∈ U ∧ i ∈ ({b.mid j,b.l j} : Finset _)) ∨
    (i ∉ b.J ∪ b.C ∧ ∃ v ∈ U, ∀ w, T.Adj i w → w=v)
  have step (i w) (h : T.Adj i w) (m : P i) : P w := by
    rcases m with mi|⟨j,u,s⟩|⟨_,v,mv,d⟩
    · by_cases wk : w ∈ b.J ∪ b.C
      · exact .inl (closed i mi w wk h)
      by_cases hit : ∃ j, w ∈ ({b.mid j,b.l j} : Finset _)
      · obtain ⟨j,jw⟩ := hit
        refine .inr (.inl ⟨j,?_,jw⟩)
        have no := disjoint_left.mp (b.sep j) (sub mi)
        simp only [mem_insert,mem_singleton] at jw no
        rcases jw with rfl|rfl
        · have g := (T.mem_neighborFinset _ _).mpr h.symm
          rw [b.hood,mem_insert,mem_singleton] at g
          exact (g.resolve_left (fun e => no (.inr e))) ▸ mi
        exact (no (.inl (b.only _ _ h.symm))).elim
      push Not at hit
      obtain ⟨v,_,uniqv⟩ := b.rest w wk hit
      exact .inr (.inr ⟨wk,v,(uniqv _ h.symm) ▸ mi,uniqv⟩)
    · simp only [mem_insert,mem_singleton] at s
      rcases s with rfl|rfl
      · have g := (T.mem_neighborFinset _ _).mpr h
        rw [b.hood,mem_insert,mem_singleton] at g
        rcases g with g|g
        · exact .inr (.inl ⟨j,u,by simp [g]⟩)
        exact .inl (g.symm ▸ u)
      exact .inr (.inl ⟨j,u,by simp [b.only _ _ h]⟩)
    exact .inl ((d _ h).symm ▸ mv)
  have go {i j} (p : T.Walk i j) : P i → P j := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun m => ih (step _ _ h m)
  refine Subset.antisymm sub ?_
  intro w wk
  obtain ⟨i,m⟩ := ne
  obtain ⟨p⟩ := ht.connected i w
  rcases go p (.inl m) with h|⟨j,_,s⟩|⟨no,_⟩
  · exact h
  · exact (disjoint_left.mp (b.sep j) wk s).elim
  exact (no wk).elim

set_option maxHeartbeats 3200000 in
theorem grow (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (b : Frame T A z a r t) (dis : Disjoint X Y)
    (dx : ∀ x ∈ X, b.C.card ≤ degIn G Y x)
    (dy : ∀ y ∈ Y, b.J.card ≤ degIn G X y)
    {i : Fin (k+1)} {x : Fin n} (start : (i ∈ b.J ∧ x ∈ X) ∨ (i ∈ b.C ∧ x ∈ Y)) :
    ∃ p : Fin (k+1) → Fin (k+1), (∀ u v, T.Adj u v → p u=v ∨ p v=u) ∧
      (∀ u ∈ b.J ∪ b.C, p u ∈ b.J ∪ b.C) ∧
      ∃ f : PartEmb T G (b.J ∪ b.C), f.toFun i=x ∧
        (∀ u ∈ b.J, f.toFun u ∈ X) ∧ ∀ u ∈ b.C, f.toFun u ∈ Y := by
  obtain ⟨p,pr,par⟩ := OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut.parents ht i
  refine ⟨p,par,?_⟩
  have go (s : ℕ) : ∀ (U : Finset (Fin (k+1))) (f : PartEmb T G U),
      U.card+s = k+1 → i ∈ U → (∀ t ∈ U, p t ∈ U) → f.toFun i=x →
      (∀ t ∈ U, (t ∈ b.J ∧ f.toFun t ∈ X) ∨ (t ∈ b.C ∧ f.toFun t ∈ Y)) →
      (∀ u ∈ b.J ∪ b.C, p u ∈ b.J ∪ b.C) ∧
      ∃ f : PartEmb T G (b.J ∪ b.C), f.toFun i=x ∧
        (∀ u ∈ b.J, f.toFun u ∈ X) ∧ ∀ u ∈ b.C, f.toFun u ∈ Y := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro U f size ru parent val colors
      have uniq (u) (hu : u ∈ U) (w) (hw : w ∉ U) (adj : T.Adj w u) : p w = u :=
        (par _ _ adj).resolve_right (fun e => hw (e ▸ parent u hu))
      have xa (u) (hu : u ∈ U) (ux : f.toFun u ∈ X) : u ∈ b.J := by
        rcases colors u hu with h|h
        · exact h.1
        exact (disjoint_left.mp dis ux h.2).elim
      have yc (u) (hu : u ∈ U) (uy : f.toFun u ∈ Y) : u ∈ b.C := by
        rcases colors u hu with h|h
        · exact (disjoint_left.mp dis h.2 uy).elim
        exact h.1
      by_cases done : ∀ u ∈ U, ∀ w ∈ b.J ∪ b.C, T.Adj u w → w ∈ U
      · have su : U ⊆ b.J ∪ b.C := fun v h => (colors v h).elim
          (fun a => mem_union_left _ a.1) (fun a => mem_union_right _ a.1)
        have eq := connected ht b U su ⟨i,ru⟩ done
        subst U
        refine ⟨parent,f,val,?_,?_⟩
        · intro u m
          exact ((colors u (mem_union_left _ m)).resolve_right fun q => mem_compl.mp (b.csub q.1) (b.jsub m)).2
        intro u m
        exact ((colors u (mem_union_right _ m)).resolve_left fun q => mem_compl.mp (b.csub m) (b.jsub q.1)).2
      push Not at done
      obtain ⟨u,hu,w,wk,h,hw⟩ := done
      have pw := uniq _ hu _ hw h.symm
      have pick : ∃ v, v ∉ U.image f.toFun ∧ G.Adj v (f.toFun u) ∧
          ((w ∈ b.J ∧ v ∈ X) ∨ (w ∈ b.C ∧ v ∈ Y)) := by
        rcases colors _ hu with c|c
        · have out := (part _ _ h).mp (b.jsub c.1)
          have g := (mem_union.mp wk).resolve_left (fun m => out (b.jsub m))
          obtain ⟨v,vy,vu,e⟩ := Old73LKS.GrowCut.fresh (G:=G) (u:=u) f.toFun g hw yc (dx _ c.2)
          exact ⟨v,vu,e,.inr ⟨g,vy⟩⟩
        have wa := (part _ _ h.symm).mpr (mem_compl.mp (b.csub c.1))
        have g := (mem_union.mp wk).resolve_right (fun m => mem_compl.mp (b.csub m) wa)
        obtain ⟨v,vx,vu,e⟩ := Old73LKS.GrowCut.fresh (G:=G) (u:=u) f.toFun g hw xa (dy _ c.2)
        exact ⟨v,vu,e,.inl ⟨g,vx⟩⟩
      obtain ⟨v,vu,adj,zok⟩ := pick
      let g := f.extendOne hw vu (fun t m wt => by rw [← uniq _ m _ hw wt,pw]; exact adj)
      have b := card_le_univ (insert w U)
      rw [Fintype.card_fin,card_insert_of_notMem hw] at b
      apply ih (s-1) (by omega) (insert w U) g (by rw [card_insert_of_notMem hw]; omega)
        (mem_insert_of_mem ru)
      · intro t h
        rcases mem_insert.mp h with rfl|a'
        · exact mem_insert_of_mem (pw ▸ hu : p t ∈ U)
        exact mem_insert_of_mem (parent t a')
      · change (if i=w then v else f.toFun i)=x
        rw [if_neg (show i ≠ w from fun e => hw (e ▸ ru)),val]
      intro t h
      have z' : g.toFun t = if t = w then v else f.toFun t := rfl
      rw [z']
      rcases mem_insert.mp h with rfl|a'
      · rw [if_pos rfl]; exact zok
      rw [if_neg (show t ≠ w from fun e => hw (e ▸ a'))]
      exact colors t a'
  let f : PartEmb T G {i} := {
    toFun := fun _ => x
    injOn := by
      intro a h b g _
      exact (mem_singleton.mp h).trans (mem_singleton.mp g).symm
    mapAdj := by
      intro a h b g ab
      exact (ab.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)).elim }
  refine go k {i} f (by rw [card_singleton]; omega) (mem_singleton_self _) ?_ rfl ?_
  · intro t h
    rw [mem_singleton.mp h,pr]
    exact mem_singleton_self _
  intro t h
  rw [mem_singleton.mp h]
  exact start
end LKS.Round88


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
namespace LKS.Round88
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}
variable {r t : ℕ} {X Y H Q F : Finset (Fin n)}
open LKS.Round86 (low)

def Safe (a r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H X : Finset (Fin n)) :=
  ∀ R ⊆ H, R.card < a → ∀ x ∈ X, x ∈ shut70 G H R →
    (low G H x ∩ trap70 G H R).card + 2+r < a

set_option maxHeartbeats 2200000 in
theorem obstruction (eq : H ⊆ high G (2*a)) (sz : t+6+r=a)
    (qh : Q ⊆ H) (qc : Q.card=6+r) (fl : F ⊆ Hᶜ) (fc : F.card=4+r)
    {j : Fin t → Fin n} (qr : ∀ i, j i ∈ Q)
    (no : ¬ Pack69 G H (Q ∪ F) j) :
    ∃ D : Finset (Fin t), D.Nonempty ∧ ∃ R ⊆ H,
      R.card + (t-D.card) < a ∧ D.image j ⊆ shut70 G H R ∧
      ∀ x ∈ D.image j, a + (t-D.card) ≤ (low G H x ∩ trap70 G H R).card + 2+r := by
  obtain ⟨D,C,Z,s⟩ := (shortage69 j).mp no
  have h := clean80 s
  have bd := h.2.2.1
  let R := Q ∪ (Z \ Q)
  have box := cage80 qh fl qr h
  have rc : R.card ≤ Q.card+(Z \ Q).card := card_union_le _ _
  have dc := card_le_univ D
  rw [Fintype.card_fin] at dc
  refine ⟨D,card_pos.mp (by omega),R,box.subHigh,by omega,box.shut,?_⟩
  intro x im
  have deg : 2*a+1 ≤ R.card + (low G H x).card := by
    obtain ⟨u,v⟩ := mem_filter.mp (box.shut im)
    have h := (mem_filter.mp (eq (box.subHigh u))).2
    have g : degIn G H x + 1 ≤ R.card := grp69 _ u v
    have d := LKS.Nine.splitDegree G H x
    change _ ≤ _ + degIn G Hᶜ x
    omega
  have up : low G H x ⊆ (F ∪ (C \ F)) ∪ (low G H x ∩ trap70 G H R) := by
    intro y ym
    rcases mem_union.mp (box.near _ im ym) with l|l
    · exact mem_union_left _ l
    exact mem_union_right _ (mem_inter.mpr ⟨ym,l⟩)
  have c := (card_le_card up).trans (card_union_le ..)
  have b := card_union_le F (C \ F)
  omega

set_option maxHeartbeats 3000000 in
theorem graft (ka : k=2*a) (eq : H ⊆ high G (2*a))
    (b : Frame T A z a r t) (p : Fin (k+1) → Fin (k+1))
    (par : ∀ i j, T.Adj i j → p i=j ∨ p j=i)
    (up : ∀ i ∈ b.J ∪ b.C, p i ∈ b.J ∪ b.C) (f : PartEmb T G (b.J ∪ b.C))
    (hi : ∀ u ∈ b.J, f.toFun u ∈ H)
    (pack : Pack69 G H ((b.J ∪ b.C).image f.toFun) (f.toFun ∘ b.u)) :
    Nonempty (T.Copy G) := by
  obtain ⟨c,d,ci,di,go⟩ := pack
  have hg (i) (m : i ∈ H) : k ≤ G.degree i := by
    rw [ka]
    exact (mem_filter.mp (eq m)).2
  refine graft69 par hg b.u (fun j => {b.mid j,b.l j}) univ (fun i _ => b.arms i)
    (fun i _ j _ => b.apart i j) up f (fun i _ => mem_union_left _ (b.root i))
    (fun i _ => b.sep i) ?_ c d ci di (fun i _ => go i)
  intro i m h
  obtain ⟨v,g,l⟩ := b.rest i m (fun j => h j (mem_univ _))
  exact ⟨v,mem_union_left _ g,hi _ g,l⟩

set_option maxHeartbeats 3400000 in
theorem build (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (b : Frame T A z a r t) (ka : k=2*a) (eq : H=high G (2*a))
    (xh : X ⊆ H) (yl : Y ⊆ Hᶜ) (yn : Y.Nonempty)
    (dx : ∀ x ∈ X, 4+r ≤ degIn G Y x) (dy : ∀ y ∈ Y, 6+r ≤ degIn G X y)
    (safe : t=0 ∨ Safe a r G H X) : Nonempty (T.Copy G) := by
  obtain ⟨y,ym⟩ := yn
  have dis : Disjoint X Y := disjoint_left.mpr fun _ m l => mem_compl.mp (yl l) (xh m)
  obtain ⟨p,par,up,f,_,fj,fc⟩ := grow ht part b dis (b.cc.symm ▸ dx) (b.jc.symm ▸ dy)
    (i:=z) (x:=y) (.inr ⟨b.special,ym⟩)
  apply graft ka (le_of_eq eq) b p par up f (fun i m => xh (fj i m))
  rw [image_union]
  let Q := b.J.image f.toFun
  let F := b.C.image f.toFun
  have qc : Q.card=6+r := (card_image_of_injOn (f:=f.toFun) (s:=b.J)
    (fun _ m _ l => f.injOn (mem_union_left _ m) (mem_union_left _ l))).trans b.jc
  have cc : F.card=4+r := (card_image_of_injOn (f:=f.toFun) (s:=b.C)
    (fun _ m _ l => f.injOn (mem_union_right _ m) (mem_union_right _ l))).trans b.cc
  have qx : Q ⊆ X := image_subset_iff.mpr fj
  have fl : F ⊆ Hᶜ := (image_subset_iff.mpr fc).trans yl
  have qr (i) : (f.toFun ∘ b.u) i ∈ Q := mem_image_of_mem _ (b.root i)
  by_contra no
  obtain ⟨D,⟨i,m⟩,R,rh,rc,sh,many⟩ := obstruction (le_of_eq eq) b.total (qx.trans xh) qc fl cc qr no
  have im := mem_image_of_mem (f.toFun ∘ b.u) m
  have g := many _ im
  rcases safe with h|h
  · have := i.isLt;omega
  have := h R rh (by omega) _ (qx (qr i)) (sh im)
  omega
end LKS.Round88


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
namespace LKS.Round88
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}
variable {r t : ℕ} {X Y H Q F : Finset (Fin n)}
open LKS.Round86 (low)
open LKS.Uniform (Label mark debits)
variable {B : Finset (Fin n)} {g : Label n}
variable {m : ℕ}
def flagged (t : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (g : Label n) (u y : Fin n) :=
  mark G H g u y ∧ degIn G H y ≤ t+1

structure Ledger (t m : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) (g : Label n) : Prop where
  sub : B ⊆ H
  labels : ∀ u ∈ B, u ∈ shut70 G H (g u) ∧ (g u).card ≤ t+3 ∧
    m ≤ (Hᶜ.filter (flagged t G H g u)).card
set_option maxHeartbeats 3800000 in
theorem ledger (t m : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :
    ∃ B g, Ledger t m G H B g ∧
      ∀ R ⊆ H, R.card ≤ t+3 → 
        ∀ u ∈ shut70 G H R \ B, m ≤ ((low G H u ∩ trap70 G H R).filter (fun y => degIn G H y ≤ t+1)).card →
          False := by
  let S := H.powerset.filter fun B => ∃ g, Ledger t m G H B g
  have nil : ∅ ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ => ∅,empty_subset _,by simp⟩

  obtain ⟨B,mb,maxi⟩ := exists_max_image S card ⟨_,nil⟩
  obtain ⟨_,g,bk⟩ := mem_filter.mp mb
  refine ⟨B,g,bk,?_⟩
  intro R rh rc u um many
  obtain ⟨ur,out⟩ := mem_sdiff.mp um

  let g' := update g u R
  have sub : insert u B ⊆ H := insert_subset (rh (mem_filter.mp ur).1) bk.sub
  have nb : Ledger t m G H (insert u B) g' := by
    refine ⟨sub,?_⟩
    · intro v vm
      by_cases e : v=u
      · subst v
        have e : g' u=R := update_self ..
        rw [e]
        refine ⟨ur,rc,many.trans (card_le_card ?_)⟩
        intro y ym
        obtain ⟨l,s⟩ := mem_inter.mp (mem_filter.mp ym).1
        exact mem_filter.mpr ⟨(zone69.mp l).2,⟨(zone69.mp l).1,e.symm ▸ (mem_filter.mp s).2⟩,(mem_filter.mp ym).2⟩
      have o := bk.labels v ((mem_insert.mp vm).resolve_left e)
      have ee : flagged t G H g' v=flagged t G H g v := by ext; simp [flagged,mark,g',e]
      rw [ee,show g' v=g v from update_of_ne e ..]
      exact o
  have l := maxi (insert u B) (mem_filter.mpr ⟨mem_powerset.mpr sub,g',nb⟩)
  rw [card_insert_of_notMem out] at l
  omega

set_option maxHeartbeats 4200000 in
theorem weight (ht : 1 ≤ t) (bk : Ledger t m G H B g) (xx : X=H \ B)
    (med : Hᶜ.card ≤ H.card)
    (cap : (t+2)*H.card ≤ ∑ y ∈ Hᶜ, min (t+3) (degIn G H y)) :
    2*m*((t-1)*B.card + ∑ u ∈ B, degIn G X u) ≤ (t+1)*(t+1)*H.card := by
  let A (u : Fin n) := Hᶜ.filter (flagged t G H g u)
  let fee (y : Fin n) := 2*(t+1)-degIn G B y
  have each (u) (mu : u ∈ B) : m*((t-1)+degIn G X u) ≤ ∑ y ∈ A u, fee y := by
    obtain ⟨sh,sz,l⟩ := bk.labels u mu
    apply (Nat.mul_le_mul_right _ l).trans
    change (A u).card * _ ≤ _
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro y ym
    have q := (mem_filter.mp ym).2.1.2
    have s : zone62 G B y ⊆ g u := (inter_subset_inter (Subset.refl _) bk.sub).trans q
    have r : zone62 G X u ⊆ g u := (inter_subset_inter (Subset.refl _) (xx.symm ▸ sdiff_subset : X ⊆ H)).trans (mem_filter.mp sh).2
    have dis : Disjoint X B := xx.symm ▸ sdiff_disjoint
    have d : Disjoint (zone62 G B y) (zone62 G X u) :=
      dis.symm.mono inter_subset_right inter_subset_right
    have p := card_le_card (union_subset s r)
    rw [card_union_of_disjoint d] at p
    change degIn G B y + degIn G X u ≤ _ at p
    unfold fee
    omega
  have score := sum_le_sum each
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_comm B.card] at score
  have col : 2*(∑ u ∈ B, ∑ y ∈ A u, fee y) +
      (t+1)*(t+1)*(∑ y ∈ Hᶜ, min (t+3) (degIn G H y)) ≤ (t+1)*(t+1)*(t+3)*Hᶜ.card := by
    unfold A
    simp_rw [sum_filter]
    rw [sum_comm,mul_sum,mul_sum,←sum_add_distrib,
      show (t+1)*(t+1)*(t+3)*Hᶜ.card=∑ _ ∈ Hᶜ,(t+1)*(t+1)*(t+3) by simp [mul_comm]]
    apply sum_le_sum
    intro y _
    rw [←sum_filter,sum_const,smul_eq_mul]
    change 2*(((B.filter (fun u => flagged t G H g u y))).card * fee y) + _ ≤ _
    by_cases e : ((B.filter (fun u => flagged t G H g u y))).Nonempty
    · obtain ⟨u,m⟩ := e
      obtain ⟨_,_,p⟩ := mem_filter.mp m
      have hi : degIn G H y ≤ t+1 := p
      have q : (B.filter (fun u => flagged t G H g u y)) ⊆ G.neighborFinset y ∩ B := by
        intro v vm
        obtain ⟨l,⟨h,_⟩,_⟩ := mem_filter.mp vm
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,l⟩
      have l : ((B.filter (fun u => flagged t G H g u y))).card ≤ degIn G B y := card_le_card q
      have j : degIn G B y ≤ degIn G H y := card_le_card (inter_subset_inter (Subset.refl _) bk.sub)
      have sq : degIn G B y * fee y ≤ (t+1)*(t+1) := by
        have he : fee y + degIn G B y = 2*(t+1) := by unfold fee;omega
        nlinarith [congrArg (fun v => degIn G B y * v) he, sq_nonneg ((t:ℤ)+1-degIn G B y)]
      nlinarith only [(Nat.mul_le_mul_right (fee y) l).trans sq,
        Nat.mul_le_mul_left ((t+1)*(t+1)) (show min (t+3) (degIn G H y) ≤ t+1 by omega)]
    rw [not_nonempty_iff_eq_empty.mp e,card_empty,zero_mul,mul_zero,zero_add]
    exact Nat.mul_le_mul_left _ (min_le_left ..)
  nlinarith only [score,col,Nat.mul_le_mul_left ((t+1)*(t+1)) cap,Nat.mul_le_mul_left ((t+1)*(t+1)*(t+3)) med]
end LKS.Round88


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
namespace LKS.Round88
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}
variable {r t : ℕ} {X Y H Q F : Finset (Fin n)}
open LKS.Round86 (low)
open LKS.Uniform (Label mark debits)
variable {B : Finset (Fin n)} {g : Label n}
variable {m d : ℕ}
set_option maxHeartbeats 3200000 in
theorem density (hp : 0<H.card) (med : Hᶜ.card ≤ H.card) (hd : 4 ≤ d)
    (price : (d+1)*(d+1)+2*m*(6+2*r) ≤ 2*m*d)
    (cap : ∀ S ⊆ H, (d+2)*S.card ≤ (∑ y ∈ Hᶜ, min (d+3) (degIn G S y)) +
      ∑ x ∈ S, degIn G (H \ S) x) :
    ∃ X ⊆ H, ∃ Y ⊆ Hᶜ, Y.Nonempty ∧ (∀ x ∈ X, 4+r ≤ degIn G Y x) ∧
      (∀ y ∈ Y, 6+r ≤ degIn G X y) ∧
      ∀ R ⊆ H, R.card ≤ d+3 → ∀ u ∈ X, u ∈ shut70 G H R →
        ((low G H u ∩ trap70 G H R).filter (fun y => degIn G H y ≤ d+1)).card < m := by
  obtain ⟨B,g,bk,clear⟩ := ledger d m G H
  let S := H \ B
  have ss : S ⊆ H := sdiff_subset
  have full : (d+2)*H.card ≤ ∑ y ∈ Hᶜ, min (d+3) (degIn G H y) := by
    simpa [degIn] using cap H Subset.rfl
  have lm : 0<Hᶜ.card := by
    by_contra! h
    rw [card_eq_zero.mp (by omega : Hᶜ.card=0),sum_empty] at full
    exact (Nat.not_le_of_gt (by positivity)) full
  have hm : 0 < m := by by_contra! no;rw [show m=0 by omega] at price; nlinarith
  have c := weight (by omega) bk (show S=H \ B from rfl) med full
  have lim : (d-1)*B.card + (∑ u ∈ B, degIn G S u) + (6+2*r)*H.card ≤ d*H.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2*m by omega)
    nlinarith only [c,Nat.mul_le_mul_right H.card price]
  have e := cap S ss
  rw [show H \ S=B from Finset.sdiff_sdiff_eq_self bk.sub,sum_degIn_comm G S B] at e
  have le := sum_le_sum (s:=Hᶜ) (fun y _ => min_le_right (d+3) (degIn G S y))
  rw [sum_degIn_comm G Hᶜ S] at le
  have f : S.card+B.card=H.card := card_sdiff_add_card_eq_card bk.sub
  have big : (3+r)*S.card+(5+r)*Hᶜ.card ≤ ∑ x ∈ S, degIn G Hᶜ x := by
    nlinarith only [lim,e,le,Nat.mul_le_mul_left (5+r) med,
      congrArg (fun z => (d+2)*z) f,congrArg (fun z => (3+r)*z) f,
      congrArg (fun z => z*B.card) (Nat.sub_add_cancel (show 1 ≤ d by omega)),
      Nat.zero_le (r*B.card)]
  have rect : (∑ x ∈ S, degIn G Hᶜ x) ≤ S.card * Hᶜ.card := Old73LKS.Peel.rectangle G S Hᶜ
  have p : 5+r ≤ S.card := Nat.le_of_mul_le_mul_right
    ((Nat.le_add_left _ _).trans (big.trans rect)) lm
  have q : 3+r ≤ Hᶜ.card := Nat.le_of_mul_le_mul_right
    ((Nat.le_add_right _ _).trans (big.trans (rect.trans (mul_comm ..).le))) (by omega)
  obtain ⟨U,us,V,vl,_,vn,du,dv⟩ := Old73LKS.Peel.core G (5+r) (3+r) S Hᶜ p q
    (lt_of_le_of_lt big (Nat.lt_add_of_pos_right (by positivity)))
  refine ⟨U,us.trans ss,V,vl,vn,?_,?_,?_⟩
  · intro x h
    exact (show 4+r=3+r+1 by omega).symm ▸ Nat.succ_le_of_lt (du x h)
  · intro y h
    exact (show 6+r=5+r+1 by omega).symm ▸ Nat.succ_le_of_lt (dv y h)
  intro R rh rc u um sh
  exact lt_of_not_ge (clear R rh rc u (mem_sdiff.mpr ⟨sh,(mem_sdiff.mp (us um)).2⟩))

theorem thresholds (hr : r ≤ 2)
    (sz : 13+4*r+2*(r/2) ≤ d) :
    (d+1)*(d+1)+2*(d+2-r)*(6+2*r) ≤ 2*(d+2-r)*d := by
  have hr0 : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases hr0 with rfl|rfl|rfl <;> norm_num at * <;> nlinarith

end LKS.Round88


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
namespace LKS.Round88
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}
variable {r t : ℕ} {X Y H Q F : Finset (Fin n)}
open LKS.Round86 (low)
open LKS.Uniform (Label mark debits)
variable {B : Finset (Fin n)} {g : Label n}
variable {m d : ℕ}
noncomputable def hot (a : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H R : Finset (Fin n)) (x : Fin n) :=
  (low G H x ∩ trap70 G H R).filter (fun y => a ≤ degIn G H y + 2)

set_option maxHeartbeats 3200000 in
theorem residual (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (b : Frame T A z a r t) (ka : k=2*a) (eq : H=high G (2*a))
    (xh : X ⊆ H) (yl : Y ⊆ Hᶜ) (yn : Y.Nonempty)
    (dx : ∀ x ∈ X, 4+r ≤ degIn G Y x) (dy : ∀ y ∈ Y, 6+r ≤ degIn G X y)
    (hm : m+2+r ≤ a)
    (clear : ∀ R ⊆ H, R.card < a → ∀ u ∈ X, u ∈ shut70 G H R →
      ((low G H u ∩ trap70 G H R).filter (fun y => degIn G H y + 2 < a)).card < m)
    (bad : ¬ Nonempty (T.Copy G)) :
    ∃ f : PartEmb T G (b.J ∪ b.C), (∀ u ∈ b.J, f.toFun u ∈ X) ∧
      (∀ u ∈ b.C, f.toFun u ∈ Y) ∧ ∃ D : Finset (Fin t), D.Nonempty ∧
      ∃ R ⊆ H, R.card + (t-D.card) < a ∧ a ≤ R.card+2 ∧ t ≤ D.card+1 ∧
        ∀ i ∈ D, f.toFun (b.u i) ∈ shut70 G H R ∧
          a + (t-D.card) < (hot a G H R (f.toFun (b.u i))).card + m + 2 + r := by
  obtain ⟨y,ym⟩ := yn
  have dis : Disjoint X Y := disjoint_left.mpr fun _ h l => mem_compl.mp (yl l) (xh h)
  obtain ⟨p,par,up,f,_,fj,fc⟩ := grow ht part b dis (b.cc.symm ▸ dx) (b.jc.symm ▸ dy)
    (i:=z) (x:=y) (.inr ⟨b.special,ym⟩)
  have no := mt (graft ka (le_of_eq eq) b p par up f (fun i h => xh (fj i h))) bad
  rw [image_union] at no
  let Q := b.J.image f.toFun
  let F := b.C.image f.toFun
  have qc : Q.card=6+r := (card_image_of_injOn (f:=f.toFun) (s:=b.J)
    (fun _ m _ l => f.injOn (mem_union_left _ m) (mem_union_left _ l))).trans b.jc
  have cc : F.card=4+r := (card_image_of_injOn (f:=f.toFun) (s:=b.C)
    (fun _ m _ l => f.injOn (mem_union_right _ m) (mem_union_right _ l))).trans b.cc
  have qx : Q ⊆ X := image_subset_iff.mpr fj
  have fl : F ⊆ Hᶜ := (image_subset_iff.mpr fc).trans yl
  have qr (i) : (f.toFun ∘ b.u) i ∈ Q := mem_image_of_mem _ (b.root i)
  obtain ⟨D,ne,R,rh,rc,sh,many⟩ := obstruction (le_of_eq eq) b.total (qx.trans xh) qc fl cc qr no
  have step (i) (di : i ∈ D) : f.toFun (b.u i) ∈ shut70 G H R ∧
      a + (t-D.card) < (hot a G H R (f.toFun (b.u i))).card + m + 2+r := by
    have im := mem_image_of_mem (f.toFun ∘ b.u) di
    have h := many _ im
    have c := clear R rh (by omega) _ (qx (qr i)) (sh im)
    refine ⟨sh im,?_⟩
    simp only [comp_apply] at h c
    let L := low G H (f.toFun (b.u i)) ∩ trap70 G H R
    have add := card_filter_add_card_filter_not (s:=L) (fun y => a ≤ degIn G H y + 2)
    simp only [not_le] at add
    unfold L at add
    unfold hot
    omega
  obtain ⟨i,di⟩ := ne
  have h := (step i di).2
  obtain ⟨w,mw⟩ := card_pos.mp (show 0<(hot a G H R (f.toFun (b.u i))).card by omega)
  obtain ⟨l,v⟩ := mem_filter.mp mw
  have u : degIn G H w ≤ R.card := card_le_card (mem_filter.mp (mem_inter.mp l).2).2
  exact ⟨f,fj,fc,D,⟨i,di⟩,R,rh,rc,by omega,by omega,step⟩

def Cluster (a r m : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :=
  ∃ R ⊆ H, R.card < a ∧ a ≤ R.card+2 ∧ ∃ x ∈ shut70 G H R,
    a < (hot a G H R x).card + m + 2+r

set_option maxHeartbeats 3400000 in
theorem concentrate (hn : 0 < n) (med : n ≤ 2*H.card)
    (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (b : Frame T A z a r t) (ka : k=2*a) (eq : H=high G (2*a))
    (ac : A.card=a) (many : a-3 ≤ (univ.filter fun i => T.degree i=1).card)
    (ha : 8 ≤ a) (hm : m+2+r ≤ a)
    (price : (a-3)*(a-3)+2*m*(6+2*r) ≤ 2*m*(a-4))
    (bad : ¬ Nonempty (T.Copy G)) : Cluster a r m G H := by
  have e := card_add_card_compl A
  rw [Fintype.card_fin] at e
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at host
  have hi (i) (h : i ∈ H) : 2*a ≤ G.degree i := (mem_filter.mp (eq ▸ h : i ∈ high G (2*a))).2
  have cap (S : Finset (Fin n)) (s : S ⊆ H) :
      (a-4+2)*S.card ≤ (∑ y ∈ Hᶜ, min (a-4+3) (degIn G S y)) + ∑ x ∈ S, degIn G (H \ S) x := by
    rw [show a-4+2=a-2 by omega,show a-4+3=a-1 by omega]
    apply clipAll77 ha hi _ s
    intro Y ys
    have h : H=high G k := ka.symm ▸ eq
    have q := rectangle69 hn ht h med part (by omega) (by omega) (by omega) bad s ys
    rwa [ac,show Aᶜ.card=a+1 by omega] at q
  rw [show a-3=a-4+1 by omega] at price
  obtain ⟨X,xh,Y,yl,yn,dx,dy,cl⟩ := density (by omega) (by omega) (by omega) price cap
  have clear (R) (rh : R ⊆ H) (rc : R.card < a) (u) (um : u ∈ X) (sh : u ∈ shut70 G H R) :
      ((low G H u ∩ trap70 G H R).filter (fun y => degIn G H y + 2 < a)).card < m := by
    apply lt_of_le_of_lt _ (cl R rh (by omega) u um sh)
    apply card_le_card
    intro y ym
    exact mem_filter.mpr ⟨(mem_filter.mp ym).1,by have := (mem_filter.mp ym).2;omega⟩
  obtain ⟨f,_,_,D,⟨i,di⟩,R,rh,rc,ra,_,all⟩ :=
    residual ht part b ka eq xh yl yn dx dy hm clear bad
  obtain ⟨sh,h⟩ := all i di
  exact ⟨R,rh,by omega,ra,_,sh,by omega⟩
end LKS.Round88


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
namespace LKS.Round88
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}
variable {r t : ℕ} {X Y H Q F : Finset (Fin n)}
open LKS.Round86 (low)
open LKS.Uniform (Label mark debits)
variable {B : Finset (Fin n)} {g : Label n}
variable {m d : ℕ}
variable {s : ℕ}

def DenseBlock (a s : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :=
  ∃ U ⊆ H, ∃ V ⊆ Hᶜ, a ≤ U.card+s+1 ∧ V.card=s ∧
    (∀ y ∈ V, a ≤ degIn G H y+2 ∧ degIn G H y < a) ∧
    (∀ x ∈ U, ∀ y ∈ V, G.Adj x y)

theorem block (c : Cluster a r m G H) (hs : 0<s) (sm : s+m+1+r ≤ a) :
    DenseBlock a s G H := by
  obtain ⟨R,rh,rc,ra,x,_,many⟩ := c
  obtain ⟨V,vh,vc⟩ := exists_subset_card_eq (s:=hot a G H R x) (n:=s) (by omega)
  have sub (y) (h : y ∈ V) : zone62 G H y ⊆ R :=
    (mem_filter.mp (mem_inter.mp (mem_filter.mp (vh h)).1).2).2
  have deg (y) (h : y ∈ V) : a ≤ degIn G H y+2 ∧ degIn G H y < a :=
    ⟨(mem_filter.mp (vh h)).2,lt_of_le_of_lt (card_le_card (sub y h)) rc⟩
  let D (y : Fin n) := R \ zone62 G H y
  have dc (y) (h : y ∈ V) : (D y).card ≤ R.card+2-a := by
    have q : (D y).card + degIn G H y = R.card := card_sdiff_add_card_eq_card (sub _ h)
    have := (deg y h).1
    omega
  let W := V.biUnion D
  have wc : W.card ≤ s*(R.card+2-a) := by
    rw [←vc,←smul_eq_mul,←sum_const]
    exact card_biUnion_le.trans (sum_le_sum dc)
  refine ⟨R \ W,sdiff_subset.trans rh,V,?_,?_,vc,deg,?_⟩
  · intro y h
    exact (mem_filter.mp (mem_inter.mp (mem_filter.mp (vh h)).1).2).1
  · have lo : R.card ≤ (R \ W).card + W.card := by rw [card_sdiff_add_card];exact card_le_card subset_union_left
    by_cases h : R.card+2=a
    · rw [h,Nat.sub_self,mul_zero] at wc;omega
    rw [show R.card+2-a=1 by omega,mul_one] at wc
    omega
  intro u um v vm
  obtain ⟨ur,uw⟩ := mem_sdiff.mp um
  have ad : u ∈ zone62 G H v := by
    by_contra no
    exact uw (mem_biUnion.mpr ⟨v,vm,mem_sdiff.mpr ⟨ur,no⟩⟩)
  exact (zone69.mp ad).1.symm

set_option maxHeartbeats 2400000 in
theorem oneTripleOr (hn : 0 < n) (med : n ≤ 2*H.card)
    (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (ka : k=2*a) (eq : H=high G (2*a)) (ac : A.card=a)
    (zo : z ∉ A) (dz : T.degree z=3) (two : ∀ y ∉ A, y ≠ z → T.degree y ≤ 2)
    (many : a-3 ≤ (univ.filter fun i => T.degree i=1).card)
    (bad : ¬ Nonempty (T.Copy G)) :
    (univ.filter fun i => T.degree i=1).card+3=a ∧
    ∃ r t, Nonempty (Frame T A z a r t) ∧
      (∀ m, 8 ≤ a → m+2+r ≤ a → (a-3)*(a-3)+2*m*(6+2*r) ≤ 2*m*(a-4) → Cluster a r m G H) ∧
      (17+4*r+2*(r/2) ≤ a → Cluster a r (a-2-r) G H) := by
  have mm : n ≤ 2*(high G k).card := by rw [ka,←eq];exact med
  have le := tight hn mm ht ac part many bad
  obtain ⟨r,t,⟨b⟩⟩ := extract ht ka ac part zo dz two le
  have aux (m) (h : 8 ≤ a) (l : m+2+r ≤ a)
      (p : (a-3)*(a-3)+2*m*(6+2*r) ≤ 2*m*(a-4)) :=
    concentrate hn med ht part b ka eq ac many h l p bad
  refine ⟨le,r,t,⟨b⟩,aux,?_⟩
  intro big
  have hr := b.bound
  apply aux _ (by omega) (by omega)
  have g := thresholds (d:=a-4) hr (by omega)
  rwa [show a-4+1=a-3 by omega,show a-4+2=a-2 by omega] at g

theorem excessReduction (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree)
    (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (excess : (∑ y ∈ Aᶜ, (T.degree y - 2)) ≤ 1)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (bad : ¬ Nonempty (T.Copy G)) :
    6 ≤ a ∧ (univ.filter fun i => T.degree i=1).card+3=a ∧
    ∀ s, 0<s → s+3 ≤ a → 8 ≤ a →
      (a-3)*(a-3)+20*(a-3-s) ≤ 2*(a-3-s)*(a-4) →
      DenseBlock a s G (high G (2*a)) := by
  rcases dichotomy excess with two|⟨v,vo,dv,two⟩
  · exact (bad (LKS.Round87.p248 G T A hn med ac ht part two many)).elim
  obtain ⟨le,r,t,⟨b⟩,cl,_⟩ := oneTripleOr hn med ht part rfl rfl ac vo dv two many bad
  have hr := b.bound
  have ha := b.total
  refine ⟨by omega,le,?_⟩
  intro s pos sz large pr
  apply block (cl (a-3-s) large (by omega) ?_) pos (by omega)
  nlinarith only [pr,Nat.mul_le_mul_left (2*(a-3-s)) (show 6+2*r ≤ 10 by omega)]

theorem excessSparse (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree)
    (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (excess : (∑ y ∈ Aᶜ, (T.degree y - 2)) ≤ 1)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (range : a ≤ 5 ∨ 28 ≤ a ∧ ¬ DenseBlock a 2 G (high G (2*a))) :
    Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨lo,_,all⟩ := excessReduction G T A hn med ac ht part excess many fail
  rcases range with h|⟨h,no⟩
  · omega
  apply no (all 2 (by decide) (by omega) (by omega) ?_)
  rw [show a-3-2=a-5 by omega]
  nlinarith [Nat.sub_add_cancel (show 3 ≤ a by omega),Nat.sub_add_cancel (show 4 ≤ a by omega),
    Nat.sub_add_cancel (show 5 ≤ a by omega), Nat.mul_le_mul (show 28 ≤ a by omega) (show 28 ≤ a by omega),
    sq_nonneg ((a:ℤ)-28)]

end LKS.Round88


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
namespace LKS.Round88
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}
variable {r t : ℕ} {X Y H Q F : Finset (Fin n)}
open LKS.Round86 (low)
open LKS.Uniform (Label mark debits)
variable {B : Finset (Fin n)} {g : Label n}
variable {m d : ℕ}

theorem safeNear (sub : H ⊆ high G (2*a)) (hc : H.card=a)
    (size : n+2+r ≤ 3*a) : Safe a r G H H := by
  intro R _ rc x _ _
  obtain ⟨v,m,o⟩ := exists_mem_notMem_of_card_lt_card (show R.card < H.card by omega)
  let L := low G H x ∩ trap70 G H R
  have dis : Disjoint (insert v (G.neighborFinset v)) L := by
    refine disjoint_left.mpr ?_
    intro u um h
    obtain ⟨l,t⟩ := mem_filter.mp (mem_inter.mp h).2
    rcases mem_insert.mp um with rfl|g
    · exact mem_compl.mp l m
    exact o (t (zone69.mpr ⟨((G.mem_neighborFinset _ _).mp g).symm,m⟩))
  have c := card_le_univ (insert v (G.neighborFinset v) ∪ L)
  rw [card_union_of_disjoint dis,card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,Fintype.card_fin] at c
  have := (mem_filter.mp (sub m)).2
  change L.card+2+r < a
  omega

theorem pairNear (sub : H ⊆ high G (2*a)) (hc : H.card=a)
    (size : n+2+r ≤ 3*a) {u v} (um : u ∈ H) (vm : v ∈ H) :
    4+r ≤ (zone62 G Hᶜ u ∩ zone62 G Hᶜ v).card := by
  have row (x) (m : x ∈ H) : a+1 ≤ (zone62 G Hᶜ x).card := by
    have := grp69 (G:=G) (H:=H) H m inter_subset_right
    have hi := (mem_filter.mp (sub m)).2
    have := LKS.Nine.splitDegree G H x
    change a+1 ≤ degIn G Hᶜ x
    omega
  have sum := card_union_add_card_inter (zone62 G Hᶜ u) (zone62 G Hᶜ v)
  have c := card_le_card (show zone62 G Hᶜ u ∪ zone62 G Hᶜ v ⊆ Hᶜ from
    union_subset inter_subset_right inter_subset_right)
  have l := card_add_card_compl H
  rw [Fintype.card_fin] at l
  have := row u um
  have := row v vm
  omega

theorem pinNear (sub : H ⊆ high G (2*a)) (hc : H.card=a)
    (size : n+2+r ≤ 3*a) (ha : 6 ≤ a) : ∃ y ∈ Hᶜ, 3 ≤ degIn G H y := by
  by_contra! no
  have up := sum_le_card_nsmul Hᶜ (degIn G H) 2 (fun y h => Nat.le_of_lt_succ (no y h))
  rw [smul_eq_mul,sum_degIn_comm] at up
  have lo (x) (m : x ∈ H) : a+1 ≤ degIn G Hᶜ x := by
    have := grp69 (G:=G) (H:=H) H m inter_subset_right
    have hi := (mem_filter.mp (sub m)).2
    have := LKS.Nine.splitDegree G H x
    omega
  have s := sum_le_sum lo
  rw [sum_const,smul_eq_mul,hc] at s
  have l := card_add_card_compl H
  rw [Fintype.card_fin] at l
  nlinarith

set_option maxHeartbeats 3000000 in
theorem placeNear (b : Frame T A z a r t) (dz : T.degree z=3)
    (sub : H ⊆ high G (2*a)) (hc : H.card=a) (size : n+2+r ≤ 3*a) :
    ∃ f : Fin (k+1) → Fin n, Set.InjOn f b.J ∧ (∀ i ∈ b.J, f i ∈ H) ∧
      ∃ g : Fin (k+1) → Fin n, Set.InjOn g b.C ∧ (∀ i ∈ b.C, g i ∈ Hᶜ) ∧
        ∀ i ∈ b.C, ∀ u ∈ b.J, T.Adj i u → G.Adj (g i) (f u) := by
  have sz := b.total
  obtain ⟨y,ym,hi⟩ := pinNear sub hc size (by omega)
  let L (i : ↥b.J) := if T.Adj z i.val then zone62 G H y else H
  have hall (S : Finset ↥b.J) : S.card ≤ (S.biUnion L).card := by
    by_cases h : ∃ i ∈ S, ¬T.Adj z i.val
    · obtain ⟨i,m,u⟩ := h
      have s := card_le_univ S
      rw [Fintype.card_coe,b.jc] at s
      have h' : H ⊆ S.biUnion L := fun v vH => mem_biUnion.mpr ⟨i,m,by simp [L,u,vH]⟩
      exact le_trans (by omega) (card_le_card h')
    push Not at h
    by_cases ne : S.Nonempty
    · obtain ⟨i,m⟩ := ne
      have q : S.image Subtype.val ⊆ T.neighborFinset z := by
        intro u um
        obtain ⟨j,jm,rfl⟩ := mem_image.mp um
        exact (T.mem_neighborFinset _ _).mpr (h j jm)
      have e := card_le_card q
      rw [card_image_of_injective _ Subtype.val_injective,card_neighborFinset_eq_degree,dz] at e
      have h' : zone62 G H y ⊆ S.biUnion L := fun v vH => mem_biUnion.mpr ⟨i,m,by simp [L,h i m,vH]⟩
      exact e.trans (hi.trans (card_le_card h'))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨f,fi,fm⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let F (i) := if h : i ∈ b.J then f ⟨i,h⟩ else y
  have fh (i) (m : i ∈ b.J) : F i ∈ H := by
    have := fm ⟨i,m⟩
    rw [show F i=f ⟨i,m⟩ by simp [F,m]]
    unfold L at this
    split at this
    · exact (zone69.mp this).2
    exact this
  let M (i : ↥b.C) := Hᶜ.filter (fun v => ∀ u ∈ b.J, T.Adj i.val u → G.Adj v (F u))
  have root (i : ↥b.C) (e : i.val=z) : y ∈ M i := by
    refine mem_filter.mpr ⟨ym,?_⟩
    intro u m h
    have hz : T.Adj z u := e ▸ h
    have := fm ⟨u,m⟩
    simp only [L,hz,if_true] at this
    simpa only [F,dif_pos m] using (zone69.mp this).1
  have hall2 (S : Finset ↥b.C) : S.card ≤ (S.biUnion M).card := by
    by_cases h : ∃ i ∈ S, i.val ≠ z
    · obtain ⟨i,m,o⟩ := h
      have two := (b.links i.val i.property o).1
      rw [←card_neighborFinset_eq_degree] at two
      obtain ⟨u,v,_,eq⟩ := card_eq_two.mp two
      have s := card_le_univ S
      rw [Fintype.card_coe,b.cc] at s
      obtain ⟨w,wh⟩ := card_pos.mp (show 0<H.card by omega)
      let P (l) := if l ∈ b.J then F l else w
      have ph (l) : P l ∈ H := by
        unfold P;split
        · exact fh _ (by assumption)
        exact wh
      apply s.trans ((pairNear sub hc size (ph u) (ph v)).trans (card_le_card ?_))
      intro w wm
      obtain ⟨wu,wv⟩ := mem_inter.mp wm
      refine mem_biUnion.mpr ⟨i,m,mem_filter.mpr ⟨(zone69.mp wu).2,?_⟩⟩
      intro l ml il
      have q := (T.mem_neighborFinset _ _).mpr il
      rw [eq,mem_insert,mem_singleton] at q
      rcases q with rfl|rfl
      · simpa only [P,if_pos ml] using (zone69.mp wu).1.symm
      simpa only [P,if_pos ml] using (zone69.mp wv).1.symm
    push Not at h
    by_cases ne : S.Nonempty
    · obtain ⟨i,m⟩ := ne
      have sc : S.card ≤ 1 := card_le_one.mpr fun u um v vm => Subtype.ext ((h u um).trans (h v vm).symm)
      exact sc.trans (card_pos.mpr ⟨y,mem_biUnion.mpr ⟨i,m,root i (h i m)⟩⟩)
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gm⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).mp hall2
  refine ⟨F,?_,fh,fun i => if h : i ∈ b.C then g ⟨i,h⟩ else y,?_,?_,?_⟩
  · intro i mi j mj e
    change i ∈ b.J at mi
    change j ∈ b.J at mj
    simp only [F,dif_pos mi,dif_pos mj] at e
    exact congrArg Subtype.val (fi e)
  · intro i mi j mj e
    change i ∈ b.C at mi
    change j ∈ b.C at mj
    simp only [dif_pos mi,dif_pos mj] at e
    exact congrArg Subtype.val (gi e)
  · intro i m
    simp only [dif_pos m]
    exact (mem_filter.mp (gm ⟨i,m⟩)).1
  intro i m
  simp only [dif_pos m]
  exact (mem_filter.mp (gm ⟨i,m⟩)).2
end LKS.Round88



open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
namespace LKS.Round88
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}
variable {r t : ℕ} {X Y H Q F : Finset (Fin n)}
open LKS.Round86 (low)
open LKS.Uniform (Label mark debits)
variable {B : Finset (Fin n)} {g : Label n}
variable {m d : ℕ}

set_option maxHeartbeats 3000000 in
theorem frameNear (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (b : Frame T A z a r t) (ka : k=2*a) (dz : T.degree z=3)
    (sub : H ⊆ high G (2*a)) (hc : H.card=a) (size : n+2+r ≤ 3*a) :
    Nonempty (T.Copy G) := by
  obtain ⟨f,fi,fh,g,gi,gl,adj⟩ := placeNear b dz sub hc size
  obtain ⟨p,pr,par⟩ := OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut.parents ht z
  let K := b.J ∪ b.C
  have zk : z ∈ K := mem_union_right _ b.special
  let good (i) := ∃ S ⊆ K, i ∈ S ∧ ∀ j ∈ S, p j ∈ S
  have init : good z := by
    refine ⟨{z},singleton_subset_iff.mpr zk,mem_singleton_self _,?_⟩
    intro j jm
    rw [mem_singleton.mp jm,pr];exact mem_singleton_self _
  have closed : K.filter good = K := by
    apply connected ht b _ (filter_subset ..) ⟨z,mem_filter.mpr ⟨zk,init⟩⟩
    intro i m w wk h
    obtain ⟨S,ss,im,ps⟩ := (mem_filter.mp m).2
    refine mem_filter.mpr ⟨wk,?_⟩
    rcases par _ _ h with e|e
    · exact ⟨S,ss,e ▸ ps i im,ps⟩
    refine ⟨insert w S,insert_subset wk ss,mem_insert_self ..,?_⟩
    intro j jm
    rcases mem_insert.mp jm with rfl|m'
    · exact mem_insert_of_mem (e.symm ▸ im : p j ∈ S)
    exact mem_insert_of_mem (ps j m')
  have up (i) (m : i ∈ K) : p i ∈ K := by
    obtain ⟨S,ss,im,ps⟩ := (mem_filter.mp (show i ∈ K.filter good by rwa [closed])).2
    exact ss (ps i im)
  let w (i) := if i ∈ A then f i else g i
  have wf (i) (m : i ∈ b.J) : w i = f i := if_pos (b.jsub m)
  have wg (i) (m : i ∈ b.C) : w i = g i := if_neg (mem_compl.mp (b.csub m))
  have wh (i) (m : i ∈ b.J) : w i ∈ H := (wf _ m).symm ▸ fh _ m
  have wl (i) (m : i ∈ b.C) : w i ∈ Hᶜ := (wg _ m).symm ▸ gl _ m
  let emb : PartEmb T G K := {
    toFun := w
    injOn := by
      intro i m j l h
      rcases mem_union.mp m with u|u <;> rcases mem_union.mp l with v|v
      · rw [wf _ u,wf _ v] at h; exact fi u v h
      · exact (mem_compl.mp (wl j v) (h ▸ wh i u)).elim
      · exact (mem_compl.mp (wl i u) (h.symm ▸ wh j v)).elim
      rw [wg _ u,wg _ v] at h; exact gi u v h
    mapAdj := by
      intro i m j l h
      rcases mem_union.mp m with u|u <;> rcases mem_union.mp l with v|v
      · exact ((part i j h).mp (b.jsub u) (b.jsub v)).elim
      · rw [wf _ u,wg _ v];exact (adj j v i u h.symm).symm
      · rw [wg _ u,wf _ v];exact adj i u j v h
      exact (mem_compl.mp (b.csub u) ((part i j h).mpr (mem_compl.mp (b.csub v)))).elim }
  apply graft ka sub b p par up emb wh
  change Pack69 G H ((b.J ∪ b.C).image w) (w ∘ b.u)
  rw [image_union]
  have qc := (card_image_of_injOn (show Set.InjOn w b.J from
    fun _ m _ l => emb.injOn (mem_union_left _ m) (mem_union_left _ l))).trans b.jc
  have cc := (card_image_of_injOn (show Set.InjOn w b.C from
    fun _ m _ l => emb.injOn (mem_union_right _ m) (mem_union_right _ l))).trans b.cc
  have qr (i) : (w ∘ b.u) i ∈ b.J.image w := mem_image_of_mem _ (b.root i)
  by_contra no
  obtain ⟨D,⟨i,m⟩,R,rh,rc,sh,many⟩ := obstruction sub b.total (image_subset_iff.mpr wh) qc
    (image_subset_iff.mpr wl) cc qr no
  have im := mem_image_of_mem (w ∘ b.u) m
  have g' := many _ im
  have := safeNear sub hc size R rh (by omega) _ (wh _ (b.root i)) (sh im)
  simp only [comp_apply] at g'
  omega

theorem oneTripleNear (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    {v : Fin (2*a+1)} (vo : v ∉ A) (dv : T.degree v=3)
    (two : ∀ i ∉ A, i ≠ v → T.degree i ≤ 2)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (size : n+2+((A.filter fun i => T.degree i=1).filter (fun i => T.Adj i v)).card ≤ 3*a) :
    Nonempty (T.Copy G) := by
  by_contra bad
  have le := tight hn med ht ac part many bad
  obtain ⟨r,t,⟨b⟩⟩ := extract ht rfl ac part vo dv two le
  rw [b.children] at size
  obtain ⟨i,mi⟩ := card_pos.mp (show 0<(high G (2*a)).card by omega)
  have hi := (mem_filter.mp mi).2
  have deg := G.degree_lt_card_verts i
  rw [Fintype.card_fin] at deg
  obtain ⟨H,hs,hc⟩ := exists_subset_card_eq (show a ≤ (high G (2*a)).card by omega)
  exact bad (frameNear ht part b rfl dv hs hc size)

theorem excessNear (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (2*a+1))) [DecidableRel T.Adj] (A : Finset (Fin (2*a+1)))
    (hn : 0 < n) (med : n ≤ 2 * (high G (2*a)).card)
    (ac : A.card = a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (excess : (∑ y ∈ Aᶜ, (T.degree y - 2)) ≤ 1)
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (size : n ≤ 2*a+5 ∨ n+4 ≤ 3*a) :
    Nonempty (T.Copy G) := by
  rcases size with h|h
  · exact Old73LKS.Finish.up_to_five n (2*a) hn h G med T ht
  rcases dichotomy excess with two|⟨v,vo,dv,two⟩
  · exact LKS.Round87.p248 G T A hn med ac ht part two many
  apply oneTripleNear G T A hn med ac ht part vo dv two many
  by_cases ka : 4 ≤ 2*a
  · have := (branches ht ka part vo dv).1
    omega
  omega

end LKS.Round88

