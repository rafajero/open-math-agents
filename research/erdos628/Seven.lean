import High

/- Erdős 628 P18. Rafael Jerônimo (@rafajero) with Codex.
   The extraction in P17 uses the colour interfaces of @rautej1 in
   R3.H1 and R3.H2, based on reductions by @yuka30240. -/
namespace E628.Seven
open Finset E628.Block E628.Partners E628.High E628.Cut
open TihanySeparator (paint)

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B S T U J : Finset V}

omit [Fintype V] in
/-- At most seven vertices in five colours. Two colours cover all but
at most three vertices, even when the first removal leaves no repetition. -/
theorem leaveThree (f : V → Fin 5) (few : S.card ≤ 7) :
    ∃ U ⊆ S, ((S \ U).image f).card ≤ 2 ∧ U.card ≤ 3 := by
  by_cases tiny : S.card ≤ 5
  · obtain ⟨U,us,eq⟩ := exists_subset_card_eq (min_le_left S.card 3)
    refine ⟨U,us,card_image_le.trans ?_,by omega⟩
    rw [card_sdiff_of_subset us]
    omega
  have fail : ¬ Set.InjOn f (S : Set V) := by
    intro inj
    have h := card_le_univ (S.image f)
    rw [card_image_of_injOn inj,Fintype.card_fin] at h
    omega
  obtain ⟨p,hp⟩ := removePair f fail
  let T := S.filter fun x => f x ≠ p
  change T.card + 2 ≤ S.card at hp
  have step : ∃ q, (T.filter fun x => f x ≠ q).card ≤ 3 := by
    by_cases inj : Set.InjOn f (T : Set V)
    · have sub : T.image f ⊆ univ.erase p := by
        intro c hc
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
        exact mem_erase.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩
      have b := card_le_card sub
      rw [card_image_of_injOn inj,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at b
      by_cases ne : T.Nonempty
      · obtain ⟨x,hx⟩ := ne
        refine ⟨f x,?_⟩
        have s : (T.filter fun y => f y ≠ f x) ⊆ T.erase x := by
          intro y hy
          exact mem_erase.mpr ⟨fun e => (mem_filter.mp hy).2 (congrArg f e),(mem_filter.mp hy).1⟩
        have h := (card_le_card s).trans_lt (card_erase_lt_of_mem hx)
        omega
      · exact ⟨p,by simp [not_nonempty_iff_eq_empty.mp ne]⟩
    · obtain ⟨q,hq⟩ := removePair f inj
      exact ⟨q,by omega⟩
  obtain ⟨q,hq⟩ := step
  let U := T.filter fun x => f x ≠ q
  refine ⟨U,(filter_subset _ _).trans (filter_subset _ _),?_,hq⟩
  have sub : (S \ U).image f ⊆ {p,q} := by
    intro c hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    obtain ⟨xs,no⟩ := mem_sdiff.mp hx
    simp only [mem_insert,mem_singleton]
    by_contra! ne
    exact no (mem_filter.mpr ⟨mem_filter.mpr ⟨xs,ne.1⟩,ne.2⟩)
  simpa using (card_le_card sub).trans (card_insert_le p {q})

/-- Two classes on each side suffice if their traces miss only a clique.
The side colourings may be chosen independently. -/
theorem partialGlue (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    {f g : V → Fin 5} (hf : TihanySeparator.Proper G (W \ B) f)
    (hg : TihanySeparator.Proper G (W \ A) g)
    (tl : T ⊆ W \ B) (jr : J ⊆ W \ A)
    (tf : (T.image f).card ≤ 2) (jg : (J.image g).card ≤ 2)
    (cl : G.IsClique (↑((W \ (A ∪ B)) \ (T ∪ J)) : Set V)) : rk G W ≤ 7 := by
  obtain ⟨P,_,tp,lp,cp⟩ := extract G hf tl tf
  obtain ⟨Q,_,jq,lq,cq⟩ := extract G hg jr jg
  let H := W \ (P ∪ Q)
  have inc : H \ (A ∪ B) ⊆ (W \ (A ∪ B)) \ (T ∪ J) := by
    intro z hz
    obtain ⟨zh,zab⟩ := mem_sdiff.mp hz
    obtain ⟨zw,no⟩ := mem_sdiff.mp zh
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨zw,zab⟩,fun m => no (union_subset_union tp jq m)⟩
  have low : rk G H ≤ 3 := by
    by_contra! bad
    have rem : G.IsClique (↑(H \ (A ∪ B)) : Set V) :=
      fun _ hu _ hv => cl (inc hu) (inc hv)
    rcases cliqueSide G (a:=4) (by decide) bad dis anti rem with h|h
    · have sub : H \ B ⊆ (W \ B) \ P := by
        intro z hz
        simp only [H,mem_sdiff,mem_union] at hz ⊢
        tauto
      exact (not_le.mpr (Nat.lt_succ_of_le cp)) (h.trans (rmono G sub))
    · have sub : H \ A ⊆ (W \ A) \ Q := by
        intro z hz
        simp only [H,mem_sdiff,mem_union] at hz ⊢
        tauto
      exact (not_le.mpr (Nat.lt_succ_of_le cq)) (h.trans (rmono G sub))
  have t := runion G P Q
  have cover : W ⊆ H ∪ (P ∪ Q) := by
    intro z hz
    simp only [H,mem_sdiff,mem_union]
    tauto
  have b := (rmono G cover).trans (runion G _ _)
  omega

#print axioms leaveThree
#print axioms partialGlue

/-- The separator may have any order up to and including seven. -/
theorem sevenGlue (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card ≤ 7)
    (left : rk G (W \ B) ≤ 5) (right : rk G (W \ A) ≤ 5) : rk G W ≤ 7 := by
  let S := W \ (A ∪ B)
  have sl : S ⊆ W \ B := by intro z hz; simp only [S,mem_sdiff,mem_union] at hz ⊢; tauto
  have sr : S ⊆ W \ A := by intro z hz; simp only [S,mem_sdiff,mem_union] at hz ⊢; tauto
  obtain ⟨f,hf,_,_⟩ := paint G (by decide : 0 < 5) univ
    (S:=W \ B) (by simpa [rk] using left)
  obtain ⟨g,hg,_,_⟩ := paint G (by decide : 0 < 5) univ
    (S:=W \ A) (by simpa [rk] using right)
  obtain ⟨U,us,small,bound⟩ := leaveThree f (S:=S) sz
  obtain ⟨J,ju,eq⟩ := exists_subset_card_eq (min_le_left U.card 2)
  have last : (U \ J).card ≤ 1 := by rw [card_sdiff_of_subset ju]; omega
  have sub : S \ ((S \ U) ∪ J) ⊆ U \ J := by
    intro z hz
    simp only [mem_sdiff,mem_union] at hz ⊢
    tauto
  refine partialGlue G dis anti hf hg (sdiff_subset.trans sl) (ju.trans (us.trans sr))
    small (card_image_le.trans (by omega)) ?_
  intro u hu v hv ne
  exact False.elim (ne (card_le_one.mp last u (sub hu) v (sub hv)))

/-- For (6,3) both sides cannot have rank at least three in a failed
separation of order seven or less. This branch needs no criticality. -/
theorem highSplit (rank : 8 ≤ rk G W) (aw : A ⊆ W) (bw : B ⊆ W)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card ≤ 7)
    (la : 3 ≤ rk G A) (lb : 3 ≤ rk G B) : Split G W 6 3 := by
  by_contra ns
  have up := sevenGlue G dis anti sz (Nat.le_of_lt_succ (lowOutside G ns bw lb))
    (Nat.le_of_lt_succ (lowOutside G ns aw la))
  omega

#print axioms sevenGlue
#print axioms highSplit
end E628.Seven
