import Border
/- P17. Rafael Jerônimo (@rafajero) with Codex. Boundary gluing adapted
   from @rautej1. A six-point separator with two three-chromatic sides. -/
namespace E628.High
open Finset E628.Block E628.Partners
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B S T U : Finset V}
open TihanySeparator (paint)

omit [Fintype V] in
theorem removePair (f : V → Fin 5) (fail : ¬ Set.InjOn f (T : Set V)) :
    ∃ c, (T.filter fun x => f x ≠ c).card + 2 ≤ T.card := by
  unfold Set.InjOn at fail
  push Not at fail
  obtain ⟨u,hu,v,hv,eq,ne⟩ := fail
  refine ⟨f u,?_⟩
  have sub : ({u,v} : Finset V) ⊆ T := insert_subset hu (singleton_subset_iff.mpr hv)
  have small : (T.filter fun x => f x ≠ f u) ⊆ T \ {u,v} := by
    intro x hx
    obtain ⟨xt,n⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨xt,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact n rfl
    · exact n eq.symm
  have d := card_le_card sub
  have l := card_le_card small
  rw [card_sdiff_of_subset sub] at l
  rw [card_pair ne] at d l
  omega

omit [Fintype V] in
theorem twoClasses (f : V → Fin 5) (s : S.card = 6) :
    ∃ U ⊆ S, ((S \ U).image f).card ≤ 2 ∧
      (U.card ≤ 2 ∨ (U.card ≤ 3 ∧ Set.InjOn f (U : Set V))) := by
  have fail : ¬ Set.InjOn f (S : Set V) := by
    intro inj
    have h := card_le_univ (S.image f)
    rw [card_image_of_injOn inj,Fintype.card_fin,s] at h
    omega
  obtain ⟨p,hp⟩ := removePair f fail
  let T := S.filter fun x => f x ≠ p
  change T.card + 2 ≤ S.card at hp
  have step : ∃ q, let U := T.filter fun x => f x ≠ q
                   U.card ≤ 2 ∨ (U.card ≤ 3 ∧ Set.InjOn f (U : Set V)) := by
    by_cases h : Set.InjOn f (T : Set V)
    · by_cases ht : T.Nonempty
      · obtain ⟨v,hv⟩ := ht
        refine ⟨f v,Or.inr ⟨?_,h.mono (filter_subset _ _)⟩⟩
        have sub : (T.filter fun x => f x ≠ f v) ⊆ T.erase v := by
          intro x hx
          exact mem_erase.mpr ⟨fun e => (mem_filter.mp hx).2 (congrArg f e),(mem_filter.mp hx).1⟩
        have z := (card_le_card sub).trans_lt (card_erase_lt_of_mem hv)
        omega
      · refine ⟨0,Or.inl ?_⟩
        simp [not_nonempty_iff_eq_empty.mp ht]
    · obtain ⟨q,hq⟩ := removePair f h
      exact ⟨q,Or.inl (by omega)⟩
  obtain ⟨q,hq⟩ := step
  let U := T.filter fun x => f x ≠ q
  refine ⟨U,(filter_subset _ _).trans (filter_subset _ _),?_,hq⟩
  have sub : (S \ U).image f ⊆ {p,q} := by
    intro c hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    obtain ⟨hs,nu⟩ := mem_sdiff.mp hx
    simp only [mem_insert,mem_singleton]
    by_contra! ne
    exact nu (mem_filter.mpr ⟨mem_filter.mpr ⟨hs,ne.1⟩,ne.2⟩)
  have z := (card_le_card sub).trans (card_insert_le p {q})
  simpa using z

theorem extract {f : V → Fin 5} (hf : TihanySeparator.Proper G T f)
    (us : U ⊆ T) (sm : (U.image f).card ≤ 2) :
    ∃ D ⊆ T, U ⊆ D ∧ rk G D ≤ 2 ∧ rk G (T \ D) ≤ 3 := by
  obtain ⟨P,sub,pu,pc⟩ := exists_subsuperset_card_eq (subset_univ _) sm (by simp)
  let D := T.filter fun x => f x ∈ P
  have dt : D ⊆ T := filter_subset _ _
  refine ⟨D,dt,fun x hx => mem_filter.mpr ⟨us hx,sub (mem_image_of_mem f hx)⟩,?_,?_⟩
  · have h : D.image f ⊆ P := by
      intro c hc
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
      exact (mem_filter.mp hv).2
    exact (TihanyCompression.lower G (c:=f) (S:=D)
      (fun x hx y hy => hf x (dt hx) y (dt hy))).trans ((card_le_card h).trans pc.le)
  · have h : (T \ D).image f ⊆ univ \ P := by
      intro c hc
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
      obtain ⟨vt,no⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨mem_univ _,fun e => no (mem_filter.mpr ⟨vt,e⟩)⟩
    have z := card_le_card h
    rw [card_sdiff_of_subset pu,card_univ,Fintype.card_fin,pc] at z
    exact (TihanyCompression.lower G (c:=f) (S:=T \ D)
      (fun x hx y hy => hf x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1)).trans z

/-- Two five-colourable sides of a separation of order six fit in seven
colours. Either both traces are injective on the remaining points, or
two classes from each side cover the separator. -/
theorem sixGlue (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card = 6)
    (left : rk G (W \ B) ≤ 5) (right : rk G (W \ A) ≤ 5) : rk G W ≤ 7 := by
  let S := W \ (A ∪ B)
  have sl : S ⊆ W \ B := by intro z hz; simp only [S,mem_sdiff,mem_union] at *; tauto
  have sr : S ⊆ W \ A := by intro z hz; simp only [S,mem_sdiff,mem_union] at *; tauto
  obtain ⟨f,hf,_,_⟩ := paint G (by decide : 0 < 5) univ
    (S:=W \ B) (by simpa [rk] using left)
  obtain ⟨g,hg,_,_⟩ := paint G (by decide : 0 < 5) univ
    (S:=W \ A) (by simpa [rk] using right)
  obtain ⟨U,us,small,alt⟩ := twoClasses f (S:=S) sz
  by_cases gc : (U.image g).card ≤ 2
  · obtain ⟨P,_,sp,lp,cp⟩ := extract G hf (sdiff_subset.trans sl) small
    obtain ⟨Q,_,uq,lq,cq⟩ := extract G hg (us.trans sr) gc
    let H := W \ (P ∪ Q)
    have inc : S ⊆ P ∪ Q := by
      intro z hz
      by_cases hu : z ∈ U
      · exact mem_union_right _ (uq hu)
      exact mem_union_left _ (sp (mem_sdiff.mpr ⟨hz,hu⟩))
    have empty : H \ (A ∪ B) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨zh,ab⟩ := mem_sdiff.mp hz
      exact (mem_sdiff.mp zh).2 (inc (mem_sdiff.mpr ⟨(mem_sdiff.mp zh).1,ab⟩))
    have low : rk G H ≤ 3 := by
      by_contra! bad
      have cl : G.IsClique (↑(H \ (A ∪ B)) : Set V) := by
        rw [empty]
        simp
      rcases E628.Cut.cliqueSide G (a:=4) (by decide) bad dis anti cl with h | h
      · have inc' : H \ B ⊆ (W \ B) \ P := by
          intro z hz
          simp only [H,mem_sdiff,mem_union] at hz ⊢
          tauto
        exact (not_le.mpr (Nat.lt_succ_of_le cp)) (h.trans (rmono G inc'))
      · have inc' : H \ A ⊆ (W \ A) \ Q := by
          intro z hz
          simp only [H,mem_sdiff,mem_union] at hz ⊢
          tauto
        exact (not_le.mpr (Nat.lt_succ_of_le cq)) (h.trans (rmono G inc'))
    have t := runion G P Q
    have cover : W ⊆ H ∪ (P ∪ Q) := by
      intro z hz
      simp only [H,mem_sdiff,mem_union]
      tauto
    have b := (rmono G cover).trans (runion G _ _)
    omega
  · have uc := card_image_le (f:=g) (s:=U)
    obtain ⟨usmall,fi⟩ := alt.resolve_left (by omega)
    have gi : Set.InjOn g (U : Set V) := card_image_iff.mp (by omega)
    let H := W \ (S \ U)
    have sub : H \ (A ∪ B) ⊆ U := by
      intro z hz
      simp only [H,S,mem_sdiff,mem_union] at hz
      tauto
    have ll : H \ B ⊆ W \ B := sdiff_subset_sdiff sdiff_subset (Subset.refl B)
    have rr : H \ A ⊆ W \ A := sdiff_subset_sdiff sdiff_subset (Subset.refl A)
    have h : rk G H ≤ 5 := TihanySeparator.align G
      (TihanySeparator.restrict G hf ll) (TihanySeparator.restrict G hg rr) dis anti
      (fi.mono sub) (gi.mono sub)
    have rest := (TihanyCompression.lower G (TihanySeparator.restrict G hf
      (show S \ U ⊆ W \ B from sdiff_subset.trans sl))).trans small
    have b := runion G H (S \ U)
    rw [show H ∪ (S \ U) = W from sdiff_union_of_subset
      (sdiff_subset.trans (show S ⊆ W from sdiff_subset))] at b
    exact b.trans (Nat.add_le_add h rest)

/-- In any vertex-critical counterexample to (6,3), every separator
has at least seven vertices. No bound on the clique number is needed. -/
theorem seven (rank : rk G W = 8) (crit : ∀ u ∈ W, rk G (W.erase u) < rk G W)
    (ns : ¬ Split G W 6 3)
    (aw : A ⊆ W) (bw : B ⊆ W) (an : A.Nonempty) (bn : B.Nonempty)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    7 ≤ (W \ (A ∪ B)).card := by
  by_contra! small
  have prev := E628.Cut.criticalCut G (by omega) (by decide) crit ns aw bw an bn dis anti
  have sz : (W \ (A ∪ B)).card = 6 := by omega
  have nc : ¬G.IsClique (↑(W \ (A ∪ B)) : Set V) := by
    intro cl
    have drop {T : Finset V} (sub : T ⊆ W) (ne : T.Nonempty) : rk G (W \ T) < 8 := by
      obtain ⟨x,hx⟩ := ne
      have inc : W \ T ⊆ W.erase x := fun _ hm =>
        mem_erase.mpr ⟨fun e => (mem_sdiff.mp hm).2 (e.symm ▸ hx),(mem_sdiff.mp hm).1⟩
      exact (rmono G inc).trans_lt ((crit x (sub hx)).trans_eq rank)
    exact (E628.Cut.cliqueSide G (a:=8) (by decide) rank.ge dis anti cl).elim
      (not_le.mpr (drop bw bn)) (not_le.mpr (drop aw an))
  have la : 3 ≤ rk G A := by
    by_contra! smallA
    exact ns (E628.Border.lowSix G rank crit aw bw an bn dis anti sz nc (by omega))
  have lb : 3 ≤ rk G B := by
    by_contra! smallB
    exact ns (E628.Border.lowSix G rank crit bw aw bn an dis.symm
      (fun _ hu _ hv e => anti _ hv _ hu e.symm)
      (by rw [union_comm]; exact sz) (by rw [union_comm]; exact nc) (by omega))
  have up := sixGlue G dis anti sz (Nat.le_of_lt_succ (lowOutside G ns bw lb))
    (Nat.le_of_lt_succ (lowOutside G ns aw la))
  omega

#print axioms removePair
#print axioms twoClasses
#print axioms extract
#print axioms sixGlue
#print axioms seven
end E628.High
