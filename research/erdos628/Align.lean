import Eight

/- Erdős 628 P24. Rafael Jerônimo (@rafajero) with Codex.
   Generalizes P17 High.extract and P18 Seven.partialGlue. Uses
   TihanyCompression.lower and TihanySeparator.align by @rautej1
   in the R3 reductions of @yuka30240. -/
namespace E628.Align
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B T U J : Finset V} {k m : ℕ}

/-- Remove m whole colour classes, including every class that meets U.
The remaining palette is relabelled, preserving all equalities and
inequalities among the remaining points. -/
theorem preserve (mk : m < k) {f : V → Fin k}
    (hf : TihanySeparator.Proper G T f) (ut : U ⊆ T)
    (few : (U.image f).card ≤ m) :
    ∃ D ⊆ T, U ⊆ D ∧ rk G D ≤ m ∧
      ∃ g : V → Fin (k - m), TihanySeparator.Proper G (T \ D) g ∧
        ∀ x ∈ T \ D, ∀ y ∈ T \ D, g x = g y ↔ f x = f y := by
  obtain ⟨P,sub,pu,pc⟩ :=
    exists_subsuperset_card_eq (subset_univ _) few (by simpa using mk.le)
  let D := T.filter fun x => f x ∈ P
  let R := (univ : Finset (Fin k)) \ P
  have dt : D ⊆ T := filter_subset _ _
  have rd : rk G D ≤ m := by
    have inc : D.image f ⊆ P := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hx).2
    exact (TihanyCompression.lower G (TihanySeparator.restrict G hf dt)).trans
      ((card_le_card inc).trans pc.le)
  have size : R.card = k - m := by
    unfold R
    rw [card_sdiff_of_subset pu,card_univ,Fintype.card_fin,pc]
  let e := Finset.equivFinOfCardEq size
  let g := fun x => if h : f x ∈ R then e ⟨f x,h⟩ else ⟨0,by omega⟩
  have inside {x : V} (hx : x ∈ T \ D) : f x ∈ R :=
    mem_sdiff.mpr ⟨mem_univ _,fun h =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)⟩
  have same : ∀ x ∈ T \ D, ∀ y ∈ T \ D, g x = g y ↔ f x = f y := by
    intro x hx y hy
    simp only [g,dif_pos (inside hx),dif_pos (inside hy)]
    exact ⟨fun eq => congrArg Subtype.val (e.injective eq),
      fun eq => congrArg e (Subtype.ext eq)⟩
  refine ⟨D,dt,fun _ hu => mem_filter.mpr ⟨ut hu,sub (mem_image_of_mem f hu)⟩,
    rd,g,?_,same⟩
  intro x hx y hy edge eq
  exact hf _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1 edge ((same _ hx _ hy).mp eq)

/-- Remove at most m labels from each of two k-colourings. If the
uncovered part of the separator is rainbow in both, k+m colours suffice.
No criticality, clique cap or bound on the size of the separator is used. -/
theorem rainGlue (mk : m < k) (dis : Disjoint A B)
    (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    {f g : V → Fin k} (hf : TihanySeparator.Proper G (W \ B) f)
    (hg : TihanySeparator.Proper G (W \ A) g)
    (ul : U ⊆ W \ B) (jr : J ⊆ W \ A)
    (uf : (U.image f).card ≤ m) (jg : (J.image g).card ≤ m)
    (ri : Set.InjOn f (↑((W \ (A ∪ B)) \ (U ∪ J)) : Set V))
    (rj : Set.InjOn g (↑((W \ (A ∪ B)) \ (U ∪ J)) : Set V)) :
    rk G W ≤ k + m := by
  obtain ⟨P,_,up,lp,a,pa,ea⟩ := preserve G mk hf ul uf
  obtain ⟨Q,_,jq,lq,b,pb,eb⟩ := preserve G mk hg jr jg
  let H := W \ (P ∪ Q)
  have left : H \ B ⊆ (W \ B) \ P := by
    intro z hz
    simp only [H,mem_sdiff,mem_union] at hz ⊢
    tauto
  have right : H \ A ⊆ (W \ A) \ Q := by
    intro z hz
    simp only [H,mem_sdiff,mem_union] at hz ⊢
    tauto
  have inc : H \ (A ∪ B) ⊆ (W \ (A ∪ B)) \ (U ∪ J) := by
    intro z hz
    obtain ⟨zh,zab⟩ := mem_sdiff.mp hz
    obtain ⟨zw,no⟩ := mem_sdiff.mp zh
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨zw,zab⟩,fun m => no (union_subset_union up jq m)⟩
  have la : H \ (A ∪ B) ⊆ (W \ B) \ P := by
    refine Subset.trans ?_ left
    intro z hz
    simp only [mem_sdiff,mem_union] at hz ⊢
    tauto
  have rb : H \ (A ∪ B) ⊆ (W \ A) \ Q := by
    refine Subset.trans ?_ right
    intro z hz
    simp only [mem_sdiff,mem_union] at hz ⊢
    tauto
  have low : rk G H ≤ k - m := TihanySeparator.align G
    (TihanySeparator.restrict G pa left) (TihanySeparator.restrict G pb right) dis anti
    (fun _ hx _ hy eq => ri (inc hx) (inc hy) ((ea _ (la hx) _ (la hy)).mp eq))
    (fun _ hx _ hy eq => rj (inc hx) (inc hy) ((eb _ (rb hx) _ (rb hy)).mp eq))
  have cover : W ⊆ H ∪ (P ∪ Q) := by
    intro z hz
    simp only [H,mem_sdiff,mem_union]
    tauto
  have total := (rmono G cover).trans (runion G _ _)
  have removed := runion G P Q
  omega

/-- The two successive residual sets U and J in the five-colour case.
Here U remains after the first removal, and J remains after the second. -/
theorem alignTwo (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    {f g : V → Fin 5} (hf : TihanySeparator.Proper G (W \ B) f)
    (hg : TihanySeparator.Proper G (W \ A) g)
    (us : U ⊆ W \ (A ∪ B)) (ju : J ⊆ U)
    (fewF : (((W \ (A ∪ B)) \ U).image f).card ≤ 2)
    (fewG : ((U \ J).image g).card ≤ 2)
    (fi : Set.InjOn f (J : Set V)) (gi : Set.InjOn g (J : Set V)) :
    rk G W ≤ 7 := by
  let S := W \ (A ∪ B)
  have sl : S ⊆ W \ B := by
    intro z hz
    simp only [S,mem_sdiff,mem_union] at hz ⊢
    tauto
  have sr : S ⊆ W \ A := by
    intro z hz
    simp only [S,mem_sdiff,mem_union] at hz ⊢
    tauto
  have sub : S \ ((S \ U) ∪ (U \ J)) ⊆ J := by
    intro z hz
    by_contra no
    obtain ⟨zs,miss⟩ := mem_sdiff.mp hz
    by_cases zu : z ∈ U
    · exact miss (mem_union_right _ (mem_sdiff.mpr ⟨zu,no⟩))
    · exact miss (mem_union_left _ (mem_sdiff.mpr ⟨zs,zu⟩))
  have eq : S \ ((S \ U) ∪ (U \ J)) = J := by
    apply Subset.antisymm sub
    intro z hz
    exact mem_sdiff.mpr ⟨us (ju hz), fun m => (mem_union.mp m).elim
      (fun a => (mem_sdiff.mp a).2 (ju hz)) (fun b => (mem_sdiff.mp b).2 hz)⟩
  exact rainGlue G (by decide : 2 < 5) dis anti hf hg (sdiff_subset.trans sl)
    (sdiff_subset.trans (us.trans sr)) fewF fewG
    (fi.mono eq.subset) (gi.mono eq.subset)

#print axioms preserve
#print axioms rainGlue
#print axioms alignTwo
end E628.Align
