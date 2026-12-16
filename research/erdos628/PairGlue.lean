import Eleven
/- Erdős 628 P41. Rafael Jerônimo (@rafajero) with Codex.
   Generalises Repeated.compress and Eleven.tenGlue (P35).
   Uses the R3 palette interface of @rautej1 for @yuka30240. -/
namespace E628.PairGlue
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B : Finset V}

/-- Pull back a compatible selection of labels through any boundary map.
The two projections can be interchanged without rebuilding the image. -/
theorem liftPairs {T : Type} [DecidableEq T] (t : V → T) (l r : T → Fin 5)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (hf : TihanySeparator.Proper G (W \ B) (l ∘ t))
    (hg : TihanySeparator.Proper G (W \ A) (r ∘ t))
    (sel : let D := (W \ (A ∪ B)).image t
           ∃ U ⊆ D, ∃ J ⊆ U, ((D \ U).image l).card ≤ 2 ∧ ((U \ J).image r).card ≤ 2 ∧
             Set.InjOn l (J : Set T) ∧ Set.InjOn r (J : Set T)) : rk G W ≤ 7 := by
  let S := W \ (A ∪ B)
  let D := S.image t
  obtain ⟨U,_,J,_,fl,gr,fi,gi⟩ := sel
  let P := S.filter fun x => t x ∈ D \ U
  let Q := S.filter fun x => t x ∈ U \ J
  have ps : P ⊆ W \ B := by
    intro x hx
    obtain ⟨w,e⟩ := mem_sdiff.mp (mem_filter.mp hx).1
    exact mem_sdiff.mpr ⟨w,fun b => e (mem_union_right _ b)⟩
  have qs : Q ⊆ W \ A := by
    intro x hx
    obtain ⟨w,e⟩ := mem_sdiff.mp (mem_filter.mp hx).1
    exact mem_sdiff.mpr ⟨w,fun a => e (mem_union_left _ a)⟩
  have psize : (P.image (l ∘ t)).card ≤ 2 := by
    refine (card_le_card ?_).trans fl
    intro i h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨t x,(mem_filter.mp hx).2,rfl⟩
  have qsize : (Q.image (r ∘ t)).card ≤ 2 := by
    refine (card_le_card ?_).trans gr
    intro i h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨t x,(mem_filter.mp hx).2,rfl⟩
  have here {x : V} (h : x ∈ S \ (P ∪ Q)) : t x ∈ J := by
    obtain ⟨xs,out⟩ := mem_sdiff.mp h
    have tu : t x ∈ U := by
      by_contra bad
      exact out (mem_union_left _ (mem_filter.mpr
        ⟨xs,mem_sdiff.mpr ⟨mem_image_of_mem _ xs,bad⟩⟩))
    by_contra bad
    exact out (mem_union_right _ (mem_filter.mpr ⟨xs,mem_sdiff.mpr ⟨tu,bad⟩⟩))
  apply Agree.matchGlue G (by decide : 2 < 5) dis anti hf hg ps qs psize qsize
  intro x hx y hy
  exact ⟨fun e => congrArg r (fi (here hx) (here hy) e),
    fun e => congrArg l (gi (here hx) (here hy) e)⟩

/-- The bound concerns distinct pairs of labels, regardless of the number
of vertices in the separator. -/
theorem glue (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    {f g : V → Fin 5} (hf : TihanySeparator.Proper G (W \ B) f)
    (hg : TihanySeparator.Proper G (W \ A) g)
    (sm : ((W \ (A ∪ B)).image fun x => (f x,g x)).card ≤ 10) : rk G W ≤ 7 := by
  let t := fun x => (f x,g x)
  let D := (W \ (A ∪ B)).image t
  change D.card ≤ 10 at sm
  by_cases tiny : D.card ≤ 9
  · exact liftPairs G t Prod.fst Prod.snd dis anti hf hg
      (Nine.fourClasses Prod.fst Prod.snd tiny)
  have size : D.card = 10 := by omega
  by_cases left : ∀ c, (D.filter fun x => x.1 = c).card ≤ 2
  · by_cases right : ∀ c, (D.filter fun x => x.2 = c).card ≤ 2
    · exact liftPairs G t Prod.fst Prod.snd dis anti hf hg
        (Regular.classes Prod.fst Prod.snd size left right (fun _ _ _ _ eq => eq))
    · apply liftPairs G t Prod.snd Prod.fst dis.symm
        (fun _ y _ x e => anti _ x _ y e.symm) hg hf
      rw [union_comm B A]
      exact Large.large Prod.snd Prod.fst sm right
  · exact liftPairs G t Prod.fst Prod.snd dis anti hf hg
      (Large.large Prod.fst Prod.snd sm left)

#print axioms liftPairs
#print axioms glue
end E628.PairGlue
