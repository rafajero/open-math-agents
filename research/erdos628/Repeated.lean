import Large
/- Erdős 628, Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.Repeated
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B : Finset V}

theorem compress (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    {f g : V → Fin 5} (hf : TihanySeparator.Proper G (W \ B) f)
    (hg : TihanySeparator.Proper G (W \ A) g)
    (sz : (W \ (A ∪ B)).card = 10)
    (dup : ¬ Set.InjOn (fun x => (f x,g x)) (↑(W \ (A ∪ B)) : Set V)) :
    rk G W ≤ 7 := by
  let S := W \ (A ∪ B)
  let t := fun x => (f x,g x)
  let D := S.image t
  have sm : D.card ≤ 9 := by
    have h : D.card < S.card := lt_of_le_of_ne card_image_le (fun e => dup (card_image_iff.mp e))
    change S.card = 10 at sz
    omega
  obtain ⟨U,_,J,_,l,r,fi,gi⟩ := Nine.fourClasses Prod.fst Prod.snd sm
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
  have psize : (P.image f).card ≤ 2 := by
    refine (card_le_card ?_).trans l
    intro i h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨t x,(mem_filter.mp hx).2,rfl⟩
  have qsize : (Q.image g).card ≤ 2 := by
    refine (card_le_card ?_).trans r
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
  exact ⟨fun e => congrArg Prod.snd (fi (here hx) (here hy) e),
    fun e => congrArg Prod.fst (gi (here hx) (here hy) e)⟩
#print axioms compress
end E628.Repeated
