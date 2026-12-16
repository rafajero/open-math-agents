import Patterns

/- Erdős 628 P45. Rafael Jerônimo (@rafajero) with Codex.
   Localise one of two colour classes by CoreClass.clean (P43),
   then apply the stable-set absorption of Partners (P3).
   R2 colouring interface of @aptimass. -/
namespace E628.PairRank
open Finset E628.Block E628.Partners E628.Second
open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W S H T F I J K : Finset V} {v : V} {f g : V → ℕ} {i j : ℕ}

/-- Removing two entire classes leaves at most the other three labels. -/
theorem rest (hf : Proper G F f) (sz : (F.image f).card ≤ 5)
    (if' : i ∈ F.image f) (jf : j ∈ F.image f) (ne : i ≠ j)
    (ei : I = F.filter fun x => f x = i) (ej : J = F.filter fun x => f x = j) :
    rk G (F \ (I ∪ J)) ≤ 3 := by
  let R := F \ (I ∪ J)
  have sub : R.image f ⊆ ((F.image f).erase i).erase j := by
    intro c hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    obtain ⟨xf,no⟩ := mem_sdiff.mp hx
    rw [ei,ej] at no
    exact mem_erase.mpr ⟨fun h => no (mem_union_right _ (mem_filter.mpr ⟨xf,h⟩)),
      mem_erase.mpr ⟨fun h => no (mem_union_left _ (mem_filter.mpr ⟨xf,h⟩)),
        mem_image_of_mem _ xf⟩⟩
  have bound := card_le_card sub
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,jf⟩),card_erase_of_mem if'] at bound
  have pg : Proper G R f := fun _ hx _ hy => hf _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1
  have low : rk G R ≤ (R.image f).card := (color_minimum G R).2 ⟨f,pg,rfl⟩
  exact low.trans (by omega)

/-- The first class need only be retained in the second layer.
No clique or size assumption on T is required. -/
theorem four (rank : rk G W = 8) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (ef : F = H \ T)
    (hf : Proper G F f) (sz : (F.image f).card ≤ 5)
    (if' : i ∈ F.image f) (jf : j ∈ F.image f) (ne : i ≠ j)
    (ei : I = F.filter fun x => f x = i) (ej : J = F.filter fun x => f x = j) :
    4 ≤ rk G (T ∪ (I ∩ layer G S H) ∪ J) := by
  let L := layer G S H
  have far : I \ L ⊆ H \ L := by
    have ih : I ⊆ H := by rw [ei,ef]; exact (filter_subset _ _).trans sdiff_subset
    exact sdiff_subset_sdiff ih (Subset.refl _)
  have si : Stable G (I \ L) := by
    rw [ei]
    intro a ha b hb e
    obtain ⟨af,ai⟩ := mem_filter.mp (mem_sdiff.mp ha).1
    obtain ⟨bf,bi⟩ := mem_filter.mp (mem_sdiff.mp hb).1
    exact hf _ af _ bf e (ai.trans bi.symm)
  have high := CoreClass.clean G rank hs st he far si
  have cov : H \ (I \ L) ⊆ (T ∪ (I ∩ L) ∪ J) ∪ (F \ (I ∪ J)) := by
    rw [ef]
    intro z hz
    simp only [mem_sdiff,mem_union,mem_inter] at hz ⊢
    tauto
  have low := rest G hf sz if' jf ne ei ej
  have total := high.trans ((rmono G cov).trans (runion G _ _))
  change 4 ≤ rk G (T ∪ (I ∩ L) ∪ J)
  omega

/-- A stable extension of rank at least four forces a member that
sees every label of any three-colouring of the base. -/
theorem blocker (sj : Stable G J) (dis : Disjoint K J) (high : 4 ≤ rk G (K ∪ J))
    (hg : Proper G K g) (low : (K.image g).card ≤ 3) :
    ∃ z ∈ J, ∀ c ∈ K.image g, ∃ u ∈ K, G.Adj z u ∧ g u = c := by
  have bound := absorb G hg sj dis
  have non : (sig G K J g).Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty,sdiff_empty] at bound
    omega
  obtain ⟨z,hz⟩ := non
  exact ⟨z,(sigMem G).mp hz⟩

theorem force (rank : rk G W = 8) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (ef : F = H \ T)
    (hf : Proper G F f) (sz : (F.image f).card ≤ 5)
    (if' : i ∈ F.image f) (jf : j ∈ F.image f) (ne : i ≠ j)
    (ei : I = F.filter fun x => f x = i) (ej : J = F.filter fun x => f x = j)
    (hk : K = T ∪ (I ∩ layer G S H)) (hg : Proper G K g) (low : (K.image g).card ≤ 3) :
    ∃ z ∈ J, ∀ c ∈ K.image g, ∃ u ∈ K, G.Adj z u ∧ g u = c := by
  have high : 4 ≤ rk G (K ∪ J) := by
    rw [hk]
    exact four G rank hs st he ef hf sz if' jf ne ei ej
  apply blocker G _ _ high hg low
  · rw [ej]
    intro a ha b hb e
    obtain ⟨af,aj⟩ := mem_filter.mp ha
    obtain ⟨bf,bj⟩ := mem_filter.mp hb
    exact hf _ af _ bf e (aj.trans bj.symm)
  · rw [hk,ei,ej]
    refine disjoint_left.mpr ?_
    intro z hz hj
    obtain ⟨zf,zj⟩ := mem_filter.mp hj
    rcases mem_union.mp hz with zt|zi
    · rw [ef] at zf
      exact (mem_sdiff.mp zf).2 zt
    exact ne ((mem_filter.mp (mem_inter.mp zi).1).2.symm.trans zj)

#print axioms rest
#print axioms four
#print axioms blocker
#print axioms force
end E628.PairRank
