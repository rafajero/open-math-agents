import Profile
/- Erdős 628 P38. Rafael Jerônimo (@rafajero) with Codex.
   Sharp visibility in the two-colour obstruction. -/
namespace E628.Sight
open Finset E628.Block E628.Partners
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W S K Y : Finset V} {v : V} {f : V → Fin 5} {p q : Fin 5}

theorem witnesses (rank : rk G W = 8) (ns : ¬ Split G W 6 3) (vw : v ∈ W)
    (eq : S = nb G W v) (st : Stable G S) (sy : S ⊆ Y) (yx : Y ⊆ W \ {v})
    (hf : TihanySeparator.Proper G Y f) (ne : p ≠ q)
    (kk : K ⊆ Y.filter fun x => f x = p ∨ f x = q)
    (high : 3 ≤ rk G (insert v K)) :
    ∃ R ⊆ Palette.rest S f p q, 5 ≤ R.card ∧
      (∀ s ∈ R, ∀ i ∈ ({p,q} : Finset (Fin 5)), ∃ u ∈ K \ S, G.Adj s u ∧ f u = i) ∧
      ∀ t ∈ W \ insert v K, ∃ z ∈ R, ¬ G.Adj t z := by
  have ky : K ⊆ Y := kk.trans (filter_subset _ _)
  have kw := ky.trans (yx.trans sdiff_subset)
  have vk : v ∉ K := fun h => (mem_sdiff.mp (yx (ky h))).2 (mem_singleton_self _)
  have inc : K.image f ⊆ {p,q} := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    simpa only [mem_insert,mem_singleton] using (mem_filter.mp (kk hx)).2
  have rr := runion G {v} K
  rw [singleton_union] at rr
  have one : rk G {v} ≤ 1 := stableLow G (by simp [Stable])
  have b : rk G K ≤ (K.image f).card := TihanyCompression.lower G
    (TihanySeparator.restrict G hf ky)
  have im := eq_of_subset_of_card_le inc (by rw [card_pair ne]; omega)
  let g : V → ℕ := fun x => (f x).val
  have hg : Proper G K g := fun x hx y hy e he => hf _ (ky hx) _ (ky hy) e (Fin.ext he)
  have sz : (K.image g).card < 3 := by
    change (K.image (Fin.val ∘ f)).card < 3
    rw [← image_image,im]
    exact card_image_le.trans_lt (by rw [card_pair ne]; decide)
  have comp := (completeMem G).mpr ⟨mem_sdiff.mpr ⟨vw,vk⟩,high⟩
  obtain ⟨h1,h2⟩ := visibleNeighbors G (by omega : 6+3 = rk G W + 1) kw comp hg sz
    (lowOutside G ns (insert_subset vw kw) high)
  let R := nb G (sig G K (W \ K) g) v
  have ss {s} (hs : s ∈ R) : s ∈ S := by
    obtain ⟨m,e⟩ := (nbMem G).mp hs
    rw [eq]
    exact (nbMem G).mpr ⟨(mem_sdiff.mp ((sigMem G).mp m).1).1,e⟩
  have hit : ∀ s ∈ R, ∀ i ∈ ({p,q} : Finset (Fin 5)), ∃ u ∈ K \ S, G.Adj s u ∧ f u = i := by
    intro s hs i hi
    rw [← im] at hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨u,uk,e,h⟩ := ((sigMem G).mp ((nbMem G).mp hs).1).2 _ (mem_image_of_mem g hx)
    exact ⟨u,mem_sdiff.mpr ⟨uk,fun us => st _ (ss hs) _ us e⟩,e,Fin.ext h⟩
  refine ⟨R,?_,h1,hit,h2⟩
  intro s hs
  have miss : f s ∉ ({p,q} : Finset (Fin 5)) := by
    intro bad
    obtain ⟨u,hu,e,h⟩ := hit s hs _ bad
    exact hf _ (sy (ss hs)) _ (ky (mem_sdiff.mp hu).1) e h.symm
  simp only [mem_insert,mem_singleton,not_or] at miss
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨ss hs,miss.1⟩,miss.2⟩

omit [Fintype V] [DecidableEq V] in
theorem exactFive {R : Finset V} (sub : R ⊆ Palette.rest S f p q)
    (big : 5 ≤ R.card) (small : (Palette.rest S f p q).card ≤ 5) :
    R = Palette.rest S f p q := eq_of_subset_of_card_le sub (small.trans big)

#print axioms witnesses
#print axioms exactFive
end E628.Sight
