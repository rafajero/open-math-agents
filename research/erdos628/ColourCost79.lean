import ExchangeRoute
/- P79, Rafael Jerônimo (@rafajero) with Codex. Uses the finite palette
   interface from @rautej1 and the rank calculus of R2 by @aptimass. -/
namespace E628.Six79
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {P C E Y D S : Finset V} {k : ℕ} {f : V → Fin k} {s : V}

theorem price (r : rk G P = k + 2) (p : TihanySeparator.Proper G (P \ E) f)
    (L : Finset (Fin k)) (cut : ∀ v ∈ P \ E, f v ∈ L → v ∈ C) :
    2 + L.card ≤ rk G C + rk G (E \ C) := by
  let Z := (P \ E) \ C
  have col : Z.image f ⊆ univ \ L := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨mem_univ _,fun e => b (cut v a e)⟩
  have z : rk G Z ≤ (Z.image f).card :=
    TihanyCompression.lower G (TihanySeparator.restrict G p sdiff_subset)
  have c := card_le_card col
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at c
  have l : L.card ≤ k := by simpa using card_le_card (subset_univ L)
  have a : P ⊆ C ∪ (E \ C ∪ Z) := by
    intro v hv
    simp only [Z, mem_union,mem_sdiff]
    tauto
  have b := (rmono G a).trans (runion G _ _)
  have d := runion G (E \ C) Z
  omega

theorem dropOne (p : TihanySeparator.Proper G (P \ E) f) (i : Fin k)
    (cut : ∀ v ∈ P \ E, f v = i → v ∈ C)
    (rest : ∀ v ∈ E, v ≠ s → v ∈ C) :
    rk G ((P \ C).erase s) < k := by
  let Z := (P \ C).erase s
  have sub : Z ⊆ P \ E := by
    intro v hv
    obtain ⟨a,b⟩ := mem_erase.mp hv
    obtain ⟨c,d⟩ := mem_sdiff.mp b
    exact mem_sdiff.mpr ⟨c,fun t => d (rest v t a)⟩
  have col : Z.image f ⊆ univ.erase i := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp (mem_erase.mp hv).2).2 (cut v (sub hv) e),mem_univ _⟩
  have a : rk G Z ≤ (Z.image f).card :=
    TihanyCompression.lower G (TihanySeparator.restrict G p sub)
  have b := card_le_card col
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at b
  have := i.isLt
  change rk G Z < k
  omega

theorem pin (low : rk G (Y.erase s) < k) (sub : D ⊆ Y) (high : k ≤ rk G D) : s ∈ D := by
  by_contra h
  exact low.not_ge (high.trans (rmono G (show D ⊆ Y.erase s from
    fun v hv => mem_erase.mpr ⟨fun e => h (e ▸ hv),sub hv⟩)))

theorem floorRank (r : rk G P = k + 2) (l : rk G C ≤ 2) : k ≤ rk G (P \ C) := by
  have sub : P ⊆ C ∪ (P \ C) := by
    intro v hv
    simp only [mem_union,mem_sdiff]
    tauto
  have := (rmono G sub).trans (runion G _ _)
  omega

theorem upperOne (low : rk G (Y.erase s) < k) : rk G Y ≤ k := by
  have sub : Y ⊆ Y.erase s ∪ {s} := by
    intro v hv
    simp only [mem_union,mem_erase,mem_singleton]
    tauto
  have one : rk G {s} ≤ 1 := stableLow G (by simp [Stable])
  have := (rmono G sub).trans (runion G _ _)
  omega

#print axioms price
#print axioms dropOne
#print axioms pin
#print axioms floorRank
#print axioms upperOne
end E628.Six79
