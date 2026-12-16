import TrioFar
/- Erdős 628, P62. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Trio
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]

theorem commonFive (sys : System G W 5 3 P B₀)
    (a : Stable G (X \ H)) (b : Stable G (H \ X))
    (all : ∀ T ∈ M, Target G W 3 T ∧ X ⊆ W \ T ∧
      common G W T ⊆ X ∩ H ∧ H ⊆ W \ T) :
    M.card + (partitions G (X ∩ H) 4).card ≤ (shared G X H 5).card := by
  classical
  have right := spare G (s:=4) b
  rw [inter_comm H X] at right
  have sub : partitions G (X ∩ H) 4 ⊆ shared G X H 5 :=
    subset_inter (spare G a) right
  rw [← card_sdiff_add_card_eq_card sub]
  apply Nat.add_le_add_right
  apply card_le_card_of_injOn (fun T => trace (X ∩ H) (P T))
  · intro T i
    obtain ⟨h,c,d,e⟩ := all T i
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,P T,
      fun _ u _ v => sys.proper T h _ (c u) _ (c v),
      (card_le_card (image_subset_image c)).trans (sys.size T h).le,rfl⟩,
      mem_filter.mpr ⟨mem_univ _,P T,fun _ u _ v => sys.proper T h _ (e u) _ (e v),
      (card_le_card (image_subset_image e)).trans (sys.size T h).le,by rw [inter_comm]⟩⟩,?_⟩
    intro bad
    obtain ⟨_,g,_,k,eq⟩ := mem_filter.mp bad
    have inn := (sys.inside T h).trans d
    have l := (traceBound eq inn).trans ((card_le_card (image_subset_image inn)).trans k)
    rw [sys.full T h,sys.size T h] at l
    omega
  intro T i U j e
  exact visible G sys (all _ i).1 (all _ j).1 (inter_subset_left.trans (all _ j).2.1) e
    ((sys.inside T (all T i).1).trans (all T i).2.2.1)

noncomputable def fee (K R Y : Finset V) (f : V → Fin 5) (i j : Fin 5) :=
  vol G K (band R f i) (band Y f j)

theorem shareAt (sys : System G W 5 3 P B₀) (kw : K ⊆ W) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (ne : j ≠ i) :
    let X := zone G W K u f i j
    let H := zone G W K u f j i
    fee G K (far G W K) (far G W K) f i j + (partitions G (X ∩ H) 4).card ≤
      (shared G X H 5).card := by
  have sub (k : Fin 5) : band (far G W K) f k ⊆ band ((W \ K).erase u) f k :=
    fun _ h => mem_filter.mpr ⟨farSub G ur (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have dis : Disjoint (band ((W \ K).erase u) f i) (band ((W \ K).erase u) f j) :=
    disjoint_left.mpr fun _ a b => ne ((mem_filter.mp b).2.symm.trans (mem_filter.mp a).2)
  obtain ⟨M,n,p⟩ := farFamily G kw two (filter_subset _ _) (filter_subset _ _) (sub i) (sub j)
    (bandStable G hf (Subset.refl _)) (bandStable G hf (Subset.refl _)) dis
  dsimp only [fee,vol,E628.Cross.band]
  rw [n]
  exact commonFive G sys (stableDiff G hf ur i j) (stableDiff G hf ur j i) p

#print axioms commonFive
#print axioms shareAt
end E628.Trio
