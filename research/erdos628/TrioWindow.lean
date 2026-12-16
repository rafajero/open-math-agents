import TrioPick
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


theorem rankThree (rank : rk G W = 8) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (hf : TihanySeparator.Proper G ((W \ K).erase u) f) (n : S.card = 3) :
    rk G (window W K u f S) = 3 := by
  let D := window W K u f S
  let A := (W \ K) \ D
  have sub : A ⊆ (W \ K).erase u := by
    intro x i
    obtain ⟨j,m⟩ := mem_sdiff.mp i
    exact mem_erase.mpr ⟨fun e => m (mem_filter.mpr ⟨j,Or.inl e⟩),j⟩
  have l : A.image f ⊆ S := by
    intro c i
    obtain ⟨x,j,rfl⟩ := mem_image.mp i
    obtain ⟨m,q⟩ := mem_sdiff.mp j
    exact Classical.byContradiction fun e => q (mem_filter.mpr ⟨m,Or.inr e⟩)
  have y : rk G A ≤ (A.image f).card :=
    TihanyCompression.lower G (fun _ a _ b => hf _ (sub a) _ (sub b))
  have cover : W ⊆ K ∪ (A ∪ D) := by
    intro x i
    simp only [A,mem_union,mem_sdiff];tauto
  have low := (rmono G cover).trans (runion G _ _)
  rw [clRank G ck,two] at low
  have m := runion G A D
  have g := y.trans (card_le_card l)
  have z : D.erase u ⊆ (W \ K).erase u := by
    intro x i
    obtain ⟨e,j⟩ := mem_erase.mp i
    exact mem_erase.mpr ⟨e,(mem_filter.mp j).1⟩
  have q : (D.erase u).image f ⊆ univ \ S := by
    intro c i
    obtain ⟨x,j,rfl⟩ := mem_image.mp i
    obtain ⟨e,k⟩ := mem_erase.mp j
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp k).2.resolve_left e⟩
  have b : rk G (D.erase u) ≤ ((D.erase u).image f).card :=
    TihanyCompression.lower G (fun _ a _ c => hf _ (z a) _ (z c))
  have s := b.trans (card_le_card q)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,n] at s
  have o : rk G {u} ≤ 1 := stableLow G (by
    intro x a y d e
    exact e.ne ((mem_singleton.mp a).trans (mem_singleton.mp d).symm))
  have d : D ⊆ D.erase u ∪ {u} := by
    intro x i
    simp only [mem_union,mem_erase,mem_singleton];tauto
  have r := (rmono G d).trans (runion G _ _)
  change rk G D = 3
  omega

theorem chooseWindow (sys : System G W 5 3 P B₀) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (big : 182 ≤ M.card) (all : ∀ T ∈ M, Hit G W K u T) :
    ∃ S : Finset (Fin 5), S.card = 3 ∧ ∃ N : Finset (Finset V),
      N ⊆ M ∧ 19 ≤ N.card ∧ ∀ T ∈ N, Good G W K u f B₀ S T := by
  classical
  let L := powersetCard 3 (univ : Finset (Fin 5))
  let N := fun S => M.filter (Good G W K u f B₀ S)
  have sub : M ⊆ L.biUnion N := by
    intro T i
    obtain ⟨S,j,g⟩ := pick G sys two ur hf (all T i)
    exact mem_biUnion.mpr ⟨S,j,mem_filter.mpr ⟨i,g⟩⟩
  have n : L.card = 10 := by
    unfold L
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    decide
  have size : ∃ S ∈ L, 19 ≤ (N S).card := by
    by_contra! small
    have h := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum
      (fun S j => Nat.le_of_lt_succ (small S j))))
    rw [sum_const,smul_eq_mul,n] at h
    omega
  obtain ⟨S,j,k⟩ := size
  exact ⟨S,(mem_powersetCard.mp j).2,N S,filter_subset _ _,k,fun _ m => (mem_filter.mp m).2⟩

#print axioms rankThree
#print axioms chooseWindow
end E628.Trio
