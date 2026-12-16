import TurnRestore
/- Erdős 628, P63. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Turn
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]
variable {L₀ : Finset (Fin 5)}

/-- Every restored vertex of every triangle is individually critical.
The same five-colouring of W minus Q works for all restoration choices. -/
theorem essential (sys : System G W 5 3 P B₀) (rank : rk G W = 8)
    (five : rk G (W \ X) = 5) (xs : X ⊆ W)
    (hf : TihanySeparator.Proper G X f) (im : X.image f ⊆ S) (n : S.card = 3)
    (l : L₀ ⊆ S) (q : Target G W 3 Q) (qx : Q ⊆ X) :
    let J := restore W X f L₀
    rk G J = 5 + L₀.card ∧ rk G (J \ Q) = 5 ∧
    ∀ x ∈ Q, f x ∈ L₀ → rk G (J.erase x) + 1 = rk G J := by
  let J := restore W X f L₀
  have a : rk G J = 5 + L₀.card := restoreRank G rank five hf im n l
  have jw : J ⊆ W := union_subset sdiff_subset ((filter_subset _ _).trans xs)
  have high : W \ X ⊆ J \ Q := fun _ i => mem_sdiff.mpr
    ⟨mem_union_left _ i,fun k => (mem_sdiff.mp i).2 (qx k)⟩
  have b : rk G (J \ Q) = 5 := by
    have r := rmono G high
    have t : rk G (W \ Q) ≤ ((W \ Q).image (P Q)).card :=
      TihanyCompression.lower G (sys.proper Q q)
    rw [sys.size _ q] at t
    exact le_antisymm ((rmono G (sdiff_subset_sdiff jw (Subset.refl _))).trans t)
      (five ▸ r : 5 ≤ rk G (J \ Q))
  have inc : (J ∩ Q).image f ⊆ L₀ := by
    intro t i
    obtain ⟨v,j,rfl⟩ := mem_image.mp i
    obtain ⟨vj,vq⟩ := mem_inter.mp j
    exact (mem_filter.mp ((mem_union.mp vj).resolve_left
      (fun m => (mem_sdiff.mp m).2 (qx vq)))).2
  have inj : Set.InjOn f (↑(J ∩ Q) : Set V) := by
    intro y i z j e
    have u := (mem_inter.mp i).2
    have v := (mem_inter.mp j).2
    by_contra ne
    exact hf y (qx u) z (qx v) (q.2.1 u v ne) e
  have small := card_le_card inc
  rw [card_image_of_injOn inj] at small
  refine ⟨a,b,?_⟩
  intro x xq fx
  have xj : x ∈ J := mem_union_right _ (mem_filter.mpr ⟨qx xq,fx⟩)
  have upper : J.erase x ⊆ (J \ Q) ∪ (J ∩ Q).erase x := by
    intro t i
    obtain ⟨ne,tj⟩ := mem_erase.mp i
    by_cases m : t ∈ Q
    · exact mem_union_right _ (mem_erase.mpr ⟨ne,mem_inter.mpr ⟨tj,m⟩⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨tj,m⟩)
  have cq : G.IsClique (↑((J ∩ Q).erase x) : Set V) :=
    fun _ i _ j => q.2.1 (mem_inter.mp (mem_erase.mp i).2).2 (mem_inter.mp (mem_erase.mp j).2).2
  have d := (rmono G upper).trans (runion G _ _)
  have e := mem_inter.mpr ⟨xj,xq⟩
  rw [clRank G cq,card_erase_of_mem e] at d
  have pos := card_pos.mpr (show (J ∩ Q).Nonempty from ⟨x,e⟩)
  have cov : J ⊆ J.erase x ∪ {x} := by
    intro t i
    by_cases tx : t = x
    · exact mem_union_right _ (mem_singleton.mpr tx)
    exact mem_union_left _ (mem_erase.mpr ⟨tx,i⟩)
  have one : rk G {x} ≤ 1 := stableLow G (by
    intro u i v j r
    exact r.ne ((mem_singleton.mp i).trans (mem_singleton.mp j).symm))
  have t := (rmono G cov).trans ((runion G _ _).trans (Nat.add_le_add le_rfl one))
  change rk G (J.erase x) + 1 = rk G J
  omega

#print axioms essential
end E628.Turn
