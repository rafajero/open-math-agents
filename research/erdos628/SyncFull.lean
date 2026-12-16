import SyncLoss
/- Erdős 628 P61. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Sync
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

open E628.SameRow
open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
variable [Fintype V] {U Q H X L : Finset V} {s t : ℕ}
variable {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}

def MatchOn (P : Finset V → V → ℕ) (W T U : Finset V) : Prop :=
  trace (W \ (T ∪ U)) (P T) = trace (W \ (T ∪ U)) (P U)

omit [Fintype V] in
theorem reverse (e : MatchOn P W T U) : MatchOn P W U T := by
  unfold MatchOn at *
  rw [union_comm]
  exact e.symm

/-- Agreement on the full overlap consumes *all* available hidden
positions. Every new point must be one of the original representatives. -/
theorem saturate (sys : System G W s t P B₀) (h : Target G W t T)
    (j : Target G W t U) (e : MatchOn P W T U) : U \ T ⊆ B₀ T := by
  have bound := lossBound G sys h j
    (sdiff_subset_sdiff (Subset.refl W) (show U ⊆ T ∪ U from subset_union_right)) e
  have sub : B₀ T \ (W \ (T ∪ U)) ⊆ U \ T := by
    intro x i
    obtain ⟨xb,n⟩ := mem_sdiff.mp i
    obtain ⟨xw,xt⟩ := mem_sdiff.mp ((commonMem G).mp (sys.inside _ h xb)).1
    by_cases xu : x ∈ U
    · exact mem_sdiff.mpr ⟨xu,xt⟩
    exact False.elim (n (mem_sdiff.mpr ⟨xw,fun b => (mem_union.mp b).elim xt xu⟩))
  have a := card_sdiff_add_card_inter T U
  have b := card_sdiff_add_card_inter U T
  rw [inter_comm] at b
  rw [h.2.2] at a
  rw [j.2.2] at b
  rw [← eq_of_subset_of_card_le sub (by omega)]
  exact sdiff_subset

theorem unite (sys : System G W s t P B₀) (h : Target G W t T)
    (j : Target G W t U) (e : MatchOn P W T U) (xt : x ∈ T) (yu : y ∈ U)
    (ne : x ≠ y) : G.Adj x y := by
  by_cases yt : y ∈ T
  · exact h.2.1 xt yt ne
  have m := sys.inside _ h (saturate G sys h j e (mem_sdiff.mpr ⟨yu,yt⟩))
  exact (((commonMem G).mp m).2 _ xt).symm

/-- Pairwise matching on full complements forces the whole union
to be a clique, regardless of any choices of names of colours. -/
theorem compatibleBound (sys : System G W s t P B₀)
    (cap : ∀ X ⊆ W, G.IsClique (X : Set V) → X.card ≤ k)
    (M : Finset (Finset V)) (all : ∀ T ∈ M, Target G W t T)
    (agree : ∀ T ∈ M, ∀ U ∈ M, MatchOn P W T U) :
    (M.biUnion id).card ≤ k ∧ M.card ≤ k.choose t := by
  let A := M.biUnion id
  have aw : A ⊆ W := by
    intro x i
    obtain ⟨T,h,z⟩ := mem_biUnion.mp i
    exact (all T h).1 z
  have cl : G.IsClique (A : Set V) := by
    intro x i y j ne
    obtain ⟨T,h,z⟩ := mem_biUnion.mp i
    obtain ⟨U,l,w⟩ := mem_biUnion.mp j
    exact unite G sys (all T h) (all U l) (agree T h U l) z w ne
  have small := cap A aw cl
  have sub : M ⊆ powersetCard t A := by
    intro T i
    exact mem_powersetCard.mpr ⟨fun _ h => mem_biUnion.mpr ⟨T,i,h⟩,(all T i).2.2⟩
  have count := card_le_card sub
  rw [card_powersetCard] at count
  exact ⟨small,count.trans (Nat.choose_le_choose t small)⟩

#print axioms reverse
#print axioms saturate
#print axioms unite
#print axioms compatibleBound
end E628.Sync
