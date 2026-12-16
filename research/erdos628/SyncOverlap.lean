import SyncRank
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

variable {f : V → Fin 5} {i j : Fin 5}

theorem bothSpare (a : Stable G (X \ H)) (b : Stable G (H \ X)) :
    (partitions G (X ∩ H) s).card ≤ (shared G X H (s+1)).card := by
  classical
  have right := spare G (s:=s) b
  rw [inter_comm H X] at right
  exact card_le_card (subset_inter (spare G a) right)

/-- On a common four-chromatic overlap, count partitions only once,
even when they admit many extensions. At least nineteen partitions
extend to exactly one side, in addition to every four-colouring. -/
theorem nineteen (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    ∃ i j, j ≠ i ∧
      let X := zone G W K u f i j
      let H := zone G W K u f j i
      let Z := X ∩ H
      rk G Z = 4 ∧
      19 ≤ (exclusive G X H 5).card + (exclusive G H X 5).card ∧
      1 ≤ (partitions G Z 4).card ∧
      (partitions G Z 4).card ≤ (shared G X H 5).card ∧
      19 + (shared G X H 5).card ≤ (partitions G Z 5).card := by
  obtain ⟨P,B₀,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  obtain ⟨i,j,ne,d⟩ := pairDemand G rank ns cap kw ck two ur hf
  have k := d.trans (Nat.add_le_add (projectAt G sys kw two ur hf ne)
    (projectAt G sys kw two ur hf ne.symm))
  have eq := rankFour G rank ck two ur hf ne
  refine ⟨i,j,ne,eq,k,?_,bothSpare G (stableDiff G hf ur i j) (stableDiff G hf ur j i),
    (Nat.add_le_add_right k _).trans (splitCount G _ _ _)⟩
  let Z := zone G W K u f i j ∩ zone G W K u f j i
  obtain ⟨g,hg,c⟩ := (color_minimum G Z).1
  change (Z.image g).card = rk G Z at c
  exact card_pos.mpr ⟨_,canonical G _ _ g hg (c.trans eq).le⟩

#print axioms bothSpare
#print axioms nineteen
end E628.Sync
