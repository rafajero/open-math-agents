import SyncUnion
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

/-- A stable difference can be added using one fresh label. -/
theorem spare (ind : Stable G (X \ H)) :
    partitions G (X ∩ H) s ⊆ projected G X H (s+1) := by
  classical
  intro r m
  obtain ⟨_,g,hg,b,rfl⟩ := mem_filter.mp m
  let D := X ∩ H
  let c := (D.image g).sup id + 1
  let l := fun x => if x ∈ D then g x else c
  have free (x) (i : x ∈ D) : g x ≠ c := by
    have : g x ≤ (D.image g).sup id := le_sup (f:=id) (mem_image_of_mem g i)
    unfold c
    omega
  have prop : Proper G X l := by
    intro x i y j e
    by_cases a : x ∈ D
    · by_cases d : y ∈ D
      · simpa only [l,if_pos a,if_pos d] using hg x a y d e
      simpa only [l,if_pos a,if_neg d] using free _ a
    by_cases d : y ∈ D
    · simpa only [l,if_neg a,if_pos d] using (free _ d).symm
    exact False.elim (ind _ (mem_sdiff.mpr ⟨i,fun k => a (mem_inter.mpr ⟨i,k⟩)⟩)
      _ (mem_sdiff.mpr ⟨j,fun k => d (mem_inter.mpr ⟨j,k⟩)⟩) e)
  have small : X.image l ⊆ insert c (D.image g) := by
    intro k a
    obtain ⟨x,_,rfl⟩ := mem_image.mp a
    by_cases h : x ∈ D
    · rw [show l x = g x from if_pos h]
      exact mem_insert_of_mem (mem_image_of_mem _ h)
    exact mem_insert.mpr (Or.inl (if_neg h))
  refine mem_filter.mpr ⟨mem_univ _,l,prop,
    (card_le_card small).trans ((card_insert_le _ _).trans (Nat.add_le_add_right b 1)),?_⟩
  ext ⟨x,y⟩
  change (x ∈ D ∧ y ∈ D ∧ l x = l y) ↔ x ∈ D ∧ y ∈ D ∧ g x = g y
  exact and_congr_right fun a => and_congr_right fun d => by simp [l,a,d]

theorem stableDiff (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (ur : u ∈ common G W K) (i j : Fin 5) :
    Stable G (zone G W K u f i j \ zone G W K u f j i) := by
  have sub : zone G W K u f i j \ zone G W K u f j i ⊆ band ((W \ K).erase u) f j := by
    intro x m
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    obtain ⟨w,d⟩ := mem_sdiff.mp a
    have k : x ∈ region G W K u f j i := Classical.byContradiction fun l => b (mem_sdiff.mpr ⟨w,l⟩)
    rcases mem_union.mp k with h|h
    · exact h
    rcases mem_union.mp h with h|h
    · exact False.elim (d (mem_union_left _ (mem_filter.mpr
        ⟨farSub G ur (mem_filter.mp h).1,(mem_filter.mp h).2⟩)))
    exact False.elim (d (mem_union_right _ (mem_union_right _ h)))
  exact fun _ a _ b => bandStable G hf (Subset.refl _) _ (sub a) _ (sub b)

#print axioms spare
#print axioms stableDiff
end E628.Sync
