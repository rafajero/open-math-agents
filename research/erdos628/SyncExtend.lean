import SyncCeiling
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

/-- All actual partitions on X admitting some proper colouring of H
with the same equivalence relation on their common vertices. -/
noncomputable def agreeing (X H : Finset V) (s : ℕ) : Finset (Set (V × V)) := by
  classical
  exact (partitions G X s).filter fun r =>
    ∃ g : V → ℕ, Proper G H g ∧ (H.image g).card ≤ s ∧
      ∀ x ∈ X ∩ H, ∀ y ∈ X ∩ H, g x = g y ↔ (x,y) ∈ r

theorem agrees {r : Set (V × V)} : r ∈ agreeing G X H s ↔
    r ∈ partitions G X s ∧ ∃ g : V → ℕ, Proper G H g ∧ (H.image g).card ≤ s ∧
      ∀ x ∈ X ∩ H, ∀ y ∈ X ∩ H, g x = g y ↔ (x,y) ∈ r := by
  classical
  exact mem_filter

theorem belongs (sys : System G W s t P B₀) (h : Target G W t T)
    (xt : X ⊆ W \ T) : trace X (P T) ∈ partitions G X s :=
  canonical G X s _ (fun _ i _ j => sys.proper _ h _ (xt i) _ (xt j))
    ((card_le_card (image_subset_image xt)).trans (sys.size _ h).le)

/-- Any colouring on H that keeps the visible representatives
separate must also find different colours for the returning clique. -/
theorem returned (sys : System G W s t P B₀) (h : Target G W t T)
    (bx : B₀ T ⊆ X) (ext : trace X (P T) ∈ agreeing G X H s) :
    (T ∩ H).card ≤ (B₀ T \ H).card := by
  obtain ⟨_,g,hg,c,e⟩ := (agrees G).mp ext
  let I := B₀ T ∩ H
  have sub : I ⊆ H := inter_subset_right
  have ib : I ⊆ B₀ T := inter_subset_left
  have xh : I ⊆ X ∩ H := inter_subset_inter bx (Subset.refl _)
  have n : Set.InjOn g (↑I : Set V) := fun _ i _ j u =>
    inject G sys h (ib i) (ib j) ((e _ (xh i) _ (xh j)).mp u).2.2
  have cl : G.IsClique (↑(T ∩ H) : Set V) :=
    fun _ i _ j => h.2.1 (mem_inter.mp i).1 (mem_inter.mp j).1
  have lo : rk G (T ∩ H) ≤ ((T ∩ H).image g).card :=
    (color_minimum G _).2 ⟨g,fun _ i _ j => hg _ (mem_inter.mp i).2 _ (mem_inter.mp j).2,rfl⟩
  rw [clRank G cl] at lo
  have dis : Disjoint (I.image g) ((T ∩ H).image g) := by
    apply disjoint_left.mpr
    intro w i j
    obtain ⟨x,xi,rfl⟩ := mem_image.mp i
    obtain ⟨y,yi,a⟩ := mem_image.mp j
    exact hg _ (sub xi) _ (mem_inter.mp yi).2
      (((commonMem G).mp (sys.inside _ h (ib xi))).2 _ (mem_inter.mp yi).1) a.symm
  have z := card_le_card (union_subset (image_subset_image (f:=g) sub)
    (image_subset_image (show T ∩ H ⊆ H from inter_subset_right)))
  rw [card_union_of_disjoint dis,card_image_iff.mpr n] at z
  have q := card_sdiff_add_card_inter (B₀ T) H
  rw [sys.count _ h] at q
  change (B₀ T \ H).card + I.card = s at q
  omega

#print axioms agrees
#print axioms belongs
#print axioms returned
end E628.Sync
