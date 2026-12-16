import SyncFamily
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

/-- Points outside the domain may be hidden, but the colours on
visible representatives must stay distinct, even after renaming. -/
theorem lossBound (sys : System G W s t P B₀) (h : Target G W t T)
    (j : Target G W t U) (du : D ⊆ W \ U) (eq : trace D (P T) = trace D (P U)) :
    (T \ U).card ≤ (B₀ T \ D).card := by
  let I := B₀ T ∩ D
  have id' : I ⊆ D := inter_subset_right
  have ib : I ⊆ B₀ T := inter_subset_left
  have n : Set.InjOn (P U) (↑I : Set V) := fun _ i _ l e =>
    inject G sys h (ib i) (ib l) (transport eq.symm (id' i) (id' l) e)
  have sub := sdiff_subset_sdiff h.1 (Subset.refl U)
  have cl : G.IsClique (↑(T \ U) : Set V) :=
    fun _ i _ l => h.2.1 (mem_sdiff.mp i).1 (mem_sdiff.mp l).1
  have lo : rk G (T \ U) ≤ ((T \ U).image (P U)).card :=
    (color_minimum G _).2 ⟨P U,fun _ i _ l => sys.proper _ j _ (sub i) _ (sub l),rfl⟩
  rw [clRank G cl] at lo
  have dis : Disjoint (I.image (P U)) ((T \ U).image (P U)) := by
    apply disjoint_left.mpr
    intro i a b
    obtain ⟨x,xi,rfl⟩ := mem_image.mp a
    obtain ⟨y,yi,e⟩ := mem_image.mp b
    exact sys.proper _ j _ (du (id' xi)) _ (sub yi)
      (((commonMem G).mp (sys.inside _ h (ib xi))).2 _ (mem_sdiff.mp yi).1) e.symm
  have l := card_le_card (union_subset (image_subset_image (f:=P U) (id'.trans du))
    (image_subset_image sub))
  rw [card_union_of_disjoint dis,card_image_iff.mpr n,sys.size _ j] at l
  have q := card_sdiff_add_card_inter (B₀ T) D
  rw [sys.count _ h] at q
  change (B₀ T \ D).card + I.card = s at q
  omega

theorem visible (sys : System G W s t P B₀) (h : Target G W t T)
    (j : Target G W t U) (du : D ⊆ W \ U) (eq : trace D (P T) = trace D (P U))
    (full : B₀ T ⊆ D) : T = U := by
  have m := lossBound G sys h j du eq
  rw [sdiff_eq_empty_iff_subset.mpr full,card_empty] at m
  exact eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp
    (card_eq_zero.mp (Nat.eq_zero_of_le_zero m))) (by rw [h.2.2,j.2.2])

/-- At every overlap T can only agree with targets at distance at
most the number of its representatives removed from the overlap. -/
theorem budget (sys : System G W s t P B₀) (h : Target G W t T)
    (j : Target G W t U) (dt : B₀ T ⊆ D) (hu : H ⊆ W \ U)
    (eq : trace (D ∩ H) (P T) = trace (D ∩ H) (P U)) :
    (T \ U).card ≤ (B₀ T \ H).card := by
  have sub : B₀ T \ (D ∩ H) ⊆ B₀ T \ H :=
    fun _ i => mem_sdiff.mpr ⟨(mem_sdiff.mp i).1, fun x =>
      (mem_sdiff.mp i).2 (mem_inter.mpr ⟨dt (mem_sdiff.mp i).1,x⟩)⟩
  exact (lossBound G sys h j (inter_subset_right.trans hu) eq).trans (card_le_card sub)

#print axioms lossBound
#print axioms visible
#print axioms budget
end E628.Sync
