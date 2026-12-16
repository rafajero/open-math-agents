import SyncEleven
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


/-- Partitions on the intersection that extend on one side. -/
noncomputable def projected (X H : Finset V) (s : ℕ) : Finset (Set (V × V)) := by
  classical
  exact univ.filter fun r => ∃ g : V → ℕ, Proper G X g ∧ (X.image g).card ≤ s ∧
    trace (X ∩ H) g = r

noncomputable def exclusive (X H : Finset V) (s : ℕ) :=
  by
    classical
    exact projected G X H s \ projected G H X s

theorem projection (X H : Finset V) (s : ℕ) :
    projected G X H s ⊆ partitions G (X ∩ H) s := by
  classical
  intro r i
  obtain ⟨_,g,hg,c,rfl⟩ := mem_filter.mp i
  exact canonical G _ _ _ (fun _ a _ b => hg _ (mem_inter.mp a).1 _ (mem_inter.mp b).1)
    ((card_le_card (image_subset_image inter_subset_left)).trans c)

theorem onlyOne (sys : System G W s t P B₀)
    (M : Finset (Finset V))
    (all : ∀ T ∈ M, Target G W t T ∧ X ⊆ W \ T ∧
      common G W T ⊆ X ∩ H ∧ (T ∩ H).Nonempty) :
    M.card ≤ (exclusive G X H s).card := by
  classical
  apply card_le_card_of_injOn (fun T => trace (X ∩ H) (P T))
  · intro T i
    obtain ⟨h,a,b,c⟩ := all T i
    have bx := (sys.inside T h).trans b
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,P T,
      fun _ u _ v => sys.proper T h _ (a u) _ (a v),
      (card_le_card (image_subset_image a)).trans (sys.size T h).le,rfl⟩,?_⟩
    intro bad
    obtain ⟨_,g,hg,k,e⟩ := mem_filter.mp bad
    rw [inter_comm] at e
    have ext : trace X (P T) ∈ agreeing G X H s := by
      refine (agrees G).mpr ⟨belongs G sys h a,g,hg,k,?_⟩
      intro x xh y yh
      exact ⟨fun l => ⟨(mem_inter.mp xh).1,(mem_inter.mp yh).1,transport e xh yh l⟩,
        fun l => transport e.symm xh yh l.2.2⟩
    have d := returned G sys h (bx.trans inter_subset_left) ext
    rw [sdiff_eq_empty_iff_subset.mpr (bx.trans inter_subset_right),card_empty] at d
    exact (card_pos.mpr c).not_ge d
  intro T i U j e
  exact visible G sys (all _ i).1 (all _ j).1 (inter_subset_left.trans (all _ j).2.1) e
    ((sys.inside T (all T i).1).trans (all T i).2.2.1)

#print axioms projection
#print axioms onlyOne
end E628.Sync
