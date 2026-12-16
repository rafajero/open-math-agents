import SyncExtend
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

noncomputable def rejected (X H : Finset V) (s : ℕ) : Finset (Set (V × V)) := by
  classical
  exact partitions G X s \ agreeing G X H s

theorem exactSplit (X H : Finset V) (s : ℕ) :
    (rejected G X H s).card + (agreeing G X H s).card = (partitions G X s).card := by
  classical
  exact card_sdiff_add_card_eq_card fun _ i => ((agrees G).mp i).1

/-- Upper bound on extendible partitions. It is enough to lose
fewer representatives than the number of returning clique vertices. -/
theorem rejectMany (sys : System G W s t P B₀)
    (M : Finset (Finset V))
    (all : ∀ T ∈ M, Target G W t T ∧ X ⊆ W \ T ∧ B₀ T ⊆ X ∧
      (B₀ T \ H).card < (T ∩ H).card) :
    M.card ≤ (rejected G X H s).card := by
  classical
  apply card_le_card_of_injOn (fun T => trace X (P T))
  · intro T i
    obtain ⟨h,a,b,c⟩ := all T i
    exact mem_sdiff.mpr ⟨belongs G sys h a,fun d => c.not_ge (returned G sys h b d)⟩
  intro T i U j e
  exact visible G sys (all _ i).1 (all _ j).1 (all _ j).2.1 e (all _ i).2.2.1

theorem noReturn (sys : System G W s t P B₀)
    (M : Finset (Finset V))
    (all : ∀ T ∈ M, Target G W t T ∧ X ⊆ W \ T ∧
      common G W T ⊆ X ∩ H ∧ (T ∩ H).Nonempty) :
    M.card ≤ (rejected G X H s).card := by
  apply rejectMany G sys
  intro T i
  obtain ⟨h,x,c,n⟩ := all T i
  have a := (sys.inside _ h).trans c
  refine ⟨h,x,a.trans inter_subset_left,?_⟩
  rw [sdiff_eq_empty_iff_subset.mpr (a.trans inter_subset_right),card_empty]
  exact card_pos.mpr n

theorem exposed (two : K.card = 2) (dy : D ⊆ far G W K)
    (ca : C ⊆ A) (db : D ⊆ B) (sa : Stable G A) (sb : Stable G B)
    (h : Target G W 3 T) (tq : T ⊆ A ∪ (D ∪ K))
    (td : (T ∩ D).Nonempty) :
    common G W T ⊆ (W \ (A ∪ (D ∪ K))) ∩ (W \ (B ∪ (C ∪ K))) := by
  intro z zt
  have v : z ∈ Both W K A B C D := by
    by_contra zo
    have b := (hidden G two dy ca db sa sb h tq zt zo).1
    obtain ⟨x,i⟩ := td
    exact sb _ b _ (db (mem_inter.mp i).2) (((commonMem G).mp zt).2 x (mem_inter.mp i).1)
  simp only [Both,mem_sdiff,mem_union,mem_inter] at v ⊢
  tauto

#print axioms exactSplit
#print axioms rejectMany
#print axioms noReturn
#print axioms exposed
end E628.Sync
