import SyncContacts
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

noncomputable def zone (G : SimpleGraph V) (W K : Finset V) (u : V)
    (f : V → Fin 5) (i j : Fin 5) := W \ region G W K u f i j

noncomputable def misses (W K : Finset V) (u : V) (f : V → Fin 5) (i j : Fin 5) :=
  (rejected G (zone G W K u f i j) (zone G W K u f j i) 5).card

noncomputable def saved (W K : Finset V) (u : V) (f : V → Fin 5) (i j : Fin 5) :=
  (agreeing G (zone G W K u f i j) (zone G W K u f j i) 5).card

noncomputable def total (W K : Finset V) (u : V) (f : V → Fin 5) (i j : Fin 5) :=
  (partitions G (zone G W K u f i j) 5).card

theorem lowerAt (sys : System G W 5 3 P B₀) (kw : K ⊆ W) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (ne : j ≠ i) :
    ∑ x ∈ band ((W \ K).erase u) f i ∩ common G W K,
      (aligned G K (band (far G W K) f j) x).card ≤ misses G W K u f i j := by
  have sub (k : Fin 5) : band (far G W K) f k ⊆ band ((W \ K).erase u) f k :=
    fun _ h => mem_filter.mpr ⟨farSub G ur (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  apply contacts G sys kw two (filter_subset _ _) (filter_subset _ _) (sub i) (sub j)
    (bandStable G hf (Subset.refl _)) (bandStable G hf (Subset.refl _))
  exact disjoint_left.mpr fun _ a b => ne ((mem_filter.mp b).2.symm.trans (mem_filter.mp a).2)

theorem row (sys : System G W 5 3 P B₀)
    (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (i : Fin 5) :
    12 * (band ((common G W K).erase u) f i).card ≤
      ∑ j ∈ univ.erase i, misses G W K u f i j := by
  have h := sum_le_sum (s:=univ.erase i) (fun j hj => lowerAt G sys kw two ur hf
    (mem_erase.mp hj).1)
  rw [sum_comm,sum_congr rfl (fun _ m => across G ur hf (mem_inter.mp m).1)] at h
  have eq : band ((W \ K).erase u) f i ∩ common G W K =
      band ((common G W K).erase u) f i := by
    ext x
    simp only [E628.Cross.band,mem_filter,mem_inter,mem_erase]
    exact ⟨fun l => ⟨⟨l.1.1.1,l.2⟩,l.1.2⟩,
      fun l => ⟨⟨⟨l.1.1,((commonMem G).mp l.1.2).1⟩,l.2⟩,l.1.2⟩⟩
  rw [eq] at h
  have l := sum_le_sum (s:=band ((common G W K).erase u) f i) (fun _ m =>
    twelve G rank ns cap kw ck two (mem_erase.mp (mem_filter.mp m).1).2)
  rw [sum_const,smul_eq_mul,mul_comm] at l
  exact l.trans h

omit [Fintype V] [DecidableEq V] in
theorem fibres (R : Finset V) (f : V → Fin 5) :
    ∑ i, (band R f i).card = R.card := by
  simp only [E628.Cross.band,sum_card_fiberwise_eq_card_filter,mem_univ,filter_true]

#print axioms lowerAt
#print axioms row
#print axioms fibres
end E628.Sync
