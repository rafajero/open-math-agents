import SyncReverse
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

noncomputable def eligible (W K A B : Finset V) (B₀ : Finset V → Finset V) :=
  (A ∩ common G W K).filter fun x => (B₀ (insert x K) ∩ (B ∩ common G W K)).Nonempty

theorem possible (sys : System G W 5 3 P B₀) (two : K.card = 2)
    (aj : A ⊆ W \ K) (dy : D ⊆ far G W K)
    (ca : C ⊆ A) (db : D ⊆ B) (sa : Stable G A) (sb : Stable G B)
    (h : Target G W 3 T) (tq : T ⊆ A ∪ (D ∪ K))
    (j : Target G W 3 U) (uq : U ⊆ (A ∪ (D ∪ K)) ∪ (B ∪ (C ∪ K)))
    (e : trace (Both W K A B C D) (P T) = trace (Both W K A B C D) (P U))
    (ne : T ≠ U) : ∃ x ∈ eligible G W K A B B₀, T = insert x K := by
  have notAll : ¬ B₀ T ⊆ Both W K A B C D := fun m => ne
    (visible G sys h j (sdiff_subset_sdiff (Subset.refl _) uq) e m)
  obtain ⟨z,zb,zo⟩ := not_subset.mp notAll
  have zt := sys.inside _ h zb
  obtain ⟨zB,sub⟩ := hidden G two dy ca db sa sb h tq zt zo
  obtain ⟨x,i,eq⟩ := spoke G two aj sa h sub
  subst T
  have zr : z ∈ common G W K := by
    obtain ⟨m,n⟩ := (commonMem G).mp zt
    exact (commonMem G).mpr ⟨sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _) m,
      fun _ l => n _ (mem_insert_of_mem l)⟩
  exact ⟨x,mem_filter.mpr ⟨i,z,mem_inter.mpr ⟨zb,mem_inter.mpr ⟨zB,zr⟩⟩⟩,rfl⟩

def Collision (W Q H : Finset V) (P : Finset V → V → ℕ) (r : Set (V × V)) :=
  ∃ T U, Target G W 3 T ∧ T ⊆ Q ∧ Target G W 3 U ∧ U ⊆ H ∧ T ≠ U ∧
    trace (W \ (Q ∪ H)) (P T) = r ∧ trace (W \ (Q ∪ H)) (P U) = r

theorem ceiling (sys : System G W 5 3 P B₀) (two : K.card = 2)
    (aj : A ⊆ W \ K) (dy : D ⊆ far G W K)
    (ca : C ⊆ A) (db : D ⊆ B) (sa : Stable G A) (sb : Stable G B)
    (M : Finset (Set (V × V)))
    (all : ∀ r ∈ M, Collision G W (A ∪ (D ∪ K)) (B ∪ (C ∪ K)) P r) :
    M.card ≤ (eligible G W K A B B₀).card := by
  classical
  let g := fun x => trace (Both W K A B C D) (P (insert x K))
  have sub : M ⊆ (eligible G W K A B B₀).image g := by
    intro r i
    obtain ⟨T,U,h,tq,j,uq,ne,l,m⟩ := all r i
    obtain ⟨x,a,b⟩ := possible G sys two aj dy ca db sa sb h tq j
      (uq.trans subset_union_right) (l.trans m.symm) ne
    exact mem_image.mpr ⟨x,a,by subst T; exact l⟩
  exact (card_le_card sub).trans card_image_le

theorem twoSides (sys : System G W 5 3 P B₀) (two : K.card = 2)
    (aj : A ⊆ W \ K) (bj : B ⊆ W \ K)
    (cy : C ⊆ far G W K) (dy : D ⊆ far G W K)
    (ca : C ⊆ A) (db : D ⊆ B) (sa : Stable G A) (sb : Stable G B)
    (M : Finset (Set (V × V)))
    (all : ∀ r ∈ M, Collision G W (A ∪ (D ∪ K)) (B ∪ (C ∪ K)) P r) :
    M.card ≤ min (eligible G W K A B B₀).card (eligible G W K B A B₀).card := by
  refine le_min (ceiling G sys two aj dy ca db sa sb M all)
    (ceiling G sys two bj cy db ca sb sa M ?_)
  intro r i
  obtain ⟨T,U,h,tq,j,uq,ne,l,m⟩ := all r i
  exact ⟨U,T,j,uq,h,tq,Ne.symm ne,by rw [union_comm (B ∪ _)];exact m,
    by rw [union_comm (B ∪ _)];exact l⟩

#print axioms possible
#print axioms ceiling
#print axioms twoSides
end E628.Sync
