import TrioPivot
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

/-- Each facet of the four-clique has the opposite corner and at least
four further common neighbours, even if the prescribed corner was not
one of the five chosen representatives. -/
theorem facet (sys : System G W 5 3 P B₀) (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (h : Target G W 4 Q) (j : x ∈ Q) :
    Target G W 3 (Q.erase x) ∧ x ∈ common G W (Q.erase x) ∧
    4 ≤ (B₀ (Q.erase x) \ Q).card ∧
    ∀ w ∈ common G W (Q.erase x) \ Q, ¬ G.Adj x w := by
  have ht : Target G W 3 (Q.erase x) := by
    refine ⟨(erase_subset _ _).trans h.1,?_,by rw [card_erase_of_mem j,h.2.2]⟩
    exact fun _ i _ k => h.2.1 (mem_erase.mp i).2 (mem_erase.mp k).2
  have xc : x ∈ common G W (Q.erase x) := by
    refine (commonMem G).mpr ⟨mem_sdiff.mpr ⟨h.1 j,notMem_erase _ _⟩,?_⟩
    exact fun _ i => h.2.1 j (mem_erase.mp i).2 (mem_erase.mp i).1.symm
  refine ⟨ht,xc,?_,fun _ i => Ink.stable G ht.1 ht.2.1 ht.2.2 cap x xc _ (mem_sdiff.mp i).1⟩
  have sub : B₀ (Q.erase x) ∩ Q ⊆ {x} := by
    intro w i
    obtain ⟨b,q⟩ := mem_inter.mp i
    apply mem_singleton.mpr
    by_contra ne
    exact (mem_sdiff.mp ((commonMem G).mp (sys.inside _ ht b)).1).2 (mem_erase.mpr ⟨ne,q⟩)
  have d := card_le_card sub
  rw [card_singleton] at d
  have n := card_sdiff_add_card_inter (B₀ (Q.erase x)) Q
  rw [sys.count _ ht] at n
  omega

theorem apart (h : Target G W 4 Q) (ne : x ≠ y)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4) :
    Disjoint (common G W (Q.erase x) \ Q) (common G W (Q.erase y) \ Q) := by
  apply disjoint_left.mpr
  intro z p q
  have zc : z ∈ common G W Q := by
    refine (commonMem G).mpr ⟨mem_sdiff.mpr
      ⟨(mem_sdiff.mp ((commonMem G).mp (mem_sdiff.mp p).1).1).1,(mem_sdiff.mp p).2⟩,?_⟩
    intro w m
    by_cases e : w = x
    · exact ((commonMem G).mp (mem_sdiff.mp q).1).2 _ (mem_erase.mpr ⟨e.symm ▸ ne,m⟩)
    exact ((commonMem G).mp (mem_sdiff.mp p).1).2 _ (mem_erase.mpr ⟨e,m⟩)
  have d := cap _ (insert_subset (mem_sdiff.mp ((commonMem G).mp zc).1).1 h.1)
    (cliqueAdd G h.2.1 zc)
  rw [card_insert_of_notMem (mem_sdiff.mp p).2,h.2.2] at d
  omega

theorem complete (h : Target G W 3 T) (zT : z ∈ common G W T) :
    Target G W 4 (insert z T) := by
  obtain ⟨zw,n⟩ := mem_sdiff.mp ((commonMem G).mp zT).1
  exact ⟨insert_subset zw h.1,cliqueAdd G h.2.1 zT,by rw [card_insert_of_notMem n,h.2.2]⟩

#print axioms facet
#print axioms apart
#print axioms complete
end E628.Turn
