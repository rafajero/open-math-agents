import TrioSignature
/- Erdős 628, P62. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Trio
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]

omit [Fintype V] in
theorem separated (h : X ⊆ W \ T) (n : (T ∩ X).Nonempty) : False := by
  obtain ⟨_,i⟩ := n
  exact (mem_sdiff.mp (h (mem_inter.mp i).2)).2 (mem_inter.mp i).1

theorem distinctAt (sys : System G W 5 3 P B₀) (kw : K ⊆ W) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (ne : j ≠ i) :
    Sync.demand G W K u f i j + Sync.demand G W K u f j i +
      fee G K (far G W K) (far G W K) f i j ≤
        (signatures G W (overlap G W K u f i j)).card := by
  obtain ⟨A,c,h⟩ := collectAt G kw two ur hf ne
  obtain ⟨B,d,k⟩ := collectAt G kw two ur hf ne.symm
  have sub (k : Fin 5) : band (far G W K) f k ⊆ band ((W \ K).erase u) f k :=
    fun _ h => mem_filter.mpr ⟨farSub G ur (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have dis : Disjoint (band ((W \ K).erase u) f i) (band ((W \ K).erase u) f j) :=
    disjoint_left.mpr fun _ a b => ne ((mem_filter.mp b).2.symm.trans (mem_filter.mp a).2)
  obtain ⟨M,n,p⟩ := farFamily G kw two (filter_subset _ _) (filter_subset _ _) (sub i) (sub j)
    (bandStable G hf (Subset.refl _)) (bandStable G hf (Subset.refl _)) dis
  change fee G K (far G W K) (far G W K) f i j = M.card at n
  have ab : Disjoint A B :=
    disjoint_left.mpr fun _ a b => separated (h _ a).2.1 (k _ b).2.2.2
  have m : Disjoint (A ∪ B) M := by
    apply disjoint_left.mpr
    intro T l r
    rcases mem_union.mp l with a|b
    · exact separated (p _ r).2.2.2 (h _ a).2.2.2
    exact separated (p _ r).2.1 (k _ b).2.2.2
  rw [c,d,n,← card_union_of_disjoint ab,← card_union_of_disjoint m]
  apply card_le_card
  intro T l
  rcases mem_union.mp l with ab'|r
  · rcases mem_union.mp ab' with a|b
    · obtain ⟨t,sub',v,_⟩ := h _ a
      exact realized G sys t (inter_subset_left.trans sub') v
    obtain ⟨t,sub',v,_⟩ := k _ b
    rw [inter_comm] at v
    exact realized G sys t (inter_subset_right.trans sub') v
  obtain ⟨t,sub',v,_⟩ := p _ r
  exact realized G sys t (inter_subset_left.trans sub') v

#print axioms separated
#print axioms distinctAt
end E628.Trio
