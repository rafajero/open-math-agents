import Saturated
/- Erdős 628 P46. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.Detour
open Finset E628.Block E628.Partners E628.Second E628.CoreClass E628.NoThird E628.Saturated
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {D P W S H T L : Finset V} {v x y : V} {f : V → ℕ} {i j : ℕ}

theorem liftEdge (tl : T ⊆ L) (cl : G.IsClique (T : Set V)) (two : T.card = 2)
    (xp : x ∈ common G L T) (yp : y ∈ common G L T) (e : G.Adj x y) :
    T ∪ {x,y} ⊆ L ∧ G.IsClique (↑(T ∪ {x,y}) : Set V) ∧ (T ∪ {x,y}).card = 4 := by
  have a := mem_sdiff.mp ((commonMem G).mp xp).1
  have b := mem_sdiff.mp ((commonMem G).mp yp).1
  have c : G.IsClique (↑({x,y} : Finset V) : Set V) := by
    intro u hu z hz ne
    simp only [mem_coe,mem_insert,mem_singleton] at hu hz
    rcases hu with rfl|rfl <;> rcases hz with rfl|rfl <;>
      first | exact False.elim (ne rfl) | exact e | exact e.symm
  refine ⟨union_subset tl (insert_subset a.1 (singleton_subset_iff.mpr b.1)),
    enlargeClique G cl (insert_subset xp (singleton_subset_iff.mpr yp)) c,?_⟩
  have d : Disjoint T ({x,y} : Finset V) := by
    rw [disjoint_comm,disjoint_insert_left,disjoint_singleton_left]
    exact ⟨a.2,b.2⟩
  rw [card_union_of_disjoint d,two,card_pair e.ne]

theorem unique (lin : Linear G L) (tl : T ⊆ L) (cl : G.IsClique (T : Set V)) (two : T.card = 2)
    {u w : V} (xp : x ∈ common G L T) (yp : y ∈ common G L T) (e : G.Adj x y)
    (up : u ∈ common G L T) (wp : w ∈ common G L T) (b : G.Adj u w) :
    ({x,y} : Finset V) = {u,w} := by
  obtain ⟨a,c,d⟩ := liftEdge G tl cl two xp yp e
  obtain ⟨h,k,l⟩ := liftEdge G tl cl two up wp b
  have eq : T ∪ {x,y} = T ∪ {u,w} := by
    by_contra ne
    have m := lin _ a c d _ h k l ne
    have sub : T ⊆ (T ∪ {x,y}) ∩ (T ∪ {u,w}) :=
      fun _ t => mem_inter.mpr ⟨mem_union_left _ t,mem_union_left _ t⟩
    have := card_le_card sub
    omega
  apply eq_of_subset_of_card_le _ (by rw [card_pair e.ne,card_pair b.ne])
  intro z hz
  have m : z ∈ T ∪ {u,w} := eq ▸ mem_union_right _ hz
  have zn := (mem_sdiff.mp ((commonMem G).mp
    (insert_subset xp (singleton_subset_iff.mpr yp) hz)).1).2
  exact (mem_union.mp m).resolve_left zn

theorem outsidePair (rank : rk G W = 8) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (cl : G.IsClique (T : Set V)) (two : T.card = 2)
    (ed : D = H \ T) (rkD : rk G D = 5) (hf : Proper G D f)
    (sz : (D.image f).card ≤ 5) (hi : i ∈ D.image f) (hj : j ∈ D.image f) (ne : i ≠ j)
    (ep : P = common G (layer G S H) T)
    (no : ∀ u ∈ P, ∀ w ∈ P, f u = i → f w = j → ¬ G.Adj u w) :
    ∃ u ∈ P, ∃ w ∈ D \ P, f u = i ∧ f w = j ∧ G.Adj u w := by
  subst P
  obtain ⟨u,pu,a,b⟩ := pairFull G rank hs st he cl two ed rkD hf sz hi
  obtain ⟨w,d,e,h⟩ := b j hj (a ▸ ne.symm)
  exact ⟨u,pu,w,mem_sdiff.mpr ⟨d,fun p => no u pu w p a h e⟩,a,h,e⟩
#print axioms liftEdge
#print axioms unique
#print axioms outsidePair
end E628.Detour
