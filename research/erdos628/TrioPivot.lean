import TrioScore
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

def Base (W K : Finset V) := Target G W 2 K ∧ (common G W K).Nonempty

theorem pivot (b : Base G W K) :
    ∃ L, Base G W L ∧ Floor G W (common G W L).card := by
  classical
  let E := W.powerset.filter (Base G W)
  have inc {J : Finset V} (h : Base G W J) : J ∈ E :=
    mem_filter.mpr ⟨mem_powerset.mpr h.1.1,h⟩
  obtain ⟨L,l,lo⟩ := exists_min_image E (fun U => (common G W U).card) ⟨K,inc b⟩
  refine ⟨L,(mem_filter.mp l).2,?_⟩
  intro a aw y ya
  obtain ⟨yw,ay,x,xw,ax,xy⟩ := (ActiveLayer.mem G).mp ya
  rw [Link.atEdge G ya]
  apply lo
  apply inc
  refine ⟨⟨insert_subset aw (singleton_subset_iff.mpr yw),EdgeHull.pair G ay,card_pair ay.ne⟩,
    x,(commonMem G).mpr ⟨mem_sdiff.mpr ⟨xw,by simp [ax.ne.symm,xy.ne]⟩,?_⟩⟩
  intro v i
  rcases mem_insert.mp i with rfl|j
  · exact ax.symm
  rwa [mem_singleton.mp j]

def Large (W K : Finset V) (u : V) (f : V → Fin 5) (t : ℕ) :=
  ∃ i j, j ≠ i ∧
    let Z := overlap G W K u f i j
    rk G Z = 4 ∧ t ≤ (signatures G W Z).card ∧ 1 ≤ (partitions G Z 4).card ∧
      t+(partitions G Z 4).card ≤ (partitions G Z 5).card

theorem everyEdge (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (h : Target G W 2 K) (ur : u ∈ common G W K)
    (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    462 ≤ score G W K u f ∧ Large G W K u f 24 := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨P,B₀,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  have l := (pressure G rank ns cap a b c ur).trans (scoreBound G sys a c ur hf)
  exact ⟨l,largeScore G rank b c ur hf (s:=23) (by omega)⟩

theorem minimumEdge (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (h : Target G W 2 K) (fl : Floor G W (common G W K).card)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    494 ≤ score G W K u f ∧ Large G W K u f 25 := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨P,B₀,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  have l := (minimumPressure G fl rank ns cap a b c ur).trans (scoreBound G sys a c ur hf)
  exact ⟨l,largeScore G rank b c ur hf (s:=24) (by omega)⟩

/-- One minimizing edge works for every choice of the deleted vertex
and of its five-colouring. Such colourings exist under the hypotheses. -/
theorem twentySix (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (b : Base G W K) :
    ∃ L, Base G W L ∧ Floor G W (common G W L).card ∧
    ∀ v ∈ common G W L, (∃ g : V → Fin 5, TihanySeparator.Proper G ((W \ L).erase v) g) ∧
      ∀ g : V → Fin 5, TihanySeparator.Proper G ((W \ L).erase v) g →
        494 ≤ score G W L v g ∧ Large G W L v g 25 := by
  obtain ⟨L,h,fl⟩ := pivot G b
  obtain ⟨F,p⟩ := PinnedEdge.prepare G rank ns h.1.1 h.1.2.1 h.1.2.2
  exact ⟨L,h,fl,fun v i => ⟨⟨F v,p v i⟩,fun _ m => minimumEdge G rank ns cap h.1 fl i m⟩⟩

theorem sufficient (rank : rk G W = 8)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (h : Target G W 2 K) (fl : Floor G W (common G W K).card)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (small : score G W K u f < 494) : Split G W 6 3 := by
  by_contra ns
  exact small.not_ge (minimumEdge G rank ns cap h fl ur hf).1

#print axioms pivot
#print axioms everyEdge
#print axioms minimumEdge
#print axioms twentySix
#print axioms sufficient
end E628.Trio
