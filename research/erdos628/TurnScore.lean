import TurnMass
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

theorem newMinimum (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (h : Target G W 2 K) (fl : Floor G W (common G W K).card)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    504 ≤ score G W K u f ∧ Large G W K u f 26 := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨P,B₀,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  have l := (raised G fl rank ns cap a b c ur).trans (scoreBound G sys a c ur hf)
  exact ⟨l,largeScore G rank b c ur hf (s:=25) (by omega)⟩

/-- One minimizing edge works for every choice of the deleted vertex
and of its five-colouring. Such colourings exist under the hypotheses. -/
theorem twentySeven (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (b : Base G W K) :
    ∃ L, Base G W L ∧ Floor G W (common G W L).card ∧
    ∀ v ∈ common G W L, (∃ g : V → Fin 5, TihanySeparator.Proper G ((W \ L).erase v) g) ∧
      ∀ g : V → Fin 5, TihanySeparator.Proper G ((W \ L).erase v) g →
        504 ≤ score G W L v g ∧ Large G W L v g 26 := by
  obtain ⟨L,h,fl⟩ := pivot G b
  obtain ⟨F,p⟩ := PinnedEdge.prepare G rank ns h.1.1 h.1.2.1 h.1.2.2
  exact ⟨L,h,fl,fun v i => ⟨⟨F v,p v i⟩,fun _ m => newMinimum G rank ns cap h.1 fl i m⟩⟩

theorem below504 (rank : rk G W = 8)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (h : Target G W 2 K) (fl : Floor G W (common G W K).card)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (small : score G W K u f < 504) : Split G W 6 3 := by
  by_contra ns
  exact small.not_ge (newMinimum G rank ns cap h fl ur hf).1


#print axioms newMinimum
#print axioms twentySeven
#print axioms below504
end E628.Turn
