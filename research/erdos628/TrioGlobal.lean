import TrioSum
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


noncomputable def bucket (W K : Finset V) (u : V) (f : V → Fin 5)
    (B₀ : Finset V → Finset V) (M : Finset (Finset V)) (S : Finset (Fin 5)) := by
  classical
  exact M.filter (Good G W K u f B₀ S)

def Limit (W K : Finset V) (u : V) (f : V → Fin 5) (S : Finset (Fin 5)) (m : ℕ) :=
  1 ≤ m ∧ ∀ N : Finset (Finset V), (∀ T ∈ N, Hit G W K u T) →
    FixedEdge K N → Private G W (window W K u f S) N → N.card ≤ m

noncomputable def mass (W K : Finset V) (u : V) (f : V → Fin 5)
    (P : Finset V → V → ℕ) (B₀ : Finset V → Finset V)
    (M : Finset (Finset V)) (S : Finset (Fin 5)) := by
  classical
  exact ∑ r ∈ (bucket G W K u f B₀ M S).image
    (fun T => trace (window W K u f S) (P T)), weight G (window W K u f S) r

/-- A single system must finance all contacts on ten three-colour windows.
A trace with four blocks costs one unit and one with five costs five. -/
theorem globalBound (sys : System G W 5 3 P B₀) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (all : ∀ T ∈ M, Hit G W K u T)
    (m : Finset (Fin 5) → ℕ) (lim : ∀ S : Finset (Fin 5), S.card = 3 → Limit G W K u f S (m S)) :
    M.card ≤ ∑ S ∈ powersetCard 3 (univ : Finset (Fin 5)),
      mass G W K u f P B₀ M S * m S := by
  classical
  let L := powersetCard 3 (univ : Finset (Fin 5))
  let N := bucket G W K u f B₀ M
  have sub : M ⊆ L.biUnion N := by
    intro T i
    obtain ⟨S,j,g⟩ := pick G sys two ur hf (all T i)
    exact mem_biUnion.mpr ⟨S,j,mem_filter.mpr ⟨i,g⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply sum_le_sum
  intro S j
  obtain ⟨pos,b⟩ := lim S (mem_powersetCard.mp j).2
  have g : ∀ T ∈ N S, Good G W K u f B₀ S T := fun _ i => (mem_filter.mp i).2
  exact aggregate G sys two g pos (fun A a => b A (fun T i => (g T (a i)).1))

theorem necessary (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    ∃ P B₀, ∃ M : Finset (Finset V), System G W 5 3 P B₀ ∧ 182 ≤ M.card ∧ (∀ T ∈ M, Hit G W K u T) ∧
      (∃ S : Finset (Fin 5), S.card = 3 ∧ rk G (window W K u f S) = 3 ∧
        19 ≤ (bucket G W K u f B₀ M S).card) ∧
      ∀ m : Finset (Fin 5) → ℕ, (∀ S : Finset (Fin 5), S.card = 3 → Limit G W K u f S (m S)) →
        182 ≤ ∑ S ∈ powersetCard 3 (univ : Finset (Fin 5)), mass G W K u f P B₀ M S * m S := by
  classical
  obtain ⟨P,B₀,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  obtain ⟨M,big,all⟩ := many G rank ns cap kw ck two ur
  obtain ⟨S,k,N,m,n,g⟩ := chooseWindow G sys two ur hf big all
  refine ⟨P,B₀,M,sys,big,all,⟨S,k,rankThree G rank ck two hf k,?_⟩,
    fun q l => big.trans (globalBound G sys two ur hf all q l)⟩
  exact n.trans (card_le_card fun T i => mem_filter.mpr ⟨m i,g T i⟩)

#print axioms globalBound
#print axioms necessary
end E628.Trio
