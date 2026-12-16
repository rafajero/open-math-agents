import SieveSeven
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628, P65. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Sieve
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn E628.Freeze
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]
variable {L₀ : Finset (Fin 5)}
variable {F L O : Finset ℕ} {r s₀ : ℕ}

theorem extraction (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    ∃ S : Finset (Fin 5), S.card = 3 ∧ ∃ a ∈ K, ∃ M : Finset (Finset V),
      22 ≤ M.card ∧ Side G W K u f S a M ∧ 7 ≤ (region G W a M).card ∧
      ∃ I ⊆ region G W a M, Stable G I ∧ 5 ≤ I.card ∧
        Stable G (insert a I) ∧ 6 ≤ (insert a I).card ∧
        ((∃ i, i ∉ S ∧ I = (region G W a M).filter fun x => f x = i) ∨
          ∃ Q ∈ M, ∃ T ∈ M, Q ≠ T ∧ insert a I = common G W Q ∪ common G W T) := by
  obtain ⟨P,B₀,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  obtain ⟨S,n,a,z,M,b,sd⟩ := sideChoice G rank ns cap kw ck two ur hf
  have loc := fun x (i : x ∈ region G W a M) => location G cap sd ur hf n i
  obtain ⟨i,o,l,r⟩ := twoSides G hf n fun x m => ⟨(loc x m).1,(loc x m).2.1⟩
  obtain ⟨ind,cnt,inj⟩ := wings G sys cap sd
  have sub : ∀ Q ∈ M, wing G W a Q ⊆ region G W a M :=
    fun Q j _ m => mem_biUnion.mpr ⟨Q,j,m⟩
  obtain ⟨I,s,t,k,y⟩ := Sieve.pool G (filter_subset _ _) l r sub ind cnt inj
    (lt_of_lt_of_le (by decide : 2^4 < 22) b)
  have notin : a ∉ I := fun m => (loc a (s m)).2.2.2.1 rfl
  refine ⟨S,n,a,z,M,b,sd,seven G sys sd b,I,s,t,k,?_,by rw [card_insert_of_notMem notin];omega,?_⟩
  · intro x m y j e
    rcases mem_insert.mp m with rfl|mx <;> rcases mem_insert.mp j with rfl|jy
    · exact e.ne rfl
    · exact (loc _ (s jy)).2.2.1 e.symm
    · exact (loc _ (s mx)).2.2.1 e
    · exact t _ mx _ jy e
  rcases y with y|⟨Q,j,T,h,ne,w⟩
  · exact Or.inl ⟨i,o,y⟩
  have e : ∀ Q ∈ M, insert a (wing G W a Q) = common G W Q := by
    intro R v
    have m : a ∈ common G W R ∩ K := by rw [(sd R v).2.2];simp
    exact insert_erase (mem_inter.mp m).1
  refine Or.inr ⟨Q,j,T,h,ne,?_⟩
  rw [← e Q j,← e T h,w]
  ext v
  simp only [mem_union,mem_insert]
  tauto

#print axioms extraction
end E628.Sieve
