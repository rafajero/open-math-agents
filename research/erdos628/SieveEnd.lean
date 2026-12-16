import SieveUnion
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

def Side (W K : Finset V) (u : V) (f : V → Fin 5) (S : Finset (Fin 5))
    (a : V) (M : Finset (Finset V)) :=
  ∀ Q ∈ M, Target G W 3 Q ∧ Q ⊆ strip W K u f S ∧ common G W Q ∩ K = {a}

theorem sideChoice (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    ∃ S : Finset (Fin 5), S.card = 3 ∧ ∃ a ∈ K, ∃ M : Finset (Finset V),
      22 ≤ M.card ∧ Side G W K u f S a M := by
  classical
  obtain ⟨S,n,_,_,_,_,M,b,p⟩ := fortyFour G rank ns cap kw ck two ur hf
  have : Nonempty V := ⟨u⟩
  choose! h d e using fun Q (m : Q ∈ M) => (p Q m).2.2
  have into : (↑M : Set (Finset V)).MapsTo h K := fun _ m => d _ m
  have large : ∃ a ∈ K, 22 ≤ (M.filter fun Q => h Q = a).card := by
    by_contra! bad
    have l := sum_le_sum (s:=K) fun _ i => Nat.le_of_lt_succ (bad _ i)
    rw [← card_eq_sum_card_fiberwise into,sum_const,smul_eq_mul,two] at l
    omega
  obtain ⟨a,i,m⟩ := large
  refine ⟨S,n,a,i,_,m,?_⟩
  intro Q j
  obtain ⟨z,v⟩ := mem_filter.mp j
  exact ⟨(p Q z).1,(p Q z).2.1,by rw [e Q z,v]⟩

noncomputable def wing (W : Finset V) (a : V) (Q : Finset V) :=
  (common G W Q).erase a

theorem wings (sys : System G W 5 3 P B₀)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (sde : Side G W K u f S a M) :
    (∀ Q ∈ M, Stable G (wing G W a Q)) ∧
    (∀ Q ∈ M, 4 ≤ (wing G W a Q).card) ∧
    Set.InjOn (wing G W a) (M : Set (Finset V)) := by
  have eq : ∀ Q ∈ M, insert a (wing G W a Q) = common G W Q := by
    intro Q i
    have j : a ∈ common G W Q ∩ K := by rw [(sde Q i).2.2];simp
    exact insert_erase (mem_inter.mp j).1
  refine ⟨?_,?_,?_⟩
  · intro Q i x m y j
    have q := (sde Q i).1
    exact Ink.stable G q.1 q.2.1 q.2.2 cap _ (mem_erase.mp m).2 _ (mem_erase.mp j).2
  · intro Q i
    have q := (sde Q i).1
    have le := card_le_card (sys.inside Q q)
    rw [sys.count Q q] at le
    exact le_trans (by omega : 4 ≤ (common G W Q).card - 1) (pred_card_le_card_erase)
  intro Q i T j same
  have q := (sde Q i).1
  have t := (sde T j).1
  have h : common G W Q = common G W T := by rw [← eq Q i,← eq T j,same]
  have sub : B₀ Q ⊆ common G W T := h ▸ sys.inside Q q
  have recov := (Sync.simultaneous G sys q q).1
  have st : T ⊆ Q := by
    rw [← recov]
    intro x k
    refine (commonMem G).mpr ⟨mem_sdiff.mpr ⟨t.1 k,fun v =>
      (mem_sdiff.mp ((commonMem G).mp (sub v)).1).2 k⟩,?_⟩
    exact fun y v => (((commonMem G).mp (sub v)).2 _ k).symm
  exact (eq_of_subset_of_card_le st (q.2.2.trans t.2.2.symm).le).symm

#print axioms sideChoice
#print axioms wings
end E628.Sieve
