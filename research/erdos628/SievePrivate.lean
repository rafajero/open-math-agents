import SieveFinish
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

/-- Count possible certificates even before enumerating colourings.
Each candidate is private among the chosen vertices, including a. -/
noncomputable def candidates (W D U : Finset V) (x : V) := by
  classical
  exact (powersetCard 5 (nb G D x)).filter fun B =>
    Stable G B ∧ common G W B ∩ U = {x}

theorem privateSet (sys : System G W 5 3 P B₀)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (t : Target G W 3 T) (inD : common G W T ⊆ D) (xt : x ∈ T)
    (eq : T ∩ U = {x}) :
    B₀ T ∈ candidates G W D U x ∧ common G W (B₀ T) = T := by
  classical
  have c := sys.inside T t
  have recov := (Sync.simultaneous G sys t t).1
  have h : B₀ T ⊆ nb G D x := fun _ m =>
    (nbMem G).mpr ⟨inD (c m),(((commonMem G).mp (c m)).2 _ xt).symm⟩
  exact ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h,sys.count _ t⟩,
    fun _ i _ j => Ink.stable G t.1 t.2.1 t.2.2 cap _ (c i) _ (c j),by rw [recov,eq]⟩,recov⟩

theorem privateCount (sys : System G W 5 3 P B₀)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (all : ∀ T ∈ M, Target G W 3 T ∧ common G W T ⊆ D ∧ x ∈ T ∧ T ∩ U = {x}) :
    M.card ≤ (candidates G W D U x).card := by
  have e := fun T (i : T ∈ M) => privateSet G sys cap (all T i).1 (all T i).2.1
    (all T i).2.2.1 (all T i).2.2.2
  apply card_le_card_of_injOn B₀
  · exact fun _ i => (e _ i).1
  intro T i Q j h
  exact (e T i).2.symm.trans ((congrArg (common G W) h).trans (e Q j).2)

theorem privateDeficit (rank : rk G W = 8)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (all : ∀ T ∈ M, Target G W 3 T ∧ common G W T ⊆ D ∧ x ∈ T ∧ T ∩ U = {x})
    (small : (candidates G W D U x).card < M.card) :
    Split G W 6 3 := by
  by_contra ns
  obtain ⟨P,B₀,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  exact small.not_ge (privateCount G sys cap all)

#print axioms privateSet
#print axioms privateCount
#print axioms privateDeficit
end E628.Sieve
