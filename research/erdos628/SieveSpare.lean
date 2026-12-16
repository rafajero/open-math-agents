import SieveAnchor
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

theorem singletonCommon (capD : (D.image g).card ≤ 5)
    (all : ∀ y ∈ Q, Stops G D g 5 y) (dw : D ⊆ W)
    (v₀ : v ∈ D) (s : ∀ y, g y = g v → y = v) : v ∈ common G W Q := by
  have adj : ∀ y ∈ Q, G.Adj v y := by
    intro y i
    have eq := eq_of_subset_of_card_le (image_subset_image (f:=g) (included G (R:=D) (u:=y)))
      (capD.trans (all y i))
    obtain ⟨x,j,e⟩ := mem_image.mp (eq.symm ▸ mem_image_of_mem g v₀ :
      g v ∈ (nb G D y).image g)
    exact (s x e) ▸ ((nbMem G).mp j).2.symm
  exact (commonMem G).mpr ⟨mem_sdiff.mpr ⟨dw v₀,fun i => (adj v i).ne rfl⟩,adj⟩

theorem spareEnd (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (dw : D ⊆ W) (bd : b ∈ D) (ud : u ∈ D) (bu : G.Adj b u)
    (st : Stable G (insert a I)) (high : 6 ≤ rk G (D ∪ insert a I))
    (lo : rk G ((D ∪ I) \ ({b,u} : Finset V)) ≤ 3) :
    ∃ g, Proper G D g ∧ (D.image g).card ≤ 5 ∧ Stops G D g 5 a ∧
      ∀ T : Finset V, Target G W 3 T → ¬ ∀ x ∈ T, Stops G D g 5 x := by
  obtain ⟨g,p,n,cb,cu⟩ := anchored G lo bu.ne
  have sub : D ⊆ D ∪ I := subset_union_left
  have l := (card_le_card (image_subset_image (f:=g) sub)).trans n
  obtain ⟨x,m,k⟩ := (coverIff G st).mpr high g (fun _ i _ j => p _ (sub i) _ (sub j)) l
  have eq : x = a := (mem_insert.mp m).resolve_right
    (fun j => slack G p n sub (mem_union_right _ j) k)
  refine ⟨g,fun _ i _ j => p _ (sub i) _ (sub j),l,eq ▸ k,?_⟩
  intro T q all
  exact Ink.stable G q.1 q.2.1 q.2.2 cap _ (singletonCommon G l all dw bd cb)
    _ (singletonCommon G l all dw ud cu) bu

#print axioms singletonCommon
#print axioms spareEnd
end E628.Sieve
