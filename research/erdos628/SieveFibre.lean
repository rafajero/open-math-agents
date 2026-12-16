import SieveDrop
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

variable {R₀ : Finset (Set (V × V))} {p : Set (V × V) → V → ℕ}

omit [Fintype V] in
theorem fibreBound (no : ∀ x ∈ I, ¬ G.Adj x a)
    (all : ∀ r ∈ R₀, ∃ x, Single G (insert a D) I (p r) x)
    (onD : ∀ r ∈ R₀, trace D (p r) = trace D g)
    (onFull : ∀ r ∈ R₀, trace (insert a D) (p r) = r) :
    R₀.card ≤ ((D.image g) \ ((nb G D a).image g)).card := by
  classical
  have : Nonempty V := ⟨a⟩
  have chooseV : ∀ r ∈ R₀, ∃ v ∈ D, p r a = p r v := by
    intro r i
    obtain ⟨_,h⟩ := all _ i
    exact atAnchor G no h
  choose! v vd col using chooseV
  apply card_le_card_of_injOn (fun r => g (v r))
  · intro r i
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ (vd r i),?_⟩
    intro j
    obtain ⟨w,k,e⟩ := mem_image.mp j
    obtain ⟨d,b⟩ := (nbMem G).mp k
    obtain ⟨_,h⟩ := all r i
    have t := transport (onD r i).symm d (vd r i) e
    exact h.1 _ (mem_insert_self _ _) _ (mem_insert_of_mem d) b ((col r i).trans t.symm)
  intro r i s j e
  have a₁ := transport (onD s j).symm (vd r i) (vd s j) e
  have h := back ((onD r i).trans (onD s j).symm) (vd r i)
    (col r i) ((col s j).trans a₁.symm)
  exact (onFull r i).symm.trans (h.trans (onFull s j))

omit [Fintype V] [DecidableEq V] in
theorem span (b₁ : b ∈ D) (u₁ : u ∈ D)
    (ab : G.Adj a b) (au : G.Adj a u) (bu : G.Adj b u)
    (s : Single G D I g x) :
    ((D.image g) \ ((nb G D a).image g)).card ≤ 3 := by
  have sub : ({g b,g u} : Finset ℕ) ⊆ (nb G D a).image g := insert_subset
    (mem_image_of_mem _ ((nbMem G).mpr ⟨b₁,ab⟩))
    (singleton_subset_iff.mpr (mem_image_of_mem _ ((nbMem G).mpr ⟨u₁,au⟩)))
  have n := card_le_card sub
  rw [card_pair (s.1 b b₁ u u₁ bu)] at n
  rw [card_sdiff_of_subset (image_subset_image (included G)),five G s]
  omega

#print axioms fibreBound
#print axioms span
end E628.Sieve
