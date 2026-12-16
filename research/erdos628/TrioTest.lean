import TrioBlock
/- Erdős 628, P62. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Trio
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}

variable [Fintype V]

/-- Exact criterion for preserving the trace up to colour renaming. -/
theorem test (pg : Proper G D g) (sz : (D.image g).card ≤ s)
    (dx : D ⊆ X) (ind : Stable G (X \ D)) :
    trace D g ∈ projected G X D s ↔ ∀ x ∈ X \ D, ¬ Stops G D g s x := by
  classical
  have eq : X ∩ D = D := inter_eq_right.mpr dx
  constructor
  · intro m x i
    obtain ⟨_,l,pl,n,e⟩ := mem_filter.mp m
    rw [eq] at e
    exact fun b => slack G pl n dx (mem_sdiff.mp i).1 ((invariant G e s x).mpr b)
  intro ok
  rcases sz.eq_or_lt with e|e
  · obtain ⟨l,pl,k,a⟩ := extendFull G pg e ind ok
    refine mem_filter.mpr ⟨mem_univ _,l,pl,(card_le_card k).trans sz,?_⟩
    rw [eq]
    ext ⟨x,y⟩
    change (x ∈ D ∧ y ∈ D ∧ l x = l y) ↔ x ∈ D ∧ y ∈ D ∧ g x = g y
    exact and_congr_right fun i => and_congr_right fun j => by rw [a x i,a y j]
  cases s with
  | zero => omega
  | succ k =>
    apply spare G ind
    rw [eq]
    exact canonical G D k g pg (by omega)

/-- The exact obstruction set for a clique colouring on any window
containing the fixed representatives, including windows with few vertices. -/
theorem exactStops (sys : System G W s t P B₀) (hT : Target G W t T)
    (dt : D ⊆ W \ T) (bd : B₀ T ⊆ D) (xw : x ∈ W) :
    Stops G D (P T) s x ↔ x ∈ T := by
  constructor
  · intro m
    by_contra no
    exact slack G (sys.proper _ hT) (sys.size _ hT).le dt (mem_sdiff.mpr ⟨xw,no⟩) m
  intro xt
  have sub : B₀ T ⊆ nb G D x := fun _ i => (nbMem G).mpr
    ⟨bd i,(((commonMem G).mp (sys.inside _ hT i)).2 _ xt).symm⟩
  have k := card_le_card (image_subset_image (f:=P T) sub)
  rw [sys.full T hT,sys.size T hT] at k
  exact k

#print axioms test
#print axioms exactStops
end E628.Trio
