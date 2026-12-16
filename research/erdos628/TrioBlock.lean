import SyncCompact
/- Erdős 628, P62. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Trio
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}

/-- A vertex is blocked when its neighbours display at least s labels. -/
def Stops (D : Finset V) (g : V → ℕ) (s : ℕ) (x : V) :=
  s ≤ ((nb G D x).image g).card

theorem invariant (eq : trace D g = trace D h) (s : ℕ) (x : V) :
    Stops G D g s x ↔ Stops G D h s x :=
  ⟨fun l => le_trans l (traceBound eq.symm (included G)),
    fun l => le_trans l (traceBound eq (included G))⟩

omit [DecidableEq V] in
theorem slack (pg : Proper G X g) (sz : (X.image g).card ≤ s)
    (dx : D ⊆ X) (hx : x ∈ X) : ¬ Stops G D g s x := by
  have sm : (nb G D x).image g ⊆ (X.image g).erase (g x) := by
    intro i m
    obtain ⟨v,j,rfl⟩ := mem_image.mp m
    obtain ⟨vd,xv⟩ := (nbMem G).mp j
    exact mem_erase.mpr ⟨(pg x hx v (dx vd) xv).symm,mem_image_of_mem _ (dx vd)⟩
  have l := card_le_card sm
  have f := mem_image_of_mem g hx
  have n := card_pos.mpr (show (X.image g).Nonempty from ⟨_,f⟩)
  rw [card_erase_of_mem f] at l
  unfold Stops
  omega

/-- Extend a fixed colouring, not merely some optimal colouring.
Strengthens Partners.absorb by retaining its colours on the old domain. -/
theorem extendFull (pg : Proper G D g) (sz : (D.image g).card = s)
    (ind : Stable G (X \ D))
    (ok : ∀ x ∈ X \ D, ¬ Stops G D g s x) :
    ∃ h : V → ℕ, Proper G X h ∧ X.image h ⊆ D.image g ∧ ∀ x ∈ D, h x = g x := by
  classical
  have pick : ∀ x ∈ X \ D, ∃ c ∈ D.image g, c ∉ (nb G D x).image g := by
    intro x m
    exact not_subset.mp fun sub => ok x m (sz.ge.trans (card_le_card sub))
  choose! c seen miss using pick
  let l := fun x => if x ∈ D then g x else c x
  have eq (x) (m : x ∈ D) : l x = g x := if_pos m
  have diff (x) (m : x ∈ X \ D) (y) (n : y ∈ D) (e : G.Adj x y) : l x ≠ l y := by
    rw [eq y n,show l x = c x from if_neg (mem_sdiff.mp m).2]
    intro r
    exact miss x m (mem_image.mpr ⟨y,(nbMem G).mpr ⟨n,e⟩,r.symm⟩)
  refine ⟨l,?_,?_,eq⟩
  · intro x i y j e
    by_cases a : x ∈ D
    · by_cases b : y ∈ D
      · rw [eq x a,eq y b];exact pg x a y b e
      exact (diff y (mem_sdiff.mpr ⟨j,b⟩) x a e.symm).symm
    by_cases b : y ∈ D
    · exact diff x (mem_sdiff.mpr ⟨i,a⟩) y b e
    exact False.elim (ind x (mem_sdiff.mpr ⟨i,a⟩) y (mem_sdiff.mpr ⟨j,b⟩) e)
  intro i a
  obtain ⟨x,xh,rfl⟩ := mem_image.mp a
  by_cases b : x ∈ D
  · rw [eq x b];exact mem_image_of_mem _ b
  rw [show l x = c x from if_neg b]
  exact seen x (mem_sdiff.mpr ⟨xh,b⟩)

#print axioms invariant
#print axioms slack
#print axioms extendFull
end E628.Trio
