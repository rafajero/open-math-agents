import FreezeBase
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628, P64. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Freeze
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]
variable {L₀ : Finset (Fin 5)}
variable {F L O : Finset ℕ} {r s₀ : ℕ}

/-- A partial extension that reserves exactly the old three colours on
the first part. The remaining part may use two fresh colours. -/
def CanFinish (H A D : Finset V) (g : V → ℕ) :=
  ∃ E, D ⊆ E ∧ E ⊆ D ∪ A ∧ rk G ((H ∪ A) \ E) ≤ 2 ∧
    ∃ h, Proper G E h ∧ E.image h ⊆ D.image g ∧ ∀ v ∈ D, h v = g v

noncomputable def rest (H A D : Finset V) (g : V → ℕ) :=
  (H \ D) ∪ forced G A D g

theorem finishIff (pg : Proper G D g) (n : (D.image g).card = 3)
    (st : Stable G A) (dis : Disjoint H A) :
    CanFinish G H A D g ↔ rk G (rest G H A D g) ≤ 2 := by
  constructor
  · rintro ⟨E,de,em,lo,h,ph,inc,eq⟩
    refine (rmono G ?_).trans lo
    intro v i
    rcases mem_union.mp i with j|j
    · obtain ⟨vh,vd⟩ := mem_sdiff.mp j
      exact mem_sdiff.mpr ⟨mem_union_left _ vh,fun e =>
        disjoint_left.mp dis vh ((mem_union.mp (em e)).resolve_left vd)⟩
    obtain ⟨va,b⟩ := (forcedMem G).mp j
    refine mem_sdiff.mpr ⟨mem_union_right _ va,fun ve => ?_⟩
    have same : (nb G D v).image h = (nb G D v).image g :=
      image_congr (fun _ t => eq _ ((nbMem G).mp t).1)
    have m := Trio.slack G ph ((card_le_card inc).trans n.le) de ve
    unfold Stops at m
    rw [same] at m
    exact m b
  intro small
  let E := D ∪ (A \ forced G A D g)
  obtain ⟨h,e⟩ := absorbFree G pg n st
  refine ⟨E,subset_union_left,union_subset_union (Subset.refl _) sdiff_subset,
    (rmono G ?_).trans small,h,e⟩
  intro v i
  obtain ⟨m,ve⟩ := mem_sdiff.mp i
  rcases mem_union.mp m with a|b
  · exact mem_union_left _ (mem_sdiff.mpr ⟨a,fun t => ve (mem_union_left _ t)⟩)
  apply mem_union_right
  by_contra no
  exact ve (mem_union_right _ (mem_sdiff.mpr ⟨b,no⟩))

theorem pressure (pg : Proper G D g) (n : (D.image g).card = 3)
    (st : Stable G A) (high : 6 ≤ rk G (H ∪ A)) :
    3 ≤ rk G (rest G H A D g) := by
  obtain ⟨h,ph,inc,_⟩ := absorbFree G pg n st
  let E := D ∪ (A \ forced G A D g)
  have low : rk G E ≤ 3 := (TihanyCompression.lower G ph).trans ((card_le_card inc).trans n.le)
  have sub : H ∪ A ⊆ E ∪ rest G H A D g := by
    intro v m
    by_cases j : v ∈ D
    · exact mem_union_left _ (mem_union_left _ j)
    rcases mem_union.mp m with i|i
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨i,j⟩))
    by_cases t : v ∈ forced G A D g
    · exact mem_union_right _ (mem_union_right _ t)
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨i,t⟩))
  have a := high.trans ((rmono G sub).trans (runion G _ _))
  omega

#print axioms finishIff
#print axioms pressure
end E628.Freeze
