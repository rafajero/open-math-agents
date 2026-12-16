import TurnCores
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

/-- Vertices of H whose colours are frozen or retained, as specified by F. -/
def band (H : Finset V) (g : V → ℕ) (F : Finset ℕ) := H.filter (fun y => g y ∈ F)

/-- Only the vertices of A seeing all three frozen colours must remain. -/
noncomputable def forced (A D : Finset V) (g : V → ℕ) : Finset V := by
  classical
  exact A.filter (Stops G D g 3)

omit [Fintype V] [DecidableEq V] in
theorem forcedMem : x ∈ forced G A D g ↔ x ∈ A ∧ Stops G D g 3 x := by
  classical
  exact mem_filter

omit [Fintype V] [DecidableEq V] in
theorem bandImage (inc : F ⊆ H.image g) : (band H g F).image g = F := by
  ext t
  constructor
  · intro i
    obtain ⟨y,m,rfl⟩ := mem_image.mp i
    exact (mem_filter.mp m).2
  intro i
  obtain ⟨y,m,rfl⟩ := mem_image.mp (inc i)
  exact mem_image_of_mem _ (mem_filter.mpr ⟨m,i⟩)

omit [Fintype V] in
theorem palette (inc : F ⊆ H.image g) :
    (H \ band H g F).image g = H.image g \ F := by
  ext t
  constructor
  · intro i
    obtain ⟨y,m,rfl⟩ := mem_image.mp i
    obtain ⟨yh,no⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ yh,fun a => no (mem_filter.mpr ⟨yh,a⟩)⟩
  intro m
  obtain ⟨i,j⟩ := mem_sdiff.mp m
  obtain ⟨y,k,rfl⟩ := mem_image.mp i
  exact mem_image_of_mem _ (mem_sdiff.mpr ⟨k,fun e => j ((bandImage inc).le (mem_image_of_mem _ e))⟩)

omit [Fintype V] in
/-- Extend precisely the unforced vertices of the independent class
with the frozen colours, keeping all labels on D. -/
theorem absorbFree (pg : Proper G D g) (n : (D.image g).card = 3) (st : Stable G A) :
    ∃ h : V → ℕ, let E := D ∪ (A \ forced G A D g)
                 Proper G E h ∧ E.image h ⊆ D.image g ∧ ∀ y ∈ D, h y = g y := by
  let E := D ∪ (A \ forced G A D g)
  have m {x} (i : x ∈ E \ D) : x ∈ A \ forced G A D g :=
    (mem_union.mp (mem_sdiff.mp i).1).resolve_left (mem_sdiff.mp i).2
  exact extendFull G (X:=E) pg n
    (fun _ i _ j => st _ (mem_sdiff.mp (m i)).1 _ (mem_sdiff.mp (m j)).1)
    (fun _ i e => (mem_sdiff.mp (m i)).2 ((forcedMem G).mpr ⟨(mem_sdiff.mp (m i)).1,e⟩))

#print axioms forcedMem
#print axioms bandImage
#print axioms palette
#print axioms absorbFree
end E628.Freeze
