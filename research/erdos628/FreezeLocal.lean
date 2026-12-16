import FreezeRing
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

def arm (X : Finset V) (f : V → Fin 5) (x : V) : Finset V :=
  X.filter fun v => f v ∈ ({f x} : Finset (Fin 5))

omit [Fintype V] [DecidableEq V] in
theorem armStable (hf : TihanySeparator.Proper G X f) : Stable G (arm X f x) := by
  intro v i w j e
  exact hf _ (mem_filter.mp i).1 _ (mem_filter.mp j).1 e
    ((mem_singleton.mp (mem_filter.mp i).2).trans (mem_singleton.mp (mem_filter.mp j).2).symm)

omit [Fintype V] in
theorem armSub (hf : TihanySeparator.Proper G X f) (xs : X ⊆ W)
    (q : Target G W 3 Q) (qx : Q ⊆ X) (m : x ∈ Q) :
    ((W \ X) ∪ arm X f x).erase x ⊆ W \ Q := by
  intro v i
  obtain ⟨ne,j⟩ := mem_erase.mp i
  rcases mem_union.mp j with b|b
  · exact mem_sdiff.mpr ⟨(mem_sdiff.mp b).1,fun u => (mem_sdiff.mp b).2 (qx u)⟩
  obtain ⟨a,t⟩ := mem_filter.mp b
  exact mem_sdiff.mpr ⟨xs a,fun u => hf _ a _ (qx m) (q.2.1 u m ne) (mem_singleton.mp t)⟩

noncomputable def localPart (W X : Finset V) (f : V → Fin 5) (x : V)
    (g : V → ℕ) (F : Finset ℕ) :=
  rest G (W \ X) (arm X f x) (band (W \ X) g F) g

theorem localPivot (rank : rk G W = 8) (five : rk G (W \ X) = 5)
    (xs : X ⊆ W) (hf : TihanySeparator.Proper G X f) (im : X.image f ⊆ S) (sz : S.card = 3)
    (q : Target G W 3 Q) (qx : Q ⊆ X) (m : x ∈ Q)
    (pg : Proper G (W \ Q) g) (same : (W \ X).image g = (W \ Q).image g)
    (n : ((W \ Q).image g).card = 5) (inc : F ⊆ (W \ Q).image g) (z : F.card = 3) :
    Pivot G (localPart G W X f x g F) x g ((W \ Q).image g \ F) ∧
      (localPart G W X f x g F).erase x ⊆ band (W \ Q) g ((W \ Q).image g \ F) := by
  have sub := armSub G hf xs q qx m
  have l : ({f x} : Finset (Fin 5)) ⊆ S :=
    singleton_subset_iff.mpr (im (mem_image_of_mem _ (qx m)))
  have high := restoreRank G rank five hf im sz l
  rw [card_singleton] at high
  have xh : x ∉ W \ X := fun t => (mem_sdiff.mp t).2 (qx m)
  have b := pair G (H:=W \ X) (g:=g) (armStable G (x:=x) hf) high.ge xh
    (fun _ i _ j => pg _ (sub i) _ (sub j))
    ((image_subset_image sub).trans same.ge) (by rw [same,n]) (inc.trans same.ge) z
  rw [same] at b
  refine ⟨b,fun v i => mem_filter.mpr ⟨sub ?_,b.inc (mem_image_of_mem _ i)⟩⟩
  obtain ⟨ne,j⟩ := mem_erase.mp i
  refine mem_erase.mpr ⟨ne,?_⟩
  rcases mem_union.mp j with a|a
  · exact mem_union_left _ (mem_sdiff.mp a).1
  exact mem_union_right _ ((forcedMem G).mp a).1

#print axioms armStable
#print axioms armSub
#print axioms localPivot
end E628.Freeze
