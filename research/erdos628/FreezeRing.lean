import FreezeCycle
import FreezePair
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

/-- If the deletion of x is bipartite, a three-chromatic obstruction
is witnessed by a simple odd cycle, and every odd closed walk uses x. -/
theorem ring (h : Pivot G R x g L) :
    RingAt G R x ∧ ∀ v (p : G.Walk v v), Odd p.length →
      (∀ y ∈ p.support, y ∈ R) → x ∈ p.support := by
  obtain ⟨m,n,d,e⟩ := pivotRanks G h
  have size := (card_le_card h.inc).trans h.two.le
  refine ⟨?_,fun _ p a b => hits G p a b h.proper size⟩
  let D := R.erase x
  have all (w : V → ℕ) (pw : Proper G D w) (sw : (D.image w).card ≤ 2) :
      D.image w ⊆ (nb G D x).image w := by
    have lower : rk G D ≤ (D.image w).card := TihanyCompression.lower G pw
    have cnt := le_antisymm sw (d ▸ lower : 2 ≤ (D.image w).card)
    by_contra no
    have strict := card_lt_card (show (nb G D x).image w ⊂ D.image w from
      ⟨image_subset_image (included G),no⟩)
    have one {z} (i : z ∈ R \ D) : z = x := by
      obtain ⟨a,b⟩ := mem_sdiff.mp i
      exact Classical.byContradiction fun k => b (mem_erase.mpr ⟨k,a⟩)
    obtain ⟨l,p,inc,_⟩ := extendFull G (X:=R) pw cnt
      (fun _ i _ j a => a.ne ((one i).trans (one j).symm))
      (fun _ i => by rw [one i]; unfold Stops; omega)
    have b : rk G R ≤ (R.image l).card := TihanyCompression.lower G p
    have := card_le_card inc
    omega
  obtain ⟨i,j,ne,ij⟩ := card_eq_two.mp ((congrArg Finset.card e).trans h.two)
  have ii : i ∈ D.image g := by unfold D;rw [ij];simp
  have jj : j ∈ D.image g := by unfold D;rw [ij];simp
  obtain ⟨u,a,v,b,_,_,p,k,t,sub⟩ :=
    between G d (included G) all h.proper size ii jj ne
  have no : x ∉ p.support := fun i => (mem_erase.mp (sub _ i)).1 rfl
  obtain ⟨l,o,inc⟩ := close G p k t ((nbMem G).mp a).2 ((nbMem G).mp b).2 no
  refine ⟨_,l,o,fun y i => ?_⟩
  rcases inc y i with eq|s
  · exact eq.symm ▸ m
  exact (mem_erase.mp (sub _ s)).2

#print axioms ring
end E628.Freeze
