import FreezePath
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

open SimpleGraph SimpleGraph.Walk

/-- A simple odd cycle through the prescribed basepoint, wholly in R. -/
def RingAt (R : Finset V) (x : V) :=
  ∃ p : G.Walk x x, p.IsCycle ∧ Odd p.length ∧ ∀ y ∈ p.support, y ∈ R

omit [Fintype V] [DecidableEq V] in
theorem close (p : G.Walk u v) (simple : p.IsPath) (odd : Odd p.length)
    (au : G.Adj x u) (av : G.Adj x v) (no : x ∉ p.support) :
    let c := Walk.cons au (p.concat av.symm)
    c.IsCycle ∧ Odd c.length ∧ ∀ y ∈ c.support, y = x ∨ y ∈ p.support := by
  have t := simple.concat no av.symm
  obtain ⟨n,e⟩ := odd
  refine ⟨isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,?_⟩,⟨n+1,?_⟩,?_⟩
  · rw [tail_cons]
    exact (isPath_copy _ _ _).mpr t
  · simp only [length_cons,length_concat,e];omega
  · simp only [length_cons,length_concat,e];omega
  intro y m
  simp only [support_cons,support_concat,List.mem_cons,List.mem_append,List.not_mem_nil] at m
  tauto

omit [Fintype V] in
theorem hits (p : G.Walk v v) (odd : Odd p.length) (sub : ∀ y ∈ p.support, y ∈ R)
    (pg : Proper G (R.erase x) g) (sz : ((R.erase x).image g).card ≤ 2) :
    x ∈ p.support := by
  by_contra no
  have inc : ∀ y ∈ p.support, y ∈ R.erase x :=
    fun _ i => mem_erase.mpr ⟨fun e => no (e ▸ i),sub _ i⟩
  have a := (parity G pg sz p inc).mp rfl
  obtain ⟨k,e⟩ := odd
  omega

/-- Choose the two endpoints of an odd simple path in an arbitrary
mandatory set of the bipartite graph. -/
theorem between (rank : rk G D = 2) (sub : B ⊆ D)
    (all : ∀ h, Proper G D h → (D.image h).card ≤ 2 → D.image h ⊆ B.image h)
    (pg : Proper G D g) (n : (D.image g).card ≤ 2)
    (i : r ∈ D.image g) (j : s ∈ D.image g) (ne : r ≠ s) :
    ∃ u ∈ B, ∃ v ∈ B, g u = r ∧ g v = s ∧
      ∃ p : G.Walk u v, p.IsPath ∧ Odd p.length ∧ ∀ y ∈ p.support, y ∈ D := by
  obtain ⟨u,m,v,l,a,b,c⟩ := Kempe.chain G sub rank all pg n i j ne
  obtain ⟨p,t,h⟩ := connect G (sub m) c
  have e : p.length % 2 ≠ 0 := fun k => ne (a.symm.trans (((parity G pg n p h).mpr k).trans b))
  exact ⟨u,m,v,l,a,b,p,t,⟨p.length/2,by omega⟩,h⟩

#print axioms close
#print axioms hits
#print axioms between
end E628.Freeze
