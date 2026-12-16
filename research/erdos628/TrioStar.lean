import TrioShape
/- Erdős 628, P62. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Trio
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]


def FixedEdge (K : Finset V) (M : Finset (Finset V)) :=
  ∃ a ∈ K, ∃ b ∉ K, ∀ T ∈ M, a ∈ T ∧ b ∈ T

/-- The three-coordinate contact family cannot form a tetrahedron.
Every nonempty diameter-one family is a star around a single edge. -/
theorem commonEdge (two : K.card = 2) (all : ∀ T ∈ M, Hit G W K u T)
    (ne : M.Nonempty) (low : ∀ T ∈ M, ∀ U ∈ M, (T \ U).card ≤ 1) :
    FixedEdge K M := by
  obtain ⟨T,t⟩ := ne
  obtain ⟨x,y,a,m⟩ := mark G (all T t)
  have ax : x ∉ K := (mem_sdiff.mp ((commonMem G).mp m.inner).1).2
  have ay : y ∉ K := (mem_sdiff.mp (mem_sdiff.mp m.outer).1).2
  have pa : ∀ U ∈ M, a ∈ U := by
    intro U j
    obtain ⟨v,z,b,n⟩ := mark G (all U j)
    have eq := (close G two m n (low T t U j)).1
    rw [n.eq,eq];simp
  by_cases same : ∀ U ∈ M, x ∈ U
  · exact ⟨a,m.base,x,ax,fun _ j => ⟨pa _ j,same _ j⟩⟩
  push Not at same
  obtain ⟨U,j,no⟩ := same
  obtain ⟨v,z,b,n⟩ := mark G (all U j)
  have xv : x ≠ v := fun e => no (by rw [n.eq,e];simp)
  have yz := (close G two m n (low T t U j)).2.resolve_left xv
  refine ⟨a,m.base,y,ay,?_⟩
  intro Q q
  obtain ⟨w,r,c,o⟩ := mark G (all Q q)
  have p := (close G two m o (low T t Q q)).2
  have s := (close G two n o (low U j Q q)).2
  have yr : y = r := p.elim (fun xw =>
    yz.trans (s.resolve_left (fun vw => xv (xw.trans vw.symm)))) id
  exact ⟨pa Q q,by rw [o.eq,yr];simp⟩

theorem fibre (sys : System G W 5 3 P B₀) (two : K.card = 2)
    (all : ∀ T ∈ M, Good G W K u f B₀ S T) (ne : M.Nonempty)
    (same : ∀ T ∈ M, ∀ U ∈ M, trace (window W K u f S) (P T) =
      trace (window W K u f S) (P U)) :
    FixedEdge K M := by
  apply commonEdge G two (fun _ i => (all _ i).1) ne
  intro T i U j
  exact (lossBound G sys (all T i).1.1 (all U j).1.1 (all U j).2.1
    (same T i U j)).trans (all T i).2.2

#print axioms commonEdge
#print axioms fibre
end E628.Trio
