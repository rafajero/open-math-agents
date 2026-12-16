import GlobalTriangles
import ModuleTest
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628 P67. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]

def TraceOK (W T B : Finset V) : Prop :=
  ∀ A ⊆ B, rk G (common G W A \ T) + A.card ≤ 5

/-- The price at all subsets already tests every competing clique,
including the rotated triangles and four-cliques. -/
theorem cliqueDistance (p : TraceOK G W T B) (n : B.card = 5)
    (rw' : R ⊆ W) (cl : G.IsClique (R : Set V)) :
    (R \ T).card ≤ (B \ common G W R).card := by
  let A := B ∩ common G W R
  have h := p A inter_subset_left
  have s : R \ T ⊆ common G W A \ T :=
    sdiff_subset_sdiff (reverseMem G inter_subset_right rw') (Subset.refl _)
  have c : G.IsClique (↑(R \ T) : Set V) :=
    fun _ i _ j => cl (mem_sdiff.mp i).1 (mem_sdiff.mp j).1
  have l := rmono G s
  rw [clRank G c] at l
  have e := card_sdiff_add_card_inter B (common G W R)
  unfold A at h l
  omega

theorem costDistances (p : TraceOK G W T B) (n : B.card = 5) : Distances G W T B := by
  intro R r
  obtain ⟨w,c,_⟩ := (triangleMem G).mp r
  exact cliqueDistance G p n w c

noncomputable def priced (W T : Finset V) := by
  classical
  exact (globalList G W T).filter (TraceOK G W T)

theorem priceMem : B ∈ priced G W T ↔ B ∈ globalList G W T ∧ TraceOK G W T B := by
  classical
  exact mem_filter

theorem pricedPass (sys : System G W 5 3 P F)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (t : Target G W 3 T) : F T ∈ priced G W T :=
  (priceMem G).mpr ⟨allPass G sys cap t,fun _ i => traceCost G sys t i⟩

theorem pinnedPass (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (h : V) : ∃ P F, System G W 5 3 P F ∧
      ∀ T, Target G W 3 T → F T ∈ priced G W T ∧ (h ∈ common G W T → h ∈ F T) := by
  obtain ⟨P,F,s⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  obtain ⟨B,u,p⟩ := pin G s h
  exact ⟨P,B,u,fun T t => ⟨pricedPass G u cap t,p T t⟩⟩

/-- A nonempty list can still fail to support one required anchor. -/
theorem pinWin (rank : rk G W = 8)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (t : Target G W 3 T) (m : h ∈ common G W T)
    (bad : ∀ B ∈ priced G W T, h ∉ B) : Split G W 6 3 := by
  by_contra ns
  obtain ⟨P,F,_,u⟩ := pinnedPass G rank ns cap h
  exact bad _ (u T t).1 ((u T t).2 m)

#print axioms cliqueDistance
#print axioms costDistances
#print axioms priceMem
#print axioms pricedPass
#print axioms pinnedPass
#print axioms pinWin
end E628.Global
