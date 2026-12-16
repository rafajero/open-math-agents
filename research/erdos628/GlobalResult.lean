import GlobalExact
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
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}

/-- The shortfall even identifies a successful deletion in L. -/
theorem concrete (rank : rk G W = 8)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (all : ∀ T ∈ L, Target G W 3 T ∧ h ∈ common G W T)
    (big : 22 ≤ L.card) (low : total G W h L ≤ 87) :
    ∃ T ∈ L, 6 ≤ rk G (W \ T) := by
  obtain ⟨T,i,e⟩ := deficit G big low
  refine ⟨T,i,?_⟩
  by_contra! small
  obtain ⟨B,b,m⟩ := (exactAnchor G rank cap (all T i).1 (all T i).2).mpr (by omega)
  exact e B b m

theorem alternative (rank : rk G W = 8)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (all : ∀ T ∈ L, Target G W 3 T ∧ h ∈ common G W T)
    (big : 22 ≤ L.card) :
    ((∃ T ∈ L, ¬ (feasible G W T).Nonempty) ∨ total G W h L ≤ 87) ↔
      ∃ T ∈ L, 6 ≤ rk G (W \ T) := by
  constructor
  · rintro (⟨T,i,m⟩|d)
    · rw [exactRank G rank cap (all T i).1] at m
      exact ⟨T,i,by omega⟩
    exact concrete G rank cap all big d
  rintro ⟨T,i,n⟩
  exact Or.inl ⟨T,i,fun m => n.not_gt (Nat.lt_succ_of_le
    ((exactRank G rank cap (all T i).1).mp m))⟩

/-- All three inequalities apply to the very same base and colouring.
The 504 part needs the floor, while the other two do not. -/
theorem simultaneousBounds (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (k' : Target G W 2 K) (fl : Floor G W (common G W K).card)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    504 ≤ subtotal G W K u f ∧ subtotal G W K u f ≤ score G W K u f ∧
    (∀ T ∈ triangles G W, (feasible G W T).Nonempty) ∧
    ∃ S : Finset (Fin 5), S.card = 3 ∧ ∃ h ∈ K, ∃ L : Finset (Finset V),
      22 ≤ L.card ∧ Side G W K u f S h L ∧ 88 ≤ total G W h L ∧
      (∀ i j, (∀ l, l ∉ S → l = i ∨ l = j) →
        ∀ T ∈ charged G W (Trio.overlap G W K u f i j), ∀ Q ∈ L,
          Disjoint (common G W T) (common G W Q)) := by
  obtain ⟨a,b⟩ := filtered504 G rank ns cap k' fl ur hf
  obtain ⟨S,n,h,j,L,m,d⟩ := sideChoice G rank ns cap k'.1 k'.2.1 k'.2.2 ur hf
  obtain ⟨P,F,s,p⟩ := pinnedPass G rank ns cap h
  refine ⟨a,b,fun _ i => ⟨_,truePass G s cap ((triangleMem G).mp i)⟩,S,n,h,j,L,m,d,?_,?_⟩
  · have q : ∀ T ∈ L, ∃ B ∈ feasible G W T, h ∈ B := by
      intro T i
      have r : h ∈ common G W T ∩ K := by rw [(d T i).2.2];simp
      exact ⟨_,truePass G s cap (d T i).1,(p T (d T i).1).2 (mem_inter.mp r).1⟩
    have l := budget G q
    omega
  exact fun _ _ pair _ t _ v => noIntersection G cap ur hf d n v t pair

#print axioms concrete
#print axioms alternative
#print axioms simultaneousBounds
end E628.Global
