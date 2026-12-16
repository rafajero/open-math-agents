import ShareSide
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

/-- Whole ambient family, independent of the comparison set in P65. -/
noncomputable def triangles (W : Finset V) := by
  classical
  exact W.powerset.filter (Target G W 3)

omit [DecidableEq V] [Fintype V] in
theorem triangleMem : T ∈ triangles G W ↔ Target G W 3 T := by
  classical
  exact mem_filter.trans ⟨fun p => p.2,fun t => ⟨mem_powerset.mpr t.1,t⟩⟩

omit [Fintype V] in
/-- In particular every rotated face of every four-clique is included. -/
theorem faces (q : Target G W 4 Q) (i : x ∈ Q) :
    Q.erase x ∈ triangles G W := by
  exact (triangleMem G).mpr ⟨(erase_subset _ _).trans q.1,
    fun _ a _ b => q.2.1 (mem_erase.mp a).2 (mem_erase.mp b).2,
    by rw [card_erase_of_mem i,q.2.2]⟩

def Distances (W T B : Finset V) : Prop :=
  ∀ R ∈ triangles G W, (R \ T).card ≤ (B \ common G W R).card

noncomputable def globalList (W T : Finset V) := by
  classical
  exact (powersetCard 5 (common G W T)).filter fun B =>
    Stable G B ∧ common G W B = T ∧ Distances G W T B

theorem globalMem : B ∈ globalList G W T ↔
    (B ⊆ common G W T ∧ B.card = 5) ∧ Stable G B ∧ common G W B = T ∧ Distances G W T B := by
  classical
  simp only [globalList,mem_filter,mem_powersetCard]

theorem allPass (sys : System G W 5 3 P F)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (t : Target G W 3 T) : F T ∈ globalList G W T := by
  have sub := sys.inside _ t
  refine (globalMem G).mpr ⟨⟨sub,sys.count _ t⟩,
    fun _ i _ j => Ink.stable G t.1 t.2.1 t.2.2 cap _ (sub i) _ (sub j),
    (Sync.simultaneous G sys t t).1,?_⟩
  intro R j
  obtain ⟨w,c,_⟩ := (triangleMem G).mp j
  exact Cross.distance G sub (sys.proper _ t) (sys.full _ t) (Sync.inject G sys t)
    w c (Subset.refl _)

theorem toScreen (i : B ∈ globalList G W T) (ht : h ∈ T) (e : T ∩ U = {h}) :
    B ∈ screen G W U h (triangles G W) T := by
  classical
  obtain ⟨⟨sub,n⟩,s,r,d⟩ := (globalMem G).mp i
  have a : B ⊆ nb G (common G W T) h := fun _ j => (nbMem G).mpr
    ⟨sub j,(((commonMem G).mp (sub j)).2 h ht).symm⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨a,n⟩,s,by rw [r,e]⟩,d⟩

theorem globalWin (rank : rk G W = 8)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (t : Target G W 3 T) (bad : ¬ (globalList G W T).Nonempty) : Split G W 6 3 := by
  by_contra ns
  obtain ⟨P,F,s⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  exact bad ⟨_,allPass G s cap t⟩

#print axioms triangleMem
#print axioms faces
#print axioms globalMem
#print axioms allPass
#print axioms toScreen
#print axioms globalWin
end E628.Global
