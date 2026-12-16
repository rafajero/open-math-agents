import ShareCut
import ModuleTest
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628 P66. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Shared
open Finset E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]

omit [Fintype V] in
/-- Counting distinct one-point extensions, with the point restricted
to a prescribed set. The sets indexing the extensions need not be
themselves the extensions. -/
theorem slots (J : Finset (Finset V)) (f : Finset V → Finset V)
    (inj : Set.InjOn f (J : Set (Finset V)))
    (all : ∀ T ∈ J, C ⊆ f T ∧ (f T).card = C.card + 1 ∧ f T \ C ⊆ X) :
    J.card ≤ X.card := by
  have b : J.card ≤ (powersetCard 1 X).card := by
    apply card_le_card_of_injOn (fun T => f T \ C)
    · intro T i
      obtain ⟨sub,n,inc⟩ := all T i
      exact mem_powersetCard.mpr ⟨inc,by rw [card_sdiff_of_subset sub,n];omega⟩
    intro T i U j e
    apply inj i j
    exact (union_sdiff_of_subset (all T i).1).symm.trans
      ((congrArg (fun D => C ∪ D) e).trans (union_sdiff_of_subset (all U j).1))
  simpa using b

theorem tipBound (k' : Target G W 2 K)
    (all : ∀ T ∈ L, Target G W 3 T ∧ K ⊆ T ∧ T ⊆ common G W A) :
    L.card ≤ (common G W K ∩ common G W A).card := by
  apply slots (C:=K) L id (fun _ _ _ _ e => e)
  intro T i
  obtain ⟨t,kt,ta⟩ := all T i
  refine ⟨kt,t.2.2.trans (by rw [k'.2.2]),?_⟩
  intro p j
  obtain ⟨pt,pk⟩ := mem_sdiff.mp j
  exact mem_inter.mpr ⟨(commonMem G).mpr ⟨mem_sdiff.mpr ⟨t.1 pt,pk⟩,
    fun z zk => t.2.1 pt (kt zk) (fun e => pk (e.symm ▸ zk))⟩,ta pt⟩

theorem fifthBound (sys : System G W 5 3 P F)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (n : A.card = 4)
    (all : ∀ T ∈ L, Target G W 3 T ∧ K ⊆ T ∧ A ⊆ F T) :
    L.card ≤ (common G W K \ (A ∪ common G W A)).card := by
  apply slots (C:=A) L F
  · intro T i U j e
    have a := (all T i).1
    have b := (all U j).1
    exact (Sync.simultaneous G sys a a).1.symm.trans
      ((congrArg (common G W) e).trans (Sync.simultaneous G sys b b).1)
  intro T i
  obtain ⟨t,kt,af⟩ := all T i
  refine ⟨af,(sys.count T t).trans (by rw [n]),?_⟩
  intro z j
  obtain ⟨zf,za⟩ := mem_sdiff.mp j
  have h' := sys.inside T t zf
  obtain ⟨zw,zt⟩ := (commonMem G).mp h'
  refine mem_sdiff.mpr ⟨(commonMem G).mpr ⟨mem_sdiff.mpr
    ⟨(mem_sdiff.mp zw).1,fun zk => (mem_sdiff.mp zw).2 (kt zk)⟩,
    fun p pi => zt _ (kt pi)⟩,?_⟩
  intro m
  have za' := (mem_union.mp m).resolve_left za
  obtain ⟨p,pi⟩ := card_pos.mp (show 0 < A.card by omega)
  exact Ink.stable G t.1 t.2.1 t.2.2 cap z h' p (sys.inside T t (af pi))
    (((commonMem G).mp za').2 _ pi)

theorem baseCount (a : A ⊆ common G W K) :
    (common G W K ∩ common G W A).card +
    (common G W K \ (A ∪ common G W A)).card + A.card = (common G W K).card := by
  have dis : Disjoint A (common G W K ∩ common G W A) := by
    apply disjoint_left.mpr
    intro p i j
    exact (mem_sdiff.mp ((commonMem G).mp (mem_inter.mp j).2).1).2 i
  have eq : common G W K ∩ (A ∪ common G W A) = A ∪ (common G W K ∩ common G W A) := by
    rw [inter_union_distrib_left,inter_eq_right.mpr a]
  have e := card_sdiff_add_card_inter (common G W K) (A ∪ common G W A)
  rw [eq,card_union_of_disjoint dis] at e
  omega

#print axioms slots
#print axioms tipBound
#print axioms fifthBound
#print axioms baseCount
end E628.Shared
