import GlobalBudget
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

/-- Refine P62's distinctAt by charging only triangles outside the
overlap whose whole common neighbourhood lies inside it. -/
noncomputable def charged (W Z : Finset V) := by
  classical
  exact (triangles G W).filter fun T =>
    Z ⊆ W \ T ∧ common G W T ⊆ Z ∧ (feasible G W T).Nonempty

theorem chargeMem : T ∈ charged G W Z ↔ Target G W 3 T ∧
    Z ⊆ W \ T ∧ common G W T ⊆ Z ∧ (feasible G W T).Nonempty := by
  classical
  simp only [charged,mem_filter,triangleMem]

theorem chargedSub (s : System G W 5 3 P F) (W' : Finset V) :
    charged G W W' ⊆ signatures G W W' := by
  intro T i
  obtain ⟨t,d,b,_⟩ := (chargeMem G).mp i
  exact realized G s t d b

theorem pay (sys : System G W 5 3 P F)
    (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4)
    (t : Target G W 3 T) (a : Z ⊆ W \ T) (b : common G W T ⊆ Z) :
    T ∈ charged G W Z :=
  (chargeMem G).mpr ⟨t,a,b,_,truePass G sys cap t⟩

theorem payAt (sys : System G W 5 3 P F) (cap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card ≤ 4) (kw : K ⊆ W) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (ne : j ≠ i) :
    Sync.demand G W K u f i j + Sync.demand G W K u f j i +
      fee G K (far G W K) (far G W K) f i j ≤
        (charged G W (Trio.overlap G W K u f i j)).card := by
  obtain ⟨A,c,h⟩ := collectAt G kw two ur hf ne
  obtain ⟨B,d,k⟩ := collectAt G kw two ur hf ne.symm
  have sub (k : Fin 5) : band (far G W K) f k ⊆ band ((W \ K).erase u) f k :=
    fun _ h => mem_filter.mpr ⟨farSub G ur (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have dis : Disjoint (band ((W \ K).erase u) f i) (band ((W \ K).erase u) f j) :=
    disjoint_left.mpr fun _ a b => ne ((mem_filter.mp b).2.symm.trans (mem_filter.mp a).2)
  obtain ⟨M,n,p⟩ := farFamily G kw two (filter_subset _ _) (filter_subset _ _) (sub i) (sub j)
    (bandStable G hf (Subset.refl _)) (bandStable G hf (Subset.refl _)) dis
  change fee G K (far G W K) (far G W K) f i j = M.card at n
  have ab : Disjoint A B :=
    disjoint_left.mpr fun _ a b => Trio.separated (h _ a).2.1 (k _ b).2.2.2
  have m : Disjoint (A ∪ B) M := by
    apply disjoint_left.mpr
    intro T l r
    rcases mem_union.mp l with a|b
    · exact Trio.separated (p _ r).2.2.2 (h _ a).2.2.2
    exact Trio.separated (p _ r).2.1 (k _ b).2.2.2
  rw [c,d,n,← card_union_of_disjoint ab,← card_union_of_disjoint m]
  apply card_le_card
  intro T l
  rcases mem_union.mp l with ab'|r
  · rcases mem_union.mp ab' with a|b
    · obtain ⟨t,sub',v,_⟩ := h _ a
      exact pay G sys cap t (inter_subset_left.trans sub') v
    obtain ⟨t,sub',v,_⟩ := k _ b
    rw [inter_comm] at v
    exact pay G sys cap t (inter_subset_right.trans sub') v
  obtain ⟨t,sub',v,_⟩ := p _ r
  exact pay G sys cap t (inter_subset_left.trans sub') v


#print axioms chargeMem
#print axioms chargedSub
#print axioms pay
#print axioms payAt
end E628.Global
