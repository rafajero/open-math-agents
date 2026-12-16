import ShareQuota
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

noncomputable def options (W U : Finset V) (h : V) (T : Finset V) :=
  candidates G W (common G W T) U h

noncomputable def shadows (W U : Finset V) (h : V) (L : Finset (Finset V)) :=
  (L.biUnion (options G W U h)).biUnion (powersetCard 4)

theorem used (sys : System G W 5 3 P F)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (all : ∀ T ∈ L, Target G W 3 T ∧ h ∈ T ∧ T ∩ U = {h})
    (i : T ∈ L) : powersetCard 4 (F T) ⊆ shadows G W U h L := by
  obtain ⟨t,a,b⟩ := all T i
  exact fun _ j => mem_biUnion.mpr ⟨F T,mem_biUnion.mpr
    ⟨T,i,(privateSet G sys cap t (Subset.refl _) a b).1⟩,j⟩

/-- A repeated four-set must pay for two distinct sets of vertices
inside the common neighbourhood and for the mixed boundary outside. -/
def Allows (W A : Finset V) (m : ℕ) : Prop :=
  m ≤ 1 ∨ ∃ K, Target G W 2 K ∧ Stable G (common G W A \ K) ∧
    m ≤ (common G W K ∩ common G W A).card ∧
    m ≤ (common G W K \ (A ∪ common G W A)).card ∧
    2 * m + 4 ≤ (common G W K).card ∧
    18 ≤ (mixed G W K).card ∧
    2 * m + 6 + (mixed G W K).card ≤ W.card ∧
    2 * m + 24 ≤ W.card

theorem allowed (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (sys : System G W 5 3 P F) (all : ∀ T ∈ L, Target G W 3 T) (A : Finset V) :
    Allows G W A (L.filter (fun T => A ∈ powersetCard 4 (F T))).card := by
  let I := L.filter (fun T => A ∈ powersetCard 4 (F T))
  change Allows G W A I.card
  by_cases s : I.card ≤ 1
  · exact Or.inl s
  obtain ⟨T,t⟩ := card_pos.mp (show 0 < I.card by omega)
  have a := (mem_powersetCard.mp (mem_filter.mp t).2).2
  obtain ⟨K,b,c,_,f⟩ := quota G rank ns cap sys a (lt_of_not_ge s) (fun Q q =>
    ⟨all _ (mem_filter.mp q).1,(mem_powersetCard.mp (mem_filter.mp q).2).1⟩)
  exact Or.inr ⟨K,b,c,f⟩

theorem weigh (sys : System G W 5 3 P F)
    (all : ∀ T ∈ L, Target G W 3 T)
    (sub : ∀ T ∈ L, powersetCard 4 (F T) ⊆ J)
    (c : Finset V → ℕ)
    (bound : ∀ A ∈ J, (L.filter (fun T => A ∈ powersetCard 4 (F T))).card ≤ c A) :
    5 * L.card ≤ ∑ A ∈ J, c A := by
  refine le_trans ?_ (sum_le_sum bound)
  simp_rw [card_filter]
  rw [sum_comm]
  apply le_of_eq
  symm
  trans ∑ _ ∈ L, (5 : ℕ)
  · apply sum_congr rfl
    intro T i
    rw [← card_filter]
    have e : J.filter (fun A => A ∈ powersetCard 4 (F T)) = powersetCard 4 (F T) := by
      ext A
      exact mem_filter.trans (and_iff_right_of_imp fun j => sub T i j)
    rw [e,card_powersetCard,sys.count _ (all _ i)]
    decide
  simp [Nat.mul_comm]

theorem weightedWin (rank : rk G W = 8)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (all : ∀ T ∈ L, Target G W 3 T ∧ h ∈ T ∧ T ∩ U = {h})
    (c : Finset V → ℕ)
    (bound : ∀ A ∈ shadows G W U h L, ∀ m, Allows G W A m → m ≤ c A)
    (small : ∑ A ∈ shadows G W U h L, c A < 5 * L.card) : Split G W 6 3 := by
  by_contra ns
  obtain ⟨P,F,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  have t := fun T i => (all T i).1
  exact small.not_ge (weigh G sys t (fun _ i => used G sys cap all i) c
    (fun A j => bound A j _ (allowed G rank ns cap sys t A)))

theorem linearWin (rank : rk G W = 8)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (all : ∀ T ∈ L, Target G W 3 T ∧ h ∈ T ∧ T ∩ U = {h})
    (lin : ∀ T ∈ L, ∀ U ∈ L, T ≠ U → (T ∩ U).card ≤ 1)
    (d : (L.biUnion (options G W U h)).card < L.card ∨
      (shadows G W U h L).card < 5 * L.card) : Split G W 6 3 := by
  rcases d with a|b
  · exact familyWin G rank cap all a
  by_contra ns
  obtain ⟨P,F,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  rw [← fiveSlots G sys (fun T i => (all T i).1) lin] at b
  refine b.not_ge (card_le_card ?_)
  intro A j
  obtain ⟨T,i,l⟩ := mem_biUnion.mp j
  exact used G sys cap all i l

#print axioms used
#print axioms allowed
#print axioms weigh
#print axioms weightedWin
#print axioms linearWin
end E628.Shared
