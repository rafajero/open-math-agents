import ShareHall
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

/-- Use all other triangles as tests, including their entire common
neighbourhoods, before choosing anything for them. -/
noncomputable def screen (W U : Finset V) (h : V) (L : Finset (Finset V)) (T : Finset V) :=
  (options G W U h T).filter fun B =>
    ∀ R ∈ L, (R \ T).card ≤ (B \ common G W R).card

theorem survives (sys : System G W 5 3 P F)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (all : ∀ T ∈ L, Target G W 3 T ∧ h ∈ T ∧ T ∩ U = {h})
    (i : T ∈ L) : F T ∈ screen G W U h L T := by
  obtain ⟨t,a,b⟩ := all T i
  refine mem_filter.mpr ⟨(privateSet G sys cap t (Subset.refl _) a b).1,?_⟩
  intro R r
  have u' := (all R r).1
  exact Cross.distance G (sys.inside _ t) (sys.proper _ t) (sys.full _ t)
    (Sync.inject G sys t) u'.1 u'.2.1 (Subset.refl _)

theorem compatible (b : B ∈ screen G W U h L T)
    (c : C ∈ screen G W U h L R) (r : R ∈ L) :
    (R \ T).card ≤ (B \ C).card := by
  classical
  have sub : C ⊆ common G W R := (mem_powersetCard.mp
    (mem_filter.mp (mem_filter.mp c).1).1).1.trans (ShortSide.included G)
  exact ((mem_filter.mp b).2 R r).trans (card_le_card (sdiff_subset_sdiff (Subset.refl _) sub))

theorem separate (W U : Finset V) (h : V) (L : Finset (Finset V)) :
    (L : Set (Finset V)).PairwiseDisjoint (screen G W U h L) := by
  intro T i R j ne
  apply disjoint_left.mpr
  intro B a b
  have d := compatible G a b j
  have e := compatible G b a i
  simp only [sdiff_self,bot_eq_empty,card_empty,Nat.le_zero,card_eq_zero,sdiff_eq_empty_iff_subset] at d e
  exact ne (Subset.antisymm e d)

/-- Hall for lists screened against a fixed ambient family L is
equivalent to nonemptiness at each single triangle. -/
theorem screenedHallIff (W U : Finset V) (h : V) (L : Finset (Finset V)) :
    (∀ J ⊆ L, J.card ≤ (J.biUnion (screen G W U h L)).card) ↔
    ∀ T ∈ L, (screen G W U h L T).Nonempty := by
  constructor
  · intro h₀ T i
    have a := h₀ {T} (singleton_subset_iff.mpr i)
    simpa only [card_singleton,singleton_biUnion,Nat.one_le_iff_ne_zero,
      card_ne_zero] using a
  intro a J j
  have dj : (J : Set (Finset V)).PairwiseDisjoint (screen G W U h L) := fun _ i _ m =>
    separate G W U h L (j i) (j m)
  rw [card_biUnion dj]
  simpa using (sum_le_sum (s:=J) (f:=fun _ => (1 : ℕ))
    (g:=fun T => (screen G W U h L T).card) (fun T i => card_pos.mpr (a _ (j i))))

theorem screenedWin (rank : rk G W = 8)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (all : ∀ T ∈ L, Target G W 3 T ∧ h ∈ T ∧ T ∩ U = {h})
    (i : T ∈ L) (empty : screen G W U h L T = ∅) : Split G W 6 3 := by
  by_contra ns
  obtain ⟨P,F,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  exact notMem_empty _ (empty ▸ survives G sys cap all i : F T ∈ (∅ : Finset (Finset V)))

#print axioms survives
#print axioms compatible
#print axioms separate
#print axioms screenedHallIff
#print axioms screenedWin
end E628.Shared
