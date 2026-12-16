import BSNarrow
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 2200000

/-- Small pool, small exact level, or no possible full internal sender. -/
def Pass (D : ℕ) :=
  (pool A D).card ≤ 2*D ∨ (level A D (pool A D)).card ≤ D ∨
  ∀ x ∈ pool A D, (out A (pool A D) x).card < D

theorem forcesMore (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Window c 2 b 7 T)
    (miss : ¬ ContainsSubdigraph D T)
    (E : Digraph V) (asym : ∀ x y,E.Adj x y → ¬E.Adj y x)
    (sub : ∀ x y,E.Adj x y → D.Adj y x) (eq : fromRel E.Adj = fromRel D.Adj) :
    (fromRel D.Adj).chromaticNumber = ((2*k-2 : ℕ) : ℕ∞) ∧
    ¬ Pass E.Adj (k-4) ∧
    ∃ U,Fault E.Adj c b U ∧ 2*(k-4)+1 ≤ U.card ∧ k-4+1 ≤ (level E.Adj (k-4) U).card := by
  have last := (remaining D chi T shape miss E asym sub eq).1
  refine ⟨last,?_⟩
  obtain ⟨e,a,w,ai,onto,pos,arcs⟩ := shape
  have hc : 0<c := by have := (a 0).isLt;omega
  have hb : 2≤b := by simpa using Fintype.card_le_of_surjective w onto
  have sz : k = c+1+(2+0)+b := by simpa [Tree,Branch] using Fintype.card_congr e
  rw [← eq,show k=c+2+b+1 by omega] at chi
  rcases narrow E.Adj asym a w hc ai onto pos chi with ⟨f,fi,fe⟩ | ⟨U,bad⟩
  · exact (miss ⟨f ∘ e,fi.comp e.injective,fun x y ar => sub _ _ (fe _ _ (arcs _ _ ar))⟩).elim
  have lo := bad.2.1
  have size := bad.1.2.2.1
  have contain : U ⊆ pool E.Adj (b+c-1) := by
    intro x hx
    obtain ⟨a,_,g⟩ := bad.1.1.2 _ hx
    exact mem_filter.mpr ⟨mem_univ _,a,g⟩
  rw [show k-4=b+c-1 by omega]
  refine ⟨?_,U,bad,by omega,by omega⟩
  rintro (few|exactFew|no)
  · have := card_le_card contain;omega
  · have t : level E.Adj (b+c-1) U ⊆ level E.Adj (b+c-1) (pool E.Adj (b+c-1)) :=
      filter_subset_filter _ contain
    have := card_le_card t;omega
  obtain ⟨x,hx,_,full⟩ := bad.2.2.1
  exact (no x (contain hx)).not_ge (full.ge.trans (card_le_card (show out E.Adj U x ⊆
    out E.Adj (pool E.Adj (b+c-1)) x from filter_subset_filter _ contain)))

theorem nextScreen (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Window c 2 b 7 T)
    (E : Digraph V) (asym : ∀ x y,E.Adj x y → ¬E.Adj y x)
    (sub : ∀ x y,E.Adj x y → D.Adj y x) (eq : fromRel E.Adj = fromRel D.Adj)
    (test : Pass E.Adj (k-4)) : ContainsSubdigraph D T := by
  by_contra miss
  exact (forcesMore D chi T shape miss E asym sub eq).2.1 test
#print axioms forcesMore
#print axioms nextScreen
end BurrP1.Twin.Spine.Multi.Seven
