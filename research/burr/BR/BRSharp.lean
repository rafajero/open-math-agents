import BRStrict
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 1800000

def pool (D : ℕ) :=
  univ.filter fun x => (out A univ x).card ≤ D ∧ 2*D+5 ≤
    (inc A univ x).card + (out A univ x).card

def Screen (c b : ℕ) := Test A c b ∨ (pool A (b+c-1)).card < 2*(b+c-1)

include ori in
theorem finiteScreen (a : Fin 2 → Fin c) (w : Fin b → Fin 2) (hc : 0<c)
    (ai : Function.Injective a) (onto : Function.Surjective w)
    (pos : ∀ z,(a z).val < 7+s)
    (chi : ((2*(c+2+b+1)-2+s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (test : Screen A c b) : Placed A a w := by
  rcases strict A ori a w hc ai onto pos chi with done|⟨U,h,size⟩
  · exact done
  rcases test with basic|few
  · exact (clears A ori basic U h).elim
  exfalso
  apply few.not_ge
  apply size.trans
  apply card_le_card
  intro x hx
  obtain ⟨u,_,v⟩ := h.1.2 _ hx
  exact mem_filter.mpr ⟨mem_univ _,u,v⟩

theorem positionSeven (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Window c 2 b 7 T)
    (E : Digraph V) (asym : ∀ x y,E.Adj x y → ¬E.Adj y x)
    (sub : ∀ x y,E.Adj x y → D.Adj y x) (eq : fromRel E.Adj = fromRel D.Adj)
    (test : Screen E.Adj c b) : ContainsSubdigraph D T := by
  obtain ⟨e,a,w,ai,onto,pos,arcs⟩ := shape
  have hc : 0<c := by have := (a 0).isLt;omega
  have sz : k = c+1+(2+0)+b := by simpa [Tree,Branch] using Fintype.card_congr e
  rw [← eq,show k=c+2+b+1 by omega] at chi
  obtain ⟨f,fi,fe⟩ := finiteScreen E.Adj asym a w hc ai onto (s:=0) pos chi test
  exact ⟨f ∘ e,fi.comp e.injective,fun x y ar => sub _ _ (fe _ _ (arcs _ _ ar))⟩

/-- At the sharp threshold any missing copy forces the same restrictions
in every choice of a pruned orientation of the reverse host. -/
theorem remaining (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Window c 2 b 7 T)
    (miss : ¬ ContainsSubdigraph D T)
    (E : Digraph V) (asym : ∀ x y,E.Adj x y → ¬E.Adj y x)
    (sub : ∀ x y,E.Adj x y → D.Adj y x) (eq : fromRel E.Adj = fromRel D.Adj) :
    (fromRel D.Adj).chromaticNumber = ((2*k-2 : ℕ) : ℕ∞) ∧
    ¬ Screen E.Adj c b ∧
    ∃ U, Residual E.Adj c b U ∧ 2*(k-4) ≤ U.card := by
  have limit : (fromRel D.Adj).chromaticNumber ≤ ((2*k-2 : ℕ) : ℕ∞) := by
    by_contra! too
    have hi : ((2*k-2 : ℕ) : ℕ∞)+1 ≤ (fromRel D.Adj).chromaticNumber :=
      (ENat.add_one_le_iff (by exact ENat.natCast_ne_top _)).mpr too
    have hk : 1 ≤ k := by
      obtain ⟨e,_⟩ := shape
      have sz : k = c+1+(2+0)+b := by simpa [Tree,Branch] using Fintype.card_congr e
      omega
    rw [← Nat.cast_one (R:=ℕ∞),← Nat.cast_add,show 2*k-2+1=2*k-1 by omega] at hi
    exact miss (extra D hi T shape)
  refine ⟨le_antisymm limit chi,fun h => miss (positionSeven D chi T shape E asym sub eq h),?_⟩
  obtain ⟨e,a,w,ai,onto,pos,arcs⟩ := shape
  have hc : 0<c := by have := (a 0).isLt;omega
  have sz : k = c+1+(2+0)+b := by simpa [Tree,Branch] using Fintype.card_congr e
  rw [← eq,show k=c+2+b+1 by omega] at chi
  rcases strict E.Adj asym a w hc ai onto (s:=0) pos chi with ⟨f,fi,fe⟩|⟨U,g,h⟩
  · exact (miss ⟨f ∘ e,fi.comp e.injective,fun x y ar => sub _ _ (fe _ _ (arcs _ _ ar))⟩).elim
  exact ⟨U,g,by omega⟩
#print axioms finiteScreen
#print axioms positionSeven
#print axioms remaining
end BurrP1.Twin.Spine.Multi.Seven
