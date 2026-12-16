import BRMany
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {k t c b r s : ℕ}
set_option maxHeartbeats 1400000

/-- All arcs are optional. r counts back from the sink, starting at 1. -/
def Window (c t b r : ℕ) (T : Digraph (Fin k)) :=
  ∃ e : Fin k ≃ Tree (c+1) t 0 b, ∃ a : Fin t → Fin c, ∃ w : Fin b → Fin t,
    Function.Injective a ∧ Function.Surjective w ∧
    (∀ z,(a z).val < r) ∧
    ∀ x y, T.Adj x y → Edge (fun z => (a z).succ) Fin.elim0 w (e y) (e x)

omit [Fintype V] in
theorem mirror (D : Digraph V) : fromRel (rev D).Adj = fromRel D.Adj := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  rw [fromRel_adj,fromRel_adj]
  exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)

theorem uniform (D : Digraph V)
    (chi : ((2*k-2+s : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (ht : 0<t) (shape : Window c t b r T)
    (band : r ≤ 3*t/2+2+s ∨ (t=2 ∧ r ≤ 6+s)) :
    ContainsSubdigraph D T := by
  classical
  obtain ⟨e,a,w,ai,onto,pos,arcs⟩ := shape
  have hc : 0<c := by have := (a ⟨0,ht⟩).isLt;omega
  have sz : k = c+1+(t+0)+b := by simpa [Tree,Branch] using Fintype.card_congr e
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost (rev D)
  rw [← mirror D,← eq,show k=c+t+b+1 by omega] at chi
  rcases band with h|⟨rfl,h⟩
  · obtain ⟨f,fi,fe⟩ := several E.Adj ori a w hc ht ai onto pos (by unfold allowance;omega) chi
    exact ⟨f ∘ e,fi.comp e.injective,fun x y ar => sub _ _ (fe _ _ (arcs _ _ ar))⟩
  obtain ⟨f,fi,fe⟩ := widened E.Adj ori a w hc ai onto (fun z => (pos z).trans_le h) chi
  exact ⟨f ∘ e,fi.comp e.injective,fun x y ar => sub _ _ (fe _ _ (arcs _ _ ar))⟩

theorem extra (D : Digraph V)
    (chi : ((2*k-1 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Window c 2 b 7 T) : ContainsSubdigraph D T := by
  have hk : 1 ≤ k := by
    obtain ⟨e,_⟩ := shape
    have sz : k = c+1+(2+0)+b := by simpa [Tree,Branch] using Fintype.card_congr e
    omega
  rw [show 2*k-1=2*k-2+1 by omega] at chi
  exact uniform D chi T (by decide) shape (.inr ⟨rfl,by decide⟩)

theorem sharpen (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Window c 2 b 7 T)
    (E : Digraph V) (ori : ∀ x y,E.Adj x y → ¬E.Adj y x)
    (sub : ∀ x y,E.Adj x y → D.Adj y x) (eq : fromRel E.Adj = fromRel D.Adj) :
    ContainsSubdigraph D T ∨ ∃ U, Residual E.Adj c b U := by
  obtain ⟨e,a,w,ai,onto,pos,arcs⟩ := shape
  have hc : 0<c := by have := (a 0).isLt;omega
  have sz : k = c+1+(2+0)+b := by simpa [Tree,Branch] using Fintype.card_congr e
  rw [← eq,show k=c+2+b+1 by omega] at chi
  rcases seven E.Adj ori a w hc ai onto (s:=0) pos chi with ⟨f,fi,fe⟩|gap
  · exact .inl ⟨f ∘ e,fi.comp e.injective,fun x y ar => sub _ _ (fe _ _ (arcs _ _ ar))⟩
  exact .inr gap

theorem original (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Window c 2 b 7 T)
    (E : Digraph V) (ori : ∀ x y,E.Adj x y → ¬E.Adj y x)
    (sub : ∀ x y,E.Adj x y → D.Adj y x) (eq : fromRel E.Adj = fromRel D.Adj)
    (test : Test E.Adj c b) : ContainsSubdigraph D T := by
  rcases sharpen D chi T shape E ori sub eq with ok | ⟨U,gap⟩
  · exact ok
  exact (clears E.Adj ori test U gap).elim

theorem anyPosition (D : Digraph V) (T : Digraph (Fin k))
    (shape : Window c 2 b c T) (hc : 2≤c)
    (E : Digraph V) (ori : ∀ x y,E.Adj x y → ¬E.Adj y x)
    (sub : ∀ x y,E.Adj x y → D.Adj y x)
    (S : Finset V) (ne : S.Nonempty)
    (deg : ∀ x ∈ S, max (c+1) (b+2) ≤ (inc E.Adj S x).card)
    (up : ∀ x ∈ S, (out E.Adj univ x).card = b+c-1)
    (high : ∀ x ∈ S, c+2+b ≤ (inc E.Adj univ x).card) :
    ContainsSubdigraph D T := by
  obtain ⟨e,a,w,ai,onto,_,arcs⟩ := shape
  obtain ⟨f,fi,fe⟩ := freePair E.Adj S ne hc deg up high a w ai onto ori
  exact ⟨f ∘ e,fi.comp e.injective,fun x y ar => sub _ _ (fe _ _ (arcs _ _ ar))⟩

#print axioms mirror
#print axioms uniform
#print axioms extra
#print axioms sharpen
#print axioms original
#print axioms anyPosition
end BurrP1.Twin.Spine.Multi.Seven
