import Bounds
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Repeated Sumner.Round54
open private tour from CopyHall
namespace Sumner.Round55
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
def residue : ℕ → ℕ → ℕ
  | 0,h => h
  | k+1,h => residue k ((h-1)/2)

theorem reserveSet {G : Digraph V} [DecidableRel G.Adj] (t : G.IsTournament) (k h : ℕ)
    (A : Finset V) (sz : A.card≤h) (zero : residue k h=0) :
    ∃ R⊆A, R.card≤k ∧ ∀ z∈A\R, ∃ r∈R,G.Adj z r := by
  classical
  induction k generalizing h A with
  | zero =>
    have eq : A=∅ := card_eq_zero.mp (by simpa [residue] using sz.trans_eq zero)
    subst A; exact ⟨∅,by simp⟩
  | succ k ih =>
    by_cases ha : A.Nonempty
    · obtain ⟨x,hx,small⟩ := Sumner.Round49.peel t A ha
      let B := A.filter (G.Adj x)
      obtain ⟨Q,sub,num,hit⟩ := ih ((h-1)/2) B (by dsimp [B]; omega) zero
      refine ⟨insert x Q,insert_subset hx (sub.trans (filter_subset _ _)),(card_insert_le x Q).trans (by omega),?_⟩
      intro z hz
      obtain ⟨za,nq⟩ := mem_sdiff.mp hz
      simp only [mem_insert,not_or] at nq
      by_cases edge : G.Adj x z
      · obtain ⟨r,hr,e⟩ := hit z (mem_sdiff.mpr ⟨mem_filter.mpr ⟨za,edge⟩,nq.2⟩)
        exact ⟨r,mem_insert_of_mem hr,e⟩
      · exact ⟨x,mem_insert_self _ _,(t.2 z x nq.1).mpr edge⟩
    · rw [not_nonempty_iff_eq_empty.mp ha]; exact ⟨∅,by simp⟩

def leafAdd (C : Digraph W) (p : W) (b : Bool) : Digraph (Option W) where
  Adj
    | some x,some y => C.Adj x y
    | none,some y => y=p ∧ b=false
    | some x,none => x=p ∧ b=true
    | none,none => False

theorem peelRule {C : Digraph W} {h a : ℕ} (p : W) (b : Bool) (bd : Bound C a)
    (room : a≤h) (zero : residue (h-a) h=0) : Bound (leafAdd C p b) h := by
  intro V _ _ G _ t sz
  classical
  obtain ⟨R,_,num,hit⟩ := reserveSet (tour t b) (h-a) h univ (by simp [sz]) zero
  obtain ⟨f,fi,free⟩ := inside bd G t (univ\R) (by rw [card_sdiff_of_subset (subset_univ _),card_univ,sz];omega)
  obtain ⟨r,hr,edge⟩ := hit (f p) (free p)
  let g : Option W → V := fun o => o.elim r f
  have ne (i : W) : f i≠r := fun e => (mem_sdiff.mp (free i)).2 (e ▸ hr)
  refine ⟨⟨g,?_⟩,?_⟩
  · rintro (_|i) (_|j) e
    · contradiction
    · obtain ⟨rfl,hb⟩ := e
      simpa [g,signed,hb] using edge
    · obtain ⟨rfl,hb⟩ := e
      simpa [g,signed,hb] using edge
    · exact f.map_adj' e
  · rintro (_|i) (_|j) e
    · rfl
    · exact (ne j e.symm).elim
    · exact (ne i e).elim
    · exact congrArg some (fi e)
end Sumner.Round55
