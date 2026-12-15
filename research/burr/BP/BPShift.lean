import BPRotate
namespace BurrP1.Batch.LocalMove.Distance
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {k n : ℕ} {V : Type}

variable (D : Digraph V) {r : ℕ}

/-- Repair an endpoint with a backward arc. Two consecutive old
positions survive. No assumption on the direction of the free arcs. -/
theorem twoFixed (tour : Tour D) (hr : 3≤r) (f : ℕ → V) (ok : Seq D r f)
    (y : V) (free : ∀ i, i<r → f i≠y)
    (chord : ∃ j, j+2<r ∧ D.Adj (f (r-1)) (f j)) :
    ∃ g, Seq D (r+1) g ∧ ∃ u, u+1<r ∧ g u=f u ∧ g (u+1)=f (u+1) := by
  obtain ⟨s,sr,gs⟩ := enter D tour f ok y free
  let g := slot f y s
  by_cases big : 2≤s
  · exact ⟨g,gs,0,by omega,by simp [g,slot,show 0<s by omega],
      by simp [g,slot,show 1<s by omega]⟩
  have same (x : ℕ) (sx : s≤x) : g (x+1)=f x := by
    simp [g,slot,show ¬ x+1<s by omega,show x+1≠s by omega]
  have backArc : ∃ a b, a+1<b ∧ b<r+1 ∧ D.Adj (g b) (g a) := by
    obtain ⟨j,le,q⟩ := chord
    have er : g r=f (r-1) := by simpa [show r-1+1=r by omega] using same (r-1) (by omega)
    by_cases hj : j<s
    · exact ⟨j,r,by omega,by omega,by rw [er,show g j=f j by simp [g,slot,hj]];exact q⟩
    exact ⟨j+1,r,by omega,by omega,by rw [er,same j (by omega)];exact q⟩
  obtain ⟨a,b,ab,br,rev,arr⟩ := rotate D tour g gs backArc
  have sb : s+1<b := by
    by_contra bad
    have ax : a=0 := by omega
    have bx : b=2 := by omega
    have sx : s=1 := by omega
    have z : g 0=f 0 := by simp [g,slot,sx]
    rw [ax,bx,z,show g 2=f 1 from same 1 (by omega)] at rev
    exact tour.1 _ _ (ok.2 0 (by omega)) rev
  let u := max a s
  have fix (i : ℕ) (lo : u ≤ i) (hi : i<b) : move g a b i=f i := by
    have h : a≤u := le_max_left _ _
    have j : s≤u := le_max_right _ _
    simp only [move,if_neg (show ¬i<a by omega),if_pos hi]
    exact same _ (by omega)
  have ub : u+1<b := by unfold u;omega
  exact ⟨move g a b,arr,u,by omega,fix _ le_rfl (by omega),fix _ (by omega) ub⟩

#print axioms twoFixed
end BurrP1.Batch.LocalMove.Distance
