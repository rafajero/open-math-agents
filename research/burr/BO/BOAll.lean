import BOWindow
namespace BurrP1.Twin.Spine.Multi.Ranged
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c t b d m k : ℕ}

theorem takeRoute [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ u v,A u v → ¬ A v u)
    (a : Fin t → Fin c) (u : Fin d → Fin c)
    (hc : 0<c) (ht : 0<t) (ok : Window b a u)
    (sz : m+2=c+t+d+b)
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ F, Expand (Thirteen.flip A) (b+d+c-1) t F ∧ Chosen A F a u := by
  obtain ⟨F,exp,thin⟩ := reserve A ori (D:=b+d+c-1) ht
  refine ⟨F,exp,?_⟩
  let n := Budget c t d b
  have room : c-1+(2*n+1)≤2*m+1 := by unfold n Budget;omega
  by_cases pal : Density.colours A F (2*n+1)
  · obtain ⟨Z,_,bad,deg⟩ := Density.core A ori (p:=2*m+1) (by omega) chi
    have high : ∀ x ∈ Z \ F,m < (inc A univ x).card := by
      intro x hx
      obtain ⟨xZ,xF⟩ := mem_sdiff.mp hx
      have eq : 2*m+1 ≤ (inc A Z x).card+(out A Z x).card := deg x xZ
      have := (thin x xF).2
      have := liftOut A x Z
      have eq' : (inc A Z x).card ≤ (inc A univ x).card := liftOut (Thirteen.flip A) x Z
      omega
    rcases ok.1 with gates | crop
    · exact assign A ori Z F a u gates (m:=m) (by omega) high
        (route A ori Z F hc ht sz thin bad pal room)
    exact outerShift A ori Z F a u hc ht crop sz thin high bad pal (by omega)
  exact earlyInside A ori F a u hc (by unfold Budget;omega) ok.2 pal
theorem embed (D : Digraph V) (a : Fin t → Fin c) (u : Fin d → Fin c) (w : Fin b → Fin t)
    (hc : 0 < c) (ht : 0 < t) (ok : Window b a u) (onto : Function.Surjective w)
    (chi : ((2*(c+t+d+b)-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ∃ f : Tree c t d b → V, Function.Injective f ∧
      ∀ x y, Edge a u w x y → D.Adj (f x) (f y) := by
  classical
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  rw [← eq] at chi
  rw [show 2*(c+t+d+b)-2=2*(c+t+d+b-2)+2 by omega] at chi
  obtain ⟨F,exp,sel⟩ := takeRoute E.Adj ori a u hc ht ok (m:=c+t+d+b-2) (by omega) chi
  obtain ⟨f,fi,fe⟩ := Spine.build E.Adj F a u w onto exp sel
  exact ⟨f,fi,fun x y e => sub _ _ (fe x y e)⟩

def Shape (T : Digraph (Fin k)) :=
  ∃ c t d b : ℕ, ∃ e : Fin k ≃ Tree c t d b,
    ∃ a : Fin t → Fin c, ∃ u : Fin d → Fin c, ∃ w : Fin b → Fin t,
      0 < c ∧ 0 < t ∧ Window b a u ∧ Function.Surjective w ∧
      ∀ x y, T.Adj x y → Edge a u w (e x) (e y)

theorem bound (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (fits : Shape T) :
    ContainsSubdigraph D T := by
  obtain ⟨c,t,d,b,e,a,u,w,hc,ht,ok,onto,arcs⟩ := fits
  have sz : k = c+(t+d)+b := by simpa [Tree,Branch] using Fintype.card_congr e
  rw [show k=c+t+d+b by omega] at chi
  obtain ⟨f,fi,fe⟩ := embed D a u w hc ht ok onto chi
  exact ⟨f ∘ e,fi.comp e.injective,fun x y e => fe _ _ (arcs _ _ e)⟩

theorem dual (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (fits : Shape (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := bound (rev D) chi (rev T) fits
  exact ⟨f,fi,fun x y a => fe y x a⟩


#print axioms takeRoute
#print axioms embed
#print axioms bound
#print axioms dual
end BurrP1.Twin.Spine.Multi.Ranged
