import SpineFinish

namespace BurrP1.Twin.Spine
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c t d b k : ℕ}

/-- Original threshold for every host, including hosts with loops or digons.
    The sole structural conditions are on the target. -/
theorem embed (D : Digraph V) (a : Fin t → Fin c) (u : Fin d → Fin c) (w : Fin b → Fin t)
    (hc : 0 < c) (ht : 0 < t) (front : Front a) (onto : Function.Surjective w)
    (chi : ((2*(c+t+d+b)-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ∃ f : Tree c t d b → V, Function.Injective f ∧
      ∀ x y, Edge a u w x y → D.Adj (f x) (f y) := by
  classical
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  rw [← eq] at chi
  obtain ⟨f,fi,fe⟩ := oriented E.Adj ori a u w hc ht front onto chi
  exact ⟨f,fi,fun x y e => sub _ _ (fe x y e)⟩

def Fits (T : Digraph (Fin k)) :=
  ∃ c t d b : ℕ, ∃ e : Fin k ≃ Tree c t d b,
    ∃ a : Fin t → Fin c, ∃ u : Fin d → Fin c, ∃ w : Fin b → Fin t,
      0 < c ∧ 0 < t ∧ Front a ∧ Function.Surjective w ∧
      ∀ x y, T.Adj x y → Edge a u w (e x) (e y)

theorem bound (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (fits : Fits T) :
    ContainsSubdigraph D T := by
  obtain ⟨c,t,d,b,e,a,u,w,hc,ht,front,onto,arcs⟩ := fits
  have sz : k = c+(t+d)+b := by simpa [Tree,Branch] using Fintype.card_congr e
  rw [show k=c+t+d+b by omega] at chi
  obtain ⟨f,fi,fe⟩ := embed D a u w hc ht front onto chi
  exact ⟨f ∘ e,fi.comp e.injective,fun x y e => fe _ _ (arcs _ _ e)⟩

def rev {W : Type} (D : Digraph W) : Digraph W := ⟨fun x y => D.Adj y x⟩

theorem dual (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (fits : Fits (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := bound (rev D) chi (rev T) fits
  exact ⟨f,fi,fun x y a => fe y x a⟩

/-- The exact seven-vertex tree in MixedBlock. The centre is existential. -/
theorem seven (D : Digraph V)
    (chi : ((12 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ∃ x p q u v y z : V, [x,p,q,u,v,y,z].Nodup ∧ D.Adj p x ∧ D.Adj x q ∧
      D.Adj p u ∧ D.Adj v q ∧ D.Adj v y ∧ D.Adj v z := by
  let w := fun i : Fin 3 => if i.val=0 then (0 : Fin 2) else 1
  have onto : Function.Surjective w := by
    intro j
    by_cases e : j=0
    · exact ⟨0,by rw [e];rfl⟩
    exact ⟨1,show (1 : Fin 2) = j from by omega⟩
  have front : Front (id : Fin 2 → Fin 2) := by unfold Front;decide
  obtain ⟨f,fi,fe⟩ := embed D (id : Fin 2 → Fin 2) (Fin.elim0 : Fin 0 → Fin 2)
    w (by decide) (by decide) front onto chi
  let x : Tree 2 2 0 3 := .inl (.inl 0)
  let q : Tree 2 2 0 3 := .inl (.inl 1)
  let p : Tree 2 2 0 3 := .inl (.inr (.inl 0))
  let v : Tree 2 2 0 3 := .inl (.inr (.inl 1))
  let u : Tree 2 2 0 3 := .inr 0
  let y : Tree 2 2 0 3 := .inr 1
  let z : Tree 2 2 0 3 := .inr 2
  refine ⟨f x,f p,f q,f u,f v,f y,f z,?_,fe p x rfl,fe x q rfl,fe p u rfl,
    fe v q rfl,fe v y rfl,fe v z rfl⟩
  have n : [x,p,q,u,v,y,z].Nodup := by simp [x,p,q,u,v,y,z]
  exact n.map fi

#print axioms embed
#print axioms bound
#print axioms dual
#print axioms seven
end BurrP1.Twin.Spine
