import PairStage
namespace BurrP1.Twin.Spine.PairStage
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}

omit [Fintype V] in
theorem lower (good : PairStage.Good A f) (x y : V) (high : 2<f x) :
    ∃ z, A x z ∧ 0<f z ∧ f z<f x ∧ z≠y := by
  obtain ⟨u,v,e,h,pu,qu,pv,qv,n⟩ := (good x (by omega)).2 (by omega)
  by_cases k : u=y
  · exact ⟨v,h,pv,by omega,by subst y;exact n.symm⟩
  exact ⟨u,e,pu,by omega,k⟩

omit [Fintype V] in
theorem pair (good : PairStage.Good A f) (x : V) (b : ℕ) (hr : 2≤b) (top : f x=2*b-1) :
    ∃ y w, A x y ∧ A x w ∧ b≤f y ∧ f y<f x ∧ 0<f w ∧ f w<f x ∧ y≠w ∧
      (f w ≤ f y+1-b ∨ f y ≤ f w) ∧ (f y=2*b-2 ∨ f w=2*b-2) := by
  obtain ⟨z,e,u⟩ := (good x (by omega)).1
  obtain ⟨w,h,p,q,n⟩ := lower good x z (by omega)
  by_cases k : b≤f w
  · exact ⟨w,z,h,e,k,q,by omega,by omega,n,by omega⟩
  exact ⟨z,w,e,h,by omega,by omega,p,q,n.symm,by omega⟩

theorem rankValid (good : PairStage.Good A f) : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f := by
  intro z a
  refine ⟨mem_univ _,by omega,fun b => ?_⟩
  obtain ⟨u,g,k⟩ := (good z b).1
  exact ⟨u,g,by omega⟩

#print axioms lower
#print axioms pair
#print axioms rankValid
end BurrP1.Twin.Spine.PairStage
