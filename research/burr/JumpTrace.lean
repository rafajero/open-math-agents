import JumpWindow

namespace BurrP1.Twin.Spine.Jump
open Finset SimpleGraph Thirteen Wide
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x) {m s c : ℕ}

omit [Fintype V] [DecidableRel A] [DecidableEq V] in
theorem pickTail {f : V → ℕ} (ok : Wide.Good A f) (x : V) (r : ℕ) (pos : 0 < r)
    (hi : f x=2*r) :
    ∃ y w, A x y ∧ A x w ∧ r ≤ f y ∧ f y < 2*r ∧ 0 < f w ∧ f w < 2*r ∧
      w ≠ y ∧ (f w < f y+1-r ∨ f y ≤ f w) ∧ (f w+1=2*r ∨ f y+1=2*r) := by
  obtain ⟨⟨y,e,l⟩,_,ex⟩ := ok x (by omega)
  obtain ⟨i,j,a,b,g,h,k,t,n⟩ := ex (by omega)
  obtain ⟨z,ez,u,v,ne⟩ : ∃ z, A x z ∧ 0 < f z ∧ f z ≤ f x-1 ∧ z ≠ y := by
    by_cases d : i=y
    · exact ⟨j,b,k,t,by rintro rfl;contradiction⟩
    exact ⟨i,a,g,h,d⟩
  by_cases d : r ≤ f z
  · exact ⟨z,y,ez,e,d,by omega,by omega,by omega,ne.symm,.inr (by omega),.inl (by omega)⟩
  exact ⟨y,z,e,ez,by omega,by omega,u,by omega,ne,.inl (by omega),.inr (by omega)⟩

#print axioms pickTail
set_option maxHeartbeats 1500000 in
omit [DecidableRel A] [DecidableEq V] in
theorem forkTrace {f : V → ℕ} (ok : Wide.Good A f) (r : Fin c) (pos : 0 < r.val)
    (reach : ∃ v, c+r.val-1 ≤ f v) :
    ∃ (p : Fin c → V) (w : V), Function.Injective (f ∘ p) ∧ (∀ i, p i ≠ w) ∧
      (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A (p r) w ∧
      (∀ i, 0 < f (p i) ∧ f (p i) ≤ i.val+r.val ∧ (r.val ≤ i.val → f (p i)=i.val+r.val)) ∧ 0 < f w ∧ f w < 2*r.val ∧
      (∀ i j : Fin c, i.val < j.val → f (p i) < f (p j)) ∧
      (f w+1=f (p r) ∨ ∃ j : Fin c, j.val+1=r.val ∧ f (p j)+1=f (p r)) := by
  classical
  obtain ⟨v,h⟩ := reach
  have valid : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f := by
    intro x a
    refine ⟨mem_univ _,by omega,fun b => ?_⟩
    obtain ⟨y,e,l⟩ := (ok x b).1
    exact ⟨y,e,by omega⟩
  obtain ⟨q,_,qr,qe⟩ := traceRank _ _ _ _ valid (f v-1) v (by omega)
  let a := 2*r.val-1
  have top : f (q a)=2*r.val := by rw [qr _ (by unfold a;omega)];unfold a;omega
  obtain ⟨y,w,b,d,g,l,fw,tw,ny,sep,imm⟩ := pickTail A ok _ _ pos top
  obtain ⟨u,uy,ur,ue⟩ := traceRank _ _ _ _ valid (f y-1) y (by omega)
  let p := fun i : Fin c => if i.val < r.val then u (f y-r.val+i.val) else q (r.val-1+i.val)
  have low (i : Fin c) (e : i.val < r.val) : f (p i)=f y-r.val+i.val+1 := by
    unfold p;rw [if_pos e,ur _ (by omega)]
  have high (i : Fin c) (e : r.val ≤ i.val) : f (p i)=r.val+i.val := by
    unfold p;rw [if_neg (by omega),qr _ (by omega)];omega
  have pr : p r=q a := by simp [p,a,show r.val-1+r.val=2*r.val-1 by omega]
  have bounds (i : Fin c) : 0 < f (p i) ∧ f (p i) ≤ i.val+r.val ∧ (r.val ≤ i.val → f (p i)=i.val+r.val) := by
    by_cases e : i.val < r.val
    · rw [low i e];exact ⟨by omega,by omega,by omega⟩
    rw [high i (by omega)];exact ⟨by omega,by omega,by omega⟩
  refine ⟨p,w,?_,?_,?_,pr.symm ▸ d,bounds,fw,tw,?_,?_⟩
  · intro i j e
    change f (p i)=f (p j) at e
    apply Fin.ext
    by_cases hi : i.val < r.val
    · rw [low i hi] at e
      by_cases hj : j.val < r.val
      · rw [low j hj] at e;omega
      rw [high j (by omega)] at e;omega
    rw [high i (by omega)] at e
    by_cases hj : j.val < r.val
    · rw [low j hj] at e;omega
    rw [high j (by omega)] at e;omega
  · intro i eq
    have e := congrArg f eq
    by_cases t : i.val < r.val
    · rw [low i t] at e
      have ii : f y-r.val+i.val=f y-1 := by omega
      unfold p at eq
      rw [if_pos t,ii,uy] at eq
      exact ny eq.symm
    rw [high i (by omega)] at e;omega
  case refine_4 =>
    intro i j lt
    by_cases b : j.val < r.val
    · rw [low i (by omega),low j b];omega
    have := (bounds i).2.1
    rw [high j (by omega)];omega
  case refine_5 =>
    rw [pr,top]
    rcases imm with o|o
    · exact .inl o
    let j : Fin c := ⟨r.val-1,by omega⟩
    right
    refine ⟨j,by unfold j;dsimp;omega,?_⟩
    rw [low j (by unfold j;dsimp;omega)]
    unfold j;dsimp;omega
  intro i j e
  by_cases t : j.val < r.val
  · unfold p
    rw [if_pos t,if_pos (by omega),← e,← Nat.add_assoc]
    exact ue _ (by omega)
  by_cases t' : i.val < r.val
  · rw [show j=r by exact Fin.ext (by omega),pr]
    unfold p
    rw [if_pos t',show f y-r.val+i.val=f y-1 by omega,uy]
    exact b
  unfold p
  rw [if_neg t,if_neg t',← e,← Nat.add_assoc]
  exact qe _ (by omega)
#print axioms forkTrace
end BurrP1.Twin.Spine.Jump
