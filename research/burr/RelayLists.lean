import RelaySlots
namespace BurrP1.Twin.Spine.Relay
open Finset SimpleGraph Wide
open scoped Classical
variable {V : Type} [Fintype V] {c d m s : ℕ}

set_option maxHeartbeats 2700000 in
theorem lists (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (act : Active A (c+1+d)) (r : Fin c) (pos : 0<r.val) (more : r.val+1<c)
    (budget : c+d=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (reach : ∃ v, 2*m+2 ≤ f v) :
    ∃ (P : Fin c → V) (y : V), Function.Injective P ∧ (∀ j, P j ≠ y) ∧
      (∀ j k, j.val+1=k.val → A (P k) (P j)) ∧ A (P r) y ∧
      ∀ j, j.val ≤ r.val → 2*d ≤
        2*(inc A univ (P j) \ insert y (univ.image P)).card+weight r j := by
  let a := c-(r.val+1)
  have len : c=r.val+1+a := by unfold a;omega
  have arm : 0<a := by omega
  let n := r.val+1+(2*a+2*d)
  rw [show 2*m+2=n+r.val-1 by unfold n;omega] at reach
  obtain ⟨p,w,q,injp,sep,path,br,ceil,positive,mono,pi,back,start,chain,free,injq⟩ :=
    track A r pos len (n:=n) (d:=d) rfl f ok reach
  have cnt := Arm.interior A ori r r pos arm f ok p ceil positive mono path pi back
  obtain ⟨P,y,gi,ne,e,branch,agree,all⟩ :=
    move A ori act r len arm p q w injp sep br path start chain free injq (by omega)
  refine ⟨P,y,gi,ne,e,branch,?_⟩
  intro j jl
  unfold weight
  by_cases piv : j=r
  · rw [if_pos piv,piv];omega
  rw [if_neg piv]
  have one (sm : j.val ≤ 1) := low A ori f ok.safe budget P y j e
    (by rw [agree j jl];exact positive _) (a:=r.val) (by rw [agree j jl];exact ceil _) sm
  by_cases z : j.val=0
  · rw [if_pos z]
    simpa only [if_pos z] using one (by omega)
  rw [if_neg z]
  have eq : Arm.prefixSet j P=Arm.prefixSet j p := by
    exact image_congr fun i hi => agree _ (le_trans (mem_filter.mp hi).2 jl)
  have b := Arm.interior A ori r j (by omega) arm f ok p ceil positive mono path pi back
  have fine := Arm.outside A ori r j len (by omega) arm budget P y branch
    (by rw [eq,agree j jl];exact b)
  rw [if_neg piv] at fine
  by_cases sm : j.val=1
  · have h := one (by omega)
    rw [if_neg z] at h
    rw [if_pos sm];omega
  have h := onPrefix A ori r j len jl (by omega) budget f ok p ceil positive mono path pi P y agree
  rw [if_neg sm];omega
#print axioms lists
end BurrP1.Twin.Spine.Relay
