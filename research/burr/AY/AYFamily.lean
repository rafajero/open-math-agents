import AYCovered
namespace BurrP1.Twin.Spine.Rebook
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 4500000

open Nine Reach
variable {s : ℕ}
/-- Unbounded arm, arbitrary requests, including all targets near the pivot. -/
def Range (r : Fin c) (u : Fin d → Wide.Base c) :=
  let t := (tips u).card
  let h := (r.val-1)/2-(d-t)
  h≤3 ∨
    (r.val+t+2*h≤c ∧ r.val+h+2*t+3<c ∧
      ∀ z i, u z=Sum.inl i → i.val+1<c → i.val≤r.val+3 ∨ (r.val+h≤ i.val+t+2 ∧ r.val+2*h≤ i.val+t+5))

theorem wide (r : Fin c) (u : Fin d → Wide.Base c) {h : ℕ} (tpos : 1≤t)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (room : r.val+t+h<c)
    (rg : h≤3 ∨
      (r.val+t+2*h≤c ∧ r.val+h+2*t+3<c ∧
        ∀ z i, u z=Sum.inl i → i.val+1<c → i.val≤r.val+3 ∨ (r.val+h≤ i.val+t+2 ∧ r.val+2*h≤ i.val+t+5))) :
    Test r u t h := by
  obtain ⟨x,k,e,kv⟩ := src
  let L : Fin d → ℕ := fun z => if z=x then 0 else 1
  let C : ℕ → ℕ := fun s => if h≤3 then 2*r.val+s+1 else 2*r.val+1
  refine ⟨C,?_⟩
  intro s ts sl
  have cap : 2*r.val+1≤C s := by unfold C;split <;> omega
  refine ⟨cap,L,?_⟩
  intro z i ez
  by_cases zx : z=x
  · subst z
    rw [e] at ez
    have eq := Sum.inl.inj ez
    rw [show L x=0 by simp [L]]
    exact ⟨by omega,by intros;omega,fun _ => .inl (.inl (by omega))⟩
  rw [show L z=1 by simp [L,zx]]
  refine ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,by simp [tips,e]⟩,
    by simp [L]⟩⟩,?_,?_⟩
  · intro lt
    unfold C;split <;> omega
  intro high
  by_cases pay : r.val+s≤ i.val+2*(t+1)
  · exact .inl (.inl pay)
  have large : 3<h := by
    by_contra! easy
    have eq : C s=2*r.val+s+1 := if_pos easy
    omega
  have eq : C s=2*r.val+1 := if_neg (by omega)
  obtain ⟨long,late,near⟩ := rg.resolve_left (by omega)
  have ik : i.val≤r.val+3 := (near z i ez (by omega)).resolve_right (by omega)
  have rk : r.val+3≤ i.val+s := by omega
  let M := endOf r i s t h
  let a := M+1-s
  let b := min (c-(r.val-i.val)) (i.val+t+2*h-1)
  have e1 : M≤max i.val r.val+2*t+h := by unfold M endOf;omega
  have e2 : M≤ i.val+s+t+h := by unfold M endOf;omega
  have e3 : i.val+s≤M := by unfold M endOf;omega
  have av : a+s=M+1 := by unfold a;omega
  have bv : b+(r.val-i.val)=c ∨ b+1=i.val+t+2*h := by unfold b;omega
  have bh : b≤c-(r.val-i.val) ∧ b+1≤ i.val+t+2*h := by unfold b;omega
  have b1 : r.val+s≤ i.val+2*(t+(1+(b-a))) := by omega
  have ab : a≤b := by omega
  refine .inr ⟨show M<c by omega,a,b,by omega,ab,by omega,by omega,
    show M<a+s by omega,.inl b1,?_⟩
  intro y j u l
  have := near y j u l
  omega

#print axioms wide

end BurrP1.Twin.Spine.Rebook
