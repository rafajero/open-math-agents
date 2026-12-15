import BNLoose
namespace BurrP1.Twin.Spine.Retry
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5500000

open Nine Reach Rebook
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}

omit [DecidableRel A] in
/-- Mantém o sufixo deslocado. Todo termo inferior de posto elevado
    pertence a P e não recebe cordas de índices até o pivô. -/
theorem firstBand (b : Frame A f R P w) (rv : R.val=r.val) (hr : 4≤r.val)
    (len : c+s≤n) (low : f w<r.val)
    (send : ∀ x : Fin n,x.val=r.val+s → A (P x) w) :
    ∃ p, Loose A f s r p w ∧ Rebook.Optimal A f s (2*r.val+1) r p w ∧
      (∀ (i : Fin c) (j : Fin n),r.val ≤ i.val → j.val=i.val+s → p i=P j) ∧
      (∀ i : Fin c, i.val<r.val → 2*r.val+1<f (p i) →
        (∃ x : Fin n, r.val+3≤x.val ∧ x.val<r.val+s ∧ p i=P x) ∧
        ∀ j : Fin c,i.val+2≤j.val → j.val≤r.val → ¬ A (p j) (p i)) := by
  let idx (j : Fin c) : Fin n := ⟨j.val+s,by omega⟩
  have step (j) : (idx j).val=j.val+s := rfl
  let g := P ∘ idx
  have fr : Loose A f s r g w := by
    refine ⟨b.wp,low,?_,fun _ => b.pos _,fun i j e => b.mono _ _ (by rw [step,step];omega),
      fun _ => b.sep _,fun i j e => b.path _ _ (by rw [step,step];omega),send _ (step r)⟩
    intro i
    have := b.cap (idx i)
    rw [step,rv] at this
    change f (P (idx i))≤_
    omega
  let allow (v : V) := 2*r.val+1<f v → ∃ x : Fin n,v=P x
  have aP (x) : allow (P x) := fun _ => ⟨x,rfl⟩
  obtain ⟨p,fp,fix,keep,best⟩ := refineLine allow g fr (fun j => aP (idx j)) r.val le_rfl
  have high (i : Fin c) (j : Fin n) (ri : r.val ≤ i.val) (eq : j.val=i.val+s) :
      p i=P j := by
    rw [fix _ ri,show j=idx i from Fin.ext eq]
    rfl
  refine ⟨p,fp,?_,high,?_⟩
  · intro j lt z fz cheap same
    apply best j lt z fz _ same
    intro l
    rcases lt_trichotomy l.val j.val with a|a|a
    · intro h
      have := fz.mono _ _ a
      omega
    · rw [Fin.ext a]
      exact fun h => False.elim (cheap.not_gt h)
    rw [same l a]
    exact keep _
  intro i ir large
  obtain ⟨x,xe⟩ := keep i large
  have enter : r.val+3≤x.val := by
    have := b.cap x
    rw [rv,←xe] at this
    omega
  have xr : x.val<r.val+s := by
    have lt := fp.mono _ _ ir
    rw [xe,high r (idx r) le_rfl (step r)] at lt
    rcases lt_trichotomy x.val (idx r).val with h|h|h
    · rwa [step] at h
    · rw [Fin.ext h] at lt
      exact (lt_irrefl _ lt).elim
    exact False.elim (lt.asymm (b.mono _ _ h))
  exact ⟨⟨x,enter,xr,xe⟩,forbidTrail b fp allow keep aP best x (by omega) xe⟩
#print axioms firstBand
end BurrP1.Twin.Spine.Retry
