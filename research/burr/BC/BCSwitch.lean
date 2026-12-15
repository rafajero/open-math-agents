import BCBase
namespace BurrP1.Twin.Spine.Packing
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook Cross
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}


variable {Q : Finset V} {h l δ v : ℕ}

omit [Fintype V] [DecidableRel A] in
/-- Replace one edge after the last requested site by a chord. The
old stock remains strictly below the modified path at every site. -/
theorem shift (b : Frame A f R P w) (rv : R.val=r.val)
    (fr : Loose A f s r p w) (st : Stock A f r p w t Q)
    (high : ∀ (i : Fin c) (j : Fin n),j.val=i.val+s → p i=P j)
    (prior : ∀ i, ∀ x∈Q, f x<f (p i))
    (ri : r.val≤ i.val) (size : c+(s+v)≤n)
    (x y : Fin n) (xe : x.val=i.val+s) (ye : y.val=x.val+1+v)
    (arc : A (P y) (P x)) :
    ∃ idx : Fin c → Fin n, Function.Injective idx ∧
      (∀ j, (idx j).val=j.val+s+(if i.val<j.val then v else 0)) ∧
      Loose A f (s+v) r (P ∘ idx) w ∧ Stock A f r (P ∘ idx) w t Q ∧
      (∀ j, ∀ z∈Q, f z<f (P (idx j))) := by
  let idx (j : Fin c) : Fin n :=
    ⟨j.val+s+(if i.val<j.val then v else 0),by split <;> omega⟩
  have step (j) : (idx j).val=j.val+s+(if i.val<j.val then v else 0) := rfl
  have mono (j k : Fin c) (jk : j.val<k.val) : (idx j).val<(idx k).val := by
    rw [step,step]
    split_ifs <;> omega
  have inj : Function.Injective idx := by
    intro j k z
    have := congrArg Fin.val z
    rw [step,step] at this
    split_ifs at this <;> omega
  have old : p r=P (idx r) := high r _ (by rw [step];split <;> omega)
  have before (j) (z) (hz : z∈Q) : f z<f (P (idx j)) := by
    let k : Fin n := ⟨j.val+s,by omega⟩
    have kv : k.val=j.val+s := rfl
    have prev := prior j z hz
    rw [high j k kv] at prev
    have le : k.val≤(idx j).val := by rw [step];omega
    rcases le.eq_or_lt with eq|lt
    · rwa [Fin.ext eq] at prev
    exact prev.trans (b.mono _ _ lt)
  refine ⟨idx,inj,step,⟨fr.wp,fr.wh,?_,fun j => b.pos _,fun j k jk => b.mono _ _ (mono _ _ jk),
    fun j => b.sep _,?_,by simp only [Function.comp_apply,←old];exact fr.br⟩,
    ⟨st.size,st.send,st.pos,before r,fun z hz j => (before j z hz).ne,st.inj⟩,before⟩
  · intro j
    have := b.cap (idx j)
    rw [rv,step] at this
    dsimp only [Function.comp_apply]
    split at this <;> omega
  intro j k jk
  by_cases eq : j=i
  · subst j
    have ex : idx i=x := Fin.ext (by rw [step];split <;> omega)
    have ey : idx k=y := Fin.ext (by rw [step];split <;> omega)
    simp only [Function.comp_apply,ex,ey]
    exact arc
  apply b.path
  rw [step,step];split_ifs <;> omega
#print axioms shift

end BurrP1.Twin.Spine.Packing
