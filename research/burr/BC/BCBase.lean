import BCDirect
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


def Prices (u : Fin d → Wide.Base c) (l : Fin d → ℕ) :=
  ∀ z i,u z=Sum.inl i →
    l z≤((univ \ tips u).filter fun j => l j<l z).card ∧ (i.val+1<c → 1≤l z)

def Direct (r : Fin c) (u : Fin d → Wide.Base c) (s t h : ℕ) :=
  ∃ l : Fin d → ℕ, Prices u l ∧
    ∀ z i,u z=Sum.inl i → i.val+1<c → Step r i u s t h (l z) 0

variable {h : ℕ} {Q : Finset V}
theorem pure (ori : ∀ x y,A x y → ¬ A y x)
    (full : Unified.Full A m f) (bd : c+d=m+2) (hr : 4≤r.val)
    (tt : (tips u).card=t)
    (fr : Loose A f s r p w) (st : Stock A f r p w t Q)
    (space : r.val+s<c) (len : c+s≤n)
    (high : ∀ (i : Fin c) (j : Fin n),j.val=i.val+s → p i=P j)
    (prior : ∀ i, ∀ x∈Q, f x<f (p i))
    (stop : Blocked A P r u s t h) (ok : Direct r u s t h) :
    Trio.FitsHere A r u := by
  obtain ⟨l,rank,check⟩ := ok
  apply Rebook.sorted ori fr st tt l
  intro z i e
  obtain ⟨bound,pos⟩ := rank z i e
  refine ⟨?_,bound⟩
  by_cases inner : i.val+1<c
  · let idx (j : Fin c) : Fin n := ⟨j.val+s,by omega⟩
    have step (j : Fin c) : (idx j).val=j.val+s := rfl
    have inj : Function.Injective idx := by
      intro j k eq
      have := congrArg Fin.val eq
      rw [step,step] at this
      omega
    exact pay ori full bd fr st hr (prior i) (fr.cap i) (pos inner)
      (by omega : s≤s+0) idx inj (step i) (high _ _ rfl)
      (fun j ij => ⟨by rw [step,step];omega,by rw [step];omega,high _ _ rfl⟩)
      stop (check z i e inner)
  exact Rebook.top ori full bd fr st hr i (by omega) _ (.inl (by omega))
#print axioms pure

end BurrP1.Twin.Spine.Packing
