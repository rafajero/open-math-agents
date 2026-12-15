import BCSwitch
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


variable {Q : Finset V} {h l δ v : ℕ} {prices : Fin d → ℕ}

/-- The last internal site gets at least l. Earlier sites pay with
the allowed increase δ in the final displacement. -/
def Order (r i : Fin c) (u : Fin d → Wide.Base c) (s t h l δ : ℕ) (prices : Fin d → ℕ) :=
  Prices u prices ∧ ∀ z j,u z=Sum.inl j → j.val+1<c →
    (j=i ∧ l≤prices z) ∨ (j.val< i.val ∧ Step r j u s t h (prices z) δ)

theorem shortageAt (ori : ∀ x y,A x y → ¬ A y x)
    (full : Unified.Full A m f) (bd : c+d=m+2)
    (hr : 4≤r.val) (tt : (tips u).card=t)
    (fr : Loose A f s r p w)
    (high : ∀ (i : Fin c) (j : Fin n),j.val=i.val+s → p i=P j)
    (idx : Fin c → Fin n) (inj : Function.Injective idx)
    (step : ∀ j, (idx j).val=j.val+s+(if i.val<j.val then v else 0))
    (new : Loose A f (s+v) r (P ∘ idx) w) (st : Stock A f r (P ∘ idx) w t Q)
    (prior : ∀ j, ∀ z∈Q, f z<f (P (idx j)))
    (stop : Blocked A P r u s t h) (order : Order r i u s t h l δ prices)
    (vd : v≤δ) (space : r.val+s+v<c+2*t)
    (no : ¬Trio.FitsHere A r u) :
    (inc A univ (P (idx i)) \ (insert w (univ.image (P ∘ idx)) ∪ Q)).card + t + l < d := by
  by_contra! paid
  apply no
  apply Rebook.sorted ori new st tt prices
  intro z j e
  obtain ⟨bound,pos⟩ := order.1 z j e
  refine ⟨?_,bound⟩
  by_cases inner : j.val+1<c
  · rcases order.2 z j e inner with ⟨eq,price⟩|⟨lt,ok⟩
    · subst j
      exact paid.trans (Nat.add_le_add_left price _)
    have eq : (idx j).val=j.val+s := by rw [step,if_neg (by omega)];omega
    have cap : f ((P ∘ idx) j)≤r.val-1+j.val+s := by
      simp only [Function.comp_apply,←high _ _ eq];exact fr.cap j
    apply pay ori full bd new st hr (prior j) cap (pos inner) (by omega : s+v≤s+δ)
      idx inj eq rfl _ stop ok
    intro a ja
    rw [eq,step]
    split_ifs <;> exact ⟨by omega,by omega,rfl⟩
  exact Rebook.top ori full bd new st hr j (by omega) _ (.inl (by omega))
#print axioms shortageAt

end BurrP1.Twin.Spine.Packing
