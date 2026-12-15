import AZLast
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

variable {h : ℕ}
omit [Fintype V] [DecidableRel A] in
theorem beginCost (S : Finset (Fin c)) (many : c≤S.card+h) (pos : 1≤t)
    (rg : Window r u t h L) (sl : s≤t+h)
    (z : Fin d) (i : Fin c) (req : u z=Sum.inl i)
    (space : r.val≤ i.val ∨ r.val+3≤ i.val+s)
    (size : h≤L+3)
    (after : endOf r i s t h<c →
      ∃ T : Finset (Fin c), T.card=t ∧ ∀ j∈T, j∈S ∧ i.val+s<j.val ∧ j.val≤endOf r i s t h)
    (none : ∀ x : Fin n, ¬Restart A P S r t h L x) :
    Paid A P r i s t := by
  refine pay many pos rg (by omega) z i req (by omega) ?_ (by omega) (fun x _ => none x)
  intro lim
  have := rg.1
  obtain ⟨T,tc,ts⟩ := after (by unfold endOf;omega)
  let U := S.filter fun j => j.val≤ i.val+s
  have sub : U ∪ T ⊆ S := union_subset (filter_subset _ _) fun _ a => (ts _ a).1
  have dis : Disjoint U T := disjoint_left.mpr fun j u v =>
    (ts j v).2.1.not_ge (mem_filter.mp u).2
  have b := card_le_card sub
  rw [card_union_of_disjoint dis,tc] at b
  exact b

variable {Q : Finset V}
theorem useBand (ori : ∀ x y,A x y → ¬ A y x) (full : Unified.Full A m f)
    (bd : c+d=m+2) (hr : 4≤r.val)
    (fr : Loose A f s r p w) (st : Stock A f r p w t Q)
    (len : c+s≤n)
    (high : ∀ (i : Fin c) (j : Fin n), (r.val≤ i.val ∨ 2*r.val+1<f (p i)) → j.val=i.val+s → p i=P j)
    (i : Fin c) (big : r.val≤ i.val ∨ 2*r.val+1<f (p i)) (prior : ∀ x∈Q, f x<f (p i))
    (paid : Paid A P r i s t) :
    d ≤ (inc A univ (p i) \ (insert w (univ.image p) ∪ Q)).card + t + 1 := by
  obtain ⟨l,e,il,le,ec,miss,cost⟩ := paid
  apply band ori full bd fr st hr i 1 (by omega) prior l e il le ec _ (.inl cost)
  intro j lo hi
  have big' : r.val≤j.val ∨ 2*r.val+1<f (p j) := by have := fr.mono i j (by omega);omega
  let x : Fin n := ⟨i.val+s,by omega⟩
  let y : Fin n := ⟨j.val+s,by omega⟩
  rw [high i x big rfl, high j y big' rfl]
  exact miss x y rfl (by dsimp [y];omega) (by dsimp [y];omega)

#print axioms beginCost
#print axioms useBand

end BurrP1.Twin.Spine.Retry
