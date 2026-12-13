import Sparse
import Order
open Finset
namespace SumnerLowDegree.Sequence
variable {W : Type} {D : Digraph W} {S : Finset W} {o : W}

structure State (D : Digraph W) (S : Finset W) (o : W) (win : ℕ → ℕ → Prop)
    (N t : ℕ) (f : W → ℕ) : Prop where
  zero : f o=0
  used : ∀ i ∈ S, f i < t ∨ f i=N
  inj : ∀ i ∈ S, ∀ j ∈ S, f i < N → f i=f j → i=j
  arc : ∀ i ∈ S, ∀ j ∈ S, D.Adj i j → f j < N → f i < f j ∧ win (f i) (f j)
  early : ∀ i ∈ S, ∀ j ∈ S, D.Adj i j → ∀ k, f i < k → k < f j → k < t →
    win (f i) k → ∃ a ∈ S, ∃ b ∈ S, D.Adj a b ∧ f b=k ∧ f a ≤ f i

set_option maxHeartbeats 1500000 in
theorem scan (root : Rooted D S o) (win : ℕ → ℕ → Prop) {N : ℕ}
    (t : ℕ) (pos : 0<t) (sm : t≤N) : ∃ f, State D S o win N t f := by
  classical
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases z : t=0
    · subst t
      refine ⟨fun i => if i=o then 0 else N,by simp,?_,?_,?_,?_⟩
      · intro i _; split <;> omega
      · intro i _ j _; split_ifs <;> grind
      · intro i a j _ e u
        have ne : j ≠ o := fun b => root.first i a (b ▸ e)
        simp [ne] at u
      · intro i _ j _ _ k h _ l; omega
    obtain ⟨f,H⟩ := ih (by omega) (by omega)
    let E := (S ×ˢ S).filter fun p => D.Adj p.1 p.2 ∧ f p.1<t ∧ f p.2=N ∧ win (f p.1) t
    by_cases ne : E.Nonempty
    · obtain ⟨⟨x,y⟩,xy,best⟩ := exists_min_image E (fun p => f p.1) ne
      obtain ⟨m,ar,lt,eq,w⟩ := mem_filter.mp xy
      obtain ⟨sx,sy⟩ := mem_product.mp m
      change D.Adj x y at ar
      change f x<t at lt
      change f y=N at eq
      let g (a : W) := if a=y then t else f a
      have gy : g y=t := by simp [g]
      have old (i : W) (h : f i<N) : g i=f i := by
        have u : i≠y := fun e => h.ne ((congrArg f e).trans eq)
        simp [g,u]
      have down (i : W) : g i ≤ f i := by unfold g; split <;> grind
      have agree (i : W) (h : g i<t) : g i=f i := by
        have u : i≠y := fun e => h.ne ((congrArg g e).trans gy)
        simp [g,u]
      refine ⟨g,(old o (by rw [H.zero];omega)).trans H.zero,?_,?_,?_,?_⟩
      · intro i hi
        have := H.used i hi
        unfold g;split <;> omega
      · intro i hi j hj a b
        have h1 := H.used i hi
        have h2 := H.used j hj
        by_cases e : i=y
        · subst i; rw [gy] at b
          unfold g at b; split at b <;> grind
        by_cases d : j=y
        · subst j; rw [gy] at b; simp [g,e] at b; omega
        simp only [g,if_neg e,if_neg d] at a b
        exact H.inj i hi j hj a b
      · intro i hi j hj a b
        by_cases e : j=y
        · subst j
          have ie := root.uniq i hi x sx y sy a ar
          rw [ie,gy,old x (by omega)]
          exact ⟨lt,w⟩
        have gj : g j=f j := by simp [g,e]
        rw [gj] at b ⊢
        obtain ⟨l,d⟩ := H.arc i hi j hj a b
        rw [old i (by omega)]
        exact ⟨l,d⟩
      intro i hi j hj a k ik kj kt b
      have gi := agree i (by omega)
      rw [gi] at ik b ⊢
      have jf := down j
      by_cases e : k<t
      · obtain ⟨u,hu,v,hv,d,r,l⟩ := H.early i hi j hj a k ik (by omega) e b
        exact ⟨u,hu,v,hv,d,(old v (by omega)).trans r,le_trans (down u) l⟩
      have et : k=t := by omega
      subst k
      have sy' := H.used j hj
      have ex : (i,j) ∈ E := mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,a,ik,by change f j=N; omega,b⟩
      exact ⟨x,sx,y,sy,ar,gy,le_trans (down x) (best (i,j) ex)⟩
    refine ⟨f,H.zero,fun i h => (H.used i h).imp_left (fun _ => by omega),H.inj,H.arc,?_⟩
    intro i hi j hj a k ik kj kt b
    by_cases e : k<t
    · exact H.early i hi j hj a k ik kj e b
    have et : k=t := by omega
    subst k
    have := H.used j hj
    exact (ne ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,a,ik,by change f j=N;omega,b⟩⟩).elim

#print axioms scan
end SumnerLowDegree.Sequence
