import BNRetry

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

variable {h : ℕ} {S : Finset (Fin c)} {g : Fin c → V}

omit [Fintype V] [DecidableRel A] in
/-- A segunda faixa começa depois do pivô deslocado e do t-ésimo
    emissor após x. Seu comprimento é o teto de (x−r)/2. -/
theorem lowerGap (many : c≤S.card+h) (pos : 1≤t)
    (room : r.val+1+2*h+2*t ≤ c)
    (sl : s≤t+h) (j : Fin c) (je : j.val=r.val+s)
    (pr : (S.filter fun l => l.val<j.val).card=r.val+t)
    (none : ∀ x, ¬GapRestart A P S r t h x)
    (x : Fin n) (rx : r.val+3≤x.val) (early : x.val<r.val+s) :
    ∃ l e : ℕ, r.val<l ∧ l≤e ∧ e≤c ∧ x.val≤r.val+2*(e-l) ∧
      ∀ z : Fin n, l+s≤z.val → z.val<e+s → ¬A (P z) (P x) := by
  let L := (x.val-r.val+1)/2
  have upper : 2*L+r.val≤x.val+1 := by dsimp [L];omega
  have lower : x.val≤r.val+2*L := by dsimp [L];omega
  have cnt : upto S x.val≤r.val+t := by
    rw [←pr]
    apply card_le_card
    intro v hv
    obtain ⟨hv,l⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv,by omega⟩
  have trivialBound : upto S x.val≤x.val+1 := by
    have := Ascent.width (S.filter fun v => v.val≤x.val) 0 (x.val+1)
      (fun v hv => ⟨by omega,by have := (mem_filter.mp hv).2;omega⟩)
    unfold upto
    omega
  have enough : upto S x.val+t ≤ S.card := by omega
  obtain ⟨M,km,mc,ub,stk,tail⟩ := stopExact S many x.val pos enough
  let B := max M j.val
  let l := B+1-s
  have lv : l+s=B+1 := by dsimp [l,B];omega
  have mb : M≤B := le_max_left _ _
  have jb : j.val≤B := le_max_right _ _
  have bc : B<c := by dsimp [B];omega
  refine ⟨l,l+L,by omega,by omega,by omega,by omega,?_⟩
  intro z first last arc
  apply none x
  refine ⟨by omega,by omega,z,by omega,?_,arc,?_,?_⟩
  · dsimp [B] at lv
    omega
  · obtain ⟨T,tc,hm⟩ := stk
    refine ⟨T,tc,?_⟩
    intro a ha
    obtain ⟨u,v,w⟩ := hm a ha
    exact ⟨u,v,by omega⟩
  intro i hi
  let k := i.val+(z.val-x.val-1)
  have zk : z.val≤k := by dsimp [k];omega
  have d1 := tail k (by omega)
  have d2 := pastCut S pr k (by omega)
  have eq : k+x.val+1=i.val+z.val := by dsimp [k];omega
  change upto S k ≤ i.val+1+t+t/2
  dsimp [B] at lv
  omega

#print axioms lowerGap

/-- Os pedidos superiores recebem o certificado Paid da primeira janela.
    Para os inferiores altos, lowerGap fornece a segunda faixa proibida. -/
theorem newBands (ori : ∀ x y,A x y → ¬ A y x) (good : Wide.Good A f) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (len : n=c+(c-r.val-1))
    (hr : 4≤r.val) (rv : R.val=r.val) (low : f w<r.val)
    (same : ∀ (i : Fin n) (j : Fin c), i.val=j.val → P i=g j)
    (lex : Prefix.Optimal A f r g w)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) (tt : (tips u).card=t)
    (send : ∀ j∈S, A (g j) w) (many : c≤S.card+h) (pos : 1≤t)
    (room : r.val+1+2*h+2*t ≤ c) (no : ¬Trio.FitsHere A r u)
    (ts : t≤s) (sl : s≤t+h) (j : Fin c) (je : j.val=r.val+s)
    (js : j∈S) (pr : (S.filter fun l => l.val<j.val).card=r.val+t) :
    (∀ i : Fin c,r.val ≤ i.val → Paid A P r i s t) ∧
    (∀ x : Fin n,r.val+3≤x.val → x.val<r.val+s →
      ∃ l e : ℕ, r.val<l ∧ l≤e ∧ e≤c ∧ x.val≤r.val+2*(e-l) ∧
        ∀ z : Fin n, l+s≤z.val → z.val<e+s → ¬A (P z) (P x)) := by
  -- A contagem anterior e o limite de s já bastam para ambas as faixas.
  have _pivot := And.intro ts js
  have none := lastGap ori good full bd b len hr rv low same lex src tt send many pos room no
  refine ⟨?_,lowerGap many pos room sl j je pr none⟩
  intro i hi
  have first := pastCut S pr (i.val+s) (by omega)
  apply payGap many pos room (by omega) i hi (by omega)
  exact fun x _ => none x

#print axioms newBands

end BurrP1.Twin.Spine.Retry
