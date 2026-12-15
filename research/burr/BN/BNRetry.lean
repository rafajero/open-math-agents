import BNGap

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

/-- Reinício que controla as lacunas já passadas. A margem t/2 permite
    também os saltos vindos de baixo do pivô da janela inicial. -/
def GapRestart (A : V → V → Prop) (P : Fin n → V) (S : Finset (Fin c))
    (r : Fin c) (t h : ℕ) (x : Fin n) :=
  r.val≤x.val ∧ x.val+1<c ∧ ∃ y : Fin n,
    x.val<y.val ∧ y.val≤x.val+1+t+h+t/2 ∧ A (P y) (P x) ∧
    (∃ T : Finset (Fin c), T.card=t ∧ ∀ j∈T, j∈S ∧ x.val<j.val ∧ j.val<y.val) ∧
    ∀ i : Fin c, x.val< i.val → upto S (i.val+(y.val-x.val-1)) ≤ i.val+1+t+t/2

omit [Fintype V] [DecidableRel A] in
/-- A conta direta ou uma faixa de largura variável paga o pedido.
    A largura é arredondada para cima só depois de conhecer o alvo. -/
theorem payGap (many : c≤S.card+h) (pos : 1≤t)
    (room : r.val+1+2*h+2*t ≤ c)
    (sl : s≤t+h+t/2) (i : Fin c) (hi : r.val≤ i.val)
    (prefixCount : upto S (i.val+s) ≤ i.val+1+t+t/2)
    (none : ∀ x : Fin n, x.val=i.val+s → ¬GapRestart A P S r t h x) :
    Paid A P r i s t := by
  by_cases easy : r.val+s ≤ i.val+2*(t+1)
  · exact ⟨c,c,i.isLt,le_rfl,le_rfl,by intros;omega,by omega⟩
  let L := (r.val+s-i.val-2*t-1)/2
  have upper : 2*L+1+2*t+i.val≤r.val+s := by dsimp [L];omega
  have lower : r.val+s≤ i.val+2*(t+1+L) := by dsimp [L];omega
  have enough : upto S (i.val+s)+t ≤ S.card := by omega
  obtain ⟨M,km,mc,ub,stk,tail⟩ := stopExact S many (i.val+s) pos enough
  let l := M+1-s
  have lv : l+s=M+1 := by dsimp [l];omega
  refine ⟨l,l+L,by omega,by omega,by omega,?_,by omega⟩
  intro x y ex early late arc
  apply none x ex
  refine ⟨by omega,by omega,y,by omega,by omega,arc,?_,?_⟩
  · obtain ⟨T,tc,hm⟩ := stk
    refine ⟨T,tc,?_⟩
    intro a ha
    have := hm a ha
    exact ⟨this.1,by omega,by omega⟩
  intro j jl
  have := tail (j.val+(y.val-x.val-1)) (by omega)
  omega

#print axioms payGap

/-- Escolha a maior chegada de um reinício. A ausência de chegada maior
    permite pagar todas as posições posteriores pelo mesmo lema. -/
theorem lastGap (ori : ∀ x y,A x y → ¬ A y x) (good : Wide.Good A f) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (len : n=c+(c-r.val-1))
    (hr : 4≤r.val) (rv : R.val=r.val) (low : f w<r.val)
    (same : ∀ (i : Fin n) (j : Fin c), i.val=j.val → P i=g j)
    (lex : Prefix.Optimal A f r g w)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) (tt : (tips u).card=t)
    (send : ∀ j∈S, A (g j) w) (many : c≤S.card+h) (pos : 1≤t)
    (room : r.val+1+2*h+2*t ≤ c)
    (no : ¬Trio.FitsHere A r u) : ∀ x, ¬ GapRestart A P S r t h x := by
  intro v hv
  let U := univ.filter (GapRestart A P S r t h)
  obtain ⟨x,hx,mx⟩ := U.exists_max_image Fin.val ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  obtain ⟨rk,sm,y,xy,cap,arc,⟨T,tc,whereT⟩,prior⟩ := (mem_filter.mp hx).2
  apply no
  apply finish ori good full bd b len hr rv low same lex src tt x y rk sm xy (by omega) arc T tc
  · intro j hj; have := whereT j hj; exact ⟨send _ this.1,this.2⟩
  intro z i _ _ hi
  apply payGap many pos room (by omega) i (by omega) (prior i hi)
  intro x' eq hyp
  have big := mx x' (mem_filter.mpr ⟨mem_univ _,hyp⟩)
  omega

#print axioms lastGap

end BurrP1.Twin.Spine.Retry
