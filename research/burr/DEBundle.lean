import DDBundle
/- Burr P5, DE. Paying for simultaneous incoming arcs.
   Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo.Late.Focus
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬A y x) {c t k n m d s r b l h p : ℕ}

variable {a : Fin t → Fin c} {u : Fin 0 → Fin c} {w : Fin t → Fin t}
  {H X P F K M N : Finset V} {q : Fin c → V}

variable {v : V} {J : Finset (Fin t)} {p₀ l₀ : Fin t → V} {G I D S : Finset V} {e : ℕ}
variable {Y U W : Finset V}

variable {f₀ i j : ℕ}
variable {g z : ℕ}
variable {T : Finset V}

include ori in
theorem Level.incomingReserve (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (hm : 5≤X.card)
    (slack : d+3*r+2*NeedRow r≤3*X.card) (pos : 0<r) (wide : X.card<4*(r+1))
    (px : P ⊆ X) (wp : W ⊆ OpenZone A a w H X X r) (paid : Paint A T n)
    (screen : ∀ x∈X, ∀ l, l≤r → Band A a w H X P {x} r l ⊆ T ∪ W)
    (cost : 3^p*W.card < 2^p*2^(p+1-(r+(t-X.card))))
    (budget : d*P.card+4*(d+1)*(d+1)+n+p+2≤2*t+X.card) :
    Placed A a u w := by
  by_contra no
  let R : V → V → Prop := fun x y => A y x
  let : DecidableRel R := fun x y => inferInstanceAs (Decidable (A y x))
  obtain ⟨S,sw,paint,all⟩ := fundedSet R (fun x y e => ori y x e) W cost
  have bank : Paint A S p := by
    obtain ⟨f,hf,proper⟩ := paint
    exact ⟨f,hf,fun x hx y hy e => (proper y hy x hx e).symm⟩
  have fee := reuseColors A ori _ _ st.paid st.back _ px (e:=d)
    (fun _ hx => Level.localCaps A st thin _ (px hx))
  have heavy := Level.expensiveColumns A ori st thin wide
  have keep := paintUnion A _ _ (paintUnion A _ _ (paintUnion A _ _ fee heavy) paid) bank
  have mt := st.mt
  have bill := st.bill
  have bound : c+(s+d*P.card+4*(d+1)*(d+1)+n+p)≤2*(c+2*t)-2 := by omega
  obtain ⟨q,path,off⟩ := freshPath A ori _ keep st.hc
    (le_trans (by exact_mod_cast bound) st.chi)
  have outside (y) (hy : y∈univ.image q) := Finset.disjoint_left.mp off hy
  have clear (y) (hy : y∈univ.image q) : y∈Sends A H P ∧
      X.card-r ≤ (Incoming A X y).card ∧ y∉T ∧ y∉S := by
    have out := outside y hy
    simp only [mem_union,mem_sdiff,mem_univ,true_and,mem_filter,not_or,not_and,
      not_not,not_lt] at out
    obtain ⟨⟨⟨hit,ok⟩,nt⟩,ns⟩ := out
    exact ⟨hit,ok (mem_filter.mp hit).1,nt,ns⟩
  have inside : univ.image q ⊆ Sends A H P := fun _ h => (clear _ h).1
  obtain ⟨x,hx,C,cq,miss,hot,lo,up⟩ := Level.pathLayer A ori st thin cash hm (by omega)
    no (fun _ h => (clear _ h).2.1) path inside
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<C.card by omega)
  obtain ⟨_,_,vt,vs⟩ := clear _ (cq hv)
  have vw := (mem_union.mp (screen x hx (C.card-(X.card-r)) (by omega) (miss hv))).resolve_left vt
  have sep : Disjoint (univ.image q) S := Finset.disjoint_left.mpr
    (fun _ yq => (clear _ yq).2.2.2)
  have low := Level.commonIn A ori st thin slack pos Subset.rfl (sw.trans wp) sep (hot hv)
  exact low.not_ge (all v vw vs)

theorem reservePower (z : ℕ) (hz : 250 ≤ z) :
    9^(5*z+4)*(254*(5*z+4)) < 2^(16*z) := by
  induction z, hz using Nat.le_induction with
  | base =>
    rw [show 5*250+4=25*50+4 by decide, show 16*250=80*50 by decide, pow_add, pow_mul, pow_mul]
    decide +kernel
  | succ z hz ih =>
    rw [show 5*(z+1)+4=5*z+4+5 by omega,show 16*(z+1)=16*z+16 by omega,
      pow_add 9 (5*z+4) 5,pow_add 2 (16*z) 16,mul_assoc]
    have cmp : 9^5*(254*(5*z+4+5)) ≤ 254*(5*z+4)*2^16 := by norm_num;omega
    refine (Nat.mul_le_mul_left _ cmp).trans_lt ?_
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2^16)

theorem reserveCost (ht : 1250≤t) (scale : 2*t≤7*m+1) (mt : m≤t) (ws : n≤127*(2*t)) :
    3^(2*t)*n < 2^(2*t)*2^(2*t+1-(m/4+(t-m))) := by
  rw [pow_mul,← pow_add]
  have h : 9^t ≤ 9^(5*(t/5)+4) := Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.mul_le_mul h (by omega : n≤254*(5*(t/5)+4))).trans_lt
    ((reservePower (t/5) (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

include ori in
theorem ninePlaced (hc : 1<c) (ht : 9600≤t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (thin : LocalCap A 8) : Placed A a u w := by
  by_contra no
  obtain ⟨H,X,s,st,sz,cost⟩ := capLevel A ori hc (by omega) (f₀:=4)
    (by decide) (by decide) (by omega) inj onto chi thin no
  have bill := st.bill
  have mt := st.mt
  have scale : 2*t≤7*X.card+1 := by omega
  let r := X.card/4
  have slack : 8+3*r+2*NeedRow r≤3*X.card := by unfold NeedRow r;omega
  have pos : 0<r := by unfold r;omega
  obtain ⟨P,px,b,T,W,dye,wp,ws,cut⟩ := Level.manyGroups A ori st thin slack pos
    (g:=127) (h:=7) (k:=(X.card+126)/127) (by decide) (by omega)
  exact no (Level.incomingReserve A ori st thin (by unfold r;omega) (by omega) slack pos
    (by unfold r;omega) px wp dye cut (reserveCost (by omega) scale mt ws) (by omega))

theorem nineHost (D : Digraph V) (T : Digraph (Fin k)) (ht : 9600≤t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (small : ∀ x, Cheap D (Remote D x) 9) : ContainsSubdigraph D T := by
  apply liftCap D T (d:=8) (by omega : 1<t) _ shape chi small
  intro R inst asym a' u' w' hc inj onto col cap
  rw [show c+t+0+t=c+2*t by omega] at col
  exact ninePlaced R asym hc ht inj onto col cap
