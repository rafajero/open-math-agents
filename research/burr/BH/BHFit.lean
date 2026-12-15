import BGJoin
/- BE, adaptação de BCFit com a conta de BD para vários destinos. -/
namespace BurrP1.Twin.Spine.Many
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

def Extra (r : Fin c) (u : Fin d → Wide.Base c) (s t h' : ℕ) :=
  let δ := c-1-(r.val+s)+2*t+2
  ∃ (h K l : ℕ) (prices : Fin d → ℕ),
    1≤l ∧ Single r u ∧ 2≤t ∧ d≤2*(t-2)+2 ∧ h+3+(d-t)=r.val/2 ∧
    3*(r.val+h+2)+4*t≤3*c+3 ∧ r.val+(h+2)+2+(t+K)≤c ∧
    r.val+s+1<c ∧ 2*t+2+K<s ∧
    Packing.Order r r u s t h' l δ prices ∧ s+(d-t-l-1)<Packing.count r r s t l+δ+K

def Range (r : Fin c) (u : Fin d → Wide.Base c) :=
  let t := (tips u).card
  let h' := r.val/2-(d-t)-1
  r.val+(t+h')<c ∧ ∀ s,t≤s → s≤t+h' → Packing.Direct r u s t h' ∨ Packing.PlusLast r u s t h' ∨ Extra r u s t h'

set_option maxHeartbeats 10500000 in
theorem occupied (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (up : DualRank.Upper r u) (rg : Range r u) : Trio.FitsHere A r u := by
  by_cases old : Side.Range r u
  · exact Side.fit ori chi hr old
  unfold Side.Range at old
  have few := Side.tipCount src
  have big : 4≤r.val := by omega
  let t := (tips u).card
  let h' := r.val/2-(d-t)-1
  by_contra no
  obtain ⟨f,w,P,R,g,p,s,Q,full,b,rv,_,bad,total,same,fr,st,ts,sl,high,prior,j,je,pr⟩ :=
    BridgeRank.plusPath ori chi up big src rfl few (L:=t+h') rfl rg.1 no
  have bd : c+d=c+d-2+2 := by omega
  have stop : Packing.Blocked A P r u s t h' := by
    intro i W x xe win supply
    exact BridgeRank.restore ori full bd b (by omega) big rv fr.wh same src rfl up no j je pr bad total win x xe supply
  have space : r.val+s<c := by have := rg.1;unfold t at *;omega
  rcases rg.2 s ts sl with direct|last|extra
  · exact no <| Packing.pure ori full bd big rfl fr st space (by omega) high prior stop direct
  · exact no <| Packing.lastPlus ori full bd b rfl rv big rfl fr st high prior stop last
  let δ := c-1-(r.val+s)+2*t+2
  obtain ⟨h,K,cost,prices,pos,one,lo,budget,he,width,gain,sm,highs,order,fee⟩ := extra
  let n := c+(c-r.val-1)+2*t+2
  let x : Fin n := ⟨r.val+s,by unfold n;omega⟩
  let l : Fin n := ⟨r.val+s+1,by unfold n;omega⟩
  have xe : x.val=r.val+s := rfl
  have xl : x.val+1=l.val := rfl
  have send : A (g j) w := by rw [←same x j (by omega),←high r x xe];exact fr.br
  have ban := Late.avoid ori full bd b (by omega) big rv fr.wh same src rfl up one no j send pr bad total
    lo budget h he width K gain je (by omega) x (by omega)
  have all := Packing.chordsPlus ori full bd b rfl rv big rfl fr st high prior stop order no
    le_rfl pos sm (by omega) x xe
  have cap := Packing.lateGap P x l xl (b.path _ _ xl) (by omega : x.val+1<c)
    (by unfold δ;omega : x.val+1+δ+K<c+s) (fun y a e => ban y a e (by omega)) all
  exact (not_lt_of_ge cap) fee
#print axioms occupied

def Scope (r : Fin c) (u : Fin d → Wide.Base c) :=
  Late.Scope r u ∨ ((∃ z i,u z=Sum.inl i ∧ i.val+1=c) ∧ DualRank.Upper r u ∧ Range r u)

theorem combined (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (rg : Scope r u) : Trio.FitsHere A r u := by
  rcases rg with h|⟨src,up,h⟩
  · exact Late.combined ori chi hr h
  exact occupied ori chi hr src up h
#print axioms combined

end BurrP1.Twin.Spine.Many
