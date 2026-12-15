import AVEntry
namespace BurrP1.Twin.Spine.Prefix
open Finset SimpleGraph Wide Notch Tier Nine
open scoped Classical
variable {V : Type} [Fintype V] {c d m l n q L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {r : Fin c} {u : Fin d → Wide.Base c}
variable {f : V → ℕ} {p : Fin c → V} {w : V} {i : Fin c}
set_option maxHeartbeats 3200000

theorem avoidLarge (good : Wide.Good A f) (b : Frame A f r p w) (lex : Optimal A f r p w)
    (lo : i.val<r.val) (cut : q<f w) (many : 0<(prior p f i q).card) :
    ((out A (Rich.Low f q) (p i)).image f).card≤ i.val-1 := by
  obtain ⟨j,hj⟩ := card_pos.mp many
  obtain ⟨lt,gt⟩ := (mem_filter.mp hj).2
  let k : Fin c := ⟨i.val-1,by omega⟩
  have kv : k.val=i.val-1 := rfl
  have := b.mono j k (by omega)
  have sub : (out A (Rich.Low f q) (p i)).image f ⊆ Icc 1 (i.val-1) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨h,e⟩ := mem_filter.mp hy
    obtain ⟨po,up⟩ := (mem_filter.mp h).2
    refine mem_Icc.mpr ⟨po,?_⟩
    by_contra! big
    obtain ⟨Q,top,pos,st,step,sep⟩ := Nine.belowTip good (by omega : f y<f w)
      (by omega : k.val<f y)
    exact replaceBelow b lex k i (by omega) (by omega) Q pos st step sep
      (by rwa [top]) (by rw [top];omega)
  have := card_le_card sub
  rw [Nat.card_Icc] at this
  omega
#print axioms avoidLarge

theorem numbers {H r i W D S T R e : ℕ}
    (hr : H<r) (il : i≤L) (lh : L<H) (hw : H≤L+W) (cut : q<H)
    (d1 : D≤ i-1) (d2 : D≤H-q-2) (d3 : D≤ i-2 ∨ i<L)
    (s1 : S≤D+1+(if q<W then e else 0)) (t1 : T≤ i-1+1+e) (b1 : e≤1)
    (r1 : R≤L+(q-W)+(1-e)) (r2 : q<W → R≤L) (r3 : q<W → 0<D → R≤ i-1)
    (one : 2*L+3+2*l≤2*S+q) (two : 2*L+3+2*l≤S+T+R) (pos : 1≤l) :
    (2*l+3≤ i ∧ i+2*l+4≤r) ∨ (2*l+2≤ i ∧ 2*i+2*l+3≤r) := by
  by_cases low : q<W
  · rw [if_pos low] at s1
    specialize r2 low
    specialize r3 low
    by_cases zp : D=0
    · omega
    specialize r3 (by omega)
    omega
  rw [if_neg low] at s1
  by_cases zp : D=0
  · omega
  omega
#print axioms numbers
end BurrP1.Twin.Spine.Prefix
