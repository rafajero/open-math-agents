import AVBand
namespace BurrP1.Twin.Spine.Prefix
open Finset SimpleGraph Wide Notch Tier Nine
open scoped Classical
variable {V : Type} [Fintype V] {c d m l n q L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {r : Fin c} {u : Fin d → Wide.Base c}
variable {f : V → ℕ} {p : Fin c → V} {w : V} {i : Fin c}
set_option maxHeartbeats 3200000

/-- A local, two-sided bound. Natural subtraction is truncated. -/
def fee (r i : ℕ) :=
  max 1 (max (min ((i-1)/2) ((r-i-2)/2)) (min (i/2) ((r-2*i-1)/2)))

theorem central {s r i : ℕ} (pos : 1≤s) (bad : s<fee r i) :
    4*s+7≤r ∧ 2*s+2≤ i ∧ i+2*s+4≤r ∧ (2*s+3≤ i ∨ 2*i+2*s+3≤r) := by
  unfold fee at bad
  omega
#print axioms central

theorem slots (ori : ∀ x y, A x y → ¬A y x)
    (good : Wide.Good A f) (full : Rich.Full A m f) (budget : c+d=m+2)
    (b : Frame A f r p w) (lex : Optimal A f r p w)
    (i : Fin c) (hi : f (p i)<r.val) :
    d ≤ (inc A univ (p i) \ insert w (univ.image p)).card + fee r.val i.val := by
  let s := fee r.val i.val
  have pos : 1≤s := le_max_left _ _
  by_contra! bad
  obtain ⟨q,qp,cut,h⟩ := obstruction pos ori budget full b bad
  obtain ⟨L,dl,il,lh,hw,mx,zero⟩ := longest good b i
  have lim : L<r.val := by omega
  have prior := priorBound b i q
  have small : (Prefix.prior p f i q).card≤ i.val-2 ∨ i.val<L := by
    rcases il.eq_or_lt with eq|lt
    · exact .inl (priorShort i qp (zero eq.symm))
    exact .inr lt
  let e : ℕ := if A w (p i) then 1 else 0
  have e1 : e≤1 := by unfold e;split <;> omega
  have aux : (if A w (p i) then (0:ℕ) else 1)=1-e := by unfold e;split <;> omega
  have ex := exitBound ori good (b.sep i) cut mx
  dsimp only at ex
  rw [aux] at ex
  have en := entries ori b lex dl lim il q
  dsimp only at en
  have h3 := avoidLarge good b lex (by omega : i.val<r.val) (q:=q)
  specialize h (L+2) (by omega)
  unfold Tight at h
  dsimp only at h
  have endgame := numbers hi il lh hw cut prior.1 prior.2 small en.1 en.2 e1 ex.1 ex.2 h3
      (l:=s) (by omega) (by omega) pos
  unfold s fee at endgame
  omega
#print axioms slots
end BurrP1.Twin.Spine.Prefix
