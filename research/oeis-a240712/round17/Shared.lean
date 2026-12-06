import Exceptional
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

namespace A240712.Round17
open Round15

def Part (T p : ℕ) := ∃ q, p.Prime ∧ q.Prime ∧ p≤q ∧ p+q=T

theorem shared {T a b : ℕ} (ha : Part T a) (hb : Part T b)
    (h6 : ¬Nearby Nat.Prime 6 T) (h12 : ¬Nearby Nat.Prime 12 T) :
    b≠a+6 ∧ b≠a+12 := by
  obtain ⟨q,hp,hq,ho,hs⟩ := ha
  obtain ⟨v,hu,hv,hv',hs'⟩ := hb
  exact ⟨fun h => h6 ⟨a,q,b,v,hp,hq,hu,hv,ho,hv',hs,hs',h⟩,
         fun h => h12 ⟨a,q,b,v,hp,hq,hu,hv,ho,hv',hs,hs',h⟩⟩

/-- L consecutive positions of a progression of difference six. -/
theorem packing (T a L : ℕ) (h6 : ¬Nearby Nat.Prime 6 T) (h12 : ¬Nearby Nat.Prime 12 T) :
    ((Finset.range L).filter (fun i => decide ((a+6*i).Prime) &&
      decide ((T-(a+6*i)).Prime) && decide (2*(a+6*i)≤T))).card ≤ (L+2)/3 := by
  let S := (Finset.range L).filter (fun i => decide ((a+6*i).Prime) &&
      decide ((T-(a+6*i)).Prime) && decide (2*(a+6*i)≤T))
  have mem {i} (hi : i∈S) : i<L ∧ Part T (a+6*i) := by
    simp [S] at hi
    exact ⟨hi.1,T-(a+6*i),hi.2.1.1,hi.2.1.2,by omega,by omega⟩
  have separated {i j} (hi : i∈S) (hj : j∈S) : i/3=j/3 → i=j := by
    have u := shared (mem hi).2 (mem hj).2 h6 h12
    have v := shared (mem hj).2 (mem hi).2 h6 h12
    omega
  have h := Finset.card_le_card_of_injOn (s:=S) (t:=Finset.range ((L+2)/3))
    (fun i => i/3) (by intro i hi; simp; have := (mem hi).1; omega)
    (by intro i hi j hj he; exact separated hi hj he)
  simpa [S] using h

/-- x is the lower endpoint of the 6-pair in either orientation. -/
def Hit (T x j : ℕ) := x+6*j≤T ∧ Lower Nat.Prime 12 (T-x-6*j)
theorem mixed_slots (T : ℕ) : Mixed Nat.Prime T ↔
    ∃ x, Lower Nat.Prime 6 x ∧ ∃ j<4, Hit T x j := by
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    refine ⟨x,hx,?_⟩
    rcases h with h|h|h|h
    all_goals first
      | exact ⟨0,by decide,by unfold Hit; exact ⟨by omega,(show T-x-6*0=y by omega).symm ▸ hy⟩⟩
      | exact ⟨1,by decide,by unfold Hit; exact ⟨by omega,(show T-x-6*1=y by omega).symm ▸ hy⟩⟩
      | exact ⟨2,by decide,by unfold Hit; exact ⟨by omega,(show T-x-6*2=y by omega).symm ▸ hy⟩⟩
      | exact ⟨3,by decide,by unfold Hit; exact ⟨by omega,(show T-x-6*3=y by omega).symm ▸ hy⟩⟩
  · rintro ⟨x,hx,j,hj,hb,hy⟩
    exact ⟨x,_,hx,hy,by omega⟩

theorem inner_slots {T x z : ℕ} (h : T=x+z+12) :
    (Hit T x 1 ↔ Lower Nat.Prime 12 (z+6)) ∧
    (Hit T x 2 ↔ Lower Nat.Prime 12 z) := by
  unfold Hit
  rw [show T-x-6*1=z+6 by omega,show T-x-6*2=z by omega]
  simp [show x+6*1≤T by omega,show x+6*2≤T by omega]

/-- Exact reach of the separated, two-hits-at-distance-12 test of round 16
for a specified witness. No ordering of the two edge bases is assumed. -/
theorem detected {T x y j : ℕ} (ht : T=x+y+6*j) :
    (∃ z, T=x+z+12 ∧ x+6≤z ∧ ((j=1 ∧ y=z+6) ∨ (j=2 ∧ y=z))) ↔
    ((j=1 ∨ j=2) ∧ 2*x+18≤T) := by
  constructor
  · rintro ⟨z,hz,hs,h|h⟩ <;> omega
  · rintro ⟨h,hs⟩
    exact ⟨T-x-12,by omega,by omega,by omega⟩

/-- The certificate counts witnesses with multiplicity, including x=y. -/
noncomputable def witnesses (T : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range (T+1)).product (Finset.range 4)).filter
    (fun w => Lower Nat.Prime 6 w.1 ∧ Hit T w.1 w.2)

theorem positive_count (T : ℕ) : Mixed Nat.Prime T ↔ 0<(witnesses T).card := by
  classical
  rw [mixed_slots,Finset.card_pos]
  constructor
  · rintro ⟨x,hx,j,hj,hh⟩
    have hxt : x<T+1 := by have := hh.1; omega
    exact ⟨(x,j),by simp [witnesses, hx, hj, hh, hxt]⟩
  · rintro ⟨⟨x,j⟩,hm⟩
    simp [witnesses] at hm
    exact ⟨x,hm.2.1,j,hm.1.2,hm.2.2⟩

def period (H A : ℕ) := (Finset.range (A+1)).lcm (fun a => H-a)
theorem lcm_block {b A : ℕ} (h : A+1<2*index b) (t a : ℕ) (ha : a≤A) :
    ¬(2*index (b+(t+1)*period (2*index b) A)-a).Prime := by
  let H := 2*index b
  let L := period H A
  have dv : H-a ∣ L := Finset.dvd_lcm (f:=fun u => H-u) (Finset.mem_range.mpr (by omega : a<A+1))
  have dp : L ∣ H.factorial := Finset.lcm_dvd (fun u hu => Nat.dvd_factorial
    (by have := Finset.mem_range.mp hu; dsimp [H]; omega) (Nat.sub_le _ _))
  have hl : 0<L := Nat.pos_of_dvd_of_pos dp (Nat.factorial_pos _)
  have hh : a≤H := by dsimp [H]; omega
  have eqn : 2*index (b+(t+1)*L)-a = H-a + 465585120*((t+1)*L) := by dsimp [H,index] at *; omega
  intro hp
  change (2*index (b+(t+1)*L)-a).Prime at hp
  rw [eqn] at hp
  have hf := hp.eq_one_or_self_of_dvd (H-a) (Nat.dvd_add (dvd_refl _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dv _) _))
  have := Nat.mul_pos (Nat.succ_pos t) hl
  dsimp [H] at *
  omega

#print axioms shared
#print axioms detected
#print axioms positive_count
#print axioms packing
#print axioms mixed_slots
#print axioms inner_slots
#print axioms lcm_block
end A240712.Round17
