import Exceptional
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic

namespace A240712.Round16
open Round15

/-- For any Goldbach partition of a target with neither homogeneous repair,
a prime neighbor of a given distance at p forbids that same distance at q. -/
theorem opposite_types {n p q : ℕ} (hs : p+q=2*n) (he : E6 n)
    (hc : ¬ Covered Nat.Prime 12 (2*n))
    (d6 : ¬ NearDiagonal Nat.Prime 6 (2*n)) (d12 : ¬ NearDiagonal Nat.Prime 12 (2*n)) :
    (Endpoint Nat.Prime 6 p → ¬Endpoint Nat.Prime 6 q) ∧
    (Endpoint Nat.Prime 12 p → ¬Endpoint Nat.Prime 12 q) := by
  constructor
  · intro hp hq
    exact ((exact_cover _ Nat.not_prime_zero 6 _).mp ⟨p,q,hp,hq,hs⟩).elim he.2 d6
  · intro hp hq
    exact ((exact_cover _ Nat.not_prime_zero 12 _).mp ⟨p,q,hp,hq,hs⟩).elim hc d12

/-- A six-center misses t when no eligible ordered nearby center covers it.
In the separated range, any two hits among the four complements, except
the two extremes, force a mixed repair if the gap-six centers miss. -/
theorem four_slots {n x z i j : ℕ} (he : E6 n) (hx : Lower Nat.Prime 6 x)
    (base : 2*n=x+z+12) (sep : x+6≤z) (hi : i<j) (hj : j≤3)
    (hext : j-i≤2) (pi : (z+6*i).Prime) (pj : (z+6*j).Prime) :
    Mixed Nat.Prime (2*n) := by
  by_cases adj : j=i+1
  · let a := z+6*i
    have ha : Lower Nat.Prime 6 a := ⟨pi,by simpa [a,adj,Nat.mul_add,Nat.add_assoc] using pj⟩
    have hn := (nearby_iff Nat.Prime 6 (x+a+6)).mpr ⟨x,a,hx,ha,by dsimp [a]; omega,rfl⟩
    exact False.elim (he.2 ⟨_,hn,by dsimp [a]; omega⟩)
  · have hgap : j=i+2 := by omega
    have p12 : (z+6*i+12).Prime := by simpa [hgap,Nat.mul_add,Nat.add_assoc] using pj
    exact ⟨x,z+6*i,hx,⟨pi,p12⟩,by omega⟩

/-- On the exact 541 progression, every bounded smaller summand can be disabled
simultaneously, past any requested parameter, along one arithmetic progression. -/
theorem blocked_catalogue (A K : ℕ) :
    ∃ start step : ℕ, K<start ∧ 0<step ∧ ∀ t a, a≤A →
      ¬(2*index (start+t*step)-a).Prime := by
  let b := K+A+1
  let H := 2*index b
  let step := H.factorial
  have hb : A+1<H := by dsimp [H,index,b]; omega
  have hstep : 0<step := Nat.factorial_pos H
  refine ⟨b+step,step,by dsimp [b]; omega,hstep,?_⟩
  intro t a ha hp
  let v := H-a
  have hv : 1<v := by dsimp [v]; omega
  have dv : v ∣ step := Nat.dvd_factorial (by omega) (Nat.sub_le _ _)
  have ds : v ∣ 465585120*((t+1)*step) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dv _) _
  have ident : 2*index (b+step+t*step)-a = v+465585120*((t+1)*step) := by
    dsimp [v,H,index]; rw [Nat.add_mul]; simp only [Nat.one_mul]; omega
  rw [ident] at hp
  have hh := hp.eq_one_or_self_of_dvd v (Nat.dvd_add (dvd_refl _) ds)
  have pos : 0<(t+1)*step := Nat.mul_pos (by omega) hstep
  omega

/-- Numerator form of the second-moment lower bound on the number of hits. -/
theorem support_moment (D : Finset ℕ) (w : ℕ → ℕ) :
    (∑ i ∈ D, w i)^2 ≤ (D.filter (fun i => 0<w i)).card * ∑ i ∈ D, (w i)^2 := by
  let S := D.filter (fun i => 0<w i)
  have drop (f : ℕ → ℕ) (hf : f 0=0) :
      (∑ i ∈ S, f (w i)) = ∑ i ∈ D, f (w i) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hnot
    have hz : w i=0 := by
      by_contra hn
      exact hnot (Finset.mem_filter.mpr ⟨hi,by omega⟩)
    simp [hz,hf]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℕ) S (fun _ => 1) w
  have h1 : (∑ i ∈ S, w i) = ∑ i ∈ D, w i := by simpa using drop id rfl
  have h2 := drop (fun x => x^2) (by decide)
  have h' : (∑ i ∈ S, w i)^2 ≤ S.card * ∑ i ∈ S, (w i)^2 := by simpa using h
  rw [h1,h2] at h'
  exact h'

#print axioms opposite_types
#print axioms four_slots
#print axioms blocked_catalogue
#print axioms support_moment
end A240712.Round16
