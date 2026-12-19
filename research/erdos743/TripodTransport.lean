import Mathlib.Data.Int.Basic

/-! Explicit transport in punctured zigzag paths. Rafael Jerônimo de Lima
e Silva with Codex. The coordinates here are integer lifts modulo 2m. -/
namespace E743.Transport

def zig (i : ℤ) : ℤ := if i % 2 = 0 then i/2 else -(i+1)/2

def d (r t : ℤ) : ℤ := zig (r-1-t) - zig r

def donor (r a b : ℤ) : ℤ := 2*r-2*a-b-2

def step (r a b : ℤ) : ℤ := 2*r-2*a-2*b-3

def mark (a b : ℤ) : ℤ := 2*a+2*b+1

theorem evenSite (r k : ℤ) :
    d r (2*k) = if r%2=0 then k-r else r-k := by
  unfold d zig
  split_ifs <;> omega

theorem oddSite (r k : ℤ) :
    d r (2*k+1) = if r%2=0 then -k-1 else k+1 := by
  unfold d zig
  split_ifs <;> omega

theorem localCut {m r a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (lo : mark a b + 2 ≤ r) (hi : 2*r ≤ m) (par : r%2=b%2) :
    r < donor r a b ∧ donor r a b < m ∧
    0 < mark a b ∧ mark a b < step r a b - 1 ∧ step r a b < donor r a b ∧
    d r (2*a) = d (donor r a b) (step r a b-1) ∧
    d r (mark a b+1) = d (donor r a b) (step r a b) ∧
    d r (mark a b) = d (donor r a b) (mark a b) := by
  unfold donor mark step at *
  have e : (2*r-2*a-b-2)%2 = r%2 := by omega
  have h : 2*r-2*a-2*b-3-1=2*(r-a-b-2) := by omega
  have i : 2*r-2*a-2*b-3=2*(r-a-b-2)+1 := by omega
  have j : 2*a+2*b+1+1=2*(a+b+1) := by omega
  have k : 2*a+2*b+1=2*(a+b)+1 := by omega
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_,?_,?_⟩
  · rw [h, evenSite, evenSite, e]
    split <;> omega
  · rw [j, i, evenSite, oddSite, e]
    split <;> omega
  · rw [k, oddSite, oddSite, e]

theorem separated {r a b c e : ℤ} (hb : 0 ≤ b) (he : 0 ≤ e)
    (h : mark a b < 2*c) :
    donor r c e < donor r a b ∧ step r c e < step r a b := by
  unfold donor step mark at *
  omega

theorem injective (a b : ℤ) :
    Function.Injective (fun r => donor r a b) ∧
    Function.Injective (fun r => step r a b - 1) := by
  constructor <;> intro r s h <;> simp only [donor, step] at h <;> omega
end E743.Transport
