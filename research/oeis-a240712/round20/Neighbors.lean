import Profiles

namespace A240712.Round20
open Round19
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wins (u v : Nat) := center u v || mixed u v
def score (u v : Nat) := (profile u v).sum

/-- Five-bit masks on x..x+24 and z..z+24, with y=z+6. -/
theorem five_five : ∀ u v : Fin 32,
    5≤score (u.val%16) (v.val/2) → 5≤score (u.val/2) (v.val%16) →
    wins (u.val%16) (v.val/2) || wins (u.val/2) (v.val%16) := by decide

/-- Exact row counts can certify a win even with total score 1 on the
left rectangle and 4 on the right. -/
theorem asymmetric_pair : ∀ u v : Fin 32,
    profile (u.val%16) (v.val/2)=[0,0,0,1,0] →
    profile (u.val/2) (v.val%16)=[0,1,1,1,1] →
    wins (u.val%16) (v.val/2) || wins (u.val/2) (v.val%16) := by decide

def fits (P : Nat → Prop) (x u : Nat) := ∀ i, hit u i=true → P (x+6*i)
private theorem transfer {P : Nat → Prop} {x y u v : Nat}
    (s : x+18≤y) (a : fits P x u) (b : fits P y v) (w : wins u v=true) :
    Goal P (x+y+18) := by
  have : center u v=true ∨ mixed u v=true := by simpa [wins] using w
  exact this.elim (center_goal s a b) (mixed_goal s a b)

theorem five_five_goal {P : Nat → Prop} {x z : Nat} {u v : Fin 32}
    (sep : x+24≤z)
    (a : fits P x (u.val%16)) (b : fits P (z+6) (v.val/2))
    (a' : fits P (x+6) (u.val/2)) (b' : fits P z (v.val%16))
    (l : 5≤score (u.val%16) (v.val/2)) (r : 5≤score (u.val/2) (v.val%16)) :
    Goal P (x+z+24) := by
  have h : wins (u.val%16) (v.val/2)=true ∨ wins (u.val/2) (v.val%16)=true := by
    simpa using five_five u v l r
  rcases h with h|h
  · have t := transfer (by omega : x+18≤z+6) a b h
    simpa [Nat.add_assoc] using t
  · have t := transfer (by omega : x+6+18≤z) a' b' h
    rwa [show x+6+z+18=x+z+24 by omega] at t

def six (u v : Nat) := [1,2,3].any fun h =>
  (row u v h).any fun i => (row u v h).contains (i+1)
def twelve (u v : Nat) := [0,2,4].any fun h =>
  (row u v h).any fun i => (row u v h).contains (i+2)
def sixTests : List (List Nat) :=
  [[0,0,0,2,1],[0,0,1,0,2],[0,0,1,2,0],[0,1,0,0,2],[0,2,0,0,1],
   [0,2,1,0,0],[1,0,0,2,0],[1,2,0,0,0],[2,0,0,1,0],[2,0,1,0,0]]
def twelveTests : List (List Nat) := [[0,0,2,2,1],[1,0,0,2,1],[1,2,0,0,1],[1,2,2,0,0]]
theorem conditional_mixed : ∀ u v : Fin 16, six u v=false →
    sixTests.any (dominates (profile u v))=true → mixed u v=true := by decide
theorem conditional_twelve : ∀ u v : Fin 16, six u v=false →
    twelveTests.any (dominates (profile u v))=true → twelve u v=true := by decide

/-- A six-center consists of separated bases for two gap-six pairs, and one
of the three eligible totals. Its negation at T=2n is the tail E6 assumption. -/
def covered6 (P : Nat → Prop) (T : Nat) := ∃ a b, a+6≤b ∧ P a ∧ P (a+6) ∧
  P b ∧ P (b+6) ∧ (a+b=T ∨ a+b+6=T ∨ a+b+12=T)
theorem six_sound {P : Nat → Prop} {x y u v : Nat} (s : x+18≤y)
    (a : fits P x u) (b : fits P y v) (h : six u v=true) : covered6 P (x+y+18) := by
  obtain ⟨k,hk,hr⟩ := List.any_eq_true.mp h
  obtain ⟨i,hi,hn⟩ := List.any_eq_true.mp hr
  have info {j} (hj : j∈row u v k) : j<4 ∧ j≤k+1 ∧ hit u j=true ∧ hit v (k+1-j)=true := by
    simpa [row,slots,and_assoc] using hj
  have hn' : i+1∈row u v k := by simpa using hn
  obtain ⟨_,_,a0,b1⟩ := info hi
  obtain ⟨_,hlim,a1,b0⟩ := info hn'
  simp at hk
  refine ⟨x+6*i,y+6*(k+1-(i+1)),by omega,a _ a0,?_,b _ b0,?_,by omega⟩
  · simpa [Nat.mul_add,Nat.add_assoc] using a _ a1
  · rw [show y+6*(k+1-(i+1))+6=y+6*(k+1-i) by omega]; exact b _ b1

theorem exceptional_goal {P : Nat → Prop} {x y : Nat} {u v : Fin 16}
    (s : x+18≤y) (a : fits P x u) (b : fits P y v)
    (absent : ¬covered6 P (x+y+18))
    (test : sixTests.any (dominates (profile u v))=true) : Goal P (x+y+18) := by
  have hz : six u v=false := by
    cases hh : six u v
    · rfl
    · exact False.elim (absent (six_sound s a b hh))
  exact mixed_goal s a b (conditional_mixed u v hz test)

/-- On the sparse side, the first or last mark acquires a gap-six neighbor.
The chosen summands use one gap-six and one gap-twelve qualification. -/
theorem sparse_edge {P : Nat → Prop} {x y : Nat} (s : x+18≤y)
    (a : P x) (d : P (x+18)) (b : P y) (c : P (y+6)) (e : P (y+12)) (f : P (y+18))
    (edge : (∃ z, P z ∧ z+6=x) ∨ P (x+24)) : Goal P (x+y+18) := by
  rcases edge with ⟨z,hz,he⟩|h
  · exact ⟨x,y+18,by omega,by omega,Or.inl ⟨a,z,hz,Or.inr he.symm⟩,
      Or.inr ⟨f,y+6,c,Or.inr (by omega)⟩⟩
  · exact ⟨x+18,y,s,by omega,Or.inl ⟨d,x+24,h,Or.inl (by omega)⟩,
      Or.inr ⟨b,y+12,e,Or.inl rfl⟩⟩

theorem seven_in_E6 : ∀ u v : Fin 16, six u v=false →
    7≤score u v → mixed u v=true := by decide

#print axioms seven_in_E6
#print axioms asymmetric_pair
#print axioms five_five
#print axioms five_five_goal
#print axioms sparse_edge
#print axioms six_sound
#print axioms conditional_mixed
#print axioms conditional_twelve
#print axioms exceptional_goal
end A240712.Round20
