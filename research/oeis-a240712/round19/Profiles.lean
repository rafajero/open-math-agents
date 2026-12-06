import Std

namespace A240712.Round19
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def slots := List.range 4
def hit (u i : Nat) := decide (i<4) && u.testBit i
def row (u v h : Nat) := slots.filter fun i =>
  decide (i≤h+1) && hit u i && hit v (h+1-i)
def profile (u v : Nat) := (List.range 5).map fun h => (row u v h).length
def center (u v : Nat) := (List.range 5).any fun h => (row u v h).any fun i =>
  (((h==1 || h==2 || h==3) && (row u v h).contains (i+1)) ||
   ((h==0 || h==2 || h==4) && (row u v h).contains (i+2)))
def partner (u i d : Nat) := slots.any fun k =>
  hit u k && (k==i+d || i==k+d)
def mixed (u v : Nat) := slots.any fun i =>
  let j := 3-i
  hit u i && hit v j &&
    ((partner u i 1 && partner v j 2) || (partner u i 2 && partner v j 1))
def dominates (p t : List Nat) := (p.zipWith (fun a b => decide (b≤a)) t).all id
def cTests : List (List Nat) := [[0,0,0,2,2],[0,0,0,3,0],[0,0,2,2,1],[0,0,3,0,0],
  [0,2,0,2,0],[0,3,0,0,0],[1,0,0,0,2],[1,0,0,2,1],[1,2,0,0,1],[1,2,2,0,0],[2,0,0,0,1],[2,2,0,0,0]]
def cmTests : List (List Nat) := [[0,0,0,2,1],[0,0,0,3,0],[0,0,1,0,2],[0,0,1,2,0],
  [0,0,3,0,0],[0,1,0,0,2],[0,2,0,0,1],[0,2,0,2,0],[0,2,1,0,0],[0,3,0,0,0],
  [1,0,0,0,2],[1,0,0,2,0],[1,2,0,0,0],[2,0,0,0,1],[2,0,0,1,0],[2,0,1,0,0]]

theorem profile_center : ∀ u v : Fin 16,
    cTests.any (dominates (profile u v)) = true → center u v = true := by decide
theorem profile_union : ∀ u v : Fin 16,
    cmTests.any (dominates (profile u v)) = true → center u v || mixed u v := by decide
theorem seven : ∀ u v : Fin 16,
    7 ≤ (profile u v).sum → center u v || mixed u v := by decide
theorem equality_cases : ∀ u v : Fin 16,
    (6 ≤ (profile u v).sum ∧ center u v = false ∧ mixed u v = false) ↔
      ((u.val=9 ∧ v.val=15) ∨ (u.val=15 ∧ v.val=9)) := by decide

def Endpoint (P : Nat → Prop) (d p : Nat) := P p ∧ ∃ q, P q ∧ (q=p+d ∨ p=q+d)
def Qualified (P : Nat → Prop) (p : Nat) := Endpoint P 6 p ∨ Endpoint P 12 p
def Goal (P : Nat → Prop) (T : Nat) := ∃ p q, p≤q ∧ p+q=T ∧ Qualified P p ∧ Qualified P q

private theorem ep {P : Nat → Prop} {a u i d : Nat}
    (sound : ∀ k, hit u k = true → P (a+6*k))
    (hi : hit u i=true) (hp : partner u i d=true) : Endpoint P (6*d) (a+6*i) := by
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp hp
  simp [Bool.and_eq_true] at hk
  exact ⟨sound i hi,_,sound k hk.1,by omega⟩

theorem mixed_goal {P : Nat → Prop} {x y u v : Nat} (sep : x+18≤y)
    (sx : ∀ i, hit u i = true → P (x+6*i)) (sy : ∀ j, hit v j = true → P (y+6*j))
    (hm : mixed u v=true) : Goal P (x+y+18) := by
  obtain ⟨i,hi,h⟩ := List.any_eq_true.mp hm
  have hlt : i<4 := List.mem_range.mp hi
  simp only [Bool.and_eq_true,Bool.or_eq_true] at h
  refine ⟨_,_,show x+6*i≤y+6*(3-i) by omega,by omega,?_⟩
  rcases h.2 with h'|h'
  · exact ⟨Or.inl (ep sx h.1.1 h'.1),Or.inr (ep sy h.1.2 h'.2)⟩
  · exact ⟨Or.inr (ep sx h.1.1 h'.1),Or.inl (ep sy h.1.2 h'.2)⟩

private theorem rowinfo {u v h i : Nat} (hi : i∈row u v h) :
    i<4 ∧ i≤h+1 ∧ hit u i=true ∧ hit v (h+1-i)=true := by
  simpa [row,slots,and_assoc] using hi

private theorem tilted {P : Nat → Prop} {x y u v h i d : Nat}
    (sep : x+18≤y) (sx : ∀ k, hit u k = true → P (x+6*k))
    (sy : ∀ k, hit v k = true → P (y+6*k))
    (lo : i∈row u v h) (hi : i+d∈row u v h)
    (gap : d=1 ∨ d=2)
    (alignment : h+1=3+d ∨ h+1=3 ∨ h+1+d=3) : Goal P (x+y+18) := by
  obtain ⟨_,h1,h2,h3⟩ := rowinfo lo
  obtain ⟨h4,h5,h6,h7⟩ := rowinfo hi
  have qual {a b} (pa : P a) (pb : P b) (e : b=a+6*d) : Qualified P a ∧ Qualified P b := by
    rcases gap with rfl|rfl
    · exact ⟨Or.inl ⟨pa,b,pb,Or.inl e⟩,Or.inl ⟨pb,a,pa,Or.inr e⟩⟩
    · exact ⟨Or.inr ⟨pa,b,pb,Or.inl e⟩,Or.inr ⟨pb,a,pa,Or.inr e⟩⟩
  have aa := qual (sx _ h2) (sx _ h6) (by omega)
  have bb := qual (sy _ h7) (sy _ h3) (by omega)
  rcases alignment with z|z|z
  · exact ⟨_,_,by omega,by omega,aa.1,bb.1⟩
  · exact ⟨_,_,by omega,by omega,aa.1,bb.2⟩
  · exact ⟨_,_,by omega,by omega,aa.2,bb.2⟩

theorem center_goal {P : Nat → Prop} {x y u v : Nat} (sep : x+18≤y)
    (sx : ∀ i, hit u i = true → P (x+6*i)) (sy : ∀ j, hit v j = true → P (y+6*j))
    (hc : center u v=true) : Goal P (x+y+18) := by
  obtain ⟨h,hh,hr⟩ := List.any_eq_true.mp hc
  obtain ⟨i,hi,hr⟩ := List.any_eq_true.mp hr
  simp at hr
  rcases hr with ⟨a,b⟩|⟨a,b⟩
  · exact tilted sep sx sy hi b (Or.inl rfl) (by omega)
  · exact tilted sep sx sy hi b (Or.inr rfl) (by omega)

theorem seven_goal {P : Nat → Prop} {x y : Nat} {u v : Fin 16} (sep : x+18≤y)
    (sx : ∀ i, hit u i=true → P (x+6*i)) (sy : ∀ j, hit v j=true → P (y+6*j))
    (h : 7≤(profile u v).sum) : Goal P (x+y+18) := by
  have hh : center u v = true ∨ mixed u v = true := by simpa using seven u v h
  rcases hh with hc|hm
  · exact center_goal sep sx sy hc
  · exact mixed_goal sep sx sy hm

#print axioms center_goal
#print axioms seven_goal
#print axioms profile_center
#print axioms profile_union
#print axioms seven
#print axioms equality_cases
#print axioms mixed_goal
end A240712.Round19
