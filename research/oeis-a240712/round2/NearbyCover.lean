import FixedGap

namespace A240712

/-- Orient the two ordered decompositions by increasing smaller summand. -/
def Nearby (P : Nat → Prop) (d T : Nat) : Prop :=
  ∃ p q a b, P p ∧ P q ∧ P a ∧ P b ∧ p ≤ q ∧ a ≤ b ∧
    p+q = T ∧ a+b = T ∧ a = p+d

theorem nearby_iff (P : Nat → Prop) (d T : Nat) :
    Nearby P d T ↔ ∃ x y, Lower P d x ∧ Lower P d y ∧
      x+d ≤ y ∧ T = x+y+d := by
  constructor
  · rintro ⟨p,q,a,b,hp,hq,ha,hb,_,hab,ht,ht',hgap⟩
    have hq' : q = b+d := by omega
    exact ⟨p,b,⟨hp,hgap ▸ ha⟩,⟨hb,hq' ▸ hq⟩,by omega,by omega⟩
  · rintro ⟨x,y,⟨hx,hxd⟩,⟨hy,hyd⟩,hxy,ht⟩
    exact ⟨x,y+d,x+d,y,hx,hyd,hxd,hy,by omega,hxy,by omega,by omega,rfl⟩

def Covered (P : Nat → Prop) (d t : Nat) : Prop :=
  ∃ T, Nearby P d T ∧ (t+d = T ∨ t = T ∨ t = T+d)

def NearDiagonal (P : Nat → Prop) (d t : Nat) : Prop :=
  ∃ x y, Lower P d x ∧ Lower P d y ∧ x ≤ y ∧ y < x+d ∧
    (t = x+y ∨ t = x+y+d ∨ t = x+y+2*d)

theorem exact_cover (P : Nat → Prop) (h0 : ¬ P 0) (d t : Nat) :
    PairSum (Endpoint P d) t ↔ Covered P d t ∨ NearDiagonal P d t := by
  rw [three_targets P h0]
  constructor
  · rintro ⟨s,⟨a,b,ha,hb,hs⟩,ht⟩
    have ordered : ∃ x y, Lower P d x ∧ Lower P d y ∧ x ≤ y ∧ x+y = s := by
      by_cases h : a ≤ b
      · exact ⟨a,b,ha,hb,h,hs⟩
      · exact ⟨b,a,hb,ha,by omega,by omega⟩
    obtain ⟨x,y,hx,hy,hxy,hs'⟩ := ordered
    by_cases sep : x+d ≤ y
    · exact Or.inl ⟨x+y+d,(nearby_iff P d _).mpr ⟨x,y,hx,hy,sep,rfl⟩,by omega⟩
    · exact Or.inr ⟨x,y,hx,hy,hxy,by omega,by omega⟩
  · rintro (⟨T,hn,ht⟩ | ⟨x,y,hx,hy,_,_,ht⟩)
    · obtain ⟨x,y,hx,hy,_,he⟩ := (nearby_iff P d T).mp hn
      exact ⟨x+y,⟨x,y,hx,hy,rfl⟩,by omega⟩
    · exact ⟨x+y,⟨x,y,hx,hy,rfl⟩,ht⟩

/-- Core of the mixed-gap case: either endpoint of each pair may be chosen. -/
def Mixed (P : Nat → Prop) (t : Nat) : Prop :=
  ∃ x y, Lower P 6 x ∧ Lower P 12 y ∧
    (t = x+y ∨ t = x+y+6 ∨ t = x+y+12 ∨ t = x+y+18)

theorem mixed_iff (P : Nat → Prop) (h0 : ¬ P 0) (t : Nat) :
    (∃ p q, Endpoint P 6 p ∧ Endpoint P 12 q ∧ p+q=t) ↔ Mixed P t := by
  constructor
  · rintro ⟨p,q,hp,hq,hs⟩
    obtain ⟨x,hx,hp'⟩ := (endpoint_iff P h0 6 p).mp hp
    obtain ⟨y,hy,hq'⟩ := (endpoint_iff P h0 12 q).mp hq
    exact ⟨x,y,hx,hy,by omega⟩
  · rintro ⟨x,y,hx,hy,hs⟩
    have ep (d u : Nat) (h : Lower P d u) :
        Endpoint P d u ∧ Endpoint P d (u+d) :=
      ⟨(endpoint_iff P h0 d u).mpr ⟨u,h,Or.inl rfl⟩,
       (endpoint_iff P h0 d (u+d)).mpr ⟨u,h,Or.inr rfl⟩⟩
    rcases hs with h | h | h | h
    · exact ⟨x,y,(ep 6 x hx).1,(ep 12 y hy).1,by omega⟩
    · exact ⟨x+6,y,(ep 6 x hx).2,(ep 12 y hy).1,by omega⟩
    · exact ⟨x,y+12,(ep 6 x hx).1,(ep 12 y hy).2,by omega⟩
    · exact ⟨x+6,y+12,(ep 6 x hx).2,(ep 12 y hy).2,by omega⟩

theorem full_cover (P : Nat → Prop) (h0 : ¬ P 0) (t : Nat) :
    PairSum (fun p => Endpoint P 6 p ∨ Endpoint P 12 p) t ↔
      (Covered P 6 t ∨ NearDiagonal P 6 t) ∨
      (Covered P 12 t ∨ NearDiagonal P 12 t) ∨ Mixed P t := by
  rw [← exact_cover P h0 6, ← exact_cover P h0 12, ← mixed_iff P h0]
  constructor
  · rintro ⟨p,q,hp | hp,hq | hq,hs⟩
    · exact Or.inl ⟨p,q,hp,hq,hs⟩
    · exact Or.inr (Or.inr ⟨p,q,hp,hq,hs⟩)
    · exact Or.inr (Or.inr ⟨q,p,hq,hp,by omega⟩)
    · exact Or.inr (Or.inl ⟨p,q,hp,hq,hs⟩)
  · rintro (⟨p,q,hp,hq,hs⟩ | ⟨p,q,hp,hq,hs⟩ | ⟨p,q,hp,hq,hs⟩)
    · exact ⟨p,q,Or.inl hp,Or.inl hq,hs⟩
    · exact ⟨p,q,Or.inr hp,Or.inr hq,hs⟩
    · exact ⟨p,q,Or.inl hp,Or.inr hq,hs⟩

#print axioms full_cover
#print axioms nearby_iff
#print axioms exact_cover
end A240712
