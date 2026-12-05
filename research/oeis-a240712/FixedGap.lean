import Lean

namespace A240712

def Lower (P : Nat → Prop) (d p : Nat) : Prop := P p ∧ P (p + d)

def Endpoint (P : Nat → Prop) (d p : Nat) : Prop :=
  P p ∧ (P (p + d) ∨ P (p - d))

def PairSum (S : Nat → Prop) (t : Nat) : Prop :=
  ∃ a b, S a ∧ S b ∧ a + b = t

theorem endpoint_iff (P : Nat → Prop) (h0 : ¬ P 0) (d p : Nat) :
    Endpoint P d p ↔ ∃ a, Lower P d a ∧ (p = a ∨ p = a + d) := by
  constructor
  · rintro ⟨hp, hf | hb⟩
    · exact ⟨p, ⟨hp,hf⟩, Or.inl rfl⟩
    · have h : d ≤ p := by
        by_cases hdp : d ≤ p
        · exact hdp
        · have hz : p - d = 0 := by omega
          exact False.elim (h0 (hz ▸ hb))
      have he : p - d + d = p := by omega
      exact ⟨p - d, ⟨hb, he.symm ▸ hp⟩, Or.inr he.symm⟩
  · rintro ⟨a, ⟨ha,hb⟩, rfl | rfl⟩
    · exact ⟨ha, Or.inl hb⟩
    · exact ⟨hb, Or.inr (by simpa using ha)⟩

theorem three_targets (P : Nat → Prop) (h0 : ¬ P 0) (d t : Nat) :
    PairSum (Endpoint P d) t ↔
    ∃ s, PairSum (Lower P d) s ∧ (t = s ∨ t = s + d ∨ t = s + 2*d) := by
  constructor
  · rintro ⟨p,q,hp,hq,hs⟩
    obtain ⟨a,ha,hp'⟩ := (endpoint_iff P h0 d p).mp hp
    obtain ⟨b,hb,hq'⟩ := (endpoint_iff P h0 d q).mp hq
    exact ⟨a+b, ⟨a,b,ha,hb,rfl⟩, by omega⟩
  · rintro ⟨s, ⟨a,b,ha,hb,rfl⟩, ht⟩
    have ep (u : Nat) (hu : Lower P d u) : Endpoint P d u ∧ Endpoint P d (u+d) :=
      ⟨(endpoint_iff P h0 d u).mpr ⟨u,hu,Or.inl rfl⟩,
       (endpoint_iff P h0 d (u+d)).mpr ⟨u,hu,Or.inr rfl⟩⟩
    rcases ht with h | h | h
    · exact ⟨a,b,(ep a ha).1,(ep b hb).1,by omega⟩
    · exact ⟨a,b+d,(ep a ha).1,(ep b hb).2,by omega⟩
    · exact ⟨a+d,b+d,(ep a ha).2,(ep b hb).2,by omega⟩

/-- Bridge from two nearby Goldbach decompositions to two qualified endpoints. -/
theorem nearby_decompositions (P : Nat → Prop) (d p q a b : Nat)
    (hp : P p) (hq : P q) (ha : P a) (hb : P b)
    (hs : p + q = a + b) (hd : a = p + d) :
    Endpoint P d p ∧ Endpoint P d q := by
  have hq' : q - d = b := by omega
  exact ⟨⟨hp, Or.inl (hd ▸ ha)⟩, ⟨hq, Or.inr (hq'.symm ▸ hb)⟩⟩

#print axioms A240712.nearby_decompositions
#print axioms A240712.three_targets
end A240712
