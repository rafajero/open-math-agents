import Residual

namespace A240712.Round28
open Round25

def Base (P : Nat → Prop) (s : Nat) :=
  ∃ a b, Lower P 6 a ∧ Lower P 12 b ∧ a+b=s

def Common (P : Nat → Prop) (L : Nat) :=
  Base P (L+6) ∨ Base P (L+12) ∨ Base P (L+18)

theorem four {P : Nat → Prop} (L : Nat) :
    Mixed P (L+18) ↔ Base P L ∨ Base P (L+6) ∨ Base P (L+12) ∨ Base P (L+18) := by
  constructor
  · rintro ⟨a,b,ha,hb,t⟩
    rcases t with t|t|t|t
    · exact .inr (.inr (.inr ⟨a,b,ha,hb,by omega⟩))
    · exact .inr (.inr (.inl ⟨a,b,ha,hb,by omega⟩))
    · exact .inr (.inl ⟨a,b,ha,hb,by omega⟩)
    · exact .inl ⟨a,b,ha,hb,by omega⟩
  · rintro (⟨a,b,ha,hb,t⟩|⟨a,b,ha,hb,t⟩|⟨a,b,ha,hb,t⟩|⟨a,b,ha,hb,t⟩) <;>
      exact ⟨a,b,ha,hb,by omega⟩

theorem adjacent_iff {P : Nat → Prop} (L : Nat) :
    Mixed P (L+18) ∧ Mixed P (L+24) ↔ Common P L ∨ (Base P L ∧ Base P (L+24)) := by
  change Mixed P (L+18) ∧ Mixed P ((L+6)+18) ↔ _
  rw [four, four]
  unfold Common
  grind

private theorem ends {P : Nat → Prop} {d a} (h : Lower P d a) :
    Endpoint P d a ∧ Endpoint P d (a+d) :=
  ⟨⟨h.1,.inl h.2⟩,⟨h.2,.inr (by simpa using h.1)⟩⟩

private theorem purify {P : Nat → Prop} (h0 : ¬P 0) {k x y}
    (h : Residual P k) (l : Endpoint P 6 x) (r : Endpoint P 12 y) (t : x+y=2*k) :
    Pure P 6 12 x ∧ Pure P 12 6 y :=
  ⟨⟨l,fun a => ((exact_cover P h0 12 _).mp ⟨x,y,a,r,t⟩).elim h.2.2.1 h.2.2.2.2⟩,
   ⟨r,fun a => ((exact_cover P h0 6 _).mp ⟨x,y,l,a,t⟩).elim h.2.1 h.2.2.2.1⟩⟩

theorem common_purity {P : Nat → Prop} (h0 : ¬P 0) {n a b}
    (h : Residual P n) (k : Residual P (n+3)) (ha : Lower P 6 a) (hb : Lower P 12 b) :
    (a+b+6=2*n → Pure P 6 12 a ∧ Pure P 6 12 (a+6) ∧ Pure P 12 6 b ∧ Pure P 12 6 (b+12)) ∧
    (a+b=2*n → Pure P 6 12 a ∧ Pure P 6 12 (a+6) ∧ Pure P 12 6 b) ∧
    (a+b+12=2*n → Pure P 6 12 a ∧ Pure P 6 12 (a+6) ∧ Pure P 12 6 (b+12)) := by
  obtain ⟨l,u⟩ := ends ha
  obtain ⟨r,v⟩ := ends hb
  constructor
  · intro t
    have x := purify h0 h u r (by omega)
    have y := purify h0 k l v (by omega)
    exact ⟨y.1,x.1,x.2,y.2⟩
  constructor
  · intro t
    have x := purify h0 h l r t
    have y := purify h0 k u r (by omega)
    exact ⟨x.1,y.1,x.2⟩
  · intro t
    have x := purify h0 h l v (by omega)
    have y := purify h0 k u v (by omega)
    exact ⟨x.1,y.1,x.2⟩

theorem outward {P : Nat → Prop} (h0 : ¬P 0) {L a b c d}
    (absence : ¬Common P L) (ha : Lower P 6 a) (hb : Lower P 12 b)
    (hc : Lower P 6 c) (hd : Lower P 12 d) (low : a+b=L) (high : c+d=L+24) :
    ¬P (a+12) ∧ ¬P (b+24) ∧ ¬P (c-6) ∧ ¬P (d-12) := by
  refine ⟨fun p => absence (.inl ⟨a+6,b,⟨ha.2,p⟩,hb,by omega⟩),
    fun p => absence (.inr (.inl ⟨a,b+12,ha,⟨hb.2,p⟩,by omega⟩)),?_,?_⟩
  · intro p
    by_cases e : c<6
    · exact h0 ((show c-6=0 by omega) ▸ p)
    exact absence (.inr (.inr ⟨c-6,d,⟨p,(show c=c-6+6 by omega) ▸ hc.1⟩,hd,by omega⟩))
  · intro p
    by_cases e : d<12
    · exact h0 ((show d-12=0 by omega) ▸ p)
    exact absence (.inr (.inl ⟨c,d-12,hc,⟨p,(show d=d-12+12 by omega) ▸ hd.1⟩,by omega⟩))

theorem forbidden {P : Nat → Prop} (h0 : ¬P 0) {n L a b c d}
    (h : Residual P n) (absence : ¬Common P L)
    (ha : Lower P 6 a) (hb : Lower P 12 b) (hc : Lower P 6 c) (hd : Lower P 12 d)
    (low : a+b=L) (high : c+d=L+24) (target : L+18=2*n) :
    ¬(c+12=a ∨ c+6=a ∨ c=a ∨ c=a+6 ∨ c=a+12 ∨ c=a+18 ∨ c=a+30) := by
  have e := purify h0 h (ends ha).2 (ends hb).2 (by omega)
  have out := outward h0 absence ha hb hc hd low high
  rintro (z|z|z|z|z|z|z)
  · exact e.1.2 ⟨ha.2,.inr ((show c+6=a+6-12 by omega) ▸ hc.2)⟩
  · exact e.1.2 ⟨ha.2,.inr ((show c=a+6-12 by omega) ▸ hc.1)⟩
  · exact out.2.1 ((show d=b+24 by omega) ▸ hd.1)
  · exact absence (.inl ⟨c,b,hc,hb,by omega⟩)
  · exact absence (.inr (.inl ⟨c,b,hc,hb,by omega⟩))
  · exact absence (.inr (.inr ⟨c,b,hc,hb,by omega⟩))
  · exact e.2.2 ⟨hb.2,.inr ((show d+12=b+12-6 by omega) ▸ hd.2)⟩

theorem spacing {P : Nat → Prop} (h0 : ¬P 0) {n L a b c d}
    (h : Residual P n) (absence : ¬Common P L) (phase : n%3≠0)
    (classes : ∀ k x, (k=6 ∨ k=12) → Lower P k x → x%6=1 ∨ x%6=5)
    (ha : Lower P 6 a) (hb : Lower P 12 b) (hc : Lower P 6 c) (hd : Lower P 12 d)
    (low : a+b=L) (high : c+d=L+24) (target : L+18=2*n) :
    c+18≤a ∨ (c=a+24 ∧ d=b) ∨ a+36≤c := by
  have z := forbidden h0 h absence ha hb hc hd low high target
  have same : c%6=a%6 := by
    rcases classes 6 a (.inl rfl) ha with e|e <;> rcases classes 12 b (.inr rfl) hb with f|f <;>
      rcases classes 6 c (.inl rfl) hc with g|g <;> rcases classes 12 d (.inr rfl) hd with i|i <;> omega
  omega

/-- Charge a failed anchor just once when its labels include the chosen root. -/
def starCost (r : Nat) (labels : List Nat) :=
  if r ∈ labels then 1 else labels.length

theorem star_survivor (r : Nat) (rows : List (List Nat))
    (surplus : (rows.map (starCost r)).sum < rows.length) : [] ∈ rows := by
  induction rows with
  | nil => simp at surplus
  | cons a rows ih =>
    by_cases empty : a=[]
    · simp [empty]
    have pos : 0 < starCost r a := by
      simp only [starCost]
      split
      · decide
      · cases a <;> simp_all
    simp only [List.map_cons,List.sum_cons,List.length_cons] at surplus
    exact List.mem_cons_of_mem _ (ih (by omega))

theorem extreme_surplus {P : Nat → Prop} (L r s : Nat) (lo hi : List (List Nat))
    (certLo : [] ∈ lo → Base P L) (certHi : [] ∈ hi → Base P (L+24))
    (boundLo : (lo.map (starCost r)).sum < lo.length)
    (boundHi : (hi.map (starCost s)).sum < hi.length) :
    Mixed P (L+18) ∧ Mixed P (L+24) :=
  (adjacent_iff L).mpr (.inr ⟨certLo (star_survivor r lo boundLo),
    certHi (star_survivor s hi boundHi)⟩)

#print axioms star_survivor
#print axioms extreme_surplus
#print axioms four
#print axioms adjacent_iff
#print axioms common_purity
#print axioms outward
#print axioms forbidden
#print axioms spacing
end A240712.Round28
