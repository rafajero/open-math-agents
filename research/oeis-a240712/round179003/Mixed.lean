import OMAStatements.S_oeis_a240712
namespace A240712.Round179003
open OMA.S_oeis_a240712

def near (g p : ℕ) : Prop := (p+g).Prime ∨ (p-g).Prime
def hom (n g : ℕ) : Prop := ∃ b c : ℕ, b+c=2*n ∧ b.Prime ∧ c.Prime ∧ near g b ∧ near g c
def exceptional (n : ℕ) : Prop := ¬hom n 6 ∧ ¬hom n 12

theorem mixed {n b c : ℕ} (hs : b+c=2*n) (hb : b.Prime) (hc : c.Prime)
    (u : near 12 b) (v : near 6 c) :
    ∃ p q : ℕ, IsA240710 p ∧ IsA240710 q ∧ p ≤ q ∧ p+q=2*n := by
  have B : IsA240710 b := ⟨hb,by rcases u with h|h; exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h))]⟩
  have C : IsA240710 c := ⟨hc,by rcases v with h|h; exacts [Or.inl h, Or.inr (Or.inr (Or.inl h))]⟩
  rcases le_total b c with h|h
  · exact ⟨b,c,B,C,h,hs⟩
  · exact ⟨c,b,C,B,h,by omega⟩

theorem exclusions {n b c : ℕ} (he : exceptional n) (hs : b+c=2*n)
    (hb : b.Prime) (hc : c.Prime) (u : near 12 b) :
    ¬near 12 c ∧ (near 6 c → ¬near 6 b) := by
  exact ⟨fun v => he.2 ⟨b,c,hs,hb,hc,u,v⟩,fun v w => he.1 ⟨b,c,hs,hb,hc,w,v⟩⟩

private theorem classify {b : ℕ} (h : IsA240710 b) : near 6 b ∨ near 12 b := by
  rcases h.2 with v|v|v|v
  · exact Or.inl (Or.inl v)
  · exact Or.inr (Or.inl v)
  · exact Or.inl (Or.inr v)
  · exact Or.inr (Or.inr v)

/-- The full eligible family is exact on the exceptional set. -/
theorem exact_family {n : ℕ} (he : exceptional n) :
    (∃ p q : ℕ, IsA240710 p ∧ IsA240710 q ∧ p ≤ q ∧ p+q=2*n) ↔
    ∃ b c : ℕ, b+c=2*n ∧ b.Prime ∧ c.Prime ∧ near 12 b ∧ ¬near 6 b ∧
      ¬near 12 c ∧ near 6 c := by
  constructor
  · rintro ⟨p,q,hp,hq,_,hs⟩
    have orient : ∀ {b c : ℕ}, b+c=2*n → b.Prime → c.Prime → near 12 b → near 6 c →
        ∃ b c : ℕ, b+c=2*n ∧ b.Prime ∧ c.Prime ∧ near 12 b ∧ ¬near 6 b ∧
          ¬near 12 c ∧ near 6 c := by
      intro b c h B C u v
      obtain ⟨l,r⟩ := exclusions he h B C u
      exact ⟨b,c,h,B,C,u,r v,l,v⟩
    rcases classify hp with a|a <;> rcases classify hq with b|b
    · exact (he.1 ⟨p,q,hs,hp.1,hq.1,a,b⟩).elim
    · exact orient (by omega : q+p=2*n) hq.1 hp.1 b a
    · exact orient hs hp.1 hq.1 a b
    · exact (he.2 ⟨p,q,hs,hp.1,hq.1,a,b⟩).elim
  · rintro ⟨b,c,hs,hb,hc,u,_,_,v⟩
    exact mixed hs hb hc u v

#print axioms exact_family
#print axioms mixed
#print axioms exclusions
end A240712.Round179003
