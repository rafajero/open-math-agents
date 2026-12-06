import Residual

namespace A240712.Round27
open Round25

-- p is allowed in either position of an unordered partition.
def Member (P : Nat → Prop) (T p : Nat) := ∃ q, P q ∧ p+q=T

theorem shared_iff {P : Nat → Prop} (h0 : ¬P 0) {n : Nat} (hn : 300<n) (p : Nat) :
    (∃ q, p+q=2*n ∧ Endpoint P 12 q) ↔
      Member P (2*n) p ∧ (Member P (2*n-12) p ∨ Member P (2*n+12) p) := by
  constructor
  · rintro ⟨q,eq,hq,h|h⟩
    · exact ⟨⟨q,hq,eq⟩,Or.inr ⟨q+12,h,by omega⟩⟩
    · have ge : 12≤q := by
        by_cases hh : 12≤q
        · exact hh
        · exact False.elim (h0 ((show q-12=0 by omega) ▸ h))
      exact ⟨⟨q,hq,eq⟩,Or.inl ⟨q-12,h,by omega⟩⟩
  · rintro ⟨⟨q,hq,eq⟩,⟨b,hb,eb⟩|⟨b,hb,eb⟩⟩
    · exact ⟨q,eq,hq,Or.inr ((show b=q-12 by omega) ▸ hb)⟩
    · exact ⟨q,eq,hq,Or.inl ((show b=q+12 by omega) ▸ hb)⟩

theorem residual_intersection {P : Nat → Prop} (h0 : ¬P 0) {n : Nat} (hr : Residual P n) :
    Mixed P (2*n) ↔ ∃ p, Pure P 6 12 p ∧ Member P (2*n) p ∧
      (Member P (2*n-12) p ∨ Member P (2*n+12) p) := by
  constructor
  · intro hm
    obtain ⟨p,q,hp,hq,e⟩ := (pure_iff h0 hr).mp hm
    exact ⟨p,hp,(shared_iff h0 hr.1 p).mp ⟨q,e,hq.1⟩⟩
  · rintro ⟨p,hp,hs⟩
    obtain ⟨q,e,hq⟩ := (shared_iff h0 hr.1 p).mpr hs
    exact (mixed_iff P h0 _).mp ⟨p,q,hp.1,hq,e⟩

def TripleAt (P : Nat → Prop) (n : Nat) := ∃ a b,
  Lower P 12 a ∧ P (a+6) ∧ Lower P 12 b ∧ (a+b+6=2*n ∨ a+b+18=2*n)

def MidCenter (P : Nat → Prop) (T : Nat) := ∃ a b,
  Lower P 12 a ∧ P (a+6) ∧ Lower P 12 b ∧ (a+12≤b ∨ b+12≤a) ∧ a+b+12=T

theorem genuine {P : Nat → Prop} {T} (h : MidCenter P T) : Nearby P 12 T := by
  obtain ⟨a,b,la,_,lb,sep,t⟩ := h
  apply (nearby_iff P 12 T).mpr
  rcases sep with hab|hba
  · exact ⟨a,b,la,lb,hab,t.symm⟩
  · exact ⟨b,a,lb,la,hba,by omega⟩

theorem triple_mixed {P : Nat → Prop} {n} (h : TripleAt P n) : Mixed P (2*n) := by
  obtain ⟨a,b,ha,mid,hb,eq⟩ := h
  refine ⟨a,b,⟨ha.1,mid⟩,hb,?_⟩
  omega

private theorem ends {P : Nat → Prop} {a} (h : Lower P 12 a) :
    Endpoint P 12 a ∧ Endpoint P 12 (a+12) :=
  ⟨⟨h.1,Or.inl h.2⟩,⟨h.2,Or.inr (by simpa using h.1)⟩⟩

theorem neighbor_exclusion {P : Nat → Prop} (h0 : ¬P 0) {n} (hn : 300<n)
    (h : TripleAt P n) : ¬Residual P (n-3) ∧ ¬Residual P (n+3) := by
  obtain ⟨a,b,la,_,lb,t⟩ := h
  have bridge {k u v} (hu : Endpoint P 12 u) (hv : Endpoint P 12 v) (eq : u+v=2*k) :
      ¬Residual P k := by
    intro hr
    exact ((exact_cover P h0 12 _).mp ⟨u,v,hu,hv,eq⟩).elim hr.2.2.1 hr.2.2.2.2
  obtain ⟨a₀,a₁⟩ := ends la
  obtain ⟨b₀,b₁⟩ := ends lb
  rcases t with t|t
  · exact ⟨bridge a₀ b₀ (by omega),bridge a₁ b₀ (by omega)⟩
  · exact ⟨bridge a₀ b₁ (by omega),bridge a₁ b₁ (by omega)⟩

private theorem no_coincide {P : Nat → Prop} (h0 : ¬P 0) {n a b}
    (hr : Residual P n) (la : Lower P 12 a) (mid : P (a+6)) (lb : Lower P 12 b)
    (t : a+b+6=2*n ∨ a+b+18=2*n) (cases' : b=a ∨ b=a+6 ∨ b+6=a) : False := by
  obtain ⟨b₀,b₁⟩ := ends lb
  have ep6 : Endpoint P 6 (a+6) := ⟨mid,Or.inr (by simpa using la.1)⟩
  have forbid {d q} (dcase : d=6 ∨ d=12) (l : Endpoint P d (a+6))
      (r : Endpoint P d q) (eq : a+6+q=2*n) : False := by
    have hom := (exact_cover P h0 d _).mp ⟨a+6,q,l,r,eq⟩
    rcases dcase with h|h <;> subst d
    · exact hom.elim hr.2.1 hr.2.2.2.1
    · exact hom.elim hr.2.2.1 hr.2.2.2.2
  rcases cases' with same|right|left
  · subst b
    have ea : Endpoint P 6 a := ⟨la.1,Or.inl mid⟩
    have eb : Endpoint P 6 (a+12) := ⟨la.2,Or.inr (by simpa using mid)⟩
    rcases t with t|t
    · exact forbid (.inl rfl) ep6 ea (by omega)
    · exact forbid (.inl rfl) ep6 eb (by omega)
  · have l : Endpoint P 12 (a+6) := right ▸ b₀
    rcases t with t|t
    · exact forbid (.inr rfl) l b₀ (by omega)
    · exact forbid (.inr rfl) l b₁ (by omega)
  · have l : Endpoint P 12 (a+6) := (show b+12=a+6 by omega) ▸ b₁
    rcases t with t|t
    · exact forbid (.inr rfl) l b₀ (by omega)
    · exact forbid (.inr rfl) l b₁ (by omega)

private theorem separated {P : Nat → Prop} (h0 : ¬P 0) {n a b}
    (hr : Residual P n) (phase : n%3≠0)
    (classes : ∀ t, Lower P 12 t → t%6=1 ∨ t%6=5)
    (la : Lower P 12 a) (mid : P (a+6)) (lb : Lower P 12 b)
    (t : a+b+6=2*n ∨ a+b+18=2*n) : a+12≤b ∨ b+12≤a := by
  by_cases sep : a+12≤b ∨ b+12≤a
  · exact sep
  have cases' : b=a ∨ b=a+6 ∨ b+6=a := by
    rcases classes a la with aa|aa <;> rcases classes b lb with bb|bb <;> omega
  exact (no_coincide h0 hr la mid lb t cases').elim

theorem triple_iff_midcenter {P : Nat → Prop} (h0 : ¬P 0) {n}
    (hr : Residual P n) (phase : n%3≠0)
    (classes : ∀ t, Lower P 12 t → t%6=1 ∨ t%6=5) :
    TripleAt P n ↔ MidCenter P (2*(n-3)) ∨ MidCenter P (2*(n+3)) := by
  have hn := hr.1
  constructor
  · rintro ⟨a,b,la,mid,lb,t⟩
    have sep := separated h0 hr phase classes la mid lb t
    rcases t with h|h
    · exact Or.inr ⟨a,b,la,mid,lb,sep,by omega⟩
    · exact Or.inl ⟨a,b,la,mid,lb,sep,by omega⟩
  · rintro (⟨a,b,la,mid,lb,_,h⟩|⟨a,b,la,mid,lb,_,h⟩)
    · exact ⟨a,b,la,mid,lb,Or.inr (by omega)⟩
    · exact ⟨a,b,la,mid,lb,Or.inl (by omega)⟩

-- Near overlaps have signed gap ±2, ±4, ±8 or ±10 after excluding coincidences.
theorem close_offsets {P : Nat → Prop} (h0 : ¬P 0) {n a b}
    (hr : Residual P n) (la : Lower P 12 a) (mid : P (a+6)) (lb : Lower P 12 b)
    (odd : ∀ t, Lower P 12 t → t%2=1) (t : a+b+6=2*n ∨ a+b+18=2*n)
    (overlap : ¬ (a+12≤b ∨ b+12≤a)) :
    b+10=a ∨ b+8=a ∨ b+4=a ∨ b+2=a ∨ b=a+2 ∨ b=a+4 ∨ b=a+8 ∨ b=a+10 := by
  have h := no_coincide h0 hr la mid lb t
  have h₀ : b≠a := fun x => h (.inl x)
  have h₁ : b≠a+6 := fun x => h (.inr (.inl x))
  have h₂ : b+6≠a := fun x => h (.inr (.inr x))
  have oa := odd a la
  have ob := odd b lb
  omega

theorem ten_midcenter {P : Nat → Prop} (h0 : ¬P 0) {n}
    (hr : Residual P n) (phase : n%10=0)
    (odd : ∀ t, Lower P 12 t → t%2=1)
    (five : ∀ v, 5<v → P v → v%5≠0)
    (tr : TripleAt P n) : MidCenter P (2*(n-3)) ∨ MidCenter P (2*(n+3)) := by
  obtain ⟨a,b,la,mid,lb,t⟩ := tr
  have hn := hr.1
  have sep : a+12≤b ∨ b+12≤a := by
    by_cases h : a+12≤b ∨ b+12≤a
    · exact h
    obtain d := close_offsets h0 hr la mid lb odd t h
    have f₀ := five a (by omega) la.1
    have f₁ := five (a+6) (by omega) mid
    have f₂ := five (a+12) (by omega) la.2
    have f₃ := five b (by omega) lb.1
    have f₄ := five (b+12) (by omega) lb.2
    have oa := odd a la
    rcases d with d|d|d|d|d|d|d|d <;> rcases t with t|t <;> omega
  rcases t with t|t
  · exact Or.inr ⟨a,b,la,mid,lb,sep,by omega⟩
  · exact Or.inl ⟨a,b,la,mid,lb,sep,by omega⟩

def DoubletWitness (P : Nat → Prop) (n : Nat) := ∃ p q,
  Pure P 6 12 p ∧ ¬(P (p-6) ∧ P (p+6)) ∧ Pure P 12 6 q ∧ p+q=2*n

theorem split_witness {P : Nat → Prop} (h0 : ¬P 0) {n} (hr : Residual P n) :
    Mixed P (2*n) ↔ DoubletWitness P n ∨ TripleAt P n := by
  constructor
  · intro h
    obtain ⟨p,q,hp,hq,eq⟩ := (pure_iff h0 hr).mp h
    by_cases tr : P (p-6) ∧ P (p+6)
    · have ge : 6≤p := by
        by_cases l : 6≤p
        · exact l
        · exact False.elim (h0 ((show p-6=0 by omega) ▸ tr.1))
      obtain ⟨b,lb,hb⟩ := (endpoint_iff P h0 12 q).mp hq.1
      exact Or.inr ⟨p-6,b,⟨tr.1,(show p+6=p-6+12 by omega) ▸ tr.2⟩,
        (show p=p-6+6 by omega) ▸ hp.1.1,lb,by omega⟩
    · exact Or.inl ⟨p,q,hp,tr,hq,eq⟩
  · rintro (⟨p,q,hp,_,hq,eq⟩|h)
    · exact (mixed_iff P h0 _).mp ⟨p,q,hp.1,hq.1,eq⟩
    · exact triple_mixed h

theorem adjacent_residual {P : Nat → Prop} (h0 : ¬P 0) {n} (hr : Residual P n)
    (adj : Residual P (n-3) ∨ Residual P (n+3)) :
    Mixed P (2*n) ↔ DoubletWitness P n := by
  rw [split_witness h0 hr]
  constructor
  · rintro (h|h)
    · exact h
    · obtain ⟨l,r⟩ := neighbor_exclusion h0 hr.1 h
      exact False.elim (adj.elim l r)
  · exact Or.inl

def Clean (P : Nat → Prop) (T : Nat) := ∃ a b,
  Pure P 6 12 a ∧ Pure P 6 12 (a+6) ∧ Pure P 12 6 b ∧ Pure P 12 6 (b+12) ∧
  (T=a+b ∨ T=a+b+6 ∨ T=a+b+12 ∨ T=a+b+18)

private theorem purify {P : Nat → Prop} (h0 : ¬P 0) {k x y}
    (h : Residual P k) (l : Endpoint P 6 x) (r : Endpoint P 12 y) (t : x+y=2*k) :
    Pure P 6 12 x ∧ Pure P 12 6 y := by
  exact ⟨⟨l,fun a => ((exact_cover P h0 12 _).mp ⟨x,y,a,r,t⟩).elim h.2.2.1 h.2.2.2.2⟩,
         ⟨r,fun a => ((exact_cover P h0 6 _).mp ⟨x,y,l,a,t⟩).elim h.2.1 h.2.2.2.1⟩⟩

theorem clean_core {P : Nat → Prop} (h0 : ¬P 0) {n} (h : Residual P n)
    (l₃ : Residual P (n-3)) (r₃ : Residual P (n+3))
    (l₆ : Residual P (n-6)) (r₆ : Residual P (n+6)) :
    Mixed P (2*n) ↔ Clean P (2*n) := by
  constructor
  · rintro ⟨a,b,la,lb,ht⟩
    have hn := h.1
    obtain ⟨b₀,b₁⟩ := ends lb
    have a₀ : Endpoint P 6 a := ⟨la.1,Or.inl la.2⟩
    have a₁ : Endpoint P 6 (a+6) := ⟨la.2,Or.inr (by simpa using la.1)⟩
    have pair {x y} (l : Endpoint P 6 x) (r : Endpoint P 12 y)
        (t : x+y=2*n ∨ x+y=2*n+6 ∨ x+y+6=2*n ∨ x+y=2*n+12 ∨ x+y+12=2*n) :
        Pure P 6 12 x ∧ Pure P 12 6 y := by
      rcases t with e|e|e|e|e
      · exact purify h0 h l r e
      · exact purify h0 r₃ l r (by omega)
      · exact purify h0 l₃ l r (by omega)
      · exact purify h0 r₆ l r (by omega)
      · exact purify h0 l₆ l r (by omega)
    refine ⟨a,b,?_,?_,?_,?_,ht⟩ <;> rcases ht with t|t|t|t <;>
      first | exact (pair a₀ b₀ (by omega)).1 | exact (pair a₀ b₁ (by omega)).1 |
            exact (pair a₁ b₀ (by omega)).1 | exact (pair a₁ b₁ (by omega)).1 |
            exact (pair a₀ b₀ (by omega)).2 | exact (pair a₁ b₀ (by omega)).2 |
            exact (pair a₀ b₁ (by omega)).2 | exact (pair a₁ b₁ (by omega)).2
  · rintro ⟨a,b,ha,ha',hb,hb',ht⟩
    exact ⟨a,b,⟨ha.1.1,ha'.1.1⟩,⟨hb.1.1,hb'.1.1⟩,ht⟩

#print axioms close_offsets
#print axioms ten_midcenter
#print axioms split_witness
#print axioms adjacent_residual
#print axioms clean_core
#print axioms shared_iff
#print axioms residual_intersection
#print axioms genuine
#print axioms triple_mixed
#print axioms neighbor_exclusion
#print axioms triple_iff_midcenter
end A240712.Round27
