import Std
namespace A240712.Round99002
/-- P is instantiated by primality; allowing either orientation matters. -/
def near (P : Nat → Prop) (g a : Nat) : Prop :=
  ∃ v, P v ∧ (v = a+g ∨ a = v+g)
def absent (P : Nat → Prop) (s g : Nat) : Prop :=
  ∀ a p, a+p=s → P a → P p → near P g a → near P g p → False

theorem excludeNeighbor (P : Nat → Prop) (s g a p : Nat)
    (h : absent P s g) (hs : a+p=s) (ha : P a)
    (na : near P g a) (np : near P g p) : ¬ P p :=
  fun hp => h a p hs ha hp na np

theorem separated (P : Nat → Prop) (s g a b p q : Nat)
    (h : absent P s g) (ha : P a) (hb : P b) (hp : P p) (hq : P q)
    (hs : a+p=s) (ht : b+q=s) : b ≠ a+g := by
  intro he
  have eq : p=q+g := by omega
  exact h a p hs ha hp ⟨b,hb,Or.inl he⟩ ⟨q,hq,Or.inr eq⟩

/-- Each greedy block in a residue class has diameter at most 12;
the simultaneous exclusions cap its number of hits by one. -/
theorem block_count (xs : List Nat) (h : ∀ v ∈ xs, v ≤ 1) :
    xs.sum ≤ xs.length := by
  induction xs with
  | nil => decide
  | cons v vs ih =>
    have hv := h v (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp; omega

theorem removed_lower (K L R J : Nat) (split : K=L+R) (bound : L≤J) :
    K-J ≤ R := by omega
#print axioms excludeNeighbor
#print axioms separated
#print axioms block_count
#print axioms removed_lower
end A240712.Round99002

namespace A240712.Round99002
/-- Abstract obstruction to deriving a mixed pair from the two exclusions
alone. P is a finite predicate, not the primality predicate. -/
private def toy (x : Nat) : Prop := x=1009 ∨ x=1021 ∨ x=1031
theorem exclusions_alone :
    absent toy 2040 6 ∧ absent toy 2040 12 ∧
    (toy 1009 ∧ toy 1031 ∧ near toy 12 1009) ∧
    ¬ (∃ a p, a+p=2040 ∧ toy a ∧ toy p ∧ near toy 12 a ∧ near toy 6 p) := by
  have no6 (x : Nat) (hx : toy x) : ¬ near toy 6 x := by
    rintro ⟨v,hv,he⟩
    unfold toy at hx hv
    omega
  have no12 : absent toy 2040 12 := by
    rintro a p hs ha hp ⟨v,hv,hv'⟩ ⟨w,hw,hw'⟩
    unfold toy at ha hp hv hw
    omega
  refine ⟨fun a _ _ ha _ na _ => no6 a ha na, no12, ⟨Or.inl rfl, Or.inr (Or.inr rfl), ⟨1021, Or.inr (Or.inl rfl), Or.inl rfl⟩⟩, ?_⟩
  rintro ⟨a,p,_,_,hp,_,np⟩
  exact no6 p hp np
#print axioms exclusions_alone
end A240712.Round99002
