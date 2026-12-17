import CoreIntersection
namespace E628.Trans78
open Finset E628.Block E628.Partners
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B C D E I P Q R S U X Y : Finset V} {x y v w z : V}

def Slot (C R S : Finset V) (z : V) (D : Finset V) : Prop :=
  D ⊆ C ∧ Stable G D ∧ (∀ x ∈ S, ∀ v ∈ D, ¬ G.Adj x v) ∧ rk G (R.erase z \ D) ≤ 4

theorem transversal {k : ℕ} :
    rk G (X \ D) < k ↔ ∀ B ⊆ X, Critical G B k → ∃ v ∈ B, v ∈ D := by
  constructor
  · intro lo B b c
    by_contra! no
    have s : B ⊆ X \ D := fun v l => mem_sdiff.mpr ⟨b l,no v l⟩
    exact lo.not_ge (c.1.ge.trans (rmono G s))
  · intro all
    by_contra! high
    obtain ⟨B,b,c,d⟩ := E628.CoreIntersection.extract G high
    obtain ⟨v,l,m⟩ := all B b c
    exact disjoint_left.mp d l m

theorem expands (a : Slot G C R S z D) (l : D ⊆ E) (s : E ⊆ C)
    (t : Stable G E) (q : ∀ x ∈ S, ∀ v ∈ E, ¬ G.Adj x v) :
    Slot G C R S z E := by
  refine ⟨s,t,q,le_trans (rmono G ?_) a.2.2.2⟩
  exact fun _ m => mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,fun d => (mem_sdiff.mp m).2 (l d)⟩

omit [Fintype V] in
theorem intersect (n : S.Nonempty) :
    Slot G C R S z D ↔ ∀ x ∈ S, Slot G C R {x} z D := by
  obtain ⟨v,m⟩ := n
  constructor
  · rintro ⟨a,b,c,d⟩ x h
    exact ⟨a,b,fun y l => (mem_singleton.mp l).symm ▸ c x h,d⟩
  · intro all
    obtain ⟨a,b,_,d⟩ := all v m
    exact ⟨a,b,fun x h => (all x h).2.2.1 x (mem_singleton_self x),d⟩

theorem criticalAt :
    rk G (R.erase z \ D) ≤ 4 ↔
      ∀ B ⊆ R \ D, Critical G B 5 → z ∈ B := by
  have e : R.erase z \ D = (R \ D) \ {z} := by ext; simp; tauto
  rw [e,show ∀ n : ℕ, n ≤ 4 ↔ n < 5 from fun _ => by omega,transversal]
  simp

#print axioms transversal
#print axioms expands
#print axioms intersect
#print axioms criticalAt
end E628.Trans78
