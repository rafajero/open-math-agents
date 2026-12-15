import AUFit

namespace BurrP1.Twin.Spine.Secure
open Finset SimpleGraph Wide Tier
open scoped Classical
variable {V : Type} [Fintype V] {c d a : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {r : Fin c} {u : Fin d → Wide.Base c}
set_option maxHeartbeats 2300000

/-- The least loss allowed by the three simultaneous estimates. -/
def loss (r : Fin c) (a : ℕ) : Wide.Base c → ℕ :=
  Sum.elim (fun i => if i.val<r.val then (i.val-1+4-r.val)/2
    else (r.val+2*a+2*(if i.val=r.val then 0 else 1)-(2*i.val+1))/2)
    (fun _ => 1)

theorem least (r : Fin c) (a : ℕ) (v : Wide.Base c) (n : ℕ) :
    Due r a v n ↔ loss r a v ≤ n := by
  rcases v with i|v
  · simp only [Due,loss,Sum.elim_inl];split_ifs <;> omega
  simp [Due,loss]
#print axioms least

def Sorted (r : Fin c) (a : ℕ) (u : Fin d → Wide.Base c) :=
  ∀ z, loss r a (u z) ≤ (univ.filter fun j => loss r a (u j)<loss r a (u z)).card

/-- Exact criterion for feasibility of these loss bounds, not for existence of a copy. -/
theorem sorted : Pay r a u ↔ Sorted r a u := by
  constructor
  · rintro ⟨L,cost,ord⟩ z
    let C := fun j => loss r a (u j)
    have le (j) : C j ≤ L j := (least _ _ _ _).mp (cost j)
    let W := univ.filter fun j => C z ≤ C j
    obtain ⟨y,hy,mn⟩ := W.exists_min_image L ⟨z,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
    have sub : (univ.filter fun j => L j<L y) ⊆ univ.filter fun j => C j<C z := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun ge =>
        (mem_filter.mp hj).2.not_ge (mn j (mem_filter.mpr ⟨mem_univ _,ge⟩))⟩
    exact (mem_filter.mp hy).2.trans ((le y).trans ((ord y).trans (card_le_card sub)))
  exact fun ord => ⟨_,fun z => (least _ _ (u z) _).mpr le_rfl,ord⟩
#print axioms sorted

/-- A simple source-distance test, independent of the total path multiplicity. -/
def Near (r : Fin c) (u : Fin d → Wide.Base c) :=
  ∀ z i, u z=Sum.inl i → r.val ≤ i.val → 2*((c-1-i.val)/2) ≤ r.val+2*(tips u).card

theorem distance (size : r.val+a+1=c) : Allow r a u ↔ Near r u := by
  have iff (i : Fin c) (hi : r.val ≤ i.val) :
      (r.val+2*a+2*(if i.val=r.val then 0 else 1) ≤ 2*i.val+2+2*(Descent.price r i+(tips u).card))
      ↔ 2*((c-1-i.val)/2) ≤ r.val+2*(tips u).card := by
    unfold Descent.price
    split_ifs <;> omega
  exact ⟨fun h z i e l => (iff i l).mp (h z i e l),fun h z i e l => (iff i l).mpr (h z i e l)⟩
#print axioms distance

/-- If the path leaves avoid indices below r-1, the complementary Rank
    construction applies whenever we need it. -/
def Mixed (r : Fin c) (u : Fin d → Wide.Base c) :=
  (∃ z i, u z=Sum.inl i ∧ i.val+1<r.val) ∧
  (∃ z i, u z=Sum.inl i ∧ r.val≤ i.val ∧ r.val+2*(tips u).card<2*((c-1-i.val)/2))

def Range (r : Fin c) (a : ℕ) (u : Fin d → Wide.Base c) :=
  r.val≤9 ∨ min (2*(a/2)) (2*(d-(tips u).card)) ≤ r.val+2*(tips u).card ∨
  ¬ Mixed r u

theorem general (ori : ∀ x y,A x y → ¬ A y x) (act : Relay.Active A (c+1+d))
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (size : r.val+a+1=c) (hr : 3≤r.val) (first : First r u) (scope : Range r a u) :
    Trio.FitsHere A r u := by
  by_cases old : CompleteNine.Covered r u
  · exact CompleteNine.combined ori act chi old
  have big : 9≤r.val := by by_contra! h;exact old ⟨hr,first,.inl (by omega)⟩
  have arm : 2≤a := by by_contra! h;exact old ⟨hr,first,.inr (.inl (by omega))⟩
  by_cases room : 2*(d-(tips u).card)≤r.val+2*(tips u).card
  · exact fitLists ori chi size (by omega) arm (paid size (by omega) arm first
      (uniform size first (by omega)))
  by_cases near : Near r u
  · exact fitLists ori chi size (by omega) arm (paid size (by omega) arm first
      ((distance size).mpr near))
  have far : ∃ z i, u z=Sum.inl i ∧ r.val ≤ i.val ∧ r.val+2*(tips u).card<2*((c-1-i.val)/2) := by
    unfold Near at near;push Not at near;exact near
  rcases scope with nine | short | pure
  · exact (old ⟨hr,first,.inr (.inr ⟨by omega,by omega⟩)⟩).elim
  · obtain ⟨z,i,_,l,h⟩ := far;omega
  exact Tier.late A ori r u chi (by omega) (by omega) first
    (fun z i e => le_of_not_gt fun l => pure ⟨⟨z,i,e,l⟩,far⟩) (by omega)
#print axioms general
end BurrP1.Twin.Spine.Secure
