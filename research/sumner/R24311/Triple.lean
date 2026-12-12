import Frontier
open Finset
namespace SumnerLowDegree.Triple
variable {V : Type} [DecidableEq V] (R : V → V → Prop)

def lone (P : Finset V) (r x y : V) : Prop :=
  r ∉ P ∧ R r x ∧ R r y ∧ ¬ ∃ z ∈ P, R z r ∧ R z x ∧ R z y

noncomputable def mark (P : Finset V) (r x y : V) : ℕ := by
  classical
  exact if lone R P r x y then 1 else 0

theorem insert_bound (T : Degrees.Tour R) (S : Finset V) (k : ℕ) (x y : V) :
    ∑ P ∈ S.powersetCard k, ∑ r ∈ S, mark R P r x y ≤ S.card.choose (k+1) := by
  classical
  let f (P : Finset V) := S.filter (fun r => lone R P r x y)
  have eq (P : Finset V) : (∑ r ∈ S, mark R P r x y) = (f P).card := by
    simp only [f,card_filter,mark]
  simp_rw [eq]
  rw [← card_sigma,← card_powersetCard]
  apply card_le_card_of_injOn (fun p => insert p.2 p.1)
  · rintro ⟨P,r⟩ h
    obtain ⟨p,q⟩ := mem_sigma.mp h
    obtain ⟨sub,c⟩ := mem_powersetCard.mp p
    obtain ⟨m,a⟩ := mem_filter.mp q
    exact mem_powersetCard.mpr ⟨insert_subset m sub,by rw [card_insert_of_notMem a.1,c]⟩
  · rintro ⟨P,r⟩ h ⟨Q,s⟩ g e
    have a : lone R P r x y := (mem_filter.mp (mem_sigma.mp h).2).2
    have b : lone R Q s x y := (mem_filter.mp (mem_sigma.mp g).2).2
    change insert r P = insert s Q at e
    have rs : r=s := by
      by_contra ne
      have rq : r ∈ Q := (mem_insert.mp (e ▸ mem_insert_self r P : r ∈ insert s Q)).resolve_left ne
      have sp : s ∈ P := (mem_insert.mp (e.symm ▸ mem_insert_self s Q : s ∈ insert r P)).resolve_left (Ne.symm ne)
      have nrs : ¬R r s := fun u => b.2.2.2 ⟨r,rq,u,a.2.1,a.2.2.1⟩
      exact a.2.2.2 ⟨s,sp,(T.2 s r (Ne.symm ne)).mpr nrs,b.2.1,b.2.2.1⟩
    subst s
    have t := congrArg (fun U : Finset V => U.erase r) e
    simp only [erase_insert a.1,erase_insert b.1] at t
    subst Q
    rfl

noncomputable def cost (P : Finset V) (r x y : V) :=
  mark R P r x y + mark R P x r y + mark R P y r x

theorem reserve (T : Degrees.Tour R) (S : Finset V) (k : ℕ) (hk : k ≤ S.card) :
    ∃ P ⊆ S, P.card=k ∧
    (k+1)*(∑ r ∈ S, ∑ x ∈ S, ∑ y ∈ S, cost R P r x y) ≤
      3*S.card*S.card*(S.card-k) := by
  classical
  let H := S.powersetCard k
  let D (P : Finset V) := ∑ r ∈ S, ∑ x ∈ S, ∑ y ∈ S, mark R P r x y
  have eq (P : Finset V) : (∑ r ∈ S, ∑ x ∈ S, ∑ y ∈ S, cost R P r x y) = 3*D P := by
    have e : (∑ r ∈ S, ∑ x ∈ S, ∑ y ∈ S, mark R P x r y) = D P := sum_comm
    have t (r : V) : (∑ x ∈ S, ∑ y ∈ S, mark R P y r x) = ∑ y ∈ S, ∑ x ∈ S, mark R P y r x := sum_comm
    have g : (∑ r ∈ S, ∑ x ∈ S, ∑ y ∈ S, mark R P y r x) = D P := by
      simp_rw [t]
      exact sum_comm
    simp only [cost,sum_add_distrib,e,g]
    unfold D
    omega
  have cap : (∑ P ∈ H, D P) ≤ S.card*(S.card*S.card.choose (k+1)) := by
    unfold D
    rw [sum_comm]
    have rot (r : V) : (∑ P ∈ H, ∑ x ∈ S, ∑ y ∈ S, mark R P r x y) =
        ∑ x ∈ S, ∑ y ∈ S, ∑ P ∈ H, mark R P r x y := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    simp_rw [rot]
    rw [sum_comm]
    apply sum_le_card_nsmul
    intro x _
    rw [sum_comm]
    apply sum_le_card_nsmul
    intro y _
    rw [sum_comm]
    exact insert_bound R T S k x y
  have ch : H.card=S.card.choose k := card_powersetCard _ _
  have pos : 0<H.card := ch.symm ▸ Nat.choose_pos hk
  obtain ⟨P,hp,lo⟩ := exists_min_image H D (card_pos.mp pos)
  obtain ⟨a,b⟩ := mem_powersetCard.mp hp
  refine ⟨P,a,b,?_⟩
  rw [eq]
  have lower := sum_le_sum lo
  rw [sum_const,smul_eq_mul] at lower
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = 3*(H.card*D P)*(k+1) := by ac_rfl
    _ ≤ 3*(S.card*(S.card*S.card.choose (k+1)))*(k+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (lower.trans cap))
    _ = 3*S.card*S.card*(S.card.choose (k+1)*(k+1)) := by ac_rfl
    _ = _ := by rw [Nat.choose_succ_right_eq,ch]; ac_rfl

#print axioms insert_bound
#print axioms reserve
end SumnerLowDegree.Triple
