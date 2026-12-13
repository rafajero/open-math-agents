import Return
open Finset
namespace SumnerLowDegree.Recycle
open Run Triple Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop)

noncomputable def price (S P : Finset V) (x : V) :=
  8*(∑ y ∈ S, due R P x y) + ∑ y ∈ S, due R P y x

theorem bound (T : Tour R) (S : Finset V) (k : ℕ) :
    ∑ P ∈ S.powersetCard k, ∑ x ∈ S \ P, price R S P x ≤
      (S.powersetCard (k+1)).card * (9*(S.card-k-1)) := by
  classical
  let H := S.powersetCard k
  let D (P : Finset V) := ∑ x ∈ S, ∑ y ∈ S, due R P x y
  have cap : (∑ P ∈ H, D P) ≤ (S.card-k-1)*S.card.choose (k+1) := by
    unfold D
    conv_lhs => arg 2; ext; rw [sum_comm]
    rw [sum_comm]
    have ar : (S.card-k-1)*S.card.choose (k+1) = S.card*(S.card-1).choose (k+1) := by
      cases S.card with
      | zero => simp
      | succ n =>
        rw [Nat.succ_sub_one,Nat.mul_comm (n+1),Nat.choose_mul_succ_eq,Nat.mul_comm]
        congr 1
    rw [ar]
    apply sum_le_card_nsmul
    intro x hx
    have sub : (S.erase x).powersetCard k ⊆ H := fun P h =>
      mem_powersetCard.mpr ⟨(mem_powersetCard.mp h).1.trans (erase_subset _ _),(mem_powersetCard.mp h).2⟩
    have kill (P : Finset V) (hp : P ∈ H) (e : P ∉ (S.erase x).powersetCard k) :
        ∑ r ∈ S, due R P r x = 0 := by
      obtain ⟨a,b⟩ := mem_powersetCard.mp hp
      have xp : x ∈ P := by
        by_contra g
        exact e (mem_powersetCard.mpr ⟨fun z hz => mem_erase.mpr
          ⟨fun eq => g (eq ▸ hz),a hz⟩,b⟩)
      simp [due,xp]
    rw [← sum_subset sub kill,← card_erase_of_mem hx]
    apply le_trans _ (insert_bound R T (S.erase x) k x x)
    apply sum_le_sum
    intro P hP
    have xp : x ∉ P := fun g => (mem_erase.mp ((mem_powersetCard.mp hP).1 g)).1 rfl
    simp only [due,if_neg xp]
    apply le_of_eq
    symm
    apply sum_subset (erase_subset _ _)
    intro z hz zr
    have q : z=x := by by_contra n; exact zr (mem_erase.mpr ⟨n,hz⟩)
    subst z
    classical
    simp [mark,lone,T.1]
  have w (P : Finset V) : (∑ x ∈ S \ P, price R S P x) ≤ 9*D P := by
    apply le_trans (sum_le_sum_of_subset (f:=price R S P) sdiff_subset)
    have e : (∑ x ∈ S, ∑ y ∈ S, due R P y x) = D P := sum_comm
    simp only [price,sum_add_distrib, ← mul_sum,e]
    unfold D
    omega
  apply le_trans (sum_le_sum (s:=H) fun P _ => w P)
  rw [← mul_sum,card_powersetCard]
  exact (Nat.mul_le_mul_left 9 cap).trans (le_of_eq (by ac_rfl))

theorem estimate (T : Tour R) (S : Finset V) (k h l : ℕ)
    (J : Finset V → Finset V) (sub : ∀ P, J P ⊆ S \ P)
    (exp : ∀ P, ∀ x ∈ J P, h+8*(back R P x).card ≤ price R S P x) :
    (∑ P ∈ S.powersetCard k, (J P).card) * (h+8*l-8) ≤
      (S.powersetCard (k+1)).card * (9*(S.card-k-1)+4*(l*(l+1))) := by
  classical
  let H := S.powersetCard k
  let G := S.powersetCard (k+1)
  let val (P : Finset V) (x : V) := if x ∈ J P then h+8*(back R P x).card else 0
  have top : (∑ P ∈ H, ∑ x ∈ S \ P, val P x) ≤ G.card*(9*(S.card-k-1)) := by
    apply le_trans _ (bound R T S k)
    apply sum_le_sum
    intro P _
    apply sum_le_sum
    intro x _
    dsimp [val]
    split
    · exact exp P x ‹_›
    exact Nat.zero_le _
  let D (Q : Finset V) := Q.filter fun x => x ∈ J (Q.erase x)
  have cnt : (∑ P ∈ H, (J P).card) = ∑ Q ∈ G, (D Q).card := by
    have eq (P : Finset V) : J P = (S \ P).filter fun x => x ∈ J P := by
      ext x; simp only [mem_filter]; exact ⟨fun a => ⟨sub P a,a⟩,And.right⟩
    have j (P : Finset V) : (J P).card = ∑ x ∈ S \ P, if x ∈ J P then 1 else 0 := by
      rw [← card_filter,← eq]
    simp_rw [j]
    exact (exchange S k (fun P x => if x ∈ J P then 1 else 0)).trans
      (sum_congr rfl fun Q _ => (card_filter _ _).symm)
  unfold H at top
  rw [exchange S k val] at top
  have each (Q : Finset V) (_ : Q ∈ G) :
      (D Q).card*(h+8*l-8) ≤ (∑ x ∈ Q, val (Q.erase x) x) + 4*(l*(l+1)) := by
    have v := refund R T Q (D Q) (filter_subset _ _) l
    have z : (∑ x ∈ Q, val (Q.erase x) x) =
        (D Q).card*h + 8*(∑ x ∈ D Q, (back R (Q.erase x) x).card) := by
      unfold val
      rw [← sum_filter,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum]
    rw [z,Nat.mul_sub,Nat.mul_add,show (D Q).card*(8*l)=8*(l*(D Q).card) by ac_rfl]
    rw [Nat.mul_assoc 2 l] at v
    omega
  have e := sum_le_sum each
  rw [← sum_mul,sum_add_distrib,sum_const,smul_eq_mul] at e
  rw [cnt,Nat.mul_add]
  exact e.trans (Nat.add_le_add_right top _)

def Test (m b c k l : ℕ) := 2*b-2+k ≤ m ∧ b+(2*c-2)+k+2 ≤ m ∧
  (m-k)*(9*(m-k-1)+4*(l*(l+1))) <
    (k+1)*((m-k-(2*b-2)+1)*(8*(m-k-b-(2*c-2))-9+8*l-8))

theorem choose (T : Tour R) {S : Finset V} {b c k l : ℕ}
    (test : Test S.card b c k l) :
    ∃ P ⊆ S, P.card=k ∧ 2*b-2 ≤ ((S \ P).filter fun x =>
      price R S P x < 8*(S.card-k-b-(2*c-2))-9+8*(back R P x).card).card := by
  classical
  obtain ⟨room,more,avg⟩ := test
  let h := 8*(S.card-k-b-(2*c-2))-9
  let J (P : Finset V) := (S \ P).filter fun x => h+8*(back R P x).card ≤ price R S P x
  let H := S.powersetCard k
  by_contra! no
  have big (P : Finset V) (hp : P ∈ H) : S.card-k-(2*b-2)+1 ≤ (J P).card := by
    obtain ⟨s,e⟩ := mem_powersetCard.mp hp
    have a := no P s e
    have u := card_filter_add_card_filter_not (s:=S \ P)
      (p:=fun x => h+8*(back R P x).card ≤ price R S P x)
    simp only [not_le,card_sdiff_of_subset s,e] at u
    unfold J h at *
    omega
  have z := sum_le_sum big
  rw [sum_const,smul_eq_mul] at z
  have eq := estimate R T S k h l J (fun P => filter_subset _ _) (fun P _ i => (mem_filter.mp i).2)
  have q := Nat.mul_le_mul_right (k+1) ((Nat.mul_le_mul_right _ z).trans eq)
  rw [Nat.mul_right_comm _ _ (k+1),Nat.mul_right_comm (S.powersetCard (k+1)).card,
    card_powersetCard,card_powersetCard,Nat.choose_succ_right_eq] at q
  have pos : 0 < S.card.choose k := Nat.choose_pos (by omega)
  unfold h at q
  apply absurd (Nat.mul_lt_mul_of_pos_left avg pos)
  apply not_lt_of_ge
  exact le_trans (le_of_eq (by ac_rfl : _ = (S.card.choose k*(S.card-k-(2*b-2)+1)*(k+1))*(8*(S.card-k-b-(2*c-2))-9+8*l-8))) (q.trans (le_of_eq (by ac_rfl)))

#print axioms bound
#print axioms estimate
#print axioms choose
end SumnerLowDegree.Recycle
