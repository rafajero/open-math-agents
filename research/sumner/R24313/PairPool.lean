import Glue
namespace SumnerLowDegree.Run
open Finset Triple Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop)

noncomputable def due (P : Finset V) (x y : V) := if y ∈ P then 0 else mark R P x y y

noncomputable def fee (P : Finset V) (x y : V) := due R P x y + due R P y x

theorem pool (T : Tour R) (S : Finset V) (k : ℕ) (hk : k ≤ S.card) :
    ∃ P ⊆ S, P.card=k ∧
    (k+1)*(∑ x ∈ S, ∑ y ∈ S, fee R P x y) ≤ 2*(S.card-k-1)*(S.card-k) := by
  classical
  let H := S.powersetCard k
  let D (P : Finset V) := ∑ x ∈ S, ∑ y ∈ S, due R P x y
  have eq (P : Finset V) : (∑ x ∈ S, ∑ y ∈ S, fee R P x y) = 2*D P := by
    have e : (∑ x ∈ S, ∑ y ∈ S, due R P y x) = D P := sum_comm
    simp only [fee,sum_add_distrib,e,two_mul]
    rfl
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
    _ = 2*(H.card*D P)*(k+1) := by ac_rfl
    _ ≤ 2*((S.card-k-1)*S.card.choose (k+1))*(k+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (lower.trans cap))
    _ = 2*(S.card-k-1)*(S.card.choose (k+1)*(k+1)) := by ac_rfl
    _ = _ := by rw [Nat.choose_succ_right_eq,ch]; ac_rfl

def SupplyAt (S : Finset V) (a : ℕ) (A : Finset V → V → Prop) : Prop :=
  ∀ U ⊆ S, 2*a-2 ≤ U.card → ∃ X ⊆ U, X.card=a ∧ ∃ x ∈ X, A X x

def ForkIn (B C : Finset V → V → Prop) (b c : ℕ) (S : Finset V) (p : V) :=
  ∃ Y ⊆ S, ∃ Z ⊆ S, Y.card=b ∧ Z.card=c ∧ Disjoint Y Z ∧ p ∉ Y ∧ p ∉ Z ∧
    ∃ x ∈ Y, ∃ y ∈ Z, B Y x ∧ C Z y ∧ R p x ∧ R p y

set_option maxHeartbeats 1100000 in
theorem source (T : Tour R) {S U : Finset V} (us : U ⊆ S) {b c k : ℕ}
    {B C : Finset V → V → Prop} (sb : SupplyAt S b B) (sc : SupplyAt S c C)
    (room : 2*b-2+k ≤ U.card) (more : b+(2*c-2)+k ≤ U.card)
    (avg : 2*(U.card-k-1)*(U.card-k) < (k+1)*((U.card-k-(2*b-2)+1)*(U.card-k-b-(2*c-2)+1))) :
    ∃ p ∈ U, ForkIn R B C b c U p := by
  classical
  obtain ⟨P,pu,pc,cap⟩ := pool R T U k (by omega)
  let f := fun x => ∑ y ∈ U, fee R P x y
  let h := U.card-k-b-(2*c-2)
  let E := U.filter fun x => h < f x
  have cheap : E.card ≤ U.card-k-(2*b-2) := heavy f h _ (Nat.lt_of_mul_lt_mul_left (cap.trans_lt avg))
  have free := diff_room (U \ P) E
  rw [card_sdiff_of_subset pu] at free
  obtain ⟨Y,ys,yc,x,hx,bx⟩ := sb ((U \ P) \ E) (sdiff_subset.trans (sdiff_subset.trans us)) (by omega)
  obtain ⟨a,ne⟩ := mem_sdiff.mp (ys hx)
  obtain ⟨xu,xp⟩ := mem_sdiff.mp a
  have lo : f x ≤ h := le_of_not_gt fun g => ne (mem_filter.mpr ⟨xu,g⟩)
  let F := U.filter fun y => 0 < fee R P x y
  have fc : F.card ≤ h := heavy (fee R P x) 0 _ (by simp only [zero_add,mul_one]; exact Nat.lt_succ_of_le lo)
  have zroom := diff_room ((U \ P) \ Y) F
  have q := diff_room (U \ P) Y
  rw [card_sdiff_of_subset pu] at q
  obtain ⟨Z,zs,zc,y,hy,cy⟩ := sc (((U \ P) \ Y) \ F)
    (sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans us))) (by unfold h at fc; omega)
  have ys' : Y ⊆ U \ P := ys.trans sdiff_subset
  have zs' : Z ⊆ U \ P := zs.trans (sdiff_subset.trans sdiff_subset)
  have yz : Disjoint Y Z := disjoint_left.mpr fun _ i j =>
    (mem_sdiff.mp (mem_sdiff.mp (zs j)).1).2 i
  have xy : x ≠ y := fun e => disjoint_left.mp yz hx (e.symm ▸ hy)
  obtain ⟨yu,yp⟩ := mem_sdiff.mp (zs' hy)
  have z : ¬ 0 < fee R P x y := fun g => (mem_sdiff.mp (zs hy)).2 (mem_filter.mpr ⟨yu,g⟩)
  have common : ∃ p ∈ P, R p x ∧ R p y := by
    by_contra e
    simp only [fee,due,if_neg xp,if_neg yp] at z
    unfold mark at z
    by_cases r : R x y
    · rw [if_pos (show lone R P x y y from ⟨xp,r,r,by
        rintro ⟨p,hp,i,j,_⟩; exact e ⟨p,hp,i,j⟩⟩)] at z
      omega
    have r' := (T.2 y x xy.symm).mpr r
    rw [if_pos (show lone R P y x x from ⟨yp,r',r',by
      rintro ⟨p,hp,i,j,_⟩; exact e ⟨p,hp,j,i⟩⟩)] at z
    omega
  obtain ⟨p,hp,u,v⟩ := common
  exact ⟨p,pu hp,Y,ys'.trans sdiff_subset,Z,zs'.trans sdiff_subset,yc,zc,yz,
    fun e => (mem_sdiff.mp (ys' e)).2 hp,fun e => (mem_sdiff.mp (zs' e)).2 hp,x,hx,y,hy,bx,cy,u,v⟩
#print axioms pool
#print axioms source
end SumnerLowDegree.Run
