import UnionRank
import UnionCore
/- L11. Split the charges using the actual surplus at each candidate.
   In the absence of a valid central arc, extract bounds the total surplus. -/
namespace BurrP1.Twin.Eleven
open JointEdge
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
  (A : V → V → Prop) [DecidableRel A] (orient : ∀ v w, A v w → ¬ A w v)
variable {m r s t k : ℕ}
variable (Z : Finset V)

variable {i j : ℕ}
def border (m r s j : ℕ) (x : V) :=
  (out A Z x).filter fun y => m-r < (inc A Z y).card ∧ (inc A Z y).card ≤ m ∧
    r+s+j < (listAt (fun u v => A v u) Z m y).card

def Side (m r s j : ℕ) :=
  ∃ x ∈ Z, strong A Z m x ∧
    ((∃ y ∈ border A Z m r s j x, ∃ W ⊆ (border A Z m r s j x).erase y,
       W.card + (listAt A Z m x).card = r ∧ Free A (m-r+1) W) ∨
    ∃ y ∈ Z, A x y ∧
      r ≤ ((listAt A Z m x).erase y).card ∧
      (r+s+(if m < (inc A Z y).card then 0 else j)) <
        (listAt (fun u v => A v u) Z m y).card)

def Goal (m r s i j : ℕ) :=
  (∃ x ∈ Z, ∃ y ∈ Z, A x y ∧ strong A Z m x ∧ m < (inc A Z y).card ∧
    r < (solo A Z m x).card ∧ s < (solo (fun u v => A v u) Z m y).card) ∨
  Side A Z m r s j ∨ Side (fun u v => A v u) Z m s r i

def fee (m r s : ℕ) (x : V) :=
  if (listAt A Z m x).card ≤ r then listAt A Z m x
  else if m < (inc A Z x).card then
    (if (listAt A Z m x).card ≤ r+s then listAt A Z m x else ∅)
  else if (solo A Z m x).card ≤ r then solo A Z m x else ∅

noncomputable def charge (m r s i j : ℕ) (x y : V) : ℕ :=
  if strong A Z m x then
    (if y ∈ fee A Z m r s x then r+s else if y ∈ border A Z m r s j x then weight A Z (m-r) y else 0)
  else if strong (fun u v => A v u) Z m y then
    (if x ∈ fee (fun u v => A v u) Z m s r y then 0 else if x ∈ border (fun u v => A v u) Z m s r i y then r+s-weight (fun u v => A v u) Z (m-s) x else r+s)
  else r

omit [Fintype V] [DecidableEq V] in
theorem miss {x y : V} (hy : y ∈ Z) (e : A x y) (h : m < (inc A Z y).card)
    (n : y ∉ fee A Z m r s x) :
    r < (listAt A Z m x).card ∧
    (m < (inc A Z x).card → r+s < (listAt A Z m x).card) ∧
    ((inc A Z x).card ≤ m → (out A Z y).card ≤ m → r < (solo A Z m x).card) := by
  have u : y ∈ out A Z x := mem_filter.mpr ⟨hy,e⟩
  have v : y ∈ listAt A Z m x := mem_filter.mpr ⟨u,h⟩
  unfold fee at n
  split at n
  · exact (n (mem_filter.mpr ⟨u,by omega⟩)).elim
  refine ⟨by omega,?_,?_⟩
  · intro a
    by_contra! l
    rw [if_pos a,if_pos l] at n
    exact n v
  · intro a b
    by_contra! l
    rw [if_neg (not_lt.mpr a),if_pos l] at n
    exact n (mem_filter.mpr ⟨v,b⟩)

theorem paid (fail : ¬Goal A Z m r s i j) {x y : V}
    (hx : x ∈ Z) (hy : y ∈ Z) (e : A x y) :
    r+s ≤ charge A Z m r s i j x y + charge (fun u v => A v u) Z m s r j i y x := by
  let B := fun u v => A v u
  by_cases a : strong A Z m x <;> by_cases b : strong B Z m y
  · change r+s ≤ charge A Z m r s i j x y + charge B Z m s r j i y x
    unfold charge
    rw [if_pos a,if_pos b]
    by_cases u : y ∈ fee A Z m r s x
    · rw [if_pos u]; omega
    by_cases v : x ∈ fee B Z m s r y
    · rw [if_pos v]; omega
    have l := miss A Z hy e b u
    have jj := miss B Z hx e a v
    apply False.elim
    apply fail
    have drop (F : Finset V) (w : V) : F.card ≤ (F.erase w).card + 1 := by
      by_cases h : w ∈ F
      · rw [card_erase_of_mem h]; omega
      rw [erase_eq_of_notMem h]; omega
    by_cases incx : m < (inc A Z x).card
    · refine .inr (.inr ⟨y,hy,b,.inr ⟨x,hx,e,?_,?_⟩⟩)
      · have := drop (listAt B Z m y) x
        change s ≤ ((listAt B Z m y).erase x).card
        have := jj.1; omega
      · change s+r+(if m < (out A Z x).card then 0 else i) < (listAt A Z m x).card
        rw [if_pos (show m < (out A Z x).card from a),Nat.add_zero,Nat.add_comm];exact l.2.1 incx
    by_cases oy : m < (out A Z y).card
    · refine .inr (.inl ⟨x,hx,a,.inr ⟨y,hy,e,?_,?_⟩⟩)
      · have := drop (listAt A Z m x) y
        have := l.1; omega
      · rw [if_pos (show m < (inc A Z y).card from b),Nat.add_zero,Nat.add_comm];exact jj.2.1 oy
    exact .inl ⟨x,hx,y,hy,e,a,b,l.2.2 (le_of_not_gt incx) (le_of_not_gt oy),
      jj.2.2 (le_of_not_gt oy) (le_of_not_gt incx)⟩
  all_goals
    unfold B at *
    simp only [charge,a,b,if_false,if_true]; (try split_ifs) <;>
      (have eq : weight (fun u v => A u v) Z (m-r) y = weight A Z (m-r) y := rfl; omega)

include orient in
theorem high (room : r ≤ m) (fail : ¬Side A Z m r s j)
    (i : ℕ) (x : V) (xz : x ∈ Z) (hx : strong A Z m x) :
    ∑ y ∈ out A Z x, charge A Z m r s i j x y ≤
      (if m < (inc A Z x).card then r+s else r)*(r+s) := by
  let F := fee A Z m r s x
  let T := border A Z m r s j x
  have cost : ∑ y ∈ out A Z x, charge A Z m r s i j x y ≤ F.card*(r+s) + (∑ y ∈ T, weight A Z (m-r) y) := by
    have bound (y : V) (_ : y ∈ out A Z x) : charge A Z m r s i j x y ≤
        (if y ∈ F then r+s else 0) + (if y ∈ T then weight A Z (m-r) y else 0) := by
      unfold F T charge;rw [if_pos hx];split_ifs <;> omega
    apply (sum_le_sum bound).trans
    rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,smul_eq_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (card_le_card (fun _ h => (mem_filter.mp h).2)))
      (sum_le_sum_of_subset (fun _ h => (mem_filter.mp h).2))
  apply cost.trans
  by_cases n : T.Nonempty
  · obtain ⟨y,hy⟩ := n
    obtain ⟨yo,_,eq,gt⟩ := mem_filter.mp hy
    have few : (listAt A Z m x).card < r := by
      by_contra! bad
      apply fail
      obtain ⟨yz,e⟩ := mem_filter.mp yo
      refine ⟨x,xz,hx,.inr ⟨y,yz,e,?_,?_⟩⟩
      · rw [erase_eq_of_notMem (show y ∉ listAt A Z m x from
          fun h => (not_lt.mpr eq) (mem_filter.mp h).2)]
        exact bad
      split <;> omega
    have ff : F = listAt A Z m x := by unfold F fee;rw [if_pos few.le]
    have le : F.card+1 ≤ r := by rw [ff];omega
    apply le_trans _ (Nat.mul_le_mul_right (r+s) (by split <;> omega : r ≤ _))
    have ok (z : V) (hz : z ∈ T) : m-r < (inc A Z z).card ∧ weight A Z (m-r) z ≤ r := by
      obtain ⟨_,a,b,_⟩ := mem_filter.mp hz
      exact ⟨a,by unfold weight;omega⟩
    have bad : ¬∃ W ⊆ T.erase y, W.card = r-F.card ∧ Free A (m-r+1) W := by
      rintro ⟨W,ws,wc,wf⟩
      exact fail ⟨x,xz,hx,.inl ⟨y,hy,W,ws,by rw [← ff];omega,wf⟩⟩
    have sub := extract A orient Z (T.erase y) (by omega : 0 < r-F.card)
      (Nat.sub_le _ _) (fun z hz => ok z (mem_erase.mp hz).2) bad
    have bound : (∑ z ∈ T, weight A Z (m-r) z) ≤ (r-F.card)*r := by
      rw [← sum_erase_add _ _ hy]
      have e := Nat.add_le_add sub (ok y hy).2
      rw [← Nat.succ_mul,show (r-F.card-1).succ = r-F.card by omega] at e
      exact e
    have b := bound.trans (Nat.mul_le_mul_left (r-F.card) (show r ≤ r+s by omega))
    apply (Nat.add_le_add_left b _).trans
    rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]
  rw [not_nonempty_iff_eq_empty.mp n,sum_empty,Nat.add_zero]
  apply Nat.mul_le_mul_right
  unfold F fee;split_ifs <;> (try simp only [card_empty]) <;> omega

omit [Fintype V] in
theorem low (i : ℕ) (room : 2*(r+s)+j ≤ m)
    (y : V) (hy : y ∈ Z) (lo : ¬strong (fun u v => A v u) Z m y) :
    ∑ x ∈ inc A Z y, charge (fun u v => A v u) Z m s r j i y x ≤ (m-r)*(r+s) := by
  let B := fun u v => A v u
  let I := inc A Z y
  have iy : I.card ≤ m := le_of_not_gt lo
  change ¬strong B Z m y at lo
  change ∑ x ∈ I, charge B Z m s r j i y x ≤ _
  by_cases small : I.card ≤ m-r
  · apply le_trans _ (Nat.mul_le_mul_right (r+s) small)
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro i _
    unfold charge;rw [if_neg lo]; split_ifs <;> omega
  by_cases thin : (listAt B Z m y).card ≤ r+s+j
  · have lim (x : V) (hx : x ∈ I) : charge B Z m s r j i y x ≤
        s + (if x ∈ listAt B Z m y then r else 0) := by
      by_cases h : strong A Z m x
      · have mem : x ∈ listAt B Z m y := mem_filter.mpr ⟨hx,h⟩
        rw [if_pos mem]
        unfold charge;rw [if_neg lo]; split_ifs <;> omega
      change ¬strong B Z m y at lo
      unfold charge; rw [if_neg lo,if_neg h]; omega
    apply (sum_le_sum lim).trans
    rw [sum_add_distrib,sum_const,← sum_filter,sum_const,smul_eq_mul,smul_eq_mul]
    have size := (card_le_card (show (I.filter (· ∈ listAt B Z m y)) ⊆ listAt B Z m y
      from fun _ h => (mem_filter.mp h).2)).trans thin
    have big : m = (m-r)+r := by omega
    have eq : m*s + (r+s+j)*r ≤ (m-r)*(r+s) := by
      have u : (2*(r+s)+j)*r ≤ m*r := Nat.mul_le_mul_right r room
      have v : m*(r+s) = (m-r)*(r+s) + r*(r+s) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : r ≤ m)]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm s r] at u v ⊢
      omega
    exact (Nat.add_le_add (Nat.mul_le_mul_right s iy) (Nat.mul_le_mul_right r size)).trans eq
  have tr : weight A Z (m-r) y ≤ r := by unfold weight; change I.card-(m-r) ≤ r;omega
  have eq : I.card ≤ m-r+weight A Z (m-r) y := by
    unfold weight;change I.card ≤ m-r+(I.card-(m-r));omega
  have cut (x : V) (hx : x ∈ I) : charge B Z m s r j i y x ≤ r+s-weight A Z (m-r) y := by
    change ¬strong B Z m y at lo
    unfold charge; rw [if_neg lo]
    split
    · have mem : y ∈ border A Z m r s j x :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨hy,(mem_filter.mp hx).2⟩,lt_of_not_ge small,iy,lt_of_not_ge thin⟩
      change (if y ∈ fee A Z m r s x then 0 else if y ∈ border A Z m r s j x then s+r-weight A Z (m-r) y else s+r) ≤ _
      rw [if_pos mem]; split <;> omega
    omega
  have le := sum_le_card_nsmul _ _ _ cut
  rw [smul_eq_mul] at le
  apply (le.trans (Nat.mul_le_mul_right _ eq)).trans
  have v := Nat.mul_le_mul_left (m-r) (show r+s-weight A Z (m-r) y+weight A Z (m-r) y=r+s by omega).le
  rw [Nat.mul_add] at v
  rw [Nat.add_mul]
  apply le_trans _ v
  rw [Nat.mul_comm (weight A Z (m-r) y)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

include orient in
theorem jointEdge (hr : 0 < r) (hs : 0 < s) (room : 2*(r+s)+i+j ≤ m)
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ U : Finset V, Goal A U m r s i j := by
  obtain ⟨U,ne,_,deg⟩ := Density.core A orient (p:=2*m+1) (by omega) chi
  change ∀ x ∈ U, 2*m+1 ≤ (inc A U x).card + (out A U x).card at deg
  refine ⟨U,?_⟩
  by_contra fail
  let B := fun x y => A y x
  have rev : ¬ Goal B U m s r j i := by
    rintro (⟨x,hx,y,hy,e,a,b,u,v⟩|g|g)
    · exact fail (.inl ⟨y,hy,x,hx,e,b,a,v,u⟩)
    · exact fail (.inr (.inr g))
    · exact fail (.inr (.inl g))
  have pos : 0 < r+s := by omega
  let f := charge A U m r s i j
  let g := charge B U m s r j i
  let cost (x : V) := (∑ y ∈ out A U x, f x y) + ∑ y ∈ inc A U x, g x y
  have lim (x) (hx : x ∈ U) : cost x ≤ m*(r+s) := by
    have d := deg x hx
    have o : strong A U m x ∨ strong B U m x := by
      change m < (out A U x).card ∨ m < (inc A U x).card
      omega
    have p : (∑ y ∈ out A U x, f x y) ≤ (if strong A U m x then (if m < (inc A U x).card then r+s else r) else m-s)*(r+s) := by
      split
      · exact high A orient U (by omega : r ≤ m) (show ¬Side A U m r s j from fun g => fail (.inr (.inl g))) i x hx (by assumption)
      rw [Nat.add_comm]
      exact low B U j (by omega) x hx (by assumption)
    have q : (∑ y ∈ inc A U x, g x y) ≤ (if strong B U m x then (if m < (out A U x).card then s+r else s) else m-r)*(r+s) := by
      split
      · rw [Nat.add_comm r s]; exact high B (fun v w => orient w v) U (by omega : s ≤ m) (show ¬Side B U m s r i from fun g => rev (.inr (.inl g))) j x hx (by assumption)
      exact low A U i (by omega) x hx (by assumption)
    apply (Nat.add_le_add p q).trans
    rw [← Nat.add_mul]
    apply Nat.mul_le_mul_right
    have c : strong B U m x ↔ m < (inc A U x).card := Iff.rfl
    have z : strong A U m x ↔ m < (out A U x).card := Iff.rfl
    by_cases i : strong A U m x
    · rw [if_pos i,if_pos (z.mp i)]
      by_cases j : strong B U m x
      · rw [if_pos j,if_pos (c.mp j)];omega
      rw [if_neg j,if_neg (mt c.mpr j)];omega
    have j := o.resolve_left i
    rw [if_neg i,if_pos j,if_neg (mt z.mpr i)];omega
  have more : (∑ x ∈ U, m*(r+s)) < ∑ x ∈ U, cost x := by
    have highSum : (∑ x ∈ U, m*(r+s)) < ∑ x ∈ U, ∑ _y ∈ out A U x, (r+s) := by
      have bal : (∑ x ∈ U, (out A U x).card) = ∑ x ∈ U, (inc A U x).card := by
        simpa using swapSum A U (fun _ _ => 1)
      have cmp : (∑ _x ∈ U, (m+m)) < ∑ x ∈ U, ((out A U x).card + (inc A U x).card) := by
        apply sum_lt_sum_of_nonempty ne
        intro x hx
        have := deg x hx
        omega
      rw [sum_add_distrib,sum_add_distrib,← bal] at cmp
      simp only [sum_const,smul_eq_mul,← sum_mul]
      rw [← Nat.mul_assoc]
      apply Nat.mul_lt_mul_of_pos_right _ pos
      simp only [sum_const,smul_eq_mul] at cmp
      omega
    apply highSum.trans_le
    unfold cost
    rw [sum_add_distrib,← swapSum A U (fun x y => g y x),← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro y hy
    exact paid A U fail hx (mem_filter.mp hy).1 (mem_filter.mp hy).2
  exact more.not_ge (sum_le_sum lim)
#print axioms miss
#print axioms paid
#print axioms high
#print axioms low
#print axioms jointEdge
end BurrP1.Twin.Eleven
