import FanBound
/- L08. The two boundary levels pay one and two units respectively.
This permits two peeling steps or a small mixed selection. -/
namespace BurrP1.Twin.Eight
open JointEdge
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
  (A : V → V → Prop) [DecidableRel A] (orient : ∀ v w, A v w → ¬ A w v)
variable {m r s t k : ℕ}
private def colours (S : Finset V) (p : ℕ) :=
  ∃ f : V → Fin p, ∀ x ∈ S, ∀ y ∈ S, A x y → f x ≠ f y

include orient in
private theorem core {p : ℕ} (hp : 0 < p)
    (chi : ((p+1 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ S : Finset V, S.Nonempty ∧ ¬ colours A S p ∧
      ∀ x ∈ S, p ≤ (inc A S x).card + (out A S x).card := by
  classical
  have no : ¬ colours A univ p := by
    rintro ⟨f,h⟩
    have c : (fromRel A).Colorable p := by
      refine ⟨Coloring.mk f ?_⟩
      intro i j e
      rcases ((fromRel_adj _ _ _).mp e).2 with e|e
      · exact h i (mem_univ _) j (mem_univ _) e
      · exact (h j (mem_univ _) i (mem_univ _) e).symm
    have hnat : p+1 ≤ p := by exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr c)
    omega
  let F := univ.filter (fun S : Finset V => ¬ colours A S p)
  obtain ⟨S,hS,least⟩ := F.exists_min_image Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,no⟩⟩
  have bad := (mem_filter.mp hS).2
  refine ⟨S,?_,bad,?_⟩
  · by_contra h
    exact bad ⟨fun _ => ⟨0,hp⟩,fun i hi => (h ⟨i,hi⟩).elim⟩
  intro x hx
  by_contra! low
  have smaller : colours A (S.erase x) p := by
    by_contra h
    exact (not_le_of_gt (card_erase_lt_of_mem hx)) (least _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  obtain ⟨f,hf⟩ := smaller
  let used := (inc A S x ∪ out A S x).image f
  have lt : used.card < (univ : Finset (Fin p)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (card_image_le.trans (card_union_le _ _)) low
  obtain ⟨a,_,fresh⟩ := exists_mem_notMem_of_card_lt_card lt
  apply bad
  refine ⟨fun y => if y = x then a else f y,?_⟩
  intro i hi j hj e
  by_cases h : i = x
  · subst i
    by_cases h' : j = x
    · subst j
      exact (orient _ _ e e).elim
    simp only [if_neg h']
    exact fun eq => fresh (mem_image.mpr ⟨j,mem_union.mpr (.inr (mem_filter.mpr ⟨hj,e⟩)),eq.symm⟩)
  simp only [if_neg h]
  by_cases h' : j = x
  · subst j
    rw [if_pos rfl]
    exact fun eq => fresh (mem_image.mpr ⟨i,mem_union.mpr (.inl (mem_filter.mpr ⟨hi,e⟩)),eq⟩)
  rw [if_neg h']
  exact hf i (mem_erase.mpr ⟨h,hi⟩) j (mem_erase.mpr ⟨h',hj⟩) e



variable (Z : Finset V)

variable {i j : ℕ}
def cap (r : ℕ) := if 6 ≤ r then 11 else if 5 ≤ r then 4 else 1
def tax (r : ℕ) := if 5 ≤ r then 2 else 1

def border (m r s j : ℕ) (x : V) :=
  (out A Z x).filter fun y => m-r < (inc A Z y).card ∧ (inc A Z y).card ≤ m-r+tax r ∧
    r+s+j < (listAt (fun u v => A v u) Z m y).card

def upper (m r s j : ℕ) (x : V) :=
  (border A Z m r s j x).filter fun y => m-r+1 < (inc A Z y).card

def Side (m r s j : ℕ) :=
  ∃ x ∈ Z, strong A Z m x ∧
    (r+cap r < (border A Z m r s j x).card ∨
    (5 ≤ r ∧ ∃ d : ℕ, (listAt A Z (m-r+tax r) x).card + d = r ∧ 0 < d ∧
      ((d ≤ 2 ∧ d+1 < (border A Z m r s j x).card) ∨
       (d ≤ 4 ∧ d+1 < (upper A Z m r s j x).card))) ∨
    ∃ y ∈ Z, A x y ∧
      r ≤ ((listAt A Z (m-r+tax r) x).erase y).card ∧
      (r+s+(if m < (inc A Z y).card then 0 else j)) <
        (listAt (fun u v => A v u) Z m y).card)

def Goal (m r s i j : ℕ) :=
  (∃ x ∈ Z, ∃ y ∈ Z, A x y ∧ strong A Z m x ∧ m < (inc A Z y).card ∧
    r < (solo A Z m x).card ∧ s < (solo (fun u v => A v u) Z m y).card) ∨
  Side A Z m r s j ∨ Side (fun u v => A v u) Z m s r i

def fee (m r s : ℕ) (x : V) :=
  if (listAt A Z (m-r+tax r) x).card ≤ r then listAt A Z (m-r+tax r) x
  else if m < (inc A Z x).card then
    (if (listAt A Z m x).card ≤ r+s then listAt A Z m x else ∅)
  else if (solo A Z m x).card ≤ r then solo A Z m x else ∅

def levy (m r n : ℕ) := if m-r+1 < n then 2 else 1
noncomputable def charge (m r s i j : ℕ) (x y : V) : ℕ :=
  if strong A Z m x then
    (if y ∈ fee A Z m r s x then r+s else if y ∈ border A Z m r s j x then levy m r (inc A Z y).card else 0)
  else if strong (fun u v => A v u) Z m y then
    (if x ∈ fee (fun u v => A v u) Z m s r y then 0 else if x ∈ border (fun u v => A v u) Z m s r i y then r+s-levy m s (out A Z x).card else r+s)
  else r

omit [Fintype V] [DecidableEq V] in
theorem miss (hr : 0 < r) (mr : r ≤ m) {x y : V} (hy : y ∈ Z) (e : A x y) (h : m < (inc A Z y).card)
    (n : y ∉ fee A Z m r s x) :
    r < (listAt A Z (m-r+tax r) x).card ∧
    (m < (inc A Z x).card → r+s < (listAt A Z m x).card) ∧
    ((inc A Z x).card ≤ m → (out A Z y).card ≤ m → r < (solo A Z m x).card) := by
  have tr : tax r ≤ r := by unfold tax;split <;> omega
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

omit [Fintype V] in
theorem paid (hr : 0 < r) (hs : 0 < s) (room : r+s ≤ m) (fail : ¬Goal A Z m r s i j) {x y : V}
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
    have l := miss A Z hr (by omega) hy e b u
    have jj := miss B Z hs (by omega) hx e a v
    apply False.elim
    apply fail
    have drop (F : Finset V) (w : V) : F.card ≤ (F.erase w).card + 1 := by
      by_cases h : w ∈ F
      · rw [card_erase_of_mem h]; omega
      rw [erase_eq_of_notMem h]; omega
    by_cases incx : m < (inc A Z x).card
    · refine .inr (.inr ⟨y,hy,b,.inr (.inr ⟨x,hx,e,?_,?_⟩)⟩)
      · have := drop (listAt B Z (m-s+tax s) y) x
        change s ≤ ((listAt B Z (m-s+tax s) y).erase x).card
        have := jj.1; omega
      · change s+r+(if m < (out A Z x).card then 0 else i) < (listAt A Z m x).card
        rw [if_pos (show m < (out A Z x).card from a),Nat.add_zero,Nat.add_comm];exact l.2.1 incx
    by_cases oy : m < (out A Z y).card
    · refine .inr (.inl ⟨x,hx,a,.inr (.inr ⟨y,hy,e,?_,?_⟩)⟩)
      · have := drop (listAt A Z (m-r+tax r) x) y
        have := l.1; omega
      · rw [if_pos (show m < (inc A Z y).card from b),Nat.add_zero,Nat.add_comm];exact jj.2.1 oy
    exact .inl ⟨x,hx,y,hy,e,a,b,l.2.2 (le_of_not_gt incx) (le_of_not_gt oy),
      jj.2.2 (le_of_not_gt oy) (le_of_not_gt incx)⟩
  all_goals
    unfold B at *
    have er : levy m r (inc A Z y).card = levy m r (out (fun u v => A v u) Z y).card := rfl
    have es : levy m s (out A Z x).card = levy m s (inc (fun u v => A v u) Z x).card := rfl
    simp only [charge,a,b,if_false,if_true]; (try split_ifs) <;> omega

omit [Fintype V] in
theorem high (fail : ¬Side A Z m r s j) (hs : 0 < s)
    (i : ℕ) (x : V) (xz : x ∈ Z) (hx : strong A Z m x) :
    ∑ y ∈ out A Z x, charge A Z m r s i j x y ≤
      (if m < (inc A Z x).card then r+s else r)*(r+s) := by
  let F := fee A Z m r s x
  let T := border A Z m r s j x
  have lim : T.card ≤ r+cap r := le_of_not_gt fun hn => fail ⟨x,xz,hx,.inl hn⟩
  let H := upper A Z m r s j x
  have hT : H ⊆ T := filter_subset _ _
  have cost : ∑ y ∈ out A Z x, charge A Z m r s i j x y ≤ F.card*(r+s) + T.card + H.card := by
    have bound (y : V) (_ : y ∈ out A Z x) : charge A Z m r s i j x y ≤
        (if y ∈ F then r+s else 0) + (if y ∈ T then 1 else 0) + (if y ∈ H then 1 else 0) := by
      have h : y ∈ H ↔ y ∈ T ∧ m-r+1 < (inc A Z y).card := mem_filter
      change (if strong A Z m x then (if y ∈ F then r+s else if y ∈ T then
        (if m-r+1 < (inc A Z y).card then 2 else 1) else 0) else _) ≤ _
      rw [if_pos hx];split_ifs <;> first | omega | tauto
    apply (sum_le_sum bound).trans
    simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,Nat.mul_one]
    rw [← Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (card_le_card (fun _ h => (mem_filter.mp h).2)))
      (card_le_card (fun _ h => (mem_filter.mp h).2))) (card_le_card (fun _ h => (mem_filter.mp h).2))
  apply cost.trans
  by_cases n : T.Nonempty
  · obtain ⟨y,hy⟩ := n
    obtain ⟨yo,_,eq,gt⟩ := mem_filter.mp hy
    have few : (listAt A Z (m-r+tax r) x).card < r := by
      by_contra! bad
      apply fail
      obtain ⟨yz,e⟩ := mem_filter.mp yo
      refine ⟨x,xz,hx,.inr (.inr ⟨y,yz,e,?_,?_⟩)⟩
      · rw [erase_eq_of_notMem (show y ∉ listAt A Z (m-r+tax r) x from
          fun h => (not_lt.mpr eq) (mem_filter.mp h).2)]
        exact bad
      split <;> omega
    have ff : F = listAt A Z (m-r+tax r) x := by unfold F fee;rw [if_pos few.le]
    have le : F.card+1 ≤ r := by rw [ff];omega
    apply le_trans _ (Nat.mul_le_mul_right (r+s) (by split <;> omega : r ≤ _))
    have ht := card_le_card hT
    let d := r-F.card
    have df : F.card+d=r := by unfold d;omega
    have pos : 0 < d := by omega
    have target : T.card + H.card ≤ d*(r+s) := by
      by_cases big : 5 ≤ r
      · have no : ¬ ((d ≤ 2 ∧ d+1 < T.card) ∨ (d ≤ 4 ∧ d+1 < H.card)) :=
          fun e => fail ⟨x,xz,hx,.inr (.inl ⟨big,d,by rw [← ff];exact df,pos,e⟩)⟩
        unfold cap at lim;rw [if_pos big] at lim
        by_cases a : d ≤ 2
        · have := Nat.mul_le_mul_right (r+s) (by omega : 1 ≤ d)
          omega
        by_cases b : d ≤ 3
        · have := Nat.mul_le_mul_right (r+s) (by omega : 3 ≤ d)
          split at lim <;> omega
        by_cases c : d ≤ 4
        · have := Nat.mul_le_mul_right (r+s) (by omega : 4 ≤ d)
          split at lim <;> omega
        have := Nat.mul_le_mul_right (r+s) (by omega : 5 ≤ d)
        split at lim <;> omega
      have he : H = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        obtain ⟨t,g⟩ := mem_filter.mp hz
        have a := (mem_filter.mp t).2.2.1
        rw [show tax r = 1 from if_neg big] at a
        omega
      rw [he,card_empty]
      have := Nat.mul_le_mul_right (r+s) (by omega : 1 ≤ d)
      unfold cap at lim;split_ifs at lim <;> omega
    rw [Nat.add_assoc]
    apply (Nat.add_le_add_left target _).trans
    rw [← Nat.add_mul,df]
  have h0 : H = ∅ := eq_empty_of_forall_notMem (fun _ h => n ⟨_,hT h⟩)
  rw [not_nonempty_iff_eq_empty.mp n,h0,card_empty,Nat.add_zero]
  apply Nat.mul_le_mul_right
  unfold F fee;split_ifs <;> (try simp only [card_empty]) <;> omega

omit [Fintype V] in
theorem low (hs : 0 < s) (fail : ¬Side A Z m r s j) (hr : 0 < r) (i : ℕ) (room : 2*(r+s)+j ≤ m)
    (y : V) (hy : y ∈ Z) (lo : ¬strong (fun u v => A v u) Z m y) :
    ∑ x ∈ inc A Z y, charge (fun u v => A v u) Z m s r j i y x ≤ (m-r)*(r+s) := by
  let B := fun u v => A v u
  let I := inc A Z y
  have iy : I.card ≤ m := le_of_not_gt lo

  change ∑ x ∈ I, charge B Z m s r j i y x ≤ _
  by_cases small : I.card ≤ m-r
  · apply le_trans _ (Nat.mul_le_mul_right (r+s) small)
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro i _
    unfold charge levy; split_ifs <;> omega
  by_cases thin : (listAt B Z m y).card ≤ r+s+j
  · have lim (x : V) (hx : x ∈ I) : charge B Z m s r j i y x ≤
        s + (if x ∈ listAt B Z m y then r else 0) := by
      by_cases h : strong A Z m x
      · have mem : x ∈ listAt B Z m y := mem_filter.mpr ⟨hx,h⟩
        rw [if_pos mem]
        unfold charge levy; split_ifs <;> omega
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
  have tr : tax r ≤ r := by unfold tax;split <;> omega
  by_cases eq : I.card ≤ m-r+tax r
  · let u := if m-r+1 < I.card then 2 else 1
    have tu : u ≤ r := by unfold u;split <;> omega
    have eq' : I.card ≤ m-r+u := by
      have : tax r ≤ 2 := by unfold tax;split <;> omega
      unfold u;split <;> omega
    have cut (x : V) (hx : x ∈ I) : charge B Z m s r j i y x ≤ r+s-u := by
      change ¬strong B Z m y at lo
      unfold charge; rw [if_neg lo]
      split
      · have mem : y ∈ border A Z m r s j x :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨hy,(mem_filter.mp hx).2⟩,lt_of_not_ge small,eq,lt_of_not_ge thin⟩
        change (if y ∈ fee A Z m r s x then 0 else if y ∈ border A Z m r s j x then s+r-u else s+r) ≤ _
        rw [if_pos mem]; split <;> omega
      omega
    have le := sum_le_card_nsmul _ _ _ cut
    rw [smul_eq_mul] at le
    apply (le.trans (Nat.mul_le_mul_right _ eq')).trans
    have v := Nat.mul_le_mul_left (m-r) (show r+s-u+u=r+s by omega).le
    rw [Nat.mul_add] at v
    rw [Nat.add_mul]
    apply le_trans _ v
    rw [Nat.mul_comm u]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have lim (x : V) (hx : x ∈ I) : charge B Z m s r j i y x ≤ s := by
    change ¬strong B Z m y at lo
    unfold charge
    rw [if_neg lo]
    split
    · rename_i st
      obtain ⟨xz,e⟩ := mem_filter.mp hx
      have few : (listAt A Z (m-r+tax r) x).card ≤ r := by
        by_contra! n
        refine fail ⟨x,xz,st,.inr (.inr ⟨y,hy,e,?_,?_⟩)⟩
        · by_cases a : y ∈ listAt A Z (m-r+tax r) x
          · rw [card_erase_of_mem a]; omega
          rw [erase_eq_of_notMem a];omega
        · change r+s+(if m < I.card then 0 else j) < (listAt B Z m y).card
          split <;> omega
      have mem : y ∈ fee A Z m r s x := by
        unfold fee; rw [if_pos few]
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy,e⟩,show m-r+tax r < I.card by omega⟩
      rw [if_pos mem]; omega
    exact le_rfl
  have le := sum_le_card_nsmul _ _ _ lim
  rw [smul_eq_mul] at le
  apply (le.trans (Nat.mul_le_mul_right s iy)).trans
  rw [Nat.mul_add]
  have e : m*s = (m-r)*s + r*s := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : r ≤ m)]
  have u : s*r ≤ (m-r)*r := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_comm s r] at u
  omega

include orient in
theorem jointEdge (hr : 0 < r) (hs : 0 < s) (room : 2*(r+s)+i+j ≤ m)
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ U : Finset V, Goal A U m r s i j := by
  obtain ⟨U,ne,_,deg⟩ := core A orient (p:=2*m+1) (by omega) chi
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
      · exact high A U (show ¬Side A U m r s j from fun g => fail (.inr (.inl g))) hs i x hx (by assumption)
      rw [Nat.add_comm]
      exact low B U hr (show ¬Side B U m s r i from fun g => rev (.inr (.inl g))) hs j (by omega) x hx (by assumption)
    have q : (∑ y ∈ inc A U x, g x y) ≤ (if strong B U m x then (if m < (out A U x).card then s+r else s) else m-r)*(r+s) := by
      split
      · rw [Nat.add_comm r s]; exact high B U (show ¬Side B U m s r i from fun g => rev (.inr (.inl g))) hr j x hx (by assumption)
      exact low A U hs (show ¬Side A U m r s j from fun g => fail (.inr (.inl g))) hr i (by omega) x hx (by assumption)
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
    exact paid A U hr hs (by omega) fail hx (mem_filter.mp hy).1 (mem_filter.mp hy).2
  exact more.not_ge (sum_le_sum lim)
#print axioms core
#print axioms miss
#print axioms paid
#print axioms high
#print axioms low
#print axioms jointEdge
end BurrP1.Twin.Eight
