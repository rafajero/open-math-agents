import Twin
/- Burr P02.1.4-L05. In the unrestricted host, charge an arc to its
two ends with complementary weights. A parent on the first side can
use the leaf budget of the opposite side. -/
namespace BurrP1.Twin.JointEdge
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
def listAt (m : ℕ) (x : V) :=
  (out A Z x).filter fun z => m < (inc A Z z).card

def solo (m : ℕ) (x : V) :=
  (listAt A Z m x).filter fun z => (out A Z z).card ≤ m

def Good (m r s : ℕ) :=
  ∃ x ∈ Z, ∃ y ∈ Z, A x y ∧
    ((r < (solo A Z m x).card ∧ s < (solo (fun u v => A v u) Z m y).card) ∨
     (r < (listAt A Z (m-r) x).card ∧ r+s < (listAt (fun u v => A v u) Z m y).card) ∨
     (r+s < (listAt A Z m x).card ∧ s < (listAt (fun u v => A v u) Z (m-s) y).card))

def strong (m : ℕ) (x : V) := m < (out A Z x).card

def pay (m r s : ℕ) (x : V) :=
  if (listAt A Z (m-r) x).card ≤ r then listAt A Z (m-r) x
  else if m < (inc A Z x).card then
    (if (listAt A Z m x).card ≤ r+s then listAt A Z m x else ∅)
  else if (solo A Z m x).card ≤ r then solo A Z m x else ∅

noncomputable def rate (m r s : ℕ) (x y : V) : ℕ :=
  if strong A Z m x then
    (if y ∈ pay A Z m r s x then r+s else 0)
  else if strong (fun u v => A v u) Z m y then
    (if x ∈ pay (fun u v => A v u) Z m s r y then 0 else r+s)
  else r

omit [Fintype V] [DecidableEq V] in
theorem miss {x y : V} (hy : y ∈ Z) (e : A x y) (h : m < (inc A Z y).card)
    (n : y ∉ pay A Z m r s x) :
    r < (listAt A Z (m-r) x).card ∧
    (m < (inc A Z x).card → r+s < (listAt A Z m x).card) ∧
    ((inc A Z x).card ≤ m → (out A Z y).card ≤ m → r < (solo A Z m x).card) := by
  have u : y ∈ out A Z x := mem_filter.mpr ⟨hy,e⟩
  have v : y ∈ listAt A Z m x := mem_filter.mpr ⟨u,h⟩
  unfold pay at n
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
theorem paid (fail : ¬Good A Z m r s) {x y : V}
    (hx : x ∈ Z) (hy : y ∈ Z) (e : A x y) :
    r+s ≤ rate A Z m r s x y + rate (fun u v => A v u) Z m s r y x := by
  let B := fun u v => A v u
  by_cases a : strong A Z m x <;> by_cases b : strong B Z m y
  · change r+s ≤ rate A Z m r s x y + rate B Z m s r y x
    unfold rate
    rw [if_pos a,if_pos b]
    by_cases u : y ∈ pay A Z m r s x
    · rw [if_pos u]; omega
    by_cases v : x ∈ pay B Z m s r y
    · rw [if_pos v]; omega
    have l := miss A Z hy e b u
    have j := miss B Z hx e a v
    apply False.elim
    apply fail
    refine ⟨x,hx,y,hy,e,?_⟩
    by_cases i : m < (inc A Z x).card
    · exact .inr (.inr ⟨l.2.1 i,j.1⟩)
    by_cases o : m < (out A Z y).card
    · exact .inr (.inl ⟨l.1,by rw [Nat.add_comm];exact j.2.1 o⟩)
    exact .inl ⟨l.2.2 (le_of_not_gt i) (le_of_not_gt o),j.2.2 (le_of_not_gt o) (le_of_not_gt i)⟩
  all_goals
    unfold B at *
    simp only [rate,a,b,if_false,if_true]; (try split_ifs) <;> omega

omit [Fintype V] in
theorem high (m r s : ℕ) (x : V) (hx : strong A Z m x) :
    ∑ y ∈ out A Z x, rate A Z m r s x y ≤ (if m < (inc A Z x).card then r+s else r)*(r+s) := by
  have size : (pay A Z m r s x).card ≤ (if m < (inc A Z x).card then r+s else r) := by
    unfold pay; split_ifs <;> (try simp only [card_empty]) <;> omega
  simp only [rate,if_pos hx]
  rw [← sum_filter,sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  exact (card_le_card (show ((out A Z x).filter (· ∈ pay A Z m r s x)) ⊆ pay A Z m r s x
    from fun _ h => (mem_filter.mp h).2)).trans size

omit [Fintype V] in
theorem low (fail : ¬Good A Z m r s) (room : 2*(r+s) ≤ m)
    (y : V) (hy : y ∈ Z) (lo : ¬strong (fun u v => A v u) Z m y) :
    ∑ x ∈ inc A Z y, rate (fun u v => A v u) Z m s r y x ≤ (m-r)*(r+s) := by
  let B := fun u v => A v u
  let I := inc A Z y
  have iy : I.card ≤ m := le_of_not_gt lo
  change ∑ x ∈ I, rate B Z m s r y x ≤ _
  by_cases small : I.card ≤ m-r
  · apply le_trans _ (Nat.mul_le_mul_right (r+s) small)
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro i _
    unfold rate; split_ifs <;> omega
  by_cases thin : (listAt B Z m y).card ≤ r+s
  · have lim (x : V) (hx : x ∈ I) : rate B Z m s r y x ≤
        s + (if x ∈ listAt B Z m y then r else 0) := by
      by_cases h : strong A Z m x
      · have mem : x ∈ listAt B Z m y := mem_filter.mpr ⟨hx,h⟩
        rw [if_pos mem]
        unfold rate; split_ifs <;> omega
      change ¬strong B Z m y at lo
      unfold rate; rw [if_neg lo,if_neg h]; omega
    apply (sum_le_sum lim).trans
    rw [sum_add_distrib,sum_const,← sum_filter,sum_const,smul_eq_mul,smul_eq_mul]
    have size := (card_le_card (show (I.filter (· ∈ listAt B Z m y)) ⊆ listAt B Z m y
      from fun _ h => (mem_filter.mp h).2)).trans thin
    have big : m = (m-r)+r := by omega
    have eq : m*s + (r+s)*r ≤ (m-r)*(r+s) := by
      have u : 2*(r+s)*r ≤ m*r := Nat.mul_le_mul_right r room
      have v : m*(r+s) = (m-r)*(r+s) + r*(r+s) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : r ≤ m)]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm s r] at u v ⊢
      omega
    exact (Nat.add_le_add (Nat.mul_le_mul_right s iy) (Nat.mul_le_mul_right r size)).trans eq
  have lim (x : V) (hx : x ∈ I) : rate B Z m s r y x ≤ s := by
    change ¬strong B Z m y at lo
    unfold rate
    rw [if_neg lo]
    split
    · obtain ⟨xz,e⟩ := mem_filter.mp hx
      have few : (listAt A Z (m-r) x).card ≤ r := by
        by_contra! n
        exact fail ⟨x,xz,y,hy,e,.inr (.inl ⟨n,lt_of_not_ge thin⟩)⟩
      have mem : y ∈ pay A Z m r s x := by
        unfold pay; rw [if_pos few]
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy,e⟩,lt_of_not_ge small⟩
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

omit [Fintype V] [DecidableEq V] in
theorem swapSum (f : V → V → ℕ) :
    (∑ x ∈ Z, ∑ y ∈ out A Z x, f x y) =
      ∑ y ∈ Z, ∑ x ∈ inc A Z y, f x y := by
  simp only [out,inc,sum_filter]
  exact sum_comm

include orient in
theorem jointEdge (pos : 0 < r+s) (room : 2*(r+s) ≤ m)
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ U : Finset V, Good A U m r s := by
  obtain ⟨U,ne,_,deg⟩ := core A orient (p:=2*m+1) (by omega) chi
  refine ⟨U,?_⟩
  by_contra fail
  let B := fun x y => A y x
  have rev : ¬ Good B U m s r := by
    rintro ⟨x,hx,y,hy,e,h⟩
    refine fail ⟨y,hy,x,hx,e,?_⟩
    rw [Nat.add_comm s r] at h
    rcases h with a|a|a
    · exact .inl a.symm
    · exact .inr (.inr a.symm)
    · exact .inr (.inl a.symm)
  let f := rate A U m r s
  let g := rate B U m s r
  let cost (x : V) := (∑ y ∈ out A U x, f x y) + ∑ y ∈ inc A U x, g x y
  have lim (x) (hx : x ∈ U) : cost x ≤ m*(r+s) := by
    have d := deg x hx
    have o : strong A U m x ∨ strong B U m x := by
      change m < (out A U x).card ∨ m < (inc A U x).card
      omega
    have p : (∑ y ∈ out A U x, f x y) ≤ (if strong A U m x then (if m < (inc A U x).card then r+s else r) else m-s)*(r+s) := by
      split
      · exact high A U m r s x (by assumption)
      rw [Nat.add_comm]
      exact low B U rev (by omega) x hx (by assumption)
    have q : (∑ y ∈ inc A U x, g x y) ≤ (if strong B U m x then (if m < (out A U x).card then s+r else s) else m-r)*(r+s) := by
      split
      · rw [Nat.add_comm r s]; exact high B U m s r x (by assumption)
      exact low A U fail room x hx (by assumption)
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

def FlexPack (r s a b : ℕ) :=
  ∃ x y, A x y ∧ ∃ P Q : Finset V, P.card = r ∧ Q.card = s ∧ Disjoint P Q ∧
    (∀ i ∈ P, i ≠ y ∧ A x i ∧ a ≤ (inc A univ i \ coreSet x y P Q).card) ∧
    (∀ j ∈ Q, j ≠ x ∧ A j y ∧ b ≤ (out A univ j \ coreSet x y P Q).card)

include orient in
theorem package {a b : ℕ} {x y : V} (e : A x y)
    (l : r < (listAt A Z (a+r+s) x).card)
    (j : s < (listAt (fun u v => A v u) Z (b+r+s) y).card)
    (extra : r+s < (listAt A Z (a+r+s) x).card ∨
      r+s < (listAt (fun u v => A v u) Z (b+r+s) y).card ∨
      (a=b ∧ r < (solo A Z (a+r+s) x).card ∧
        s < (solo (fun u v => A v u) Z (b+r+s) y).card)) :
    FlexPack A r s a b := by
  let B := fun u v => A v u
  let L := (listAt A Z (a+r+s) x).erase y
  let J := (listAt B Z (b+r+s) y).erase x
  have drop (T : Finset V) (u : V) : T.card ≤ (T.erase u).card + 1 := by
    by_cases h : u ∈ T
    · rw [card_erase_of_mem h]; omega
    rw [erase_eq_of_notMem h]; omega
  have dl : (listAt A Z (a+r+s) x).card ≤ L.card+1 := drop _ _
  have dj : (listAt B Z (b+r+s) y).card ≤ J.card+1 := drop _ _
  change s < (listAt B Z (b+r+s) y).card at j
  have big : r+s ≤ (L ∪ J).card := by
    rcases extra with u|u|u
    · exact le_trans (show r+s ≤ L.card by omega) (card_le_card subset_union_left)
    · change r+s < (listAt B Z (b+r+s) y).card at u
      exact le_trans (show r+s ≤ J.card by omega) (card_le_card subset_union_right)
    · obtain ⟨rfl,ls,js⟩ := u
      let L' := (solo A Z (a+r+s) x).erase y
      let J' := (solo B Z (a+r+s) y).erase x
      have subl : L' ⊆ L := erase_subset_erase _ (filter_subset _ _)
      have subj : J' ⊆ J := erase_subset_erase _ (filter_subset _ _)
      have dis : Disjoint L' J' := by
        apply Finset.disjoint_left.mpr
        intro z hz kz
        have le := (mem_filter.mp (mem_erase.mp hz).2).2
        have gt : a+r+s < (out A Z z).card := (mem_filter.mp (mem_erase.mp (subj kz)).2).2
        exact gt.not_ge le
      apply le_trans _ (card_le_card (union_subset_union subl subj))
      rw [card_union_of_disjoint dis]
      have u1 : (solo A Z (a+r+s) x).card ≤ L'.card+1 := drop _ _
      have u2 : (solo B Z (a+r+s) y).card ≤ J'.card+1 := drop _ _
      change s < (solo B Z (a+r+s) y).card at js
      omega
  obtain ⟨P,pl,Q,qj,ps,qs,dis⟩ := BurrBoundary.allocate L J
    (show r ≤ L.card by omega) (show s ≤ J.card by omega) big
  have po (i) (v : i ∈ P) := (mem_filter.mp (mem_filter.mp (mem_erase.mp (pl v)).2).1).2
  have qi (i) (v : i ∈ Q) := (mem_filter.mp (mem_filter.mp (mem_erase.mp (qj v)).2).1).2
  refine ⟨x,y,e,P,Q,ps,qs,dis,?_,?_⟩
  · intro i v
    obtain ⟨ne,u⟩ := mem_erase.mp (pl v)
    have hi : a+r+s < (inc A univ i).card := (mem_filter.mp u).2.trans_le
      (card_le_card (filter_subset_filter _ (subset_univ _)))
    exact ⟨ne,po i v,spare A orient (m:=a+r+s) (R:=0) e v po ps qs (by simpa using hi) (by omega) (.inr (by omega))⟩
  · intro i v
    obtain ⟨ne,u⟩ := mem_erase.mp (qj v)
    have hi : b+r+s < (out A univ i).card := (mem_filter.mp u).2.trans_le
      (card_le_card (filter_subset_filter _ (subset_univ _)))
    refine ⟨ne,qi i v,?_⟩
    rw [flipCore]
    exact spare B (fun u v => orient v u) (m:=b+r+s) (R:=0) (x:=y) (y:=x) (z:=i)
      e v qi qs ps (by rw [Nat.sub_zero];exact hi) (by omega) (.inr (by omega))

include orient in
theorem place {a b : ℕ} (d : Fin t → Fin r ⊕ Fin s) (ok : FlexPack A r s a b)
    (loads : ∀ J : Finset (Fin t), J.Nonempty →
      ∃ z ∈ J, J.card ≤ Sum.elim (fun _ => a) (fun _ => b) (d z)) :
    ∃ f : Shape r s t → V, Function.Injective f ∧ ∀ i j, Link d i j → A (f i) (f j) := by
  classical
  obtain ⟨x,y,xy,P,Q,ps,qs,dis,left,right⟩ := ok
  let B := coreSet x y P Q
  let u := (Fintype.equivFinOfCardEq ((Fintype.card_coe P).trans ps)).symm
  let v := (Fintype.equivFinOfCardEq ((Fintype.card_coe Q).trans qs)).symm
  let c : Base r s → V := Sum.elim (fun i => if i=0 then x else y)
    (Sum.elim (fun i => (u i).val) (fun j => (v j).val))
  have px (i) : (u i).val ≠ x := by
    have a := (left _ (u i).property).2.1
    intro e; rw [e] at a; exact orient _ _ a a
  have py (i) := (left _ (u i).property).1
  have qx (j) := (right _ (v j).property).1
  have qy (j) : (v j).val ≠ y := by
    have a := (right _ (v j).property).2.1
    intro e; rw [e] at a; exact orient _ _ a a
  have pq (i j) : (u i).val ≠ (v j).val := fun e =>
    Finset.disjoint_left.mp dis (u i).property (e.symm ▸ (v j).property)
  have ne : x ≠ y := by rintro rfl; exact orient _ _ xy xy
  have inj : Function.Injective c := by
    rintro (i | (i | i)) (j | (j | j))
    · fin_cases i <;> fin_cases j <;> simp [c,ne,ne.symm]
    · fin_cases i <;> simp [c,(px j).symm,(py j).symm]
    · fin_cases i <;> simp [c,(qx j).symm,(qy j).symm]
    · fin_cases j <;> simp [c,px,py]
    · intro e; rw [u.injective (Subtype.ext (show (u i).val = (u j).val from e))]
    · exact fun e => (pq i j e).elim
    · fin_cases j <;> simp [c,qx,qy]
    · exact fun e => (pq j i e.symm).elim
    · intro e; rw [v.injective (Subtype.ext (show (v i).val = (v j).val from e))]
  have inB (i) : c i ∈ B := by
    rcases i with i|(i|i)
    · fin_cases i <;> simp [c,B,coreSet]
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_union.mpr (.inl (u i).property)))))
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_union.mpr (.inr (v i).property)))))
  let W : Fin r ⊕ Fin s → Finset V := Sum.elim (fun i => inc A univ (u i).val)
    (fun j => out A univ (v j).val)
  let L (z) := W (d z) \ B
  have hall (J : Finset (Fin t)) : J.card ≤ (J.biUnion L).card := by
    by_cases nz : J.Nonempty
    · obtain ⟨z,hz,cap⟩ := loads J nz
      have low : J.card ≤ (L z).card := by
        unfold L
        apply cap.trans; cases d z with
        | inl i => exact (left _ (u i).property).2.2
        | inr j => exact (right _ (v j).property).2.2
      exact low.trans (card_le_card (fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩))
    simp [not_nonempty_iff_eq_empty.mp nz]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have apart (z i) : g z ≠ c i := fun h => (mem_sdiff.mp (gl z)).2 (h.symm ▸ inB i)
  refine ⟨Sum.elim c g,?_,?_⟩
  · rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (inj eq)
    · exact (apart j i (Eq.symm eq)).elim
    · exact (apart i j eq).elim
    · exact congrArg Sum.inr (gi eq)
  · rintro ((i | (i|i))|i) ((j | (j|j))|j) h <;> simp only [Link] at h
    · obtain ⟨rfl,rfl⟩ := h; exact xy
    · subst i; exact (left _ (u j).property).2.1
    · subst j; exact (right _ (v i).property).2.1
    · have a := (mem_sdiff.mp (gl j)).1
      rw [h] at a
      exact (mem_filter.mp a).2
    · have a := (mem_sdiff.mp (gl i)).1
      rw [h] at a
      exact (mem_filter.mp a).2


def Loads (d : Fin t → Fin r ⊕ Fin s) :=
  r ≤ (univ.filter fun z => (d z).isRight).card ∧
  s ≤ (univ.filter fun z => (d z).isLeft).card

omit [DecidableEq V] in
theorem balanced (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (e : Fin k ≃ Shape r s t)
    (shape : ∀ i j, T.Adj i j → Link d (e i) (e j))
    (pos : 0 < r+s) (loads : Loads d)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  classical
  have sz : k = 2+(r+s)+t := by simpa [Shape,Base] using Fintype.card_congr e
  let M := t+r+s
  let X := univ.filter fun z => (d z).isLeft
  let Y := univ.filter fun z => (d z).isRight
  have sy : r ≤ Y.card := loads.1
  have sx : s ≤ X.card := loads.2
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro z h g
    have p := (mem_filter.mp h).2
    have q := (mem_filter.mp g).2
    cases a : d z <;> simp [a] at p q
  have room : 2*(r+s) ≤ M := by
    have u : (X ∪ Y).card ≤ t := by simpa using card_le_univ (X ∪ Y)
    rw [card_union_of_disjoint dis] at u
    unfold M; omega
  obtain ⟨E,o,sub,eq⟩ := orientHost D
  have ch : ((2*M+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*M+2 = 2*k-2 by unfold M;omega];exact chi
  obtain ⟨U,x,hx,y,hy,xy,alt⟩ := jointEdge E.Adj o pos room ch
  suffices ∃ f : Shape r s t → V, Function.Injective f ∧ ∀ i j, Link d i j → E.Adj (f i) (f j) by
    obtain ⟨f,fi,fe⟩ := this
    exact ⟨f ∘ e,fi.comp e.injective,fun i j h => sub _ _ (fe _ _ (shape i j h))⟩
  have ct (J : Finset (Fin t)) : J.card ≤ t := by simpa using card_le_univ J
  rcases alt with h|h|h
  · have l := h.1.trans_le (card_le_card (filter_subset _ _))
    have j := h.2.trans_le (card_le_card (filter_subset _ _))
    apply place E.Adj o d (package E.Adj o U (r:=r) (s:=s) (a:=t) (b:=t) xy l j
      (.inr (.inr ⟨rfl,h⟩)))
    rintro J ⟨z,hz⟩
    exact ⟨z,hz,by cases d z <;> exact ct J⟩
  · rw [show M-r = t-r+r+s by omega] at h
    apply place E.Adj o d (package E.Adj o U (r:=r) (s:=s) (a:=t-r) (b:=t) xy h.1
      (lt_of_le_of_lt (Nat.le_add_left _ _) h.2) (.inr (.inl h.2)))
    intro J ne
    by_cases big : ∃ z ∈ J, (d z).isRight
    · obtain ⟨z,hz,v⟩ := big
      refine ⟨z,hz,?_⟩
      cases a : d z <;> simp [a] at v ⊢
      exact ct J
    push Not at big
    have incl : J ⊆ univ \ Y := fun z hz => mem_sdiff.mpr
      ⟨mem_univ _,fun g => big z hz (mem_filter.mp g).2⟩
    have le := card_le_card incl
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at le
    obtain ⟨z,hz⟩ := ne
    refine ⟨z,hz,?_⟩
    cases d z <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> omega
  · rw [show M-s = t-s+r+s by omega] at h
    apply place E.Adj o d (package E.Adj o U (r:=r) (s:=s) (a:=t) (b:=t-s) xy
      (lt_of_le_of_lt (Nat.le_add_right _ _) h.1) h.2 (.inl h.1))
    intro J ne
    by_cases big : ∃ z ∈ J, (d z).isLeft
    · obtain ⟨z,hz,v⟩ := big
      refine ⟨z,hz,?_⟩
      cases a : d z <;> simp [a] at v ⊢
      exact ct J
    push Not at big
    have incl : J ⊆ univ \ X := fun z hz => mem_sdiff.mpr
      ⟨mem_univ _,fun g => big z hz (mem_filter.mp g).2⟩
    have le := card_le_card incl
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at le
    obtain ⟨z,hz⟩ := ne
    refine ⟨z,hz,?_⟩
    cases d z <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> omega
#print axioms miss
#print axioms paid
#print axioms high
#print axioms low
#print axioms swapSum
#print axioms jointEdge
#print axioms package
#print axioms place
#print axioms balanced
end BurrP1.Twin.JointEdge
