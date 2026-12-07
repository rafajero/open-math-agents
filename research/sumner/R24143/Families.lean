import EightLeaves

open Finset
namespace Sumner.Repeated
variable {L P : Type} [Fintype L] [DecidableEq L] [DecidableEq P]

def fiber (key : L → P × Bool) (e : P × Bool) := univ.filter fun l => key l = e
def groups (key : L → P × Bool) (S : Finset L) (b : Bool) :=
  (S.image key).filter fun e => e.2 = b

structure Obstruction (key : L → P × Bool) (pin : P × Bool) (S : Finset L) : Prop where
  omitted : pin ∉ S.image key
  separate : ∀ p, (p,true) ∈ S.image key → (p,false) ∉ S.image key
  few : Fintype.card L - S.card < 4
  capacity : ∀ b, (groups key S b).card ≤ 2*(3-(Fintype.card L-S.card))+1

omit [Fintype L] [DecidableEq L] in
private theorem partition (key : L → P × Bool) (S : Finset L) :
    (groups key S true).card + (groups key S false).card = (S.image key).card := by
  simpa [groups] using card_filter_add_card_filter_not (s:=S.image key) (p:=fun e => e.2=true)

private theorem weightBound (key : L → P × Bool) (S : Finset L) (w : ℕ)
    (bounds : ∀ e ∈ S.image key, (fiber key e).card ≤ w) : S.card ≤ (S.image key).card*w := by
  have sub : S ⊆ (S.image key).biUnion (fiber key) := by
    intro l hl
    exact mem_biUnion.mpr ⟨key l,mem_image_of_mem _ hl,by simp [fiber]⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum bounds).trans_eq (by simp)))

private theorem room (key : L → P × Bool) {pin : P × Bool} {S : Finset L}
    (obs : Obstruction key pin S) :
    S ⊆ univ \ fiber key pin ∧ (fiber key pin).card ≤ Fintype.card L-S.card := by
  have sub : S ⊆ univ \ fiber key pin := by
    intro l hl
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => obs.omitted ((mem_filter.mp h).2 ▸ mem_image_of_mem key hl)⟩
  have h := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at h
  have := card_le_univ (fiber key pin)
  exact ⟨sub,by omega⟩

private theorem fixed (key : L → P × Bool) {pin : P × Bool} {S : Finset L}
    (obs : Obstruction key pin S) (eq : (fiber key pin).card = Fintype.card L-S.card) :
    S = univ \ fiber key pin := by
  apply eq_of_subset_of_card_le (room key obs).1
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  have := card_le_univ S
  omega

private theorem survives (key : L → P × Bool) {e pin : P × Bool}
    (live : e ∈ univ.image key) (ne : e ≠ pin) :
    e ∈ (univ \ fiber key pin).image key := by
  obtain ⟨l,_,rfl⟩ := mem_image.mp live
  exact mem_image_of_mem _ (by simp [fiber,ne])

private theorem oneSide (key : L → P × Bool) (S : Finset L) (b : Bool) (w : ℕ)
    (bounds : ∀ e ∈ groups key S b, (fiber key e).card ≤ w) :
    (S.filter fun l => (key l).2=b).card ≤ (groups key S b).card*w := by
  have e : (S.filter fun l => (key l).2=b).image key = groups key S b := by
    ext a
    simp only [groups,mem_filter,mem_image]
    constructor
    · rintro ⟨l,⟨hl,hb⟩,rfl⟩; exact ⟨⟨l,hl,rfl⟩,hb⟩
    · rintro ⟨⟨l,hl,rfl⟩,hb⟩; exact ⟨l,⟨hl,hb⟩,rfl⟩
  exact (weightBound key _ w (by rwa [e])).trans_eq (by rw [e])

omit [Fintype L] [DecidableEq L] [DecidableEq P] in
private theorem sidePartition (key : L → P × Bool) (S : Finset L) (b : Bool) :
    (S.filter fun l => (key l).2=b).card + (S.filter fun l => (key l).2=(!b)).card = S.card := by
  cases b
  · simpa using card_filter_add_card_filter_not (s:=S) (p:=fun l => (key l).2=false)
  · simpa using card_filter_add_card_filter_not (s:=S) (p:=fun l => (key l).2=true)

/-- An anchor of weight two forces its entire complement to be the only
possible deficient set when at least eight leaves have signed weight at most two. -/
theorem two_fixed (key : L → P × Bool) (hk : 8 ≤ Fintype.card L)
    (bound : ∀ e, (fiber key e).card ≤ 2) {pin : P × Bool}
    (hp : (fiber key pin).card=2) {S : Finset L} (o : Obstruction key pin S) :
    Fintype.card L-S.card=2 ∧ S = univ \ fiber key pin := by
  have r := (room key o).2
  have h := weightBound key S 2 (fun e _ => bound e)
  have p := partition key S
  have t := o.capacity true
  have f := o.capacity false
  have d := o.few
  have le := card_le_univ S
  have eq : Fintype.card L-S.card=2 := by omega
  exact ⟨eq,fixed key o (hp.trans eq.symm)⟩

/-- A rule for choosing the root and, when needed, three marked parents.
The obligations `plain` and `guard` are discharged by actual core copies. -/
theorem forceRepeated (key : L → P × Bool) (hk : 9 ≤ Fintype.card L)
    (repeated : ¬ Function.Injective (fun l => (key l).1))
    (plain : ∀ e ∈ univ.image key, ∃ S, Obstruction key e S)
    (guard : ∀ e ∈ univ.image key, ∀ b i j t, i≠j → i≠t → j≠t →
      ∃ S, Obstruction key e S ∧ (Fintype.card L - S.card = 2 →
        ¬ ((i,b)∈S.image key ∧ (j,b)∈S.image key ∧ (t,b)∈S.image key))) : False := by
  classical
  let all := univ.image key
  have non : all.Nonempty := by
    obtain ⟨l,_⟩ := card_pos.mp (show 0<(univ : Finset L).card by rw [card_univ]; omega)
    exact ⟨key l,mem_image_of_mem key (mem_univ _)⟩
  obtain ⟨e,he,hmax⟩ := exists_max_image all (fun x => (fiber key x).card) non
  let w := (fiber key e).card
  have bound (x : P × Bool) : (fiber key x).card ≤ w := by
    by_cases hx : x∈all
    · exact hmax x hx
    · have z : fiber key x = ∅ := eq_empty_iff_forall_notMem.mpr (fun l h =>
        hx ((mem_filter.mp h).2 ▸ mem_image_of_mem key (mem_univ l)))
      simp [z]
  have ew : 0<w := by
    obtain ⟨l,_,rfl⟩ := mem_image.mp he
    exact card_pos.mpr ⟨l,by simp [fiber]⟩
  obtain ⟨S,o⟩ := plain e he
  have r := (room key o).2
  change w ≤ _ at r
  have few := o.few
  have size := card_le_univ S
  by_cases w1 : w=1
  · have mix : ∃ i j, i ≠ j ∧ (key i).1=(key j).1 := by
      by_contra! no
      exact repeated (fun i j h => by by_contra ne; exact no i j ne h)
    obtain ⟨i,j,ij,same⟩ := mix
    have unique (a b : L) (h : key a=key b) : a=b := by
      by_contra ne
      have sz := bound (key a)
      have sub : ({a,b} : Finset L) ⊆ fiber key (key a) := by
        intro l hl; rcases mem_insert.mp hl with rfl|hl <;> simp_all [fiber]
      have c := card_le_card sub
      rw [card_pair ne] at c; omega
    have sign : (key i).2≠(key j).2 := fun eq => ij (unique i j (Prod.ext same eq))
    obtain ⟨l,li,lj⟩ : ∃ l : L, l≠i ∧ l≠j := by
      by_contra! h
      have sub : (univ : Finset L) ⊆ {i,j} := by
        intro a _; by_cases hi : a=i
        · simp [hi]
        · simp [h a hi]
      have := card_le_card sub
      rw [card_pair ij,card_univ] at this; omega
    obtain ⟨U,u⟩ := plain (key l) (mem_image_of_mem key (mem_univ _))
    have wl : (fiber key (key l)).card=1 := by
      have := bound (key l)
      have : 0<(fiber key (key l)).card := card_pos.mpr ⟨l,by simp [fiber]⟩
      omega
    have rr := (room key u).2
    have d2 : 2 ≤ Fintype.card L-U.card := by
      by_contra! bad
      have eq := fixed key u (by omega)
      have h1 := survives key (mem_image_of_mem key (mem_univ i)) (fun h => li (unique i l h).symm)
      have h2 := survives key (mem_image_of_mem key (mem_univ j)) (fun h => lj (unique j l h).symm)
      rw [←eq] at h1 h2
      generalize ei : key i = a at h1 same sign
      generalize ej : key j = b at h2 same sign
      obtain ⟨p,x⟩ := a; obtain ⟨q,y⟩ := b
      dsimp at same sign; subst q
      cases x <;> cases y <;> first | contradiction | exact u.separate p h1 h2 | exact u.separate p h2 h1
    have s := weightBound key U 1 (fun e _ => by simpa [w1] using bound e)
    have hp := partition key U
    have hp1 := u.capacity true; have hp2 := u.capacity false; have dd := u.few
    have := card_le_univ U
    omega
  by_cases w2 : w=2
  · have lim (x) : (fiber key x).card≤2 := by simpa [w2] using bound x
    have hp : (fiber key e).card=2 := w2
    have fix := two_fixed key (by omega) lim hp o
    have noThree (a : P × Bool) (ha : a∈all) (wa : (fiber key a).card=2) (b : Bool) :
        (groups key (univ \ fiber key a) b).card ≤ 2 := by
      by_contra! over
      obtain ⟨i,j,t,hi,hj,ht,ij,it,jt⟩ := two_lt_card_iff.mp over
      obtain ⟨u,hu⟩ := mem_filter.mp hi
      obtain ⟨v,hv⟩ := mem_filter.mp hj
      obtain ⟨z,hz⟩ := mem_filter.mp ht
      obtain ⟨i,x⟩ := i; obtain ⟨j,y⟩ := j; obtain ⟨t,s⟩ := t
      dsimp at hu hv hz; subst x; subst y; subst s
      obtain ⟨U,ou,avoid⟩ := guard a ha b i j t (fun h => ij (by rw [h]))
        (fun h => it (by rw [h])) (fun h => jt (by rw [h]))
      obtain ⟨d,eq⟩ := two_fixed key (by omega) lim wa ou
      exact avoid d (eq ▸ ⟨u,v,z⟩)
    have atMost (b) : (groups key S b).card≤2 := by rw [fix.2]; exact noThree e he hp b
    let b := e.2
    have sideSplit : (S.filter fun l => (key l).2=b).card +
        (S.filter fun l => (key l).2=(!b)).card = S.card := by
      exact sidePartition key S b
    have sideLe (s) := oneSide key S s 2 (fun x _ => lim x)
    have big : 2 < (S.filter fun l => (key l).2=(!b)).card := by
      have := sideLe b; have := atMost b; omega
    obtain ⟨a,ha,wa⟩ : ∃ a ∈ groups key S (!b), (fiber key a).card=2 := by
      by_contra! none
      have small := oneSide key S (!b) 1 (fun x hx => by have := lim x; have := none x hx; omega)
      have := atMost (!b); omega
    have alive : a∈all := image_subset_image (subset_univ S) (mem_filter.mp ha).1
    have sideEq : (groups key S b).card = 2 := by
      have := sideLe b; have := sideLe (!b); have := atMost b; have := atMost (!b); omega
    have opposite : a.2 ≠ b := by rw [show a.2 = !b from (mem_filter.mp ha).2]; exact Bool.not_ne_self _
    let U := univ \ fiber key a
    have ss : insert e (groups key S b) ⊆ groups key U b := by
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact mem_filter.mpr ⟨survives key he (fun h => opposite (congrArg Prod.snd h.symm)),rfl⟩
      · obtain ⟨live,xb⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨survives key (image_subset_image (subset_univ S) live)
          (fun h => opposite (h ▸ xb)),xb⟩
    have ne : e∉groups key S b := fun h => o.omitted (mem_filter.mp h).1
    have c := card_le_card ss
    rw [card_insert_of_notMem ne,sideEq] at c
    have le : (groups key U b).card ≤ 2 := noThree a alive wa b; omega
  have w3 : w=3 := by omega
  have d3 : Fintype.card L-S.card=3 := by omega
  have ca (b) : (groups key S b).card≤1 := by simpa [d3] using o.capacity b
  let b := e.2
  have split : (S.filter fun l => (key l).2=b).card +
      (S.filter fun l => (key l).2=(!b)).card = S.card := by
    exact sidePartition key S b
  have side (s) := oneSide key S s 3 (fun x _ => by simpa [w3] using bound x)
  have both : (S.filter fun l => (key l).2=b).card=3 ∧
      (S.filter fun l => (key l).2=(!b)).card=3 := by
    have := ca b; have := ca (!b); have := side b; have := side (!b); omega
  obtain ⟨a,ha,wa⟩ : ∃ a ∈ groups key S (!b), (fiber key a).card=3 := by
    by_contra! none
    have small := oneSide key S (!b) 2 (fun x hx => by have := bound x; have := none x hx; omega)
    have := ca (!b); omega
  have caPos : 0<(groups key S b).card := by have := side b; omega
  obtain ⟨x,hx⟩ := card_pos.mp caPos
  obtain ⟨U,u⟩ := plain a (image_subset_image (subset_univ S) (mem_filter.mp ha).1)
  have d := (room key u).2; have du := u.few
  have eqD : Fintype.card L-U.card=3 := by omega
  have eq := fixed key u (wa.trans eqD.symm)
  have opposite : a.2≠b := by rw [show a.2 = !b from (mem_filter.mp ha).2]; exact Bool.not_ne_self _
  have pinmem : e ∈ groups key U b := mem_filter.mpr ⟨eq ▸ survives key he
    (fun h => opposite (congrArg Prod.snd h.symm)),rfl⟩
  obtain ⟨xs,xb⟩ := mem_filter.mp hx
  have xmem : x ∈ groups key U b := mem_filter.mpr ⟨eq ▸ survives key (image_subset_image (subset_univ S) xs)
    (fun h => opposite (h ▸ xb)),xb⟩
  have ne : e≠x := fun h => o.omitted (h ▸ xs)
  have two := one_lt_card_iff.mpr ⟨e,x,pinmem,xmem,ne⟩
  have := u.capacity b
  omega
end Sumner.Repeated
