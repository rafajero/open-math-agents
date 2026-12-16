import BTandBU
/- Burr • P02.1.4 L13.5 • BV • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial results. -/
-- BVGrade
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Ascent Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c m : ℕ}
set_option maxHeartbeats 2500000

/- Only earlier path vertices that are kept and actually point to the
pivot consume two units. Later ones already appear in the rank debit. -/
include ori in
theorem keptCost {f : V → ℕ} {p : Fin c → V} (Q : Finset V) (hq : Q ⊆ univ.image p)
    (i : Fin c)
    (r : ∀ j, f (p j) + j.val = c)
    (pay : ∃ q, q < f (p i) ∧
      2*m+1+Terminal.debit A f q (p i) ≤ 2*(inc A (BurrP1.Twin.Spine.pool f q) (p i)).card + q) :
    2*m+2 ≤ 2*(inc A univ (p i) \ Q).card + (c-i.val) +
      2*(((univ.filter fun j : Fin c => j.val < i.val ∧ A (p j) (p i)).image p) ∩ Q).card := by
  obtain ⟨q,lt,fee⟩ := pay
  let I := inc A (BurrP1.Twin.Spine.pool f q) (p i)
  let D := (I ∩ Q).filter fun v => f v < f (p i)
  let L := univ.filter fun j : Fin c => j.val < i.val ∧ A (p j) (p i)
  let K := univ.filter fun j : Fin c => i.val<j.val ∧ j.val<c-q
  have kc : K.card ≤ c-q-(i.val+1) :=
    width K (i.val+1) (c-q) (fun j hj => (mem_filter.mp hj).2)
  have info (v) (hv : v∈D) : q<f v ∧ A v (p i) := by
    obtain ⟨h,_⟩ := mem_filter.mp hv
    obtain ⟨u,b⟩ := mem_inter.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp (hq b)
    obtain ⟨mem,e⟩ := mem_filter.mp u
    have := r j
    have := (mem_filter.mp mem).2
    exact ⟨by omega,e⟩
  have dc : D.card ≤ K.card := by
    apply le_trans _ (card_image_le (f:=p))
    apply card_le_card
    intro v hv
    have e := (info v hv).1
    obtain ⟨h,l⟩ := mem_filter.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp (hq (mem_inter.mp h).2)
    have := r i;have := r j
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩)
  have discount : D.card ≤ Terminal.debit A f q (p i) := by
    apply card_le_card
    intro v hv
    obtain ⟨a,e⟩ := info v hv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,e⟩,
      (mem_filter.mp hv).2.le⟩
  have sub : I ∩ Q ⊆ L.image p ∩ Q ∪ D := by
    intro v h
    obtain ⟨j,_,rfl⟩ := mem_image.mp (hq (mem_inter.mp h).2)
    rcases lt_trichotomy j.val i.val with l|eq|g
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_image_of_mem _
        (mem_filter.mpr ⟨mem_univ _,l,(mem_filter.mp (mem_inter.mp h).1).2⟩),(mem_inter.mp h).2⟩)
    · have e := (mem_filter.mp (mem_inter.mp h).1).2
      rw [Fin.ext eq] at e
      exact False.elim (ori _ _ e e)
    have := r i;have := r j
    exact mem_union_right _ (mem_filter.mpr ⟨h,by omega⟩)
  have total := (card_le_card sub).trans (card_union_le _ _)
  have part := card_sdiff_add_card_inter I Q
  have ext := card_le_card (show I \ Q ⊆ inc A univ (p i) \ Q from
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  have := r i
  change 2*m+1+Terminal.debit A f q (p i) ≤ 2*I.card+q at fee
  change 2*m+2 ≤ 2*(inc A univ (p i) \ Q).card+(c-i.val)+2*(L.image p ∩ Q).card
  omega

include ori in
theorem gradedPath (hc : 0<c) (room : c≤2*m+2)
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ p : Fin c → V, Function.Injective p ∧
      (∀ i j, i.val+1=j.val → A (p i) (p j)) ∧
      ∀ (Q : Finset V), Q ⊆ univ.image p → ∀ i,
        2*m+2 ≤ 2*(inc A univ (p i) \ Q).card + (c-i.val) +
          2*(((univ.filter fun j : Fin c => j.val < i.val ∧ A (p j) (p i)).image p) ∩ Q).card := by
  obtain ⟨f,v,big,path,pay⟩ := chargedRank A ori room chi
  obtain ⟨q,_,h,e⟩ := traceRank _ _ _ _ path (f v-1) v (by omega)
  let p := fun i : Fin c => q (c-1-i.val)
  have r (i : Fin c) : f (p i) + i.val = c := by
    unfold p
    rw [h _ (by omega)]
    omega
  refine ⟨p,?_,?_,fun Q hQ i => keptCost A ori Q hQ i r (pay _ (by have := r i;omega))⟩
  · intro i j eq
    have z := r i
    rw [eq] at z
    have := r j
    exact Fin.ext (by omega)
  intro i j a
  unfold p
  rw [show c-1-i.val=c-1-j.val+1 by omega]
  exact e _ (by omega)

#print axioms keptCost
#print axioms gradedPath
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BVLong
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Ascent Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c n : ℕ}
set_option maxHeartbeats 2500000

/- Adding a terminal vertex handles an odd chromatic lower bound.
Both the set to retain and the earlier senders lift along some. -/
include ori in
theorem longPath (hc : 0<c) (room : c ≤ n+1)
    (chi : ((n+1 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ p : Fin c → V, Function.Injective p ∧
      (∀ i j, i.val+1=j.val → A (p i) (p j)) ∧
      ∀ (Q : Finset V), Q ⊆ univ.image p → ∀ i,
        n+1 ≤ 2*(inc A univ (p i) \ Q).card + (c-i.val) +
          2*(((univ.filter fun j : Fin c => j.val < i.val ∧ A (p j) (p i)).image p) ∩ Q).card := by
  by_cases even : n+1=2*(n/2)+2
  · rw [even] at chi ⊢
    exact gradedPath A ori hc (by omega) chi
  have ch := terminalChi A chi
  rw [show n+2=2*(n/2)+2 by omega] at ch
  have asym : ∀ x y,terminal A x y → ¬ terminal A y x := by
    rintro (_|x) (_|y) <;> simp only [terminal] <;> tauto
  obtain ⟨q,qi,edge,slots⟩ := gradedPath (terminal A) asym (c:=c+1) (by omega) (by omega) ch
  have someAt (i : Fin c) : ∃ x, q i.castSucc=some x := by
    have step := edge i.castSucc i.succ rfl
    cases e : q i.castSucc with
    | some v => exact ⟨v,rfl⟩
    | none =>
      rw [e] at step
      exact False.elim step
  choose p eq using someAt
  have pi : Function.Injective p := by
    intro i j e
    have z := qi (show q i.castSucc=q j.castSucc by rw [eq,eq,e])
    exact Fin.ext (congrArg (fun a : Fin (c+1) => a.val) z)
  refine ⟨p,pi,?_,?_⟩
  · intro i j ij
    have z := edge i.castSucc j.castSucc ij
    rw [eq,eq] at z
    exact z
  intro Q hQ i
  let L := inc (terminal A) univ (q i.castSucc) \ Q.image some
  let R := inc A univ (p i) \ Q
  let J := univ.filter fun j : Fin (c+1) => j.val < i.castSucc.val ∧ terminal A (q j) (q i.castSucc)
  let K := univ.filter fun j : Fin c => j.val < i.val ∧ A (p j) (p i)
  have sub : Q.image some ⊆ univ.image q := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp (hQ hx)
    exact mem_image.mpr ⟨j.castSucc,mem_univ _,eq j⟩
  have ext : L ⊆ R.image some := by
    intro v h
    obtain ⟨mem,off⟩ := mem_sdiff.mp h
    have e := (mem_filter.mp mem).2
    rw [eq] at e
    cases v with
    | none => exact False.elim e
    | some v =>
      exact mem_image_of_mem some (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,
        fun hv => off (mem_image_of_mem some hv)⟩)
  have pre : J.image q ∩ Q.image some ⊆ (K.image p ∩ Q).image some := by
    intro v h
    obtain ⟨left,right⟩ := mem_inter.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp right
    obtain ⟨j,jm,e⟩ := mem_image.mp left
    obtain ⟨lt,a⟩ := (mem_filter.mp jm).2
    change j.val < i.val at lt
    let k : Fin c := ⟨j.val,by omega⟩
    have je : j=k.castSucc := rfl
    rw [je,eq] at e
    rw [je,eq,eq] at a
    exact mem_image_of_mem some (mem_inter.mpr ⟨mem_image.mpr
      ⟨k,mem_filter.mpr ⟨mem_univ _,lt,a⟩,Option.some.inj e⟩,hx⟩)
  have sz : L.card ≤ R.card := (card_le_card ext).trans card_image_le
  have pc : (J.image q ∩ Q.image some).card ≤ (K.image p ∩ Q).card :=
    (card_le_card pre).trans card_image_le
  have price : 2*(n/2)+2 ≤ 2*L.card+(c+1-i.val)+2*(J.image q ∩ Q.image some).card :=
    slots _ sub i.castSucc
  change n+1 ≤ 2*R.card+(c-i.val)+2*(K.image p ∩ Q).card
  omega

#print axioms longPath
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BVTail
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Ascent Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c n : ℕ}
set_option maxHeartbeats 2500000

/- Keep two additional vertices before the path. On its last c vertices,
any missing arc from an earlier position improves the estimate by two. -/
include ori in
theorem booked (hc : 0<c) (room : c+2≤n+1)
    (chi : ((n+1 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ p : Fin (c+2) → V, Function.Injective p ∧
      (∀ i j, i.val+1=j.val → A (p i) (p j)) ∧
      n+1 ≤ 2*(inc A univ (p ⟨0,by omega⟩) \ univ.image p).card+(c+2) ∧
      (let q := fun i : Fin c => p ⟨i.val+2, by omega⟩
       ∀ i, n+1 ≤ 2*(inc A univ (q i) \ univ.image q).card+c+i.val ∧
         ∀ j : Fin c, j.val < i.val → ¬ A (q j) (q i) →
           n+1+2 ≤ 2*(inc A univ (q i) \ univ.image q).card+c+i.val) := by
  obtain ⟨p,pi,step,slots⟩ := longPath A ori (by omega) room chi
  refine ⟨p,pi,step,?_,?_⟩
  · simpa using slots (univ.image p) Subset.rfl ⟨0,by omega⟩
  let shift (i : Fin c) : Fin (c+2) := ⟨i.val+2,by omega⟩
  let q := fun i => p (shift i)
  have sq : univ.image q ⊆ univ.image p := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem p (mem_univ (shift i))
  intro _ i
  let L := inc A univ (q i) \ univ.image q
  let J := univ.filter fun j : Fin (c+2) => j.val < (shift i).val ∧ A (p j) (q i)
  let K := univ.filter fun j : Fin c => j.val < i.val ∧ A (q j) (q i)
  have sub : J.image p ∩ univ.image q ⊆ K.image q := by
    intro v h
    obtain ⟨a,b⟩ := mem_inter.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp b
    obtain ⟨u,hu,e⟩ := mem_image.mp a
    have eq : u=shift j := pi e
    subst u
    obtain ⟨lt,arc⟩ := (mem_filter.mp hu).2
    change j.val+2 < i.val+2 at lt
    exact mem_image_of_mem q (mem_filter.mpr ⟨mem_univ _,by omega,arc⟩)
  have small : (J.image p ∩ univ.image q).card ≤ K.card :=
    (card_le_card sub).trans card_image_le
  have price : n+1 ≤ 2*L.card+(c+2-(i.val+2))+2*(J.image p ∩ univ.image q).card :=
    slots _ sq (shift i)
  have pre (j) (hj : j∈K) : j.val < i.val := (mem_filter.mp hj).2.1
  have size : K.card ≤ i.val := by
    simpa using width K 0 i.val (fun j hj => ⟨by omega,pre j hj⟩)
  constructor
  · change n+1 ≤ 2*L.card+c+i.val
    omega
  intro j lt miss
  have off : j∉K := fun h => miss (mem_filter.mp h).2.2
  have strict := width (insert j K) 0 i.val (by
    intro u hu
    refine ⟨by omega,?_⟩
    rcases mem_insert.mp hu with rfl|h
    · exact lt
    exact pre u h)
  rw [card_insert_of_notMem off] at strict
  change n+1+2 ≤ 2*L.card+c+i.val
  omega

#print axioms booked
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BVRestore
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
def Paid (b : ℕ) (a : Fin 2 → Fin c) (hc : 0<c) :=
  ∃ p : Fin c → V, ∃ g : Fin 2 → V, Function.Injective p ∧ Function.Injective g ∧
    (∀ i z,p i ≠ g z) ∧ (∀ i j,i.val+1=j.val → A (p i) (p j)) ∧
    (∀ z,A (g z) (p (a z))) ∧
    b < (inc A univ (p ⟨0,hc⟩) \ (univ.image p ∪ univ.image g)).card

theorem restorePaid (F : Finset V) (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (hc : 0<c) (onto : Function.Surjective w)
    (exp : Expand (Thirteen.flip A) (b+c-1) 2 F)
    (ok : Paid (fun x y : ↥F => A x.val y.val) b a hc) : Placed A a w := by
  obtain ⟨q,h,qi,hi,dis,path,targets,many⟩ := ok
  let p := fun i => (q i).val
  let g := fun z => (h z).val
  have pi : Function.Injective p := fun _ _ e => qi (Subtype.ext e)
  have gi : Function.Injective g := fun _ _ e => hi (Subtype.ext e)
  have att (z) : A (g z) (p (a z)) ∧ g z ∉ univ.image p := by
    refine ⟨targets z,?_⟩
    intro m
    obtain ⟨i,_,e⟩ := mem_image.mp m
    exact dis i z (Subtype.ext e)
  have size : (univ.image p ∪ univ.image g).card ≤ c+2 :=
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (by simp))
      (card_image_le.trans (by simp)))
  obtain ⟨l,li,la⟩ := privateLeaves A (d:=0) (c:=c) exp size g gi (fun z => (h z).property)
    (fun z => mem_union_right _ (mem_image_of_mem _ (mem_univ z))) w onto
  let o : Fin c := ⟨0,hc⟩
  let L := inc (fun x y : ↥F => A x.val y.val) univ (q o) \ (univ.image q ∪ univ.image h)
  have room : (univ.image l).card < (L.image Subtype.val).card := by
    rw [card_image_of_injective _ Subtype.val_injective]
    exact lt_of_le_of_lt (card_image_le.trans (by simp)) many
  obtain ⟨v,hv,off⟩ := exists_mem_notMem_of_card_lt_card room
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  obtain ⟨mem,fresh⟩ := mem_sdiff.mp hu
  have seats : Seats A (univ.image p) g w l :=
    ⟨li,la⟩
  refine fromParts A p pi a w Fin.elim0 path g l u.val gi att seats o rfl
    (mem_filter.mp mem).2 ?_ ?_ (fun i e => off (mem_image.mpr ⟨i,mem_univ _,e⟩))
  · intro m
    obtain ⟨i,_,e⟩ := mem_image.mp m
    exact fresh (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,Subtype.ext e⟩))
  exact fun j e => fresh (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,Subtype.ext e⟩))
#print axioms restorePaid
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BVSkip
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem cutTwo (a : Fin 2 → Fin c) (hc : 0<c) (ai : Function.Injective a)
    (bound : ∀ z, s+7 ≤ (a z).val ∧ (a z).val ≤ s+8)
    (p : Fin (c+2) → V) (pi : Function.Injective p)
    (walk : ∀ i j,i.val+1=j.val → A (p i) (p j))
    (all : ∀ z (j : Fin c), j.val <(a z).val → A (p ⟨j.val+2,by omega⟩) (p ⟨(a z).val+2,by omega⟩)) :
    ∃ e : Fin c → Fin (c+2), ∃ d : Fin 2 → Fin (c+2),
      Function.Injective (p ∘ e) ∧ Function.Injective (p ∘ d) ∧
      (∀ i z, (p ∘ e) i ≠ (p ∘ d) z) ∧
      (∀ i j,i.val+1=j.val → A (p (e i)) (p (e j))) ∧
      (∀ z,A (p (d z)) (p (e (a z)))) ∧ e ⟨0,hc⟩ = ⟨0,by omega⟩ := by
  let e (i : Fin c) : Fin (c+2) := ⟨if i.val < s+7 then i.val else i.val+2,by split <;> omega⟩
  let d (z : Fin 2) : Fin (c+2) := ⟨(a z).val,by omega⟩
  have lo : ∃ z, (a z).val=s+7 := by
    by_contra! h
    have := bound 0; have := bound 1; have := h 0; have := h 1
    exact (by decide : (0:Fin 2) ≠ 1) (ai (Fin.ext (by omega)))
  refine ⟨e,d,pi.comp ?_,pi.comp ?_,?_,?_,?_,Fin.ext (by simp [e])⟩
  · intro i j h
    have := congrArg Fin.val h
    dsimp [e] at this
    split_ifs at this <;> omega
  · intro z w h
    exact ai (Fin.ext (congrArg (@Fin.val (c+2)) h))
  · intro i z h
    have := congrArg Fin.val (pi h)
    have hz := bound z
    dsimp [e,d] at this
    split at this <;> omega
  · intro i j eq
    by_cases h : j.val=s+7
    · obtain ⟨z,hz⟩ := lo
      have hi : e i = ⟨(s+4)+2,by omega⟩ := Fin.ext (by dsimp [e];split <;> omega)
      have hj : e j = ⟨(a z).val+2,by omega⟩ := Fin.ext (by dsimp [e];split <;> omega)
      rw [hi,hj]
      exact all z ⟨s+4,by omega⟩ (by dsimp; omega)
    apply walk
    dsimp [e]; split_ifs <;> omega
  intro z
  have := bound z
  have hd : d z = ⟨(a z).val-2+2,by omega⟩ := Fin.ext (by dsimp [d];omega)
  have he : e (a z) = ⟨(a z).val+2,by omega⟩ := Fin.ext (by dsimp [e];split <;> omega)
  rw [hd,he]
  exact all z ⟨(a z).val-2,by omega⟩ (by dsimp;omega)
#print axioms cutTwo
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BVCase
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
include ori in
theorem paidNine (a : Fin 2 → Fin c) (hc : 0<c) (hb : 2≤b)
    (ai : Function.Injective a) (pos : ∀ z,(a z).val<s+9)
    (chi : ((c+2*(2+b)+s+1 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) : Paid A b a hc := by
  obtain ⟨p,pi,walk,start,slots⟩ := booked A ori hc (by omega) chi
  let sh (i : Fin c) : Fin (c+2) := ⟨i.val+2,by omega⟩
  let q := p ∘ sh
  let L (i : Fin c) := inc A univ (q i) \ univ.image q
  have cap (i : Fin c) : c+2*(2+b)+s+1 ≤ 2*(L i).card+c+i.val := (slots i).1
  by_cases hall : ∀ J : Finset (Fin 2), J.card ≤ (J.biUnion (L ∘ a)).card
  · obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' (L ∘ a)).mp hall
    refine ⟨q,g,pi.comp ?_,gi,?_,?_,fun z => (mem_filter.mp (mem_sdiff.mp (gl z)).1).2,?_⟩
    · intro i j h
      have := congrArg Fin.val h;dsimp [sh] at this; omega
    · intro i z e
      exact (mem_sdiff.mp (gl z)).2 (mem_image.mpr ⟨_,mem_univ i,e⟩)
    · intro i j e; exact walk (sh i) (sh j) (by dsimp [sh];omega)
    let o : Fin c := ⟨0,hc⟩
    have big := cap o
    have eq : o.val=0 := rfl
    have lim : (univ.image g).card ≤ 2 := card_image_le.trans (by simp)
    have f := card_sdiff_add_card_inter (L o) (univ.image g)
    have r : (L o ∩ univ.image g).card ≤ (univ.image g).card := card_le_card inter_subset_right
    have sub : L o \ univ.image g ⊆ inc A univ (q o) \ (univ.image q ∪ univ.image g) := by
      intro v h; simp [L] at h; simp [h]
    exact lt_of_lt_of_le (by omega : b < (L o \ univ.image g).card) (card_le_card sub)
  push Not at hall
  obtain ⟨J,hJ⟩ := hall
  have size : J.card = 2 := by
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<J.card)
    have sub : L (a z) ⊆ J.biUnion (L ∘ a) := fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩
    have := card_le_card sub;have := cap (a z);have := pos z
    have : J.card ≤ 2 := by simpa using card_le_univ J
    omega
  have full : J=univ := eq_of_subset_of_card_le (subset_univ _) (by simp [size])
  have small (z) : (L (a z)).card ≤ 1 := by
    have hz : z ∈ J := by simp [full]
    have sub : L (a z) ⊆ J.biUnion (L ∘ a) := fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩
    have := card_le_card sub;omega
  have bound (z) : s+7 ≤ (a z).val ∧ (a z).val ≤ s+8 := by
    have := cap (a z);have := pos z;have := small z;omega
  have all (z) (j : Fin c) (lt : j.val < (a z).val) : A (q j) (q (a z)) := by
    by_contra h
    have better : c+2*(2+b)+s+1+2 ≤ 2*(L (a z)).card+c+(a z).val :=
      (slots (a z)).2 j lt h
    have := pos z;have := small z;omega
  obtain ⟨e,d,ei,di,off,path,hit,head⟩ := cutTwo A a hc ai bound p pi walk all
  refine ⟨p ∘ e,p ∘ d,ei,di,off,path,hit,?_⟩
  simp only [Function.comp_apply,head]
  apply lt_of_lt_of_le (show b < (inc A univ (p ⟨0,by omega⟩) \ univ.image p).card by omega)
  apply card_le_card
  intro v h
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun hm => (mem_sdiff.mp h).2 ?_⟩
  rcases mem_union.mp hm with h1|h2
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h1;exact mem_image_of_mem p (mem_univ (e i))
  obtain ⟨z,_,rfl⟩ := mem_image.mp h2;exact mem_image_of_mem p (mem_univ (d z))
#print axioms paidNine
include ori in
theorem insideNine (F : Finset V) (a : Fin 2 → Fin c) (w : Fin b → Fin 2)
    (hc : 0<c) (ai : Function.Injective a) (onto : Function.Surjective w)
    (pos : ∀ z,(a z).val<s+9) (exp : Expand (Thirteen.flip A) (b+c-1) 2 F)
    (bad : ¬ Density.colours A F (c+2*(2+b)+s)) : Placed A a w := by
  have hb : 2≤b := by simpa using Fintype.card_le_of_surjective w onto
  exact restorePaid A F a w hc onto exp (paidNine _ (fun x y => ori x.val y.val)
    a hc hb ai pos (restrictedChi A ori F (by omega) bad))
#print axioms insideNine
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
