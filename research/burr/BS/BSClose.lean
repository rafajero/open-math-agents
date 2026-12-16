import BSStart
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b n l : ℕ}
set_option maxHeartbeats 2400000

/-- Starting at a prescribed vertex under a minimum output assumption. -/
theorem walkFrom (U : Finset V) (x : V) (xu : x ∈ U) (l : ℕ) (hl : 0 < l)
    (deg : ∀ y ∈ U, l ≤ (out A U y).card) :
    ∃ q : Fin l → V, Function.Injective q ∧ (∀ i, q i ∈ U) ∧
      (∀ i j,i.val+1=j.val → A (q i) (q j)) ∧ q ⟨0,hl⟩=x := by
  induction l generalizing U x with
  | zero => omega
  | succ l ih =>
    by_cases pos : l=0
    · subst l
      exact ⟨fun _ => x,fun i j _ => Fin.ext (by omega),fun _ => xu,fun i j h => by omega,rfl⟩
    obtain ⟨y,hy,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset V).card < (out A U x).card by rw [card_singleton];have := deg _ xu;omega)
    obtain ⟨yu,xy⟩ := mem_filter.mp hy
    have sub : y ∈ U.erase x := mem_erase.mpr ⟨by simpa using ne,yu⟩
    have smaller (v) (hv : v ∈ U.erase x) : l ≤ (out A (U.erase x) v).card := by
      have cover : out A U v ⊆ insert x (out A (U.erase x) v) := by
        intro z hz
        obtain ⟨zu,e⟩ := mem_filter.mp hz
        by_cases same : z=x
        · exact mem_insert.mpr (.inl same)
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨same,zu⟩,e⟩)
      have := (deg v (mem_erase.mp hv).2).trans ((card_le_card cover).trans (card_insert_le _ _))
      omega
    obtain ⟨p,pi,ps,pe,beg⟩ := ih _ y sub (by omega) smaller
    have fresh : x ∉ univ.image p := by
      intro h
      obtain ⟨i,_,e⟩ := mem_image.mp h
      exact (mem_erase.mp (ps i)).1 e
    obtain ⟨q,qi,qe,first,tail⟩ := startWith A x p pi pe fresh
      (fun i hi => by rw [show i=⟨0,by omega⟩ from Fin.ext hi,beg];exact xy)
    refine ⟨q,qi,?_,qe,first⟩
    intro i
    cases i using Fin.cases with
    | zero => rw [first];exact xu
    | succ i => rw [tail];exact (mem_erase.mp (ps i)).2
#print axioms walkFrom

variable [Fintype V]

include ori in
/-- Keep the second parent off the tail, starting beside it or immediately before
    its target. Each extra vertex in the block costs one extra common successor. -/
theorem avoidPairMore (U : Finset V) (x z : V) (xu : x ∈ U) (zu : z ∈ U) (ne : z ≠ x)
    (hn : n=5 ∨ n=6) (hc : 7 ≤ c)
    (gap : Gap A (b+c-1) U) (hb : 2 ≤ b) {e : ℕ} (size : U.card ≤ 2*(b+c-1)+e)
    (five : n=5 → 4+e ≤ ((out A U x) ∩ (out A U z)).card)
    (six : n=6 → A z x ∧ 5+e ≤ (out A U x).card) :
    ∃ q : Fin (c-n) → V, Function.Injective q ∧
      (∀ i, q i ∈ U) ∧ (∀ i j,i.val+1=j.val → A (q i) (q j)) ∧
      q ⟨0,by omega⟩ = x ∧ z ∉ univ.image q ∧ A z (q ⟨6-n,by omega⟩) := by
  by_cases tiny : c-n=1
  · have edge := (six (by omega)).1
    refine ⟨fun _ => x,fun i j _ => Fin.ext (by omega),fun _ => xu,fun i j h => by omega,
      rfl,?_,edge⟩
    intro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    exact ne eq.symm
  let D := b+c-1
  have room : 8 ≤ D := by unfold D;omega
  let B : Finset V := {z,x}
  have szB : B.card=2 := by simp [B,ne]
  have sb : B ⊆ U := insert_subset zu (singleton_subset_iff.mpr xu)
  let R := U \ B
  have len : R.card+2=U.card := by rw [←szB];exact card_sdiff_add_card_eq_card sb
  have low (y) (hy : y ∈ U) : D ≤ (inc A U y).card+1 := by
    obtain ⟨up,bill,_⟩ := gap.2 y hy
    unfold D;omega
  have non : R.Nonempty := by
    have := low _ xu
    have := card_le_card (show inc A U x ⊆ U from filter_subset _ _)
    exact card_pos.mp (by omega)
  have deg (y) (hy : y ∈ R) : D-3 ≤ (inc A R y).card := by
    have sub : inc A U y ⊆ inc A R y ∪ B := by
      intro v hv
      obtain ⟨vu,a⟩ := mem_filter.mp hv
      by_cases vb : v∈B
      · exact mem_union_right _ vb
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨vu,vb⟩,a⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    have := low _ (mem_sdiff.mp hy).1
    omega
  let l := c-n-1
  have hl : 0<l := by unfold l;omega
  obtain ⟨S,sr,large,starts⟩ := startSet A ori R non (D-3) deg l hl (by unfold l D;omega)
  have missed : (R \ S).card ≤ 3+e := by
    have := card_sdiff_add_card_eq_card sr
    unfold D at large
    omega
  have common : ∃ v ∈ S, A x v ∧ (n=5 → A z v) := by
    rcases hn with h|h
    · have sub : (out A U x) ∩ (out A U z) ⊆ R := by
        intro v hv
        obtain ⟨u,w⟩ := mem_inter.mp hv
        obtain ⟨vu,a⟩ := mem_filter.mp u
        have d := (mem_filter.mp w).2
        refine mem_sdiff.mpr ⟨vu,?_⟩
        intro mem
        rcases mem_insert.mp mem with rfl|mem
        · exact ori _ _ d d
        obtain rfl := mem_singleton.mp mem
        exact ori _ _ a a
      obtain ⟨v,hv,live⟩ := exists_mem_notMem_of_card_lt_card
        (show (R \ S).card < ((out A U x) ∩ (out A U z)).card by have := five h;omega)
      obtain ⟨u,w⟩ := mem_inter.mp hv
      exact ⟨v,by by_contra bad;exact live (mem_sdiff.mpr ⟨sub hv,bad⟩),
        (mem_filter.mp u).2,fun _ => (mem_filter.mp w).2⟩
    obtain ⟨v,hv,live⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert z (R \ S)).card < (out A U x).card by
        have := card_insert_le z (R \ S)
        have := (six h).2
        omega)
    obtain ⟨vu,a⟩ := mem_filter.mp hv
    have vr : v ∈ R := by
      refine mem_sdiff.mpr ⟨vu,?_⟩
      intro mem
      rcases mem_insert.mp mem with eq|mem
      · exact live (mem_insert.mpr (.inl eq))
      obtain rfl := mem_singleton.mp mem
      exact ori _ _ a a
    exact ⟨v,by by_contra bad;exact live (mem_insert_of_mem (mem_sdiff.mpr ⟨vr,bad⟩)),
      a,fun _ => by omega⟩
  obtain ⟨v,vs,xv,zv⟩ := common
  obtain ⟨p,pi,ps,pe,beg⟩ := starts v vs
  have prop (i) : p i ∈ U ∧ p i ∉ B := mem_sdiff.mp (sr (ps i))
  have fresh : x ∉ univ.image p := by
    intro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    exact (prop i).2 (by rw [eq];simp [B])
  obtain ⟨q,qi,qe,first,tail⟩ := startWith A x p pi pe fresh
    (fun i hi => by rw [show i=⟨0,hl⟩ from Fin.ext hi,beg];exact xv)
  let idx (i : Fin (c-n)) : Fin (l+1) := ⟨i.val,by unfold l;omega⟩
  have qs (i) : q i ∈ U := by
    cases i using Fin.cases with
    | zero => rw [first];exact xu
    | succ i => rw [tail];exact (prop i).1
  have qz : z ∉ univ.image q := by
    intro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    cases i using Fin.cases with
    | zero => rw [first] at eq;exact ne eq.symm
    | succ i => rw [tail] at eq;exact (prop i).2 (by rw [eq];simp [B])
  have idxi : Function.Injective idx :=
    fun _ _ h => Fin.ext (congrArg (fun j : Fin (l+1) => j.val) h)
  refine ⟨q ∘ idx,qi.comp idxi,fun i => qs _,fun i j h => qe _ _ h,first,?_,?_⟩
  · intro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    exact qz (mem_image.mpr ⟨idx i,mem_univ _,eq⟩)
  change A z (q ⟨6-n,by omega⟩)
  rcases hn with h|h
  · rw [show (⟨6-n,by omega⟩ : Fin (l+1))=(⟨0,hl⟩ : Fin l).succ from Fin.ext (by simp [h]),
        tail,beg]
    exact zv h
  rw [show (⟨6-n,by omega⟩ : Fin (l+1))=0 from Fin.ext (by simp [h]),first]
  exact (six h).1

#print axioms avoidPairMore

include ori in
theorem avoidPair (U : Finset V) (x z : V) (xu : x ∈ U) (zu : z ∈ U) (ne : z ≠ x)
    (hn : n=5 ∨ n=6) (hc : 7 ≤ c)
    (gap : Gap A (b+c-1) U) (hb : 2 ≤ b) (size : U.card ≤ 2*(b+c-1))
    (five : n=5 → 4 ≤ ((out A U x) ∩ (out A U z)).card)
    (six : n=6 → A z x ∧ 5 ≤ (out A U x).card) :
    ∃ q : Fin (c-n) → V, Function.Injective q ∧
      (∀ i, q i ∈ U) ∧ (∀ i j,i.val+1=j.val → A (q i) (q j)) ∧
      q ⟨0,by omega⟩ = x ∧ z ∉ univ.image q ∧ A z (q ⟨6-n,by omega⟩) :=
  avoidPairMore A ori U x z xu zu ne hn hc gap hb (e:=0) size five six

#print axioms avoidPair
end BurrP1.Twin.Spine.Multi.Seven
