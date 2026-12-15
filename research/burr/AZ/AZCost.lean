import AZChoice
namespace BurrP1.Twin.Spine.Rebate
open DownCut
open Ascent Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}
variable {r : Fin c} {p : Fin c → V} {w : V} {f : V → ℕ}
  (ori : ∀ x y, A x y → ¬ A y x) (ok : DownCut.Stage A r.val a m r.val f)
  (size : r.val+a+1=c) (tr : Line A f r a p w) (budget : c+d=m+1)


set_option maxHeartbeats 3500000 in
include ori ok size tr budget in
/-- The final cut compensates both units charged to each earlier sender.
    At smaller cuts the index alone bounds their number. -/
theorem armCost (hr : 1≤r.val) (back : ReturnSafe A f r p w) (i : Fin c) (ir : r.val ≤ i.val)
    (high : r.val+2*a ≤ 2*i.val+2+2*n) :
    d ≤ (inc A univ (p i) \ insert w (univ.image p)).card+n := by
  obtain ⟨t,ts,lt,cnt,more⟩ := ok.strong _ (tr.positive i)
  let B := insert w (univ.image p)
  let J := inc A (pool f t) (p i) ∩ B
  let D := univ.filter fun j : Fin c => j.val < i.val ∧ p j∈J
  let K := univ.filter fun j : Fin c => i.val < j.val
  let W := if i.val=r.val then (∅ : Finset V) else {w}
  have what (j) (v : j∈D) : j.val < i.val-1 ∧ t<f (p j) := by
    obtain ⟨ji,jm⟩ := (mem_filter.mp v).2
    obtain ⟨pl,e⟩ := mem_filter.mp (mem_inter.mp jm).1
    have nl : j.val+1≠i.val := fun k => ori _ _ e (tr.path _ _ k)
    exact ⟨by omega,(mem_filter.mp pl).2.resolve_left (tr.positive j).ne'⟩
  have dc : D.card ≤ i.val-1 := by
    have := width D 0 (i.val-1) fun j hj => ⟨by omega,(what j hj).1⟩
    omega
  have kc : K.card ≤ c-(i.val+1) :=
    width K (i.val+1) c fun j h => ⟨(mem_filter.mp h).2,j.isLt⟩
  have sub : J ⊆ W ∪ (D.image p ∪ K.image p) := by
    intro v hv
    obtain ⟨l,b⟩ := mem_inter.mp hv
    have e := (mem_filter.mp l).2
    rcases mem_insert.mp b with ew|k
    · subst v;apply mem_union_left;unfold W;split
      next eq =>
        rw [Fin.ext eq] at e
        exact False.elim (ori _ _ tr.br e)
      exact mem_singleton_self _
    obtain ⟨j,_,rfl⟩ := mem_image.mp k
    apply mem_union_right
    rcases lt_trichotomy j.val i.val with h|h|h
    · exact mem_union_left _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,h,hv⟩))
    · rw [Fin.ext h] at e;exact False.elim (ori _ _ e e)
    exact mem_union_right _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,h⟩))
  have bound : J.card ≤ W.card+D.card+K.card := by
    have u := (card_le_card sub).trans (card_union_le _ _)
    have := card_union_le (D.image p) (K.image p)
    have := card_image_le (f:=p) (s:=D)
    have := card_image_le (f:=p) (s:=K)
    omega
  have wc : W.card=(if i.val=r.val then 0 else 1) := by unfold W;split <;> simp
  have discount : D.card ≤ Terminal.debit A f t (p i) := by
    rw [← card_image_of_injective D tr.inj]
    unfold Terminal.debit
    apply card_le_card
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨ji,jm⟩ := (mem_filter.mp hj).2
    have arc := (mem_filter.mp (mem_inter.mp jm).1).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(what j hj).2⟩,
      arc⟩,(tr.strict j i ji).le⟩
  have part : (inc A (pool f t) (p i) \ B).card+J.card=(inc A (pool f t) (p i)).card :=
    card_sdiff_add_card_inter _ _
  have ext := card_le_card (show inc A (pool f t) (p i) \ B ⊆ inc A univ (p i) \ B from
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  change d ≤ (inc A univ (p i) \ B).card+n
  by_cases eq : t=r.val
  · obtain ⟨twice,once⟩ := more eq
    by_cases hit : w ∈ J
    · obtain ⟨aW,eW⟩ := mem_filter.mp (mem_inter.mp hit).1
      have wp := tr.wp
      have gt := (mem_filter.mp aW).2.resolve_left (by omega)
      by_cases gt' : f (p i)<f w
      · have cap := back i ir eW gt'
        have one : W.card≤1 := by rw [wc];split <;> omega
        clear * - cap part ext budget bound kc dc ir discount size one once hr
        omega
      have ds : insert w (D.image p) ⊆
          (inc A (High f t) (p i)).filter fun y => f y≤f (p i) := by
        apply insert_subset
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,gt⟩,eW⟩,by omega⟩
        intro v hv
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
        obtain ⟨ji,jm⟩ := (mem_filter.mp hj).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(what j hj).2⟩,
          (mem_filter.mp (mem_inter.mp jm).1).2⟩,(tr.strict j i ji).le⟩
      have ne : w∉D.image p := by
        intro a;obtain ⟨j,_,e⟩ := mem_image.mp a;exact tr.sep j e
      have cash : D.card+1≤Terminal.debit A f t (p i) := by
        have u := card_le_card ds
        rw [card_insert_of_notMem ne,card_image_of_injective _ tr.inj] at u
        exact u
      have one : W.card≤1 := by rw [wc];split <;> omega
      clear * - part ext budget bound kc high cash one twice
      omega
    have empty : J ⊆ D.image p ∪ K.image p := by
      intro v hv
      apply (mem_union.mp (sub hv)).resolve_left
      unfold W;split
      · simp
      intro h
      exact hit ((mem_singleton.mp h : v=w) ▸ hv)
    have ub : J.card≤D.card+K.card := by
      have := (card_le_card empty).trans (card_union_le _ _)
      exact this.trans (Nat.add_le_add card_image_le card_image_le)
    clear * - part ext budget ub kc high discount twice
    omega
  clear * - cnt part ext budget wc bound kc dc ir high discount ts size eq
  have wl : W.card ≤ 1 := by rw [wc];split <;> omega
  simp only [TightStage.cost,if_neg eq] at cnt
  omega
#print axioms armCost

end BurrP1.Twin.Spine.Rebate
