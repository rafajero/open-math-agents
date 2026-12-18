import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A surplus vertex with an escaping successor

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 2026-12-18.
A finite asymmetric relation on an ambient set S. Inside W one assumes
minimum total degree 2t and a vertex of outdegree above t. Each point
of W has an outgoing neighbour somewhere in S. No regularity is needed.
-/
namespace BurrExit
open Finset
open scoped Classical
variable {V : Type} {E : V → V → Prop} {W S : Finset V} {t : ℕ}

theorem exit (ori : ∀ x y, E x y → ¬ E y x)
    (ws : W ⊆ S) (large : ∀ x ∈ W, 2*t ≤ (W.filter (E x)).card + (W.filter (flip E x)).card)
    (sur : ∃ y ∈ W, t < (W.filter (E y)).card)
    (out : ∀ x ∈ W, ∃ w ∈ S, E x w) :
    ∃ y ∈ W, ∃ N ⊆ W.filter (E y), N.card = t+1 ∧
      ∃ x ∈ N, ∃ w ∈ S, E x w ∧ w ∉ N := by
  by_contra no
  let D := fun y => W.filter (E y)
  have closed (y) (my : y ∈ W) (N : Finset V) (sub : N ⊆ D y) (sz : N.card = t+1)
      (x) (mx : x ∈ N) (w) (mw : w ∈ S) (e : E x w) : w ∈ N :=
    of_not_not fun n => no ⟨y,my,N,sub,sz,x,mx,w,mw,e,n⟩
  have ne {x y} (v : E x y) : x ≠ y := by
    rintro rfl
    exact ori _ _ v v
  obtain ⟨y,my,hi⟩ := sur
  obtain ⟨N,sub,sz⟩ := exists_subset_card_eq hi
  obtain ⟨x,mx⟩ := card_pos.mp (show 0 < N.card by omega)
  obtain ⟨v,mv,e⟩ := out x (mem_filter.mp (sub mx)).1
  have iv := closed y my N sub sz x mx v mv e
  obtain ⟨u,mu,f⟩ := out v (mem_filter.mp (sub iv)).1
  have iu := closed y my N sub sz v iv u mu f
  have vu := ne f
  have xv := ne e
  have xu : x ≠ u := by
    rintro rfl
    exact ori _ _ e f
  have three : 2 ≤ t := by
    have c := card_le_card (show ({x,v,u} : Finset V) ⊆ N by
      simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨mx,iv,iu⟩)
    simp [xv,xu,vu] at c
    omega
  have cap (i) (mi : i ∈ W) : (D i).card ≤ t+1 := by
    by_contra! b
    obtain ⟨j,mj⟩ := card_pos.mp (Nat.zero_lt_of_lt b)
    obtain ⟨w,mw,z⟩ := out j (mem_filter.mp mj).1
    have sub1 : {j} ⊆ (D i).erase w := singleton_subset_iff.mpr (mem_erase.mpr ⟨ne z,mj⟩)
    have room : t+1 ≤ ((D i).erase w).card := by
      by_cases a : w ∈ D i
      · have := card_erase_add_one a
        omega
      rw [erase_eq_of_notMem a]
      omega
    obtain ⟨U,lo,up,n⟩ := exists_subsuperset_card_eq sub1 (by simp : ({j} : Finset V).card ≤ t+1) room
    exact notMem_erase _ _ (up (closed i mi U (up.trans (erase_subset _ _)) n j
      (lo (mem_singleton_self _)) w mw z))
  let R := W.filter fun j => ¬∃ i ∈ W, t < (D i).card ∧ j ∈ D i
  have sinks {i} (mi : i ∈ W) (b : t < (D i).card) {j} (mj : j ∈ D i) :
      D j ⊆ (D i).erase j := by
    intro w hw
    obtain ⟨m,r⟩ := mem_filter.mp hw
    have l := cap i mi
    exact mem_erase.mpr ⟨(ne r).symm, closed i mi (D i) Subset.rfl
      (by omega) j mj w (ws m) r⟩
  have rmem : y ∈ R := by
    refine mem_filter.mpr ⟨my,?_⟩
    rintro ⟨i,mi,b,m⟩
    have := card_le_card (sinks mi b m)
    have := card_erase_add_one m
    have := cap i mi
    change t < (D y).card at hi
    omega
  have point (j) (mj : j ∈ R) :
      (R.filter (E j)).card ≤ (R.filter (flip E j)).card ∧
      (t < (D j).card → (R.filter (E j)).card < (R.filter (flip E j)).card) := by
    obtain ⟨m,n⟩ := mem_filter.mp mj
    have l := large j m
    change 2*t ≤ (D j).card + _ at l
    have c := cap j m
    have ineq : W.filter (flip E j) ⊆ R.filter (flip E j) := by
      intro i a
      obtain ⟨ii,ij⟩ := mem_filter.mp a
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨ii,?_⟩,ij⟩
      rintro ⟨v,w,z,g⟩
      have hit : j ∈ D i := mem_filter.mpr ⟨m,ij⟩
      exact n ⟨v,w,z,(mem_erase.mp (sinks w z g hit)).2⟩
    have ll := card_le_card ineq
    by_cases b : t < (D j).card
    · have emp : R.filter (E j) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i a
        obtain ⟨v,r⟩ := mem_filter.mp a
        obtain ⟨i1,i2⟩ := mem_filter.mp v
        exact i2 ⟨j,m,b,mem_filter.mpr ⟨i1,r⟩⟩
      rw [emp,card_empty]
      omega
    have z : (R.filter (E j)).card ≤ (D j).card :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    omega
  have small : (∑ i ∈ R, (R.filter (E i)).card) < ∑ i ∈ R, (R.filter (flip E i)).card :=
    sum_lt_sum (fun i m => (point i m).1) ⟨y,rmem,(point _ rmem).2 hi⟩
  have eq : (∑ i ∈ R, (R.filter (flip E i)).card) = ∑ i ∈ R, (R.filter (E i)).card := by
    simp only [card_filter,flip]
    exact sum_comm
  exact small.ne eq.symm
end BurrExit
