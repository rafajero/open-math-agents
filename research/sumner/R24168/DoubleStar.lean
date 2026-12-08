import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
open Finset
open scoped BigOperators
namespace Sumner68
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
def Tour := (∀ x, ¬ R x x) ∧ ∀ x y, x ≠ y → (R x y ↔ ¬ R y x)
def out (S : Finset V) (a : V) := S.filter (R a)
def inc (S : Finset V) (a : V) := S.filter (fun w => R w a)
theorem split (T : Tour R) {S : Finset V} {a : V} (ha : a∈S) :
    (out R S a).card + (inc R S a).card + 1 = S.card := by
  have e : out R S a ∪ inc R S a = S.erase a := by
    ext x
    by_cases h : x=a
    · subst x; simp [out,inc,T.1]
    · by_cases g : R x a <;> simp [out,inc,h,g,(T.2 a x (Ne.symm h)),and_or_left]
  have dis : Disjoint (out R S a) (inc R S a) := by
    apply disjoint_left.mpr
    intro x hx hy
    have f := (mem_filter.mp hx).2
    have g := (mem_filter.mp hy).2
    by_cases h : a=x
    · subst x; exact T.1 a f
    · exact (T.2 a x h).mp f g
  rw [←card_union_of_disjoint dis,e,card_erase_add_one ha]
theorem pivot (T : Tour R) (S : Finset V) (k : ℕ) (size : 2*k < S.card) :
    ∃ a∈S,k ≤ (out R S a).card := by
  by_contra! no
  have eq : (∑ a ∈ S,(out R S a).card) = ∑ a ∈ S,(inc R S a).card := by
    simp only [out,inc,card_filter];exact sum_comm
  have lt := sum_lt_sum_of_nonempty (card_pos.mp (by omega : 0<S.card))
    (fun a ha => show (out R S a).card < (inc R S a).card by
      have := split R T ha; have := no a ha; omega)
  exact (ne_of_lt lt) eq
def Fits (S : Finset V) (m k : ℕ) := ∃ a∈S, ∃ v∈S, R a v ∧ ∃ A B : Finset V,
  A ⊆ (inc R S v).erase a ∧ B ⊆ (out R S a).erase v ∧ Disjoint A B ∧ A.card=m ∧ B.card=k
theorem ordered (T : Tour R) (S : Finset V) (m k : ℕ) (hk : 0<k) (hm : k≤m)
    (sz : S.card=2*(m+k)+1) : Fits R S m k := by
  have build {v a : V} (av : a∈inc R S v) (vs : v∈S) (B : Finset V)
      (bs : B ⊆ (out R S a).erase v) (bc : B.card=k)
      (room : m ≤ (((inc R S v).erase a) \ B).card) : Fits R S m k := by
    obtain ⟨A,sub,ac⟩ := le_card_iff_exists_subset_card.mp room
    exact ⟨a,(mem_filter.mp av).1,v,vs,(mem_filter.mp av).2,A,B,
      fun x hx => (mem_sdiff.mp (sub hx)).1,bs,
      disjoint_left.mpr (fun x hx => (mem_sdiff.mp (sub hx)).2),ac,bc⟩
  by_cases high : ∃ v∈S,m+k < (inc R S v).card
  · obtain ⟨v,vs,hv⟩ := high
    obtain ⟨a,av,deg⟩ := pivot R T (inc R S v) k (by omega)
    obtain ⟨B,sub,bc⟩ := le_card_iff_exists_subset_card.mp deg
    refine build av vs B ?_ bc ?_
    · intro x hx
      obtain ⟨xin,ax⟩ := mem_filter.mp (sub hx)
      obtain ⟨xs,xv⟩ := mem_filter.mp xin
      exact mem_erase.mpr ⟨fun e => T.1 v (by simpa [e] using xv),mem_filter.mpr ⟨xs,ax⟩⟩
    · have := card_le_card_sdiff_add_card (s := (inc R S v).erase a) (t := B)
      rw [card_erase_of_mem av] at this; omega
  push_neg at high
  let Q := fun x y => R y x
  have qt : Tour Q := ⟨T.1,fun x y ne => T.2 y x ne.symm⟩
  obtain ⟨v,vs,hv⟩ := pivot Q qt S (m+k) (by omega)
  change m+k ≤ (inc R S v).card at hv
  let N := inc R S v
  have nc : N.card=m+k := le_antisymm (high v vs) hv
  have vn : v∉N := fun h => T.1 v (mem_filter.mp h).2
  let C := S \ insert v N
  have cc : C.card=m+k := by
    dsimp [C];rw [card_sdiff (s:=insert v N) (t:=S) (insert_subset vs ((filter_subset _ _) : N ⊆ S)),card_insert_of_not_mem vn,nc,sz];omega
  have cross : ∃ a∈N, ∃ b∈C,R a b := by
    by_contra! no
    have forced {a : V} (ha : a∈N) : C=inc R S a := by
      apply eq_of_subset_of_card_le _ (by have := high a (mem_filter.mp ha).1;omega)
      intro b hb
      obtain ⟨bs,bn⟩ := mem_sdiff.mp hb
      have ne : b≠a := fun e => bn (by simpa [e] using (mem_insert_of_mem ha : a∈insert v N))
      exact mem_filter.mpr ⟨bs,(T.2 b a ne).mpr (no a ha b hb)⟩
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1<N.card by omega)
    have anti {a b : V} (ha : a∈N) (hb : b∈N) : ¬R a b := by
      intro edge
      have h : a∈inc R S b := mem_filter.mpr ⟨(mem_filter.mp ha).1,edge⟩
      rw [←forced hb] at h
      exact (mem_sdiff.mp h).2 (mem_insert_of_mem ha)
    exact anti hx hy ((T.2 x y ne).mpr (anti hy hx))
  obtain ⟨a,av,b,bC,ab⟩ := cross
  let O := (out R S a).erase v
  have vo : v∈out R S a := mem_filter.mpr ⟨vs,(mem_filter.mp av).2⟩
  have bO : b∈O := mem_erase.mpr ⟨fun e => (mem_sdiff.mp bC).2 (e ▸ mem_insert_self _ _),mem_filter.mpr ⟨(mem_sdiff.mp bC).1,ab⟩⟩
  have big : k-1 ≤ (O.erase b).card := by
    have := split R T (S:=S) (a:=a) (mem_filter.mp av).1
    have := high a (mem_filter.mp av).1
    rw [card_erase_of_mem bO]; dsimp [O];rw [card_erase_of_mem vo];omega
  obtain ⟨B,sub,bc⟩ := le_card_iff_exists_subset_card.mp big
  have bn : b∉B := fun h => (mem_erase.mp (sub h)).1 rfl
  apply build av vs (insert b B) (insert_subset bO (fun x hx => mem_of_mem_erase (sub hx)))
  · rw [card_insert_of_not_mem bn,bc];omega
  · have eq : N.erase a \ insert b B = N.erase a \ B := by
      ext x
      by_cases e : x=b
      · subst x
        have h : b∉N := fun h => (mem_sdiff.mp bC).2 (mem_insert_of_mem h)
        simp [h]
      · simp [e]
    change m ≤ (N.erase a \ insert b B).card
    rw [eq];have := card_le_card_sdiff_add_card (s:=N.erase a) (t:=B)
    rw [card_erase_of_mem av,nc] at this;omega
#print axioms ordered
theorem doubleStar (T : Tour R) (S : Finset V) (m k : ℕ) (hm : 0<m) (hk : 0<k)
    (sz : 2*(m+k)+1 ≤ S.card) : Fits R S m k := by
  obtain ⟨U,sub,size⟩ := le_card_iff_exists_subset_card.mp sz
  have base : Fits R U m k := by
    by_cases h : k≤m
    · exact ordered R T U m k hk h size
    let Q := fun x y => R y x
    have qt : Tour Q := ⟨T.1,fun x y ne => T.2 y x ne.symm⟩
    obtain ⟨v,hv,a,ha,av,B,A,bs,as,dis,bc,ac⟩ :=
      ordered Q qt U k m hm (by omega) (by omega)
    exact ⟨a,ha,v,hv,av,A,B,as,bs,dis.symm,ac,bc⟩
  obtain ⟨a,ha,v,hv,av,A,B,as,bs,dis,ac,bc⟩ := base
  refine ⟨a,sub ha,v,sub hv,av,A,B,?_,?_,dis,ac,bc⟩
  · exact as.trans (erase_subset_erase _ (filter_subset_filter _ sub))
  · exact bs.trans (erase_subset_erase _ (filter_subset_filter _ sub))
#print axioms doubleStar
inductive Node (m k : Nat)
  | tail | head | incoming (i : Fin m) | outgoing (i : Fin k)
inductive Arc {m k : Nat} : Node m k → Node m k → Prop
  | central : Arc .tail .head
  | left (i) : Arc (.incoming i) .head
  | right (j) : Arc .tail (.outgoing j)

theorem embedDoubleStar (T : Tour R) (S : Finset V) (m k : Nat) (hm : 0<m) (hk : 0<k)
    (sz : 2*(m+k)+1 ≤ S.card) :
    ∃ f : Node m k → V, Function.Injective f ∧ (∀ x,f x∈S) ∧
      ∀ x y, Arc x y → R (f x) (f y) := by
  obtain ⟨a,ha,v,hv,av,A,B,as,bs,dis,ac,bc⟩ := doubleStar R T S m k hm hk sz
  let l := (Fintype.equivFinOfCardEq (by simpa using ac : Fintype.card ↥A=m)).symm
  let r := (Fintype.equivFinOfCardEq (by simpa using bc : Fintype.card ↥B=k)).symm
  have L (i : Fin m) := mem_erase.mp (as (l i).property)
  have H (j : Fin k) := mem_erase.mp (bs (r j).property)
  have lv (i) : (l i).val ≠ v := fun e => T.1 v (by simpa [e] using (mem_filter.mp (L i).2).2)
  have ra (j) : (r j).val ≠ a := fun e => T.1 a (by simpa [e] using (mem_filter.mp (H j).2).2)
  have lr (i j) : (l i).val ≠ (r j).val := fun e =>
    disjoint_left.mp dis (l i).property (by rw [e]; exact (r j).property)
  have ne : a≠v := fun e => T.1 v (by simpa [e] using av)
  let f : Node m k → V
    | .tail => a | .head => v | .incoming i => (l i).val | .outgoing j => (r j).val
  refine ⟨f,?_,?_,?_⟩
  · intro x y eq
    cases x <;> cases y <;> dsimp [f] at eq <;> first
      | rfl
      | contradiction
      | exact False.elim (ne eq.symm)
      | exact False.elim ((L _).1 eq)
      | exact False.elim ((L _).1 eq.symm)
      | exact False.elim ((H _).1 eq)
      | exact False.elim ((H _).1 eq.symm)
      | exact False.elim (lv _ eq)
      | exact False.elim (lv _ eq.symm)
      | exact False.elim (ra _ eq)
      | exact False.elim (ra _ eq.symm)
      | exact False.elim (lr _ _ eq)
      | exact False.elim (lr _ _ eq.symm)
      | exact congrArg _ (l.injective (Subtype.ext eq))
      | exact congrArg _ (r.injective (Subtype.ext eq))
  · intro x; cases x <;> first | exact ha | exact hv | exact (mem_filter.mp (L _).2).1 | exact (mem_filter.mp (H _).2).1
  · intro x y edge; cases edge <;> first | exact av | exact (mem_filter.mp (L _).2).2 | exact (mem_filter.mp (H _).2).2
#print axioms embedDoubleStar
end Sumner68
