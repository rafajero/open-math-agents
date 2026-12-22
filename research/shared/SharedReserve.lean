import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/- Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Counting strong columns for a fork with a protected terminal reserve.
   Uses the normalized degree and deficit bounds from the Erdős 580
   argument, based on the LKS two-list rectangle. -/

open Finset
namespace RD
variable {V C : Type} [DecidableEq V]

/-- The large part of a bipartite tree has degree sum K-1.
Its non-leaves contribute at least two apiece. -/
theorem leafFloor (K a l : ℕ) (size : 27 ≤ K) (layer : a = l + 4)
    (edges : 2 * (K - a) ≤ (K - 1) + l) : 7 ≤ l := by
  omega

/-- A column excluded by the filter costs at most two marked
incidences plus its deficit at ten. -/
theorem filterMass (X W : Finset V) (L : Finset C) (S : C → Finset V)
    (K δ : ℕ) (size : 27 ≤ K) (hp : X.card + 1 ≤ K)
    (parts : L.card ≤ X.card + 1) (degree : W.card + δ = K)
    (piv : 11 ≤ W.card) (marks : W ⊆ X)
    (sub : ∀ i ∈ L, S i ⊆ X)
    (low : ∀ u ∈ W, δ ≤ (L.filter fun i => u ∈ S i).card)
    (deficit : (∑ i ∈ L, (10 - (S i).card)) + 10 * (X.card + 1 - L.card)
      ≤ X.card + 1 + δ) :
    ∃ Y : Finset V, W ⊆ Y ∧ Y ⊆ X ∧
      Y.card * 3 < ∑ i ∈ L with 7 ≤ (S i).card ∧ 3 ≤ (S i ∩ W).card, (S i ∩ Y).card := by
  by_cases small : δ ≤ 7
  · refine ⟨X, marks, Subset.rfl, ?_⟩
    have outside := card_sdiff_add_card_inter X W
    rw [inter_eq_right.mpr marks] at outside
    have pay (i : C) (hi : i ∈ L) :
        10 ≤ (if 7 ≤ (S i).card ∧ 3 ≤ (S i ∩ W).card then (S i ∩ X).card else 0)
          + 5 * (10 - (S i).card) := by
      have left : (S i \ W).card ≤ (X \ W).card :=
        card_le_card (sdiff_subset_sdiff (sub i hi) Subset.rfl)
      have eq := card_sdiff_add_card_inter (S i) W
      rw [inter_eq_left.mpr (sub i hi)]
      split <;> omega
    have tot := sum_le_sum pay
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id] at tot
    rw [sum_filter]
    omega
  refine ⟨W, Subset.rfl, marks, ?_⟩
  have pay (i : C) (_hi : i ∈ L) :
      (S i ∩ W).card ≤
        (if 7 ≤ (S i).card ∧ 3 ≤ (S i ∩ W).card then (S i ∩ W).card else 0)
          + 2 + (10 - (S i).card) := by
    have := card_le_card (inter_subset_left (s₁ := S i) (s₂ := W))
    split <;> omega
  have tot := sum_le_sum pay
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at tot
  have count : W.card * δ ≤ ∑ i ∈ L, (S i ∩ W).card := by
    calc
      _ = ∑ _u ∈ W, δ := by simp
      _ ≤ ∑ u ∈ W, (L.filter fun i => u ∈ S i).card := sum_le_sum low
      _ = ∑ u ∈ W, ∑ i ∈ L, if u ∈ S i then 1 else 0 := by simp
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => by
          rw [sum_boole, filter_mem_eq_inter, inter_comm, Nat.cast_id]
  rw [sum_filter]
  by_cases high : 10 ≤ δ
  · have extra := Nat.mul_le_mul_right (δ - 6) piv
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib] at extra
    omega
  rcases (show δ = 8 ∨ δ = 9 by omega) with rfl | rfl <;> omega
end RD

/- Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Disjoint choices of bundles of physical positions.
   Application to the segment-transfer setting of Erdős 743.
   Assumes a given packing and residual rays, and makes no assertion
   that such a packing exists for arbitrary degrees. -/

open Finset
namespace RD

variable {C I V O : Type} [DecidableEq C] [DecidableEq I]

/-- The price against one prior owner bounds how many options a single
choice by that owner can invalidate. The elimination order is flexible. -/
theorem chooseBundles (C₀ : Finset C) (menu : C → Finset (Finset I))
    (cost : C → C → ℕ)
    (bound : ∀ c ∈ C₀, ∀ j ∈ C₀, j ≠ c → ∀ b ∈ menu j,
      ((menu c).filter fun a => ¬ Disjoint a b).card ≤ cost c j)
    (room : ∀ s ⊆ C₀, s.Nonempty → ∃ c ∈ s,
      (∑ j ∈ s.erase c, cost c j) < (menu c).card) :
    ∃ f : C → Finset I, (∀ c ∈ C₀, f c ∈ menu c) ∧ (↑C₀ : Set C).PairwiseDisjoint f := by
  induction C₀ using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · exact ⟨fun _ => ∅, by simp, by simp⟩
    obtain ⟨c,hc,hroom⟩ := room S Subset.rfl hn
    have sub := erase_subset c S
    obtain ⟨f,hf,hpair⟩ := ih _ (erase_ssubset hc)
      (fun i hi j hj => bound i (sub hi) j (sub hj))
      (fun t ht => room t (ht.trans sub))
    let bad (j : C) := (menu c).filter fun a => ¬ Disjoint a (f j)
    have size : ((S.erase c).biUnion bad).card < (menu c).card := by
      refine lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum ?_)) hroom
      exact fun j hj => bound c hc j (sub hj) (mem_erase.mp hj).1 (f j) (hf j hj)
    obtain ⟨a,ha,ok⟩ := exists_mem_notMem_of_card_lt_card size
    have safe (j : C) (hj : j ∈ S.erase c) : Disjoint a (f j) := by
      by_contra h
      exact ok (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨ha,h⟩⟩)
    refine ⟨Function.update f c a, ?_, ?_⟩
    · intro j hj
      by_cases e : j = c
      · simpa [e] using ha
      rw [Function.update_of_ne e]
      exact hf j (mem_erase.mpr ⟨e,hj⟩)
    intro i hi j hj ne
    change Disjoint (Function.update f c a i) (Function.update f c a j)
    by_cases e : i = c
    · subst i
      rw [Function.update_self, Function.update_of_ne ne.symm]
      exact safe j (mem_erase.mpr ⟨ne.symm,hj⟩)
    rw [Function.update_of_ne e]
    by_cases d : j = c
    · subst j
      rw [Function.update_self]
      exact (safe i (mem_erase.mpr ⟨ne,hi⟩)).symm
    rw [Function.update_of_ne d]
    exact hpair (mem_erase.mpr ⟨e,hi⟩) (mem_erase.mpr ⟨d,hj⟩) ne

variable [DecidableEq V]

/-- A ticket bundle consists of real positions, using distinct donors,
with exactly one use of each residual ray of the given centre.
The two ends of a position must be distinct. -/
def Pays (P : Finset I) (ends : I → Finset V) (donor : I → O)
    (legal : C → I → Prop) (due : C → Finset V) (c : C) (a : Finset I) : Prop :=
  a ⊆ P ∧ Set.InjOn donor a ∧ (∀ i ∈ a, legal c i ∧ (ends i).card = 2) ∧
    ∀ v, (a.filter fun i => v ∈ ends i).card = if v ∈ due c then 1 else 0

omit [DecidableEq C] [DecidableEq I] in
/-- Counting the two rays consumed by each chosen bridge. -/
theorem twoRays (P : Finset I) (ends : I → Finset V) (donor : I → O)
    (legal : C → I → Prop) (due : C → Finset V) (c : C) (a : Finset I)
    (paid : Pays P ends donor legal due c a) : (due c).card = a.card * 2 := by
  let U := due c ∪ a.biUnion ends
  calc
    _ = ∑ v ∈ U, if v ∈ due c then 1 else 0 := by
      rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr subset_union_left, Nat.cast_id]
    _ = ∑ v ∈ U, ∑ i ∈ a, if v ∈ ends i then 1 else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [sum_boole, Nat.cast_id, paid.2.2.2 v]
    _ = ∑ _i ∈ a, 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      have sub : ends i ⊆ U := fun v hv => mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hv⟩)
      rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr sub, Nat.cast_id, (paid.2.2.1 i hi).2]
    _ = _ := by simp

/-- Exact exhaustion and the site vector for actual positions.
The available menu for each centre can be any subfamily of its legal
matchings, calculated after all previous payments. -/
theorem assignBridges (C₀ : Finset C) (P : Finset I) (ends : I → Finset V)
    (donor : I → O) (legal : C → I → Prop) (due : C → Finset V)
    (menu : C → Finset (Finset I)) (cost : C → C → ℕ)
    (paid : ∀ c ∈ C₀, ∀ a ∈ menu c, Pays P ends donor legal due c a)
    (total : (∑ c ∈ C₀, (due c).card) = P.card * 2)
    (bound : ∀ c ∈ C₀, ∀ j ∈ C₀, j ≠ c → ∀ b ∈ menu j,
      ((menu c).filter fun a => ¬ Disjoint a b).card ≤ cost c j)
    (room : ∀ s ⊆ C₀, s.Nonempty → ∃ c ∈ s,
      (∑ j ∈ s.erase c, cost c j) < (menu c).card) :
    ∃ f : C → Finset I, (∀ c ∈ C₀, Pays P ends donor legal due c (f c)) ∧
      (↑C₀ : Set C).PairwiseDisjoint f ∧ C₀.biUnion f = P ∧
      ∀ v, (P.filter fun i => v ∈ ends i).card = (C₀.filter fun c => v ∈ due c).card := by
  obtain ⟨f,hf,hpair⟩ := chooseBundles C₀ menu cost bound room
  have ok := fun c hc => paid c hc (f c) (hf c hc)
  have cover : C₀.biUnion f = P := by
    have sub : C₀.biUnion f ⊆ P := by
      intro i hi
      obtain ⟨c,hc,h⟩ := mem_biUnion.mp hi
      exact (ok c hc).1 h
    have eq : P.card * 2 = (C₀.biUnion f).card * 2 := by
      rw [← total, card_biUnion hpair, sum_mul]
      exact sum_congr rfl fun c hc => twoRays _ _ _ _ _ _ _ (ok c hc)
    exact eq_of_subset_of_card_le sub (by omega)
  refine ⟨f,ok,hpair,cover,?_⟩
  intro v
  calc
    _ = ∑ i ∈ C₀.biUnion f, if v ∈ ends i then 1 else 0 := by
      rw [cover, sum_boole, Nat.cast_id]
    _ = ∑ c ∈ C₀, if v ∈ due c then 1 else 0 := by
      rw [sum_biUnion hpair]
      exact sum_congr rfl fun c hc => by rw [sum_boole, Nat.cast_id, (ok c hc).2.2.2 v]
    _ = _ := by rw [sum_boole, Nat.cast_id]

end RD

namespace RD
open Finset
variable {I C : Type} [DecidableEq I] [DecidableEq C]

/-- Preselect disjoint supports before any admissible loss. An owner
needs q interchangeable slots inside its support. The mask may depend
on the support of that owner. Only the actual overlap is charged.
The same selection works for every cut, even when the representatives
inside the blocks will be chosen later. -/
theorem allCuts (R : Finset C) (menu : C → Finset (Finset I))
    (cost : C → C → ℕ) (q : C → ℕ) (ok : C → Finset I → Finset I → Prop)
    (localRoom : ∀ c ∈ R, ∀ a ∈ menu c, ∀ d, ok c a d →
      q c + (a ∩ d).card ≤ a.card)
    (bound : ∀ c ∈ R, ∀ j ∈ R, j ≠ c → ∀ b ∈ menu j,
      ((menu c).filter fun a => ¬ Disjoint a b).card ≤ cost c j)
    (room : ∀ s ⊆ R, s.Nonempty → ∃ c ∈ s,
      (∑ j ∈ s.erase c, cost c j) < (menu c).card) :
    ∃ f : C → Finset I, (∀ c ∈ R, f c ∈ menu c) ∧ (↑R : Set C).PairwiseDisjoint f ∧
      ∀ s ⊆ R, ∀ d : Finset I, (∀ c ∈ s, ok c (f c) d) →
        (∑ c ∈ s, q c) + (s.biUnion f ∩ d).card ≤ (s.biUnion f).card := by
  obtain ⟨f,hf,hd⟩ := chooseBundles R menu cost bound room
  refine ⟨f,hf,hd,?_⟩
  intro s sr d good
  have ds : (↑s : Set C).PairwiseDisjoint f :=
    fun _ hi _ hj ne => hd (sr hi) (sr hj) ne
  have small := sum_le_sum (s := s) (fun c hc =>
    localRoom c (sr hc) (f c) (hf c (sr hc)) d (good c hc))
  rw [sum_add_distrib] at small
  have split : s.biUnion f ∩ d = s.biUnion (fun c => f c ∩ d) := by
    ext i
    simp only [mem_inter, mem_biUnion]
    constructor
    · rintro ⟨⟨c,hc,h⟩,id'⟩
      exact ⟨c,hc,h,id'⟩
    · rintro ⟨c,hc,h,id'⟩
      exact ⟨⟨c,hc,h⟩,id'⟩
  rw [split, card_biUnion ds]
  exact le_trans (Nat.add_le_add_left card_biUnion_le _) small

end RD

namespace RD
open Finset
variable {I C : Type} [DecidableEq I] [DecidableEq C]

/-- Singleton options are the special case with cost one per other role.
Each role may have a different filtered list. -/
theorem distinctRoles (R : Finset C) (U : C → Finset I)
    (enough : ∀ c ∈ R, R.card ≤ (U c).card) :
    ∃ f : C → Finset I, (∀ c ∈ R, ∃ i ∈ U c, {i} = f c) ∧
      (↑R : Set C).PairwiseDisjoint f := by
  let m (c : C) := (U c).image (fun i => ({i} : Finset I))
  have bound : ∀ c ∈ R, ∀ j ∈ R, j ≠ c → ∀ b ∈ m j,
      ((m c).filter fun a => ¬ Disjoint a b).card ≤ 1 := by
    intro c _ j _ _ b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    apply Finset.card_le_one.mpr
    have eq (a : Finset I) (ha : a ∈ (m c).filter fun x => ¬ Disjoint x {i}) :
        a = {i} := by
      obtain ⟨hm,nd⟩ := mem_filter.mp ha
      obtain ⟨k,_,rfl⟩ := mem_image.mp hm
      have ki : k = i := by simpa using nd
      rw [ki]
    exact fun a ha b hb => (eq a ha).trans (eq b hb).symm
  have room : ∀ s ⊆ R, s.Nonempty → ∃ c ∈ s,
      (∑ _j ∈ s.erase c, (1 : ℕ)) < (m c).card := by
    intro s sr hn
    obtain ⟨c,hc⟩ := hn
    refine ⟨c,hc,?_⟩
    have inj : Function.Injective (fun i : I => ({i} : Finset I)) := by
      intro i j eq
      simpa using eq
    have len : (m c).card = (U c).card := card_image_of_injective _ inj
    rw [len]
    simpa using (card_lt_card (erase_ssubset hc)).trans_le
      ((card_le_card sr).trans (enough c (sr hc)))
  obtain ⟨f,hf,hd⟩ := chooseBundles R m (fun _ _ => 1) bound room
  exact ⟨f,fun c hc => mem_image.mp (hf c hc),hd⟩

/-- Two roles after the anchor columns have been removed. -/
theorem sides (U : Finset I) (n : 1 < U.card) :
    ∃ a ∈ U, ∃ g ∈ U, a ≠ g := by
  let R : Finset Bool := {false,true}
  obtain ⟨f,hf,hd⟩ := distinctRoles R (fun _ => U) (fun _ _ =>
    le_trans (card_le_two : R.card ≤ 2) n)
  have ff : false ∈ R := by simp [R]
  have tt : true ∈ R := by simp [R]
  obtain ⟨a,ha,ea⟩ := hf false ff
  obtain ⟨g,hg,eg⟩ := hf true tt
  have d := hd ff tt (by decide)
  change Disjoint (f false) (f true) at d
  rw [← ea,← eg] at d
  exact ⟨a,ha,g,hg,by simpa using d⟩

end RD

/-! A local branching path with a second start and three protected ends.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Extends the incidence deletion argument of E580.ChainM.markedTriple.
Rows and columns are different roles. In an application to a graph they
must be disjoint, and the pivot is outside both. -/

open Finset
namespace E580.BranchReserve
variable {V I : Type} [DecidableEq V] [DecidableEq I]

/-- Above k times the row count a row of degree at least k+1 has an
incident column sharing another row with a second column. -/
theorem joint (R : Finset V) (J : Finset I) (S : I → Finset V)
    (k : ℕ) (hk : 2 ≤ k) (sub : ∀ i ∈ J, S i ⊆ R)
    (size : ∀ i ∈ J, 2 ≤ (S i).card)
    (excess : R.card * k < ∑ i ∈ J, (S i).card) :
    ∃ u ∈ R, k < (J.filter fun i => u ∈ S i).card ∧
      ∃ b ∈ J, ∃ c ∈ J, b ≠ c ∧ u ∈ S b ∧
        ∃ v ∈ S b, v ∈ S c ∧ v ≠ u := by
  induction J using Finset.strongInductionOn generalizing R with
  | _ J ih =>
    have high : ∃ u ∈ R, k < (J.filter fun i => u ∈ S i).card := by
      by_contra! small
      apply Nat.not_le.mpr excess
      calc
        _ = ∑ i ∈ J, ∑ y ∈ R, if y ∈ S i then 1 else 0 := by
          refine sum_congr rfl fun i hi => ?_
          rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (sub i hi), Nat.cast_id]
        _ ≤ ∑ _y ∈ R, k := by
          rw [sum_comm]
          refine sum_le_sum fun y hy => ?_
          rw [sum_boole]
          exact small y hy
        _ = _ := by simp
    obtain ⟨u,hu,deg⟩ := high
    obtain ⟨b,hb⟩ := card_pos.mp (Nat.zero_lt_of_lt deg)
    obtain ⟨bj,ub⟩ := mem_filter.mp hb
    by_cases shared : ∃ c ∈ J, b ≠ c ∧ ∃ v ∈ S b, v ∈ S c ∧ v ≠ u
    · obtain ⟨c,hc,bc,t⟩ := shared
      exact ⟨u,hu,deg,b,bj,c,hc,bc,ub,t⟩
    have stay : ∀ i ∈ J.erase b, S i ⊆ R \ (S b).erase u := by
      intro i hi y hy
      obtain ⟨ib,ij⟩ := mem_erase.mp hi
      refine mem_sdiff.mpr ⟨sub i ij hy, fun h => ?_⟩
      obtain ⟨yu,yb⟩ := mem_erase.mp h
      exact shared ⟨i,ij,ib.symm,y,yb,hy,yu⟩
    have space := card_sdiff_add_card_eq_card (show (S b).erase u ⊆ R from
      fun _ h => sub b bj (mem_erase.mp h).2)
    have cheaper : (R \ (S b).erase u).card * k <
        ∑ i ∈ J.erase b, (S i).card := by
      rw [← space, Nat.add_mul, ← add_sum_erase J (fun i => (S i).card) bj] at excess
      have cost := Nat.mul_le_mul_left ((S b).erase u).card hk
      rw [card_erase_of_mem ub] at cost excess
      have sb := size b bj
      omega
    obtain ⟨w,hw,d,a,ha,c,hc,ac,t⟩ :=
      ih (J.erase b) (erase_ssubset bj) _ stay
        (fun i h => size i (mem_erase.mp h).2) cheaper
    refine ⟨w,(mem_sdiff.mp hw).1,lt_of_lt_of_le d (card_le_card ?_),
      a,(mem_erase.mp ha).2,c,(mem_erase.mp hc).2,ac,t⟩
    exact filter_subset_filter _ (erase_subset _ _)

/-- The reserve R3 admits any late choice. The row f at the side
column and the second start z at the pivot are committed beforehand. -/
def Ready (W : Finset V) (J : Finset I) (T : I → Finset V) : Prop :=
  ∃ a ∈ J, ∃ b ∈ J, ∃ c ∈ J, ∃ g ∈ J,
    a ≠ b ∧ a ≠ c ∧ a ≠ g ∧ b ≠ c ∧ b ≠ g ∧ c ≠ g ∧
    ∃ e ∈ W, ∃ u ∈ T a, ∃ v ∈ T b,
      e ∈ T a ∧ u ∈ T b ∧ u ∈ T g ∧ v ∈ T c ∧ e ≠ u ∧ e ≠ v ∧ v ≠ u ∧
      ∃ f ∈ T g \ {e,u,v}, ∃ R3 ⊆ T c \ {f,e,u,v}, R3.card = 3 ∧
        ∃ z ∈ W, z ∉ R3 ∪ {f,e,u,v}

/-- The mass may be counted on a restriction S of the physical lists T. -/
theorem choose (R W : Finset V) (J : Finset I) (S T : I → Finset V)
    (sub : ∀ i ∈ J, S i ⊆ R) (incl : ∀ i ∈ J, S i ⊆ T i)
    (size : ∀ i ∈ J, 2 ≤ (S i).card) (entry : ∀ i ∈ J, 3 ≤ (W ∩ T i).card)
    (wide : ∀ i ∈ J, 7 ≤ (T i).card) (pivot : 8 ≤ W.card)
    (excess : R.card * 3 < ∑ i ∈ J, (S i).card) : Ready W J T := by
  obtain ⟨u,_,deg,b,bj,c,cj,bc,ub,v,vb,vc,vu⟩ := joint R J S 3 (by decide) sub size excess
  let U := J.filter fun i => u ∈ S i
  have two : 1 < (U \ {b,c}).card := by
    have h := card_le_card_sdiff_add_card (s := U) (t := {b,c})
    have t : ({b,c} : Finset I).card ≤ 2 := card_le_two
    change 3 < U.card at deg
    omega
  obtain ⟨a,ha,g,hg,ag⟩ := RD.sides _ two
  simp only [mem_sdiff, U, mem_filter, mem_insert, mem_singleton, not_or] at ha hg
  obtain ⟨e,he,en⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u,v} : Finset V).card < (W ∩ T a).card from
      lt_of_le_of_lt card_le_two (entry a ha.1.1))
  simp only [mem_insert,mem_singleton,not_or] at en
  have t : ({e,u,v} : Finset V).card ≤ 3 := card_le_three
  obtain ⟨f,hf,fnn⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt t (show 3 < (T g).card from lt_of_lt_of_le (by decide) (wide g hg.1.1)))
  have bound := card_insert_le f ({e,u,v} : Finset V)
  have avail := card_le_card_sdiff_add_card (s := T c) (t := {f,e,u,v})
  have wc := wide c cj
  obtain ⟨Q,hQ,q⟩ := exists_subset_card_eq (show 3 ≤ (T c \ {f,e,u,v}).card by omega)
  have space := card_union_le Q {f,e,u,v}
  obtain ⟨z,hz,zn⟩ := exists_mem_notMem_of_card_lt_card
    (show (Q ∪ {f,e,u,v}).card < W.card by omega)
  exact ⟨a,ha.1.1,b,bj,c,cj,g,hg.1.1,ha.2.1,ha.2.2,ag,bc,Ne.symm hg.2.1,Ne.symm hg.2.2,
    e,(mem_inter.mp he).1,u,incl a ha.1.1 ha.1.2,v,incl b bj vb,
    (mem_inter.mp he).2,incl b bj ub,incl g hg.1.1 hg.1.2,incl c cj vc,en.1,en.2,vu,
    f,mem_sdiff.mpr ⟨hf,fnn⟩,Q,hQ,q,z,hz,zn⟩

end E580.BranchReserve

namespace E580.BranchReserve
open Finset
variable {V I : Type} [DecidableEq V] [DecidableEq I]

/-- Local branching conclusion under the normalized degree and
deficit assumptions. The original minimal-host reduction is external. -/
theorem normalized (X W : Finset V) (L : Finset I) (T : I → Finset V)
    (K δ a l : ℕ) (size : 27 ≤ K) (layer : a = l + 4)
    (edges : 2 * (K - a) ≤ (K - 1) + l)
    (hp : X.card + 1 ≤ K) (parts : L.card ≤ X.card + 1)
    (degree : W.card + δ = K) (piv : l + 4 ≤ W.card) (marks : W ⊆ X)
    (sub : ∀ i ∈ L, T i ⊆ X)
    (low : ∀ u ∈ W, δ ≤ (L.filter fun i => u ∈ T i).card)
    (deficit : (∑ i ∈ L, (a - 1 - (T i).card)) + (a - 1) * (X.card + 1 - L.card)
      ≤ X.card + 1 + δ) : Ready W L T := by
  have leaf := RD.leafFloor K a l size layer edges
  have pp : 11 ≤ W.card := by omega
  have loss : (∑ i ∈ L, (10 - (T i).card)) + 10 * (X.card + 1 - L.card)
      ≤ X.card + 1 + δ := by
    refine le_trans (Nat.add_le_add ?_ ?_) deficit
    · exact sum_le_sum fun i _ => by omega
    · exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨Y,wy,_,large⟩ := RD.filterMass X W L T K δ size hp parts degree pp marks sub low loss
  let J := L.filter fun i => 7 ≤ (T i).card ∧ 3 ≤ (T i ∩ W).card
  have ij : ∀ i ∈ J, 3 ≤ (T i ∩ W).card := fun _ h => (mem_filter.mp h).2.2
  have sz (i : I) (h : i ∈ J) : 2 ≤ (T i ∩ Y).card :=
    le_trans (by decide : 2 ≤ 3) ((ij i h).trans
      (card_le_card (inter_subset_inter (Subset.refl _) wy)))
  have ok := choose Y W J (fun i => T i ∩ Y) T
    (fun _ _ => inter_subset_right) (fun _ _ => inter_subset_left) sz
    (fun i h => by rw [inter_comm]; exact ij i h)
    (fun _ h => (mem_filter.mp h).2.1) (by omega) large
  obtain ⟨a₁,ha,b,hb,c,hc,g,hg,t⟩ := ok
  exact ⟨a₁,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,
    c,(mem_filter.mp hc).1,g,(mem_filter.mp hg).1,t⟩

/-- A single precommitted triple tolerates the loss of any two of
its rows. The bound does not constrain losses outside that triple. -/
theorem survive (Q : Finset V) (count : Q.card = 3) (loss : Finset V)
    (budget : (Q ∩ loss).card ≤ 2) : ∃ r ∈ Q, r ∉ loss := by
  have p := card_sdiff_add_card_inter Q loss
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (Q \ loss).card by omega)
  exact ⟨r,mem_sdiff.mp hr⟩

end E580.BranchReserve

/- Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Sufficient mass for rectangular peeling with a variable number of
   prescribed internal positions, using the LKS two-list deficit.
   The construction after peeling is a separate combinatorial argument. -/

open Finset
namespace RD
variable {V C : Type} [DecidableEq V]

/-- With g+1 core rows and g+2 columns, keep columns having 3g+2
original rows. Filtering pays at most g plus the original deficit
for each deleted column. In the first case all retained columns have
an original mark. In the second, peeling takes place inside W. -/
theorem corridorMass (X W : Finset V) (L : Finset C) (S : C → Finset V)
    (K δ p g : ℕ) (start : 2 ≤ g) (rangeBound : 5*g + 2 ≤ p)
    (hp : X.card + 1 ≤ K) (parts : L.card ≤ X.card + 1) (degree : W.card + δ = K)
    (piv : p + 1 ≤ W.card) (marks : W ⊆ X)
    (sub : ∀ i ∈ L, S i ⊆ X)
    (low : ∀ u ∈ W, δ ≤ (L.filter fun i => u ∈ S i).card)
    (deficit : (∑ i ∈ L, (p - (S i).card)) + p * (X.card + 1 - L.card)
      ≤ X.card + 1 + δ) :
    let J := L.filter fun i => 3*g + 2 ≤ (S i).card
    ∃ Y : Finset V, W ⊆ Y ∧ Y ⊆ X ∧
      (Y = W ∨ ∀ i ∈ J, (S i ∩ W).Nonempty) ∧
      (g + 1)*Y.card + g*J.card < ∑ i ∈ J, (S i ∩ Y).card := by
  intro J
  have price (Y : Finset V) :
      (∑ i ∈ L, (S i ∩ Y).card) + g*J.card ≤
        (∑ i ∈ J, (S i ∩ Y).card) + g*L.card + ∑ i ∈ L, (p - (S i).card) := by
    have point (i : C) (_hi : i ∈ L) :
        (S i ∩ Y).card + (if 3*g + 2 ≤ (S i).card then g else 0) ≤
        (if 3*g + 2 ≤ (S i).card then (S i ∩ Y).card else 0) + g + (p - (S i).card) := by
      have := card_le_card (inter_subset_left (s₁ := S i) (s₂ := Y))
      split <;> omega
    have h := sum_le_sum point
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_filter,
      ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_id, Nat.cast_id] at h
    rw [mul_comm g, mul_comm g L.card]
    exact h
  have pw := card_le_card marks
  have rem := Nat.sub_add_cancel parts
  have eq := congrArg (fun t => p*t) rem
  rw [Nat.mul_add] at eq
  have col := Nat.mul_le_mul_left g parts
  by_cases small : δ ≤ 3*g + 2
  · refine ⟨X, marks, Subset.rfl, Or.inr ?_, ?_⟩
    · intro i hi
      have top := (mem_filter.mp hi).2
      have loss : (S i \ W).card ≤ (X \ W).card :=
        card_le_card (sdiff_subset_sdiff (sub i (mem_filter.mp hi).1) Subset.rfl)
      have outside := card_sdiff_add_card_inter X W
      rw [inter_eq_right.mpr marks] at outside
      have count := card_sdiff_add_card_inter (S i) W
      exact card_pos.mp (by omega)
    have total : L.card*p ≤ (∑ i ∈ L, (S i ∩ X).card) + ∑ i ∈ L, (p - (S i).card) := by
      have part (i : C) (hi : i ∈ L) : p ≤ (S i ∩ X).card + (p - (S i).card) := by
        rw [inter_eq_left.mpr (sub i hi)]
        omega
      simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] using sum_le_sum part
    have full := price X
    have strength := Nat.mul_le_mul_right (X.card+1) rangeBound
    have cap := Nat.mul_le_mul_left g (show 2 ≤ X.card by omega)
    nlinarith only [start, small, eq, col, deficit, total, full, strength, cap,
      show 5*g + 3 ≤ X.card by omega, Nat.zero_le (p * (X.card + 1 - L.card))]
  refine ⟨W, Subset.rfl, marks, Or.inl rfl, ?_⟩
  have count : W.card * δ ≤ ∑ i ∈ L, (S i ∩ W).card := by
    calc
      _ = ∑ _u ∈ W, δ := by simp
      _ ≤ ∑ u ∈ W, (L.filter fun i => u ∈ S i).card := sum_le_sum low
      _ = ∑ u ∈ W, ∑ i ∈ L, if u ∈ S i then 1 else 0 := by simp
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => by
          rw [sum_boole, filter_mem_eq_inter, inter_comm, Nat.cast_id]
  have full := price W
  have m₁ := Nat.mul_le_mul_left g hp
  have m₃ := Nat.mul_le_mul_left g degree.ge
  have lhs := Nat.mul_le_mul_left (g+1) (show 5*g+3 ≤ W.card by omega)
  have diff : 0 < (g+1)*(5*g+3) - (g+1)*(3*g+6) :=
    Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have lt := Nat.lt_of_sub_pos diff
  obtain ⟨r,er⟩ := Nat.exists_eq_add_of_le (show 3*g + 3 ≤ δ by omega)
  have adv := Nat.mul_le_mul_left r (show g+2 ≤ W.card by omega)
  have e₁ := congrArg (fun t => W.card*t) er
  have e₂ := congrArg (fun t => g*t) er
  nlinarith only [count, full, adv, lhs, lt, e₁, e₂, er, col, deficit, hp,
    m₁, m₃, degree, Nat.zero_le (p * (X.card + 1 - L.card))]

/-- Choosing a length-three task at the pivot. If an entry has a high
exit, its last leaf can wait. Otherwise two entries use one free low.
All protected terminal alternatives have already been excluded. -/
theorem pivotThree (Z : Finset C) (L : C → Finset V)
    (Y : Finset C) (B : Finset V) (high : C → C → Prop) (d : ℕ)
    (many : 2 ≤ Z.card) (live : Z ⊆ Y)
    (sub : ∀ z ∈ Z, L z ⊆ B)
    (deg : ∀ z ∈ Z, (¬∃ w ∈ Y, z ≠ w ∧ high z w) → d ≤ (L z).card)
    (space : B.card < d + d) :
    (∃ z ∈ Z, ∃ w ∈ Y, z ≠ w ∧ high z w) ∨
    (∃ z ∈ Z, ∃ w ∈ Y, z ≠ w ∧ ∃ b ∈ B, b ∈ L z ∧ b ∈ L w) := by
  by_cases yes : ∃ z ∈ Z, ∃ w ∈ Y, z ≠ w ∧ high z w
  · exact Or.inl yes
  obtain ⟨z,hz,w,hw,ne⟩ := one_lt_card.mp many
  have sz := deg z hz (fun h => yes ⟨z,hz,h⟩)
  have sw := deg w hw (fun h => yes ⟨w,hw,h⟩)
  have lim := card_le_card (union_subset (sub z hz) (sub w hw))
  have total := card_union_add_card_inter (L z) (L w)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (L z ∩ L w).card by omega)
  exact Or.inr ⟨z,hz,w,live hw,ne,b,sub z hz (mem_inter.mp hb).1,mem_inter.mp hb⟩

/-- Numeric interface for the second task and the subsequent
three-terminal test. n includes the entry among the core rows. -/
theorem continuationBounds (K n l D : ℕ) (order : 27 ≤ K)
    (parts : 2 * (l + 4) ≤ K) (floorDeg : l + 4 ≤ D)
    (leaves : 7 ≤ l) (size : 3 ≤ n) (reach : n = 3 ∨ 5*n ≤ l + 6) :
    2 ≤ D - (n + 4) ∧
    K - (n + 1) < (K - (2*n + 6)) + (K - (2*n + 6)) ∧
    2 * (K - (n + 1)) < 3 * (K - (2*n + 5)) ∧
    2 * (K - (n + 2)) < 3 * (K - (2*n + 6)) := by
  omega

end RD
