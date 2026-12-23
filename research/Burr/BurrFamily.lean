import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# A family of directed spines at Burr's chromatic threshold

Claude proved the original family result and formalized the maximum-path
argument. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex supplied
the degree and path tools credited below, the closed-set extension
and the family with multiple centres. The complementary-class principle
is due to Claude and was formalized here by Rafael with Codex.

Main results: CLBurrFam.familyFin and CLBurrFam.crownFin.
The former removes the first restriction of the original single-centre
theorem below. The latter allows r centres, r ≤ 2b+1, ℓ ≤ 2c+1.
There is no assertion for arbitrary trees.
The level and criticality helpers are scoped copies from ThroughSeven
(ca5dad7, Rafael with Codex and Claude). Compile the companion first.
-/
namespace BurrFamilyTools
/-! A level assignment sufficient for the El-Sahili–Kouider argument.
We maximize a sum of levels and propagate a one-level increase.
See Addario-Berry, Havet and Thomassé, Paths with two blocks in
n-chromatic digraphs, Section 1. -/
namespace BurrPaths
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S : Finset V} {h : V → ℕ}

def Levels (A : V → V → Prop) (S : Finset V) (h : V → ℕ) :=
  ∀ v ∈ S, 0 < h v → ∃ u ∈ S, A u v ∧ h u + 1 = h v

theorem sumBound (p : Levels A S h) : ∑ x ∈ S, h x ≤ S.card * S.card := by
  have inc (n : ℕ) (x : V) (m : x ∈ S) (e : h x = n) : range (n+1) ⊆ S.image h := by
    induction n generalizing x with
    | zero => simpa using (mem_image.mpr ⟨x,m,e⟩ : 0 ∈ S.image h)
    | succ n ih =>
      obtain ⟨u,a,_,q⟩ := p x m (by omega)
      rw [range_add_one]
      exact insert_subset (mem_image.mpr ⟨x,m,e⟩) (ih u a (by omega))
  have cap (x) (m : x ∈ S) : h x ≤ S.card := by
    have t := (card_le_card (inc _ x m rfl)).trans card_image_le
    rw [card_range] at t
    omega
  simpa using sum_le_sum cap

inductive Lift (S : Finset V) (A : V → V → Prop) (h : V → ℕ) (y : V) : V → Prop
  | root : Lift S A h y y
  | step {a b} : Lift S A h y a → a ∈ S → A a b → h a + 1 = h b → Lift S A h y b

theorem levels (o : ∀ x y, A x y → ¬ A y x) (S : Finset V) :
    ∃ h, Levels A S h ∧ ∀ x ∈ S, ∀ y ∈ S, A x y → h x ≠ h y := by
  let P := fun n => ∃ h, Levels A S h ∧ ∑ x ∈ S, h x = n
  have base : P 0 := ⟨fun _ => 0,fun _ _ q => (lt_irrefl _ q).elim,by simp⟩
  obtain ⟨h,p,z⟩ := Nat.findGreatest_spec (Nat.zero_le (S.card*S.card)) base
  refine ⟨h,p,?_⟩
  intro x mx y my xy eq
  have nx : ¬ Lift S A h y x := by
    have l {v} (g : Lift S A h y v) : v = y ∨ h y < h v := by
      induction g with
      | root => exact .inl rfl
      | step _ _ _ e ih =>
        right
        rcases ih with rfl|i <;> omega
    exact fun g => (l g).elim (show x ≠ y by rintro rfl; exact o _ _ xy xy) (by omega)
  let f := fun v => if Lift S A h y v then h v + 1 else h v
  have pf : Levels A S f := by
    intro v m r
    by_cases u : v = y
    · subst v
      exact ⟨x,mx,xy,by simp [f,nx,Lift.root,eq]⟩
    have hv : 0 < h v := by
      by_cases j : Lift S A h y v
      · cases j with
        | root => exact (u rfl).elim
        | step _ _ _ _ => omega
      simpa [f,j] using r
    by_cases j : Lift S A h y v
    · have ex : ∃ a ∈ S, Lift S A h y a ∧ A a v ∧ h a + 1 = h v := by
        cases j with
        | root => exact (u rfl).elim
        | @step a _ i ma e s => exact ⟨a,ma,i,e,s⟩
      obtain ⟨a,ma,i,e,s⟩ := ex
      exact ⟨a,ma,e,by simp [f,i,j,s]⟩
    obtain ⟨b,mb,bv,eb⟩ := p v m hv
    have nb : ¬ Lift S A h y b := fun l => j (.step l mb bv eb)
    exact ⟨b,mb,bv,by simp [f,nb,j,eb]⟩
  have lt : ∑ x ∈ S, h x < ∑ x ∈ S, f x :=
    sum_lt_sum (fun i _ => by unfold f; split <;> omega) ⟨y,my,by simp [f,Lift.root]⟩
  rw [z] at lt
  exact lt.not_ge (Nat.le_findGreatest (sumBound pf) (show P (∑ x ∈ S, f x) from ⟨f,pf,rfl⟩))
end BurrPaths
namespace CLBurrThree
open Finset
open scoped Classical

variable {V : Type}

def Col (A : V → V → Prop) (S : Finset V) (n : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ S, f x < n) ∧ ∀ x ∈ S, ∀ y ∈ S, A x y → f x ≠ f y

theorem crit {A : V → V → Prop} {S : Finset V} {n : ℕ} (o : ∀ x y, A x y → ¬ A y x)
    (high : ¬ Col A S n) : ∃ B ⊆ S, B.Nonempty ∧ ¬ Col A B n ∧
      ∀ x ∈ B, n ≤ (B.filter (A x)).card + (B.filter (fun y => A y x)).card := by
  obtain ⟨B, hB, mini⟩ := exists_min_image (S.powerset.filter (fun C => ¬ Col A C n)) card
    ⟨S, mem_filter.mpr ⟨mem_powerset_self _, high⟩⟩
  obtain ⟨sub, bad⟩ := mem_filter.mp hB
  rw [mem_powerset] at sub
  refine ⟨B, sub, ?_, bad, ?_⟩
  · rw [nonempty_iff_ne_empty]
    rintro rfl
    exact bad ⟨fun _ => 0, by simp, by simp⟩
  intro x hx
  by_contra low
  have small : Col A (B.erase x) n := by
    by_contra h
    have := mini (B.erase x) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub), h⟩)
    have := card_erase_lt_of_mem hx
    omega
  obtain ⟨f, lt, pr⟩ := small
  set N := B.filter (A x) ∪ B.filter (fun y => A y x) with hN
  have Nc : (N.image f).card < (range n).card := by
    have h1 := card_image_le (s := N) (f := f)
    have h2 := card_union_le (B.filter (A x)) (B.filter (fun y => A y x))
    rw [← hN] at h2
    rw [card_range]
    omega
  obtain ⟨c, c5, cn⟩ := exists_mem_notMem_of_card_lt_card Nc
  rw [mem_range] at c5
  refine bad ⟨Function.update f x c, ?_, ?_⟩
  · intro y hy
    by_cases h : y = x
    · subst h
      simpa using c5
    · rw [Function.update_of_ne h]
      exact lt y (mem_erase.mpr ⟨h, hy⟩)
  · intro y hy z hz a
    have yz : y ≠ z := by
      rintro rfl
      exact o _ _ a a
    by_cases h : y = x
    · subst h
      rw [Function.update_self, Function.update_of_ne yz.symm]
      intro eq'
      exact cn (mem_image.mpr ⟨z, mem_union_left _ (mem_filter.mpr ⟨hz, a⟩), eq'.symm⟩)
    · by_cases h' : z = x
      · subst h'
        rw [Function.update_self, Function.update_of_ne h]
        intro eq'
        exact cn (mem_image.mpr ⟨y, mem_union_right _ (mem_filter.mpr ⟨hy, a⟩), eq'⟩)
      · rw [Function.update_of_ne h, Function.update_of_ne h']
        exact pr y (mem_erase.mpr ⟨h, hy⟩) z (mem_erase.mpr ⟨h', hz⟩) a

theorem dbl (A : V → V → Prop) (L : Finset V) :
    ∑ v ∈ L, (L.filter (A v)).card = ∑ v ∈ L, (L.filter (fun y => A y v)).card := by
  simp only [card_filter]
  exact sum_comm

end CLBurrThree
end BurrFamilyTools
open BurrFamilyTools
/-!
Support extracted verbatim. `listColor` and `sum_degrees` are by @zxcipo753
(reduction R1.H2.R1 of opg-oriented-trees-in-n-chromatic-digraphs). The rank
argument up to `freePath` is by Rafael Jerônimo de Lima e Silva (@rafajero)
with Codex (B490-B491, proof R1.H2.R1.H1.R2.H1, commit bef817c).
-/
namespace CLBurrPath
open Finset SimpleGraph
open scoped BigOperators
section listColor

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {p : ℕ} (hp : 0 < p) (lists : V → Finset (Fin p))

include hp in
theorem listColor (S : Finset V)
    (hsmall : ∀ U ⊆ S, U.Nonempty →
        ∃ v ∈ U, (U.filter (G.Adj v)).card < (lists v).card) :
    ∃ c : V → Fin p, (∀ v ∈ S, c v ∈ lists v) ∧
      ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → c v ≠ c w := by
  revert hsmall
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hsmall
    by_cases hS : S.Nonempty
    · obtain ⟨v, hv, hvsmall⟩ := hsmall S Subset.rfl hS
      let R := S.erase v
      have hRS : R ⊆ S := erase_subset _ _
      obtain ⟨c, hc, hproper⟩ := ih R (erase_ssubset hv)
        (fun U hU hne => hsmall U (hU.trans hRS) hne)
      let used := (R.filter (G.Adj v)).image c
      have hused : used.card < (lists v).card :=
        (card_image_le.trans (card_le_card (filter_subset_filter _ hRS))).trans_lt hvsmall
      obtain ⟨a, ha, haven⟩ := exists_mem_notMem_of_card_lt_card hused
      refine ⟨fun w => if w = v then a else c w, ?_, ?_⟩
      · intro w hw
        by_cases hwv : w = v
        · simp [hwv, ha]
        · simpa [hwv] using hc w (mem_erase.mpr ⟨hwv, hw⟩)
      · intro x hx y hy hxy
        by_cases hxv : x = v <;> by_cases hyv : y = v
        · subst x
          subst y
          exact (G.irrefl hxy).elim
        · subst x
          have hyR : y ∈ R := mem_erase.mpr ⟨hyv, hy⟩
          have hax : a ≠ c y := fun h => haven (mem_image.mpr
            ⟨y, mem_filter.mpr ⟨hyR, hxy⟩, h.symm⟩)
          simpa [hyv] using hax
        · subst y
          have hxR : x ∈ R := mem_erase.mpr ⟨hxv, hx⟩
          have hax : c x ≠ a := fun h => haven (mem_image.mpr
            ⟨x, mem_filter.mpr ⟨hxR, hxy.symm⟩, h⟩)
          simpa [hxv] using hax
        · simpa [hxv, hyv] using hproper x (mem_erase.mpr ⟨hxv, hx⟩)
            y (mem_erase.mpr ⟨hyv, hy⟩) hxy
    · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hS
      subst S
      exact ⟨fun _ => ⟨0, hp⟩, by simp, by simp⟩

end listColor

section oriented

variable {V : Type*} [Fintype V] [DecidableEq V]
  (A : V → V → Prop) [DecidableRel A] (orient : ∀ v w, A v w → ¬ A w v)

def out (A : V → V → Prop) [DecidableRel A] (S : Finset V) (v : V) : Finset V :=
  S.filter (A v)

omit [Fintype V] in
include orient in
theorem sum_degrees (S : Finset V) :
    ∑ v ∈ S, (S.filter (fun w => (SimpleGraph.fromRel A).Adj v w)).card =
      2 * ∑ v ∈ S, (out A S v).card := by
  have hlocal (v : V) :
      (S.filter (fun w => (SimpleGraph.fromRel A).Adj v w)).card =
        (out A S v).card + (S.filter fun w => A w v).card := by
    have hEq : S.filter (fun w => (SimpleGraph.fromRel A).Adj v w) =
        out A S v ∪ S.filter (fun w => A w v) := by
      ext w
      simp only [out, mem_filter, mem_union, SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨hw, -, h⟩
        exact h.elim (fun h => Or.inl ⟨hw,h⟩) (fun h => Or.inr ⟨hw,h⟩)
      · rintro (⟨hw, h⟩ | ⟨hw, h⟩)
        · exact ⟨hw, fun e => (orient v w h) (e ▸ h), Or.inl h⟩
        · exact ⟨hw, fun e => (orient w v h) (e ▸ h), Or.inr h⟩
    rw [hEq, card_union_of_disjoint]
    refine disjoint_left.mpr (fun w h₁ h₂ => ?_)
    exact orient v w (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
  simp_rw [hlocal]
  rw [sum_add_distrib, two_mul]
  congr 1
  classical
  simp only [out, card_filter]
  exact sum_comm.trans (by rfl)

end oriented

section ranks
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k c : ℕ}

/- A positive rank r has a predecessor at rank r-1 unless r=1.
   Its certificate at q < r ignores targets at ranks 1 through q. -/
noncomputable def supply (A : V → V → Prop) (f : V → ℕ) (q : ℕ) (x : V) :=
  univ.filter fun y => A x y ∧ (f y = 0 ∨ q < f y)

def Feasible (A : V → V → Prop) (k : ℕ) (f : V → ℕ) :=
  ∀ x, 0 < f x →
    (1 < f x → ∃ y, A y x ∧ f y + 1 = f x) ∧
    ∃ q < f x, k ≤ (supply A f q x).card + q + 1

def Peak (A : V → V → Prop) (k : ℕ) (f : V → ℕ) :=
  Feasible A k f ∧ ∀ g : V → ℕ, (∀ x, g x ≤ k) → Feasible A k g →
    (∑ x, g x) ≤ ∑ x, f x

lemma choosePeak (A : V → V → Prop) (k : ℕ) :
    ∃ f, Peak A k f := by
  let S := univ.filter fun g : V → Fin (k+1) => Feasible A k (fun x => (g x).val)
  have start : (fun _ => (0 : Fin (k+1))) ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp [Feasible]
  obtain ⟨g,hg,top⟩ := S.exists_max_image (fun u => ∑ x, (u x).val) ⟨_,start⟩
  refine ⟨fun x => (g x).val,(mem_filter.mp hg).2,?_⟩
  intro f bound ok
  exact top (fun x => ⟨f x,Nat.lt_succ_of_le (bound x)⟩)
    (mem_filter.mpr ⟨mem_univ _,ok⟩)

variable {f : V → ℕ}

/- Raise a vertex and all its tight successors. No positive certificate
   is lost, since no new vertex leaves rank zero. -/
lemma separateRanks (ori : ∀ x y, A x y → ¬ A y x)
    (peak : Peak A k f) (low : ∀ x, f x < k) {a b : V}
    (e : A a b) (pos : 0 < f a) : f a ≠ f b := by
  intro same
  let R := fun x y => A x y ∧ f x + 1 = f y
  let P y := Relation.ReflTransGen R b y
  have reach (y) (hy : P y) : b=y ∨ f b < f y := by
    induction hy with
    | refl => exact .inl rfl
    | @tail y z _ edge ih =>
      have eq : f y + 1 = f z := edge.2
      right
      rcases ih with rfl|lt <;> omega
  have pa : ¬P a := by
    intro h
    rcases reach a h with rfl|lt
    · exact ori _ _ e e
    omega
  let g y := if P y then f y + 1 else f y
  have rise (y) : f y ≤ g y := by unfold g; split <;> omega
  have zero (y) (hy : 0 < g y) : 0 < f y := by
    by_cases py : P y
    · rcases reach y py with rfl|lt <;> omega
    rwa [show g y=f y from if_neg py] at hy
  have up : Feasible A k g := by
    intro y hy
    obtain ⟨prior,q,qt,paid⟩ := peak.1 y (zero y hy)
    constructor
    · intro big
      by_cases py : P y
      · rcases Relation.ReflTransGen.cases_tail py with eq|⟨x,px,arc⟩
        · subst y
          exact ⟨a,e,by simp only [g,if_neg pa,if_pos py,same]⟩
        exact ⟨x,arc.1,by simp only [g,if_pos (show P x from px),if_pos py,arc.2]⟩
      have gy : g y=f y := if_neg py
      obtain ⟨x,xy,eq⟩ := prior (by omega)
      have px : ¬P x := fun h => py (Relation.ReflTransGen.tail h ⟨xy,eq⟩)
      exact ⟨x,xy,by rw [gy,show g x=f x from if_neg px,eq]⟩
    refine ⟨q,qt.trans_le (rise y),?_⟩
    have sub : supply A f q y ⊆ supply A g q y := by
      intro z hz
      obtain ⟨zv,edge,rest⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨zv,edge,?_⟩
      rcases rest with hz|hz
      · exact .inl (Nat.eq_zero_of_not_pos fun h => (zero z h).ne' hz)
      exact .inr (hz.trans_le (rise z))
    have := card_le_card sub
    omega
  have greater : (∑ y, f y) < ∑ y, g y := by
    apply sum_lt_sum (fun y _ => rise y)
    exact ⟨b,mem_univ _,by simp [g,show P b from Relation.ReflTransGen.refl]⟩
  exact greater.not_ge (peak.2 g (by intro y;have := low y;unfold g;split <;> omega) up)

lemma zeroCut (ori : ∀ x y, A x y → ¬ A y x)
    (peak : Peak A k f) (low : ∀ x, f x < k) (x : V) (zero : f x=0) :
    ∃ q, (∀ y, A y x → f y ≤ q) ∧ (supply A f q x).card + q + 1 < k := by
  let S := insert x (univ.filter fun y => A y x)
  obtain ⟨a,ha,top⟩ := S.exists_max_image f ⟨x,mem_insert_self _ _⟩
  have upper (y) (h : A y x) : f y ≤ f a :=
    top y (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩))
  refine ⟨f a,upper,?_⟩
  by_contra! enough
  let g y := if y=x then f a+1 else f y
  have gx : g x=f a+1 := if_pos rfl
  have stay (y) (h : y≠x) : g y=f y := if_neg h
  have rise (y) : f y ≤ g y := by
    by_cases h : y=x
    · subst y;omega
    rw [stay y h]
  have up : Feasible A k g := by
    intro y hy
    by_cases eq : y=x
    · subst y
      constructor
      · intro big
        have ne : a≠x := by intro h;rw [h] at gx;omega
        exact ⟨a,(mem_filter.mp ((mem_insert.mp ha).resolve_left ne)).2,by rw [stay a ne,gx]⟩
      refine ⟨f a,by omega,?_⟩
      have sub : supply A f (f a) x ⊆ supply A g (f a) x := by
        intro z hz
        obtain ⟨zv,edge,rest⟩ := mem_filter.mp hz
        have ne : z≠x := by rintro rfl;exact ori _ _ edge edge
        exact mem_filter.mpr ⟨zv,edge,by rw [stay z ne];exact rest⟩
      have := card_le_card sub
      omega
    rw [stay y eq] at hy ⊢
    obtain ⟨pre,q,qt,paid⟩ := peak.1 y hy
    constructor
    · intro high
      obtain ⟨z,e,pz⟩ := pre high
      have ne : z≠x := by rintro rfl;omega
      exact ⟨z,e,by rw [stay z ne,pz]⟩
    refine ⟨q,qt,?_⟩
    have sub : supply A f q y ⊆ supply A g q y := by
      intro z hz
      obtain ⟨zv,edge,rest⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨zv,edge,?_⟩
      by_cases ne : z=x
      · subst z;have := upper y edge;omega
      rw [stay z ne];exact rest
    have := card_le_card sub
    omega
  have greater : (∑ y, f y) < ∑ y, g y :=
    sum_lt_sum (fun y _ => rise y) ⟨x,mem_univ _,by omega⟩
  exact greater.not_ge (peak.2 g (by
    intro y;have := low y;have := low a;unfold g;split <;> omega) up)

/- Zero vertices use lists avoiding the colors of their ranked neighbors.
   The first q colors cost q in total. Any additional forbidden color
   comes from an outgoing edge already included in the supply. -/
set_option maxHeartbeats 1000000 in
lemma reachesTop (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (peak : Peak A k f) : ∃ x, k ≤ f x := by
  by_contra! low
  let p := 2*k-3
  let G := fromRel A
  let B := univ.filter fun x => f x=0
  let label (x : V) : Fin p := ⟨f x-1,by have := low x;unfold p;omega⟩
  let forbid (x : V) := (univ.filter fun y => 0 < f y ∧ G.Adj x y).image label
  let L (x : V) := univ \ forbid x
  have count (U : Finset V) (sub : U ⊆ B) (x) (hx : x∈U) :
      2*(U.filter (A x)).card < (L x).card := by
    obtain ⟨q,top,small⟩ := zeroCut ori peak low x (mem_filter.mp (sub hx)).2
    let H := univ.filter fun y => A x y ∧ q < f y
    let D := univ.filter fun i : Fin p => i.val < q
    have d : D.card ≤ q := by
      have h := card_le_card_of_injOn (s:=D) (t:=range q) Fin.val
        (fun _ hi => mem_range.mpr (mem_filter.mp hi).2) Fin.val_injective.injOn
      rwa [card_range] at h
    have near : forbid x ⊆ D ∪ H.image label := by
      intro i hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      obtain ⟨_,pos,adj⟩ := mem_filter.mp hy
      by_cases le : f y ≤ q
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by change f y-1 < q;omega⟩)
      have edge := ((fromRel_adj _ _ _).mp adj).2.resolve_right fun e => le (top y e)
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,edge,by omega⟩))
    have price := (card_le_card near).trans
      ((card_union_le _ _).trans (Nat.add_le_add d card_image_le))
    have zero (z) (hz : z∈U.filter (A x)) : f z=0 :=
      (mem_filter.mp (sub (mem_filter.mp hz).1)).2
    have dis : Disjoint (U.filter (A x)) H := by
      refine disjoint_left.mpr ?_
      intro z hz zh
      have := zero z hz
      have := (mem_filter.mp zh).2.2
      omega
    have inside : U.filter (A x) ∪ H ⊆ supply A f q x := by
      intro z hz
      rcases mem_union.mp hz with h|h
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2,.inl (zero z h)⟩
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1,.inr (mem_filter.mp h).2.2⟩
    have size := card_le_card inside
    rw [card_union_of_disjoint dis] at size
    have total : (L x).card+(forbid x).card=p := by
      simpa only [L,card_univ,Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ (forbid x))
    unfold p at total
    omega
  have sparse (U : Finset V) (sub : U ⊆ B) (ne : U.Nonempty) :
      ∃ x∈U, (U.filter (G.Adj x)).card < (L x).card := by
    by_contra! none
    have strict := sum_lt_sum_of_nonempty ne (fun x hx => (count U sub x hx).trans_le (none x hx))
    rw [← Finset.mul_sum] at strict
    exact strict.ne (sum_degrees A ori U).symm
  obtain ⟨paint,mem,diff⟩ :=
    listColor G
      (show 0 < p by unfold p;omega) L B sparse
  let color x := if x∈B then paint x else label x
  have positive (x) (hx : x∉B) : 0 < f x :=
    Nat.pos_of_ne_zero fun e => hx (mem_filter.mpr ⟨mem_univ _,e⟩)
  have cross (x y) (hx : x∈B) (hy : y∉B) (adj : G.Adj x y) : paint x ≠ label y := by
    intro eq
    exact (mem_sdiff.mp (mem x hx)).2 (mem_image.mpr
      ⟨y,mem_filter.mpr ⟨mem_univ _,positive y hy,adj⟩,eq.symm⟩)
  have proper {x y} (adj : G.Adj x y) : color x ≠ color y := by
    unfold color
    split_ifs with hx hy hy
    · exact diff _ hx _ hy adj
    · exact cross _ _ hx hy adj
    · exact (cross _ _ hy hx adj.symm).symm
    intro eq
    have same : f x-1=f y-1 := congrArg Fin.val eq
    have xp := positive x hx
    have yp := positive y hy
    rcases ((fromRel_adj _ _ _).mp adj).2 with e|e
    · exact separateRanks ori peak low e xp (by omega)
    exact separateRanks ori peak low e yp (by omega)
  have col : G.Colorable p := ⟨Coloring.mk color proper⟩
  have le := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  have : 2*k-2 ≤ p := by exact_mod_cast le
  unfold p at this
  omega

lemma traceRanks (ok : Feasible A k f) (n : ℕ) (x) (eq : f x=n+1) :
    ∃ p : ℕ → V, p n=x ∧ (∀ i, i ≤ n → f (p i)=i+1) ∧
      ∀ i, i < n → A (p i) (p (i+1)) := by
  induction n generalizing x with
  | zero =>
    exact ⟨fun _ => x,rfl,fun i hi => by simp [show i=0 by omega,eq],fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨y,e,prev⟩ := (ok x (by omega)).1 (by omega)
    obtain ⟨p,last,rank,step⟩ := ih y (by omega)
    refine ⟨fun i => if i=n+1 then x else p i,if_pos rfl,?_,?_⟩
    · intro i hi
      dsimp only
      split
      · subst i;exact eq
      exact rank _ (by omega)
    intro i hi
    by_cases z : i=n
    · subst i;simp [last,e]
    simp only [if_neg (show i ≠ n+1 by omega),if_neg (show i+1 ≠ n+1 by omega)]
    exact step _ (by omega)

lemma freePath (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) (ck : c ≤ k) :
    ∃ p : ℕ → V, Set.InjOn p (range c : Set ℕ) ∧
      (∀ i, i+1 < c → A (p i) (p (i+1))) ∧
      ∀ i, i < c → k ≤ (univ.filter fun z => z ∉ (range c).image p ∧ A (p i) z).card + c := by
  obtain ⟨f,peak⟩ := choosePeak A k
  obtain ⟨x,large⟩ := reachesTop ori hk chi peak
  obtain ⟨p,_,rank,step⟩ := traceRanks peak.1 (f x-1) x (by omega)
  have lab (i) (hi : i < c) : f (p i) = i+1 := rank _ (by omega)
  refine ⟨p,?_,fun i hi => step _ (by omega),?_⟩
  · intro i hi j hj eq
    have same := congrArg f eq
    rw [lab i (mem_range.mp hi), lab j (mem_range.mp hj)] at same
    omega
  intro i hi
  have ri := lab i hi
  obtain ⟨q,qt,fee⟩ := (peak.1 (p i) (by omega)).2
  let W := univ.filter fun z => z ∉ (range c).image p ∧ A (p i) z
  let I := (range c \ range q).erase i
  have size : I.card + q + 1 = c := by
    have ci : i ∈ range c \ range q := mem_sdiff.mpr ⟨mem_range.mpr hi,by simp;omega⟩
    have := card_sdiff_add_card_eq_card (range_mono (show q ≤ c by omega))
    rw [card_range,card_range] at this
    have := card_erase_add_one ci
    unfold I
    omega
  have sub : supply A f q (p i) ⊆ W ∪ I.image p := by
    intro z hz
    obtain ⟨zv,edge,ok⟩ := mem_filter.mp hz
    by_cases used : z ∈ (range c).image p
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp used
      have := lab j (mem_range.mp hj)
      have ne : j ≠ i := by rintro rfl;exact ori _ _ edge edge
      exact mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr
        ⟨ne,mem_sdiff.mpr ⟨hj,fun h => by have := mem_range.mp h;omega⟩⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨zv,used,edge⟩)
  have upper := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  change k ≤ W.card + c
  omega


end ranks
end CLBurrPath

/-!
# CL-BURR-R20: directed spines with a cluster of in-leaves at the end

The tree `a₀ → a₁ → ⋯ → a_{ℓ-1} → e`, with `c ≥ 1` further in-neighbours of `e` and `b` out-leaves
attached arbitrarily to the `aᵢ`. Burr's bound `2k-2` holds when (`c = 1` or `ℓ ≤ 2b+2`) and
`ℓ ≤ 2c+1` (`ℓ ≤ 2c+3` if `a₀` carries no out-leaf).

The case `c = 1` of `noPath` is the longest-path argument of Rafael with Codex (XG-K7.16).
-/

namespace CLBurrFam
open Finset SimpleGraph CLBurrThree
open scoped Classical

variable {V : Type} {A : V → V → Prop} {B H : Finset V} {ℓ c b : ℕ}

/-- A copy of the tree. -/
structure Emb (A : V → V → Prop) (ℓ c b : ℕ) (π : Fin b → Fin ℓ)
    (P : ℕ → V) (e : V) (r : Fin c → V) (g : Fin b → V) : Prop where
  pinj : Set.InjOn P (range ℓ : Set ℕ)
  pe : ∀ i < ℓ, P i ≠ e
  rinj : Function.Injective r
  pr : ∀ i < ℓ, ∀ j, P i ≠ r j
  re : ∀ j, r j ≠ e
  ginj : Function.Injective g
  pg : ∀ i < ℓ, ∀ j, P i ≠ g j
  ge : ∀ j, g j ≠ e
  rg : ∀ i j, r i ≠ g j
  step : ∀ i, i + 1 < ℓ → A (P i) (P (i + 1))
  last : ∀ i, i + 1 = ℓ → A (P i) e
  inn : ∀ j, A (r j) e
  out : ∀ j, A (P (π j)) (g j)

theorem pick {ι : Type} [Fintype ι] (N : ι → Finset V) (X : Finset V)
    (h : ∀ j, Fintype.card ι ≤ (N j \ X).card) :
    ∃ g : ι → V, Function.Injective g ∧ ∀ j, g j ∈ N j ∧ g j ∉ X := by
  obtain ⟨g, gi, hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun j => N j \ X)).mp (by
      intro s
      rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
      · simp
      · exact (card_le_univ s).trans ((h j).trans
          (card_le_card (subset_biUnion_of_mem (fun j => N j \ X) hj))))
  exact ⟨g, gi, fun j => mem_sdiff.mp (hg j)⟩

/-- Size left after removing a set that contains a point outside `N`. -/
theorem room {N X : Finset V} {x : V} {n m : ℕ} (hx : x ∈ X) (hN : x ∉ N) (hX : X.card ≤ m + 1)
    (big : n + m ≤ N.card) : n ≤ (N \ X).card := by
  have h1 : N \ X = N \ X.erase x := by
    ext y
    simp only [mem_sdiff, mem_erase, not_and]
    constructor
    · rintro ⟨a, h⟩
      exact ⟨a, fun _ => h⟩
    · rintro ⟨a, h⟩
      exact ⟨a, h (by rintro rfl; exact hN a)⟩
  have h2 := le_card_sdiff (X.erase x) N
  have h3 := card_erase_add_one hx
  rw [h1]
  omega

def Path (A : V → V → Prop) (H : Finset V) (n : ℕ) (P : ℕ → V) : Prop :=
  Set.InjOn P (range n : Set ℕ) ∧ (∀ i < n, P i ∈ H) ∧ ∀ i, i + 1 < n → A (P i) (P (i + 1))

theorem Path.card (p : Path A H ℓ P) : ((range ℓ).image P).card = ℓ := by
  rw [card_image_of_injOn p.1, card_range]

theorem mem_img {P : ℕ → V} {i : ℕ} (h : i < ℓ) : P i ∈ (range ℓ).image P :=
  mem_image_of_mem _ (mem_range.mpr h)

/-- Many vertices can only be avoided if a long directed path exists. -/
theorem long (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (high : ¬ Col A H (ℓ - 1)) :
    ∃ P, Path A H ℓ P := by
  obtain ⟨h, lv, sep⟩ := BurrPaths.levels o H
  obtain ⟨x, hx, big⟩ : ∃ x ∈ H, ℓ - 1 ≤ h x := by
    by_contra! small
    exact high ⟨h, small, sep⟩
  have back : ∀ n, ∀ x ∈ H, n ≤ h x → ∃ P : ℕ → V, P n = x ∧
      (∀ i ≤ n, P i ∈ H ∧ h (P i) + n = h x + i) ∧ ∀ i < n, A (P i) (P (i + 1)) := by
    intro n
    induction n with
    | zero => exact fun x hx _ => ⟨fun _ => x, rfl, fun i hi => ⟨hx, by dsimp only; omega⟩, fun i hi => by omega⟩
    | succ n ih =>
      intro x hx big
      obtain ⟨y, hy, a, e⟩ := lv x hx (by omega)
      obtain ⟨P, pn, pm, ps⟩ := ih y hy (by omega)
      refine ⟨fun i => if i = n + 1 then x else P i, by simp, ?_, ?_⟩
      · intro i hi
        by_cases q : i = n + 1
        · subst q
          simp [hx]
        · simp only [if_neg q]
          have := pm i (by omega)
          exact ⟨this.1, by omega⟩
      · intro i hi
        by_cases q : i = n
        · subst q
          simpa [pn] using a
        · simp only [if_neg (show i ≠ n + 1 by omega), if_neg (show i + 1 ≠ n + 1 by omega)]
          exact ps i (by omega)
  obtain ⟨P, -, pm, ps⟩ := back (ℓ - 1) x hx big
  refine ⟨P, ?_, fun i hi => (pm i (by omega)).1, fun i hi => ps i (by omega)⟩
  intro i hi j hj e
  have hi := mem_range.mp hi
  have hj := mem_range.mp hj
  have h1 := (pm i (by omega)).2
  have h2 := (pm j (by omega)).2
  rw [e] at h1
  omega

section high
variable (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c) (π : Fin b → Fin ℓ)
  (deg : ∀ x ∈ B, 2 * (ℓ + 1 + c + b) - 3 ≤
    (B.filter (A x)).card + (B.filter (fun y => A y x)).card)
  (no : ¬ ∃ P e r g, Emb A ℓ c b π P e r g)
  (HB : H = B.filter (fun x => ℓ + c + b ≤ (B.filter (A x)).card))

include o no HB in
/-- The end of a path of `ℓ` rich vertices has few in-neighbours off the path. -/
theorem few {P : ℕ → V} (p : Path A H ℓ P) {e : V} (pe : ∀ i < ℓ, P i ≠ e)
    (last : A (P (ℓ - 1)) e) :
    ((B.filter (fun y => A y e)) \ (range ℓ).image P).card < c := by
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  by_contra many
  obtain ⟨r, ri, hr⟩ := pick (fun _ : Fin c => B.filter (fun y => A y e)) ((range ℓ).image P)
    (fun _ => by rw [Fintype.card_fin]; omega)
  set X := (range ℓ).image P ∪ {e} ∪ univ.image r with hX
  have Xc : X.card ≤ ℓ + c + 1 := by
    have h1 := card_union_le ((range ℓ).image P ∪ {e}) (univ.image r)
    have h2 := card_union_le ((range ℓ).image P) {e}
    have h3 : (univ.image r).card ≤ c := by
      simpa using card_image_le (s := (univ : Finset (Fin c))) (f := r)
    rw [p.card, card_singleton] at h2
    rw [← hX] at h1
    omega
  obtain ⟨g, gi, hg⟩ := pick (fun j : Fin b => B.filter (A (P (π j)))) X (by
    intro j
    rw [Fintype.card_fin]
    have m := p.2.1 (π j) (π j).2
    rw [HB] at m
    have big := (mem_filter.mp m).2
    refine room (x := P (π j)) (m := ℓ + c) ?_ ?_ Xc (by omega)
    · exact mem_union_left _ (mem_union_left _ (mem_img (π j).2))
    · exact fun h => irr _ (mem_filter.mp h).2)
  have gX : ∀ j, (∀ i < ℓ, P i ≠ g j) ∧ g j ≠ e ∧ ∀ i, r i ≠ g j := by
    intro j
    have h := (hg j).2
    simp only [hX, mem_union, mem_singleton, not_or] at h
    exact ⟨fun i hi q => h.1.1 (q ▸ mem_img hi), h.1.2,
      fun i q => h.2 (q ▸ mem_image_of_mem _ (mem_univ i))⟩
  exact no ⟨P, e, r, g,
    { pinj := p.1
      pe := pe
      rinj := ri
      pr := fun i hi j q => (hr j).2 (q ▸ mem_img hi)
      re := fun j q => irr e (by simpa [q] using (mem_filter.mp (hr j).1).2)
      ginj := gi
      pg := fun i hi j => (gX j).1 i hi
      ge := fun j => (gX j).2.1
      rg := fun i j => (gX j).2.2 i
      step := p.2.2
      last := fun i hi => by
        have : i = ℓ - 1 := by omega
        exact this ▸ last
      inn := fun j => (mem_filter.mp (hr j).1).2
      out := fun j => (mem_filter.mp (hg j).1).2 }⟩

include o hc deg no HB in
theorem next {P : ℕ → V} (p : Path A H ℓ P) {e : V} (eB : e ∈ B) (pe : ∀ i < ℓ, P i ≠ e)
    (last : A (P (ℓ - 1)) e) :
    (B.filter (fun y => A y e)).card + 1 ≤ ℓ + c ∧ e ∈ H := by
  have f := few o π no HB p pe last
  have h := le_card_sdiff ((range ℓ).image P) (B.filter (fun y => A y e))
  rw [p.card] at h
  have d := deg e eB
  refine ⟨by omega, ?_⟩
  rw [HB]
  exact mem_filter.mpr ⟨eB, by omega⟩

include o hℓ hc deg no HB in
/-- Closed set of path ends: works for every `c` once `ℓ ≤ 2b+2`. -/
theorem noPath_count (hb : ℓ ≤ 2 * b + 2) : ¬ ∃ P, Path A H ℓ P := by
  rintro ⟨P, p⟩
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  have HsB : H ⊆ B := by rw [HB]; exact filter_subset _ _
  have rich : ∀ x ∈ H, ℓ + c + b ≤ (B.filter (A x)).card := by
    intro x hx
    rw [HB] at hx
    exact (mem_filter.mp hx).2
  set W := B.filter (fun e => ∃ P, Path A H ℓ P ∧ (∀ i < ℓ, P i ≠ e) ∧ A (P (ℓ - 1)) e) with hW
  have WB : W ⊆ B := filter_subset _ _
  have ne : W.Nonempty := by
    have h := le_card_sdiff ((range ℓ).image P) (B.filter (A (P (ℓ - 1))))
    rw [p.card] at h
    have := rich _ (p.2.1 (ℓ - 1) (by omega))
    obtain ⟨e, he⟩ : (B.filter (A (P (ℓ - 1))) \ (range ℓ).image P).Nonempty :=
      card_pos.mp (by omega)
    obtain ⟨h1, h2⟩ := mem_sdiff.mp he
    exact ⟨e, mem_filter.mpr ⟨(mem_filter.mp h1).1, P, p, fun i hi q => h2 (q ▸ mem_img hi),
      (mem_filter.mp h1).2⟩⟩
  have up : ∀ e ∈ W, (W.filter (fun y => A y e)).card + 1 ≤ ℓ + c := by
    intro e he
    obtain ⟨eB, Q, q, qe, a⟩ := mem_filter.mp he
    have := (next o hc π deg no HB q eB qe a).1
    have := card_le_card (filter_subset_filter (fun y => A y e) WB)
    omega
  have lo : ∀ e ∈ W, ℓ + c ≤ (W.filter (A e)).card := by
    intro e he
    obtain ⟨eB, Q, q, qe, a⟩ := mem_filter.mp he
    obtain ⟨inb, eH⟩ := next o hc π deg no HB q eB qe a
    have d := deg e eB
    set Q' : ℕ → V := fun i => if i + 1 < ℓ then Q (i + 1) else e with hQ'
    have q' : Path A H ℓ Q' := by
      refine ⟨?_, ?_, ?_⟩
      · intro i hi j hj eq'
        have hi := mem_range.mp hi
        have hj := mem_range.mp hj
        simp only [hQ'] at eq'
        split_ifs at eq' with x y y
        · have := q.1 (by simpa using x) (by simpa using y) eq'
          omega
        · exact (qe _ x eq').elim
        · exact (qe _ y eq'.symm).elim
        · omega
      · intro i hi
        simp only [hQ']
        split_ifs with x
        · exact q.2.1 _ x
        · exact eH
      · intro i hi
        simp only [hQ', if_pos hi]
        split_ifs with x
        · exact q.2.2 _ x
        · have : i + 1 = ℓ - 1 := by omega
          rw [this]
          exact a
    have Q'e : Q' (ℓ - 1) = e := by
      simp only [hQ']
      rw [if_neg (by omega)]
    have sub : (B.filter (A e)) \ (W.filter (A e)) ⊆ (range (ℓ - 2)).image Q' := by
      intro z hz
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
      obtain ⟨zB, ez⟩ := mem_filter.mp h1
      by_contra out
      apply h2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨zB, Q', q', ?_, by rw [Q'e]; exact ez⟩, ez⟩
      intro i hi eq'
      by_cases s1 : i < ℓ - 2
      · exact out (eq' ▸ mem_img s1)
      by_cases s2 : i = ℓ - 1
      · rw [s2, Q'e] at eq'
        exact irr _ (eq' ▸ ez)
      · have h3 : i + 1 = ℓ - 1 := by omega
        have h4 : Q' i = Q (ℓ - 1) := by
          simp only [hQ']
          rw [if_pos (by omega), h3]
        rw [h4] at eq'
        exact o _ _ a (eq' ▸ ez)
    have s1 := card_le_card sub
    have s2 := (card_image_le (s := range (ℓ - 2)) (f := Q'))
    rw [card_range] at s2
    have s3 := le_card_sdiff (W.filter (A e)) (B.filter (A e))
    omega
  have h1 := sum_lt_sum_of_nonempty ne (fun e he =>
    show (W.filter (fun y => A y e)).card < (W.filter (A e)).card by
      have := up e he
      have := lo e he
      omega)
  rw [dbl A W] at h1
  exact lt_irrefl _ h1

include o hℓ deg no HB in
/-- Longest path argument (XG-K7.16, Rafael with Codex): `c = 1`, every `ℓ`. -/
theorem noPath_max (h1 : c = 1) : ¬ ∃ P, Path A H ℓ P := by
  subst h1
  intro ex
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  have cap : ∀ n, (∃ P, Path A H n P) → n ≤ H.card := by
    rintro n ⟨P, p⟩
    rw [← p.card]
    apply card_le_card
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact p.2.1 i (mem_range.mp hi)
  set n := Nat.findGreatest (fun n => ∃ P, Path A H n P) H.card with hn
  have nl : ℓ ≤ n := Nat.le_findGreatest (cap ℓ ex) ex
  obtain ⟨P, p⟩ : ∃ P, Path A H n P := Nat.findGreatest_spec (P := fun n => ∃ P, Path A H n P)
    (cap ℓ ex) ex
  have top : ¬ ∃ P, Path A H (n + 1) P := by
    intro h
    have := Nat.le_findGreatest (P := fun n => ∃ P, Path A H n P) (cap _ h) h
    omega
  set Q : ℕ → V := fun i => P (i + (n - ℓ)) with hQ
  have q : Path A H ℓ Q := by
    refine ⟨?_, fun i hi => p.2.1 _ (by omega), fun i hi => ?_⟩
    · intro i hi j hj eq'
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      have := p.1 (by simp; omega) (by simp; omega) eq'
      omega
    · have := p.2.2 (i + (n - ℓ)) (by omega)
      simp only [hQ]
      rwa [show i + 1 + (n - ℓ) = i + (n - ℓ) + 1 by omega]
  have Qd : Q (ℓ - 1) = P (n - 1) := by
    simp only [hQ]
    congr 1
    omega
  have sub : B.filter (A (P (n - 1))) ⊆ insert (P 0) ((range (ℓ - 1)).image Q) := by
    intro e he
    obtain ⟨eB, de⟩ := mem_filter.mp he
    by_contra out
    simp only [mem_insert, not_or] at out
    have qe : ∀ i < ℓ, Q i ≠ e := by
      intro i hi eq'
      by_cases s : i < ℓ - 1
      · exact out.2 (eq' ▸ mem_img s)
      · have : i = ℓ - 1 := by omega
        rw [this, Qd] at eq'
        exact irr _ (eq' ▸ de)
    have a : A (Q (ℓ - 1)) e := Qd ▸ de
    have eH := (next o le_rfl π deg no HB q eB qe a).2
    have f := few o π no HB q qe a
    have all : B.filter (fun y => A y e) ⊆ (range ℓ).image Q :=
      sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have HsB : H ⊆ B := by rw [HB]; exact filter_subset _ _
    by_cases on : ∃ j < n, P j = e
    · obtain ⟨j, jn, rfl⟩ := on
      have j0 : j ≠ 0 := by
        rintro rfl
        exact out.1 rfl
      have jl : j < n - ℓ := by
        by_contra h
        exact qe (j - (n - ℓ)) (by omega) (by simp only [hQ]; congr 1; omega)
      have arc := p.2.2 (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at arc
      obtain ⟨i, hi, eq'⟩ := mem_image.mp
        (all (mem_filter.mpr ⟨HsB (p.2.1 (j - 1) (by omega)), arc⟩))
      have hi := mem_range.mp hi
      have := p.1 (by simp; omega) (by simp; omega) eq'
      omega
    · push Not at on
      apply top
      refine ⟨fun i => if i < n then P i else e, ?_, ?_, ?_⟩
      · intro i hi j hj eq'
        have hi := mem_range.mp hi
        have hj := mem_range.mp hj
        dsimp only at eq'
        split_ifs at eq' with x y y
        · exact p.1 (by simpa using x) (by simpa using y) eq'
        · exact (on _ x eq').elim
        · exact (on _ y eq'.symm).elim
        · omega
      · intro i hi
        dsimp only
        split_ifs with x
        · exact p.2.1 _ x
        · exact eH
      · intro i hi
        dsimp only
        rw [if_pos (show i < n by omega)]
        split_ifs with x
        · exact p.2.2 _ x
        · rw [show i = n - 1 by omega]
          exact de
  have h1 := card_le_card sub
  have h2 := card_insert_le (P 0) ((range (ℓ - 1)).image Q)
  have h3 := card_image_le (s := range (ℓ - 1)) (f := Q)
  rw [card_range] at h3
  have m := p.2.1 (n - 1) (by omega)
  rw [HB] at m
  have := (mem_filter.mp m).2
  omega
end high

/-- `freePath` inside a finite set. -/
theorem inside [Fintype V] (o : ∀ x y, A x y → ¬ A y x) {L : Finset V} {k n : ℕ} (hk : 2 ≤ k)
    (nk : n < k) (high : ¬ Col A L (2 * k - 3)) :
    ∃ P, Path A L n P ∧ ∀ i < n, k ≤ (L.filter (A (P i)) \ (range n).image P).card + n := by
  obtain ⟨R, hR⟩ : ∃ R : V → V → Prop, ∀ x y, R x y ↔ A x y ∧ x ∈ L ∧ y ∈ L := ⟨_, fun _ _ => Iff.rfl⟩
  have chi : ((2 * k - 2 : ℕ) : ℕ∞) ≤ (fromRel R).chromaticNumber := by
    by_contra h
    have lt := lt_of_not_ge h
    have col : (fromRel R).Colorable (2 * k - 3) := by
      apply chromaticNumber_le_iff_colorable.mp
      have e : ((2 * k - 2 : ℕ) : ℕ∞) = ((2 * k - 3 : ℕ) : ℕ∞) + 1 := by
        rw [show 2 * k - 2 = 2 * k - 3 + 1 by omega]
        push_cast
        rfl
      rw [e] at lt
      exact Order.le_of_lt_add_one lt
    obtain ⟨f⟩ := col
    refine high ⟨fun x => (f x).val, fun x _ => (f x).2, ?_⟩
    intro x hx y hy a e
    refine f.valid (v := x) (w := y) ?_ (Fin.ext e)
    rw [fromRel_adj]
    exact ⟨by rintro rfl; exact o _ _ a a, .inl ((hR _ _).mpr ⟨a, hx, hy⟩)⟩
  obtain ⟨P, inj, st, sup⟩ := CLBurrPath.freePath (A := R) (c := n)
    (fun x y h h' => o _ _ ((hR _ _).mp h).1 ((hR _ _).mp h').1) hk chi nk.le
  have mem : ∀ i < n, P i ∈ L := by
    intro i hi
    have h := sup i hi
    obtain ⟨z, hz⟩ : (univ.filter fun z => z ∉ (range n).image P ∧ R (P i) z).Nonempty :=
      card_pos.mp (by omega)
    exact ((hR _ _).mp (mem_filter.mp hz).2.2).2.1
  refine ⟨P, ⟨inj, mem, fun i hi => ((hR _ _).mp (st i hi)).1⟩, fun i hi => ?_⟩
  refine (sup i hi).trans (Nat.add_le_add_right (card_le_card ?_) _)
  intro z hz
  obtain ⟨-, h1, h2⟩ := mem_filter.mp hz
  have h2 := (hR _ _).mp h2
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨h2.2.2, h2.1⟩, h1⟩

theorem glue {S : Finset V} {p : V → Prop} [DecidablePred p] {m n : ℕ} (h1 : Col A (S.filter p) m)
    (h2 : Col A (S.filter (fun x => ¬ p x)) n) : Col A S (m + n) := by
  obtain ⟨f, fl, fp⟩ := h1
  obtain ⟨g, gl, gp⟩ := h2
  refine ⟨fun x => if p x then f x else m + g x, ?_, ?_⟩
  · intro x hx
    dsimp only
    split_ifs with h
    · have := fl x (mem_filter.mpr ⟨hx, h⟩)
      omega
    · have := gl x (mem_filter.mpr ⟨hx, h⟩)
      omega
  · intro x hx y hy a
    dsimp only
    split_ifs with h h' h'
    · exact fp x (mem_filter.mpr ⟨hx, h⟩) y (mem_filter.mpr ⟨hy, h'⟩) a
    · have := fl x (mem_filter.mpr ⟨hx, h⟩)
      omega
    · have := fl y (mem_filter.mpr ⟨hy, h'⟩)
      omega
    · have := gp x (mem_filter.mpr ⟨hx, h⟩) y (mem_filter.mpr ⟨hy, h'⟩) a
      omega

theorem monoCol {S : Finset V} {m n : ℕ} (h : Col A S m) (le : m ≤ n) : Col A S n := by
  obtain ⟨f, l, p⟩ := h
  exact ⟨f, fun x hx => (l x hx).trans_le le, p⟩

section low
variable [Fintype V] (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (π : Fin b → Fin ℓ)
  {L : Finset V} (LB : L ⊆ B)
  (inn : ∀ x ∈ L, ℓ + c + b ≤ (B.filter (fun y => A y x)).card)
  (no : ¬ ∃ P e r g, Emb A ℓ c b π P e r g)

include o hℓ inn no in
theorem lowA : Col A L (2 * (ℓ + 1 + b) - 3) := by
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  by_contra high
  obtain ⟨P, p, sup⟩ := inside (n := ℓ) o (by omega) (by omega) high
  obtain ⟨g, gi, hg⟩ := pick (fun j : Option (Fin b) =>
    L.filter (A (P (j.elim (ℓ - 1) (fun j => (π j).val))))) ((range ℓ).image P) (by
      intro j
      rw [Fintype.card_option, Fintype.card_fin]
      have : j.elim (ℓ - 1) (fun j => (π j).val) < ℓ := by
        cases j with
        | none => simp only [Option.elim]; omega
        | some j => exact (π j).2
      have := sup _ this
      omega)
  have gP : ∀ j, ∀ i < ℓ, P i ≠ g j := fun j i hi q => (hg j).2 (q ▸ mem_img hi)
  have e0 := mem_filter.mp (hg none).1
  set X := (range ℓ).image P ∪ univ.image g with hX
  have Xc : X.card ≤ ℓ + b + 1 := by
    have h1 := card_union_le ((range ℓ).image P) (univ.image g)
    have h3 := card_image_le (s := (univ : Finset (Option (Fin b)))) (f := g)
    rw [card_univ, Fintype.card_option, Fintype.card_fin] at h3
    rw [p.card, ← hX] at h1
    omega
  obtain ⟨r, ri, hr⟩ := pick (fun _ : Fin c => B.filter (fun y => A y (g none))) X (by
    intro _
    rw [Fintype.card_fin]
    have := inn _ e0.1
    refine room (x := g none) (m := ℓ + b) ?_ ?_ Xc (by omega)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
    · exact fun h => irr _ (mem_filter.mp h).2)
  have rg : ∀ i j, r i ≠ g j := fun i j q =>
    (hr i).2 (mem_union_right _ (q ▸ mem_image_of_mem _ (mem_univ j)))
  exact no ⟨P, g none, r, fun j => g (some j),
    { pinj := p.1
      pe := gP none
      rinj := ri
      pr := fun i hi j q => (hr j).2 (mem_union_left _ (q ▸ mem_img hi))
      re := fun j => rg j none
      ginj := fun i j h => Option.some_injective _ (gi h)
      pg := fun i hi j => gP (some j) i hi
      ge := fun j h => by simpa using gi h
      rg := fun i j => rg i (some j)
      step := p.2.2
      last := fun i hi => by
        have : i = ℓ - 1 := by omega
        exact this ▸ e0.2
      inn := fun j => (mem_filter.mp (hr j).1).2
      out := fun j => (mem_filter.mp (hg (some j)).1).2 }⟩

include o inn no in
/-- One more in-leaf is saved when the first spine vertex carries no out-leaf. -/
theorem lowB (two : 2 ≤ ℓ) (bare : ∀ j, (π j).val ≠ 0) : Col A L (2 * (ℓ + b) - 3) := by
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  by_contra high
  obtain ⟨Q, q, sup⟩ := inside (n := ℓ - 1) o (by omega) (by omega) high
  obtain ⟨g, gi, hg⟩ := pick (fun j : Option (Fin b) =>
    L.filter (A (Q (j.elim (ℓ - 2) (fun j => (π j).val - 1))))) ((range (ℓ - 1)).image Q) (by
      intro j
      rw [Fintype.card_option, Fintype.card_fin]
      have : j.elim (ℓ - 2) (fun j => (π j).val - 1) < ℓ - 1 := by
        cases j with
        | none => simp only [Option.elim]; omega
        | some j =>
          have := (π j).2
          have := bare j
          simp only [Option.elim]
          omega
      have := sup _ this
      omega)
  have gQ : ∀ j, ∀ i < ℓ - 1, Q i ≠ g j := fun j i hi h => (hg j).2 (h ▸ mem_img hi)
  have e0 := mem_filter.mp (hg none).1
  set X := (range (ℓ - 1)).image Q ∪ univ.image g with hX
  have Xc : X.card ≤ ℓ + b := by
    have h1 := card_union_le ((range (ℓ - 1)).image Q) (univ.image g)
    have h3 := card_image_le (s := (univ : Finset (Option (Fin b)))) (f := g)
    rw [card_univ, Fintype.card_option, Fintype.card_fin] at h3
    rw [q.card, ← hX] at h1
    omega
  obtain ⟨r, ri, hr⟩ := pick (fun j : Option (Fin c) =>
      B.filter (fun y => A y (j.elim (Q 0) (fun _ => g none)))) X (by
    intro j
    rw [Fintype.card_option, Fintype.card_fin]
    cases j with
    | none =>
      have := inn _ (q.2.1 0 (by omega))
      refine room (x := Q 0) (m := ℓ + b - 1) ?_ ?_ (by omega) (le_trans (show c + 1 + (ℓ + b - 1) ≤ ℓ + c + b by omega) this)
      · exact mem_union_left _ (mem_img (by omega))
      · exact fun h => irr _ (mem_filter.mp h).2
    | some j =>
      have := inn _ e0.1
      refine room (x := g none) (m := ℓ + b - 1) ?_ ?_ (by omega) (le_trans (show c + 1 + (ℓ + b - 1) ≤ ℓ + c + b by omega) this)
      · exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
      · exact fun h => irr _ (mem_filter.mp h).2)
  have rg : ∀ i j, r i ≠ g j := fun i j h =>
    (hr i).2 (mem_union_right _ (h ▸ mem_image_of_mem _ (mem_univ j)))
  have rQ : ∀ i < ℓ - 1, ∀ j, Q i ≠ r j := fun i hi j h =>
    (hr j).2 (mem_union_left _ (h ▸ mem_img hi))
  exact no ⟨fun i => if i = 0 then r none else Q (i - 1), g none, fun j => r (some j),
    fun j => g (some j),
    { pinj := by
        intro i hi j hj h
        have hi := mem_range.mp hi
        have hj := mem_range.mp hj
        dsimp only at h
        split_ifs at h with x y y
        · omega
        · exact (rQ _ (by omega) _ h.symm).elim
        · exact (rQ _ (by omega) _ h).elim
        · have := q.1 (by simp; omega) (by simp; omega) h
          omega
      pe := by
        intro i hi
        split_ifs
        · exact rg none none
        · exact gQ none _ (by omega)
      rinj := fun i j h => Option.some_injective _ (ri h)
      pr := by
        intro i hi j
        split_ifs
        · intro h
          simpa using ri h
        · exact rQ _ (by omega) _
      re := fun j => rg _ none
      ginj := fun i j h => Option.some_injective _ (gi h)
      pg := by
        intro i hi j
        split_ifs
        · exact rg none (some j)
        · exact gQ (some j) _ (by omega)
      ge := fun j h => by simpa using gi h
      rg := fun i j => rg (some i) (some j)
      step := by
        intro i hi
        rw [if_neg (show i + 1 ≠ 0 by omega)]
        split_ifs with x
        · subst x
          exact (mem_filter.mp (hr none).1).2
        · have := q.2.2 (i - 1) (by omega)
          rwa [show i - 1 + 1 = i + 1 - 1 by omega] at this
      last := by
        intro i hi
        rw [if_neg (show i ≠ 0 by omega), show i - 1 = ℓ - 2 by omega]
        exact e0.2
      inn := fun j => (mem_filter.mp (hr (some j)).1).2
      out := by
        intro j
        rw [if_neg (bare j)]
        exact (mem_filter.mp (hg (some j)).1).2 }⟩
end low

/-- Relational form. -/
theorem famRel [Fintype V] (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c)
    (π : Fin b → Fin ℓ) (h1 : c = 1 ∨ ℓ ≤ 2 * b + 2)
    (h2 : ℓ ≤ 2 * c + 1 ∨ ℓ ≤ 2 * c + 3 ∧ ∀ j, (π j).val ≠ 0)
    (S : Finset V) (high : ¬ Col A S (2 * (ℓ + 1 + c + b) - 3)) :
    ∃ P e r g, Emb A ℓ c b π P e r g := by
  obtain ⟨B, -, -, bad, deg⟩ := crit o high
  by_contra no
  have hH : Col A (B.filter (fun x => ℓ + c + b ≤ (B.filter (A x)).card)) (ℓ - 1) := by
    by_contra h
    have ex := long o hℓ h
    rcases h1 with h1 | h1
    · exact noPath_max o hℓ π deg no rfl h1 ex
    · exact noPath_count o hℓ hc π deg no rfl h1 ex
  set L := B.filter (fun x => ¬ ℓ + c + b ≤ (B.filter (A x)).card) with hL
  have inn : ∀ x ∈ L, ℓ + c + b ≤ (B.filter (fun y => A y x)).card := by
    intro x hx
    obtain ⟨xB, h⟩ := mem_filter.mp hx
    have := deg x xB
    omega
  have join : ∀ n, Col A L n → Col A B (ℓ - 1 + n) := fun n h =>
    glue (p := fun x => ℓ + c + b ≤ (B.filter (A x)).card) hH h
  clear_value L
  by_cases big : ℓ ≤ 2 * c + 1
  · have t := join _ (lowA o hℓ π inn no)
    exact bad (monoCol t (by omega))
  · obtain ⟨h3, bare⟩ := h2.resolve_left big
    have t := join _ (lowB o π inn no (by omega) bare)
    exact bad (monoCol t (by omega))

/-- The tree: spine, end, in-leaves, out-leaves. -/
abbrev Vert (ℓ c b : ℕ) := (Fin ℓ ⊕ Unit) ⊕ (Fin c ⊕ Fin b)

def tree (ℓ c b : ℕ) (π : Fin b → Fin ℓ) : Digraph (Vert ℓ c b) where
  Adj x y := match x, y with
    | .inl (.inl i), .inl (.inl j) => i.val + 1 = j.val
    | .inl (.inl i), .inl (.inr _) => i.val + 1 = ℓ
    | .inr (.inl _), .inl (.inr _) => True
    | .inl (.inl i), .inr (.inr j) => π j = i
    | _, _ => False

/-- `D` contains the tree. -/
theorem famTree (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c) (π : Fin b → Fin ℓ) (h1 : c = 1 ∨ ℓ ≤ 2 * b + 2)
    (h2 : ℓ ≤ 2 * c + 1 ∨ ℓ ≤ 2 * c + 3 ∧ ∀ j, (π j).val ≠ 0)
    (V : Type) [Fintype V] (D : Digraph V)
    (chi : ((2 * Fintype.card (Vert ℓ c b) - 2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ∃ f : Vert ℓ c b → V, Function.Injective f ∧
      ∀ x y, (tree ℓ c b π).Adj x y → D.Adj (f x) (f y) := by
  have size : Fintype.card (Vert ℓ c b) = ℓ + 1 + c + b := by
    simp [Vert]
    omega
  rw [size] at chi
  let n := Fintype.equivFin V
  obtain ⟨A, hA⟩ : ∃ A : V → V → Prop, ∀ x y, A x y ↔ D.Adj x y ∧ x ≠ y ∧ (D.Adj y x → n x < n y) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have o : ∀ x y, A x y → ¬ A y x := by
    intro x y h h'
    obtain ⟨a, -, u⟩ := (hA _ _).mp h
    obtain ⟨a', -, u'⟩ := (hA _ _).mp h'
    exact lt_asymm (u a') (u' a)
  have high : ¬ Col A univ (2 * (ℓ + 1 + c + b) - 3) := by
    rintro ⟨f, lt, pr⟩
    have one : ∀ x y, x ≠ y → D.Adj x y → f x ≠ f y := by
      intro x y ne a
      by_cases back : D.Adj y x
      · rcases lt_trichotomy (n x) (n y) with q | q | q
        · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun _ => q⟩)
        · exact (ne (n.injective q)).elim
        · exact (pr y (mem_univ _) x (mem_univ _) ((hA _ _).mpr ⟨back, ne.symm, fun _ => q⟩)).symm
      · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun h => (back h).elim⟩)
    have col : (fromRel D.Adj).Colorable (2 * (ℓ + 1 + c + b) - 3) :=
      ⟨Coloring.mk (fun x => ⟨f x, lt x (mem_univ _)⟩) (by
        intro x y a e
        obtain ⟨ne, a⟩ := (fromRel_adj _ _ _).mp a
        have e := congrArg Fin.val e
        rcases a with a | a
        · exact one x y ne a e
        · exact one y x ne.symm a e.symm)⟩
    have le := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
    have : 2 * (ℓ + 1 + c + b) - 2 ≤ 2 * (ℓ + 1 + c + b) - 3 := by exact_mod_cast le
    omega
  obtain ⟨P, e, r, g, m⟩ := famRel o hℓ hc π h1 h2 univ high
  refine ⟨Sum.elim (Sum.elim (fun i => P i) (fun _ => e)) (Sum.elim r g), ?_, ?_⟩
  · refine Function.Injective.sumElim (Function.Injective.sumElim ?_ ?_ ?_)
      (Function.Injective.sumElim m.rinj m.ginj m.rg) ?_
    · intro i j h
      exact Fin.ext (m.pinj (by simp) (by simp) h)
    · intro _ _ _
      rfl
    · exact fun i _ => m.pe i i.2
    · rintro (i | _) (j | j)
      · exact m.pr i i.2 j
      · exact m.pg i i.2 j
      · exact (m.re j).symm
      · exact (m.ge j).symm
  · rintro ((i | _) | (i | i)) ((j | _) | (j | j)) h
    · have h : i.val + 1 = j.val := h
      have := m.step i (by omega)
      rw [h] at this
      exact ((hA _ _).mp this).1
    · exact ((hA _ _).mp (m.last i h)).1
    · exact h.elim
    · have h : π j = i := h
      subst h
      exact ((hA _ _).mp (m.out j)).1
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact ((hA _ _).mp (m.inn i)).1
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact h.elim

end CLBurrFam


section
open BurrFamilyTools
namespace CLBurrFam
open Finset SimpleGraph CLBurrThree
open scoped Classical
variable {V : Type} {A : V → V → Prop} {B H : Finset V} {ℓ c b : ℕ}

/-- Shifting a path, as in Claude's counting lemma. -/
theorem slidePath {Q : ℕ → V} {e : V} (hℓ : 1 ≤ ℓ) (q : Path A H ℓ Q)
    (eH : e ∈ H) (qe : ∀ i < ℓ, Q i ≠ e) (a : A (Q (ℓ - 1)) e) :
    ∃ R, Path A H ℓ R ∧ R (ℓ-1) = e ∧ ∀ i, i+1 < ℓ → R i = Q (i+1) := by
  set Q' : ℕ → V := fun i => if i + 1 < ℓ then Q (i + 1) else e with hQ'
  have q' : Path A H ℓ Q' := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi j hj eq'
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      simp only [hQ'] at eq'
      split_ifs at eq' with x y y
      · have := q.1 (by simpa using x) (by simpa using y) eq'
        omega
      · exact (qe _ x eq').elim
      · exact (qe _ y eq'.symm).elim
      · omega
    · intro i hi
      simp only [hQ']
      split_ifs with x
      · exact q.2.1 _ x
      · exact eH
    · intro i hi
      simp only [hQ', if_pos hi]
      split_ifs with x
      · exact q.2.2 _ x
      · have : i + 1 = ℓ - 1 := by omega
        rw [this]
        exact a
  have Q'e : Q' (ℓ - 1) = e := by
    simp only [hQ']
    rw [if_neg (by omega)]
  exact ⟨Q', q', Q'e, fun i hi => if_pos hi⟩

/-- Minimal closure under path shifts (adapted from B2079).
Up to s exits per state can be ignored. -/
theorem closedEnds {s : ℕ} (hℓ : 1 ≤ ℓ) (sub : H ⊆ B)
    (rich : ∀ x ∈ H, ℓ + s < (B.filter (A x)).card)
    (bad : ∀ P, Path A H ℓ P → ∃ E : Finset V, E.card ≤ s ∧
      ∀ e ∈ B, A (P (ℓ-1)) e → (∀ i < ℓ, P i ≠ e) → e ∉ E →
       e ∈ H ∧ (B.filter (fun y => A y e)).card + s < (B.filter (A e)).card) :
    ¬ ∃ P, Path A H ℓ P := by
  intro ex
  let L := fun (P : ℕ → V) (e : V) =>
    e ∈ B ∧ A (P (ℓ-1)) e ∧ (∀ i < ℓ, P i ≠ e) ∧ e ∈ H ∧
    (B.filter (fun y => A y e)).card + s < (B.filter (A e)).card
  let ends := fun U : Finset V => B.filter (fun e => ∃ P, Path A U ℓ P ∧ L P e)
  have mono : ∀ {U U' : Finset V}, U ⊆ U' → ends U ⊆ ends U' := by
    intro U U' h e he
    obtain ⟨m,P,p,z⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨m,P,⟨p.1,fun i hi => h (p.2.1 i hi),p.2.2⟩,z⟩
  obtain ⟨U, hu, mini⟩ := exists_min_image
    (H.powerset.filter (fun U => (∃ P, Path A U ℓ P) ∧ ends U ⊆ U)) card
    ⟨H,mem_filter.mpr ⟨mem_powerset_self _,ex,by
      intro e he
      obtain ⟨_,_,_,z⟩ := mem_filter.mp he
      exact z.2.2.2.1⟩⟩
  obtain ⟨uh,⟨P,p⟩,cl⟩ := mem_filter.mp hu
  rw [mem_powerset] at uh
  have up : ∀ {R}, Path A U ℓ R → Path A H ℓ R :=
    fun r => ⟨r.1,fun i hi => uh (r.2.1 i hi),r.2.2⟩
  have step {R} (r : Path A U ℓ R) : ∃ e, L R e := by
    obtain ⟨E, es, ok⟩ := bad R (up r)
    have small := card_union_le ((range ℓ).image R) E
    rw [r.card] at small
    have big := rich _ ((up r).2.1 (ℓ-1) (by omega))
    obtain ⟨e,m,n⟩ := exists_mem_notMem_of_card_lt_card
      (show ((range ℓ).image R ∪ E).card < (B.filter (A (R (ℓ-1)))).card by omega)
    obtain ⟨em,a⟩ := mem_filter.mp m
    have ne : ∀ i < ℓ, R i ≠ e := fun i hi eq => n (mem_union_left _ (eq ▸ mem_img hi))
    exact ⟨e,em,a,ne,ok e em a ne (fun h => n (mem_union_right _ h))⟩
  have suffix (t : ℕ) (ht : t ≤ ℓ) :
      ∃ R, Path A U ℓ R ∧ ∀ i < ℓ, ℓ ≤ i+t → R i ∈ ends U := by
    induction t with
    | zero => exact ⟨P,p,fun i hi h => by omega⟩
    | succ t ih =>
      obtain ⟨R,r,tail⟩ := ih (by omega)
      obtain ⟨e,m⟩ := step r
      have me : e ∈ ends U := mem_filter.mpr ⟨m.1,R,r,m⟩
      obtain ⟨Q,q,last,rest⟩ := slidePath hℓ r (cl me) m.2.2.1 m.2.1
      refine ⟨Q,q,fun i hi h => ?_⟩
      by_cases u : i+1 < ℓ
      · rw [rest i u]
        exact tail _ u (by omega)
      rw [show i = ℓ-1 by omega,last]
      exact me
  obtain ⟨R,r,tail⟩ := suffix ℓ le_rfl
  have eq : ends U = U := eq_of_subset_of_card_le cl (mini _ (mem_filter.mpr
    ⟨mem_powerset.mpr (cl.trans uh), ⟨R,r.1,fun i hi => tail i hi (by omega),r.2.2⟩,
      mono cl⟩))
  have non : U.Nonempty := ⟨P 0,p.2.1 0 hℓ⟩
  have less : ∀ x ∈ U, (U.filter (fun y => A y x)).card < (U.filter (A x)).card := by
    intro x hx
    have hx' : x ∈ ends U := by rwa [eq]
    obtain ⟨_,Q,q,d⟩ := mem_filter.mp hx'
    obtain ⟨J,j,last,_⟩ := slidePath hℓ q hx d.2.2.1 d.2.1
    obtain ⟨E,es,ok⟩ := bad J (up j)
    have inc : B.filter (A x) ⊆ U.filter (A x) ∪ E := by
      intro e he
      obtain ⟨em,a⟩ := mem_filter.mp he
      by_cases m : e ∈ E
      · exact mem_union_right _ m
      refine mem_union_left _ (mem_filter.mpr ⟨?_,a⟩)
      by_cases n : ∀ i < ℓ, J i ≠ e
      · rw [← last] at a
        exact cl (mem_filter.mpr ⟨em,J,j,em,a,n,ok e em a n m⟩)
      push Not at n
      obtain ⟨i,hi,rfl⟩ := n
      exact j.2.1 _ hi
    have le := (card_le_card inc).trans (card_union_le _ _)
    have le' := card_le_card (filter_subset_filter (fun y => A y x) (uh.trans sub))
    have := d.2.2.2.2
    omega
  have h := sum_lt_sum_of_nonempty non less
  rw [dbl A U] at h
  exact lt_irrefl _ h

theorem noPath_closed (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c)
    (π : Fin b → Fin ℓ)
    (deg : ∀ x ∈ B, 2 * (ℓ + 1 + c + b) - 3 ≤
      (B.filter (A x)).card + (B.filter (fun y => A y x)).card)
    (no : ¬ ∃ P e r g, Emb A ℓ c b π P e r g)
    (HB : H = B.filter (fun x => ℓ + c + b ≤ (B.filter (A x)).card)) :
    ¬ ∃ P, Path A H ℓ P := by
  apply closedEnds (B := B) (s := 0) hℓ (by rw [HB]; exact filter_subset _ _)
  · intro x hx
    rw [HB] at hx
    have := (mem_filter.mp hx).2
    omega
  intro P p
  refine ⟨∅,by simp,fun e em a n _ => ?_⟩
  obtain ⟨lo,eh⟩ := next o hc π deg no HB p em n a
  have := deg e em
  exact ⟨eh,by omega⟩
end CLBurrFam
end

section
open BurrFamilyTools
namespace CLBurrFam
open Finset SimpleGraph CLBurrThree
open scoped Classical
variable {V : Type} {A : V → V → Prop} {B H : Finset V} {ℓ c b : ℕ}

/- Claude's assembly, now with the unrestricted high-class lemma. -/
theorem famRel_closed [Fintype V] (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c)
    (π : Fin b → Fin ℓ)
    (h2 : ℓ ≤ 2 * c + 1 ∨ ℓ ≤ 2 * c + 3 ∧ ∀ j, (π j).val ≠ 0)
    (S : Finset V) (high : ¬ Col A S (2 * (ℓ + 1 + c + b) - 3)) :
    ∃ P e r g, Emb A ℓ c b π P e r g := by
  obtain ⟨B, -, -, bad, deg⟩ := crit o high
  by_contra no
  have hH : Col A (B.filter (fun x => ℓ + c + b ≤ (B.filter (A x)).card)) (ℓ - 1) := by
    by_contra h
    have ex := long o hℓ h
    exact noPath_closed o hℓ hc π deg no rfl ex
  set L := B.filter (fun x => ¬ ℓ + c + b ≤ (B.filter (A x)).card) with hL
  have inn : ∀ x ∈ L, ℓ + c + b ≤ (B.filter (fun y => A y x)).card := by
    intro x hx
    obtain ⟨xB, h⟩ := mem_filter.mp hx
    have := deg x xB
    omega
  have join : ∀ n, Col A L n → Col A B (ℓ - 1 + n) := fun n h =>
    glue (p := fun x => ℓ + c + b ≤ (B.filter (A x)).card) hH h
  clear_value L
  by_cases big : ℓ ≤ 2 * c + 1
  · have t := join _ (lowA o hℓ π inn no)
    exact bad (monoCol t (by omega))
  · obtain ⟨h3, bare⟩ := h2.resolve_left big
    have t := join _ (lowB o π inn no (by omega) bare)
    exact bad (monoCol t (by omega))

theorem famTree_closed (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c) (π : Fin b → Fin ℓ)
    (h2 : ℓ ≤ 2 * c + 1 ∨ ℓ ≤ 2 * c + 3 ∧ ∀ j, (π j).val ≠ 0)
    (V : Type) [Fintype V] (D : Digraph V)
    (chi : ((2 * Fintype.card (Vert ℓ c b) - 2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ∃ f : Vert ℓ c b → V, Function.Injective f ∧
      ∀ x y, (tree ℓ c b π).Adj x y → D.Adj (f x) (f y) := by
  have size : Fintype.card (Vert ℓ c b) = ℓ + 1 + c + b := by
    simp [Vert]
    omega
  rw [size] at chi
  let n := Fintype.equivFin V
  obtain ⟨A, hA⟩ : ∃ A : V → V → Prop, ∀ x y, A x y ↔ D.Adj x y ∧ x ≠ y ∧ (D.Adj y x → n x < n y) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have o : ∀ x y, A x y → ¬ A y x := by
    intro x y h h'
    obtain ⟨a, -, u⟩ := (hA _ _).mp h
    obtain ⟨a', -, u'⟩ := (hA _ _).mp h'
    exact lt_asymm (u a') (u' a)
  have high : ¬ Col A univ (2 * (ℓ + 1 + c + b) - 3) := by
    rintro ⟨f, lt, pr⟩
    have one : ∀ x y, x ≠ y → D.Adj x y → f x ≠ f y := by
      intro x y ne a
      by_cases back : D.Adj y x
      · rcases lt_trichotomy (n x) (n y) with q | q | q
        · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun _ => q⟩)
        · exact (ne (n.injective q)).elim
        · exact (pr y (mem_univ _) x (mem_univ _) ((hA _ _).mpr ⟨back, ne.symm, fun _ => q⟩)).symm
      · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun h => (back h).elim⟩)
    have col : (fromRel D.Adj).Colorable (2 * (ℓ + 1 + c + b) - 3) :=
      ⟨Coloring.mk (fun x => ⟨f x, lt x (mem_univ _)⟩) (by
        intro x y a e
        obtain ⟨ne, a⟩ := (fromRel_adj _ _ _).mp a
        have e := congrArg Fin.val e
        rcases a with a | a
        · exact one x y ne a e
        · exact one y x ne.symm a e.symm)⟩
    have le := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
    have : 2 * (ℓ + 1 + c + b) - 2 ≤ 2 * (ℓ + 1 + c + b) - 3 := by exact_mod_cast le
    omega
  obtain ⟨P, e, r, g, m⟩ := famRel_closed o hℓ hc π h2 univ high
  refine ⟨Sum.elim (Sum.elim (fun i => P i) (fun _ => e)) (Sum.elim r g), ?_, ?_⟩
  · refine Function.Injective.sumElim (Function.Injective.sumElim ?_ ?_ ?_)
      (Function.Injective.sumElim m.rinj m.ginj m.rg) ?_
    · intro i j h
      exact Fin.ext (m.pinj (by simp) (by simp) h)
    · intro _ _ _
      rfl
    · exact fun i _ => m.pe i i.2
    · rintro (i | _) (j | j)
      · exact m.pr i i.2 j
      · exact m.pg i i.2 j
      · exact (m.re j).symm
      · exact (m.ge j).symm
  · rintro ((i | _) | (i | i)) ((j | _) | (j | j)) h
    · have h : i.val + 1 = j.val := h
      have := m.step i (by omega)
      rw [h] at this
      exact ((hA _ _).mp this).1
    · exact ((hA _ _).mp (m.last i h)).1
    · exact h.elim
    · have h : π j = i := h
      subst h
      exact ((hA _ _).mp (m.out j)).1
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact ((hA _ _).mp (m.inn i)).1
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact h.elim

end CLBurrFam
end

section
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace CLBurrFam
open Finset SimpleGraph
open scoped Classical
variable {ℓ c b : ℕ}
theorem order (ℓ c b : ℕ) : Fintype.card (Vert ℓ c b) = ℓ+1+c+b := by
  simp [Vert]
  omega

theorem oriented (π : Fin b → Fin ℓ) : IsOrientedTree (tree ℓ c b π) := by
  let G := fromRel (tree ℓ c b π).Adj
  let a : Fin ℓ → Vert ℓ c b := fun i => .inl (.inl i)
  let e : Vert ℓ c b := .inl (.inr ())
  let u : Fin c → Vert ℓ c b := fun i => .inr (.inl i)
  let w : Fin b → Vert ℓ c b := fun i => .inr (.inr i)
  let nxt := fun i : Fin ℓ => if h : i.val+1 < ℓ then a ⟨i.val+1,h⟩ else e
  have asym : ∀ x y, (tree ℓ c b π).Adj x y → ¬(tree ℓ c b π).Adj y x := by
    rintro ((i|_)|(j|j)) ((k|_)|(m|m)) <;> simp [tree]; omega
  have adj : ∀ x y, (tree ℓ c b π).Adj x y → G.Adj x y :=
    fun x y h => (fromRel_adj _ _ _).mpr ⟨by rintro rfl; exact asym _ _ h h,.inl h⟩
  have chain (i : Fin ℓ) : G.Adj (a i) (nxt i) := by
    apply adj
    dsimp only [nxt]
    split
    · exact rfl
    · change i.val+1 = ℓ
      omega
  have toEnd (i : Fin ℓ) : G.Reachable (a i) e := by
    have aux (n : ℕ) (j : Fin ℓ) (h : ℓ ≤ j.val+n) : G.Reachable (a j) e := by
      induction n generalizing j with
      | zero => omega
      | succ n ih =>
        have step := (chain j).reachable
        dsimp only [nxt] at step
        split at step
        · exact step.trans (ih _ (by simp; omega))
        · exact step
    exact aux ℓ i (by omega)
  have reach : ∀ x, G.Reachable x e := by
    rintro ((i|⟨⟩)|(j|j))
    · exact toEnd i
    · exact .rfl
    · exact (adj (u j) e trivial).reachable
    · exact (adj (a (π j)) (w j) rfl).symm.reachable.trans (toEnd _)
  have con : G.Connected := by
    constructor
    · exact fun x y => (reach x).trans (reach y).symm
  let F : (Fin ℓ ⊕ Fin c ⊕ Fin b) → G.edgeSet := Sum.elim
    (fun i => ⟨s(a i,nxt i),chain i⟩) (Sum.elim
      (fun j => ⟨s(u j,e),adj _ _ trivial⟩)
      (fun j => ⟨s(a (π j),w j),adj _ _ rfl⟩))
  have cov : ∀ x y, (tree ℓ c b π).Adj x y → ∃ i, (F i).val = s(x,y) := by
    rintro ((i|⟨⟩)|(j|j)) ((k|⟨⟩)|(m|m)) h <;> simp [tree] at h
    · refine ⟨.inl i,?_⟩
      have eq : i.val+1 < ℓ := by omega
      have he : (⟨i.val+1,eq⟩ : Fin ℓ) = k := Fin.ext h
      simp [F,nxt,eq,he,a]
    · refine ⟨.inl i,?_⟩
      simp [F,nxt,show ¬i.val+1 < ℓ by omega,a,e]
    · subst i
      exact ⟨.inr (.inr m),rfl⟩
    · exact ⟨.inr (.inl j),rfl⟩
  have sur : Function.Surjective F := by
    rintro ⟨p,hp⟩
    induction p using Sym2.ind with
    | _ x y =>
      rcases ((fromRel_adj _ _ _).mp ((mem_edgeSet G).mp hp)).2 with h|h
      · obtain ⟨i,hi⟩ := cov x y h
        exact ⟨i,Subtype.ext hi⟩
      obtain ⟨i,hi⟩ := cov y x h
      exact ⟨i,Subtype.ext (hi.trans Sym2.eq_swap)⟩
  refine ⟨asym,isTree_iff_connected_and_card.mpr ⟨con,le_antisymm ?_
    con.card_vert_le_card_edgeSet_add_one⟩⟩
  have size := Nat.card_le_card_of_surjective F sur
  change Nat.card G.edgeSet + 1 ≤ Nat.card (Vert ℓ c b)
  rw [Nat.card_eq_fintype_card (α := Vert ℓ c b),order]
  simp only [Nat.card_eq_fintype_card (α := Fin ℓ ⊕ Fin c ⊕ Fin b),
    Fintype.card_sum,Fintype.card_fin] at size
  omega

/-- Relabel the family by Fin k, preserving the two official definitions. -/
theorem familyFin (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c) (π : Fin b → Fin ℓ)
    (bound : ℓ ≤ 2*c+1 ∨ ℓ ≤ 2*c+3 ∧ ∀ j, (π j).val ≠ 0)
    {k : ℕ} (eq : k = ℓ + 1 + c + b)
    (σ : Fin k ≃ Vert ℓ c b) (T : Digraph (Fin k))
    (lab : ∀ i j, T.Adj i j ↔ (tree ℓ c b π).Adj (σ i) (σ j)) :
    IsOrientedTree T ∧ ∀ (V : Type) [Fintype V] (D : Digraph V),
      ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber → ContainsSubdigraph D T := by
  have t := oriented (c := c) π
  have iso : fromRel T.Adj ≃g fromRel (tree ℓ c b π).Adj :=
    { toEquiv := σ
      map_rel_iff' := by
        intro i j
        simp only [fromRel_adj,lab,ne_eq,σ.injective.eq_iff] }
  refine ⟨⟨fun i j h g => t.1 _ _ ((lab _ _).mp h) ((lab _ _).mp g),
    iso.isTree_iff.mpr t.2⟩,?_⟩
  intro V _ D high
  obtain ⟨f,fi,fa⟩ := famTree_closed hℓ hc π bound V D (by rw [order,←eq]; exact high)
  exact ⟨f ∘ σ,fi.comp σ.injective,fun i j h => fa _ _ ((lab i j).mp h)⟩
end CLBurrFam
end

section
open BurrFamilyTools
namespace CLBurrFam
open Finset SimpleGraph CLBurrThree
open scoped Classical
variable {V X : Type} {A : V → V → Prop} {B L : Finset V} {q : ℕ}

/-- A copy on a prescribed support. -/
def Within (A : V → V → Prop) (L : Finset V) (R : X → X → Prop) :=
  ∃ f : X → V, Function.Injective f ∧ (∀ i, f i ∈ L) ∧ ∀ i j, R i j → A (f i) (f j)

def addSources (R : X → X → Prop) (p : Fin q → X) : X ⊕ Fin q → X ⊕ Fin q → Prop
  | .inl i, .inl j => R i j
  | .inr i, .inl j => p i = j
  | _, _ => False

/-- Claude's complementary-class principle for any core and any list of parents.
The core itself can be any finite relation. -/
theorem restoreInputs [Fintype X] (o : ∀ x y, A x y → ¬ A y x)
    {R : X → X → Prop} (p : Fin q → X) (sub : L ⊆ B)
    (deg : ∀ x ∈ L, Fintype.card X + q - 1 ≤ (B.filter (fun y => A y x)).card)
    (fit : Within A L R) : Within A B (addSources R p) := by
  obtain ⟨f,fi,fm,fa⟩ := fit
  have ok (j : Fin q) :
      q ≤ ((B.filter (fun y => A y (f (p j)))) \ univ.image f).card := by
    have size := card_image_le (s := univ) (f := f)
    rw [card_univ] at size
    have one : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨p j⟩
    apply room (m := Fintype.card X - 1) (mem_image_of_mem f (mem_univ (p j))) _ (by omega)
    · have := deg _ (fm (p j))
      omega
    intro h
    have a := (mem_filter.mp h).2
    exact o _ _ a a
  obtain ⟨g,gi,gm⟩ := pick (fun j : Fin q => B.filter (fun y => A y (f (p j))))
    (univ.image f) (by rw [Fintype.card_fin]; exact ok)
  refine ⟨Sum.elim f g,Function.Injective.sumElim fi gi ?_,?_,?_⟩
  · exact fun i j h => (gm j).2 (mem_image.mpr ⟨i,mem_univ _,h⟩)
  · rintro (i|j)
    · exact sub (fm i)
    · exact (mem_filter.mp (gm j).1).1
  rintro (i|i) (j|j) h
  · exact fa i j h
  · exact False.elim h
  · change p i = j at h
    subst j
    exact (mem_filter.mp (gm i).1).2
  · exact False.elim h

/-- General cost of the complement, with the chromatic cost of the core as input. -/
theorem complement [Fintype X] (o : ∀ x y, A x y → ¬ A y x)
    {R : X → X → Prop} (p : Fin q → X) {n : ℕ} (sub : L ⊆ B)
    (deg : ∀ x ∈ L, Fintype.card X + q - 1 ≤ (B.filter (fun y => A y x)).card)
    (core : ¬ Col A L n → Within A L R)
    (no : ¬ Within A B (addSources R p)) : Col A L n := by
  by_contra h
  exact no (restoreInputs o p sub deg (core h))

theorem twoPerInput [Fintype X] (o : ∀ x y, A x y → ¬ A y x)
    {R : X → X → Prop} (p : Fin q → X) (size : 2 ≤ Fintype.card X)
    (deg : ∀ x ∈ B, 2*(Fintype.card X + q)-3 ≤
      (B.filter (A x)).card + (B.filter (fun y => A y x)).card)
    (big : ¬ Col A B (2*(Fintype.card X + q)-3))
    (core : ∀ L ⊆ B, ¬ Col A L (2 * Fintype.card X - 3) → Within A L R)
    (small : Col A (B.filter (fun x => Fintype.card X + q - 1 ≤ (B.filter (A x)).card)) (2*q)) :
    Within A B (addSources R p) := by
  by_contra no
  let L := B.filter (fun x => ¬ Fintype.card X + q - 1 ≤ (B.filter (A x)).card)
  have sub : L ⊆ B := filter_subset _ _
  have inn : ∀ x ∈ L, Fintype.card X + q - 1 ≤ (B.filter (fun y => A y x)).card := by
    intro x hx
    obtain ⟨m,h⟩ := mem_filter.mp hx
    have := deg x m
    omega
  have low := complement o p sub inn (core L sub) no
  exact big (monoCol (glue (p := fun x => Fintype.card X + q - 1 ≤ (B.filter (A x)).card)
    small low) (by omega))
end CLBurrFam
end

section
open BurrFamilyTools
namespace CLBurrFam
open Finset SimpleGraph CLBurrThree
open scoped Classical
variable {V : Type} {A : V → V → Prop} {B H : Finset V} {ℓ r c b : ℕ}

abbrev Nodes (ℓ r c b : ℕ) := (Fin ℓ ⊕ Fin r) ⊕ (Fin c ⊕ Fin b)

/-- Every centre receives an arc from the last spine vertex. The c sources
may have arbitrary parents among the r centres, including repeated parents. -/
def crown (π : Fin b → Fin ℓ) (τ : Fin c → Fin r) : Digraph (Nodes ℓ r c b) where
  Adj x y := match x, y with
    | .inl (.inl i), .inl (.inl j) => i.val + 1 = j.val
    | .inl (.inl i), .inl (.inr _) => i.val + 1 = ℓ
    | .inr (.inl j), .inl (.inr h) => τ j = h
    | .inl (.inl i), .inr (.inr j) => π j = i
    | _, _ => False

theorem crownFit (π : Fin b → Fin ℓ) (τ : Fin c → Fin r)
    {P : ℕ → V} {f : Fin r → V} {g : Fin b → V} {u : Fin c → V}
    (p : Path A B ℓ P) (fi : Function.Injective f) (gi : Function.Injective g)
    (ui : Function.Injective u)
    (mf : ∀ i, f i ∈ B.filter (A (P (ℓ-1))) ∧ f i ∉ (range ℓ).image P)
    (mg : ∀ i, g i ∈ B.filter (A (P (π i))) ∧ g i ∉ (range ℓ).image P)
    (mu : ∀ j, u j ∈ B.filter (fun y => A y (f (τ j))) ∧ u j ∉ (range ℓ).image P ∪ univ.image f)
    (fg : ∀ i j, f i ≠ g j) (ug : ∀ i j, u i ≠ g j) :
    Within A B (crown π τ).Adj := by
  refine ⟨Sum.elim (Sum.elim (fun i => P i) f) (Sum.elim u g),?_,?_,?_⟩
  · refine Function.Injective.sumElim (Function.Injective.sumElim ?_ fi ?_)
      (Function.Injective.sumElim ui gi ug) ?_
    · intro i j e
      exact Fin.ext (p.1 (mem_range.mpr i.2) (mem_range.mpr j.2) e)
    · exact fun i j e => (mf j).2 (e ▸ mem_img i.2)
    rintro (i|i) (j|j) e
    · exact (mu j).2 (mem_union_left _ (mem_image.mpr ⟨i.val,mem_range.mpr i.2,e⟩))
    · exact (mg j).2 (mem_image.mpr ⟨i.val,mem_range.mpr i.2,e⟩)
    · exact (mu j).2 (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,e⟩))
    · exact fg i j e
  · rintro ((i|i)|(j|j))
    · exact p.2.1 _ i.2
    · exact (mem_filter.mp (mf i).1).1
    · exact (mem_filter.mp (mu j).1).1
    · exact (mem_filter.mp (mg j).1).1
  rintro ((i|i)|(j|j)) ((k|k)|(m|m)) h <;> simp only [crown] at h <;> try contradiction
  · have st := p.2.2 i (by omega)
    rw [h] at st
    exact st
  · have z := (mem_filter.mp (mf k).1).2
    rw [show ℓ-1 = i.val by omega] at z
    exact z
  · subst i
    exact (mem_filter.mp (mg m).1).2
  · subst k
    exact (mem_filter.mp (mu j).1).2

theorem manyEnds (o : ∀ x y, A x y → ¬ A y x)
    (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (hc : 1 ≤ c) (cap : r ≤ 2*b+1)
    (π : Fin b → Fin ℓ) (τ : Fin c → Fin r)
    (deg : ∀ x ∈ B, 2*(ℓ+r+c+b)-3 ≤ (B.filter (A x)).card + (B.filter (fun y => A y x)).card)
    (no : ¬ Within A B (crown π τ).Adj)
    (hb : H = B.filter (fun x => ℓ+r+c+b-1 ≤ (B.filter (A x)).card)) :
    ¬ ∃ P, Path A H ℓ P := by
  have sub : H ⊆ B := by rw [hb]; exact filter_subset _ _
  have rich (x) (hx : x ∈ H) : ℓ+r+c+b-1 ≤ (B.filter (A x)).card := by
    rw [hb] at hx
    exact (mem_filter.mp hx).2
  apply closedEnds (s := r-1) hℓ sub (fun x hx => by have := rich x hx; omega)
  intro P p
  let Y := (range ℓ).image P
  let E := (B.filter (A (P (ℓ-1))) \ Y).filter
    (fun e => ℓ+r+c-1 ≤ (B.filter (fun y => A y e)).card)
  have small : E.card ≤ r-1 := by
    by_contra h
    obtain ⟨f,fi,mf⟩ := pick (fun _ : Fin r => E) ∅ (by simp; omega)
    have m (i) := mem_filter.mp (mf i).1
    have fm (i) := mem_sdiff.mp (m i).1
    let X := Y ∪ univ.image f
    have sz : X.card ≤ ℓ+r := by
      have w : (univ.image f).card ≤ r := by
        simpa using card_image_le (s := univ) (f := f)
      exact (card_union_le _ _).trans (Nat.add_le_add p.card.le w)
    obtain ⟨u,ui,mu⟩ := pick (fun j : Fin c => B.filter (fun y => A y (f (τ j)))) X (by
      intro j
      rw [Fintype.card_fin]
      have hi := (m (τ j)).2
      refine room (m := ℓ+r-1) (mem_union_right _ (mem_image_of_mem f (mem_univ (τ j))))
        ?_ (by omega) (by omega)
      exact fun z => o _ _ (mem_filter.mp z).2 (mem_filter.mp z).2)
    let Z := X ∪ univ.image u
    have sz' : Z.card ≤ ℓ+r+c := by
      have w : (univ.image u).card ≤ c := by
        simpa using card_image_le (s := univ) (f := u)
      exact (card_union_le _ _).trans (Nat.add_le_add sz w)
    obtain ⟨g,gi,mg⟩ := pick (fun j : Fin b => B.filter (A (P (π j)))) Z (by
      intro j
      rw [Fintype.card_fin]
      have hi := rich _ (p.2.1 _ (π j).2)
      refine room (m := ℓ+r+c-1) (x := P (π j)) ?_ ?_ (by omega) (by omega)
      · exact mem_union_left _ (mem_union_left _ (mem_img (π j).2))
      exact fun z => o _ _ (mem_filter.mp z).2 (mem_filter.mp z).2)
    exact no (crownFit π τ (P := P) ⟨p.1,fun i hi => sub (p.2.1 i hi),p.2.2⟩ fi gi ui fm
      (fun i => ⟨(mg i).1, fun z => (mg i).2 (mem_union_left _ (mem_union_left _ z))⟩) mu
      (fun i j e => (mg j).2 (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,e⟩))))
      (fun i j e => (mg j).2 (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,e⟩))))
  refine ⟨E,small,fun e em a n ne => ?_⟩
  have lo : ¬ ℓ+r+c-1 ≤ (B.filter (fun y => A y e)).card := fun hi =>
    ne (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨em,a⟩,by
      intro m
      obtain ⟨i,hi,eq⟩ := mem_image.mp m
      exact n i (mem_range.mp hi) eq⟩,hi⟩)
  have := deg e em
  rw [hb]
  exact ⟨mem_filter.mpr ⟨em,by omega⟩,by omega⟩
end CLBurrFam
end

section
open BurrFamilyTools
namespace CLBurrFam
open Finset SimpleGraph CLBurrThree
open scoped Classical
variable {V : Type} {A : V → V → Prop} {B L : Finset V} {ℓ r c b : ℕ}

theorem crownLow [Fintype V] (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (π : Fin b → Fin ℓ) (τ : Fin c → Fin r) (sub : L ⊆ B)
    (inn : ∀ x ∈ L, ℓ+r+c+b-1 ≤ (B.filter (fun y => A y x)).card)
    (no : ¬ Within A B (crown π τ).Adj) : Col A L (2*(ℓ+r+b)-3) := by
  by_contra high
  obtain ⟨P,p,sup⟩ := inside (n := ℓ) o (by omega) (by omega) high
  let idx : Fin r ⊕ Fin b → ℕ := Sum.elim (fun _ => ℓ-1) (fun j => (π j).val)
  obtain ⟨z,zi,mz⟩ := pick (fun j => L.filter (A (P (idx j)))) ((range ℓ).image P) (by
    intro j
    simp only [Fintype.card_sum,Fintype.card_fin]
    have lt : idx j < ℓ := by
      cases j with
      | inl i => exact Nat.sub_lt hℓ Nat.one_pos
      | inr i => exact (π i).2
    have := sup _ lt
    omega)
  let f (i : Fin r) := z (.inl i)
  let g (j : Fin b) := z (.inr j)
  let X := (range ℓ).image P ∪ univ.image z
  have size : X.card ≤ ℓ+(r+b) := by
    have y : (univ.image z).card ≤ r+b := by simpa using card_image_le (s := univ) (f := z)
    exact (card_union_le _ _).trans (Nat.add_le_add p.card.le y)
  obtain ⟨u,ui,mu⟩ := pick (fun j : Fin c => B.filter (fun y => A y (f (τ j)))) X (by
    intro j
    rw [Fintype.card_fin]
    have big := inn (f (τ j)) (mem_filter.mp (mz (.inl (τ j))).1).1
    refine room (m := ℓ+r+b-1) (x := f (τ j)) ?_ ?_ (by omega) (by omega)
    · exact mem_union_right _ (mem_image.mpr ⟨Sum.inl (τ j),mem_univ _,rfl⟩)
    exact fun h => o _ _ (mem_filter.mp h).2 (mem_filter.mp h).2)
  have mz' (i) := filter_subset_filter (A (P (idx i))) sub (mz i).1
  apply no
  refine crownFit π τ (P := P) (f := f) (g := g) ⟨p.1,fun i h => sub (p.2.1 i h),p.2.2⟩
    (fun _ _ e => Sum.inl.inj (zi e)) (fun _ _ e => Sum.inr.inj (zi e)) ui
    (fun i => ⟨mz' (.inl i),(mz (.inl i)).2⟩)
    (fun i => ⟨mz' (.inr i),(mz (.inr i)).2⟩) ?_ ?_ ?_
  · intro j
    refine ⟨(mu j).1,fun h => (mu j).2 ?_⟩
    rcases mem_union.mp h with m|m
    · exact mem_union_left _ m
    obtain ⟨i,_,eq⟩ := mem_image.mp m
    exact mem_union_right _ (mem_image.mpr ⟨.inl i,mem_univ _,eq⟩)
  · exact fun i j h => Sum.inl_ne_inr (zi h)
  exact fun i j h => (mu i).2 (mem_union_right _ (mem_image.mpr ⟨.inr j,mem_univ _,h.symm⟩))

theorem crownRel [Fintype V] (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ)
    (hr : 1 ≤ r) (hc : 1 ≤ c) (cap : r ≤ 2*b+1) (budget : ℓ ≤ 2*c+1)
    (π : Fin b → Fin ℓ) (τ : Fin c → Fin r)
    (S : Finset V) (high : ¬ Col A S (2*(ℓ+r+c+b)-3)) : Within A S (crown π τ).Adj := by
  obtain ⟨B,sub,_,bad,deg⟩ := crit o high
  suffices Within A B (crown π τ).Adj by
    obtain ⟨f,fi,m,a⟩ := this
    exact ⟨f,fi,fun i => sub (m i),a⟩
  by_contra no
  let h := fun x => ℓ+r+c+b-1 ≤ (B.filter (A x)).card
  have highCol : Col A (B.filter h) (ℓ-1) := by
    by_contra hi
    exact manyEnds o hℓ hr hc cap π τ deg no rfl (long o hℓ hi)
  let L := B.filter (fun x => ¬ h x)
  have inn : ∀ x ∈ L, ℓ+r+c+b-1 ≤ (B.filter (fun y => A y x)).card := by
    intro x hx
    obtain ⟨m,n⟩ := mem_filter.mp hx
    unfold h at n
    have := deg x m
    omega
  have lowCol := crownLow o hℓ hr π τ (filter_subset _ _) inn no
  exact bad (monoCol (glue (p := h) highCol lowCol) (by omega))

/-- Burr's bound for a directed spine with several terminal centres. -/
theorem crownTree (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (hc : 1 ≤ c)
    (cap : r ≤ 2*b+1) (budget : ℓ ≤ 2*c+1)
    (π : Fin b → Fin ℓ) (τ : Fin c → Fin r) (V : Type) [Fintype V] (D : Digraph V)
    (chi : ((2 * Fintype.card (Nodes ℓ r c b) - 2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.ContainsSubdigraph D (crown π τ) := by
  have size : Fintype.card (Nodes ℓ r c b) = ℓ+r+c+b := by simp [Nodes]; omega
  rw [size] at chi
  let n := Fintype.equivFin V
  obtain ⟨A, hA⟩ : ∃ A : V → V → Prop, ∀ x y, A x y ↔ D.Adj x y ∧ x ≠ y ∧ (D.Adj y x → n x < n y) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have o : ∀ x y, A x y → ¬ A y x := by
    intro x y h h'
    obtain ⟨a, -, u⟩ := (hA _ _).mp h
    obtain ⟨a', -, u'⟩ := (hA _ _).mp h'
    exact lt_asymm (u a') (u' a)
  have high : ¬ Col A univ (2 * (ℓ + r + c + b) - 3) := by
    rintro ⟨f, lt, pr⟩
    have one : ∀ x y, x ≠ y → D.Adj x y → f x ≠ f y := by
      intro x y ne a
      by_cases back : D.Adj y x
      · rcases lt_trichotomy (n x) (n y) with q | q | q
        · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun _ => q⟩)
        · exact (ne (n.injective q)).elim
        · exact (pr y (mem_univ _) x (mem_univ _) ((hA _ _).mpr ⟨back, ne.symm, fun _ => q⟩)).symm
      · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun h => (back h).elim⟩)
    have col : (fromRel D.Adj).Colorable (2 * (ℓ + r + c + b) - 3) :=
      ⟨Coloring.mk (fun x => ⟨f x, lt x (mem_univ _)⟩) (by
        intro x y a e
        obtain ⟨ne, a⟩ := (fromRel_adj _ _ _).mp a
        have e := congrArg Fin.val e
        rcases a with a | a
        · exact one x y ne a e
        · exact one y x ne.symm a e.symm)⟩
    have le := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
    have : 2 * (ℓ + r + c + b) - 2 ≤ 2 * (ℓ + r + c + b) - 3 := by exact_mod_cast le
    omega
  obtain ⟨f,fi,_,fa⟩ := crownRel o hℓ hr hc cap budget π τ univ high
  exact ⟨f,fi,fun i j h => ((hA _ _).mp (fa i j h)).1⟩
end CLBurrFam
end

section
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace CLBurrFam
open Finset SimpleGraph
open scoped Classical
variable {ℓ r c b : ℕ}

theorem crownOriented (hℓ : 1 ≤ ℓ) (π : Fin b → Fin ℓ) (τ : Fin c → Fin r) :
    IsOrientedTree (crown π τ) := by
  let G := fromRel (crown π τ).Adj
  let a : Fin ℓ → Nodes ℓ r c b := fun i => .inl (.inl i)
  let e : Fin r → Nodes ℓ r c b := fun i => .inl (.inr i)
  let u : Fin c → Nodes ℓ r c b := fun i => .inr (.inl i)
  let w : Fin b → Nodes ℓ r c b := fun i => .inr (.inr i)
  let d : Fin ℓ := ⟨ℓ-1,by omega⟩
  let I := Fin (ℓ-1)
  let lo (i : I) : Fin ℓ := ⟨i.val,by have := i.isLt; omega⟩
  let hi (i : I) : Fin ℓ := ⟨i.val+1,by have := i.isLt; omega⟩
  have asym : ∀ x y, (crown π τ).Adj x y → ¬(crown π τ).Adj y x := by
    rintro ((i|j)|(m|m)) ((k|n)|(t|t)) <;> simp [crown]; omega
  have adj : ∀ x y, (crown π τ).Adj x y → G.Adj x y :=
    fun x y h => (fromRel_adj _ _ _).mpr ⟨by rintro rfl; exact asym _ _ h h,.inl h⟩
  have last (i : Fin r) : G.Adj (a d) (e i) := adj _ _ (show ℓ-1+1=ℓ by omega)
  have toEnd (i : Fin ℓ) : G.Reachable (a i) (a d) := by
    have aux (n : ℕ) (j : Fin ℓ) (h : ℓ ≤ j.val+n) : G.Reachable (a j) (a d) := by
      induction n generalizing j with
      | zero => omega
      | succ n ih =>
        by_cases v : j.val + 1 < ℓ
        · exact (adj (a j) (a ⟨j.val+1,v⟩) rfl).reachable.trans (ih _ (by simp; omega))
        have same : j = d := Fin.ext (show j.val=ℓ-1 by omega)
        rw [same]
    exact aux ℓ i (by omega)
  have reach : ∀ x, G.Reachable x (a d) := by
    rintro ((i|j)|(m|m))
    · exact toEnd i
    · exact (last j).symm.reachable
    · exact (adj (u m) (e (τ m)) rfl).reachable.trans (last _).symm.reachable
    · exact (adj (a (π m)) (w m) rfl).symm.reachable.trans (toEnd _)
  have con : G.Connected := by
    let _ : Nonempty (Nodes ℓ r c b) := ⟨a d⟩
    constructor
    exact fun x y => (reach x).trans (reach y).symm
  let F : (I ⊕ Fin r ⊕ Fin c ⊕ Fin b) → G.edgeSet := Sum.elim
    (fun i => ⟨s(a (lo i),a (hi i)),adj _ _ rfl⟩) (Sum.elim
      (fun i => ⟨s(a d,e i),last i⟩) (Sum.elim
        (fun j => ⟨s(u j,e (τ j)),adj _ _ rfl⟩)
        (fun j => ⟨s(a (π j),w j),adj _ _ rfl⟩)))
  have cov : ∀ x y, (crown π τ).Adj x y → ∃ i, (F i).val = s(x,y) := by
    rintro ((i|j)|(m|m)) ((k|n)|(t|t)) h <;> simp [crown] at h
    · let z : I := ⟨i.val,by omega⟩
      have he : hi z = k := Fin.ext h
      refine ⟨.inl z,?_⟩
      change s(a (lo z),a (hi z)) = s(a i,a k)
      rw [he]
    · have he : i = d := Fin.ext (show i.val = ℓ-1 by omega)
      subst i
      exact ⟨.inr (.inl n),rfl⟩
    · subst i
      exact ⟨.inr (.inr (.inr t)),rfl⟩
    · subst n
      exact ⟨.inr (.inr (.inl m)),rfl⟩
  have sur : Function.Surjective F := by
    rintro ⟨p,hp⟩
    induction p using Sym2.ind with
    | _ x y =>
      rcases ((fromRel_adj _ _ _).mp ((mem_edgeSet G).mp hp)).2 with h|h
      · obtain ⟨i,hi'⟩ := cov x y h
        exact ⟨i,Subtype.ext hi'⟩
      obtain ⟨i,hi'⟩ := cov y x h
      exact ⟨i,Subtype.ext (hi'.trans Sym2.eq_swap)⟩
  refine ⟨asym,isTree_iff_connected_and_card.mpr ⟨con,le_antisymm ?_
    con.card_vert_le_card_edgeSet_add_one⟩⟩
  have size := Nat.card_le_card_of_surjective F sur
  change Nat.card G.edgeSet + 1 ≤ Nat.card (Nodes ℓ r c b)
  rw [Nat.card_eq_fintype_card (α := Nodes ℓ r c b)]
  rw [Nat.card_eq_fintype_card (α := I ⊕ Fin r ⊕ Fin c ⊕ Fin b)] at size
  simp only [I, Nodes,Fintype.card_sum,Fintype.card_fin] at size ⊢
  omega

theorem crownFin (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (hc : 1 ≤ c)
    (cap : r ≤ 2*b+1) (budget : ℓ ≤ 2*c+1) (π : Fin b → Fin ℓ) (τ : Fin c → Fin r)
    {k : ℕ} (eq : k = ℓ+r+c+b)
    (σ : Fin k ≃ Nodes ℓ r c b) (T : Digraph (Fin k))
    (lab : ∀ i j, T.Adj i j ↔ (crown π τ).Adj (σ i) (σ j)) :
    IsOrientedTree T ∧ ∀ (V : Type) [Fintype V] (D : Digraph V),
      ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber → ContainsSubdigraph D T := by
  have t := crownOriented hℓ π τ
  have iso : fromRel T.Adj ≃g fromRel (crown π τ).Adj :=
    { toEquiv := σ
      map_rel_iff' := by
        intro i j
        simp only [fromRel_adj,lab,ne_eq,σ.injective.eq_iff] }
  refine ⟨⟨fun i j h g => t.1 _ _ ((lab _ _).mp h) ((lab _ _).mp g),
    iso.isTree_iff.mpr t.2⟩,?_⟩
  intro V _ D high
  have size : Fintype.card (Nodes ℓ r c b) = k := by simp [Nodes,eq]; omega
  obtain ⟨f,fi,fa⟩ := crownTree hℓ hr hc cap budget π τ V D (by rw [size]; exact high)
  exact ⟨f ∘ σ,fi.comp σ.injective,fun i j h => fa _ _ ((lab i j).mp h)⟩
end CLBurrFam
end
