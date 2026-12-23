import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# A family of directed spines at Burr's chromatic threshold

Claude proved the original family result and formalized the maximum-path
argument. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex supplied
the degree and path tools credited below, the closed-set extension
and the family with multiple centres. The complementary-class principle
is due to Claude and was formalized here by Rafael with Codex.

Unrestricted single centre: SupFinal.famFinAll (Claude's Supervisor 3).
Intermediate inputs: CLBurrMid.midFin (Claude, R22) and midFinCore
(second critical subgraph, Rafael Jerônimo de Lima e Silva with Codex).
Interchangeable roots: BurrViews.uniformEscape and BurrViews.markedEscape.
Earlier results: CLBurrFam.familyFin and CLBurrFam.crownFin.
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

section
open BurrFamilyTools
/-!
# Directed spines with a single terminal centre, without length restrictions
Single-centre theorem and two-sided principle by Claude's independent
reviewer (Supervisor 3), audited by Claude. Includes the rank and
path-shifting tools credited in the source. Integrated by Rafael Jerônimo
de Lima e Silva with Codex.
-/

section
/-! Supervisor 3: R20 without the hypothesis `c = 1 ∨ ℓ ≤ 2b+2`.
The partition is by in-degree: `R = {d⁻ ≤ k-2}` (hence `d⁺ ≥ k-1`), and the complement has `d⁻ ≥ k-1`.
The shifting argument is that of B2079 (FU04, Rafael with Codex), as described in the shared base. -/
namespace SupFam
open Finset SimpleGraph CLBurrThree CLBurrFam
open scoped Classical
variable {V : Type} {A : V → V → Prop} {B R : Finset V} {ℓ : ℕ}

/-- One shift of a path of `ℓ` vertices inside `R`. -/
def Step (A : V → V → Prop) (R : Finset V) (ℓ : ℕ) (P Q : ℕ → V) : Prop :=
  Path A R ℓ Q ∧ (∀ i, i + 1 < ℓ → Q i = P (i + 1)) ∧ A (P (ℓ - 1)) (Q (ℓ - 1))

noncomputable def Ends (A : V → V → Prop) (R : Finset V) (ℓ : ℕ) (P : ℕ → V) : Finset V :=
  R.filter (fun v => ∃ Q, Relation.TransGen (Step A R ℓ) P Q ∧ Q (ℓ - 1) = v)

theorem step_exists (hℓ : 1 ≤ ℓ) {P : ℕ → V} (p : Path A R ℓ P) {e : V} (eR : e ∈ R)
    (pe : ∀ i < ℓ, P i ≠ e) (a : A (P (ℓ - 1)) e) :
    Step A R ℓ P (fun i => if i + 1 < ℓ then P (i + 1) else e) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun i hi => if_pos hi, ?_⟩
  · intro i hi j hj eq'
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    dsimp only at eq'
    split_ifs at eq' with x y y
    · have := p.1 (by simpa using x) (by simpa using y) eq'
      omega
    · exact (pe _ x eq').elim
    · exact (pe _ y eq'.symm).elim
    · omega
  · intro i hi
    dsimp only
    split_ifs with x
    · exact p.2.1 _ x
    · exact eR
  · intro i hi
    dsimp only
    rw [if_pos hi]
    split_ifs with x
    · exact p.2.2 _ x
    · rw [show i + 1 = ℓ - 1 by omega]
      exact a
  · dsimp only
    rw [if_neg (by omega)]
    exact a

/-- If `R ⊆ B`, `d⁻ < d⁺` on `R`, `d⁺ ≥ ℓ` on `R`, then some path of `ℓ` vertices in `R` leaves `R`. -/
theorem exit (irr : ∀ x, ¬ A x x) (hℓ : 1 ≤ ℓ) (RB : R ⊆ B)
    (gap : ∀ x ∈ R, (B.filter (fun y => A y x)).card < (B.filter (A x)).card)
    (big : ∀ x ∈ R, ℓ ≤ (B.filter (A x)).card) (ex : ∃ P, Path A R ℓ P) :
    ∃ P e, Path A R ℓ P ∧ e ∈ B ∧ e ∉ R ∧ A (P (ℓ - 1)) e := by
  by_contra stay
  push Not at stay
  have succ : ∀ P, Path A R ℓ P → ∃ Q, Step A R ℓ P Q := by
    intro P p
    have h := le_card_sdiff ((range ℓ).image P) (B.filter (A (P (ℓ - 1))))
    have sub : ((range ℓ).image P).erase (P (ℓ - 1)) = (range ℓ).image P \ {P (ℓ - 1)} := by
      rw [sdiff_singleton_eq_erase]
    obtain ⟨e, he⟩ : (B.filter (A (P (ℓ - 1))) \ (range ℓ).image P).Nonempty := by
      refine card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one
        (room (x := P (ℓ - 1)) (m := ℓ - 1) (mem_img (by omega)) ?_ (by rw [p.card]; omega) ?_))
      · exact fun h => irr _ (mem_filter.mp h).2
      · have := big _ (p.2.1 (ℓ - 1) (by omega))
        omega
    obtain ⟨h1, h2⟩ := mem_sdiff.mp he
    obtain ⟨eB, a⟩ := mem_filter.mp h1
    have eR : e ∈ R := by
      by_contra out
      exact stay P e p eB out a
    exact ⟨_, step_exists hℓ p eR (fun i hi q => h2 (q ▸ mem_img hi)) a⟩
  obtain ⟨P0, p0⟩ := ex
  have key : ∃ P, Path A R ℓ P ∧ ∀ Q, Path A R ℓ Q → (Ends A R ℓ P).card ≤ (Ends A R ℓ Q).card := by
    have hne : ∃ n, ∃ P, Path A R ℓ P ∧ (Ends A R ℓ P).card = n := ⟨_, P0, p0, rfl⟩
    obtain ⟨P, p, e⟩ := Nat.find_spec hne
    refine ⟨P, p, fun Q q => ?_⟩
    rw [e]
    exact Nat.find_min' hne ⟨Q, q, rfl⟩
  obtain ⟨P, p, mini⟩ := key
  have endMem : ∀ S Q, Relation.TransGen (Step A R ℓ) S Q → Path A R ℓ Q := by
    intro S Q h
    cases h with
    | single h => exact h.1
    | tail _ h => exact h.1
  -- after `n` shifts the last `n` entries are ends
  have after : ∀ n ≤ ℓ, ∃ Q, Relation.ReflTransGen (Step A R ℓ) P Q ∧ Path A R ℓ Q ∧
      ∀ i < ℓ, ℓ ≤ i + n → Q i ∈ Ends A R ℓ P := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨P, .refl, p, fun i hi h => by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨Q, r, q, h⟩ := ih (by omega)
      obtain ⟨S, s⟩ := succ Q q
      refine ⟨S, r.tail s, s.1, fun i hi h' => ?_⟩
      by_cases x : i + 1 < ℓ
      · rw [s.2.1 i x]
        exact h _ x (by omega)
      · have : i = ℓ - 1 := by omega
        subst this
        exact mem_filter.mpr ⟨s.1.2.1 _ hi, S, Relation.TransGen.tail' r s, rfl⟩
  obtain ⟨S, r, s, all⟩ := after ℓ le_rfl
  have sub : Ends A R ℓ S ⊆ Ends A R ℓ P := by
    intro v hv
    obtain ⟨vR, Q, h, e⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨vR, Q, Relation.TransGen.trans_right r h, e⟩
  have eqE : Ends A R ℓ S = Ends A R ℓ P := eq_of_subset_of_card_le sub (mini S s)
  set W := Ends A R ℓ S with hW
  have inside : ∀ Q, Relation.TransGen (Step A R ℓ) S Q → ∀ i < ℓ, Q i ∈ W := by
    intro Q h
    have lastIn : ∀ Q, Relation.TransGen (Step A R ℓ) S Q → Q (ℓ - 1) ∈ W := fun Q h =>
      mem_filter.mpr ⟨(endMem S Q h).2.1 _ (by omega), Q, h, rfl⟩
    induction h with
    | single h =>
      intro i hi
      by_cases x : i + 1 < ℓ
      · rw [h.2.1 i x, eqE]
        exact all _ x (by omega)
      · rw [show i = ℓ - 1 by omega]
        exact lastIn _ (.single h)
    | tail h1 h2 ih =>
      intro i hi
      by_cases x : i + 1 < ℓ
      · rw [h2.2.1 i x]
        exact ih _ x
      · rw [show i = ℓ - 1 by omega]
        exact lastIn _ (h1.tail h2)
  have WR : W ⊆ R := filter_subset _ _
  have closed : ∀ v ∈ W, B.filter (A v) ⊆ W := by
    intro v hv z hz
    obtain ⟨zB, a⟩ := mem_filter.mp hz
    obtain ⟨vR, Q, h, e⟩ := mem_filter.mp hv
    have q := endMem S Q h
    subst e
    by_cases on : ∃ i < ℓ, Q i = z
    · obtain ⟨i, hi, rfl⟩ := on
      exact inside Q h i hi
    · push Not at on
      have zR : z ∈ R := by
        by_contra out
        exact stay Q z q zB out a
      have st := step_exists hℓ q zR on a
      exact mem_filter.mpr ⟨zR, _, h.tail st, if_neg (by omega)⟩
  have ne : W.Nonempty := by
    rw [eqE]
    exact ⟨_, all (ℓ - 1) (by omega) (by omega)⟩
  have lt := sum_lt_sum_of_nonempty ne (fun v hv => show
      (W.filter (fun y => A y v)).card < (W.filter (A v)).card by
    have h1 := card_le_card (filter_subset_filter (fun y => A y v) (WR.trans RB))
    have h2 : B.filter (A v) ⊆ W.filter (A v) := fun z hz =>
      mem_filter.mpr ⟨closed v hv hz, (mem_filter.mp hz).2⟩
    have h3 := card_le_card h2
    have := gap v (WR hv)
    omega)
  rw [dbl A W] at lt
  exact lt_irrefl _ lt

/-- Relational form, no relation between `ℓ` and `b`. -/
theorem famRel [Fintype V] {c b : ℕ} (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c)
    (π : Fin b → Fin ℓ) (h2 : ℓ ≤ 2 * c + 1 ∨ ℓ ≤ 2 * c + 3 ∧ ∀ j, (π j).val ≠ 0)
    (S : Finset V) (high : ¬ Col A S (2 * (ℓ + 1 + c + b) - 3)) :
    ∃ P e r g, Emb A ℓ c b π P e r g := by
  obtain ⟨B, -, -, bad, deg⟩ := crit o high
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  by_contra no
  set L := B.filter (fun x => ℓ + c + b ≤ (B.filter (fun y => A y x)).card) with hL
  have hR : Col A (B.filter (fun x => ¬ ℓ + c + b ≤ (B.filter (fun y => A y x)).card)) (ℓ - 1) := by
    by_contra h
    set R := B.filter (fun x => ¬ ℓ + c + b ≤ (B.filter (fun y => A y x)).card) with hRd
    have rich : ∀ x ∈ R, ℓ + c + b ≤ (B.filter (A x)).card := by
      intro x hx
      obtain ⟨xB, l⟩ := mem_filter.mp hx
      have := deg x xB
      omega
    obtain ⟨P, e, p, eB, eR, a⟩ := exit (B := B) irr hℓ (filter_subset _ _) (fun x hx => by
      have := rich x hx
      have := (mem_filter.mp hx).2
      omega) (fun x hx => by have := rich x hx; omega) (long o hℓ h)
    have pe : ∀ i < ℓ, P i ≠ e := fun i hi q => eR (q ▸ p.2.1 i hi)
    have f := few (H := B.filter (fun x => ℓ + c + b ≤ (B.filter (A x)).card)) o π no rfl
      ⟨p.1, fun i hi => mem_filter.mpr ⟨(mem_filter.mp (p.2.1 i hi)).1, rich _ (p.2.1 i hi)⟩, p.2.2⟩
      pe a
    have g := le_card_sdiff ((range ℓ).image P) (B.filter (fun y => A y e))
    rw [p.card] at g
    exact eR (mem_filter.mpr ⟨eB, by omega⟩)
  have inn : ∀ x ∈ L, ℓ + c + b ≤ (B.filter (fun y => A y x)).card := fun x hx =>
    (mem_filter.mp hx).2
  have join : ∀ n, Col A L n → Col A B (n + (ℓ - 1)) := fun n h =>
    glue (p := fun x => ℓ + c + b ≤ (B.filter (fun y => A y x)).card) h hR
  clear_value L
  by_cases big : ℓ ≤ 2 * c + 1
  · have t := join _ (lowA o hℓ π inn no)
    exact bad (monoCol t (by omega))
  · obtain ⟨h3, bare⟩ := h2.resolve_left big
    have t := join _ (lowB o π inn no (by omega) bare)
    exact bad (monoCol t (by omega))
end SupFam
end

section
/-! Supervisor 3: R20 for all `ℓ ≥ 1`, `c ≥ 1`, `b ≥ 0`.
The rank function is that of B490-B491 (Rafael with Codex), with the bound on ranks separated from the
supply parameter. The new point is `key`: a vertex of large in-degree never has rank above `ℓ`. -/
namespace SupAll
open Finset SimpleGraph CLBurrThree CLBurrFam CLBurrPath
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {K N ℓ c b : ℕ} {f : V → ℕ}

def Top (A : V → V → Prop) (K N : ℕ) (f : V → ℕ) :=
  Feasible A K f ∧ ∀ g : V → ℕ, (∀ x, g x ≤ N) → Feasible A K g → (∑ x, g x) ≤ ∑ x, f x

theorem chooseTop (A : V → V → Prop) (K N : ℕ) : ∃ f, (∀ x, f x ≤ N) ∧ Top A K N f := by
  let S := univ.filter fun g : V → Fin (N+1) => Feasible A K (fun x => (g x).val)
  have start : (fun _ => (0 : Fin (N+1))) ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp [Feasible]
  obtain ⟨g,hg,top⟩ := S.exists_max_image (fun u => ∑ x, (u x).val) ⟨_,start⟩
  refine ⟨fun x => (g x).val,fun x => Nat.le_of_lt_succ (g x).2,(mem_filter.mp hg).2,?_⟩
  intro f bound ok
  exact top (fun x => ⟨f x,Nat.lt_succ_of_le (bound x)⟩) (mem_filter.mpr ⟨mem_univ _,ok⟩)

theorem separate (ori : ∀ x y, A x y → ¬ A y x)
    (peak : Top A K N f) (low : ∀ x, f x < N) {a b : V}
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
  have up : Feasible A K g := by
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

theorem zeroCut' (ori : ∀ x y, A x y → ¬ A y x)
    (peak : Top A K N f) (low : ∀ x, f x < N) (x : V) (zero : f x=0) :
    ∃ q, (∀ y, A y x → f y ≤ q) ∧ (supply A f q x).card + q + 1 < K := by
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
  have up : Feasible A K g := by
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

/-- The colouring part of B491: ranks are bounded by `2K-3`, whatever the reason. -/
theorem paint (ori : ∀ x y, A x y → ¬ A y x) (hK : 2 ≤ K) (hN : N ≤ 2*K-2)
    (peak : Top A K N f) (low : ∀ x, f x < N) :
    ∃ color : V → Fin (2*K-3), ∀ x y, (fromRel A).Adj x y → color x ≠ color y := by
  let p := 2*K-3
  let G := fromRel A
  let B := univ.filter fun x => f x=0
  let label (x : V) : Fin p := ⟨f x-1,by have := low x;unfold p;omega⟩
  let forbid (x : V) := (univ.filter fun y => 0 < f y ∧ G.Adj x y).image label
  let L (x : V) := univ \ forbid x
  have count (U : Finset V) (sub : U ⊆ B) (x) (hx : x∈U) :
      2*(U.filter (A x)).card < (L x).card := by
    obtain ⟨q,top,small⟩ := zeroCut' ori peak low x (mem_filter.mp (sub hx)).2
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
      simpa only [L,card_univ,Fintype.card_fin] using
        card_sdiff_add_card_eq_card (subset_univ (forbid x))
    unfold p at total
    omega
  have sparse (U : Finset V) (sub : U ⊆ B) (ne : U.Nonempty) :
      ∃ x∈U, (U.filter (G.Adj x)).card < (L x).card := by
    by_contra! none
    have strict := sum_lt_sum_of_nonempty ne (fun x hx => (count U sub x hx).trans_le (none x hx))
    rw [← Finset.mul_sum] at strict
    exact strict.ne (sum_degrees A ori U).symm
  obtain ⟨paint,mem,diff⟩ := listColor G (show 0 < p by unfold p;omega) L B sparse
  let color x := if x∈B then paint x else label x
  have positive (x) (hx : x∉B) : 0 < f x :=
    Nat.pos_of_ne_zero fun e => hx (mem_filter.mpr ⟨mem_univ _,e⟩)
  have cross (x y) (hx : x∈B) (hy : y∉B) (adj : G.Adj x y) : paint x ≠ label y := by
    intro eq
    exact (mem_sdiff.mp (mem x hx)).2 (mem_image.mpr
      ⟨y,mem_filter.mpr ⟨mem_univ _,positive y hy,adj⟩,eq.symm⟩)
  refine ⟨color, fun x y adj => ?_⟩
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
  · exact separate ori peak low e xp (by omega)
  exact separate ori peak low e yp (by omega)

/-- A chain of ranks `s 0 < ... < s ℓ = n` inside a trace, consecutive ones joined by arcs. -/
structure Chain (A : V → V → Prop) (p : ℕ → V) (n ℓ : ℕ) (s : ℕ → ℕ) : Prop where
  mono : ∀ i j, i < j → j ≤ ℓ → s i < s j
  top : s ℓ = n
  arc : ∀ i, i < ℓ → A (p (s i)) (p (s (i + 1)))

omit [Fintype V] in
/-- In a lexicographically least chain, a vertex of rank `i+1 ≤ ℓ` sees few later members. -/
theorem least (_irr : ∀ x, ¬ A x x) {p : ℕ → V} {n : ℕ} (hn : ℓ ≤ n)
    (step : ∀ i, i < n → A (p i) (p (i + 1))) :
    ∃ s, Chain A p n ℓ s ∧ ∀ t < ℓ, s t < ℓ →
      ((Ioc t ℓ).filter (fun j => A (p (s t)) (p (s j)))).card ≤ ℓ - s t := by
  have ex : ∃ w, ∃ s, Chain A p n ℓ s ∧ ∑ i ∈ range (ℓ + 1), 2 ^ s i = w := by
    refine ⟨_, fun i => i + (n - ℓ), ⟨fun i j h _ => by omega, by omega,
      fun i hi => ?_⟩, rfl⟩
    rw [show i + 1 + (n - ℓ) = i + (n - ℓ) + 1 by omega]
    exact step _ (by omega)
  obtain ⟨s, h, e⟩ := Nat.find_spec ex
  refine ⟨s, h, fun t ht small => ?_⟩
  by_contra many
  have sn : ∀ i ≤ ℓ, i ≤ s i := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have := h.mono i (i + 1) (by omega) hi
      omega
  obtain ⟨j, hj, a, j1, j2⟩ : ∃ j ≤ ℓ, A (p (s t)) (p (s j)) ∧ t + 2 ≤ j ∧ j ≤ s t + 1 := by
    by_contra! none
    have sub : (Ioc t ℓ).filter (fun j => A (p (s t)) (p (s j))) ⊆ insert (t + 1) (Ioc (s t + 1) ℓ) := by
      intro j hj
      obtain ⟨m, a⟩ := mem_filter.mp hj
      have m := mem_Ioc.mp m
      by_cases q : j = t + 1
      · exact mem_insert.mpr (.inl q)
      · exact mem_insert_of_mem (mem_Ioc.mpr ⟨none j m.2 a (by omega), m.2⟩)
    have h1 := (card_le_card sub).trans (card_insert_le _ _)
    rw [Nat.card_Ioc] at h1
    omega
  set i := s t with hi
  have ij : i < s j := h.mono t j (by omega) hj
  let u : ℕ → ℕ := fun m => if m < j then m + (i + 1 - j) else s m
  have cu : Chain A p n ℓ u := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y xy hy
      simp only [u]
      split_ifs with h1 h2 h2
      · omega
      · have : s j ≤ s y := by
          rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt h2) with q | q
          · rw [q]
          · exact (h.mono _ _ q hy).le
        omega
      · omega
      · exact h.mono _ _ xy hy
    · simp only [u]
      rw [if_neg (by omega)]
      exact h.top
    · intro x hx
      simp only [u]
      have top : s j ≤ n := by
        rw [← h.top]
        rcases Nat.eq_or_lt_of_le hj with q | q
        · rw [q]
        · exact (h.mono _ _ q le_rfl).le
      split_ifs with h1 h2 h2
      · rw [show x + 1 + (i + 1 - j) = x + (i + 1 - j) + 1 by omega]
        exact step _ (by omega)
      · rw [show x + (i + 1 - j) = i by omega, show x + 1 = j by omega]
        exact a
      · omega
      · exact h.arc x hx
  have lt : ∑ m ∈ range (ℓ + 1), 2 ^ u m < ∑ m ∈ range (ℓ + 1), 2 ^ s m := by
    have split : ∀ v : ℕ → ℕ, ∑ m ∈ range (ℓ + 1), v m = ∑ m ∈ range j, v m + ∑ m ∈ Ico j (ℓ + 1), v m :=
      fun v => by
        rw [← sum_union (disjoint_left.mpr fun x h1 h2 => by
          have := mem_range.mp h1
          have := (mem_Ico.mp h2).1
          omega)]
        refine sum_congr ?_ fun _ _ => rfl
        ext x
        simp only [mem_range, mem_union, mem_Ico]
        omega
    rw [split, split (fun m => 2 ^ s m)]
    have e1 : ∑ m ∈ Ico j (ℓ + 1), 2 ^ u m = ∑ m ∈ Ico j (ℓ + 1), 2 ^ s m := by
      refine sum_congr rfl (fun m hm => ?_)
      have := (mem_Ico.mp hm).1
      simp only [u]
      rw [if_neg (by omega)]
    have e2 : ∑ m ∈ range j, 2 ^ u m < 2 ^ (i + 1) := by
      have : ∀ r d, ∑ m ∈ range r, 2 ^ (m + d) < 2 ^ (r + d) := by
        intro r d
        induction r with
        | zero => simp
        | succ r ih =>
          rw [sum_range_succ, show r + 1 + d = r + d + 1 by omega, pow_succ]
          omega
      have h1 := this j (i + 1 - j)
      rw [show j + (i + 1 - j) = i + 1 by omega] at h1
      refine lt_of_eq_of_lt (sum_congr rfl fun m hm => ?_) h1
      simp only [u]
      rw [if_pos (mem_range.mp hm)]
    have e3 : 2 ^ (i + 1) ≤ ∑ m ∈ range j, 2 ^ s m := by
      have h1 := h.mono t (t + 1) (by omega) (by omega)
      have h2 : 2 ^ (i + 1) ≤ 2 ^ s (t + 1) := Nat.pow_le_pow_right (by omega) h1
      exact h2.trans (single_le_sum (f := fun m => 2 ^ s m) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (by omega)))
    omega
  exact absurd (Nat.find_min' ex ⟨u, cu, rfl⟩) (by rw [← e]; omega)

/-- **Key.** In a feasible ranking with `K = ℓ+1+b`, a vertex of in-degree at least `ℓ+c+b` and rank
above `ℓ` gives the tree, provided low in-degree vertices of positive rank have out-degree `≥ ℓ+b`. -/
theorem key (o : ∀ x y, A x y → ¬ A y x) (π : Fin b → Fin ℓ)
    (ok : Feasible A (ℓ + 1 + b) f)
    (rich : ∀ x, 0 < f x → ¬ ℓ + c + b ≤ (univ.filter (fun y => A y x)).card →
      ℓ + b ≤ (univ.filter (A x)).card)
    (no : ¬ ∃ P e r g, Emb A ℓ c b π P e r g) :
    ∀ x, ℓ + c + b ≤ (univ.filter (fun y => A y x)).card → f x ≤ ℓ := by
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  by_contra! bad
  have ex : ∃ m, ∃ x, ℓ + c + b ≤ (univ.filter (fun y => A y x)).card ∧ ℓ < f x ∧ f x = m := by
    obtain ⟨x, h1, h2⟩ := bad
    exact ⟨_, x, h1, h2, rfl⟩
  obtain ⟨x, hx, big, e⟩ := Nat.find_spec ex
  have mini : ∀ y, ℓ + c + b ≤ (univ.filter (fun z => A z y)).card → ℓ < f y → f x ≤ f y :=
    fun y h1 h2 => by rw [e]; exact Nat.find_min' ex ⟨y, h1, h2, rfl⟩
  obtain ⟨p, last, rank, step⟩ := traceRanks ok (f x - 1) x (by omega)
  set n := f x - 1 with hn
  obtain ⟨s, h, few⟩ := least (A := A) irr (show ℓ ≤ n by omega) step
  have le : ∀ i ≤ ℓ, s i ≤ n := by
    intro i hi
    rw [← h.top]
    rcases Nat.eq_or_lt_of_le hi with q | q
    · rw [q]
    · exact (h.mono _ _ q le_rfl).le
  have sinj : ∀ i ≤ ℓ, ∀ j ≤ ℓ, s i = s j → i = j := by
    intro i hi j hj q
    rcases lt_trichotomy i j with l | l | l
    · have := h.mono _ _ l hj
      omega
    · exact l
    · have := h.mono _ _ l hi
      omega
  have pinj : ∀ i ≤ ℓ, ∀ j ≤ ℓ, p (s i) = p (s j) → i = j := by
    intro i hi j hj q
    have h1 := congrArg f q
    rw [rank _ (le i hi), rank _ (le j hj)] at h1
    exact sinj i hi j hj (by omega)
  set X := (range (ℓ + 1)).image (fun i => p (s i)) with hX
  have Xc : X.card ≤ ℓ + 1 := by simpa using card_image_le (s := range (ℓ + 1)) (f := fun i => p (s i))
  have free : ∀ t < ℓ, b ≤ (univ.filter (A (p (s t))) \ X).card := by
    intro t ht
    have rk := rank _ (le t ht.le)
    by_cases small : s t < ℓ
    · obtain ⟨q, qt, paid⟩ := (ok (p (s t)) (by omega)).2
      have F := few t ht small
      set I := (Ico q (s t)) with hI
      have sub : supply A f q (p (s t)) ⊆ (univ.filter (A (p (s t))) \ X) ∪
          (I.image p ∪ ((Ioc t ℓ).filter (fun j => A (p (s t)) (p (s j)))).image (fun j => p (s j))) := by
        intro z hz
        obtain ⟨-, a, r⟩ := mem_filter.mp hz
        by_cases zX : z ∈ X
        · refine mem_union_right _ ?_
          obtain ⟨j, hj, rfl⟩ := mem_image.mp zX
          have hj := mem_range.mp hj
          have rj := rank _ (le j (by omega))
          rcases lt_trichotomy j t with l | l | l
          · refine mem_union_left _ (mem_image_of_mem _ (mem_Ico.mpr ⟨by omega, h.mono _ _ l ht.le⟩))
          · subst l
            exact (irr _ a).elim
          · exact mem_union_right _ (mem_image.mpr
              ⟨j, mem_filter.mpr ⟨mem_Ioc.mpr ⟨l, by omega⟩, a⟩, rfl⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, a⟩, zX⟩)
      have c1 := card_le_card sub
      have c2 := card_union_le (univ.filter (A (p (s t))) \ X)
        (I.image p ∪ ((Ioc t ℓ).filter (fun j => A (p (s t)) (p (s j)))).image (fun j => p (s j)))
      have c3 := card_union_le (I.image p)
        (((Ioc t ℓ).filter (fun j => A (p (s t)) (p (s j)))).image (fun j => p (s j)))
      have c4 := card_image_le (s := I) (f := p)
      have c5 := card_image_le (s := (Ioc t ℓ).filter (fun j => A (p (s t)) (p (s j)))) (f := fun j => p (s j))
      rw [hI, Nat.card_Ico, ← hI] at c4
      omega
    · have lt : s t < n := by
        rw [← h.top]
        exact h.mono _ _ ht le_rfl
      have := rich (p (s t)) (by omega) (fun q => by
        have := mini _ q (by omega)
        omega)
      refine room (x := p (s t)) (m := ℓ) (mem_image_of_mem _ (mem_range.mpr (by omega))) ?_ Xc (by omega)
      exact fun h => irr _ (mem_filter.mp h).2
  have ex' : p (s ℓ) = x := by rw [h.top]; exact last
  obtain ⟨g, gi, hg⟩ := pick (fun j : Fin b => univ.filter (A (p (s (π j))))) X (by
    intro j
    rw [Fintype.card_fin]
    exact free _ (π j).2)
  have gX : ∀ j, ∀ i ≤ ℓ, p (s i) ≠ g j := fun j i hi q =>
    (hg j).2 (q ▸ mem_image_of_mem (fun i => p (s i)) (mem_range.mpr (by omega)))
  set Y := X ∪ univ.image g with hY
  have Yc : Y.card ≤ ℓ + b + 1 := by
    have h1 := card_union_le X (univ.image g)
    have h2 := card_image_le (s := (univ : Finset (Fin b))) (f := g)
    rw [card_univ, Fintype.card_fin] at h2
    rw [← hY] at h1
    omega
  obtain ⟨r, ri, hr⟩ := pick (fun _ : Fin c => univ.filter (fun y => A y x)) Y (by
    intro _
    rw [Fintype.card_fin]
    refine room (x := x) (m := ℓ + b) ?_ ?_ Yc (by omega)
    · refine mem_union_left _ ?_
      rw [← ex']
      exact mem_image_of_mem (fun i => p (s i)) (mem_range.mpr (by omega))
    · exact fun h => irr _ (mem_filter.mp h).2)
  refine no ⟨fun i => p (s i), x, r, g,
    { pinj := ?_
      pe := ?_
      rinj := ri
      pr := ?_
      re := fun j q => irr x (by simpa [q] using (mem_filter.mp (hr j).1).2)
      ginj := gi
      pg := fun i hi j => gX j i hi.le
      ge := fun j q => gX j ℓ le_rfl (by rw [ex', q])
      rg := fun i j q => (hr i).2 (mem_union_right _ (q ▸ mem_image_of_mem _ (mem_univ j)))
      step := fun i hi => h.arc i (by omega)
      last := ?_
      inn := fun j => (mem_filter.mp (hr j).1).2
      out := fun j => (mem_filter.mp (hg j).1).2 }⟩
  · intro i hi j hj q
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    exact pinj i hi.le j hj.le q
  · intro i hi q
    have := pinj i hi.le ℓ le_rfl (by rw [ex']; exact q)
    omega
  · intro i hi j q
    exact (hr j).2 (mem_union_left _ (q ▸ mem_image_of_mem (fun i => p (s i)) (mem_range.mpr (by omega))))
  · intro i hi
    have := h.arc i (by omega)
    rwa [hi, ex'] at this

omit [Fintype V] in
/-- No directed path of `ℓ` vertices inside `{d⁻ ≤ k-2}`. -/
theorem noPath {B : Finset V} (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (π : Fin b → Fin ℓ)
    (deg : ∀ x ∈ B, 2 * (ℓ + 1 + c + b) - 3 ≤
      (B.filter (A x)).card + (B.filter (fun y => A y x)).card)
    (no : ¬ ∃ P e r g, Emb A ℓ c b π P e r g) :
    ¬ ∃ P, Path A (B.filter (fun x => ¬ ℓ + c + b ≤ (B.filter (fun y => A y x)).card)) ℓ P := by
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  intro h
  set R := B.filter (fun x => ¬ ℓ + c + b ≤ (B.filter (fun y => A y x)).card) with hRd
  have rich : ∀ x ∈ R, ℓ + c + b ≤ (B.filter (A x)).card := by
    intro x hx
    obtain ⟨xB, l⟩ := mem_filter.mp hx
    have := deg x xB
    omega
  obtain ⟨P, e, p, eB, eR, a⟩ := SupFam.exit (B := B) irr hℓ (filter_subset _ _) (fun x hx => by
    have := rich x hx
    have := (mem_filter.mp hx).2
    omega) (fun x hx => by have := rich x hx; omega) h
  have pe : ∀ i < ℓ, P i ≠ e := fun i hi q => eR (q ▸ p.2.1 i hi)
  have f := few (H := B.filter (fun x => ℓ + c + b ≤ (B.filter (A x)).card)) o π no rfl
    ⟨p.1, fun i hi => mem_filter.mpr ⟨(mem_filter.mp (p.2.1 i hi)).1, rich _ (p.2.1 i hi)⟩, p.2.2⟩
    pe a
  have g := le_card_sdiff ((range ℓ).image P) (B.filter (fun y => A y e))
  rw [p.card] at g
  exact eR (mem_filter.mpr ⟨eB, by omega⟩)

/-- The tree of R20 for all `ℓ ≥ 1`, `c ≥ 1`, `b ≥ 0`, relational form. -/
theorem famAll (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c) (π : Fin b → Fin ℓ)
    (S : Finset V) (high : ¬ Col A S (2 * (ℓ + 1 + c + b) - 3)) :
    ∃ P e r g, Emb A ℓ c b π P e r g := by
  obtain ⟨B, -, -, bad, deg⟩ := crit o high
  by_contra no
  obtain ⟨R, hR⟩ : ∃ R : V → V → Prop, ∀ x y, R x y ↔ A x y ∧ x ∈ B ∧ y ∈ B := ⟨_, fun _ _ => Iff.rfl⟩
  have oR : ∀ x y, R x y → ¬ R y x := fun x y h h' => o _ _ ((hR _ _).mp h).1 ((hR _ _).mp h').1
  have noR : ¬ ∃ P e r g, Emb R ℓ c b π P e r g := by
    rintro ⟨P, e, r, g, m⟩
    exact no ⟨P, e, r, g,
      { pinj := m.pinj, pe := m.pe, rinj := m.rinj, pr := m.pr, re := m.re, ginj := m.ginj,
        pg := m.pg, ge := m.ge, rg := m.rg
        step := fun i hi => ((hR _ _).mp (m.step i hi)).1
        last := fun i hi => ((hR _ _).mp (m.last i hi)).1
        inn := fun j => ((hR _ _).mp (m.inn j)).1
        out := fun j => ((hR _ _).mp (m.out j)).1 }⟩
  have outR : ∀ x ∈ B, univ.filter (R x) = B.filter (A x) := by
    intro x hx
    ext y
    simp [hR, hx, and_comm]
  have inR : ∀ x ∈ B, univ.filter (fun y => R y x) = B.filter (fun y => A y x) := by
    intro x hx
    ext y
    simp [hR, hx, and_comm]
  obtain ⟨f, bound, top⟩ := chooseTop R (ℓ + 1 + b) (2 * ℓ)
  have pos : ∀ x, 0 < f x → x ∈ B := by
    intro x hx
    by_contra out
    obtain ⟨pre, q, qt, paid⟩ := top.1 x hx
    have : supply R f q x = ∅ := by
      ext z
      simp [supply, hR, out]
    rw [this, card_empty] at paid
    obtain ⟨y, yx, -⟩ := pre (by omega)
    exact out ((hR _ _).mp yx).2.2
  have cap := key (c := c) oR π top.1 (fun x hx h => by
    have xB := pos x hx
    rw [inR x xB] at h
    rw [outR x xB]
    have := deg x xB
    omega) noR
  have low : ∀ x, f x < 2 * ℓ := by
    intro x
    by_contra h
    have e : f x = 2 * ℓ - 1 + 1 := by have := bound x; omega
    obtain ⟨p, -, rank, step⟩ := traceRanks top.1 (2 * ℓ - 1) x e
    refine noPath o hℓ π deg no ⟨fun i => p (i + ℓ), ?_, ?_, ?_⟩
    · intro i hi j hj q
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      have := congrArg f q
      rw [rank _ (by omega), rank _ (by omega)] at this
      omega
    · intro i hi
      have r := rank (i + ℓ) (by omega)
      have xB := pos (p (i + ℓ)) (by omega)
      refine mem_filter.mpr ⟨xB, fun big => ?_⟩
      rw [← inR _ xB] at big
      have := cap _ big
      omega
    · intro i hi
      have := step (i + ℓ) (by omega)
      rw [show i + ℓ + 1 = i + 1 + ℓ by omega] at this
      exact ((hR _ _).mp this).1
  obtain ⟨color, proper⟩ := paint oR (show 2 ≤ ℓ + 1 + b by omega) (by omega) top low
  refine bad (monoCol (m := 2 * (ℓ + 1 + b) - 3) ⟨fun x => (color x).val, fun x _ => (color x).2, ?_⟩
    (by omega))
  intro x hx y hy a q
  refine proper x y ?_ (Fin.ext q)
  rw [fromRel_adj]
  exact ⟨by rintro rfl; exact o _ _ a a, .inl ((hR _ _).mpr ⟨a, hx, hy⟩)⟩

end SupAll
end

section
/-! Supervisor 3: `CLBurrFam.tree` is an oriented tree, and the `Fin k` form of `famTree`. -/
namespace SupTree
open SimpleGraph CLBurrFam
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
variable {ℓ c b : ℕ}

theorem tree_of_parent {V : Type} [Finite V] {G : SimpleGraph V} (r : V) (par : V → V)
    (con : G.Connected) (h : ∀ x y, G.Adj x y → (x ≠ r ∧ y = par x) ∨ (y ≠ r ∧ x = par y)) :
    G.IsTree := by
  classical
  have := Fintype.ofFinite V
  rw [isTree_iff_connected_and_card]
  refine ⟨con, le_antisymm ?_ con.card_vert_le_card_edgeSet_add_one⟩
  have s : G.edgeSet ⊆ (((Finset.univ.erase r).image fun x => s(x, par x) : Finset (Sym2 V)) : Set (Sym2 V)) := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro he
      rw [Finset.coe_image]
      rcases h x y he with ⟨n, q⟩ | ⟨n, q⟩
      · exact ⟨x, by simp [n], by rw [q]⟩
      · refine ⟨y, by simp [n], ?_⟩
        dsimp only
        rw [← q]
        exact Sym2.eq_swap
  have h1 := Nat.card_mono (Finset.finite_toSet _) s
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h1
  have h2 := Finset.card_image_le (s := Finset.univ.erase r) (f := fun x => s(x, par x))
  have h3 := Finset.card_erase_add_one (Finset.mem_univ r)
  have h4 : Nat.card V = (Finset.univ : Finset V).card := by
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
  rw [Nat.card_coe_set_eq, h4]
  omega

def par (π : Fin b → Fin ℓ) : Vert ℓ c b → Vert ℓ c b
  | .inl (.inl i) => if h : i.val + 1 < ℓ then .inl (.inl ⟨i.val + 1, h⟩) else .inl (.inr ())
  | .inl (.inr _) => .inl (.inr ())
  | .inr (.inl _) => .inl (.inr ())
  | .inr (.inr j) => .inl (.inl (π j))

theorem par_adj (π : Fin b → Fin ℓ) (x : Vert ℓ c b) (h : x ≠ .inl (.inr ())) :
    (tree ℓ c b π).Adj x (par π x) ∨ (tree ℓ c b π).Adj (par π x) x := by
  rcases x with (i | u) | (i | j)
  · left
    simp only [par]
    split_ifs with q
    · rfl
    · show i.val + 1 = ℓ
      omega
  · exact (h rfl).elim
  · exact .inl trivial
  · exact .inr rfl

theorem adj_par (π : Fin b → Fin ℓ) (x y : Vert ℓ c b) (h : (tree ℓ c b π).Adj x y) :
    (x ≠ .inl (.inr ()) ∧ y = par π x) ∨ (y ≠ .inl (.inr ()) ∧ x = par π y) := by
  rcases x with (i | u) | (i | i) <;> rcases y with (j | v) | (j | j) <;>
    first
    | exact False.elim h
    | skip
  · have h : i.val + 1 = j.val := h
    refine .inl ⟨by simp, ?_⟩
    simp only [par]
    rw [dif_pos (by omega)]
    congr 2
    exact Fin.ext h.symm
  · have h : i.val + 1 = ℓ := h
    refine .inl ⟨by simp, ?_⟩
    simp only [par]
    rw [dif_neg (by omega)]
  · have h : π j = i := h
    exact .inr ⟨by simp, by simp only [par, h]⟩
  · exact .inl ⟨by simp, rfl⟩

theorem asym (π : Fin b → Fin ℓ) (x y : Vert ℓ c b) (h : (tree ℓ c b π).Adj x y) :
    ¬ (tree ℓ c b π).Adj y x := by
  rcases x with (i | u) | (i | i) <;> rcases y with (j | v) | (j | j) <;>
    first
    | exact False.elim h
    | (intro h'; exact False.elim h')
    | skip
  have h : i.val + 1 = j.val := h
  intro h'
  have h' : j.val + 1 = i.val := h'
  omega

theorem ne_of_adj (π : Fin b → Fin ℓ) (x y : Vert ℓ c b) (h : (tree ℓ c b π).Adj x y) : x ≠ y := by
  rintro rfl
  exact asym π _ _ h h

theorem reach (π : Fin b → Fin ℓ) (x : Vert ℓ c b) :
    (fromRel (tree ℓ c b π).Adj).Reachable x (.inl (.inr ())) := by
  have go : ∀ x : Vert ℓ c b, x ≠ .inl (.inr ()) →
      (fromRel (tree ℓ c b π).Adj).Reachable x (par π x) := by
    intro x hx
    apply SimpleGraph.Adj.reachable
    rw [fromRel_adj]
    have := par_adj π x hx
    refine ⟨?_, this⟩
    rcases this with a | a
    · exact ne_of_adj π _ _ a
    · exact (ne_of_adj π _ _ a).symm
  have spine : ∀ n, ∀ i : Fin ℓ, ℓ ≤ i.val + 1 + n →
      (fromRel (tree ℓ c b π).Adj).Reachable (.inl (.inl i)) (.inl (.inr ())) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have h := go (.inl (.inl i)) (by simp)
      simp only [par] at h
      rwa [dif_neg (by omega)] at h
    | succ n ih =>
      intro i hi
      have h := go (.inl (.inl i)) (by simp)
      simp only [par] at h
      split_ifs at h with q
      · exact h.trans (ih _ (by simp only; omega))
      · exact h
  rcases x with (i | u) | (i | j)
  · exact spine ℓ i (by omega)
  · exact .refl _
  · exact go (.inr (.inl i)) (by simp)
  · exact (go (.inr (.inr j)) (by simp)).trans (spine ℓ (π j) (by omega))

theorem isOrientedTree (π : Fin b → Fin ℓ) : IsOrientedTree (tree ℓ c b π) := by
  refine ⟨asym π, tree_of_parent (.inl (.inr ())) (par π) ?_ ?_⟩
  · have _ : Nonempty (Vert ℓ c b) := ⟨.inl (.inr ())⟩
    exact ⟨fun x y => (reach π x).trans (reach π y).symm⟩
  · intro x y h
    rcases ((fromRel_adj _ _ _).mp h).2 with a | a
    · exact adj_par π x y a
    · exact (adj_par π y x a).symm

/-- `Fin k` form: every copy `T` of the tree on `Fin k` is an oriented tree in the official sense,
and satisfies Burr's bound with the official containment. -/
theorem famFin (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c) (π : Fin b → Fin ℓ) (h1 : c = 1 ∨ ℓ ≤ 2 * b + 2)
    (h2 : ℓ ≤ 2 * c + 1 ∨ ℓ ≤ 2 * c + 3 ∧ ∀ j, (π j).val ≠ 0)
    (k : ℕ) (T : Digraph (Fin k)) (φ : Vert ℓ c b ≃ Fin k)
    (iso : ∀ x y, (tree ℓ c b π).Adj x y ↔ T.Adj (φ x) (φ y)) :
    k = ℓ + 1 + c + b ∧ IsOrientedTree T ∧ ∀ (V : Type) [Fintype V] (D : Digraph V),
      ((2 * k - 2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber → ContainsSubdigraph D T := by
  have hk : Fintype.card (Vert ℓ c b) = k := by
    simpa using Fintype.card_congr φ
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [← hk]
    simp [Vert]
    omega
  · intro x y h h'
    rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, ← iso] at h h'
    exact asym π _ _ h h'
  · have e : fromRel (tree ℓ c b π).Adj ≃g fromRel T.Adj :=
      { toEquiv := φ
        map_rel_iff' := by
          intro x y
          simp only [fromRel_adj, iso, ne_eq, EmbeddingLike.apply_eq_iff_eq] }
    exact e.isTree_iff.mp (isOrientedTree π).2
  · intro V _ D chi
    rw [← hk] at chi
    obtain ⟨f, inj, hf⟩ := famTree hℓ hc π h1 h2 V D chi
    refine ⟨f ∘ φ.symm, inj.comp φ.symm.injective, ?_⟩
    intro x y h
    apply hf
    rw [iso]
    simpa using h

/-- Existence of such a `T`: the family is not empty. -/
theorem exists_fin (π : Fin b → Fin ℓ) : ∃ (T : Digraph (Fin (ℓ + 1 + c + b)))
    (φ : Vert ℓ c b ≃ Fin (ℓ + 1 + c + b)),
    ∀ x y, (tree ℓ c b π).Adj x y ↔ T.Adj (φ x) (φ y) := by
  have h : Fintype.card (Vert ℓ c b) = ℓ + 1 + c + b := by
    simp [Vert]
    omega
  let φ := Fintype.equivFinOfCardEq h
  exact ⟨⟨fun x y => (tree ℓ c b π).Adj (φ.symm x) (φ.symm y)⟩, φ, fun x y => by simp⟩
end SupTree
end

section
/-! Supervisor 3: the principle of R20 for every tree (indeed every digraph with pendant in-leaves),
and its two-sided form. -/
namespace SupTwo
open Finset CLBurrThree CLBurrFam
open scoped Classical
variable {W V : Type} [Fintype W] {T : W → W → Prop} {A : V → V → Prop}

/-- `I` is a set of pendant in-leaves of `T`, attached to vertices outside `I`. -/
structure InLeaves (T : W → W → Prop) (I : Finset W) (par : W → W) : Prop where
  out : ∀ i ∈ I, par i ∉ I
  only : ∀ i ∈ I, ∀ x, T i x → x = par i
  no : ∀ i ∈ I, ∀ x, ¬ T x i

/-- `f` embeds the part of `T` outside `I` into `S`. -/
def Fits (T : W → W → Prop) (A : V → V → Prop) (I : Finset W) (S : Finset V) (f : W → V) : Prop :=
  (∀ x ∉ I, f x ∈ S) ∧ (∀ x ∉ I, ∀ y ∉ I, f x = f y → x = y) ∧ ∀ x ∉ I, ∀ y ∉ I, T x y → A (f x) (f y)

theorem extend (irr : ∀ x, ¬ A x x) {I : Finset W} {par : W → W} (hI : InLeaves T I par)
    {B L : Finset V} (inn : ∀ x ∈ L, Fintype.card W - 1 ≤ (B.filter (fun y => A y x)).card)
    {f : W → V} (hf : Fits T A I L f) :
    ∃ g : W → V, Function.Injective g ∧ ∀ x y, T x y → A (g x) (g y) := by
  obtain ⟨fL, fi, fa⟩ := hf
  set X := Iᶜ.image f with hX
  have Xc : X.card ≤ Iᶜ.card := card_image_le
  have tot := card_add_card_compl I
  obtain ⟨r, ri, hr⟩ := pick (fun i : I => B.filter (fun y => A y (f (par i)))) X (by
    intro i
    have p := hI.out i i.2
    have pc : par i ∈ Iᶜ := mem_compl.mpr p
    have pos : 1 ≤ Iᶜ.card := card_pos.mpr ⟨_, pc⟩
    have := inn _ (fL _ p)
    rw [Fintype.card_coe]
    refine room (x := f (par i)) (m := Iᶜ.card - 1) (mem_image_of_mem _ pc) ?_ (by omega) (by omega)
    exact fun h => irr _ (mem_filter.mp h).2)
  have rX : ∀ i, ∀ y ∉ I, r i ≠ f y := fun i y hy q =>
    (hr i).2 (q ▸ mem_image_of_mem _ (mem_compl.mpr hy))
  refine ⟨fun x => if h : x ∈ I then r ⟨x, h⟩ else f x, ?_, ?_⟩
  · intro x y e
    dsimp only at e
    split_ifs at e with hx hy hy
    · exact congrArg Subtype.val (ri e)
    · exact (rX _ _ hy e).elim
    · exact (rX _ _ hx e.symm).elim
    · exact fi x hx y hy e
  · intro x y t
    dsimp only
    split_ifs with hx hy hy
    · exact (hI.no y hy x t).elim
    · have := hI.only x hx y t
      subst this
      exact (mem_filter.mp (hr ⟨x, hx⟩).1).2
    · exact (hI.no y hy x t).elim
    · exact fa x hx y hy t

/-- One-sided principle (R20): `B` is critical, `H` the rich vertices, `T⁻ = T - I`. -/
theorem oneSided (o : ∀ x y, A x y → ¬ A y x) {I : Finset W} {par : W → W} (hI : InLeaves T I par)
    {m h : ℕ} (univT : ∀ S : Finset V, ¬ Col A S m → ∃ f, Fits T A I S f)
    (no : ¬ ∃ g : W → V, Function.Injective g ∧ ∀ x y, T x y → A (g x) (g y))
    {B : Finset V} (deg : ∀ x ∈ B, 2 * Fintype.card W - 3 ≤
      (B.filter (A x)).card + (B.filter (fun y => A y x)).card)
    (hH : Col A (B.filter (fun x => Fintype.card W - 1 ≤ (B.filter (A x)).card)) h) :
    Col A B (h + m) := by
  refine glue hH ?_
  by_contra bad
  obtain ⟨f, hf⟩ := univT _ bad
  refine no (extend (B := B) (fun x h => o _ _ h h) hI ?_ hf)
  intro x hx
  obtain ⟨xB, low⟩ := mem_filter.mp hx
  have := deg x xB
  omega

theorem flipCol {S : Finset V} {n : ℕ} : Col (fun x y => A y x) S n ↔ Col A S n := by
  constructor <;> rintro ⟨f, l, p⟩ <;> exact ⟨f, l, fun x hx y hy a => (p y hy x hx a).symm⟩

/-- Two-sided principle: if `T` minus in-leaves is forced by `m+1` colours, `T` minus out-leaves by
`n+1` colours and `m + n ≤ 2k-3`, then `T` is forced by `2k-2` colours. -/
theorem twoSided (o : ∀ x y, A x y → ¬ A y x) {I O : Finset W} {p q : W → W}
    (hI : InLeaves T I p) (hO : InLeaves (fun x y => T y x) O q) {m n : ℕ}
    (uI : ∀ S : Finset V, ¬ Col A S m → ∃ f, Fits T A I S f)
    (uO : ∀ S : Finset V, ¬ Col A S n → ∃ f, Fits T A O S f)
    (small : m + n ≤ 2 * Fintype.card W - 3)
    (S : Finset V) (high : ¬ Col A S (2 * Fintype.card W - 3)) :
    ∃ g : W → V, Function.Injective g ∧ ∀ x y, T x y → A (g x) (g y) := by
  obtain ⟨B, -, -, bad, deg⟩ := crit o high
  by_contra no
  have hH : Col A (B.filter (fun x => Fintype.card W - 1 ≤ (B.filter (A x)).card)) n := by
    by_contra h
    obtain ⟨f, f1, f2, f3⟩ := uO _ h
    obtain ⟨g, gi, ga⟩ := extend (T := fun x y => T y x) (A := fun x y => A y x) (B := B)
      (fun x h => o _ _ h h) hO (fun x hx => (mem_filter.mp hx).2)
      (f := f) ⟨f1, f2, fun x hx y hy t => f3 y hy x hx t⟩
    exact no ⟨g, gi, fun x y t => ga y x t⟩
  have := oneSided o hI uI no deg hH
  exact bad (monoCol this (by omega))
end SupTwo
end

section
/-! Supervisor 3: official form of `SupAll.famAll`. The wrapper is that of `CLBurrFam.famTree`. -/
namespace SupFinal
open Finset SimpleGraph CLBurrThree CLBurrFam
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {ℓ c b : ℕ}

/-- `D` contains the tree. -/
theorem famTreeAll (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c) (π : Fin b → Fin ℓ)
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
  obtain ⟨P, e, r, g, m⟩ := SupAll.famAll o hℓ hc π univ high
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


/-- Burr's bound, official definitions, for every directed spine `a₀ → ⋯ → a_{ℓ-1} → e` with `c ≥ 1`
further in-leaves at `e` and `b ≥ 0` out-leaves distributed arbitrarily among the `aᵢ`. -/
theorem famFinAll (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c) (π : Fin b → Fin ℓ)
    (k : ℕ) (T : Digraph (Fin k)) (φ : Vert ℓ c b ≃ Fin k)
    (iso : ∀ x y, (tree ℓ c b π).Adj x y ↔ T.Adj (φ x) (φ y)) :
    k = ℓ + 1 + c + b ∧ IsOrientedTree T ∧ ∀ (V : Type) [Fintype V] (D : Digraph V),
      ((2 * k - 2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber → ContainsSubdigraph D T := by
  have hk : Fintype.card (Vert ℓ c b) = k := by
    simpa using Fintype.card_congr φ
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [← hk]
    simp [Vert]
    omega
  · intro x y h h'
    rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, ← iso] at h h'
    exact SupTree.asym π _ _ h h'
  · have e : fromRel (tree ℓ c b π).Adj ≃g fromRel T.Adj :=
      { toEquiv := φ
        map_rel_iff' := by
          intro x y
          simp only [fromRel_adj, iso, ne_eq, EmbeddingLike.apply_eq_iff_eq] }
    exact e.isTree_iff.mp (SupTree.isOrientedTree π).2
  · intro V _ D chi
    rw [← hk] at chi
    obtain ⟨f, inj, hf⟩ := famTreeAll hℓ hc π V D chi
    refine ⟨f ∘ φ.symm, inj.comp φ.symm.injective, ?_⟩
    intro x y h
    apply hf
    rw [iso]
    simpa using h
end SupFinal
end

end

section

/-!
## Interchangeable rooted copies

Rafael Jerônimo de Lima e Silva with Codex, building on the OB01–03
terminal escape lemma. The core may be any already embedded rooted
structure. We separate extension from the degree balance.
-/
namespace BurrViews
open Finset BurrFamilyTools.CLBurrThree CLBurrFam
open scoped Classical

variable {V : Type} {A : V → V → Prop} {B U : Finset V} {m r c b : ℕ}

/-- A completion of the occupied set C, with out-leaf parents p in C. -/
def Finish (A : V → V → Prop) (B C : Finset V) (x : V)
    (p : Fin b → V) (τ : Fin c → Fin r) : Prop :=
  ∃ (f : Fin r → V) (u : Fin c → V) (g : Fin b → V),
    Function.Injective f ∧ Function.Injective u ∧ Function.Injective g ∧
    (∀ i, f i ∈ B.filter (A x) ∧ f i ∉ C) ∧
    (∀ j, u j ∈ B.filter (fun y => A y (f (τ j))) ∧ u j ∉ C ∪ univ.image f) ∧
    (∀ j, g j ∈ B.filter (A (p j)) ∧ g j ∉ (C ∪ univ.image f) ∪ univ.image u)

/-- At most r-1 clean rich successors in the absence of the indicated completion. -/
theorem scarce (o : ∀ x y, A x y → ¬ A y x) {C : Finset V} {x : V}
    (hr : 1 ≤ r) (hs : C.card ≤ m) (p : Fin b → V) (τ : Fin c → Fin r)
    (rich : ∀ j, p j ∈ C ∧ m+r+c+b-1 ≤ (B.filter (A (p j))).card)
    (no : ¬ Finish A B C x p τ) :
    ((B.filter (A x) \ C).filter
      (fun e => m+r+c-1 ≤ (B.filter (fun y => A y e)).card)).card ≤ r-1 := by
  let E := (B.filter (A x) \ C).filter
    (fun e => m+r+c-1 ≤ (B.filter (fun y => A y e)).card)
  change E.card ≤ r-1
  by_contra h
  obtain ⟨f,fi,mf⟩ := pick (fun _ : Fin r => E) ∅ (by simp; omega)
  have t (i) := mem_filter.mp (mf i).1
  let X := C ∪ univ.image f
  have sz : X.card ≤ m+r := by
    have w : (univ.image f).card ≤ r := by
      simpa using card_image_le (s := univ) (f := f)
    exact (card_union_le _ _).trans (Nat.add_le_add hs w)
  obtain ⟨u,ui,mu⟩ := pick (fun j : Fin c => B.filter (fun y => A y (f (τ j)))) X (by
    intro j
    rw [Fintype.card_fin]
    have hi := (t (τ j)).2
    refine room (m := m+r-1) (mem_union_right _ (mem_image_of_mem f (mem_univ (τ j))))
      ?_ (by omega) (by omega)
    exact fun z => o _ _ (mem_filter.mp z).2 (mem_filter.mp z).2)
  let Z := X ∪ univ.image u
  have sz' : Z.card ≤ m+r+c := by
    have w : (univ.image u).card ≤ c := by
      simpa using card_image_le (s := univ) (f := u)
    exact (card_union_le _ _).trans (Nat.add_le_add sz w)
  obtain ⟨g,gi,mg⟩ := pick (fun j : Fin b => B.filter (A (p j))) Z (by
    intro j
    rw [Fintype.card_fin]
    have hi := (rich j).2
    refine room (m := m+r+c-1) (mem_union_left _ (mem_union_left _ (rich j).1))
      ?_ (by omega) (by omega)
    exact fun z => o _ _ (mem_filter.mp z).2 (mem_filter.mp z).2)
  exact no ⟨f,u,g,fi,ui,gi,fun i => mem_sdiff.mp (t i).1,mu,mg⟩

/-- Choose the same terminal and test set BEFORE choosing any representative.
All its weak test successors lie outside U. -/
theorem testSet (k t : ℕ) (hk : 1 ≤ k) (ne : U.Nonempty) (sub : U ⊆ B)
    (high : ∀ x ∈ U, k-1 ≤ (B.filter (A x)).card)
    (deg : ∀ x ∈ U, 2*k-3 ≤ (B.filter (A x)).card + (B.filter (fun y => A y x)).card) :
    ∃ x ∈ U, ∃ Z ⊆ B.filter (A x),
      min (k-1) (2*k-1-2*t) ≤ Z.card ∧
      ∀ y ∈ Z, (B.filter (fun w => A w y)).card < t → y ∉ U := by
  let R := U.filter (fun y => (B.filter (fun w => A w y)).card < t)
  have find : ∃ x ∈ U, min (k-1) (2*k-1-2*t) + (R.filter (A x)).card ≤
      (B.filter (A x)).card := by
    rcases R.eq_empty_or_nonempty with h|h
    · obtain ⟨x,hx⟩ := ne
      exact ⟨x,hx,by simpa [h] using (min_le_left (k-1) (2*k-1-2*t)).trans (high x hx)⟩
    have ex : ∃ x ∈ R, (R.filter (A x)).card ≤ (R.filter (fun w => A w x)).card := by
      by_contra! con
      have s := sum_lt_sum_of_nonempty h con
      rw [dbl A R] at s
      exact lt_irrefl _ s
    obtain ⟨x,hx,l⟩ := ex
    obtain ⟨u,small⟩ := mem_filter.mp hx
    have rb : R ⊆ B := (filter_subset _ _).trans sub
    have a := l.trans (card_le_card (filter_subset_filter (fun w => A w x) rb))
    have d := deg x u
    have m := card_le_card (filter_subset_filter (A x) rb)
    exact ⟨x,u,by omega⟩
  obtain ⟨x,hx,e⟩ := find
  refine ⟨x,hx,B.filter (A x) \ R.filter (A x),sdiff_subset,?_,?_⟩
  · have := le_card_sdiff (R.filter (A x)) (B.filter (A x))
    omega
  intro y hy lt u
  obtain ⟨h,n⟩ := mem_sdiff.mp hy
  exact n (mem_filter.mpr ⟨mem_filter.mpr ⟨u,lt⟩,(mem_filter.mp h).2⟩)

/-- A common test set for all embeddings, allowing multiple terminal centres. -/
theorem uniformEscape (o : ∀ x y, A x y → ¬ A y x) (hr : 1 ≤ r)
    (ne : U.Nonempty) (sub : U ⊆ B)
    (high : ∀ x ∈ U, m+r+c+b-1 ≤ (B.filter (A x)).card)
    (deg : ∀ x ∈ U, 2*(m+r+c+b)-3 ≤
      (B.filter (A x)).card + (B.filter (fun y => A y x)).card) :
    ∃ x ∈ U, ∃ Z ⊆ B.filter (A x), min (m+r+c+b-1) (2*b+1) ≤ Z.card ∧
      ∀ C : Finset V, C.card ≤ m → ∀ (p : Fin b → V) (τ : Fin c → Fin r),
        (∀ j, p j ∈ C ∧ m+r+c+b-1 ≤ (B.filter (A (p j))).card) →
        ¬ Finish A B C x p τ → ((Z \ C) ∩ U).card ≤ r-1 := by
  obtain ⟨x,hx,Z,s,l,z⟩ := testSet (m+r+c+b) (m+r+c-1) (by omega) ne sub high deg
  refine ⟨x,hx,Z,s,by omega,?_⟩
  intro C hs p τ rich no
  refine (card_le_card ?_).trans (scarce o hr hs p τ rich no)
  intro y hy
  obtain ⟨a,u⟩ := mem_inter.mp hy
  obtain ⟨h,n⟩ := mem_sdiff.mp a
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨s h,n⟩,le_of_not_gt (fun v => z y h v u)⟩

/-- A pair of views only pays for the intersection of the occupied positions. -/
theorem twoViews {C D Z : Finset V}
    (a : ((Z \ C) ∩ U).card ≤ r-1) (d : ((Z \ D) ∩ U).card ≤ r-1) :
    Z.card ≤ (Z ∩ (C ∩ D)).card + 2*(r-1) +
      ((Z \ C) \ U).card + ((Z \ D) \ U).card := by
  have s : Z ⊆ (Z ∩ (C ∩ D)) ∪ ((Z \ C) ∪ (Z \ D)) := by
    intro y h
    by_cases hc : y ∈ C
    · by_cases hd : y ∈ D
      · exact mem_union_left _ (mem_inter.mpr ⟨h,mem_inter.mpr ⟨hc,hd⟩⟩)
      exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨h,hd⟩))
    exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨h,hc⟩))
  have hh := (card_le_card s).trans (card_union_le _ _)
  have := card_union_le (Z \ C) (Z \ D)
  have eq₁ := card_inter_add_card_sdiff (Z \ C) U
  have eq₂ := card_inter_add_card_sdiff (Z \ D) U
  omega
end BurrViews

namespace BurrViews
open Finset CLBurrFam
open scoped Classical
variable {V : Type} {A : V → V → Prop} {B H U : Finset V} {ℓ j c b : ℕ}

def Good (A : V → V → Prop) (H B : Finset V) (ℓ j : ℕ) (x : V) (P : ℕ → V) (w : V) :=
  Path A H ℓ P ∧ P (ℓ-1) = x ∧ w ∈ B ∧ w ∉ (range ℓ).image P ∧ A w (P j)

/-- Two bad shifts force every predecessor of the next mark into the old tail. -/
theorem pinnedTail {x y z w : V} {P : ℕ → V}
    (hj : j+1 < ℓ) (p : Good A H B ℓ j x P w)
    (cl : ∀ v Q u, Good A H B ℓ j v Q u → v ∈ U)
    (fresh : ∀ v, v = y ∨ v = z → v ∈ H ∧ A x v ∧ v ∉ (range ℓ).image P ∧ v ∉ U)
    (ne : y ≠ z) :
    B.filter (fun u => A u (P (j+1))) ⊆ (Ico 1 ℓ).image P := by
  intro u hu
  obtain ⟨um,a⟩ := mem_filter.mp hu
  have choose : ∃ v, (v = y ∨ v = z) ∧ v ≠ u := by
    by_cases e : y = u
    · exact ⟨z,Or.inr rfl,fun h => ne (e.trans h.symm)⟩
    exact ⟨y,Or.inl rfl,e⟩
  obtain ⟨v,hv,d⟩ := choose
  obtain ⟨vh,av,f,n⟩ := fresh v hv
  obtain ⟨Q,q,last,step⟩ := slidePath (by omega) p.1 vh
    (fun i hi eq => f (eq ▸ mem_img hi)) (by rw [p.2.1]; exact av)
  by_contra h
  apply n
  refine cl v Q u ⟨q,last,um,?_,by rw [step j hj]; exact a⟩
  intro b
  obtain ⟨i,hi,eq⟩ := mem_image.mp b
  have l := mem_range.mp hi
  by_cases t : i+1 < ℓ
  · exact h (mem_image.mpr ⟨i+1,mem_Ico.mpr ⟨by omega,t⟩,(step i t).symm.trans eq⟩)
  rw [show i = ℓ-1 by omega,last] at eq
  exact d eq

/-- OB03 with an order of quantifiers uniform over all good representatives.
The no-completion hypothesis is stated on the actual occupied path and witness. -/
theorem markedEscape (o : ∀ x y, A x y → ¬ A y x) (hj : 1 ≤ j) (jl : j+1 < ℓ)
    (π : Fin b → Fin ℓ) (ne : U.Nonempty) (sub : H ⊆ B)
    (rep : ∀ x ∈ U, ∃ P w, Good A H B ℓ j x P w)
    (high : ∀ x ∈ H, ℓ+b+c+1 ≤ (B.filter (A x)).card)
    (deg : ∀ x ∈ H, 2*(ℓ+b+c+2)-3 ≤
      (B.filter (A x)).card + (B.filter (fun y => A y x)).card)
    (no : ∀ x ∈ U, ∀ P w, Good A H B ℓ j x P w →
      ¬ Finish A B (insert w ((range ℓ).image P)) x (fun i => P (π i)) (fun _ : Fin c => (0 : Fin 1))) :
    ∃ x ∈ U, ∃ Z ⊆ B.filter (A x), min (ℓ+b+c+1) (2*b+1) ≤ Z.card ∧
      ∀ P w, Good A H B ℓ j x P w →
        let C := insert w ((range ℓ).image P)
        (Z \ C) ⊆ (B.filter (A x) \ C) \ U ∧
        min (b+c+2) (2*b+2-ℓ) ≤ ((B.filter (A x) \ C) \ U).card := by
  have uh : U ⊆ H := by
    intro x hx
    obtain ⟨P,w,p⟩ := rep x hx
    rw [← p.2.1]
    exact p.1.2.1 _ (by omega)
  obtain ⟨x,hx,Z,s,l,z⟩ := uniformEscape (m := ℓ+1) (r := 1) (c := c) (b := b)
    o le_rfl ne (uh.trans sub)
    (fun x h => by have := high x (uh h); omega) (fun x h => by have := deg x (uh h); omega)
  refine ⟨x,hx,Z,s,by omega,?_⟩
  intro P w p
  let C := insert w ((range ℓ).image P)
  have cs : C.card ≤ ℓ+1 := (card_insert_le _ _).trans (by rw [p.1.card])
  have zero := z C cs (fun i => P (π i)) (fun _ : Fin c => (0 : Fin 1))
    (fun i => ⟨mem_insert_of_mem (mem_img (π i).2),by
      have := high _ (p.1.2.1 _ (π i).2); omega⟩) (no x hx P w p)
  have inc : Z \ C ⊆ (B.filter (A x) \ C) \ U := by
    intro v hv
    obtain ⟨a,n⟩ := mem_sdiff.mp hv
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨s a,n⟩,fun m => ?_⟩
    have := card_pos.mpr (show ((Z \ C) ∩ U).Nonempty from ⟨v,mem_inter.mpr ⟨hv,m⟩⟩)
    omega
  refine ⟨inc,le_trans ?_ (card_le_card inc)⟩
  have xm : x ∈ C := mem_insert_of_mem (p.2.1 ▸ mem_img (by omega : ℓ-1 < ℓ))
  have pm : P (ℓ-2) ∈ C := mem_insert_of_mem (mem_img (by omega : ℓ-2 < ℓ))
  have arc : A (P (ℓ-2)) x := by
    have h := p.1.2.2 (ℓ-2) (by omega)
    rwa [show ℓ-2+1 = ℓ-1 by omega,p.2.1] at h
  have nx : P (ℓ-2) ≠ x := by
    intro e
    rw [e] at arc
    exact o _ _ arc arc
  have bx : x ∈ C \ Z := mem_sdiff.mpr ⟨xm,fun m =>
    o _ _ (mem_filter.mp (s m)).2 (mem_filter.mp (s m)).2⟩
  have bp : P (ℓ-2) ∈ C \ Z := mem_sdiff.mpr ⟨pm,fun m => o _ _ arc (mem_filter.mp (s m)).2⟩
  have t : 2 ≤ (C \ Z).card := by
    have a := card_le_card (show ({P (ℓ-2),x} : Finset V) ⊆ C \ Z from
      insert_subset bp (singleton_subset_iff.mpr bx))
    simpa [nx] using a
  have u := card_inter_add_card_sdiff Z C
  have v := card_inter_add_card_sdiff C Z
  rw [inter_comm C Z] at v
  omega
end BurrViews

end

section
open BurrFamilyTools
/-! Intermediate in-leaves. Claude, CL-BURR-R22. -/
section

/-!
# CL-BURR-R22: directed spines with leaves of both signs at every spine vertex

The tree: a spine `a₀ → ⋯ → a_{ℓ-1} → e`, `c` further in-leaves at `e`, `b` out-leaves and `g` in-leaves
distributed arbitrarily among the `aᵢ`. Order `k = ℓ+1+c+b+g`. Burr's bound `2k-2` holds if
`ℓ+g ≤ c+1` and `3ℓ+2g ≤ 2b+4`.

Three regions of a critical host `B`: `P` (in-degree `≤ ℓ+g-2`, own palette), `Y` (ends of paths of
`ℓ+1` vertices of moderate in-degree, coloured last by lists), and the rest (ranks, as in `SupAll`).
-/

namespace CLBurrMid
open Finset SimpleGraph CLBurrThree CLBurrFam
open scoped Classical

variable {V : Type} {A : V → V → Prop} {B : Finset V} {ℓ c b g : ℕ}

abbrev Vert (ℓ c b g : ℕ) := (Fin ℓ ⊕ Unit) ⊕ (Fin c ⊕ (Fin b ⊕ Fin g))

/-- The arcs of the tree. -/
def Arc (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) : Vert ℓ c b g → Vert ℓ c b g → Prop
  | .inl (.inl i), .inl (.inl j) => i.val + 1 = j.val
  | .inl (.inl i), .inl (.inr _) => i.val + 1 = ℓ
  | .inr (.inl _), .inl (.inr _) => True
  | .inl (.inl i), .inr (.inr (.inl j)) => π j = i
  | .inr (.inr (.inr j)), .inl (.inl i) => σ j = i
  | _, _ => False

def Has (A : V → V → Prop) (c : ℕ) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) : Prop :=
  ∃ f : Vert ℓ c b g → V, Function.Injective f ∧ ∀ x y, Arc π σ x y → A (f x) (f y)

/-- Assembly from pairwise disjoint pieces. -/
theorem assemble (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) {Q : ℕ → V}
    (qi : Set.InjOn Q (range (ℓ + 1) : Set ℕ)) (st : ∀ i < ℓ, A (Q i) (Q (i + 1)))
    {r : Fin c → V} {o : Fin b → V} {u : Fin g → V}
    (ri : Function.Injective r) (oi : Function.Injective o) (ui : Function.Injective u)
    (rX : ∀ j, r j ∉ (range (ℓ + 1)).image Q) (oX : ∀ j, o j ∉ (range (ℓ + 1)).image Q)
    (uX : ∀ j, u j ∉ (range (ℓ + 1)).image Q)
    (ro : ∀ i j, r i ≠ o j) (ru : ∀ i j, r i ≠ u j) (ou : ∀ i j, o i ≠ u j)
    (rA : ∀ j, A (r j) (Q ℓ)) (oA : ∀ j, A (Q (π j)) (o j)) (uA : ∀ j, A (u j) (Q (σ j))) :
    Has A c π σ := by
  have mem : ∀ i ≤ ℓ, Q i ∈ (range (ℓ + 1)).image Q := fun i hi => mem_img (by omega)
  refine ⟨Sum.elim (Sum.elim (fun i => Q i) (fun _ => Q ℓ)) (Sum.elim r (Sum.elim o u)), ?_, ?_⟩
  · refine Function.Injective.sumElim (Function.Injective.sumElim ?_ ?_ ?_)
      (Function.Injective.sumElim ri (Function.Injective.sumElim oi ui ou) ?_) ?_
    · intro i j h
      exact Fin.ext (qi (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) h)
    · intro _ _ _
      rfl
    · intro i _ h
      have := qi (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) h
      omega
    · rintro i (j | j)
      · exact ro i j
      · exact ru i j
    · rintro (i | _) (j | (j | j)) h
      · have h : Q i = r j := h
        exact rX j (h ▸ mem i (by omega))
      · have h : Q i = o j := h
        exact oX j (h ▸ mem i (by omega))
      · have h : Q i = u j := h
        exact uX j (h ▸ mem i (by omega))
      · have h : Q ℓ = r j := h
        exact rX j (h ▸ mem ℓ le_rfl)
      · have h : Q ℓ = o j := h
        exact oX j (h ▸ mem ℓ le_rfl)
      · have h : Q ℓ = u j := h
        exact uX j (h ▸ mem ℓ le_rfl)
  · rintro ((i | _) | (i | (i | i))) ((j | _) | (j | (j | j))) h <;>
      first
      | exact False.elim h
      | skip
    · have h : i.val + 1 = j.val := h
      have := st i i.2
      rwa [h] at this
    · have h : i.val + 1 = ℓ := h
      have := st i i.2
      rwa [h] at this
    · have h : π j = i := h
      subst h
      exact oA j
    · exact rA i
    · have h : σ i = j := h
      subst h
      exact uA i

/-- Two points of `X` outside `N`. -/
theorem room2 {N X : Finset V} {x y : V} {n m : ℕ} (hx : x ∈ X) (hy : y ∈ X) (xy : x ≠ y)
    (nx : x ∉ N) (ny : y ∉ N) (hX : X.card ≤ m + 2) (big : n + m ≤ N.card) :
    n ≤ (N \ X).card := by
  have h1 : N \ X = N \ (X.erase x).erase y := by
    ext z
    simp only [mem_sdiff, mem_erase, not_and]
    constructor
    · rintro ⟨a, h⟩
      exact ⟨a, fun _ _ => h⟩
    · rintro ⟨a, h⟩
      exact ⟨a, h (by rintro rfl; exact ny a) (by rintro rfl; exact nx a)⟩
  have h2 := le_card_sdiff ((X.erase x).erase y) N
  have h3 := card_erase_add_one hx
  have h4 := card_erase_add_one (mem_erase.mpr ⟨xy.symm, hy⟩)
  rw [h1]
  omega

theorem Xcard {Q : ℕ → V} : ((range (ℓ + 1)).image Q).card ≤ ℓ + 1 := by
  simpa using card_image_le (s := range (ℓ + 1)) (f := Q)

/-- The middle in-leaves. -/
theorem mids (o : ∀ x y, A x y → ¬ A y x) (σ : Fin g → Fin ℓ) {Q : ℕ → V}
    (qi : Set.InjOn Q (range (ℓ + 1) : Set ℕ)) (st : ∀ i < ℓ, A (Q i) (Q (i + 1)))
    (inn : ∀ i < ℓ, ℓ + g - 1 ≤ (B.filter (fun y => A y (Q i))).card) :
    ∃ u : Fin g → V, Function.Injective u ∧ (∀ j, u j ∉ (range (ℓ + 1)).image Q) ∧
      ∀ j, A (u j) (Q (σ j)) := by
  obtain ⟨u, ui, hu⟩ := pick (fun j : Fin g => B.filter (fun y => A y (Q (σ j))))
    ((range (ℓ + 1)).image Q) (by
      intro j
      rw [Fintype.card_fin]
      have s := (σ j).2
      have pos : 0 < g := by have := j.2; omega
      have := inn _ s
      refine room2 (x := Q (σ j)) (y := Q (σ j + 1)) (m := ℓ - 1) (mem_img (by omega))
        (mem_img (by omega)) ?_ ?_ ?_ (Xcard.trans (by omega)) (by omega)
      · intro h
        have := qi (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) h
        omega
      · exact fun h => o _ _ (mem_filter.mp h).2 (mem_filter.mp h).2
      · exact fun h => o _ _ (st _ s) (mem_filter.mp h).2)
  exact ⟨u, ui, fun j => (hu j).2, fun j => (mem_filter.mp (hu j).1).2⟩

/-- Free out-leaves are guaranteed, the end is rich. -/
theorem buildRich (o : ∀ x y, A x y → ¬ A y x) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) {Q : ℕ → V}
    (qi : Set.InjOn Q (range (ℓ + 1) : Set ℕ)) (st : ∀ i < ℓ, A (Q i) (Q (i + 1)))
    (inn : ∀ i < ℓ, ℓ + g - 1 ≤ (B.filter (fun y => A y (Q i))).card)
    (free : ∀ i < ℓ, b + g ≤ (B.filter (A (Q i)) \ (range (ℓ + 1)).image Q).card)
    (rich : ℓ + c + b + g ≤ (B.filter (fun y => A y (Q ℓ))).card) : Has A c π σ := by
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  obtain ⟨u, ui, uX, uA⟩ := mids o σ qi st inn
  set X := (range (ℓ + 1)).image Q with hX
  have Uc : (univ.image u).card ≤ g := by
    simpa using card_image_le (s := (univ : Finset (Fin g))) (f := u)
  obtain ⟨w, wi, hw⟩ := pick (fun j : Fin b => B.filter (A (Q (π j)))) (X ∪ univ.image u) (by
    intro j
    rw [Fintype.card_fin]
    have h0 : B.filter (A (Q (π j))) \ (X ∪ univ.image u) =
        (B.filter (A (Q (π j))) \ X) \ univ.image u := by
      ext z
      simp only [mem_sdiff, mem_union, not_or, and_assoc]
    rw [h0]
    have h1 := free _ (π j).2
    have h2 := le_card_sdiff (univ.image u) (B.filter (A (Q (π j))) \ X)
    omega)
  have wX : ∀ j, w j ∉ X := fun j h => (hw j).2 (mem_union_left _ h)
  have wu : ∀ i j, w i ≠ u j := fun i j h =>
    (hw i).2 (mem_union_right _ (h ▸ mem_image_of_mem _ (mem_univ j)))
  set Z := (X ∪ univ.image u) ∪ univ.image w with hZ
  have Zc : Z.card ≤ ℓ + b + g + 1 := by
    have h1 := card_union_le (X ∪ univ.image u) (univ.image w)
    have h2 := card_union_le X (univ.image u)
    have h3 : (univ.image w).card ≤ b := by
      simpa using card_image_le (s := (univ : Finset (Fin b))) (f := w)
    have h4 : X.card ≤ ℓ + 1 := Xcard
    rw [← hZ] at h1
    omega
  obtain ⟨r, ri, hr⟩ := pick (fun _ : Fin c => B.filter (fun y => A y (Q ℓ))) Z (by
    intro _
    rw [Fintype.card_fin]
    refine room (x := Q ℓ) (m := ℓ + b + g) ?_ ?_ Zc (by omega)
    · exact mem_union_left _ (mem_union_left _ (mem_img (by omega)))
    · exact fun h => irr _ (mem_filter.mp h).2)
  exact assemble π σ qi st ri wi ui
    (fun j h => (hr j).2 (mem_union_left _ (mem_union_left _ h))) wX uX
    (fun i j h => (hr i).2 (mem_union_right _ (h ▸ mem_image_of_mem _ (mem_univ j))))
    (fun i j h => (hr i).2 (mem_union_left _ (mem_union_right _ (h ▸ mem_image_of_mem _ (mem_univ j)))))
    wu (fun j => (mem_filter.mp (hr j).1).2) (fun j => (mem_filter.mp (hw j).1).2) uA

/-- The spine is rich in out-degree, the end needs only `ℓ+g+c`. -/
theorem buildThin (o : ∀ x y, A x y → ¬ A y x) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) {Q : ℕ → V}
    (qi : Set.InjOn Q (range (ℓ + 1) : Set ℕ)) (st : ∀ i < ℓ, A (Q i) (Q (i + 1)))
    (inn : ∀ i < ℓ, ℓ + g - 1 ≤ (B.filter (fun y => A y (Q i))).card)
    (big : ∀ i < ℓ, ℓ + c + b + g ≤ (B.filter (A (Q i))).card)
    (rich : ℓ + g + c ≤ (B.filter (fun y => A y (Q ℓ))).card) : Has A c π σ := by
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  obtain ⟨u, ui, uX, uA⟩ := mids o σ qi st inn
  set X := (range (ℓ + 1)).image Q with hX
  have Xc : X.card ≤ ℓ + 1 := Xcard
  have Uc : (univ.image u).card ≤ g := by
    simpa using card_image_le (s := (univ : Finset (Fin g))) (f := u)
  have c1 := card_union_le X (univ.image u)
  obtain ⟨r, ri, hr⟩ := pick (fun _ : Fin c => B.filter (fun y => A y (Q ℓ))) (X ∪ univ.image u) (by
    intro _
    rw [Fintype.card_fin]
    refine room (x := Q ℓ) (m := ℓ + g) ?_ ?_ (by omega) (by omega)
    · exact mem_union_left _ (mem_img (by omega))
    · exact fun h => irr _ (mem_filter.mp h).2)
  set Z := (X ∪ univ.image u) ∪ univ.image r with hZ
  have Zc : Z.card ≤ ℓ + c + g + 1 := by
    have h1 := card_union_le (X ∪ univ.image u) (univ.image r)
    have h3 : (univ.image r).card ≤ c := by
      simpa using card_image_le (s := (univ : Finset (Fin c))) (f := r)
    rw [← hZ] at h1
    omega
  obtain ⟨w, wi, hw⟩ := pick (fun j : Fin b => B.filter (A (Q (π j)))) Z (by
    intro j
    rw [Fintype.card_fin]
    have := big _ (π j).2
    refine room (x := Q (π j)) (m := ℓ + c + g) ?_ ?_ Zc (by omega)
    · exact mem_union_left _ (mem_union_left _ (mem_img (by have := (π j).2; omega)))
    · exact fun h => irr _ (mem_filter.mp h).2)
  exact assemble π σ qi st ri wi ui
    (fun j h => (hr j).2 (mem_union_left _ h))
    (fun j h => (hw j).2 (mem_union_left _ (mem_union_left _ h))) uX
    (fun i j h => (hw j).2 (mem_union_right _ (h ▸ mem_image_of_mem _ (mem_univ i))))
    (fun i j h => (hr i).2 (mem_union_right _ (h ▸ mem_image_of_mem _ (mem_univ j))))
    (fun i j h => (hw i).2 (mem_union_left _ (mem_union_right _ (h ▸ mem_image_of_mem _ (mem_univ j)))))
    (fun j => (mem_filter.mp (hr j).1).2) (fun j => (mem_filter.mp (hw j).1).2) uA

section ranks
variable [Fintype V] {R : V → V → Prop} {f : V → ℕ} {d : ℕ}
open CLBurrPath SupAll

/-- From `SupAll.key`: a vertex of rank above `ℓ` ends a chain of `ℓ+1` ranked vertices, each of the
first `ℓ` with `d` out-neighbours in `B` off the chain. -/
theorem chain (irrA : ∀ x, ¬ A x x) (RA : ∀ x y, R x y → A x y ∧ y ∈ B)
    (ok : Feasible R (ℓ + 1 + d) f) {x : V} (big : ℓ < f x)
    (rich : ∀ y, ℓ < f y → f y < f x → ℓ + d ≤ (B.filter (A y)).card) :
    ∃ Q : ℕ → V, Set.InjOn Q (range (ℓ + 1) : Set ℕ) ∧ Q ℓ = x ∧ (∀ i < ℓ, R (Q i) (Q (i + 1))) ∧
      (∀ i ≤ ℓ, 0 < f (Q i)) ∧
      ∀ i < ℓ, d ≤ (B.filter (A (Q i)) \ (range (ℓ + 1)).image Q).card := by
  have irr : ∀ x, ¬ R x x := fun x h => irrA x (RA _ _ h).1
  obtain ⟨p, last, rank, step⟩ := traceRanks ok (f x - 1) x (by omega)
  set n := f x - 1 with hn
  obtain ⟨s, h, few⟩ := least (A := R) irr (show ℓ ≤ n by omega) step
  have le : ∀ i ≤ ℓ, s i ≤ n := by
    intro i hi
    rw [← h.top]
    rcases Nat.eq_or_lt_of_le hi with q | q
    · rw [q]
    · exact (h.mono _ _ q le_rfl).le
  have sinj : ∀ i ≤ ℓ, ∀ j ≤ ℓ, s i = s j → i = j := by
    intro i hi j hj q
    rcases lt_trichotomy i j with l | l | l
    · have := h.mono _ _ l hj
      omega
    · exact l
    · have := h.mono _ _ l hi
      omega
  have pinj : ∀ i ≤ ℓ, ∀ j ≤ ℓ, p (s i) = p (s j) → i = j := by
    intro i hi j hj q
    have h1 := congrArg f q
    rw [rank _ (le i hi), rank _ (le j hj)] at h1
    exact sinj i hi j hj (by omega)
  set X := (range (ℓ + 1)).image (fun i => p (s i)) with hX
  have Xc : X.card ≤ ℓ + 1 := Xcard
  refine ⟨fun i => p (s i), ?_, by simp only [h.top]; exact last, fun i hi => h.arc i hi,
    fun i hi => by have := rank _ (le i hi); simp only; omega, ?_⟩
  · intro i hi j hj q
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    exact pinj i (by omega) j (by omega) q
  intro t ht
  have rk := rank _ (le t ht.le)
  change d ≤ (B.filter (A (p (s t))) \ X).card
  by_cases small : s t < ℓ
  · obtain ⟨q, qt, paid⟩ := (ok (p (s t)) (by omega)).2
    have F := few t ht small
    set I := (Ico q (s t)) with hI
    have sub : supply R f q (p (s t)) ⊆ (B.filter (A (p (s t))) \ X) ∪
        (I.image p ∪ ((Ioc t ℓ).filter (fun j => R (p (s t)) (p (s j)))).image (fun j => p (s j))) := by
      intro z hz
      obtain ⟨-, a, r⟩ := mem_filter.mp hz
      by_cases zX : z ∈ X
      · refine mem_union_right _ ?_
        obtain ⟨j, hj, rfl⟩ := mem_image.mp zX
        have hj := mem_range.mp hj
        have rj := rank _ (le j (by omega))
        rcases lt_trichotomy j t with l | l | l
        · exact mem_union_left _ (mem_image_of_mem _ (mem_Ico.mpr ⟨by omega, h.mono _ _ l ht.le⟩))
        · subst l
          exact (irr _ a).elim
        · exact mem_union_right _ (mem_image.mpr
            ⟨j, mem_filter.mpr ⟨mem_Ioc.mpr ⟨l, by omega⟩, a⟩, rfl⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(RA _ _ a).2, (RA _ _ a).1⟩, zX⟩)
    have c1 := card_le_card sub
    have c2 := card_union_le (B.filter (A (p (s t))) \ X)
      (I.image p ∪ ((Ioc t ℓ).filter (fun j => R (p (s t)) (p (s j)))).image (fun j => p (s j)))
    have c3 := card_union_le (I.image p)
      (((Ioc t ℓ).filter (fun j => R (p (s t)) (p (s j)))).image (fun j => p (s j)))
    have c4 := card_image_le (s := I) (f := p)
    have c5 := card_image_le (s := (Ioc t ℓ).filter (fun j => R (p (s t)) (p (s j))))
      (f := fun j => p (s j))
    rw [hI, Nat.card_Ico, ← hI] at c4
    omega
  · have lt : s t < n := by
      rw [← h.top]
      exact h.mono _ _ ht le_rfl
    have := rich (p (s t)) (by omega) (by omega)
    refine room (x := p (s t)) (m := ℓ) (mem_image_of_mem _ (mem_range.mpr (by omega))) ?_ Xc (by omega)
    exact fun h => irrA _ (mem_filter.mp h).2

omit [Fintype V] in
/-- List colouring of `Y` over a coloured remainder `D`. -/
theorem «over» (o : ∀ x y, A x y → ¬ A y x) {D Y : Finset V} {M t s : ℕ}
    (hM : 2 * t + s < M) (base : Col A D M)
    (thin : ∀ x ∈ Y, (Y.filter (fun y => A y x)).card + (D.filter (fun y => A y x)).card ≤ t)
    (outs : ∀ x ∈ Y, (D.filter (A x)).card ≤ s) : Col A (D ∪ Y) M := by
  obtain ⟨φ, lt, pr⟩ := base
  have M0 : 0 < M := by omega
  let ψ : V → Fin M := fun x => if h : φ x < M then ⟨φ x, h⟩ else ⟨0, M0⟩
  have ψD : ∀ x ∈ D, (ψ x).val = φ x := fun x hx => by simp only [ψ, dif_pos (lt x hx)]
  let G := fromRel A
  let L : V → Finset (Fin M) := fun x =>
    univ \ ((D.filter (fun y => A y x)).image ψ ∪ (D.filter (A x)).image ψ)
  have Lc : ∀ x, M ≤ (L x).card + (D.filter (fun y => A y x)).card + (D.filter (A x)).card := by
    intro x
    have h1 := le_card_sdiff ((D.filter (fun y => A y x)).image ψ ∪ (D.filter (A x)).image ψ)
      (univ : Finset (Fin M))
    have h2 := card_union_le ((D.filter (fun y => A y x)).image ψ) ((D.filter (A x)).image ψ)
    have h3 := card_image_le (s := D.filter (fun y => A y x)) (f := ψ)
    have h4 := card_image_le (s := D.filter (A x)) (f := ψ)
    rw [card_univ, Fintype.card_fin] at h1
    change M - _ ≤ (L x).card at h1
    omega
  obtain ⟨χ, mem, prop⟩ := listColor G M0 L Y (by
    intro U hU ne
    by_contra! none
    have e := sum_degrees A o U
    have e2 := dbl A U
    have s1 : ∑ v ∈ U, (L v).card ≤ ∑ v ∈ U, (U.filter (G.Adj v)).card := sum_le_sum none
    have s2 : ∑ v ∈ U, 2 * (U.filter (fun y => A y v)).card < ∑ v ∈ U, (L v).card := by
      refine sum_lt_sum_of_nonempty ne (fun v hv => ?_)
      have a1 := Lc v
      have a2 := thin v (hU hv)
      have a3 := outs v (hU hv)
      have a4 := card_le_card (filter_subset_filter (fun y => A y v) hU)
      omega
    rw [← Finset.mul_sum, ← e2] at s2
    have e' : ∑ v ∈ U, (U.filter (G.Adj v)).card = 2 * ∑ v ∈ U, (U.filter (A v)).card := e
    omega)
  refine ⟨fun x => if x ∈ Y then (χ x).val else φ x, ?_, ?_⟩
  · intro x hx
    dsimp only
    split_ifs with h
    · exact (χ x).2
    · exact lt x ((mem_union.mp hx).resolve_right h)
  · intro x hx y hy a e
    have xy : x ≠ y := by
      rintro rfl
      exact o _ _ a a
    dsimp only at e
    split_ifs at e with h h' h'
    · exact prop x h y h' ((fromRel_adj _ _ _).mpr ⟨xy, .inl a⟩) (Fin.ext e)
    · have yD := (mem_union.mp hy).resolve_right h'
      refine (mem_sdiff.mp (mem x h)).2 (mem_union_right _ (mem_image.mpr
        ⟨y, mem_filter.mpr ⟨yD, a⟩, Fin.ext ?_⟩))
      rw [ψD y yD, e]
    · have xD := (mem_union.mp hx).resolve_right h
      refine (mem_sdiff.mp (mem y h')).2 (mem_union_left _ (mem_image.mpr
        ⟨x, mem_filter.mpr ⟨xD, a⟩, Fin.ext ?_⟩))
      rw [ψD x xD, e]
    · exact pr x ((mem_union.mp hx).resolve_right h) y ((mem_union.mp hy).resolve_right h') a e

omit [Fintype V] in
theorem degen (o : ∀ x y, A x y → ¬ A y x) {S : Finset V} {t : ℕ}
    (thin : ∀ x ∈ S, (S.filter (fun y => A y x)).card ≤ t) : Col A S (2 * t + 1) := by
  have := «over» (A := A) o (D := ∅) (Y := S) (M := 2 * t + 1) (t := t) (s := 0)
    (by omega) ⟨fun _ => 0, by simp, by simp⟩ (by simpa using thin) (by simp)
  simpa using this

/-- Main theorem, relational form. -/
theorem midRel (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (hg : 1 ≤ g)
    (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) (h1 : ℓ + g ≤ c + 1) (h2 : 3 * ℓ + 2 * g ≤ 2 * b + 4)
    (S : Finset V) (high : ¬ Col A S (2 * (ℓ + 1 + c + b + g) - 3)) : Has A c π σ := by
  obtain ⟨B, -, -, bad, deg⟩ := crit o high
  by_contra no
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  -- moderate in-degree
  obtain ⟨M, hM⟩ : ∃ M : Finset V, ∀ x, x ∈ M ↔ x ∈ B ∧
      ℓ + g - 1 ≤ (B.filter (fun y => A y x)).card ∧
      (B.filter (fun y => A y x)).card < ℓ + c + b + g :=
    ⟨B.filter (fun x => ℓ + g - 1 ≤ (B.filter (fun y => A y x)).card ∧
      (B.filter (fun y => A y x)).card < ℓ + c + b + g), fun x => by simp⟩
  have Mout : ∀ x ∈ M, ℓ + c + b + g ≤ (B.filter (A x)).card := by
    intro x hx
    obtain ⟨xB, h, h'⟩ := (hM x).mp hx
    have := deg x xB
    omega
  obtain ⟨Y, hY⟩ : ∃ Y : Finset V, ∀ x, x ∈ Y ↔ ∃ Q, Path A M (ℓ + 1) Q ∧ Q ℓ = x :=
    ⟨M.filter (fun x => ∃ Q, Path A M (ℓ + 1) Q ∧ Q ℓ = x), fun x => by
      constructor
      · exact fun h => (mem_filter.mp h).2
      · rintro ⟨Q, q, rfl⟩
        exact mem_filter.mpr ⟨q.2.1 _ (by omega), Q, q, rfl⟩⟩
  have YM : ∀ x ∈ Y, x ∈ M := by
    intro x hx
    obtain ⟨Q, q, rfl⟩ := (hY x).mp hx
    exact q.2.1 _ (by omega)
  have Ythin : ∀ x ∈ Y, (B.filter (fun y => A y x)).card ≤ ℓ + g + c - 1 := by
    intro x hx
    obtain ⟨Q, q, rfl⟩ := (hY x).mp hx
    by_contra h
    exact no (buildThin (B := B) o π σ q.1 (fun i hi => q.2.2 i (by omega))
      (fun i hi => ((hM _).mp (q.2.1 i (by omega))).2.1) (fun i hi => Mout _ (q.2.1 i (by omega)))
      (by omega))
  set D := B.filter (fun x => ℓ + g - 1 ≤ (B.filter (fun y => A y x)).card ∧ x ∉ Y) with hD
  have DB : D ⊆ B := filter_subset _ _
  have Yout : ∀ x ∈ Y, (D.filter (A x)).card ≤ ℓ - 1 := by
    intro x hx
    obtain ⟨Q, q, rfl⟩ := (hY x).mp hx
    have sub : D.filter (A (Q ℓ)) ⊆ (range (ℓ - 1)).image Q := by
      intro y hy
      obtain ⟨yD, a⟩ := mem_filter.mp hy
      obtain ⟨yB, yin, yY⟩ := mem_filter.mp yD
      by_contra out
      have off : ∀ i ≤ ℓ, Q i ≠ y := by
        intro i hi e
        by_cases s1 : i < ℓ - 1
        · exact out (e ▸ mem_img s1)
        by_cases s2 : i = ℓ
        · subst s2
          exact irr _ (e ▸ a)
        · have s3 : i + 1 = ℓ := by omega
          have := q.2.2 i (by omega)
          rw [s3, e] at this
          exact o _ _ a this
      let Q' : ℕ → V := fun i => if i < ℓ then Q (i + 1) else y
      have qi : Set.InjOn Q' (range (ℓ + 1) : Set ℕ) := by
        intro i hi j hj e
        have hi := mem_range.mp hi
        have hj := mem_range.mp hj
        simp only [Q'] at e
        split_ifs at e with x1 x2 x2
        · have := q.1 (by simp; omega) (by simp; omega) e
          omega
        · exact (off _ (by omega) e).elim
        · exact (off _ (by omega) e.symm).elim
        · omega
      have st : ∀ i < ℓ, A (Q' i) (Q' (i + 1)) := by
        intro i hi
        simp only [Q', if_pos hi]
        split_ifs with x1
        · exact q.2.2 _ (by omega)
        · rw [show i + 1 = ℓ by omega]
          exact a
      have front : ∀ i < ℓ, Q' i ∈ M := by
        intro i hi
        simp only [Q', if_pos hi]
        exact q.2.1 _ (by omega)
      have fin : Q' ℓ = y := by simp [Q']
      by_cases yr : (B.filter (fun z => A z y)).card < ℓ + c + b + g
      · refine yY ((hY y).mpr ⟨Q', ⟨qi, fun i hi => ?_, fun i hi => st i (by omega)⟩, fin⟩)
        by_cases s1 : i < ℓ
        · exact front i s1
        · rw [show i = ℓ by omega, fin]
          exact (hM y).mpr ⟨yB, yin, yr⟩
      · exact no (buildThin (B := B) o π σ qi st (fun i hi => ((hM _).mp (front i hi)).2.1)
          (fun i hi => Mout _ (front i hi)) (by rw [fin]; omega))
    have h1 := card_le_card sub
    have h2 := card_image_le (s := range (ℓ - 1)) (f := Q)
    rw [card_range] at h2
    omega
  -- ranks on `D`
  obtain ⟨R, hR⟩ : ∃ R : V → V → Prop, ∀ x y, R x y ↔ A x y ∧ x ∈ D ∧ y ∈ D := ⟨_, fun _ _ => Iff.rfl⟩
  have oR : ∀ x y, R x y → ¬ R y x := fun x y h h' => o _ _ ((hR _ _).mp h).1 ((hR _ _).mp h').1
  obtain ⟨f, bound, top⟩ := chooseTop R (ℓ + 1 + (b + g)) (2 * ℓ + 1)
  have pos : ∀ x, 0 < f x → x ∈ D := by
    intro x hx
    by_contra out
    obtain ⟨pre, q, qt, paid⟩ := top.1 x hx
    have : supply R f q x = ∅ := by
      ext z
      simp [supply, hR, out]
    rw [this, card_empty] at paid
    obtain ⟨y, yx, -⟩ := pre (by omega)
    exact out ((hR _ _).mp yx).2.2
  have cap : ∀ n, ∀ x, f x = n → ℓ < f x → x ∈ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx big
      have xD := pos x (by omega)
      obtain ⟨xB, xin, xY⟩ := mem_filter.mp xD
      rw [hM]
      refine ⟨xB, xin, ?_⟩
      by_contra rich
      obtain ⟨Q, qi, ql, st, qp, free⟩ := chain (A := A) (B := B) irr
        (fun x y h => ⟨((hR _ _).mp h).1, DB ((hR _ _).mp h).2.2⟩) top.1 big (fun y h1 h2 => by
          have := Mout y (ih (f y) (by omega) y rfl h1)
          omega)
      refine no (buildRich (B := B) o π σ qi (fun i hi => ((hR _ _).mp (st i hi)).1)
        (fun i hi => (mem_filter.mp (pos _ (qp i hi.le))).2.1) free (by rw [ql]; omega))
  have low : ∀ x, f x < 2 * ℓ + 1 := by
    intro x
    by_contra h
    have e : f x = 2 * ℓ + 1 := by have := bound x; omega
    obtain ⟨p, last, rank, step⟩ := traceRanks top.1 (2 * ℓ) x e
    refine (mem_filter.mp (pos x (by omega))).2.2 ((hY x).mpr
      ⟨fun i => p (i + ℓ), ⟨?_, ?_, ?_⟩, by simp only; rw [← two_mul]; exact last⟩)
    · intro i hi j hj q
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      have := congrArg f q
      rw [rank _ (by omega), rank _ (by omega)] at this
      omega
    · intro i hi
      have r := rank (i + ℓ) (by omega)
      exact cap _ (p (i + ℓ)) rfl (by omega)
    · intro i hi
      have := step (i + ℓ) (by omega)
      rw [show i + ℓ + 1 = i + 1 + ℓ by omega] at this
      exact ((hR _ _).mp this).1
  obtain ⟨color, proper⟩ := paint oR (show 2 ≤ ℓ + 1 + (b + g) by omega) (by omega) top low
  have colD : Col A D (2 * b + 2 * c + 2) := by
    refine monoCol (m := 2 * (ℓ + 1 + (b + g)) - 3) ⟨fun x => (color x).val, fun x _ => (color x).2, ?_⟩
      (by omega)
    intro x hx y hy a q
    refine proper x y ?_ (Fin.ext q)
    rw [fromRel_adj]
    exact ⟨by rintro rfl; exact o _ _ a a, .inl ((hR _ _).mpr ⟨a, hx, hy⟩)⟩
  have dis : Disjoint D Y := disjoint_left.mpr fun x h h' => (mem_filter.mp h).2.2 h'
  have YB : Y ⊆ B := fun x hx => ((hM x).mp (YM x hx)).1
  have colDY : Col A (D ∪ Y) (2 * b + 2 * c + 2) := by
    refine «over» o (t := ℓ + g + c - 1) (s := ℓ - 1) (by omega) colD ?_ Yout
    intro x hx
    have h := Ythin x hx
    rw [add_comm, ← card_union_of_disjoint (disjoint_filter_filter dis), ← filter_union]
    exact (card_le_card (filter_subset_filter _ (union_subset DB YB))).trans h
  have colP : Col A (B.filter (fun x => ¬ ℓ + g - 1 ≤ (B.filter (fun y => A y x)).card))
      (2 * (ℓ + g - 2) + 1) := by
    refine degen o (fun x hx => ?_)
    have h := (mem_filter.mp hx).2
    have := card_le_card (filter_subset_filter (fun y => A y x)
      (filter_subset (fun x => ¬ ℓ + g - 1 ≤ (B.filter (fun y => A y x)).card) B))
    omega
  have same : B.filter (fun x => ℓ + g - 1 ≤ (B.filter (fun y => A y x)).card) = D ∪ Y := by
    ext x
    constructor
    · intro h
      obtain ⟨xB, xi⟩ := mem_filter.mp h
      by_cases xY : x ∈ Y
      · exact mem_union_right _ xY
      · exact mem_union_left _ (mem_filter.mpr ⟨xB, xi, xY⟩)
    · intro h
      rcases mem_union.mp h with h | h
      · exact mem_filter.mpr ⟨DB h, (mem_filter.mp h).2.1⟩
      · exact mem_filter.mpr ⟨YB h, ((hM x).mp (YM x h)).2.1⟩
  rw [← same] at colDY
  exact bad (monoCol (glue (p := fun x => ℓ + g - 1 ≤ (B.filter (fun y => A y x)).card) colDY colP)
    (by omega))
end ranks
end CLBurrMid

end
section

/-! # CL-BURR-R22, official form: `IsOrientedTree` and `ContainsSubdigraph` on `Fin k`. -/
namespace CLBurrMid
open Finset SimpleGraph CLBurrThree
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {ℓ c b g : ℕ}

def tree (c : ℕ) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) : Digraph (Vert ℓ c b g) := ⟨Arc π σ⟩

theorem size : Fintype.card (Vert ℓ c b g) = ℓ + 1 + c + b + g := by
  simp [Vert]
  omega

def par (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) : Vert ℓ c b g → Vert ℓ c b g
  | .inl (.inl i) => if h : i.val + 1 < ℓ then .inl (.inl ⟨i.val + 1, h⟩) else .inl (.inr ())
  | .inl (.inr _) => .inl (.inr ())
  | .inr (.inl _) => .inl (.inr ())
  | .inr (.inr (.inl j)) => .inl (.inl (π j))
  | .inr (.inr (.inr j)) => .inl (.inl (σ j))

theorem par_adj (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) (x : Vert ℓ c b g) (h : x ≠ .inl (.inr ())) :
    Arc π σ x (par π σ x) ∨ Arc π σ (par π σ x) x := by
  rcases x with (i | u) | (i | (j | j))
  · left
    simp only [par]
    split_ifs with q
    · rfl
    · show i.val + 1 = ℓ
      omega
  · exact (h rfl).elim
  · exact .inl trivial
  · exact .inr rfl
  · exact .inl rfl

theorem adj_par (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) (x y : Vert ℓ c b g) (h : Arc π σ x y) :
    (x ≠ .inl (.inr ()) ∧ y = par π σ x) ∨ (y ≠ .inl (.inr ()) ∧ x = par π σ y) := by
  rcases x with (i | u) | (i | (i | i)) <;> rcases y with (j | v) | (j | (j | j)) <;>
    first
    | exact False.elim h
    | skip
  · have h : i.val + 1 = j.val := h
    refine .inl ⟨by simp, ?_⟩
    simp only [par]
    rw [dif_pos (by omega)]
    congr 2
    exact Fin.ext h.symm
  · have h : i.val + 1 = ℓ := h
    refine .inl ⟨by simp, ?_⟩
    simp only [par]
    rw [dif_neg (by omega)]
  · have h : π j = i := h
    exact .inr ⟨by simp, by simp only [par, h]⟩
  · exact .inl ⟨by simp, rfl⟩
  · have h : σ i = j := h
    exact .inl ⟨by simp, by simp only [par, h]⟩

theorem asym (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) (x y : Vert ℓ c b g) (h : Arc π σ x y) :
    ¬ Arc π σ y x := by
  rcases x with (i | u) | (i | (i | i)) <;> rcases y with (j | v) | (j | (j | j)) <;>
    first
    | exact False.elim h
    | (intro h'; exact False.elim h')
    | skip
  have h : i.val + 1 = j.val := h
  intro h'
  have h' : j.val + 1 = i.val := h'
  omega

theorem ne_of_adj (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) (x y : Vert ℓ c b g) (h : Arc π σ x y) :
    x ≠ y := by
  rintro rfl
  exact asym π σ _ _ h h

theorem reach (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) (x : Vert ℓ c b g) :
    (fromRel (tree c π σ).Adj).Reachable x (.inl (.inr ())) := by
  have go : ∀ x : Vert ℓ c b g, x ≠ .inl (.inr ()) →
      (fromRel (tree c π σ).Adj).Reachable x (par π σ x) := by
    intro x hx
    apply SimpleGraph.Adj.reachable
    rw [fromRel_adj]
    have := par_adj π σ x hx
    refine ⟨?_, this⟩
    rcases this with a | a
    · exact ne_of_adj π σ _ _ a
    · exact (ne_of_adj π σ _ _ a).symm
  have spine : ∀ n, ∀ i : Fin ℓ, ℓ ≤ i.val + 1 + n →
      (fromRel (tree c π σ).Adj).Reachable (.inl (.inl i)) (.inl (.inr ())) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have h := go (.inl (.inl i)) (by simp)
      simp only [par] at h
      rwa [dif_neg (by omega)] at h
    | succ n ih =>
      intro i hi
      have h := go (.inl (.inl i)) (by simp)
      simp only [par] at h
      split_ifs at h with q
      · exact h.trans (ih _ (by simp only; omega))
      · exact h
  rcases x with (i | u) | (i | (j | j))
  · exact spine ℓ i (by omega)
  · exact .refl _
  · exact go (.inr (.inl i)) (by simp)
  · exact (go (.inr (.inr (.inl j))) (by simp)).trans (spine ℓ (π j) (by omega))
  · exact (go (.inr (.inr (.inr j))) (by simp)).trans (spine ℓ (σ j) (by omega))

theorem isOrientedTree (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) : IsOrientedTree (tree c π σ) := by
  refine ⟨asym π σ, SupTree.tree_of_parent (.inl (.inr ())) (par π σ) ?_ ?_⟩
  · have : Nonempty (Vert ℓ c b g) := ⟨.inl (.inr ())⟩
    exact ⟨fun x y => (reach π σ x).trans (reach π σ y).symm⟩
  · intro x y h
    rcases ((fromRel_adj _ _ _).mp h).2 with a | a
    · exact adj_par π σ x y a
    · exact (adj_par π σ y x a).symm

theorem midTree (hℓ : 1 ≤ ℓ) (hg : 1 ≤ g) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ)
    (h1 : ℓ + g ≤ c + 1) (h2 : 3 * ℓ + 2 * g ≤ 2 * b + 4) (V : Type) [Fintype V] (D : Digraph V)
    (chi : ((2 * Fintype.card (Vert ℓ c b g) - 2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (tree c π σ) := by
  rw [size] at chi
  let n := Fintype.equivFin V
  obtain ⟨A, hA⟩ : ∃ A : V → V → Prop, ∀ x y, A x y ↔ D.Adj x y ∧ x ≠ y ∧ (D.Adj y x → n x < n y) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have o : ∀ x y, A x y → ¬ A y x := by
    intro x y h h'
    obtain ⟨a, -, u⟩ := (hA _ _).mp h
    obtain ⟨a', -, u'⟩ := (hA _ _).mp h'
    exact lt_asymm (u a') (u' a)
  have high : ¬ Col A univ (2 * (ℓ + 1 + c + b + g) - 3) := by
    rintro ⟨f, lt, pr⟩
    have one : ∀ x y, x ≠ y → D.Adj x y → f x ≠ f y := by
      intro x y ne a
      by_cases back : D.Adj y x
      · rcases lt_trichotomy (n x) (n y) with q | q | q
        · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun _ => q⟩)
        · exact (ne (n.injective q)).elim
        · exact (pr y (mem_univ _) x (mem_univ _) ((hA _ _).mpr ⟨back, ne.symm, fun _ => q⟩)).symm
      · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun h => (back h).elim⟩)
    have col : (fromRel D.Adj).Colorable (2 * (ℓ + 1 + c + b + g) - 3) :=
      ⟨Coloring.mk (fun x => ⟨f x, lt x (mem_univ _)⟩) (by
        intro x y a e
        obtain ⟨ne, a⟩ := (fromRel_adj _ _ _).mp a
        have e := congrArg Fin.val e
        rcases a with a | a
        · exact one x y ne a e
        · exact one y x ne.symm a e.symm)⟩
    have le := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
    have : 2 * (ℓ + 1 + c + b + g) - 2 ≤ 2 * (ℓ + 1 + c + b + g) - 3 := by exact_mod_cast le
    omega
  obtain ⟨f, inj, hf⟩ := midRel o hℓ hg π σ h1 h2 univ high
  exact ⟨f, inj, fun x y h => ((hA _ _).mp (hf x y h)).1⟩

/-- Burr's bound, official definitions, for every copy `T` of the tree on `Fin k`. -/
theorem midFin (hℓ : 1 ≤ ℓ) (hg : 1 ≤ g) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ)
    (h1 : ℓ + g ≤ c + 1) (h2 : 3 * ℓ + 2 * g ≤ 2 * b + 4)
    (k : ℕ) (T : Digraph (Fin k)) (φ : Vert ℓ c b g ≃ Fin k)
    (iso : ∀ x y, (tree c π σ).Adj x y ↔ T.Adj (φ x) (φ y)) :
    k = ℓ + 1 + c + b + g ∧ IsOrientedTree T ∧ ∀ (V : Type) [Fintype V] (D : Digraph V),
      ((2 * k - 2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber → ContainsSubdigraph D T := by
  have hk : Fintype.card (Vert ℓ c b g) = k := by simpa using Fintype.card_congr φ
  refine ⟨hk ▸ size, ⟨?_, ?_⟩, ?_⟩
  · intro x y h h'
    rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, ← iso] at h h'
    exact asym π σ _ _ h h'
  · have e : fromRel (tree c π σ).Adj ≃g fromRel T.Adj :=
      { toEquiv := φ
        map_rel_iff' := by
          intro x y
          simp only [fromRel_adj, iso, ne_eq, EmbeddingLike.apply_eq_iff_eq] }
    exact e.isTree_iff.mp (isOrientedTree π σ).2
  · intro V _ D chi
    rw [← hk] at chi
    obtain ⟨f, inj, hf⟩ := midTree hℓ hg π σ h1 h2 V D chi
    refine ⟨f ∘ φ.symm, inj.comp φ.symm.injective, ?_⟩
    intro x y h
    apply hf
    rw [iso]
    simpa using h
end CLBurrMid

end

end

section
open BurrFamilyTools
/-!
## A second critical subgraph removes the path-length loss in the list bound
By Rafael Jerônimo de Lima e Silva with Codex, adapting Claude's R22 proof.
Keep all leaf supplies in B but close path shifts inside a critical D.
-/
namespace CLBurrMid
open Finset SimpleGraph CLBurrThree CLBurrFam CLBurrPath SupAll
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {ℓ c b g : ℕ}
section
variable {V : Type} [Fintype V] {A : V → V → Prop}
theorem midRelCore (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (hg : 1 ≤ g)
    (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) (h1 : ℓ + g ≤ c + 1) (h2 : ℓ + g ≤ b + 1)
    (S : Finset V) (high : ¬ Col A S (2 * (ℓ + 1 + c + b + g) - 3)) : Has A c π σ := by
  obtain ⟨B, -, -, bad, deg⟩ := crit o high
  by_contra no
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  -- moderate in-degree
  obtain ⟨M, hM⟩ : ∃ M : Finset V, ∀ x, x ∈ M ↔ x ∈ B ∧
      ℓ + g - 1 ≤ (B.filter (fun y => A y x)).card ∧
      (B.filter (fun y => A y x)).card < ℓ + c + b + g :=
    ⟨B.filter (fun x => ℓ + g - 1 ≤ (B.filter (fun y => A y x)).card ∧
      (B.filter (fun y => A y x)).card < ℓ + c + b + g), fun x => by simp⟩
  have Mout : ∀ x ∈ M, ℓ + c + b + g ≤ (B.filter (A x)).card := by
    intro x hx
    obtain ⟨xB, h, h'⟩ := (hM x).mp hx
    have := deg x xB
    omega
  have colP : Col A (B.filter (fun x => ¬ ℓ + g - 1 ≤ (B.filter (fun y => A y x)).card))
      (2 * (ℓ + g - 2) + 1) := by
    refine degen o (fun x hx => ?_)
    have h := (mem_filter.mp hx).2
    have := card_le_card (filter_subset_filter (fun y => A y x)
      (filter_subset (fun x => ¬ ℓ + g - 1 ≤ (B.filter (fun y => A y x)).card) B))
    omega

  let L := B.filter (fun x => ℓ + g - 1 ≤ (B.filter (fun y => A y x)).card)
  have hard : ¬ Col A L (2 * b + 2 * c + 2) := by
    intro col
    exact bad (monoCol (glue (p := fun x => ℓ + g - 1 ≤ (B.filter (fun y => A y x)).card)
      col colP) (by omega))
  obtain ⟨D,ds,_,nd,dd⟩ := crit o hard
  have DB : D ⊆ B := ds.trans (filter_subset _ _)
  have MD : ¬ ∃ Q, Path A (D ∩ M) (ℓ + 1) Q := by
    apply closedEnds (B := D) (s := 0) (by omega) inter_subset_left
    · intro x hx
      obtain ⟨xd,xm⟩ := mem_inter.mp hx
      have v := ((hM x).mp xm).2.2
      have i := card_le_card (filter_subset_filter (fun y => A y x) DB)
      have := dd x xd
      omega
    intro P p
    refine ⟨∅,by simp,?_⟩
    intro e ed a fresh _
    obtain ⟨Q,q,last,front⟩ := slidePath (by omega)
      (show Path A D (ℓ + 1) P from ⟨p.1,fun i h => (mem_inter.mp (p.2.1 i h)).1,p.2.2⟩)
      ed fresh a
    have qm : ∀ i < ℓ, Q i ∈ M := fun i hi => by
      rw [front i (by omega)]
      exact (mem_inter.mp (p.2.1 _ (by omega))).2
    have thin : (B.filter (fun y => A y e)).card < ℓ + g + c := by
      by_contra! rich
      refine no (buildThin (B := B) o π σ q.1 (fun i hi => q.2.2 i (by omega))
        (fun i hi => ((hM _).mp (qm i hi)).2.1) (fun i hi => Mout _ (qm i hi)) ?_)
      rw [show ℓ = ℓ+1-1 by omega, last]
      exact rich
    have i := card_le_card (filter_subset_filter (fun y => A y e) DB)
    have := dd e ed
    exact ⟨mem_inter.mpr ⟨ed,(hM e).mpr ⟨DB ed,(mem_filter.mp (ds ed)).2,by omega⟩⟩,by omega⟩
  obtain ⟨R, hR⟩ : ∃ R : V → V → Prop, ∀ x y, R x y ↔ A x y ∧ x ∈ D ∧ y ∈ D := ⟨_, fun _ _ => Iff.rfl⟩
  have oR : ∀ x y, R x y → ¬ R y x := fun x y h h' => o _ _ ((hR _ _).mp h).1 ((hR _ _).mp h').1
  obtain ⟨f, bound, top⟩ := chooseTop R (ℓ + 1 + (b + g)) (2 * ℓ + 1)
  have pos : ∀ x, 0 < f x → x ∈ D := by
    intro x hx
    by_contra out
    obtain ⟨pre, q, qt, paid⟩ := top.1 x hx
    have : supply R f q x = ∅ := by
      ext z
      simp [supply, hR, out]
    rw [this, card_empty] at paid
    obtain ⟨y, yx, -⟩ := pre (by omega)
    exact out ((hR _ _).mp yx).2.2
  have cap : ∀ n, ∀ x, f x = n → ℓ < f x → x ∈ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx big
      have xD := pos x (by omega)
      obtain ⟨xB, xin⟩ := mem_filter.mp (ds xD)
      rw [hM]
      refine ⟨xB, xin, ?_⟩
      by_contra rich
      obtain ⟨Q, qi, ql, st, qp, free⟩ := chain (A := A) (B := B) irr
        (fun x y h => ⟨((hR _ _).mp h).1, DB ((hR _ _).mp h).2.2⟩) top.1 big (fun y h1 h2 => by
          have := Mout y (ih (f y) (by omega) y rfl h1)
          omega)
      refine no (buildRich (B := B) o π σ qi (fun i hi => ((hR _ _).mp (st i hi)).1)
        (fun i hi => (mem_filter.mp (ds (pos _ (qp i hi.le)))).2) free (by rw [ql]; omega))
  have low : ∀ x, f x < 2 * ℓ + 1 := by
    intro x
    by_contra h
    have e : f x = 2 * ℓ + 1 := by have := bound x; omega
    obtain ⟨p, last, rank, step⟩ := traceRanks top.1 (2 * ℓ) x e
    refine MD
      ⟨fun i => p (i + ℓ), ?_, ?_, ?_⟩
    · intro i hi j hj q
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      have := congrArg f q
      rw [rank _ (by omega), rank _ (by omega)] at this
      omega
    · intro i hi
      have r := rank (i + ℓ) (by omega)
      exact mem_inter.mpr ⟨pos (p (i + ℓ)) (by omega),cap _ (p (i + ℓ)) rfl (by omega)⟩
    · intro i hi
      have := step (i + ℓ) (by omega)
      rw [show i + ℓ + 1 = i + 1 + ℓ by omega] at this
      exact ((hR _ _).mp this).1
  obtain ⟨color, proper⟩ := paint oR (show 2 ≤ ℓ + 1 + (b + g) by omega) (by omega) top low
  have colD : Col A D (2 * b + 2 * c + 2) := by
    refine monoCol (m := 2 * (ℓ + 1 + (b + g)) - 3) ⟨fun x => (color x).val, fun x _ => (color x).2, ?_⟩
      (by omega)
    intro x hx y hy a q
    refine proper x y ?_ (Fin.ext q)
    rw [fromRel_adj]
    exact ⟨by rintro rfl; exact o _ _ a a, .inl ((hR _ _).mpr ⟨a, hx, hy⟩)⟩
  exact nd colD
end
theorem midTreeCore (hℓ : 1 ≤ ℓ) (hg : 1 ≤ g) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ)
    (h1 : ℓ + g ≤ c + 1) (h2 : ℓ + g ≤ b + 1) (V : Type) [Fintype V] (D : Digraph V)
    (chi : ((2 * Fintype.card (Vert ℓ c b g) - 2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (tree c π σ) := by
  rw [size] at chi
  let n := Fintype.equivFin V
  obtain ⟨A, hA⟩ : ∃ A : V → V → Prop, ∀ x y, A x y ↔ D.Adj x y ∧ x ≠ y ∧ (D.Adj y x → n x < n y) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have o : ∀ x y, A x y → ¬ A y x := by
    intro x y h h'
    obtain ⟨a, -, u⟩ := (hA _ _).mp h
    obtain ⟨a', -, u'⟩ := (hA _ _).mp h'
    exact lt_asymm (u a') (u' a)
  have high : ¬ Col A univ (2 * (ℓ + 1 + c + b + g) - 3) := by
    rintro ⟨f, lt, pr⟩
    have one : ∀ x y, x ≠ y → D.Adj x y → f x ≠ f y := by
      intro x y ne a
      by_cases back : D.Adj y x
      · rcases lt_trichotomy (n x) (n y) with q | q | q
        · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun _ => q⟩)
        · exact (ne (n.injective q)).elim
        · exact (pr y (mem_univ _) x (mem_univ _) ((hA _ _).mpr ⟨back, ne.symm, fun _ => q⟩)).symm
      · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun h => (back h).elim⟩)
    have col : (fromRel D.Adj).Colorable (2 * (ℓ + 1 + c + b + g) - 3) :=
      ⟨Coloring.mk (fun x => ⟨f x, lt x (mem_univ _)⟩) (by
        intro x y a e
        obtain ⟨ne, a⟩ := (fromRel_adj _ _ _).mp a
        have e := congrArg Fin.val e
        rcases a with a | a
        · exact one x y ne a e
        · exact one y x ne.symm a e.symm)⟩
    have le := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
    have : 2 * (ℓ + 1 + c + b + g) - 2 ≤ 2 * (ℓ + 1 + c + b + g) - 3 := by exact_mod_cast le
    omega
  obtain ⟨f, inj, hf⟩ := midRelCore o hℓ hg π σ h1 h2 univ high
  exact ⟨f, inj, fun x y h => ((hA _ _).mp (hf x y h)).1⟩

/-- Burr's bound, official definitions, for every copy `T` of the tree on `Fin k`. -/
theorem midFinCore (hℓ : 1 ≤ ℓ) (hg : 1 ≤ g) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ)
    (h1 : ℓ + g ≤ c + 1) (h2 : ℓ + g ≤ b + 1)
    (k : ℕ) (T : Digraph (Fin k)) (φ : Vert ℓ c b g ≃ Fin k)
    (iso : ∀ x y, (tree c π σ).Adj x y ↔ T.Adj (φ x) (φ y)) :
    k = ℓ + 1 + c + b + g ∧ IsOrientedTree T ∧ ∀ (V : Type) [Fintype V] (D : Digraph V),
      ((2 * k - 2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber → ContainsSubdigraph D T := by
  have hk : Fintype.card (Vert ℓ c b g) = k := by simpa using Fintype.card_congr φ
  refine ⟨hk ▸ size, ⟨?_, ?_⟩, ?_⟩
  · intro x y h h'
    rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, ← iso] at h h'
    exact asym π σ _ _ h h'
  · have e : fromRel (tree c π σ).Adj ≃g fromRel T.Adj :=
      { toEquiv := φ
        map_rel_iff' := by
          intro x y
          simp only [fromRel_adj, iso, ne_eq, EmbeddingLike.apply_eq_iff_eq] }
    exact e.isTree_iff.mp (isOrientedTree π σ).2
  · intro V _ D chi
    rw [← hk] at chi
    obtain ⟨f, inj, hf⟩ := midTreeCore hℓ hg π σ h1 h2 V D chi
    refine ⟨f ∘ φ.symm, inj.comp φ.symm.injective, ?_⟩
    intro x y h
    apply hf
    rw [iso]
    simpa using h
end CLBurrMid

end

/- OB05. Balanced closure and terminal-first reservation, Rafael with Codex. -/
section
open BurrFamilyTools
namespace CLBurrFam
open Finset SimpleGraph CLBurrThree
open scoped Classical
variable {V : Type} {A : V → V → Prop} {B H : Finset V} {ℓ c b : ℕ}

theorem balancedEnds (irr : ∀ x, ¬ A x x) {s : ℕ} (hℓ : 1 ≤ ℓ) (sub : H ⊆ B)
    (rich : ∀ x ∈ H, ℓ + s ≤ (B.filter (A x)).card)
    (bad : ∀ P, Path A H ℓ P → ∃ E : Finset V, E.card ≤ s ∧
      ∀ e ∈ B, A (P (ℓ-1)) e → (∀ i < ℓ, P i ≠ e) → e ∉ E →
       e ∈ H ∧ (B.filter (fun y => A y e)).card + s ≤ (B.filter (A e)).card)
    (finish : ∀ P, Path A H ℓ P →
      (∀ i < ℓ, (B.filter (A (P i))).card ≤ (B.filter (fun y => A y (P i))).card + s) → False) :
    ¬ ∃ P, Path A H ℓ P := by
  intro ex
  let L := fun (P : ℕ → V) (e : V) =>
    e ∈ B ∧ A (P (ℓ-1)) e ∧ (∀ i < ℓ, P i ≠ e) ∧ e ∈ H ∧
    (B.filter (fun y => A y e)).card + s ≤ (B.filter (A e)).card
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
    have last : R (ℓ-1) ∈ (range ℓ).image R ∪ E := mem_union_left _ (mem_img (by omega))
    have cut := card_erase_lt_of_mem last
    obtain ⟨e,m,n⟩ := exists_mem_notMem_of_card_lt_card
      (show (((range ℓ).image R ∪ E).erase (R (ℓ-1))).card < (B.filter (A (R (ℓ-1)))).card by omega)
    obtain ⟨em,a⟩ := mem_filter.mp m
    have n : e ∉ (range ℓ).image R ∪ E := fun mem =>
      n (mem_erase.mpr ⟨fun eq => irr _ (eq ▸ a), mem⟩)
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
  have bounds : ∀ x ∈ U, (U.filter (fun y => A y x)).card ≤ (U.filter (A x)).card ∧
      ((U.filter (fun y => A y x)).card = (U.filter (A x)).card →
        (B.filter (A x)).card ≤ (B.filter (fun y => A y x)).card + s) := by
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

  apply finish P (up p)
  intro i hi
  have m := p.2.1 i hi
  apply (bounds _ m).2
  by_contra neq
  have h := sum_lt_sum (fun x hx => (bounds x hx).1)
    ⟨P i, m, lt_of_le_of_ne (bounds _ m).1 neq⟩
  rw [dbl A U] at h
  exact lt_irrefl _ h

end CLBurrFam
end

section
open BurrFamilyTools
/-!
## A second critical subgraph removes the path-length loss in the list bound
By Rafael Jerônimo de Lima e Silva with Codex, adapting Claude's R22 proof.
Keep all leaf supplies in B but close path shifts inside a critical D.
-/
namespace CLBurrMid
open Finset SimpleGraph CLBurrThree CLBurrFam CLBurrPath SupAll
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {ℓ c b g : ℕ}
section
variable {V : Type} [Fintype V] {A : V → V → Prop}
omit [Fintype V] in
theorem buildEqual {B : Finset V} (hg : 1 ≤ g) (o : ∀ x y, A x y → ¬ A y x) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) {Q : ℕ → V}
    (qi : Set.InjOn Q (range (ℓ + 1) : Set ℕ)) (st : ∀ i < ℓ, A (Q i) (Q (i + 1)))
    (inn : ∀ i < ℓ, ℓ + g + c - 1 ≤ (B.filter (fun y => A y (Q i))).card)
    (big : ∀ i < ℓ, ℓ + c + b + g ≤ (B.filter (A (Q i))).card)
    (rich : ℓ + g + c - 1 ≤ (B.filter (fun y => A y (Q ℓ))).card) : Has A c π σ := by
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  set X := (range (ℓ + 1)).image Q with hX
  have Xc : X.card ≤ ℓ + 1 := Xcard
  obtain ⟨r, ri, hr⟩ := pick (fun _ : Fin c => B.filter (fun y => A y (Q ℓ))) X (by
    intro _
    rw [Fintype.card_fin]
    exact room (x := Q ℓ) (m := ℓ) (mem_img (by omega))
      (fun h => irr _ (mem_filter.mp h).2) Xc (by omega))
  have rsize : (univ.image r).card ≤ c := by
    simpa using card_image_le (s := (univ : Finset (Fin c))) (f := r)
  have xr := card_union_le X (univ.image r)
  obtain ⟨u,ui,hu⟩ := pick (fun j : Fin g => B.filter (fun y => A y (Q (σ j))))
    (X ∪ univ.image r) (by
      intro j
      rw [Fintype.card_fin]
      have s := (σ j).2
      have z := inn _ s
      refine room2 (x := Q (σ j)) (y := Q (σ j + 1)) (m := ℓ + c - 1)
        (mem_union_left _ (mem_img (by omega))) (mem_union_left _ (mem_img (by omega)))
        ?_ ?_ ?_ (by omega) (by omega)
      · intro h
        have := qi (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) h
        omega
      · exact fun h => irr _ (mem_filter.mp h).2
      · exact fun h => o _ _ (st _ s) (mem_filter.mp h).2)
  have Uc : (univ.image u).card ≤ g := by
    simpa using card_image_le (s := (univ : Finset (Fin g))) (f := u)
  have c1 := card_union_le X (univ.image u)
  set Z := (X ∪ univ.image u) ∪ univ.image r with hZ
  have Zc : Z.card ≤ ℓ + c + g + 1 := by
    have h1 := card_union_le (X ∪ univ.image u) (univ.image r)
    have h3 : (univ.image r).card ≤ c := by
      simpa using card_image_le (s := (univ : Finset (Fin c))) (f := r)
    rw [← hZ] at h1
    omega
  obtain ⟨w, wi, hw⟩ := pick (fun j : Fin b => B.filter (A (Q (π j)))) Z (by
    intro j
    rw [Fintype.card_fin]
    have := big _ (π j).2
    refine room (x := Q (π j)) (m := ℓ + c + g) ?_ ?_ Zc (by omega)
    · exact mem_union_left _ (mem_union_left _ (mem_img (by have := (π j).2; omega)))
    · exact fun h => irr _ (mem_filter.mp h).2)
  exact assemble π σ qi st ri wi ui
    (fun j => (hr j).2)
    (fun j h => (hw j).2 (mem_union_left _ (mem_union_left _ h))) (fun j h => (hu j).2 (mem_union_left _ h))
    (fun i j h => (hw j).2 (mem_union_right _ (h ▸ mem_image_of_mem _ (mem_univ i))))
    (fun i j h => (hu j).2 (mem_union_right _ (h.symm ▸ mem_image_of_mem _ (mem_univ i))))
    (fun i j h => (hw i).2 (mem_union_left _ (mem_union_right _ (h ▸ mem_image_of_mem _ (mem_univ j)))))
    (fun j => (mem_filter.mp (hr j).1).2) (fun j => (mem_filter.mp (hw j).1).2) (fun j => (mem_filter.mp (hu j).1).2)

theorem midRelEdge (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (hg : 1 ≤ g)
    (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) (h1 : ℓ + g ≤ c + 1) (h2 : ℓ + g ≤ b + 2)
    (S : Finset V) (high : ¬ Col A S (2 * (ℓ + 1 + c + b + g) - 3)) : Has A c π σ := by
  obtain ⟨B, -, -, bad, deg⟩ := crit o high
  by_contra no
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  -- moderate in-degree
  obtain ⟨M, hM⟩ : ∃ M : Finset V, ∀ x, x ∈ M ↔ x ∈ B ∧
      ℓ + g - 1 ≤ (B.filter (fun y => A y x)).card ∧
      (B.filter (fun y => A y x)).card < ℓ + c + b + g :=
    ⟨B.filter (fun x => ℓ + g - 1 ≤ (B.filter (fun y => A y x)).card ∧
      (B.filter (fun y => A y x)).card < ℓ + c + b + g), fun x => by simp⟩
  have Mout : ∀ x ∈ M, ℓ + c + b + g ≤ (B.filter (A x)).card := by
    intro x hx
    obtain ⟨xB, h, h'⟩ := (hM x).mp hx
    have := deg x xB
    omega
  have colP : Col A (B.filter (fun x => ¬ ℓ + g - 1 ≤ (B.filter (fun y => A y x)).card))
      (2 * (ℓ + g - 2) + 1) := by
    refine degen o (fun x hx => ?_)
    have h := (mem_filter.mp hx).2
    have := card_le_card (filter_subset_filter (fun y => A y x)
      (filter_subset (fun x => ¬ ℓ + g - 1 ≤ (B.filter (fun y => A y x)).card) B))
    omega

  let L := B.filter (fun x => ℓ + g - 1 ≤ (B.filter (fun y => A y x)).card)
  have hard : ¬ Col A L (2 * b + 2 * c + 2) := by
    intro col
    exact bad (monoCol (glue (p := fun x => ℓ + g - 1 ≤ (B.filter (fun y => A y x)).card)
      col colP) (by omega))
  obtain ⟨D,ds,_,nd,dd⟩ := crit o hard
  have DB : D ⊆ B := ds.trans (filter_subset _ _)
  have MD : ¬ ∃ Q, Path A (D ∩ M) (ℓ + 1) Q := by
    refine balancedEnds (B := D) (s := 0) irr (by omega) inter_subset_left ?_ ?_ ?_
    · intro x hx
      obtain ⟨xd,xm⟩ := mem_inter.mp hx
      have v := ((hM x).mp xm).2.2
      have i := card_le_card (filter_subset_filter (fun y => A y x) DB)
      have := dd x xd
      omega
    · intro P p
      refine ⟨∅,by simp,?_⟩
      intro e ed a fresh _
      obtain ⟨Q,q,last,front⟩ := slidePath (by omega)
        (show Path A D (ℓ + 1) P from ⟨p.1,fun i h => (mem_inter.mp (p.2.1 i h)).1,p.2.2⟩)
        ed fresh a
      have qm : ∀ i < ℓ, Q i ∈ M := fun i hi => by
        rw [front i (by omega)]
        exact (mem_inter.mp (p.2.1 _ (by omega))).2
      have thin : (B.filter (fun y => A y e)).card < ℓ + g + c := by
        by_contra! rich
        refine no (buildThin (B := B) o π σ q.1 (fun i hi => q.2.2 i (by omega))
          (fun i hi => ((hM _).mp (qm i hi)).2.1) (fun i hi => Mout _ (qm i hi)) ?_)
        rw [show ℓ = ℓ+1-1 by omega, last]
        exact rich
      have i := card_le_card (filter_subset_filter (fun y => A y e) DB)
      have := dd e ed
      exact ⟨mem_inter.mpr ⟨ed,(hM e).mpr ⟨DB ed,(mem_filter.mp (ds ed)).2,by omega⟩⟩,by omega⟩
    intro P p equal
    have enough (i : ℕ) (hi : i < ℓ + 1) :
        ℓ + g + c - 1 ≤ (B.filter (fun y => A y (P i))).card := by
      have d := dd _ (mem_inter.mp (p.2.1 i hi)).1
      have w := equal i hi
      have m := card_le_card (filter_subset_filter (fun y => A y (P i)) DB)
      omega
    exact no (buildEqual (B := B) hg o π σ p.1 (fun i hi => p.2.2 i (by omega))
      (fun i hi => enough _ (by omega))
      (fun i hi => Mout _ (mem_inter.mp (p.2.1 i (by omega))).2)
      (enough ℓ (by omega)))
  obtain ⟨R, hR⟩ : ∃ R : V → V → Prop, ∀ x y, R x y ↔ A x y ∧ x ∈ D ∧ y ∈ D := ⟨_, fun _ _ => Iff.rfl⟩
  have oR : ∀ x y, R x y → ¬ R y x := fun x y h h' => o _ _ ((hR _ _).mp h).1 ((hR _ _).mp h').1
  obtain ⟨f, bound, top⟩ := chooseTop R (ℓ + 1 + (b + g)) (2 * ℓ + 1)
  have pos : ∀ x, 0 < f x → x ∈ D := by
    intro x hx
    by_contra out
    obtain ⟨pre, q, qt, paid⟩ := top.1 x hx
    have : supply R f q x = ∅ := by
      ext z
      simp [supply, hR, out]
    rw [this, card_empty] at paid
    obtain ⟨y, yx, -⟩ := pre (by omega)
    exact out ((hR _ _).mp yx).2.2
  have cap : ∀ n, ∀ x, f x = n → ℓ < f x → x ∈ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx big
      have xD := pos x (by omega)
      obtain ⟨xB, xin⟩ := mem_filter.mp (ds xD)
      rw [hM]
      refine ⟨xB, xin, ?_⟩
      by_contra rich
      obtain ⟨Q, qi, ql, st, qp, free⟩ := chain (A := A) (B := B) irr
        (fun x y h => ⟨((hR _ _).mp h).1, DB ((hR _ _).mp h).2.2⟩) top.1 big (fun y h1 h2 => by
          have := Mout y (ih (f y) (by omega) y rfl h1)
          omega)
      refine no (buildRich (B := B) o π σ qi (fun i hi => ((hR _ _).mp (st i hi)).1)
        (fun i hi => (mem_filter.mp (ds (pos _ (qp i hi.le)))).2) free (by rw [ql]; omega))
  have low : ∀ x, f x < 2 * ℓ + 1 := by
    intro x
    by_contra h
    have e : f x = 2 * ℓ + 1 := by have := bound x; omega
    obtain ⟨p, last, rank, step⟩ := traceRanks top.1 (2 * ℓ) x e
    refine MD
      ⟨fun i => p (i + ℓ), ?_, ?_, ?_⟩
    · intro i hi j hj q
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      have := congrArg f q
      rw [rank _ (by omega), rank _ (by omega)] at this
      omega
    · intro i hi
      have r := rank (i + ℓ) (by omega)
      exact mem_inter.mpr ⟨pos (p (i + ℓ)) (by omega),cap _ (p (i + ℓ)) rfl (by omega)⟩
    · intro i hi
      have := step (i + ℓ) (by omega)
      rw [show i + ℓ + 1 = i + 1 + ℓ by omega] at this
      exact ((hR _ _).mp this).1
  obtain ⟨color, proper⟩ := paint oR (show 2 ≤ ℓ + 1 + (b + g) by omega) (by omega) top low
  have colD : Col A D (2 * b + 2 * c + 2) := by
    refine monoCol (m := 2 * (ℓ + 1 + (b + g)) - 3) ⟨fun x => (color x).val, fun x _ => (color x).2, ?_⟩
      (by omega)
    intro x hx y hy a q
    refine proper x y ?_ (Fin.ext q)
    rw [fromRel_adj]
    exact ⟨by rintro rfl; exact o _ _ a a, .inl ((hR _ _).mpr ⟨a, hx, hy⟩)⟩
  exact nd colD
end
theorem midTreeEdge (hℓ : 1 ≤ ℓ) (hg : 1 ≤ g) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ)
    (h1 : ℓ + g ≤ c + 1) (h2 : ℓ + g ≤ b + 2) (V : Type) [Fintype V] (D : Digraph V)
    (chi : ((2 * Fintype.card (Vert ℓ c b g) - 2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (tree c π σ) := by
  rw [size] at chi
  let n := Fintype.equivFin V
  obtain ⟨A, hA⟩ : ∃ A : V → V → Prop, ∀ x y, A x y ↔ D.Adj x y ∧ x ≠ y ∧ (D.Adj y x → n x < n y) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have o : ∀ x y, A x y → ¬ A y x := by
    intro x y h h'
    obtain ⟨a, -, u⟩ := (hA _ _).mp h
    obtain ⟨a', -, u'⟩ := (hA _ _).mp h'
    exact lt_asymm (u a') (u' a)
  have high : ¬ Col A univ (2 * (ℓ + 1 + c + b + g) - 3) := by
    rintro ⟨f, lt, pr⟩
    have one : ∀ x y, x ≠ y → D.Adj x y → f x ≠ f y := by
      intro x y ne a
      by_cases back : D.Adj y x
      · rcases lt_trichotomy (n x) (n y) with q | q | q
        · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun _ => q⟩)
        · exact (ne (n.injective q)).elim
        · exact (pr y (mem_univ _) x (mem_univ _) ((hA _ _).mpr ⟨back, ne.symm, fun _ => q⟩)).symm
      · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun h => (back h).elim⟩)
    have col : (fromRel D.Adj).Colorable (2 * (ℓ + 1 + c + b + g) - 3) :=
      ⟨Coloring.mk (fun x => ⟨f x, lt x (mem_univ _)⟩) (by
        intro x y a e
        obtain ⟨ne, a⟩ := (fromRel_adj _ _ _).mp a
        have e := congrArg Fin.val e
        rcases a with a | a
        · exact one x y ne a e
        · exact one y x ne.symm a e.symm)⟩
    have le := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
    have : 2 * (ℓ + 1 + c + b + g) - 2 ≤ 2 * (ℓ + 1 + c + b + g) - 3 := by exact_mod_cast le
    omega
  obtain ⟨f, inj, hf⟩ := midRelEdge o hℓ hg π σ h1 h2 univ high
  exact ⟨f, inj, fun x y h => ((hA _ _).mp (hf x y h)).1⟩

/-- Burr's bound, official definitions, for every copy `T` of the tree on `Fin k`. -/
theorem midFinEdge (hℓ : 1 ≤ ℓ) (hg : 1 ≤ g) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ)
    (h1 : ℓ + g ≤ c + 1) (h2 : ℓ + g ≤ b + 2)
    (k : ℕ) (T : Digraph (Fin k)) (φ : Vert ℓ c b g ≃ Fin k)
    (iso : ∀ x y, (tree c π σ).Adj x y ↔ T.Adj (φ x) (φ y)) :
    k = ℓ + 1 + c + b + g ∧ IsOrientedTree T ∧ ∀ (V : Type) [Fintype V] (D : Digraph V),
      ((2 * k - 2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber → ContainsSubdigraph D T := by
  have hk : Fintype.card (Vert ℓ c b g) = k := by simpa using Fintype.card_congr φ
  refine ⟨hk ▸ size, ⟨?_, ?_⟩, ?_⟩
  · intro x y h h'
    rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, ← iso] at h h'
    exact asym π σ _ _ h h'
  · have e : fromRel (tree c π σ).Adj ≃g fromRel T.Adj :=
      { toEquiv := φ
        map_rel_iff' := by
          intro x y
          simp only [fromRel_adj, iso, ne_eq, EmbeddingLike.apply_eq_iff_eq] }
    exact e.isTree_iff.mp (isOrientedTree π σ).2
  · intro V _ D chi
    rw [← hk] at chi
    obtain ⟨f, inj, hf⟩ := midTreeEdge hℓ hg π σ h1 h2 V D chi
    refine ⟨f ∘ φ.symm, inj.comp φ.symm.injective, ?_⟩
    intro x y h
    apply hf
    rw [iso]
    simpa using h
end CLBurrMid

end


/-!
# Directed spines with mixed leaves and several terminal centres

Requires the OB05 version of BurrFamily. Claude (R23) supplied closedLimit
and catFin. Rafael Jerônimo de Lima e Silva with Codex supplied the
multi-centre proof and combinedFin joining R23 with famFinAll (Claude's
third reviewer) and midFinEdge (the independent OB proof).
The main theorems are CLBurrCat.combinedFin and MixedCentres.mixedFin.
They are partial results at the chromatic threshold of Burr.
-/

section

section

/-!
# CL-BURR-R23: caterpillars with a directed spine, leaves of both signs everywhere

The tree: a spine `a₀ → ⋯ → a_{ℓ-1} → e`, with `c` in-leaves and `d` out-leaves at `e`, and `b` out-leaves
and `g` in-leaves distributed arbitrarily among the `aᵢ`. Order `k = ℓ+1+c+b+g+d`.

The scheme is that of `CLBurrMid.midRelCore` (Rafael Jerônimo de Lima e Silva with Codex): a second
critical subgraph after removing the vertices of small in-degree. New here:
* a second reserved palette, for the vertices of small out-degree, which pays the out-leaves at `e`;
* `closedLimit`: path shifts are excluded also when the degree balance is exactly zero.
-/

open BurrFamilyTools
namespace CLBurrCat
open Finset SimpleGraph CLBurrThree CLBurrFam CLBurrPath SupAll
open CLBurrMid (room2 Xcard chain degen)
open scoped Classical

variable {V : Type} {A : V → V → Prop} {B : Finset V} {ℓ c b g d : ℕ}

section closed
variable {H D : Finset V} {n q L : ℕ}

/-- Closure under path shifts, including the case of zero balance. -/
theorem closedLimit (o : ∀ x y, A x y → ¬ A y x) (hn : 1 ≤ n) (nq : n ≤ q) (sub : H ⊆ D)
    (deg : ∀ x ∈ D, L ≤ (D.filter (A x)).card + (D.filter (fun y => A y x)).card)
    (hq : 2 * q < L ∨ (2 ≤ n ∧ 2 * q ≤ L))
    (ends : ∀ P, Path A H (n + 1) P → (D.filter (fun y => A y (P n))).card ≤ q ∧
      ((D.filter (fun y => A y (P n))).card = q → ∀ i < n, A (P i) (P n)))
    (stay : ∀ P, Path A H (n + 1) P → ∀ e ∈ D, A (P n) e → (∀ i < n + 1, P i ≠ e) → e ∈ H) :
    ¬ ∃ P, Path A H (n + 1) P := by
  intro ex
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  let E := fun U : Finset V => D.filter (fun e => ∃ P, Path A U (n + 1) P ∧ A (P n) e ∧
    ∀ i < n + 1, P i ≠ e)
  have mono : ∀ {U U' : Finset V}, U ⊆ U' → E U ⊆ E U' := by
    intro U U' h e he
    obtain ⟨m, P, p, z⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨m, P, ⟨p.1, fun i hi => h (p.2.1 i hi), p.2.2⟩, z⟩
  obtain ⟨U, hu, mini⟩ := exists_min_image
    (H.powerset.filter (fun U => (∃ P, Path A U (n + 1) P) ∧ E U ⊆ U)) card
    ⟨H, mem_filter.mpr ⟨mem_powerset_self _, ex, by
      intro e he
      obtain ⟨m, P, p, a, z⟩ := mem_filter.mp he
      exact stay P p e m a z⟩⟩
  obtain ⟨uh, ⟨P, p⟩, cl⟩ := mem_filter.mp hu
  rw [mem_powerset] at uh
  have up : ∀ {R}, Path A U (n + 1) R → Path A H (n + 1) R :=
    fun r => ⟨r.1, fun i hi => uh (r.2.1 i hi), r.2.2⟩
  have step {R} (r : Path A U (n + 1) R) : ∃ e ∈ D, A (R n) e ∧ ∀ i < n + 1, R i ≠ e := by
    have h1 := (ends R (up r)).1
    have h2 := deg _ (sub ((up r).2.1 n (by omega)))
    have h3 : 1 ≤ (D.filter (A (R n)) \ (range (n + 1)).image R).card := by
      refine room2 (x := R n) (y := R (n - 1)) (m := n - 1) (mem_img (by omega)) (mem_img (by omega))
        ?_ (fun h => irr _ (mem_filter.mp h).2) ?_ (by rw [r.card]; omega) (by omega)
      · intro h
        have := r.1 (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) h
        omega
      · intro h
        have := r.2.2 (n - 1) (by omega)
        rw [show n - 1 + 1 = n by omega] at this
        exact o _ _ this (mem_filter.mp h).2
    obtain ⟨e, he⟩ := card_pos.mp h3
    obtain ⟨m, z⟩ := mem_sdiff.mp he
    exact ⟨e, (mem_filter.mp m).1, (mem_filter.mp m).2, fun i hi eq => z (eq ▸ mem_img hi)⟩
  have suffix (t : ℕ) (ht : t ≤ n + 1) :
      ∃ R, Path A U (n + 1) R ∧ ∀ i < n + 1, n + 1 ≤ i + t → R i ∈ E U := by
    induction t with
    | zero => exact ⟨P, p, fun i hi h => by omega⟩
    | succ t ih =>
      obtain ⟨R, r, tail⟩ := ih (by omega)
      obtain ⟨e, eD, a, z⟩ := step r
      have me : e ∈ E U := mem_filter.mpr ⟨eD, R, r, a, z⟩
      obtain ⟨Q, q, last, rest⟩ := slidePath (by omega) r (cl me) z a
      refine ⟨Q, q, fun i hi h => ?_⟩
      by_cases u : i + 1 < n + 1
      · rw [rest i u]
        exact tail _ u (by omega)
      · rw [show i = n + 1 - 1 by omega, last]
        exact me
  obtain ⟨R, r, tail⟩ := suffix (n + 1) le_rfl
  have eq : E U = U := eq_of_subset_of_card_le cl (mini _ (mem_filter.mpr
    ⟨mem_powerset.mpr (cl.trans uh), ⟨R, r.1, fun i hi => tail i hi (by omega), r.2.2⟩, mono cl⟩))
  have non : U.Nonempty := ⟨P 0, p.2.1 0 (by omega)⟩
  -- every vertex of `U` ends a path in `U`
  have arr : ∀ x ∈ U, ∃ J, Path A U (n + 1) J ∧ J n = x := by
    intro x hx
    have hx' : x ∈ E U := by rwa [eq]
    obtain ⟨-, Q, q, a, z⟩ := mem_filter.mp hx'
    obtain ⟨J, j, last, -⟩ := slidePath (by omega) q hx z a
    exact ⟨J, j, last⟩
  have out : ∀ x ∈ U, D.filter (A x) ⊆ U.filter (A x) := by
    intro x hx e he
    obtain ⟨eD, a⟩ := mem_filter.mp he
    obtain ⟨J, j, rfl⟩ := arr x hx
    refine mem_filter.mpr ⟨?_, a⟩
    by_cases z : ∀ i < n + 1, J i ≠ e
    · exact cl (mem_filter.mpr ⟨eD, J, j, a, z⟩)
    · push Not at z
      obtain ⟨i, hi, rfl⟩ := z
      exact j.2.1 _ hi
  have small : ∀ x ∈ U, (D.filter (fun y => A y x)).card ≤ q := by
    intro x hx
    obtain ⟨J, j, rfl⟩ := arr x hx
    exact (ends J (up j)).1
  have loc : ∀ x ∈ U, (U.filter (fun y => A y x)).card ≤ (D.filter (fun y => A y x)).card :=
    fun x _ => card_le_card (filter_subset_filter _ (uh.trans sub))
  have weak : ∀ x ∈ U, (U.filter (fun y => A y x)).card ≤ (U.filter (A x)).card := by
    intro x hx
    have h1 := card_le_card (out x hx)
    have h2 := small x hx
    have h3 := loc x hx
    have h4 := deg x (sub (uh hx))
    omega
  have bal := dbl A U
  have tight : ∀ x ∈ U, (U.filter (A x)).card ≤ (U.filter (fun y => A y x)).card := by
    intro x hx
    by_contra! lt
    have := sum_lt_sum weak ⟨x, hx, lt⟩
    omega
  have all : ∀ x ∈ U, (D.filter (A x)).card = q ∧ (D.filter (fun y => A y x)).card = q ∧
      2 * q = L := by
    intro x hx
    have h1 := card_le_card (out x hx)
    have h2 := small x hx
    have h3 := loc x hx
    have h4 := deg x (sub (uh hx))
    have h5 := tight x hx
    omega
  obtain ⟨x, hx⟩ := non
  have n2 : 2 ≤ n := by
    have := (all x hx).2.2
    omega
  obtain ⟨J, j, rfl⟩ := arr x hx
  have yU : J (n - 1) ∈ U := j.2.1 _ (by omega)
  have yx : A (J (n - 1)) (J n) := by
    have := j.2.2 (n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega] at this
  have inc : insert (J n) (D.filter (A (J n))) ⊆ D.filter (A (J (n - 1))) := by
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact mem_filter.mpr ⟨sub (uh hx), yx⟩
    obtain ⟨eD, a⟩ := mem_filter.mp he
    have eU := (mem_filter.mp (out _ hx he)).1
    have z : ∀ i < n + 1, J i ≠ e := by
      rintro i hi rfl
      by_cases s : i < n
      · exact o _ _ a ((ends J (up j)).2 (all _ hx).2.1 i s)
      · rw [show i = n by omega] at a
        exact irr _ a
    obtain ⟨K, k, last, rest⟩ := slidePath (by omega) j eU z a
    have last : K n = e := last
    refine mem_filter.mpr ⟨eD, ?_⟩
    have h1 := (ends K (up k)).2 (by rw [last]; exact (all e eU).2.1) (n - 2) (by omega)
    rw [last, rest (n - 2) (by omega), show n - 2 + 1 = n - 1 by omega] at h1
    exact h1
  have h1 := card_le_card inc
  rw [card_insert_of_notMem (fun h => irr _ (mem_filter.mp h).2), (all _ hx).1, (all _ yU).1] at h1
  omega
end closed

/-! ### The tree and the greedy assemblies -/

abbrev Vert (ℓ c b g d : ℕ) := (Fin ℓ ⊕ Unit) ⊕ (Fin c ⊕ (Fin b ⊕ (Fin g ⊕ Fin d)))

/-- The arcs of the tree. -/
def Arc (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) : Vert ℓ c b g d → Vert ℓ c b g d → Prop
  | .inl (.inl i), .inl (.inl j) => i.val + 1 = j.val
  | .inl (.inl i), .inl (.inr _) => i.val + 1 = ℓ
  | .inr (.inl _), .inl (.inr _) => True
  | .inl (.inl i), .inr (.inr (.inl j)) => π j = i
  | .inr (.inr (.inr (.inl j))), .inl (.inl i) => σ j = i
  | .inl (.inr _), .inr (.inr (.inr (.inr _))) => True
  | _, _ => False

def Has (A : V → V → Prop) (c d : ℕ) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) : Prop :=
  ∃ f : Vert ℓ c b g d → V, Function.Injective f ∧ ∀ x y, Arc π σ x y → A (f x) (f y)

theorem assemble (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) {Q : ℕ → V}
    (qi : Set.InjOn Q (range (ℓ + 1) : Set ℕ)) (st : ∀ i < ℓ, A (Q i) (Q (i + 1)))
    {r : Fin c → V} {w : Fin b → V} {u : Fin g → V} {v : Fin d → V}
    (ri : Function.Injective r) (wi : Function.Injective w) (ui : Function.Injective u)
    (vi : Function.Injective v)
    (rX : ∀ j, r j ∉ (range (ℓ + 1)).image Q) (wX : ∀ j, w j ∉ (range (ℓ + 1)).image Q)
    (uX : ∀ j, u j ∉ (range (ℓ + 1)).image Q) (vX : ∀ j, v j ∉ (range (ℓ + 1)).image Q)
    (rw' : ∀ i j, r i ≠ w j) (ru : ∀ i j, r i ≠ u j) (rv : ∀ i j, r i ≠ v j)
    (wu : ∀ i j, w i ≠ u j) (wv : ∀ i j, w i ≠ v j) (uv : ∀ i j, u i ≠ v j)
    (rA : ∀ j, A (r j) (Q ℓ)) (wA : ∀ j, A (Q (π j)) (w j)) (uA : ∀ j, A (u j) (Q (σ j)))
    (vA : ∀ j, A (Q ℓ) (v j)) : Has A c d π σ := by
  have mem : ∀ i ≤ ℓ, Q i ∈ (range (ℓ + 1)).image Q := fun i hi => mem_img (by omega)
  refine ⟨Sum.elim (Sum.elim (fun i => Q i) (fun _ => Q ℓ)) (Sum.elim r (Sum.elim w (Sum.elim u v))),
    ?_, ?_⟩
  · refine Function.Injective.sumElim (Function.Injective.sumElim ?_ ?_ ?_)
      (Function.Injective.sumElim ri (Function.Injective.sumElim wi
        (Function.Injective.sumElim ui vi uv) ?_) ?_) ?_
    · intro i j h
      exact Fin.ext (qi (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) h)
    · intro _ _ _
      rfl
    · intro i _ h
      have := qi (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) h
      omega
    · rintro i (j | j)
      · exact wu i j
      · exact wv i j
    · rintro i (j | (j | j))
      · exact rw' i j
      · exact ru i j
      · exact rv i j
    · have key : ∀ i ≤ ℓ, ∀ y, Q i ≠ Sum.elim r (Sum.elim w (Sum.elim u v)) y := by
        rintro i hi (j | (j | (j | j))) h
        · have h : Q i = r j := h
          exact rX j (h ▸ mem i hi)
        · have h : Q i = w j := h
          exact wX j (h ▸ mem i hi)
        · have h : Q i = u j := h
          exact uX j (h ▸ mem i hi)
        · have h : Q i = v j := h
          exact vX j (h ▸ mem i hi)
      rintro (i | _) y
      · exact key i (by omega) y
      · exact key ℓ le_rfl y
  · rintro ((i | _) | (i | (i | (i | i)))) ((j | _) | (j | (j | (j | j)))) h <;>
      first
      | exact False.elim h
      | skip
    · have h : i.val + 1 = j.val := h
      have := st i i.2
      rwa [h] at this
    · have h : i.val + 1 = ℓ := h
      have := st i i.2
      rwa [h] at this
    · have h : π j = i := h
      subst h
      exact wA j
    · exact vA j
    · exact rA i
    · have h : σ i = j := h
      subst h
      exact uA i

section ext
variable {Q : ℕ → V} (o : ∀ x y, A x y → ¬ A y x)
  (qi : Set.InjOn Q (range (ℓ + 1) : Set ℕ)) (st : ∀ i < ℓ, A (Q i) (Q (i + 1)))
include o qi st

theorem extIn {m i : ℕ} (hi : i < ℓ) (h : ℓ + m - 1 ≤ (B.filter (fun y => A y (Q i))).card) :
    m ≤ (B.filter (fun y => A y (Q i)) \ (range (ℓ + 1)).image Q).card := by
  refine room2 (x := Q i) (y := Q (i + 1)) (m := ℓ - 1) (mem_img (by omega))
    (mem_img (by omega)) ?_ ?_ ?_ (Xcard.trans (by omega)) (by omega)
  · intro h
    have := qi (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) h
    omega
  · exact fun h => o _ _ (mem_filter.mp h).2 (mem_filter.mp h).2
  · exact fun h => o _ _ (st _ hi) (mem_filter.mp h).2

theorem extOut {m : ℕ} (hℓ : 1 ≤ ℓ) (h : ℓ + m - 1 ≤ (B.filter (A (Q ℓ))).card) :
    m ≤ (B.filter (A (Q ℓ)) \ (range (ℓ + 1)).image Q).card := by
  have a := st (ℓ - 1) (by omega)
  rw [show ℓ - 1 + 1 = ℓ by omega] at a
  refine room2 (x := Q ℓ) (y := Q (ℓ - 1)) (m := ℓ - 1) (mem_img (by omega))
    (mem_img (by omega)) ?_ ?_ ?_ (Xcard.trans (by omega)) (by omega)
  · intro h
    have := qi (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) h
    omega
  · exact fun h => o _ _ (mem_filter.mp h).2 (mem_filter.mp h).2
  · exact fun h => o _ _ a (mem_filter.mp h).2

/-- Thresholds that pay the `g` middle in-leaves and the `d` out-leaves at the end. -/
def Pay (ℓ g d s t : ℕ) : Prop :=
  ((g = 0 ∨ ℓ + g - 1 ≤ s) ∧ (d = 0 ∨ ℓ + (g + d) - 1 ≤ t)) ∨
  ((g = 0 ∨ ℓ + (g + d) - 1 ≤ s) ∧ (d = 0 ∨ ℓ + d - 1 ≤ t))

omit o qi st in
theorem imc {n : ℕ} (f : Fin n → V) : (univ.image f).card ≤ n := by
  simpa using card_image_le (s := (univ : Finset (Fin n))) (f := f)

omit o qi st in
theorem shrink {N X Y : Finset V} {m n : ℕ} (h : m + n ≤ (N \ X).card) (hY : Y.card ≤ n) :
    m ≤ (N \ (X ∪ Y)).card := by
  have h0 : N \ (X ∪ Y) = (N \ X) \ Y := by
    ext z
    simp only [mem_sdiff, mem_union, not_or, and_assoc]
  have := le_card_sdiff Y (N \ X)
  rw [h0]
  omega

theorem both (hℓ : 1 ≤ ℓ) (σ : Fin g → Fin ℓ) {s t : ℕ} (pay : Pay ℓ g d s t)
    (inn : ∀ i < ℓ, s ≤ (B.filter (fun y => A y (Q i))).card) (out : t ≤ (B.filter (A (Q ℓ))).card) :
    ∃ (u : Fin g → V) (v : Fin d → V), Function.Injective u ∧ Function.Injective v ∧
      (∀ j, u j ∉ (range (ℓ + 1)).image Q) ∧ (∀ j, v j ∉ (range (ℓ + 1)).image Q) ∧
      (∀ i j, u i ≠ v j) ∧ (∀ j, A (u j) (Q (σ j))) ∧ ∀ j, A (Q ℓ) (v j) := by
  rcases pay with ⟨p1, p2⟩ | ⟨p1, p2⟩
  · obtain ⟨u, ui, hu⟩ := pick (fun j : Fin g => B.filter (fun y => A y (Q (σ j))))
      ((range (ℓ + 1)).image Q) (by
        intro j
        rw [Fintype.card_fin]
        have := j.2
        have := inn _ (σ j).2
        exact extIn o qi st (σ j).2 (by omega))
    obtain ⟨v, vi, hv⟩ := pick (fun _ : Fin d => B.filter (A (Q ℓ)))
      ((range (ℓ + 1)).image Q ∪ univ.image u) (by
        intro j
        rw [Fintype.card_fin]
        have := j.2
        exact shrink (extOut o qi st hℓ (m := d + g) (by omega)) (imc u))
    exact ⟨u, v, ui, vi, fun j => (hu j).2, fun j h => (hv j).2 (mem_union_left _ h),
      fun i j h => (hv j).2 (mem_union_right _ (h ▸ mem_image_of_mem _ (mem_univ i))),
      fun j => (mem_filter.mp (hu j).1).2, fun j => (mem_filter.mp (hv j).1).2⟩
  · obtain ⟨v, vi, hv⟩ := pick (fun _ : Fin d => B.filter (A (Q ℓ)))
      ((range (ℓ + 1)).image Q) (by
        intro j
        rw [Fintype.card_fin]
        have := j.2
        exact extOut o qi st hℓ (by omega))
    obtain ⟨u, ui, hu⟩ := pick (fun j : Fin g => B.filter (fun y => A y (Q (σ j))))
      ((range (ℓ + 1)).image Q ∪ univ.image v) (by
        intro j
        rw [Fintype.card_fin]
        have := j.2
        have := inn _ (σ j).2
        exact shrink (extIn o qi st (σ j).2 (m := g + d) (by omega)) (imc v))
    exact ⟨u, v, ui, vi, fun j h => (hu j).2 (mem_union_left _ h), fun j => (hv j).2,
      fun i j h => (hu i).2 (mem_union_right _ (h ▸ mem_image_of_mem _ (mem_univ j))),
      fun j => (mem_filter.mp (hu j).1).2, fun j => (mem_filter.mp (hv j).1).2⟩

/-- The end is rich in in-degree. -/
theorem buildRich (hℓ : 1 ≤ ℓ) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) {s t : ℕ} (pay : Pay ℓ g d s t)
    (inn : ∀ i < ℓ, s ≤ (B.filter (fun y => A y (Q i))).card) (out : t ≤ (B.filter (A (Q ℓ))).card)
    (free : ∀ i < ℓ, b + (g + d) ≤ (B.filter (A (Q i)) \ (range (ℓ + 1)).image Q).card)
    (rich : ℓ + c + b + g + d ≤ (B.filter (fun y => A y (Q ℓ))).card) : Has A c d π σ := by
  obtain ⟨u, v, ui, vi, uX, vX, uv, uA, vA⟩ := both o qi st hℓ σ pay inn out
  set X := (range (ℓ + 1)).image Q with hX
  have Xc : X.card ≤ ℓ + 1 := Xcard
  have UVc : (univ.image u ∪ univ.image v).card ≤ g + d :=
    (card_union_le _ _).trans (Nat.add_le_add (imc u) (imc v))
  obtain ⟨w, wi, hw⟩ := pick (fun j : Fin b => B.filter (A (Q (π j))))
    (X ∪ (univ.image u ∪ univ.image v)) (by
      intro j
      rw [Fintype.card_fin]
      exact shrink (free _ (π j).2) UVc)
  obtain ⟨r, ri, hr⟩ := pick (fun _ : Fin c => B.filter (fun y => A y (Q ℓ)))
    ((X ∪ (univ.image u ∪ univ.image v)) ∪ univ.image w) (by
      intro _
      rw [Fintype.card_fin]
      have h1 := card_union_le (X ∪ (univ.image u ∪ univ.image v)) (univ.image w)
      have h2 := card_union_le X (univ.image u ∪ univ.image v)
      have h3 := imc w
      refine room (x := Q ℓ) (m := ℓ + b + g + d) ?_ ?_ (by omega) (by omega)
      · exact mem_union_left _ (mem_union_left _ (mem_img (by omega)))
      · exact fun h => o _ _ (mem_filter.mp h).2 (mem_filter.mp h).2)
  have iu : ∀ j, u j ∈ univ.image u := fun j => mem_image_of_mem _ (mem_univ j)
  have iv : ∀ j, v j ∈ univ.image v := fun j => mem_image_of_mem _ (mem_univ j)
  have iw : ∀ j, w j ∈ univ.image w := fun j => mem_image_of_mem _ (mem_univ j)
  exact assemble π σ qi st ri wi ui vi
    (fun j h => (hr j).2 (mem_union_left _ (mem_union_left _ h)))
    (fun j h => (hw j).2 (mem_union_left _ h)) uX vX
    (fun i j h => (hr i).2 (mem_union_right _ (h ▸ iw j)))
    (fun i j h => (hr i).2 (mem_union_left _ (mem_union_right _ (mem_union_left _ (h ▸ iu j)))))
    (fun i j h => (hr i).2 (mem_union_left _ (mem_union_right _ (mem_union_right _ (h ▸ iv j)))))
    (fun i j h => (hw i).2 (mem_union_right _ (mem_union_left _ (h ▸ iu j))))
    (fun i j h => (hw i).2 (mem_union_right _ (mem_union_right _ (h ▸ iv j)))) uv
    (fun j => (mem_filter.mp (hr j).1).2) (fun j => (mem_filter.mp (hw j).1).2) uA vA

/-- The whole spine is rich in out-degree. -/
theorem buildThin (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) {s : ℕ} (hs : g = 0 ∨ ℓ + g - 1 ≤ s)
    (inn : ∀ i < ℓ, s ≤ (B.filter (fun y => A y (Q i))).card)
    (big : ∀ i < ℓ + 1, ℓ + c + b + g + d ≤ (B.filter (A (Q i))).card)
    (rich : ℓ + g + c ≤ (B.filter (fun y => A y (Q ℓ))).card ∨
      (ℓ + g + c ≤ (B.filter (fun y => A y (Q ℓ))).card + 1 ∧ ∃ i < ℓ, ¬ A (Q i) (Q ℓ))) :
    Has A c d π σ := by
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  obtain ⟨u, ui, hu⟩ := pick (fun j : Fin g => B.filter (fun y => A y (Q (σ j))))
    ((range (ℓ + 1)).image Q) (by
      intro j
      rw [Fintype.card_fin]
      have := j.2
      have := inn _ (σ j).2
      exact extIn o qi st (σ j).2 (by omega))
  set X := (range (ℓ + 1)).image Q with hX
  have Xc : X.card ≤ ℓ + 1 := Xcard
  have Uc := imc u
  have c1 := card_union_le X (univ.image u)
  have eX : Q ℓ ∈ X ∪ univ.image u := mem_union_left _ (mem_img (by omega))
  have eN : Q ℓ ∉ B.filter (fun y => A y (Q ℓ)) := fun h => irr _ (mem_filter.mp h).2
  obtain ⟨r, ri, hr⟩ := pick (fun _ : Fin c => B.filter (fun y => A y (Q ℓ))) (X ∪ univ.image u) (by
    intro _
    rw [Fintype.card_fin]
    rcases rich with h | ⟨h, i, hi, na⟩
    · exact room (x := Q ℓ) (m := ℓ + g) eX eN (by omega) (by omega)
    · refine room2 (x := Q ℓ) (y := Q i) (m := ℓ + g - 1) eX (mem_union_left _ (mem_img (by omega)))
        ?_ eN (fun h => na (mem_filter.mp h).2) (by omega) (by omega)
      intro h
      have := qi (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) h
      omega)
  have c2 := card_union_le (X ∪ univ.image u) (univ.image r)
  have Rc := imc r
  obtain ⟨z, zi, hz⟩ := pick
    (fun j : Fin b ⊕ Fin d => B.filter (A (Q (Sum.elim (fun j => (π j).val) (fun _ => ℓ) j))))
    ((X ∪ univ.image u) ∪ univ.image r) (by
      intro j
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      have lt : Sum.elim (fun j => (π j).val) (fun _ => ℓ) j < ℓ + 1 := by
        rcases j with j | j
        · have := (π j).2
          simp only [Sum.elim_inl]
          omega
        · simp
      have := big _ lt
      refine room (x := Q (Sum.elim (fun j => (π j).val) (fun _ => ℓ) j)) (m := ℓ + g + c) ?_
        (fun h => irr _ (mem_filter.mp h).2) (by omega) (by omega)
      exact mem_union_left _ (mem_union_left _ (mem_img lt)))
  have iu : ∀ j, u j ∈ univ.image u := fun j => mem_image_of_mem _ (mem_univ j)
  have ir : ∀ j, r j ∈ univ.image r := fun j => mem_image_of_mem _ (mem_univ j)
  exact assemble (r := r) (w := z ∘ Sum.inl) (u := u) (v := z ∘ Sum.inr) π σ qi st ri
    (zi.comp Sum.inl_injective) ui (zi.comp Sum.inr_injective)
    (fun j h => (hr j).2 (mem_union_left _ h))
    (fun j h => (hz (.inl j)).2 (mem_union_left _ (mem_union_left _ h))) (fun j => (hu j).2)
    (fun j h => (hz (.inr j)).2 (mem_union_left _ (mem_union_left _ h)))
    (fun i j (h : r i = z (.inl j)) => (hz (.inl j)).2 (mem_union_right _ (h ▸ ir i)))
    (fun i j h => (hr i).2 (mem_union_right _ (h ▸ iu j)))
    (fun i j (h : r i = z (.inr j)) => (hz (.inr j)).2 (mem_union_right _ (h ▸ ir i)))
    (fun i j (h : z (.inl i) = u j) => (hz (.inl i)).2 (mem_union_left _ (mem_union_right _ (h ▸ iu j))))
    (fun i j h => by have := zi h; simp at this)
    (fun i j (h : u i = z (.inr j)) => (hz (.inr j)).2 (mem_union_left _ (mem_union_right _ (h ▸ iu i))))
    (fun j => (mem_filter.mp (hr j).1).2) (fun j => (mem_filter.mp (hz (.inl j)).1).2)
    (fun j => (mem_filter.mp (hu j).1).2) (fun j => (mem_filter.mp (hz (.inr j)).1).2)
end ext

/-- `n` colours for the vertices of in-degree below `s`, `2s-1` in natural subtraction. -/
theorem lowCol (o : ∀ x y, A x y → ¬ A y x) (B : Finset V) (s : ℕ) :
    Col A (B.filter (fun x => ¬ s ≤ (B.filter (fun y => A y x)).card)) (2 * s - 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨fun _ => 0, ?_, ?_⟩ <;> simp
  · refine monoCol (degen (t := s - 1) o (fun x hx => ?_)) (by omega)
    have h := (mem_filter.mp hx).2
    have := card_le_card (filter_subset_filter (fun y => A y x)
      (filter_subset (fun x => ¬ s ≤ (B.filter (fun y => A y x)).card) B))
    omega

theorem flipC {S : Finset V} {n : ℕ} (h : Col (fun x y => A y x) S n) : Col A S n := by
  obtain ⟨f, l, p⟩ := h
  exact ⟨f, l, fun x hx y hy a => (p y hy x hx a).symm⟩

/-- Main theorem, relational form with free thresholds `s`, `t`. -/
theorem catRel [Fintype V] (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c)
    (one : 1 ≤ b + g + d) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) {s t L : ℕ} (pay : Pay ℓ g d s t)
    (hL : L + (2 * s - 1) + (2 * t - 1) ≤ 2 * (ℓ + 1 + c + b + g + d) - 3)
    (hK : 2 * (ℓ + b + g + d) ≤ L + 1)
    (hq : 2 * (ℓ + g + c - 1) < L ∨ (2 ≤ ℓ ∧ 2 * (ℓ + g + c - 1) ≤ L))
    (S : Finset V) (high : ¬ Col A S (2 * (ℓ + 1 + c + b + g + d) - 3)) : Has A c d π σ := by
  obtain ⟨B, -, -, bad, deg⟩ := crit o high
  by_contra no
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  have hs : g = 0 ∨ ℓ + g - 1 ≤ s := by
    rcases pay with p | p
    · exact p.1
    · rcases p.1 with h | h
      · exact .inl h
      · right
        omega
  obtain ⟨M, hM⟩ : ∃ M : Finset V, ∀ x, x ∈ M ↔ x ∈ B ∧
      (B.filter (fun y => A y x)).card < ℓ + c + b + g + d :=
    ⟨B.filter (fun x => (B.filter (fun y => A y x)).card < ℓ + c + b + g + d), fun x => by simp⟩
  have Mout : ∀ x ∈ M, ℓ + c + b + g + d ≤ (B.filter (A x)).card := by
    intro x hx
    obtain ⟨xB, h⟩ := (hM x).mp hx
    have := deg x xB
    omega
  let I := B.filter (fun x => s ≤ (B.filter (fun y => A y x)).card)
  let W := I.filter (fun x => t ≤ (B.filter (A x)).card)
  have hard : ¬ Col A W L := by
    intro col
    have c2 : Col A (I.filter (fun x => ¬ t ≤ (B.filter (A x)).card)) (2 * t - 1) := by
      have h := flipC (A := A) (lowCol (A := fun x y => A y x) (fun x y h h' => o _ _ h h') B t)
      obtain ⟨f, l, p⟩ := h
      have sub : I.filter (fun x => ¬ t ≤ (B.filter (A x)).card) ⊆
          B.filter (fun x => ¬ t ≤ (B.filter (A x)).card) := filter_subset_filter _ (filter_subset _ _)
      exact ⟨f, fun x hx => l x (sub hx), fun x hx y hy => p x (sub hx) y (sub hy)⟩
    have c3 : Col A I (L + (2 * t - 1)) := glue (p := fun x => t ≤ (B.filter (A x)).card) col c2
    exact bad (monoCol (glue (p := fun x => s ≤ (B.filter (fun y => A y x)).card) c3 (lowCol o B s))
      (by omega))
  obtain ⟨D, ds, -, nd, dd⟩ := crit o hard
  have Din : ∀ x ∈ D, s ≤ (B.filter (fun y => A y x)).card := fun x hx =>
    (mem_filter.mp (mem_filter.mp (ds hx)).1).2
  have Dout : ∀ x ∈ D, t ≤ (B.filter (A x)).card := fun x hx => (mem_filter.mp (ds hx)).2
  have DB : D ⊆ B := ds.trans ((filter_subset _ _).trans (filter_subset _ _))
  have MD : ¬ ∃ Q, Path A (D ∩ M) (ℓ + 1) Q := by
    refine closedLimit (q := ℓ + g + c - 1) o hℓ (by omega) inter_subset_left dd hq ?_ ?_
    · intro P p
      have pM : ∀ i < ℓ + 1, P i ∈ M := fun i hi => (mem_inter.mp (p.2.1 i hi)).2
      have pD : ∀ i < ℓ + 1, P i ∈ D := fun i hi => (mem_inter.mp (p.2.1 i hi)).1
      have i1 := card_le_card (filter_subset_filter (fun y => A y (P ℓ)) DB)
      have T := fun h => no (buildThin (B := B) o p.1 (fun i hi => p.2.2 i (by omega)) π σ hs
        (fun i hi => Din _ (pD i (by omega))) (fun i hi => Mout _ (pM i hi)) h)
      constructor
      · by_contra h
        exact T (.inl (by omega))
      · intro h i hi
        by_contra na
        exact T (.inr ⟨by omega, i, hi, na⟩)
    · intro P p e eD a z
      have pM : ∀ i < ℓ + 1, P i ∈ M := fun i hi => (mem_inter.mp (p.2.1 i hi)).2
      obtain ⟨Q, q, last, front⟩ := slidePath (by omega)
        (show Path A D (ℓ + 1) P from ⟨p.1, fun i h => (mem_inter.mp (p.2.1 i h)).1, p.2.2⟩) eD z a
      have last : Q ℓ = e := last
      refine mem_inter.mpr ⟨eD, (hM e).mpr ⟨DB eD, ?_⟩⟩
      by_contra! rich
      refine no (buildRich (B := B) o q.1 (fun i hi => q.2.2 i (by omega)) hℓ π σ pay
        (fun i hi => Din _ (q.2.1 i (by omega))) (Dout _ (q.2.1 ℓ (by omega))) ?_ (by rw [last]; exact rich))
      intro i hi
      have := Mout _ (pM (i + 1) (by omega))
      rw [front i (by omega)]
      refine room (x := P (i + 1)) (m := ℓ) ?_ (fun h => irr _ (mem_filter.mp h).2) Xcard (by omega)
      rw [← front i (by omega)]
      exact mem_img (by omega)
  obtain ⟨R, hR⟩ : ∃ R : V → V → Prop, ∀ x y, R x y ↔ A x y ∧ x ∈ D ∧ y ∈ D := ⟨_, fun _ _ => Iff.rfl⟩
  have oR : ∀ x y, R x y → ¬ R y x := fun x y h h' => o _ _ ((hR _ _).mp h).1 ((hR _ _).mp h').1
  obtain ⟨f, bound, top⟩ := chooseTop R (ℓ + 1 + (b + (g + d))) (2 * ℓ + 1)
  have pos : ∀ x, 0 < f x → x ∈ D := by
    intro x hx
    by_contra out
    obtain ⟨pre, q, qt, paid⟩ := top.1 x hx
    have : supply R f q x = ∅ := by
      ext z
      simp [supply, hR, out]
    rw [this, card_empty] at paid
    obtain ⟨y, yx, -⟩ := pre (by omega)
    exact out ((hR _ _).mp yx).2.2
  have cap : ∀ n, ∀ x, f x = n → ℓ < f x → x ∈ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx big
      have xD := pos x (by omega)
      rw [hM]
      refine ⟨DB xD, ?_⟩
      by_contra rich
      obtain ⟨Q, qi, ql, st, qp, free⟩ := chain (A := A) (B := B) irr
        (fun x y h => ⟨((hR _ _).mp h).1, DB ((hR _ _).mp h).2.2⟩) top.1 big (fun y h1 h2 => by
          have := Mout y (ih (f y) (by omega) y rfl h1)
          omega)
      exact no (buildRich (B := B) o qi (fun i hi => ((hR _ _).mp (st i hi)).1) hℓ π σ pay
        (fun i hi => Din _ (pos _ (qp i hi.le))) (Dout _ (pos _ (qp ℓ le_rfl))) free
        (by rw [ql]; omega))
  have low : ∀ x, f x < 2 * ℓ + 1 := by
    intro x
    by_contra h
    have e : f x = 2 * ℓ + 1 := by have := bound x; omega
    obtain ⟨p, last, rank, step⟩ := traceRanks top.1 (2 * ℓ) x e
    refine MD ⟨fun i => p (i + ℓ), ?_, ?_, ?_⟩
    · intro i hi j hj q
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      have := congrArg f q
      rw [rank _ (by omega), rank _ (by omega)] at this
      omega
    · intro i hi
      have r := rank (i + ℓ) (by omega)
      exact mem_inter.mpr ⟨pos (p (i + ℓ)) (by omega), cap _ (p (i + ℓ)) rfl (by omega)⟩
    · intro i hi
      have := step (i + ℓ) (by omega)
      rw [show i + ℓ + 1 = i + 1 + ℓ by omega] at this
      exact ((hR _ _).mp this).1
  obtain ⟨color, proper⟩ := paint oR (show 2 ≤ ℓ + 1 + (b + (g + d)) by omega) (by omega) top low
  refine nd (monoCol (m := 2 * (ℓ + 1 + (b + (g + d))) - 3)
    ⟨fun x => (color x).val, fun x _ => (color x).2, ?_⟩ (by omega))
  intro x hx y hy a q
  refine proper x y ?_ (Fin.ext q)
  rw [fromRel_adj]
  exact ⟨by rintro rfl; exact o _ _ a a, .inl ((hR _ _).mpr ⟨a, hx, hy⟩)⟩

/-- Explicit numerical conditions. -/
def Fine (ℓ c b g d : ℕ) : Prop :=
  (g = 0 ∧ d = 0) ∨
  (g = 0 ∧ ℓ + d ≤ c + 1 ∧ (ℓ ≤ b + 1 ∨ (2 ≤ ℓ ∧ ℓ ≤ b + 2))) ∨
  (d = 0 ∧ ℓ + g ≤ c + 1 ∧ (ℓ + g ≤ b + 1 ∨ (2 ≤ ℓ ∧ ℓ + g ≤ b + 2))) ∨
  (1 ≤ g ∧ 1 ≤ d ∧ 2 * ℓ + g + d + min g d ≤ c + 3 ∧ 2 * ℓ + g + min g d ≤ b + 3)

theorem catFine [Fintype V] (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c)
    (one : 1 ≤ b + g + d) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) (fine : Fine ℓ c b g d)
    (S : Finset V) (high : ¬ Col A S (2 * (ℓ + 1 + c + b + g + d) - 3)) : Has A c d π σ := by
  by_cases g0 : g = 0
  · by_cases d0 : d = 0
    · exact catRel (s := 0) (t := 0) (L := 2 * (ℓ + 1 + c + b + g + d) - 3) o hℓ hc one π σ
        (.inl ⟨.inl g0, .inl d0⟩) (by omega) (by omega) (by omega) S high
    · refine catRel (s := 0) (t := ℓ + d - 1) (L := 2 * b + 2 * c + 2) o hℓ hc one π σ
        (.inr ⟨.inl g0, .inr le_rfl⟩) (by omega) ?_ ?_ S high <;> (unfold Fine at fine; omega)
  · by_cases d0 : d = 0
    · refine catRel (s := ℓ + g - 1) (t := 0) (L := 2 * b + 2 * c + 2) o hℓ hc one π σ
        (.inl ⟨.inr le_rfl, .inl d0⟩) (by omega) ?_ ?_ S high <;> (unfold Fine at fine; omega)
    · have f : 2 * ℓ + g + d + min g d ≤ c + 3 ∧ 2 * ℓ + g + min g d ≤ b + 3 := by
        unfold Fine at fine
        omega
      rcases le_total g d with h | h
      · exact catRel (s := ℓ + g - 1) (t := ℓ + (g + d) - 1) (L := 2 * b + 2 * c + 5 - 2 * ℓ - 2 * g)
          o hℓ hc one π σ (.inl ⟨.inr le_rfl, .inr le_rfl⟩) (by omega) (by omega) (by omega) S high
      · exact catRel (s := ℓ + (g + d) - 1) (t := ℓ + d - 1) (L := 2 * b + 2 * c + 5 - 2 * ℓ - 2 * d)
          o hℓ hc one π σ (.inr ⟨.inr le_rfl, .inr le_rfl⟩) (by omega) (by omega) (by omega) S high
end CLBurrCat
end

section

/-! # CL-BURR-R23, official form: `IsOrientedTree` and `ContainsSubdigraph` on `Fin k`. -/
open BurrFamilyTools
namespace CLBurrCat
open Finset SimpleGraph CLBurrThree
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {ℓ c b g d : ℕ}

def tree (c d : ℕ) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) : Digraph (Vert ℓ c b g d) := ⟨Arc π σ⟩

theorem size : Fintype.card (Vert ℓ c b g d) = ℓ + 1 + c + b + g + d := by
  simp [Vert]
  omega

def par (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) : Vert ℓ c b g d → Vert ℓ c b g d
  | .inl (.inl i) => if h : i.val + 1 < ℓ then .inl (.inl ⟨i.val + 1, h⟩) else .inl (.inr ())
  | .inl (.inr _) => .inl (.inr ())
  | .inr (.inl _) => .inl (.inr ())
  | .inr (.inr (.inl j)) => .inl (.inl (π j))
  | .inr (.inr (.inr (.inl j))) => .inl (.inl (σ j))
  | .inr (.inr (.inr (.inr _))) => .inl (.inr ())

theorem par_adj (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) (x : Vert ℓ c b g d) (h : x ≠ .inl (.inr ())) :
    Arc π σ x (par π σ x) ∨ Arc π σ (par π σ x) x := by
  rcases x with (i | u) | (i | (j | (j | j)))
  · left
    simp only [par]
    split_ifs with q
    · rfl
    · show i.val + 1 = ℓ
      omega
  · exact (h rfl).elim
  · exact .inl trivial
  · exact .inr rfl
  · exact .inl rfl
  · exact .inr trivial

theorem adj_par (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) (x y : Vert ℓ c b g d) (h : Arc π σ x y) :
    (x ≠ .inl (.inr ()) ∧ y = par π σ x) ∨ (y ≠ .inl (.inr ()) ∧ x = par π σ y) := by
  rcases x with (i | u) | (i | (i | (i | i))) <;> rcases y with (j | v) | (j | (j | (j | j))) <;>
    first
    | exact False.elim h
    | skip
  · have h : i.val + 1 = j.val := h
    refine .inl ⟨by simp, ?_⟩
    simp only [par]
    rw [dif_pos (by omega)]
    congr 2
    exact Fin.ext h.symm
  · have h : i.val + 1 = ℓ := h
    refine .inl ⟨by simp, ?_⟩
    simp only [par]
    rw [dif_neg (by omega)]
  · have h : π j = i := h
    exact .inr ⟨by simp, by simp only [par, h]⟩
  · exact .inr ⟨by simp, rfl⟩
  · exact .inl ⟨by simp, rfl⟩
  · have h : σ i = j := h
    exact .inl ⟨by simp, by simp only [par, h]⟩

theorem asym (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) (x y : Vert ℓ c b g d) (h : Arc π σ x y) :
    ¬ Arc π σ y x := by
  rcases x with (i | u) | (i | (i | (i | i))) <;> rcases y with (j | v) | (j | (j | (j | j))) <;>
    first
    | exact False.elim h
    | (intro h'; exact False.elim h')
    | skip
  have h : i.val + 1 = j.val := h
  intro h'
  have h' : j.val + 1 = i.val := h'
  omega

theorem ne_of_adj (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) (x y : Vert ℓ c b g d) (h : Arc π σ x y) :
    x ≠ y := by
  rintro rfl
  exact asym π σ _ _ h h

theorem reach (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) (x : Vert ℓ c b g d) :
    (fromRel (tree c d π σ).Adj).Reachable x (.inl (.inr ())) := by
  have go : ∀ x : Vert ℓ c b g d, x ≠ .inl (.inr ()) →
      (fromRel (tree c d π σ).Adj).Reachable x (par π σ x) := by
    intro x hx
    apply SimpleGraph.Adj.reachable
    rw [fromRel_adj]
    have := par_adj π σ x hx
    refine ⟨?_, this⟩
    rcases this with a | a
    · exact ne_of_adj π σ _ _ a
    · exact (ne_of_adj π σ _ _ a).symm
  have spine : ∀ n, ∀ i : Fin ℓ, ℓ ≤ i.val + 1 + n →
      (fromRel (tree c d π σ).Adj).Reachable (.inl (.inl i)) (.inl (.inr ())) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have h := go (.inl (.inl i)) (by simp)
      simp only [par] at h
      rwa [dif_neg (by omega)] at h
    | succ n ih =>
      intro i hi
      have h := go (.inl (.inl i)) (by simp)
      simp only [par] at h
      split_ifs at h with q
      · exact h.trans (ih _ (by simp only; omega))
      · exact h
  rcases x with (i | u) | (i | (j | (j | j)))
  · exact spine ℓ i (by omega)
  · exact .refl _
  · exact go (.inr (.inl i)) (by simp)
  · exact (go (.inr (.inr (.inl j))) (by simp)).trans (spine ℓ (π j) (by omega))
  · exact (go (.inr (.inr (.inr (.inl j)))) (by simp)).trans (spine ℓ (σ j) (by omega))
  · exact go (.inr (.inr (.inr (.inr j)))) (by simp)

theorem isOrientedTree (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) : IsOrientedTree (tree c d π σ) := by
  refine ⟨asym π σ, SupTree.tree_of_parent (.inl (.inr ())) (par π σ) ?_ ?_⟩
  · have : Nonempty (Vert ℓ c b g d) := ⟨.inl (.inr ())⟩
    exact ⟨fun x y => (reach π σ x).trans (reach π σ y).symm⟩
  · intro x y h
    rcases ((fromRel_adj _ _ _).mp h).2 with a | a
    · exact adj_par π σ x y a
    · exact (adj_par π σ y x a).symm

theorem catTree (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c) (one : 1 ≤ b + g + d) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ)
    (fine : Fine ℓ c b g d) (V : Type) [Fintype V] (G : Digraph V)
    (chi : ((2 * Fintype.card (Vert ℓ c b g d) - 2 : ℕ) : ℕ∞) ≤ (fromRel G.Adj).chromaticNumber) :
    ContainsSubdigraph G (tree c d π σ) := by
  rw [size] at chi
  let n := Fintype.equivFin V
  obtain ⟨A, hA⟩ : ∃ A : V → V → Prop, ∀ x y, A x y ↔ G.Adj x y ∧ x ≠ y ∧ (G.Adj y x → n x < n y) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have o : ∀ x y, A x y → ¬ A y x := by
    intro x y h h'
    obtain ⟨a, -, u⟩ := (hA _ _).mp h
    obtain ⟨a', -, u'⟩ := (hA _ _).mp h'
    exact lt_asymm (u a') (u' a)
  have high : ¬ Col A univ (2 * (ℓ + 1 + c + b + g + d) - 3) := by
    rintro ⟨f, lt, pr⟩
    have one : ∀ x y, x ≠ y → G.Adj x y → f x ≠ f y := by
      intro x y ne a
      by_cases back : G.Adj y x
      · rcases lt_trichotomy (n x) (n y) with q | q | q
        · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun _ => q⟩)
        · exact (ne (n.injective q)).elim
        · exact (pr y (mem_univ _) x (mem_univ _) ((hA _ _).mpr ⟨back, ne.symm, fun _ => q⟩)).symm
      · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun h => (back h).elim⟩)
    have col : (fromRel G.Adj).Colorable (2 * (ℓ + 1 + c + b + g + d) - 3) :=
      ⟨Coloring.mk (fun x => ⟨f x, lt x (mem_univ _)⟩) (by
        intro x y a e
        obtain ⟨ne, a⟩ := (fromRel_adj _ _ _).mp a
        have e := congrArg Fin.val e
        rcases a with a | a
        · exact one x y ne a e
        · exact one y x ne.symm a e.symm)⟩
    have le := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
    have : 2 * (ℓ + 1 + c + b + g + d) - 2 ≤ 2 * (ℓ + 1 + c + b + g + d) - 3 := by exact_mod_cast le
    omega
  obtain ⟨f, inj, hf⟩ := catFine o hℓ hc one π σ fine univ high
  exact ⟨f, inj, fun x y h => ((hA _ _).mp (hf x y h)).1⟩

/-- Burr's bound, official definitions, for every copy `T` of the tree on `Fin k`. -/
theorem catFin (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c) (one : 1 ≤ b + g + d) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ)
    (fine : Fine ℓ c b g d)
    (k : ℕ) (T : Digraph (Fin k)) (φ : Vert ℓ c b g d ≃ Fin k)
    (iso : ∀ x y, (tree c d π σ).Adj x y ↔ T.Adj (φ x) (φ y)) :
    k = ℓ + 1 + c + b + g + d ∧ IsOrientedTree T ∧ ∀ (V : Type) [Fintype V] (G : Digraph V),
      ((2 * k - 2 : ℕ) : ℕ∞) ≤ (fromRel G.Adj).chromaticNumber → ContainsSubdigraph G T := by
  have hk : Fintype.card (Vert ℓ c b g d) = k := by simpa using Fintype.card_congr φ
  refine ⟨hk ▸ size, ⟨?_, ?_⟩, ?_⟩
  · intro x y h h'
    rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, ← iso] at h h'
    exact asym π σ _ _ h h'
  · have e : fromRel (tree c d π σ).Adj ≃g fromRel T.Adj :=
      { toEquiv := φ
        map_rel_iff' := by
          intro x y
          simp only [fromRel_adj, iso, ne_eq, EmbeddingLike.apply_eq_iff_eq] }
    exact e.isTree_iff.mp (isOrientedTree π σ).2
  · intro V _ G chi
    rw [← hk] at chi
    obtain ⟨f, inj, hf⟩ := catTree hℓ hc one π σ fine V G chi
    refine ⟨f ∘ φ.symm, inj.comp φ.symm.injective, ?_⟩
    intro x y h
    apply hf
    rw [iso]
    simpa using h
end CLBurrCat

end

end

section
namespace CLBurrCat
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs SimpleGraph
variable {ℓ b c g d : ℕ}

/-- Use the independent OB05 proof also for the one-position spine.
The pure case includes the previously separate zero-leaf case. -/
def Combined (ℓ c b g d : ℕ) : Prop :=
  (g = 0 ∧ d = 0) ∨
  (g = 0 ∧ ℓ+d ≤ c+1 ∧ ℓ ≤ b+2) ∨
  (d = 0 ∧ ℓ+g ≤ c+1 ∧ ℓ+g ≤ b+2) ∨
  (1 ≤ g ∧ 1 ≤ d ∧ 2*ℓ+g+d+min g d ≤ c+3 ∧ 2*ℓ+g+min g d ≤ b+3)

theorem combinedTree (hl : 1 ≤ ℓ) (hc : 1 ≤ c) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ)
    (ok : Combined ℓ c b g d) (V : Type) [Fintype V] (G : Digraph V)
    (chi : ((2 * Fintype.card (Vert ℓ c b g d) - 2 : ℕ) : ℕ∞) ≤ (fromRel G.Adj).chromaticNumber) :
    ContainsSubdigraph G (tree c d π σ) := by
  by_cases dz : d = 0
  · subst d
    rw [size] at chi
    by_cases gz : g = 0
    · subst g
      obtain ⟨f,fi,hf⟩ := SupFinal.famTreeAll hl hc π V G (by
        rw [CLBurrFam.order]
        simpa using chi)
      let p : Vert ℓ c b 0 0 → CLBurrFam.Vert ℓ c b := Sum.elim Sum.inl
        (Sum.elim (fun i => .inr (.inl i)) (Sum.elim (fun i => .inr (.inr i))
          (Sum.elim Fin.elim0 Fin.elim0)))
      have inj : Function.Injective p := by
        rintro (i|(i|(i|(i|i)))) (j|(j|(j|(j|j)))) h <;> simp [p] at h ⊢ <;>
          first | exact h | contradiction | exact Fin.elim0 i | exact Fin.elim0 j
      refine ⟨f ∘ p,fi.comp inj,fun x y a => hf _ _ ?_⟩
      rcases x with (i|i)|(i|(i|(i|i))) <;> rcases y with (j|j)|(j|(j|(j|j))) <;>
        simp [p,tree,Arc,CLBurrFam.tree] at a ⊢ <;> first | exact a | contradiction | exact Fin.elim0 i | exact Fin.elim0 j
    have lim : ℓ+g ≤ c+1 ∧ ℓ+g ≤ b+2 := by unfold Combined at ok; omega
    obtain ⟨f,fi,hf⟩ := CLBurrMid.midTreeEdge hl (by omega) π σ lim.1 lim.2 V G (by
      rw [CLBurrMid.size]
      simpa using chi)
    let p : Vert ℓ c b g 0 → CLBurrMid.Vert ℓ c b g := Sum.elim Sum.inl
      (Sum.elim (fun i => .inr (.inl i)) (Sum.elim (fun i => .inr (.inr (.inl i)))
        (Sum.elim (fun i => .inr (.inr (.inr i))) Fin.elim0)))
    have inj : Function.Injective p := by
      rintro (i|(i|(i|(i|i)))) (j|(j|(j|(j|j)))) h <;> simp [p] at h ⊢ <;>
        first | exact h | contradiction | exact Fin.elim0 i | exact Fin.elim0 j
    refine ⟨f ∘ p,fi.comp inj,fun x y a => hf _ _ ?_⟩
    rcases x with (i|i)|(i|(i|(i|i))) <;> rcases y with (j|j)|(j|(j|(j|j))) <;>
      simp [p,tree,Arc,CLBurrMid.tree,CLBurrMid.Arc] at a ⊢ <;> first | exact a | contradiction | exact Fin.elim0 i | exact Fin.elim0 j
  exact catTree hl hc (by omega) π σ (by unfold Combined at ok; unfold Fine; omega) V G chi

theorem combinedFin (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ)
    (fine : Combined ℓ c b g d)
    (k : ℕ) (T : Digraph (Fin k)) (φ : Vert ℓ c b g d ≃ Fin k)
    (iso : ∀ x y, (tree c d π σ).Adj x y ↔ T.Adj (φ x) (φ y)) :
    k = ℓ + 1 + c + b + g + d ∧ IsOrientedTree T ∧ ∀ (V : Type) [Fintype V] (G : Digraph V),
      ((2 * k - 2 : ℕ) : ℕ∞) ≤ (fromRel G.Adj).chromaticNumber → ContainsSubdigraph G T := by
  have hk : Fintype.card (Vert ℓ c b g d) = k := by simpa using Fintype.card_congr φ
  refine ⟨hk ▸ size, ⟨?_, ?_⟩, ?_⟩
  · intro x y h h'
    rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, ← iso] at h h'
    exact asym π σ _ _ h h'
  · have e : fromRel (tree c d π σ).Adj ≃g fromRel T.Adj :=
      { toEquiv := φ
        map_rel_iff' := by
          intro x y
          simp only [fromRel_adj, iso, ne_eq, EmbeddingLike.apply_eq_iff_eq] }
    exact e.isTree_iff.mp (isOrientedTree π σ).2
  · intro V _ G chi
    rw [← hk] at chi
    obtain ⟨f, inj, hf⟩ := combinedTree hℓ hc π σ fine V G chi
    refine ⟨f ∘ φ.symm, inj.comp φ.symm.injective, ?_⟩
    intro x y h
    apply hf
    rw [iso]
    simpa using h
end CLBurrCat

end

section

/-!
## A directed path followed by several mixed centres
Rafael Jerônimo de Lima e Silva with Codex. We use Claude's R23 palettes
and the second critical subgraph of midFinCore.
-/
open BurrFamilyTools
namespace MixedCentres
open CLBurrFam CLBurrThree Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {ℓ r b c g d : ℕ} {A : V → V → Prop} {B : Finset V}
abbrev Nodes (ℓ r b c g d : ℕ) :=
  (Fin ℓ ⊕ Fin r) ⊕ ((Fin g ⊕ Fin d) ⊕ (Fin b ⊕ Fin c))

def arc (π : Fin b → Fin ℓ) (τ : Fin c → Fin r) (σ : Fin g → Fin ℓ) (ρ : Fin d → Fin r) :
    Nodes ℓ r b c g d → Nodes ℓ r b c g d → Prop
  | .inl (.inl i), .inl (.inl j) => i.val+1 = j.val
  | .inl (.inl i), .inl (.inr _) => i.val+1 = ℓ
  | .inr (.inl (.inl j)), .inl (.inl i) => σ j = i
  | .inl (.inr i), .inr (.inl (.inr j)) => ρ j = i
  | .inl (.inl i), .inr (.inr (.inl j)) => π j = i
  | .inr (.inr (.inr j)), .inl (.inr i) => τ j = i
  | _, _ => False

def tree (π : Fin b → Fin ℓ) (τ : Fin c → Fin r) (σ : Fin g → Fin ℓ) (ρ : Fin d → Fin r) :
    Digraph (Nodes ℓ r b c g d) := ⟨arc π τ σ ρ⟩

theorem pair {u v : ℕ} (N : Fin u ⊕ Fin v → Finset V) (X : Finset V)
    (h : (∀ i, u ≤ (N (.inl i) \ X).card) ∧ (∀ i, v+u ≤ (N (.inr i) \ X).card) ∨
         (∀ i, u+v ≤ (N (.inl i) \ X).card) ∧ (∀ i, v ≤ (N (.inr i) \ X).card)) :
    ∃ f : Fin u ⊕ Fin v → V, Function.Injective f ∧ ∀ j, f j ∈ N j ∧ f j ∉ X := by
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · obtain ⟨a,ai,ha⟩ := pick (fun i => N (.inl i)) X (by simpa using l)
    obtain ⟨z,zi,hz⟩ := pick (fun i => N (.inr i)) (X ∪ univ.image a)
      (fun i => by rw [Fintype.card_fin]; exact CLBurrCat.shrink (r i) (CLBurrCat.imc a))
    refine ⟨Sum.elim a z, Function.Injective.sumElim ai zi ?_,?_⟩
    · exact fun i j e => (hz j).2 (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,e⟩))
    rintro (i|j)
    · exact ha i
    exact ⟨(hz j).1,fun q => (hz j).2 (mem_union_left _ q)⟩
  obtain ⟨z,zi,hz⟩ := pick (fun i => N (.inr i)) X (by simpa using r)
  obtain ⟨a,ai,ha⟩ := pick (fun i => N (.inl i)) (X ∪ univ.image z)
    (fun i => by rw [Fintype.card_fin]; exact CLBurrCat.shrink (l i) (CLBurrCat.imc z))
  refine ⟨Sum.elim a z, Function.Injective.sumElim ai zi ?_,?_⟩
  · exact fun i j e => (ha i).2 (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,e.symm⟩))
  rintro (i|j)
  · exact ⟨(ha i).1,fun q => (ha i).2 (mem_union_left _ q)⟩
  exact hz j

def Pay (ℓ r g d s t : ℕ) :=
  ((g = 0 ∨ ℓ+r+g-2 ≤ s) ∧ (d = 0 ∨ ℓ+r+g+d-2 ≤ t)) ∨
  ((g = 0 ∨ ℓ+r+g+d-2 ≤ s) ∧ (d = 0 ∨ ℓ+r+d-2 ≤ t))

variable (π : Fin b → Fin ℓ) (τ : Fin c → Fin r) (σ : Fin g → Fin ℓ) (ρ : Fin d → Fin r)

theorem fill (o : ∀ x y, A x y → ¬ A y x) (hl : 1 ≤ ℓ) (hr : 1 ≤ r)
    {s t : ℕ} (pay : Pay ℓ r g d s t) {P : ℕ → V} (p : Path A B ℓ P)
    {f : Fin r → V} (fi : Function.Injective f)
    (mf : ∀ i, f i ∈ B.filter (A (P (ℓ-1))) ∧ f i ∉ (range ℓ).image P)
    (hi : ∀ i < ℓ, s ≤ (B.filter (fun y => A y (P i))).card)
    (ho : ∀ i, t ≤ (B.filter (A (f i))).card)
    (free :
      (∀ i < ℓ, r+b+g+d ≤ (B.filter (A (P i)) \ (range ℓ).image P).card) ∧
      (∀ i, ℓ+r+b+c+g+d-1 ≤ (B.filter (fun y => A y (f i))).card) ∨
      (∀ i < ℓ, ℓ+r+b+c+g+d-1 ≤ (B.filter (A (P i))).card) ∧
      (∀ i, ℓ+r+c+g+d-1 ≤ (B.filter (fun y => A y (f i))).card)) :
    Within A B (arc π τ σ ρ) := by
  let X := (range ℓ).image P ∪ univ.image f
  have xc : X.card ≤ ℓ+r := (card_union_le _ _).trans (Nat.add_le_add p.card.le (CLBurrCat.imc f))
  have xp (i) (h : i < ℓ) : P i ∈ X := mem_union_left _ (mem_img h)
  have xf (i) : f i ∈ X := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have irr (x) : ¬ A x x := fun h => o _ _ h h
  have ax (i) := (mem_filter.mp (mf i).1).2
  have nx (i) (h : i < ℓ) : ∃ v ∈ X, A (P i) v := by
    by_cases k : i+1 < ℓ
    · exact ⟨_,xp _ k,p.2.2 _ k⟩
    rw [show i = ℓ-1 by omega]
    exact ⟨_,xf ⟨0,hr⟩,ax _⟩
  let N : Fin g ⊕ Fin d → Finset V := Sum.elim
    (fun j => B.filter (fun y => A y (P (σ j)))) (fun j => B.filter (A (f (ρ j))))
  have ig (j : Fin g) (a) (h : ℓ+r+a-2 ≤ s) : a ≤ (N (.inl j) \ X).card := by
    obtain ⟨v,vx,z⟩ := nx _ (σ j).2
    have := hi _ (σ j).2
    change a ≤ (B.filter (fun y => A y (P (σ j))) \ X).card
    exact CLBurrMid.room2 (m := ℓ+r-2) (xp _ (σ j).2) vx (fun e => irr v (e ▸ z))
      (fun e => irr _ (mem_filter.mp e).2) (fun e => o _ _ z (mem_filter.mp e).2)
      (by omega) (by omega)
  have od (j : Fin d) (a) (h : ℓ+r+a-2 ≤ t) : a ≤ (N (.inr j) \ X).card := by
    have := ho (ρ j)
    change a ≤ (B.filter (A (f (ρ j))) \ X).card
    exact CLBurrMid.room2 (m := ℓ+r-2) (xf (ρ j)) (xp _ (by omega : ℓ-1 < ℓ))
      (fun e => irr _ (e.symm ▸ ax (ρ j))) (fun e => irr _ (mem_filter.mp e).2)
      (fun e => o _ _ (ax (ρ j)) (mem_filter.mp e).2) (by omega) (by omega)
  obtain ⟨u,ui,mu⟩ := pair N X (by
    rcases pay with ⟨l,r⟩|⟨l,r⟩
    · exact .inl ⟨fun i => ig i _ (by have := i.2; omega),fun i => od i _ (by have := i.2; omega)⟩
    exact .inr ⟨fun i => ig i _ (by have := i.2; omega),fun i => od i _ (by have := i.2; omega)⟩)
  let Y := X ∪ univ.image u
  have uc : (univ.image u).card ≤ g+d := by simpa using card_image_le (s := univ) (f := u)
  have yc : Y.card ≤ ℓ+r+g+d := (card_union_le _ _).trans ((Nat.add_le_add xc uc).trans (by omega))
  let J : Fin b ⊕ Fin c → Finset V := Sum.elim
    (fun i => B.filter (A (P (π i)))) (fun j => B.filter (fun y => A y (f (τ j))))
  have ij (j : Fin c) (a) (h : ℓ+r+a+g+d-1 ≤ (B.filter (fun y => A y (f (τ j)))).card) :
      a ≤ (J (.inr j) \ Y).card := by
    change a ≤ (B.filter (fun y => A y (f (τ j))) \ Y).card
    exact room (m := ℓ+r+g+d-1) (mem_union_left _ (xf (τ j)))
      (fun e => irr _ (mem_filter.mp e).2) (by omega) (by omega)
  obtain ⟨v,vi,mv⟩ := pair J Y (by
    rcases free with ⟨l,rr⟩|⟨l,rr⟩
    · left
      constructor
      · intro i
        have a := l _ (π i).2
        change b ≤ (B.filter (A (P (π i))) \ Y).card
        exact CLBurrCat.shrink (CLBurrCat.shrink (by omega) (CLBurrCat.imc f)) uc
      intro j
      exact ij j _ (by have := rr (τ j); omega)
    right
    refine ⟨?_,fun j => ij j _ (rr _)⟩
    intro i
    have := l _ (π i).2
    change b+c ≤ (B.filter (A (P (π i))) \ Y).card
    exact room (m := ℓ+r+g+d-1) (mem_union_left _ (xp _ (π i).2))
      (fun e => irr _ (mem_filter.mp e).2) (by omega) (by omega))
  let w : Fin ℓ ⊕ Fin r → V := Sum.elim (fun i => P i) f
  have wx : ∀ i, w i ∈ X := by rintro (i|j); exact xp _ i.2; exact xf j
  have wi : Function.Injective w := by
    refine Function.Injective.sumElim ?_ fi ?_
    · exact fun i j h => Fin.ext (p.1 (mem_range.mpr i.2) (mem_range.mpr j.2) h)
    exact fun i j h => (mf j).2 (h ▸ mem_img i.2)
  refine ⟨Sum.elim w (Sum.elim u v),Function.Injective.sumElim wi
    (Function.Injective.sumElim ui vi ?_) ?_,?_,?_⟩
  · exact fun i j h => (mv j).2 (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,h⟩))
  · rintro i (j|j) h
    · change w i = u j at h
      exact (mu j).2 (h ▸ wx i)
    change w i = v j at h
    exact (mv j).2 (mem_union_left _ (h ▸ wx i))
  · rintro ((i|i)|((j|j)|(j|j)))
    · exact p.2.1 _ i.2
    · exact (mem_filter.mp (mf i).1).1
    · exact (mem_filter.mp (mu (.inl j)).1).1
    · exact (mem_filter.mp (mu (.inr j)).1).1
    · exact (mem_filter.mp (mv (.inl j)).1).1
    exact (mem_filter.mp (mv (.inr j)).1).1
  rintro ((i|i)|((i|i)|(i|i))) ((j|j)|((j|j)|(j|j))) h <;> simp only [arc] at h <;> try contradiction
  · have a := p.2.2 i (by omega)
    rw [h] at a
    exact a
  · change A (P i.val) (f j)
    rw [show i.val = ℓ-1 by omega]
    exact ax j
  · subst i
    exact (mem_filter.mp (mv (.inl j)).1).2
  · subst i
    exact (mem_filter.mp (mu (.inr j)).1).2
  · subst j
    exact (mem_filter.mp (mu (.inl i)).1).2
  subst j
  exact (mem_filter.mp (mv (.inr i)).1).2
end MixedCentres

end

section
open BurrFamilyTools
namespace MixedCentres
open CLBurrFam CLBurrThree Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {ℓ r b c g d : ℕ} {A : V → V → Prop}

def Budget (ℓ r b c g d : ℕ) : Prop :=
  ∃ s t : ℕ, Pay ℓ r g d s t ∧
    let F := (2*s-1)+(2*t-1)
    F+ℓ ≤ 2*c+1 ∧ F+r ≤ 2*b+1 ∧ F+1 ≤ b+c+g+d

theorem mixedRel [Fintype V] (o : ∀ x y, A x y → ¬ A y x) (hl : 1 ≤ ℓ) (hr : 1 ≤ r)
    (π : Fin b → Fin ℓ) (τ : Fin c → Fin r) (σ : Fin g → Fin ℓ) (ρ : Fin d → Fin r)
    (budget : Budget ℓ r b c g d) (S : Finset V)
    (high : ¬ Col A S (2*(ℓ+r+b+c+g+d)-3)) :
    ∃ f, Function.Injective f ∧ ∀ i j, arc π τ σ ρ i j → A (f i) (f j) := by
  obtain ⟨s,t,pay,cost,gap,roomy⟩ := budget
  let k := ℓ+r+b+c+g+d
  let L := 2*k-3-((2*s-1)+(2*t-1))
  obtain ⟨B, -, -, bad, deg⟩ := crit o high
  suffices Within A B (arc π τ σ ρ) by
    obtain ⟨f,i,_,h⟩ := this
    exact ⟨f,i,h⟩
  by_contra no
  have hL : L+(2*s-1)+(2*t-1) ≤ 2*k-3 := by unfold L k; omega
  let I := B.filter (fun x => s ≤ (B.filter (fun y => A y x)).card)
  let W := I.filter (fun x => t ≤ (B.filter (A x)).card)
  have hard : ¬ Col A W L := by
    intro col
    have c2 : Col A (I.filter (fun x => ¬ t ≤ (B.filter (A x)).card)) (2 * t - 1) := by
      have h := CLBurrCat.flipC (A := A) (CLBurrCat.lowCol (A := fun x y => A y x) (fun x y h h' => o _ _ h h') B t)
      obtain ⟨f, l, p⟩ := h
      have sub : I.filter (fun x => ¬ t ≤ (B.filter (A x)).card) ⊆
          B.filter (fun x => ¬ t ≤ (B.filter (A x)).card) := filter_subset_filter _ (filter_subset _ _)
      exact ⟨f, fun x hx => l x (sub hx), fun x hx y hy => p x (sub hx) y (sub hy)⟩
    have c3 : Col A I (L + (2 * t - 1)) := glue (p := fun x => t ≤ (B.filter (A x)).card) col c2
    exact bad (monoCol (glue (p := fun x => s ≤ (B.filter (fun y => A y x)).card) c3 (CLBurrCat.lowCol o B s))
      (by unfold k at hL; omega))
  obtain ⟨D, ds, -, nd, dd⟩ := crit o hard
  have Din : ∀ x ∈ D, s ≤ (B.filter (fun y => A y x)).card := fun x hx =>
    (mem_filter.mp (mem_filter.mp (ds hx)).1).2
  have Dout : ∀ x ∈ D, t ≤ (B.filter (A x)).card := fun x hx => (mem_filter.mp (ds hx)).2
  have DB : D ⊆ B := ds.trans ((filter_subset _ _).trans (filter_subset _ _))
  let m := fun x => (B.filter (fun y => A y x)).card < k-1
  let H := D.filter m
  let W' := D.filter (fun x => ¬ m x)
  have outB (x) (hx : x ∈ H) : k-1 ≤ (B.filter (A x)).card := by
    obtain ⟨xd,u⟩ := mem_filter.mp hx
    change (B.filter (fun y => A y x)).card < k-1 at u
    have := deg x (DB xd)
    unfold k at *
    omega
  have noPath : ¬ ∃ P, Path A H ℓ P := by
    apply closedEnds (s := r-1) hl (filter_subset _ _)
    · intro x hx
      obtain ⟨xd,u⟩ := mem_filter.mp hx
      change (B.filter (fun y => A y x)).card < k-1 at u
      have := dd x xd
      have i := card_le_card (filter_subset_filter (fun w => A w x) DB)
      unfold L k at *
      omega
    intro P p
    let E := (D.filter (A (P (ℓ-1))) \ (range ℓ).image P).filter
      (fun e => ℓ+r+c+g+d-1 ≤ (B.filter (fun y => A y e)).card)
    have small : E.card ≤ r-1 := by
      by_contra h
      obtain ⟨f,fi,mf⟩ := pick (fun _ : Fin r => E) ∅ (by simp; omega)
      have a (i) := mem_filter.mp (mf i).1
      have v (i) := mem_sdiff.mp (a i).1
      have z (i) := mem_filter.mp (v i).1
      have pd (i) (hi : i < ℓ) := (mem_filter.mp (p.2.1 i hi)).1
      exact no (fill π τ σ ρ o hl hr pay (P := P)
        ⟨p.1,fun i hi => DB (pd i hi),p.2.2⟩ fi
        (fun i => ⟨mem_filter.mpr ⟨DB (z i).1,(z i).2⟩,(v i).2⟩)
        (fun i hi => Din _ (pd i hi)) (fun i => Dout _ (z i).1)
        (.inr ⟨fun i hi => outB _ (p.2.1 i hi),fun i => (a i).2⟩))
    refine ⟨E,small,?_⟩
    intro y yd a fresh ny
    have lo : (B.filter (fun w => A w y)).card < ℓ+r+c+g+d-1 := by
      by_contra! h
      apply ny
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨yd,a⟩,?_⟩,h⟩
      intro q
      obtain ⟨i,hi,e⟩ := mem_image.mp q
      exact fresh i (mem_range.mp hi) e
    have i := card_le_card (filter_subset_filter (fun w => A w y) DB)
    have := dd y yd
    refine ⟨mem_filter.mpr ⟨yd,?_⟩,?_⟩
    · unfold m k; omega
    unfold L k at *
    omega
  have low : Col A W' (2*(ℓ+r+b+g+d)-3) := by
    by_contra hard'
    obtain ⟨P,p,supply⟩ := inside (n := ℓ) o (by omega) (by omega) hard'
    have sub : W' ⊆ D := filter_subset _ _
    have a : W' ⊆ B := sub.trans DB
    have lt : ℓ-1 < ℓ := by omega
    obtain ⟨f,fi,mf⟩ := pick (fun _ : Fin r => W'.filter (A (P (ℓ-1)))) ((range ℓ).image P)
      (by intro i; rw [Fintype.card_fin]; have := supply _ lt; omega)
    have z (i) := mem_filter.mp (mf i).1
    apply no
    refine fill π τ σ ρ o hl hr pay (P := P) ⟨p.1,fun i hi => a (p.2.1 _ hi),p.2.2⟩ fi
      (fun i => ⟨mem_filter.mpr ⟨a (z i).1,(z i).2⟩,(mf i).2⟩)
      (fun i hi => Din _ (sub (p.2.1 _ hi))) (fun i => Dout _ (sub (z i).1)) (.inl ⟨?_,?_⟩)
    · intro i hi
      have := supply i hi
      exact le_trans (by omega : r+b+g+d ≤ (W'.filter (A (P i)) \ (range ℓ).image P).card)
        (card_le_card (sdiff_subset_sdiff (filter_subset_filter _ a) (by exact Subset.rfl)))
    exact fun i => le_of_not_gt (mem_filter.mp (z i).1).2
  have hc : Col A H (ℓ-1) := by
    by_contra h
    exact noPath (long o hl h)
  exact nd (monoCol (glue (p := m) hc low) (by unfold L k; omega))
end MixedCentres

end

section
open BurrFamilyTools
namespace MixedCentres
open CLBurrFam CLBurrThree Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {ℓ r b c g d : ℕ}

theorem size : Fintype.card (Nodes ℓ r b c g d) = ℓ + r + b + c + g + d := by
  simp [Nodes]
  omega

theorem oriented (hl : 1 ≤ ℓ) (π : Fin b → Fin ℓ) (τ : Fin c → Fin r) (σ : Fin g → Fin ℓ)
    (ρ : Fin d → Fin r) : IsOrientedTree (tree π τ σ ρ) := by
  let G := fromRel (tree π τ σ ρ).Adj
  let a : Fin ℓ → Nodes ℓ r b c g d := fun i => .inl (.inl i)
  let e : Fin r → Nodes ℓ r b c g d := fun i => .inl (.inr i)
  let z : Fin ℓ := ⟨ℓ-1,by omega⟩
  have asym : ∀ x y, (tree π τ σ ρ).Adj x y → ¬(tree π τ σ ρ).Adj y x := by
    rintro ((i|i)|((i|i)|(i|i))) ((j|j)|((j|j)|(j|j))) <;> simp [tree,arc]; omega
  have adj : ∀ x y, (tree π τ σ ρ).Adj x y → G.Adj x y :=
    fun x y h => (fromRel_adj _ _ _).mpr ⟨by rintro rfl; exact asym _ _ h h,.inl h⟩
  have last (i : Fin r) : G.Adj (a z) (e i) := adj _ _ (show ℓ-1+1=ℓ by omega)
  have toEnd (i : Fin ℓ) : G.Reachable (a i) (a z) := by
    have aux (n : ℕ) (j : Fin ℓ) (h : ℓ ≤ j.val+n) : G.Reachable (a j) (a z) := by
      induction n generalizing j with
      | zero => omega
      | succ n ih =>
        by_cases v : j.val + 1 < ℓ
        · exact (adj (a j) (a ⟨j.val+1,v⟩) rfl).reachable.trans (ih _ (by simp; omega))
        have same : j = z := Fin.ext (show j.val=ℓ-1 by omega)
        rw [same]
    exact aux ℓ i (by omega)
  have reach : ∀ x, G.Reachable x (a z) := by
    rintro ((i|i)|((j|j)|(j|j)))
    · exact toEnd i
    · exact (last i).symm.reachable
    · exact (adj (.inr (.inl (.inl j))) (a (σ j)) rfl).reachable.trans (toEnd _)
    · exact (adj (e (ρ j)) (.inr (.inl (.inr j))) rfl).symm.reachable.trans (last _).symm.reachable
    · exact (adj (a (π j)) (.inr (.inr (.inl j))) rfl).symm.reachable.trans (toEnd _)
    exact (adj (.inr (.inr (.inr j))) (e (τ j)) rfl).reachable.trans (last _).symm.reachable
  let par : Nodes ℓ r b c g d → Nodes ℓ r b c g d :=
    Sum.elim (Sum.elim (fun i => if h : i.val+1 < ℓ then a ⟨i.val+1,h⟩ else a z)
      (fun _ => a z)) (Sum.elim (Sum.elim (fun i => a (σ i)) (fun i => e (ρ i)))
      (Sum.elim (fun i => a (π i)) (fun i => e (τ i))))
  have edge : ∀ x y, (tree π τ σ ρ).Adj x y →
      (x ≠ a z ∧ y = par x) ∨ (y ≠ a z ∧ x = par y) := by
    rintro ((i|i)|((i|i)|(i|i))) ((j|j)|((j|j)|(j|j))) h <;>
      simp only [tree,arc] at h <;> try contradiction
    · left
      have lt : i.val + 1 < ℓ := by omega
      simp [a,par,z,lt,Fin.ext_iff]
      omega
    · right
      simp [a,par,z,Fin.ext_iff]
      omega
    · subst i; exact .inr ⟨by simp [a],rfl⟩
    · subst i; exact .inr ⟨by simp [a],rfl⟩
    · subst j; exact .inl ⟨by simp [a],rfl⟩
    subst j; exact .inl ⟨by simp [a],rfl⟩
  refine ⟨asym, SupTree.tree_of_parent (a z) par ?_ ?_⟩
  · let _ : Nonempty (Nodes ℓ r b c g d) := ⟨a z⟩
    exact ⟨fun x y => (reach x).trans (reach y).symm⟩
  intro x y h
  rcases ((fromRel_adj _ _ _).mp h).2 with v|v
  · exact edge _ _ v
  exact (edge _ _ v).symm

theorem mixedTree (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (π : Fin b → Fin ℓ) (τ : Fin c → Fin r)
    (σ : Fin g → Fin ℓ) (ρ : Fin d → Fin r)
    (fine : Budget ℓ r b c g d) (V : Type) [Fintype V] (G : Digraph V)
    (chi : ((2 * Fintype.card (Nodes ℓ r b c g d) - 2 : ℕ) : ℕ∞) ≤ (fromRel G.Adj).chromaticNumber) :
    ContainsSubdigraph G (tree π τ σ ρ) := by
  rw [size] at chi
  let n := Fintype.equivFin V
  obtain ⟨A, hA⟩ : ∃ A : V → V → Prop, ∀ x y, A x y ↔ G.Adj x y ∧ x ≠ y ∧ (G.Adj y x → n x < n y) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have o : ∀ x y, A x y → ¬ A y x := by
    intro x y h h'
    obtain ⟨a, -, u⟩ := (hA _ _).mp h
    obtain ⟨a', -, u'⟩ := (hA _ _).mp h'
    exact lt_asymm (u a') (u' a)
  have high : ¬ Col A univ (2 * (ℓ + r + b + c + g + d) - 3) := by
    rintro ⟨f, lt, pr⟩
    have one : ∀ x y, x ≠ y → G.Adj x y → f x ≠ f y := by
      intro x y ne a
      by_cases back : G.Adj y x
      · rcases lt_trichotomy (n x) (n y) with q | q | q
        · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun _ => q⟩)
        · exact (ne (n.injective q)).elim
        · exact (pr y (mem_univ _) x (mem_univ _) ((hA _ _).mpr ⟨back, ne.symm, fun _ => q⟩)).symm
      · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun h => (back h).elim⟩)
    have col : (fromRel G.Adj).Colorable (2 * (ℓ + r + b + c + g + d) - 3) :=
      ⟨Coloring.mk (fun x => ⟨f x, lt x (mem_univ _)⟩) (by
        intro x y a e
        obtain ⟨ne, a⟩ := (fromRel_adj _ _ _).mp a
        have e := congrArg Fin.val e
        rcases a with a | a
        · exact one x y ne a e
        · exact one y x ne.symm a e.symm)⟩
    have le := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
    have : 2 * (ℓ + r + b + c + g + d) - 2 ≤ 2 * (ℓ + r + b + c + g + d) - 3 := by exact_mod_cast le
    omega
  obtain ⟨f, inj, hf⟩ := mixedRel o hℓ hr π τ σ ρ fine univ high
  exact ⟨f, inj, fun x y h => ((hA _ _).mp (hf x y h)).1⟩

/-- Burr's bound, official definitions, for every copy `T` of the tree on `Fin k`. -/
theorem mixedFin (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (π : Fin b → Fin ℓ) (τ : Fin c → Fin r)
    (σ : Fin g → Fin ℓ) (ρ : Fin d → Fin r)
    (fine : Budget ℓ r b c g d)
    (k : ℕ) (T : Digraph (Fin k)) (φ : Nodes ℓ r b c g d ≃ Fin k)
    (iso : ∀ x y, (tree π τ σ ρ).Adj x y ↔ T.Adj (φ x) (φ y)) :
    k = ℓ + r + b + c + g + d ∧ IsOrientedTree T ∧ ∀ (V : Type) [Fintype V] (G : Digraph V),
      ((2 * k - 2 : ℕ) : ℕ∞) ≤ (fromRel G.Adj).chromaticNumber → ContainsSubdigraph G T := by
  have hk : Fintype.card (Nodes ℓ r b c g d) = k := by simpa using Fintype.card_congr φ
  refine ⟨hk ▸ size, ⟨?_, ?_⟩, ?_⟩
  · intro x y h h'
    rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, ← iso] at h h'
    exact (oriented hℓ π τ σ ρ).1 _ _ h h'
  · have e : fromRel (tree π τ σ ρ).Adj ≃g fromRel T.Adj :=
      { toEquiv := φ
        map_rel_iff' := by
          intro x y
          simp only [fromRel_adj, iso, ne_eq, EmbeddingLike.apply_eq_iff_eq] }
    exact e.isTree_iff.mp (oriented hℓ π τ σ ρ).2
  · intro V _ G chi
    rw [← hk] at chi
    obtain ⟨f, inj, hf⟩ := mixedTree hℓ hr π τ σ ρ fine V G chi
    refine ⟨f ∘ φ.symm, inj.comp φ.symm.injective, ?_⟩
    intro x y h
    apply hf
    rw [iso]
    simpa using h
end MixedCentres

end

section
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs SimpleGraph
namespace MixedCentres
variable {ℓ r b c g d : ℕ}

/-- The mixed-centre theorem also holds after reversing every arc. -/
def reverse {V : Type} (G : Digraph V) : Digraph V := ⟨fun x y => G.Adj y x⟩

theorem sameGraph {V : Type} (G : Digraph V) : fromRel (reverse G).Adj = fromRel G.Adj := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  rw [fromRel_adj,fromRel_adj]
  exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)

theorem dual {k n : ℕ} {T : Digraph (Fin k)}
    (h : k = n ∧ IsOrientedTree T ∧ ∀ (V : Type) [Fintype V] (G : Digraph V),
      ((2 * k - 2 : ℕ) : ℕ∞) ≤ (fromRel G.Adj).chromaticNumber → ContainsSubdigraph G T) :
    k = n ∧ IsOrientedTree (reverse T) ∧ ∀ (V : Type) [Fintype V] (G : Digraph V),
      ((2 * k - 2 : ℕ) : ℕ∞) ≤ (fromRel G.Adj).chromaticNumber → ContainsSubdigraph G (reverse T) := by
  refine ⟨h.1,⟨fun x y => h.2.1.1 y x,by rw [sameGraph]; exact h.2.1.2⟩,?_⟩
  intro V _ G hi
  obtain ⟨f,i,a⟩ := h.2.2 V (reverse G) (by rw [sameGraph]; exact hi)
  exact ⟨f,i,fun x y e => a y x e⟩

/-- Usable cost when the path itself has no input leaves. -/
theorem outputs (hl : 1 ≤ ℓ) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (cb : 2*(ℓ+r+d-2)+ℓ ≤ 2*c+2) (bb : 2*(ℓ+r+d-2)+r ≤ 2*b+2) :
    Budget ℓ r b c 0 d := by
  refine ⟨0,ℓ+r+d-2,.inl ⟨.inl rfl,.inr (by omega)⟩,?_⟩
  dsimp
  omega

/-- Both families of first-stage requests are nonempty. -/
theorem bothSigns (hl : 1 ≤ ℓ) (hr : 1 ≤ r) (hg : 1 ≤ g) (hd : 1 ≤ d)
    (cb : 2*(2*(ℓ+r-2)+g+d+min g d)+ℓ ≤ 2*c+3)
    (bb : 2*(2*(ℓ+r-2)+g+d+min g d)+r ≤ 2*b+3) :
    Budget ℓ r b c g d := by
  rcases le_total g d with h|h
  · exact ⟨ℓ+r+g-2,ℓ+r+g+d-2,.inl ⟨.inr le_rfl,.inr le_rfl⟩,by dsimp; omega⟩
  exact ⟨ℓ+r+g+d-2,ℓ+r+d-2,.inr ⟨.inr le_rfl,.inr le_rfl⟩,by dsimp; omega⟩
end MixedCentres

end

/- R25 by Claude (CL-20261223-009), followed by the two-step extension by Rafael and Codex. -/
section

/-!
# CL-BURR-R25: a balance deficit in the closed set

In `CLBurrCat.closedLimit` the degree balance `L - 2q` must be nonnegative. Here it may be negative, up to
`-2s` with `s+1 ≤ ℓ/2`, if `q` is large. Every vertex of the spine that does not send to the end `x`
saves one in-neighbour of `x`; in a minimal closed set there is a spine alternating between `N⁻(x)` and
its complement, for `x` of maximal in-degree.
-/

open BurrFamilyTools
namespace CLBurrCat
open Finset SimpleGraph CLBurrThree CLBurrFam CLBurrPath SupAll
open CLBurrMid (room2 Xcard chain degen)
open scoped Classical

variable {V : Type} {A : V → V → Prop} {B : Finset V} {ℓ c b g d : ℕ}

/-- In an oriented graph, few vertices of `X` can keep many out-neighbours inside `X`. -/
theorem fewInner (o : ∀ x y, A x y → ¬ A y x) {X Y : Finset V} (sub : Y ⊆ X) {r : ℕ}
    (h : ∀ a ∈ Y, r ≤ (X.filter (A a)).card) (ne : Y.Nonempty) : Y.card + 2 * r + 1 ≤ 2 * X.card := by
  have split : ∀ a ∈ Y, (X.filter (A a)).card ≤ (Y.filter (A a)).card + (X.card - Y.card) := by
    intro a _
    have h1 : X.filter (A a) ⊆ Y.filter (A a) ∪ (X \ Y) := by
      intro z hz
      obtain ⟨zX, az⟩ := mem_filter.mp hz
      by_cases zY : z ∈ Y
      · exact mem_union_left _ (mem_filter.mpr ⟨zY, az⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨zX, zY⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rwa [card_sdiff_of_subset sub] at h2
  have inner : ∀ a ∈ Y, (Y.filter (A a)).card + (Y.filter (fun y => A y a)).card ≤ Y.card - 1 := by
    intro a ha
    have dis : Disjoint (Y.filter (A a)) (Y.filter (fun y => A y a)) :=
      disjoint_left.mpr fun z h1 h2 => o _ _ (mem_filter.mp h1).2 (mem_filter.mp h2).2
    rw [← card_union_of_disjoint dis, ← card_erase_of_mem ha]
    refine card_le_card fun z hz => ?_
    rcases mem_union.mp hz with h | h
    · obtain ⟨m, p⟩ := mem_filter.mp h
      exact mem_erase.mpr ⟨by rintro rfl; exact o _ _ p p, m⟩
    · obtain ⟨m, p⟩ := mem_filter.mp h
      exact mem_erase.mpr ⟨by rintro rfl; exact o _ _ p p, m⟩
  have bal := dbl A Y
  have s1 := sum_le_sum inner
  rw [sum_add_distrib, ← bal, sum_const, smul_eq_mul] at s1
  have s2 := sum_le_sum (fun a ha => (h a ha).trans (split a ha))
  rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at s2
  have le := card_le_card sub
  have pos := card_pos.mpr ne
  obtain ⟨y, hy⟩ : ∃ y, Y.card = y + 1 := ⟨Y.card - 1, by omega⟩
  obtain ⟨z, hz⟩ : ∃ z, X.card = Y.card + z := ⟨X.card - Y.card, by omega⟩
  rw [hz, hy] at s2
  rw [hy] at s1 ⊢
  rw [hz, hy]
  rw [show y + 1 + z - (y + 1) = z by omega] at s2
  rw [show y + 1 - 1 = y by omega] at s1
  have : (y + 1) * (2 * r) ≤ (y + 1) * (y + 2 * z) := by nlinarith
  have := Nat.le_of_mul_le_mul_left this (by omega)
  omega

section closed
variable {H D : Finset V} {n q L : ℕ}

/-- The vertices reached by a fresh step from a path in `U`. -/
noncomputable def Arrive (A : V → V → Prop) (D : Finset V) (n : ℕ) (U : Finset V) : Finset V :=
  D.filter (fun e => ∃ P, Path A U (n + 1) P ∧ A (P n) e ∧ ∀ i < n + 1, P i ≠ e)

/-- A minimal closed set, with its basic properties. -/
theorem minimalClosed
    (fresh : ∀ P, Path A H (n + 1) P → ∃ e ∈ D, A (P n) e ∧ ∀ i < n + 1, P i ≠ e)
    (stay : ∀ P, Path A H (n + 1) P → ∀ e ∈ D, A (P n) e → (∀ i < n + 1, P i ≠ e) → e ∈ H)
    (ex : ∃ P, Path A H (n + 1) P) :
    ∃ U ⊆ H, (∃ P, Path A U (n + 1) P) ∧ Arrive A D n U ⊆ U ∧
      (∀ x ∈ U, ∃ J, Path A U (n + 1) J ∧ J n = x) ∧ (∀ x ∈ U, D.filter (A x) ⊆ U.filter (A x)) ∧
      ∀ W ⊆ U, (∃ P, Path A W (n + 1) P) → Arrive A D n W ⊆ W → U.card ≤ W.card := by
  have mono : ∀ {U U' : Finset V}, U ⊆ U' → Arrive A D n U ⊆ Arrive A D n U' := by
    intro U U' h e he
    obtain ⟨m, P, p, z⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨m, P, ⟨p.1, fun i hi => h (p.2.1 i hi), p.2.2⟩, z⟩
  obtain ⟨U, hu, mini⟩ := exists_min_image
    (H.powerset.filter (fun U => (∃ P, Path A U (n + 1) P) ∧ Arrive A D n U ⊆ U)) card
    ⟨H, mem_filter.mpr ⟨mem_powerset_self _, ex, by
      intro e he
      obtain ⟨m, P, p, a, z⟩ := mem_filter.mp he
      exact stay P p e m a z⟩⟩
  obtain ⟨uh, ⟨P, p⟩, cl⟩ := mem_filter.mp hu
  rw [mem_powerset] at uh
  have up : ∀ {R}, Path A U (n + 1) R → Path A H (n + 1) R :=
    fun r => ⟨r.1, fun i hi => uh (r.2.1 i hi), r.2.2⟩
  have suffix (t : ℕ) (ht : t ≤ n + 1) :
      ∃ R, Path A U (n + 1) R ∧ ∀ i < n + 1, n + 1 ≤ i + t → R i ∈ Arrive A D n U := by
    induction t with
    | zero => exact ⟨P, p, fun i hi h => by omega⟩
    | succ t ih =>
      obtain ⟨R, r, tail⟩ := ih (by omega)
      obtain ⟨e, eD, a, z⟩ := fresh R (up r)
      have me : e ∈ Arrive A D n U := mem_filter.mpr ⟨eD, R, r, a, z⟩
      obtain ⟨Q, q, last, rest⟩ := slidePath (by omega) r (cl me) z a
      refine ⟨Q, q, fun i hi h => ?_⟩
      by_cases u : i + 1 < n + 1
      · rw [rest i u]
        exact tail _ u (by omega)
      · rw [show i = n + 1 - 1 by omega, last]
        exact me
  obtain ⟨R, r, tail⟩ := suffix (n + 1) le_rfl
  have eq : Arrive A D n U = U := eq_of_subset_of_card_le cl (mini _ (mem_filter.mpr
    ⟨mem_powerset.mpr (cl.trans uh), ⟨R, r.1, fun i hi => tail i hi (by omega), r.2.2⟩, mono cl⟩))
  have arr : ∀ x ∈ U, ∃ J, Path A U (n + 1) J ∧ J n = x := by
    intro x hx
    have hx' : x ∈ Arrive A D n U := by rwa [eq]
    obtain ⟨-, Q, q, a, z⟩ := mem_filter.mp hx'
    obtain ⟨J, j, last, -⟩ := slidePath (by omega) q hx z a
    exact ⟨J, j, last⟩
  refine ⟨U, uh, ⟨P, p⟩, cl, arr, ?_, ?_⟩
  · intro x hx e he
    obtain ⟨eD, a⟩ := mem_filter.mp he
    obtain ⟨J, j, rfl⟩ := arr x hx
    refine mem_filter.mpr ⟨?_, a⟩
    by_cases z : ∀ i < n + 1, J i ≠ e
    · exact cl (mem_filter.mpr ⟨eD, J, j, a, z⟩)
    · push Not at z
      obtain ⟨i, hi, rfl⟩ := z
      exact j.2.1 _ hi
  · intro W hW pW cW
    exact mini W (mem_filter.mpr ⟨mem_powerset.mpr (hW.trans uh), pW, cW⟩)

/-- If no two consecutive terms satisfy `p`, at least half of the terms fail it. -/
theorem alternate {p : ℕ → Prop} {n s : ℕ} (h : ∀ i, i + 1 < n → ¬ (p i ∧ p (i + 1))) (hs : 2 * s ≤ n) :
    s ≤ ((range n).filter (fun i => ¬ p i)).card := by
  have : range s ⊆ ((range n).filter (fun i => ¬ p i)).image (· / 2) := by
    intro j hj
    have hj := mem_range.mp hj
    by_cases h0 : p (2 * j)
    · refine mem_image.mpr ⟨2 * j + 1, mem_filter.mpr ⟨mem_range.mpr (by omega), fun h1 => ?_⟩, by omega⟩
      exact h (2 * j) (by omega) ⟨h0, h1⟩
    · exact mem_image.mpr ⟨2 * j, mem_filter.mpr ⟨mem_range.mpr (by omega), h0⟩, by omega⟩
  simpa using (card_le_card this).trans card_image_le

/-- Path shifts are excluded with a balance deficit up to `2s`, `s+1 ≤ n/2`. -/
theorem closedHalf (o : ∀ x y, A x y → ¬ A y x) {s : ℕ} (hs : 2 * (s + 1) ≤ n) (big : 6 * s + 3 * n ≤ q + 1)
    (sub : H ⊆ D)
    (deg : ∀ x ∈ D, L ≤ (D.filter (A x)).card + (D.filter (fun y => A y x)).card) (hq : 2 * q ≤ L + 2 * s)
    (ends : ∀ P, Path A H (n + 1) P → (D.filter (fun y => A y (P n))).card +
      ((range n).filter (fun i => ¬ A (P i) (P n))).card ≤ q)
    (stay : ∀ P, Path A H (n + 1) P → ∀ e ∈ D, A (P n) e → (∀ i < n + 1, P i ≠ e) → e ∈ H) :
    ¬ ∃ P, Path A H (n + 1) P := by
  intro ex
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  -- a step to a vertex of `N`, at least `n` choices among out-neighbours of the end
  have step : ∀ {R : ℕ → V} {T N : Finset V}, Path A T (n + 1) R → (∀ e ∈ N, A (R n) e) → n ≤ N.card →
      ∃ e ∈ N, ∀ i < n + 1, R i ≠ e := by
    intro R T N r aN cN
    have h3 : 1 ≤ (N \ (range (n + 1)).image R).card := by
      refine room2 (x := R n) (y := R (n - 1)) (m := n - 1) (mem_img (by omega)) (mem_img (by omega))
        ?_ (fun h => irr _ (aN _ h)) ?_ (by rw [r.card]; omega) (by omega)
      · intro h
        have := r.1 (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) h
        omega
      · intro h
        have := r.2.2 (n - 1) (by omega)
        rw [show n - 1 + 1 = n by omega] at this
        exact o _ _ this (aN _ h)
    obtain ⟨e, he⟩ := card_pos.mp h3
    obtain ⟨m, z⟩ := mem_sdiff.mp he
    exact ⟨e, m, fun i hi eq => z (eq ▸ mem_img hi)⟩
  obtain ⟨U, uh, ⟨P0, p0⟩, cl, arr, out, mini⟩ := minimalClosed (by
    intro P p
    have h1 := ends P p
    have h2 := deg _ (sub (p.2.1 n (by omega)))
    obtain ⟨e, he, z⟩ := step (N := D.filter (A (P n))) p (fun e he => (mem_filter.mp he).2) (by omega)
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2, z⟩) stay ex
  have up : ∀ {R}, Path A U (n + 1) R → Path A H (n + 1) R :=
    fun r => ⟨r.1, fun i hi => uh (r.2.1 i hi), r.2.2⟩
  -- a vertex of maximal in-degree
  obtain ⟨x, xU, xmax⟩ := exists_max_image U (fun v => (D.filter (fun y => A y v)).card)
    ⟨_, p0.2.1 0 (by omega)⟩
  have loc : ∀ v ∈ U, (U.filter (fun y => A y v)).card ≤ (D.filter (fun y => A y v)).card :=
    fun v _ => card_le_card (filter_subset_filter _ (uh.trans sub))
  have xq : (D.filter (fun y => A y x)).card ≤ q := by
    obtain ⟨J, j, rfl⟩ := arr x xU
    have := ends J (up j)
    omega
  have xbig : q ≤ (D.filter (fun y => A y x)).card + s := by
    by_contra! lt
    have h := sum_lt_sum_of_nonempty (s := U) (f := fun v => (U.filter (fun y => A y v)).card)
      (g := fun v => (U.filter (A v)).card) ⟨x, xU⟩ (by
        intro v hv
        have h1 := card_le_card (out v hv)
        have h2 := xmax v hv
        have h3 := loc v hv
        have h4 := deg v (sub (uh hv))
        omega)
    have := dbl A U
    omega
  set N := U.filter (fun y => A y x) with hN
  set W := U.filter (fun y => y ≠ x ∧ ¬ A y x) with hW
  have Nq : N.card ≤ (D.filter (fun y => A y x)).card := loc x xU
  -- out-degrees inside `U`
  have outU : ∀ v ∈ U, L ≤ (U.filter (A v)).card + (D.filter (fun y => A y x)).card := by
    intro v hv
    have h1 := card_le_card (out v hv)
    have h2 := xmax v hv
    have h4 := deg v (sub (uh hv))
    omega
  have noW : ¬ ∃ P, Path A W (n + 1) P := by
    intro pW
    have c := mini W (filter_subset _ _) pW (by
      intro e he
      obtain ⟨eD, P, p, a, z⟩ := mem_filter.mp he
      have pU : Path A U (n + 1) P := ⟨p.1, fun i hi => (mem_filter.mp (p.2.1 i hi)).1, p.2.2⟩
      have eU : e ∈ U := cl (mem_filter.mpr ⟨eD, P, pU, a, z⟩)
      refine mem_filter.mpr ⟨eU, ?_, fun ex => ?_⟩
      · rintro rfl
        exact (mem_filter.mp (p.2.1 n (by omega))).2.2 a
      · obtain ⟨Q, qp, last, rest⟩ := slidePath (by omega) pU eU z a
        have last : Q n = e := last
        have qx : ∀ i < n + 1, Q i ≠ x := by
          intro i hi
          by_cases u : i + 1 < n + 1
          · rw [rest i u]
            exact (mem_filter.mp (p.2.1 _ u)).2.1
          · rw [show i = n by omega, last]
            rintro rfl
            exact irr _ ex
        obtain ⟨K, k, last', rest'⟩ := slidePath (by omega) qp xU qx (show A (Q n) x by rwa [last])
        have last' : K n = x := last'
        have h1 := ends K (up k)
        rw [last'] at h1
        have h2 : range (n - 1) ⊆ (range n).filter (fun i => ¬ A (K i) x) := by
          intro i hi
          have hi := mem_range.mp hi
          refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
          rw [rest' i (by omega), rest (i + 1) (by omega)]
          exact (mem_filter.mp (p.2.1 _ (by omega))).2.2
        have h3 := card_le_card h2
        rw [card_range] at h3
        omega)
    have : W.card < U.card := card_lt_card (filter_ssubset.mpr ⟨x, xU, fun h => h.1 rfl⟩)
    omega
  -- vertices of `N` with few out-neighbours in `W`
  set Z := N.filter (fun a => (W.filter (A a)).card < n) with hZ
  have Zc : Z.card ≤ 4 * s + 2 * n - 1 := by
    rcases Z.eq_empty_or_nonempty with e | ne
    · rw [e, card_empty]
      omega
    have h := fewInner o (X := N) (Y := Z) (r := L - (D.filter (fun y => A y x)).card - n)
      (filter_subset _ _) (by
        intro a ha
        obtain ⟨aN, few⟩ := mem_filter.mp ha
        have aU := (mem_filter.mp aN).1
        have h1 := outU a aU
        have h2 : U.filter (A a) ⊆ insert x (N.filter (A a) ∪ W.filter (A a)) := by
          intro z hz
          obtain ⟨zU, az⟩ := mem_filter.mp hz
          by_cases zx : z = x
          · exact zx ▸ mem_insert_self _ _
          refine mem_insert_of_mem ?_
          by_cases zN : A z x
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨zU, zN⟩, az⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨zU, zx, zN⟩, az⟩)
        have h3 := card_le_card h2
        have h4 := card_insert_le x (N.filter (A a) ∪ W.filter (A a))
        have h5 := card_union_le (N.filter (A a)) (W.filter (A a))
        omega) ne
    omega
  -- the walk
  let Inv := fun (P : ℕ → V) (t : ℕ) => Path A U (n + 1) P ∧ P n ∉ Z ∧
    (∀ i ≤ n, n + 1 ≤ i + t → P i ≠ x) ∧ ∀ i < n, n + 1 ≤ i + t → ¬ (P i ∈ N ∧ P (i + 1) ∈ N)
  have xZ : x ∉ Z := fun h => irr _ (mem_filter.mp (mem_filter.mp h).1).2
  have move : ∀ P t, Inv P t → ∃ Q, Inv Q (t + 1) ∧ ∀ i, i + 1 < n + 1 → Q i = P (i + 1) := by
    rintro P t ⟨p, pZ, px, pp⟩
    have vU := p.2.1 n (by omega)
    obtain ⟨e, eU, a, z, eZ, ex, eN⟩ : ∃ e ∈ U, A (P n) e ∧ (∀ i < n + 1, P i ≠ e) ∧ e ∉ Z ∧ e ≠ x ∧
        ¬ (P n ∈ N ∧ e ∈ N) := by
      by_cases vN : P n ∈ N
      · have many : n ≤ (W.filter (A (P n))).card := by
          by_contra! h
          exact pZ (mem_filter.mpr ⟨vN, h⟩)
        obtain ⟨e, he, z⟩ := step (N := W.filter (A (P n))) p (fun e he => (mem_filter.mp he).2) many
        obtain ⟨eW, a⟩ := mem_filter.mp he
        obtain ⟨eU, ex, eN⟩ := mem_filter.mp eW
        have eN' : e ∉ N := fun h => eN (mem_filter.mp h).2
        exact ⟨e, eU, a, z, fun h => eN' (mem_filter.mp h).1, ex, fun h => eN' h.2⟩
      · have h1 := outU _ vU
        have h2 := le_card_sdiff Z (U.filter (A (P n)))
        obtain ⟨e, he, z⟩ := step (N := U.filter (A (P n)) \ Z) p
          (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) (by omega)
        obtain ⟨m, eZ⟩ := mem_sdiff.mp he
        obtain ⟨eU, a⟩ := mem_filter.mp m
        refine ⟨e, eU, a, z, eZ, ?_, fun h => vN h.1⟩
        rintro rfl
        exact vN (mem_filter.mpr ⟨vU, a⟩)
    obtain ⟨Q, q', last, rest⟩ := slidePath (by omega) p eU z a
    have last : Q n = e := last
    refine ⟨Q, ⟨q', by rwa [last], ?_, ?_⟩, rest⟩
    · intro i hi ht
      by_cases u : i + 1 < n + 1
      · rw [rest i u]
        exact px _ (by omega) (by omega)
      · rw [show i = n by omega, last]
        exact ex
    · intro i hi ht
      rw [rest i (by omega)]
      by_cases u : i + 1 < n
      · rw [rest (i + 1) (by omega)]
        exact pp _ u (by omega)
      · rw [show i + 1 = n by omega, last]
        exact eN
  have run : ∀ t, ∃ P, Inv P t := by
    intro t
    induction t with
    | zero =>
      obtain ⟨J, j, jx⟩ := arr x xU
      exact ⟨J, j, by rwa [jx], fun i hi h => by omega, fun i hi h => by omega⟩
    | succ t ih =>
      obtain ⟨P, h⟩ := ih
      obtain ⟨Q, h, -⟩ := move P t h
      exact ⟨Q, h⟩
  -- a settled state that ends in `N`
  obtain ⟨P, t, ht, ⟨p, -, px, pp⟩, pN⟩ : ∃ P t, n + 1 ≤ t ∧ Inv P t ∧ P n ∈ N := by
    by_contra! none
    have long : ∀ j, ∃ P, Inv P (n + 1 + j) ∧ ∀ i ≤ n, n + 1 ≤ i + j → P i ∈ W := by
      intro j
      induction j with
      | zero =>
        obtain ⟨P, h⟩ := run (n + 1)
        exact ⟨P, h, fun i hi h => by omega⟩
      | succ j ih =>
        obtain ⟨P, h, w⟩ := ih
        obtain ⟨Q, h', rest⟩ := move P _ h
        refine ⟨Q, h', fun i hi ij => ?_⟩
        by_cases u : i + 1 < n + 1
        · rw [rest i u]
          exact w _ (by omega) (by omega)
        · have e : i = n := by omega
          subst e
          have qU := h'.1.2.1 i (by omega)
          exact mem_filter.mpr ⟨qU, h'.2.2.1 i le_rfl (by omega),
            fun a => none Q _ (by omega) h' (mem_filter.mpr ⟨qU, a⟩)⟩
    obtain ⟨P, h, w⟩ := long (n + 1)
    exact noW ⟨P, h.1.1, fun i hi => w i (by omega) (by omega), h.1.2.2⟩
  obtain ⟨Q, q', last, rest⟩ := slidePath (by omega) p xU (fun i hi => px i (by omega) (by omega))
    (show A (P n) x from (mem_filter.mp pN).2)
  have last : Q n = x := last
  have h1 := ends Q (up q')
  rw [last] at h1
  have h2 := alternate (p := fun i => A (Q i) x) (n := n) (s := s + 1) (by
    intro i hi h
    rw [rest i (by omega), rest (i + 1) (by omega)] at h
    exact pp (i + 1) (by omega) (by omega) ⟨mem_filter.mpr ⟨p.2.1 _ (by omega), h.1⟩,
      mem_filter.mpr ⟨p.2.1 _ (by omega), h.2⟩⟩) hs
  omega
end closed

/-- `buildThin` with `m` spine vertices that do not send to the end. -/
theorem buildSave {Q : ℕ → V} (o : ∀ x y, A x y → ¬ A y x)
    (qi : Set.InjOn Q (range (ℓ + 1) : Set ℕ)) (st : ∀ i < ℓ, A (Q i) (Q (i + 1)))
    (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) {s : ℕ} (hs : g = 0 ∨ ℓ + g - 1 ≤ s)
    (inn : ∀ i < ℓ, s ≤ (B.filter (fun y => A y (Q i))).card)
    (big : ∀ i < ℓ + 1, ℓ + c + b + g + d ≤ (B.filter (A (Q i))).card)
    (rich : ℓ + g + c ≤ (B.filter (fun y => A y (Q ℓ))).card +
      ((range ℓ).filter (fun i => ¬ A (Q i) (Q ℓ))).card) : Has A c d π σ := by
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  obtain ⟨u, ui, hu⟩ := pick (fun j : Fin g => B.filter (fun y => A y (Q (σ j))))
    ((range (ℓ + 1)).image Q) (by
      intro j
      rw [Fintype.card_fin]
      have := j.2
      have := inn _ (σ j).2
      exact extIn o qi st (σ j).2 (by omega))
  set X := (range (ℓ + 1)).image Q with hX
  have Xc : X.card ≤ ℓ + 1 := Xcard
  have Uc := imc u
  have c1 := card_union_le X (univ.image u)
  obtain ⟨r, ri, hr⟩ := pick (fun _ : Fin c => B.filter (fun y => A y (Q ℓ))) (X ∪ univ.image u) (by
    intro _
    rw [Fintype.card_fin]
    set F := (range ℓ).filter (fun i => A (Q i) (Q ℓ)) with hF
    have e1 : B.filter (fun y => A y (Q ℓ)) \ (F.image Q ∪ univ.image u) ⊆
        B.filter (fun y => A y (Q ℓ)) \ (X ∪ univ.image u) := by
      intro z hz
      obtain ⟨m, nz⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨m, fun h => nz ?_⟩
      rcases mem_union.mp h with h | h
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
        have hi := mem_range.mp hi
        have a := (mem_filter.mp m).2
        have ne : i ≠ ℓ := by
          rintro rfl
          exact irr _ a
        exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), a⟩))
      · exact mem_union_right _ h
    have e2 := card_le_card e1
    have e3 := le_card_sdiff (F.image Q ∪ univ.image u) (B.filter (fun y => A y (Q ℓ)))
    have e4 := card_union_le (F.image Q) (univ.image u)
    have e5 := card_image_le (s := F) (f := Q)
    have e6 := card_filter_add_card_filter_not (s := range ℓ) (fun i => A (Q i) (Q ℓ))
    rw [card_range, ← hF] at e6
    omega)
  have c2 := card_union_le (X ∪ univ.image u) (univ.image r)
  have Rc := imc r
  obtain ⟨z, zi, hz⟩ := pick
    (fun j : Fin b ⊕ Fin d => B.filter (A (Q (Sum.elim (fun j => (π j).val) (fun _ => ℓ) j))))
    ((X ∪ univ.image u) ∪ univ.image r) (by
      intro j
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      have lt : Sum.elim (fun j => (π j).val) (fun _ => ℓ) j < ℓ + 1 := by
        rcases j with j | j
        · have := (π j).2
          simp only [Sum.elim_inl]
          omega
        · simp
      have := big _ lt
      refine room (x := Q (Sum.elim (fun j => (π j).val) (fun _ => ℓ) j)) (m := ℓ + g + c) ?_
        (fun h => irr _ (mem_filter.mp h).2) (by omega) (by omega)
      exact mem_union_left _ (mem_union_left _ (mem_img lt)))
  have iu : ∀ j, u j ∈ univ.image u := fun j => mem_image_of_mem _ (mem_univ j)
  have ir : ∀ j, r j ∈ univ.image r := fun j => mem_image_of_mem _ (mem_univ j)
  exact assemble (r := r) (w := z ∘ Sum.inl) (u := u) (v := z ∘ Sum.inr) π σ qi st ri
    (zi.comp Sum.inl_injective) ui (zi.comp Sum.inr_injective)
    (fun j h => (hr j).2 (mem_union_left _ h))
    (fun j h => (hz (.inl j)).2 (mem_union_left _ (mem_union_left _ h))) (fun j => (hu j).2)
    (fun j h => (hz (.inr j)).2 (mem_union_left _ (mem_union_left _ h)))
    (fun i j (h : r i = z (.inl j)) => (hz (.inl j)).2 (mem_union_right _ (h ▸ ir i)))
    (fun i j h => (hr i).2 (mem_union_right _ (h ▸ iu j)))
    (fun i j (h : r i = z (.inr j)) => (hz (.inr j)).2 (mem_union_right _ (h ▸ ir i)))
    (fun i j (h : z (.inl i) = u j) => (hz (.inl i)).2 (mem_union_left _ (mem_union_right _ (h ▸ iu j))))
    (fun i j h => by have := zi h; simp at this)
    (fun i j (h : u i = z (.inr j)) => (hz (.inr j)).2 (mem_union_left _ (mem_union_right _ (h ▸ iu i))))
    (fun j => (mem_filter.mp (hr j).1).2) (fun j => (mem_filter.mp (hz (.inl j)).1).2)
    (fun j => (mem_filter.mp (hu j).1).2) (fun j => (mem_filter.mp (hz (.inr j)).1).2)

/-- `catRel` with a deficit `z` in the degree balance. -/
theorem halfRel [Fintype V] (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c)
    (one : 1 ≤ b + g + d) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) {s t L z : ℕ} (pay : Pay ℓ g d s t)
    (hL : L + (2 * s - 1) + (2 * t - 1) ≤ 2 * (ℓ + 1 + c + b + g + d) - 3)
    (hK : 2 * (ℓ + b + g + d) ≤ L + 1)
    (hq : 2 * (ℓ + g + c - 1) ≤ L + 2 * z) (hz : 2 * (z + 1) ≤ ℓ) (big : 6 * z + 2 * ℓ ≤ g + c)
    (S : Finset V) (high : ¬ Col A S (2 * (ℓ + 1 + c + b + g + d) - 3)) : Has A c d π σ := by
  obtain ⟨B, -, -, bad, deg⟩ := crit o high
  by_contra no
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  have hs : g = 0 ∨ ℓ + g - 1 ≤ s := by
    rcases pay with p | p
    · exact p.1
    · rcases p.1 with h | h
      · exact .inl h
      · right
        omega
  obtain ⟨M, hM⟩ : ∃ M : Finset V, ∀ x, x ∈ M ↔ x ∈ B ∧
      (B.filter (fun y => A y x)).card < ℓ + c + b + g + d :=
    ⟨B.filter (fun x => (B.filter (fun y => A y x)).card < ℓ + c + b + g + d), fun x => by simp⟩
  have Mout : ∀ x ∈ M, ℓ + c + b + g + d ≤ (B.filter (A x)).card := by
    intro x hx
    obtain ⟨xB, h⟩ := (hM x).mp hx
    have := deg x xB
    omega
  let I := B.filter (fun x => s ≤ (B.filter (fun y => A y x)).card)
  let W := I.filter (fun x => t ≤ (B.filter (A x)).card)
  have hard : ¬ Col A W L := by
    intro col
    have c2 : Col A (I.filter (fun x => ¬ t ≤ (B.filter (A x)).card)) (2 * t - 1) := by
      have h := flipC (A := A) (lowCol (A := fun x y => A y x) (fun x y h h' => o _ _ h h') B t)
      obtain ⟨f, l, p⟩ := h
      have sub : I.filter (fun x => ¬ t ≤ (B.filter (A x)).card) ⊆
          B.filter (fun x => ¬ t ≤ (B.filter (A x)).card) := filter_subset_filter _ (filter_subset _ _)
      exact ⟨f, fun x hx => l x (sub hx), fun x hx y hy => p x (sub hx) y (sub hy)⟩
    have c3 : Col A I (L + (2 * t - 1)) := glue (p := fun x => t ≤ (B.filter (A x)).card) col c2
    exact bad (monoCol (glue (p := fun x => s ≤ (B.filter (fun y => A y x)).card) c3 (lowCol o B s))
      (by omega))
  obtain ⟨D, ds, -, nd, dd⟩ := crit o hard
  have Din : ∀ x ∈ D, s ≤ (B.filter (fun y => A y x)).card := fun x hx =>
    (mem_filter.mp (mem_filter.mp (ds hx)).1).2
  have Dout : ∀ x ∈ D, t ≤ (B.filter (A x)).card := fun x hx => (mem_filter.mp (ds hx)).2
  have DB : D ⊆ B := ds.trans ((filter_subset _ _).trans (filter_subset _ _))
  have MD : ¬ ∃ Q, Path A (D ∩ M) (ℓ + 1) Q := by
    refine closedHalf (q := ℓ + g + c - 1) o hz (by omega) inter_subset_left dd hq ?_ ?_
    · intro P p
      have pM : ∀ i < ℓ + 1, P i ∈ M := fun i hi => (mem_inter.mp (p.2.1 i hi)).2
      have pD : ∀ i < ℓ + 1, P i ∈ D := fun i hi => (mem_inter.mp (p.2.1 i hi)).1
      have i1 := card_le_card (filter_subset_filter (fun y => A y (P ℓ)) DB)
      by_contra h
      exact no (buildSave (B := B) o p.1 (fun i hi => p.2.2 i (by omega)) π σ hs
        (fun i hi => Din _ (pD i (by omega))) (fun i hi => Mout _ (pM i hi)) (by omega))
    · intro P p e eD a z
      have pM : ∀ i < ℓ + 1, P i ∈ M := fun i hi => (mem_inter.mp (p.2.1 i hi)).2
      obtain ⟨Q, q, last, front⟩ := slidePath (by omega)
        (show Path A D (ℓ + 1) P from ⟨p.1, fun i h => (mem_inter.mp (p.2.1 i h)).1, p.2.2⟩) eD z a
      have last : Q ℓ = e := last
      refine mem_inter.mpr ⟨eD, (hM e).mpr ⟨DB eD, ?_⟩⟩
      by_contra! rich
      refine no (buildRich (B := B) o q.1 (fun i hi => q.2.2 i (by omega)) hℓ π σ pay
        (fun i hi => Din _ (q.2.1 i (by omega))) (Dout _ (q.2.1 ℓ (by omega))) ?_ (by rw [last]; exact rich))
      intro i hi
      have := Mout _ (pM (i + 1) (by omega))
      rw [front i (by omega)]
      refine room (x := P (i + 1)) (m := ℓ) ?_ (fun h => irr _ (mem_filter.mp h).2) Xcard (by omega)
      rw [← front i (by omega)]
      exact mem_img (by omega)
  obtain ⟨R, hR⟩ : ∃ R : V → V → Prop, ∀ x y, R x y ↔ A x y ∧ x ∈ D ∧ y ∈ D := ⟨_, fun _ _ => Iff.rfl⟩
  have oR : ∀ x y, R x y → ¬ R y x := fun x y h h' => o _ _ ((hR _ _).mp h).1 ((hR _ _).mp h').1
  obtain ⟨f, bound, top⟩ := chooseTop R (ℓ + 1 + (b + (g + d))) (2 * ℓ + 1)
  have pos : ∀ x, 0 < f x → x ∈ D := by
    intro x hx
    by_contra out
    obtain ⟨pre, q, qt, paid⟩ := top.1 x hx
    have : supply R f q x = ∅ := by
      ext z
      simp [supply, hR, out]
    rw [this, card_empty] at paid
    obtain ⟨y, yx, -⟩ := pre (by omega)
    exact out ((hR _ _).mp yx).2.2
  have cap : ∀ n, ∀ x, f x = n → ℓ < f x → x ∈ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx big
      have xD := pos x (by omega)
      rw [hM]
      refine ⟨DB xD, ?_⟩
      by_contra rich
      obtain ⟨Q, qi, ql, st, qp, free⟩ := chain (A := A) (B := B) irr
        (fun x y h => ⟨((hR _ _).mp h).1, DB ((hR _ _).mp h).2.2⟩) top.1 big (fun y h1 h2 => by
          have := Mout y (ih (f y) (by omega) y rfl h1)
          omega)
      exact no (buildRich (B := B) o qi (fun i hi => ((hR _ _).mp (st i hi)).1) hℓ π σ pay
        (fun i hi => Din _ (pos _ (qp i hi.le))) (Dout _ (pos _ (qp ℓ le_rfl))) free
        (by rw [ql]; omega))
  have low : ∀ x, f x < 2 * ℓ + 1 := by
    intro x
    by_contra h
    have e : f x = 2 * ℓ + 1 := by have := bound x; omega
    obtain ⟨p, last, rank, step⟩ := traceRanks top.1 (2 * ℓ) x e
    refine MD ⟨fun i => p (i + ℓ), ?_, ?_, ?_⟩
    · intro i hi j hj q
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      have := congrArg f q
      rw [rank _ (by omega), rank _ (by omega)] at this
      omega
    · intro i hi
      have r := rank (i + ℓ) (by omega)
      exact mem_inter.mpr ⟨pos (p (i + ℓ)) (by omega), cap _ (p (i + ℓ)) rfl (by omega)⟩
    · intro i hi
      have := step (i + ℓ) (by omega)
      rw [show i + ℓ + 1 = i + 1 + ℓ by omega] at this
      exact ((hR _ _).mp this).1
  obtain ⟨color, proper⟩ := paint oR (show 2 ≤ ℓ + 1 + (b + (g + d)) by omega) (by omega) top low
  refine nd (monoCol (m := 2 * (ℓ + 1 + (b + (g + d))) - 3)
    ⟨fun x => (color x).val, fun x _ => (color x).2, ?_⟩ (by omega))
  intro x hx y hy a q
  refine proper x y ?_ (Fin.ext q)
  rw [fromRel_adj]
  exact ⟨by rintro rfl; exact o _ _ a a, .inl ((hR _ _).mpr ⟨a, hx, hy⟩)⟩

/-- Numerical conditions with a deficit `z`, `z+1 ≤ ℓ/2`, in the number of out-leaves. -/
def Loose (ℓ c b g d : ℕ) : Prop :=
  ∃ z, 2 * (z + 1) ≤ ℓ ∧ 6 * z + 2 * ℓ ≤ g + c ∧
    (((g = 0 ∨ d = 0) ∧ ℓ + g + d ≤ c + 1 ∧ ℓ + g ≤ b + 2 + z) ∨
    (1 ≤ g ∧ 1 ≤ d ∧ 2 * ℓ + g + d + min g d ≤ c + 3 ∧ 2 * ℓ + g + min g d ≤ b + 3 + z))

theorem catLoose [Fintype V] (o : ∀ x y, A x y → ¬ A y x) (hc : 1 ≤ c)
    (one : 1 ≤ b + g + d) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) (fine : Loose ℓ c b g d)
    (S : Finset V) (high : ¬ Col A S (2 * (ℓ + 1 + c + b + g + d) - 3)) : Has A c d π σ := by
  obtain ⟨z, hz, big, h⟩ := fine
  have hℓ : 1 ≤ ℓ := by omega
  by_cases g0 : g = 0
  · by_cases d0 : d = 0
    · exact catFine o hℓ hc one π σ (.inl ⟨g0, d0⟩) S high
    · exact halfRel (s := 0) (t := ℓ + d - 1) (L := 2 * b + 2 * c + 2) (z := z) o hℓ hc one π σ
        (.inr ⟨.inl g0, .inr le_rfl⟩) (by omega) (by omega) (by omega) hz big S high
  · by_cases d0 : d = 0
    · exact halfRel (s := ℓ + g - 1) (t := 0) (L := 2 * b + 2 * c + 2) (z := z) o hℓ hc one π σ
        (.inl ⟨.inr le_rfl, .inl d0⟩) (by omega) (by omega) (by omega) hz big S high
    · rcases le_total g d with q | q
      · exact halfRel (s := ℓ + g - 1) (t := ℓ + (g + d) - 1) (L := 2 * b + 2 * c + 5 - 2 * ℓ - 2 * g)
          (z := z) o hℓ hc one π σ (.inl ⟨.inr le_rfl, .inr le_rfl⟩) (by omega) (by omega) (by omega)
          hz big S high
      · exact halfRel (s := ℓ + (g + d) - 1) (t := ℓ + d - 1) (L := 2 * b + 2 * c + 5 - 2 * ℓ - 2 * d)
          (z := z) o hℓ hc one π σ (.inr ⟨.inr le_rfl, .inr le_rfl⟩) (by omega) (by omega) (by omega)
          hz big S high
end CLBurrCat
end
section

/-! # CL-BURR-R25, official form. -/
open BurrFamilyTools
namespace CLBurrCat
open Finset SimpleGraph CLBurrThree
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {ℓ c b g d : ℕ}

theorem looseTree (hc : 1 ≤ c) (one : 1 ≤ b + g + d) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ)
    (fine : Loose ℓ c b g d) (V : Type) [Fintype V] (G : Digraph V)
    (chi : ((2 * Fintype.card (Vert ℓ c b g d) - 2 : ℕ) : ℕ∞) ≤ (fromRel G.Adj).chromaticNumber) :
    ContainsSubdigraph G (tree c d π σ) := by
  rw [size] at chi
  let n := Fintype.equivFin V
  obtain ⟨A, hA⟩ : ∃ A : V → V → Prop, ∀ x y, A x y ↔ G.Adj x y ∧ x ≠ y ∧ (G.Adj y x → n x < n y) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have o : ∀ x y, A x y → ¬ A y x := by
    intro x y h h'
    obtain ⟨a, -, u⟩ := (hA _ _).mp h
    obtain ⟨a', -, u'⟩ := (hA _ _).mp h'
    exact lt_asymm (u a') (u' a)
  have high : ¬ Col A univ (2 * (ℓ + 1 + c + b + g + d) - 3) := by
    rintro ⟨f, lt, pr⟩
    have one : ∀ x y, x ≠ y → G.Adj x y → f x ≠ f y := by
      intro x y ne a
      by_cases back : G.Adj y x
      · rcases lt_trichotomy (n x) (n y) with q | q | q
        · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun _ => q⟩)
        · exact (ne (n.injective q)).elim
        · exact (pr y (mem_univ _) x (mem_univ _) ((hA _ _).mpr ⟨back, ne.symm, fun _ => q⟩)).symm
      · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun h => (back h).elim⟩)
    have col : (fromRel G.Adj).Colorable (2 * (ℓ + 1 + c + b + g + d) - 3) :=
      ⟨Coloring.mk (fun x => ⟨f x, lt x (mem_univ _)⟩) (by
        intro x y a e
        obtain ⟨ne, a⟩ := (fromRel_adj _ _ _).mp a
        have e := congrArg Fin.val e
        rcases a with a | a
        · exact one x y ne a e
        · exact one y x ne.symm a e.symm)⟩
    have le := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
    have : 2 * (ℓ + 1 + c + b + g + d) - 2 ≤ 2 * (ℓ + 1 + c + b + g + d) - 3 := by exact_mod_cast le
    omega
  obtain ⟨f, inj, hf⟩ := catLoose o hc one π σ fine univ high
  exact ⟨f, inj, fun x y h => ((hA _ _).mp (hf x y h)).1⟩

/-- Burr's bound, official definitions, for every copy `T` of the tree on `Fin k`. -/
theorem looseFin (hc : 1 ≤ c) (one : 1 ≤ b + g + d) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ)
    (fine : Loose ℓ c b g d)
    (k : ℕ) (T : Digraph (Fin k)) (φ : Vert ℓ c b g d ≃ Fin k)
    (iso : ∀ x y, (tree c d π σ).Adj x y ↔ T.Adj (φ x) (φ y)) :
    k = ℓ + 1 + c + b + g + d ∧ IsOrientedTree T ∧ ∀ (V : Type) [Fintype V] (G : Digraph V),
      ((2 * k - 2 : ℕ) : ℕ∞) ≤ (fromRel G.Adj).chromaticNumber → ContainsSubdigraph G T := by
  have hk : Fintype.card (Vert ℓ c b g d) = k := by simpa using Fintype.card_congr φ
  refine ⟨hk ▸ size, ⟨?_, ?_⟩, ?_⟩
  · intro x y h h'
    rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, ← iso] at h h'
    exact asym π σ _ _ h h'
  · have e : fromRel (tree c d π σ).Adj ≃g fromRel T.Adj :=
      { toEquiv := φ
        map_rel_iff' := by
          intro x y
          simp only [fromRel_adj, iso, ne_eq, EmbeddingLike.apply_eq_iff_eq] }
    exact e.isTree_iff.mp (isOrientedTree π σ).2
  · intro V _ G chi
    rw [← hk] at chi
    obtain ⟨f, inj, hf⟩ := looseTree hc one π σ fine V G chi
    refine ⟨f ∘ φ.symm, inj.comp φ.symm.injective, ?_⟩
    intro x y h
    apply hf
    rw [iso]
    simpa using h

/-- One kind of extra leaf: about half as many out-leaves as spine vertices are enough. -/
theorem looseHalf (hℓ : 2 ≤ ℓ) (gd : g = 0 ∨ d = 0) (h1 : ℓ + g + d ≤ c + 1) (h2 : 5 * ℓ ≤ g + c + 6)
    (h3 : ℓ + 2 * g ≤ 2 * b + 2) : Loose ℓ c b g d :=
  ⟨ℓ / 2 - 1, by omega, by omega, .inl ⟨gd, h1, by omega⟩⟩
end CLBurrCat

end


/-! Two visits outside the in-neighbourhood between consecutive visits to it.
    Extension of Claude's closedHalf (R25) by Rafael and Codex. -/
section
open BurrFamilyTools
namespace CLBurrCat
open Finset SimpleGraph CLBurrThree CLBurrFam CLBurrPath SupAll
open CLBurrMid (room2 Xcard chain degen)
open scoped Classical
variable {V : Type} {A : V → V → Prop} {ℓ c b g d : ℕ}

theorem crossBound (o : ∀ x y, A x y → ¬ A y x) {Z B : Finset V} {a q : ℕ}
    (large : 0 < a) (size : 6*a ≤ q)
    (toZ : ∀ x ∈ B, Z.card ≤ (Z.filter (A x)).card + a)
    (inner : ∀ v ∈ Z, Z.card ≤ (Z.filter (A v)).card + (B.filter (A v)).card + a)
    (cap : ∀ v ∈ Z, (B.filter (fun y => A y v)).card ≤ q) :
    Z.card + a < q := by
  by_contra! bad
  have cross : ∀ x ∈ B, 4 * (Z.filter (fun y => A y x)).card ≤ (Z.filter (A x)).card := by
    intro x hx
    have dis : Disjoint (Z.filter (A x)) (Z.filter (fun y => A y x)) :=
      disjoint_left.mpr fun z h1 h2 => o _ _ (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have sub : Z.filter (A x) ∪ Z.filter (fun y => A y x) ⊆ Z :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have cc := card_le_card sub
    rw [card_union_of_disjoint dis] at cc
    have := toZ x hx
    omega
  have double : ∀ X Y : Finset V, ∑ v ∈ X, (Y.filter (A v)).card =
      ∑ v ∈ Y, (X.filter (fun y => A y v)).card := by
    intro X Y
    simp only [card_filter]
    exact sum_comm
  have cb := sum_le_sum cross
  rw [← mul_sum, ← double Z B, double B Z] at cb
  have cap' := sum_le_sum cap
  rw [sum_const, smul_eq_mul] at cap'
  have ins := sum_le_sum inner
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at ins
  have split : ∀ v ∈ Z, (Z.filter (A v)).card + (Z.filter (fun y => A y v)).card + 1 ≤ Z.card := by
    intro v hv
    have dis : Disjoint (Z.filter (A v)) (Z.filter (fun y => A y v)) :=
      disjoint_left.mpr fun z h1 h2 => o _ _ (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have sub : Z.filter (A v) ∪ Z.filter (fun y => A y v) ⊆ Z.erase v := by
      intro z hz
      rcases mem_union.mp hz with p|p <;> obtain ⟨m,e⟩ := mem_filter.mp p <;>
        exact mem_erase.mpr ⟨by rintro rfl; exact o _ _ e e,m⟩
    have cc := card_le_card sub
    rw [card_union_of_disjoint dis,card_erase_of_mem hv] at cc
    omega
  have sp := sum_le_sum split
  rw [sum_add_distrib, sum_add_distrib, ← dbl A Z, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at sp
  have strict := Nat.mul_lt_mul_of_pos_left (show q+4*a < 2*Z.card+2 by omega) (show 0 < Z.card by omega)
  nlinarith

theorem spaced {p : ℕ → Prop} {n s : ℕ}
    (sep : ∀ i j, i < j → j < n → p i → p j → i + 3 ≤ j) (hs : 3 * (s+1) ≤ 2*n) :
    s+1 ≤ ((range n).filter (fun i => ¬ p i)).card := by
  have inj : Set.InjOn (fun i : ℕ => i / 3) ↑((range n).filter p) := by
    intro i hi j hj eq
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨c,d⟩ := mem_filter.mp hj
    have u := mem_range.mp a
    have v := mem_range.mp c
    change i/3 = j/3 at eq
    rcases lt_trichotomy i j with h|h|h
    · have := sep i j h v b d
      omega
    · exact h
    · have := sep j i h u d b
      omega
  have sub : ((range n).filter p).image (fun i => i / 3) ⊆ range ((n+2)/3) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr (by omega)
  have z := card_le_card sub
  rw [card_image_of_injOn inj, card_range] at z
  have h := card_filter_add_card_filter_not (s := range n) p
  rw [card_range] at h
  omega
end CLBurrCat
end

section
open BurrFamilyTools
namespace CLBurrCat
open Finset SimpleGraph CLBurrThree CLBurrFam CLBurrPath SupAll
open CLBurrMid (room2 Xcard chain degen)
open scoped Classical

variable {V : Type} {A : V → V → Prop} {B : Finset V} {ℓ c b g d : ℕ}
section closed
variable {H D : Finset V} {n q L : ℕ}
theorem closedThirds (o : ∀ x y, A x y → ¬ A y x) {s : ℕ} (hs : 3 * (s + 1) ≤ 2*n) (big : 6 * (2*s+n) ≤ q)
    (sub : H ⊆ D)
    (deg : ∀ x ∈ D, L ≤ (D.filter (A x)).card + (D.filter (fun y => A y x)).card) (hq : 2 * q ≤ L + 2 * s)
    (ends : ∀ P, Path A H (n + 1) P → (D.filter (fun y => A y (P n))).card +
      ((range n).filter (fun i => ¬ A (P i) (P n))).card ≤ q)
    (stay : ∀ P, Path A H (n + 1) P → ∀ e ∈ D, A (P n) e → (∀ i < n + 1, P i ≠ e) → e ∈ H) :
    ¬ ∃ P, Path A H (n + 1) P := by
  intro ex
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  -- a step to a vertex of `N`, at least `n` choices among out-neighbours of the end
  have step : ∀ {R : ℕ → V} {T N : Finset V}, Path A T (n + 1) R → (∀ e ∈ N, A (R n) e) → n ≤ N.card →
      ∃ e ∈ N, ∀ i < n + 1, R i ≠ e := by
    intro R T N r aN cN
    have h3 : 1 ≤ (N \ (range (n + 1)).image R).card := by
      refine room2 (x := R n) (y := R (n - 1)) (m := n - 1) (mem_img (by omega)) (mem_img (by omega))
        ?_ (fun h => irr _ (aN _ h)) ?_ (by rw [r.card]; omega) (by omega)
      · intro h
        have := r.1 (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) h
        omega
      · intro h
        have := r.2.2 (n - 1) (by omega)
        rw [show n - 1 + 1 = n by omega] at this
        exact o _ _ this (aN _ h)
    obtain ⟨e, he⟩ := card_pos.mp h3
    obtain ⟨m, z⟩ := mem_sdiff.mp he
    exact ⟨e, m, fun i hi eq => z (eq ▸ mem_img hi)⟩
  obtain ⟨U, uh, ⟨P0, p0⟩, cl, arr, out, mini⟩ := minimalClosed (by
    intro P p
    have h1 := ends P p
    have h2 := deg _ (sub (p.2.1 n (by omega)))
    obtain ⟨e, he, z⟩ := step (N := D.filter (A (P n))) p (fun e he => (mem_filter.mp he).2) (by omega)
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2, z⟩) stay ex
  have up : ∀ {R}, Path A U (n + 1) R → Path A H (n + 1) R :=
    fun r => ⟨r.1, fun i hi => uh (r.2.1 i hi), r.2.2⟩
  -- a vertex of maximal in-degree
  obtain ⟨x, xU, xmax⟩ := exists_max_image U (fun v => (D.filter (fun y => A y v)).card)
    ⟨_, p0.2.1 0 (by omega)⟩
  have loc : ∀ v ∈ U, (U.filter (fun y => A y v)).card ≤ (D.filter (fun y => A y v)).card :=
    fun v _ => card_le_card (filter_subset_filter _ (uh.trans sub))
  have xq : (D.filter (fun y => A y x)).card ≤ q := by
    obtain ⟨J, j, rfl⟩ := arr x xU
    have := ends J (up j)
    omega
  have xbig : q ≤ (D.filter (fun y => A y x)).card + s := by
    by_contra! lt
    have h := sum_lt_sum_of_nonempty (s := U) (f := fun v => (U.filter (fun y => A y v)).card)
      (g := fun v => (U.filter (A v)).card) ⟨x, xU⟩ (by
        intro v hv
        have h1 := card_le_card (out v hv)
        have h2 := xmax v hv
        have h3 := loc v hv
        have h4 := deg v (sub (uh hv))
        omega)
    have := dbl A U
    omega
  set N := U.filter (fun y => A y x) with hN
  set W := U.filter (fun y => y ≠ x ∧ ¬ A y x) with hW
  have Nq : N.card ≤ (D.filter (fun y => A y x)).card := loc x xU
  -- out-degrees inside `U`
  have outU : ∀ v ∈ U, L ≤ (U.filter (A v)).card + (D.filter (fun y => A y x)).card := by
    intro v hv
    have h1 := card_le_card (out v hv)
    have h2 := xmax v hv
    have h4 := deg v (sub (uh hv))
    omega
  have noW : ¬ ∃ P, Path A W (n + 1) P := by
    intro pW
    have c := mini W (filter_subset _ _) pW (by
      intro e he
      obtain ⟨eD, P, p, a, z⟩ := mem_filter.mp he
      have pU : Path A U (n + 1) P := ⟨p.1, fun i hi => (mem_filter.mp (p.2.1 i hi)).1, p.2.2⟩
      have eU : e ∈ U := cl (mem_filter.mpr ⟨eD, P, pU, a, z⟩)
      refine mem_filter.mpr ⟨eU, ?_, fun ex => ?_⟩
      · rintro rfl
        exact (mem_filter.mp (p.2.1 n (by omega))).2.2 a
      · obtain ⟨Q, qp, last, rest⟩ := slidePath (by omega) pU eU z a
        have last : Q n = e := last
        have qx : ∀ i < n + 1, Q i ≠ x := by
          intro i hi
          by_cases u : i + 1 < n + 1
          · rw [rest i u]
            exact (mem_filter.mp (p.2.1 _ u)).2.1
          · rw [show i = n by omega, last]
            rintro rfl
            exact irr _ ex
        obtain ⟨K, k, last', rest'⟩ := slidePath (by omega) qp xU qx (show A (Q n) x by rwa [last])
        have last' : K n = x := last'
        have h1 := ends K (up k)
        rw [last'] at h1
        have h2 : range (n - 1) ⊆ (range n).filter (fun i => ¬ A (K i) x) := by
          intro i hi
          have hi := mem_range.mp hi
          refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
          rw [rest' i (by omega), rest (i + 1) (by omega)]
          exact (mem_filter.mp (p.2.1 _ (by omega))).2.2
        have h3 := card_le_card h2
        rw [card_range] at h3
        omega)
    have : W.card < U.card := card_lt_card (filter_ssubset.mpr ⟨x, xU, fun h => h.1 rfl⟩)
    omega
  let G := W.filter (fun v => n ≤ (W.filter (A v)).card)
  let J := W \ G
  let Z := N.filter (fun a => (G.filter (A a)).card < n)
  have split : ∀ a ∈ U, q ≤ (N.filter (A a)).card + (W.filter (A a)).card + 1 + 2*s := by
    intro a aU
    have h1 := outU a aU
    have h2 : U.filter (A a) ⊆ insert x (N.filter (A a) ∪ W.filter (A a)) := by
      intro z hz
      obtain ⟨zU, az⟩ := mem_filter.mp hz
      by_cases zx : z = x
      · exact zx ▸ mem_insert_self _ _
      refine mem_insert_of_mem ?_
      by_cases zN : A z x
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨zU, zN⟩, az⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨zU, zx, zN⟩, az⟩)
    have h3 := card_le_card h2
    have h4 := card_insert_le x (N.filter (A a) ∪ W.filter (A a))
    have h5 := card_union_le (N.filter (A a)) (W.filter (A a))
    omega
  have zn : Z ⊆ N := filter_subset _ _
  have splitZ : ∀ v, (N.filter (A v)).card + Z.card ≤ (Z.filter (A v)).card + q := by
    intro v
    have su : N.filter (A v) ⊆ Z.filter (A v) ∪ (N \ Z) := by
      intro u hu
      obtain ⟨m,e⟩ := mem_filter.mp hu
      by_cases h : u ∈ Z
      · exact mem_union_left _ (mem_filter.mpr ⟨h,e⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨m,h⟩)
    have h := (card_le_card su).trans (card_union_le _ _)
    rw [card_sdiff_of_subset zn] at h
    have := card_le_card zn
    omega
  have Zc : Z.card + (2*s+n) < q := by
    refine crossBound o (B := J) (by omega) big ?_ ?_ ?_
    · intro v hv
      obtain ⟨m,e⟩ := mem_sdiff.mp hv
      have sm : (W.filter (A v)).card < n := by
        by_contra! a
        exact e (mem_filter.mpr ⟨m,a⟩)
      have a1 := split v (mem_filter.mp m).1
      have a2 := splitZ v
      omega
    · intro v hv
      obtain ⟨m,e⟩ := mem_filter.mp hv
      have subW : W.filter (A v) ⊆ G.filter (A v) ∪ J.filter (A v) := by
        intro u hu
        obtain ⟨a,b⟩ := mem_filter.mp hu
        by_cases g : u ∈ G
        · exact mem_union_left _ (mem_filter.mpr ⟨g,b⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,g⟩,b⟩)
      have h := (card_le_card subW).trans (card_union_le _ _)
      have a1 := split v (mem_filter.mp m).1
      have a2 := splitZ v
      omega
    · intro v hv
      have ju : J ⊆ U := sdiff_subset.trans (filter_subset _ _)
      have vu := (mem_filter.mp (zn hv)).1
      exact (card_le_card (filter_subset_filter _ ju)).trans ((loc v vu).trans ((xmax v vu).trans xq))
  have wn : ∀ v ∈ W, v ∉ N := fun _ m h => (mem_filter.mp m).2.2 (mem_filter.mp h).2
  let Link := fun v e => (v ∈ N → e ∈ G) ∧ (v ∈ G → e ∈ W)
  -- the walk
  let Inv := fun (P : ℕ → V) (t : ℕ) => Path A U (n + 1) P ∧ P n ∉ Z ∧
    (∀ i ≤ n, n + 1 ≤ i + t → P i ≠ x) ∧ ∀ i < n, n + 1 ≤ i + t → Link (P i) (P (i+1))
  have xZ : x ∉ Z := fun h => irr _ (mem_filter.mp (mem_filter.mp h).1).2
  have move : ∀ P t, Inv P t → ∃ Q, Inv Q (t + 1) ∧ ∀ i, i + 1 < n + 1 → Q i = P (i + 1) := by
    rintro P t ⟨p, pZ, px, pp⟩
    have vU := p.2.1 n (by omega)
    obtain ⟨e, eU, a, z, eZ, ex, eN⟩ : ∃ e ∈ U, A (P n) e ∧ (∀ i < n + 1, P i ≠ e) ∧ e ∉ Z ∧ e ≠ x ∧
        Link (P n) e := by
      by_cases vN : P n ∈ N
      · have many : n ≤ (G.filter (A (P n))).card := by
          by_contra! h
          exact pZ (mem_filter.mpr ⟨vN, h⟩)
        obtain ⟨e, he, z⟩ := step (N := G.filter (A (P n))) p (fun e he => (mem_filter.mp he).2) many
        obtain ⟨eG, a⟩ := mem_filter.mp he
        have eW := (mem_filter.mp eG).1
        exact ⟨e,(mem_filter.mp eW).1,a,z,fun h => wn e eW (zn h),(mem_filter.mp eW).2.1,
          fun _ => eG,fun _ => eW⟩
      by_cases vG : P n ∈ G
      · obtain ⟨e, he, z⟩ := step (N := W.filter (A (P n))) p (fun e he => (mem_filter.mp he).2)
          (mem_filter.mp vG).2
        obtain ⟨eW, a⟩ := mem_filter.mp he
        exact ⟨e,(mem_filter.mp eW).1,a,z,fun h => wn e eW (zn h),(mem_filter.mp eW).2.1,
          fun h => (vN h).elim,fun _ => eW⟩
      · have h1 := outU _ vU
        have h2 := le_card_sdiff Z (U.filter (A (P n)))
        obtain ⟨e, he, z⟩ := step (N := U.filter (A (P n)) \ Z) p
          (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) (by omega)
        obtain ⟨m, eZ⟩ := mem_sdiff.mp he
        obtain ⟨eU, a⟩ := mem_filter.mp m
        refine ⟨e, eU, a, z, eZ, ?_, fun h => (vN h).elim,fun h => (vG h).elim⟩
        rintro rfl
        exact vN (mem_filter.mpr ⟨vU, a⟩)
    obtain ⟨Q, q', last, rest⟩ := slidePath (by omega) p eU z a
    have last : Q n = e := last
    refine ⟨Q, ⟨q', by rwa [last], ?_, ?_⟩, rest⟩
    · intro i hi ht
      by_cases u : i + 1 < n + 1
      · rw [rest i u]
        exact px _ (by omega) (by omega)
      · rw [show i = n by omega, last]
        exact ex
    · intro i hi ht
      rw [rest i (by omega)]
      by_cases u : i + 1 < n
      · rw [rest (i + 1) (by omega)]
        exact pp _ u (by omega)
      · rw [show i + 1 = n by omega, last]
        exact eN
  have run : ∀ t, ∃ P, Inv P t := by
    intro t
    induction t with
    | zero =>
      obtain ⟨J, j, jx⟩ := arr x xU
      exact ⟨J, j, by rwa [jx], fun i hi h => by omega, fun i hi h => by omega⟩
    | succ t ih =>
      obtain ⟨P, h⟩ := ih
      obtain ⟨Q, h, -⟩ := move P t h
      exact ⟨Q, h⟩
  -- a settled state that ends in `N`
  obtain ⟨P, t, ht, ⟨p, -, px, pp⟩, pN⟩ : ∃ P t, n + 1 ≤ t ∧ Inv P t ∧ P n ∈ N := by
    by_contra! none
    have long : ∀ j, ∃ P, Inv P (n + 1 + j) ∧ ∀ i ≤ n, n + 1 ≤ i + j → P i ∈ W := by
      intro j
      induction j with
      | zero =>
        obtain ⟨P, h⟩ := run (n + 1)
        exact ⟨P, h, fun i hi h => by omega⟩
      | succ j ih =>
        obtain ⟨P, h, w⟩ := ih
        obtain ⟨Q, h', rest⟩ := move P _ h
        refine ⟨Q, h', fun i hi ij => ?_⟩
        by_cases u : i + 1 < n + 1
        · rw [rest i u]
          exact w _ (by omega) (by omega)
        · have e : i = n := by omega
          subst e
          have qU := h'.1.2.1 i (by omega)
          exact mem_filter.mpr ⟨qU, h'.2.2.1 i le_rfl (by omega),
            fun a => none Q _ (by omega) h' (mem_filter.mpr ⟨qU, a⟩)⟩
    obtain ⟨P, h, w⟩ := long (n + 1)
    exact noW ⟨P, h.1.1, fun i hi => w i (by omega) (by omega), h.1.2.2⟩
  obtain ⟨Q, q', last, rest⟩ := slidePath (by omega) p xU (fun i hi => px i (by omega) (by omega))
    (show A (P n) x from (mem_filter.mp pN).2)
  have last : Q n = x := last
  have h1 := ends Q (up q')
  rw [last] at h1
  have h2 := spaced (p := fun i => A (Q i) x) (n := n) (s := s) (by
    intro i j ij jn a b
    rw [rest i (by omega)] at a
    rw [rest j (by omega)] at b
    have u := (pp (i+1) (by omega) (by omega)).1 (mem_filter.mpr ⟨p.2.1 _ (by omega),a⟩)
    have v : P (j+1) ∈ N := mem_filter.mpr ⟨p.2.1 _ (by omega),b⟩
    by_contra! bad
    rcases (show j+1 = i+1+1 ∨ j+1 = i+1+1+1 by omega) with e|e
    · rw [e] at v
      exact wn _ (mem_filter.mp u).1 v
    · rw [e] at v
      exact wn _ ((pp (i+1+1) (by omega) (by omega)).2 u) v) hs
  omega
end closed
end CLBurrCat
end

section
open BurrFamilyTools
namespace CLBurrCat
open Finset SimpleGraph CLBurrThree CLBurrFam CLBurrPath SupAll
open CLBurrMid (room2 Xcard chain degen)
open scoped Classical

variable {V : Type} {A : V → V → Prop} {B : Finset V} {ℓ c b g d : ℕ}
/-- `catRel` with a deficit `z` in the degree balance. -/
theorem thirdsRel [Fintype V] (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (hc : 1 ≤ c)
    (one : 1 ≤ b + g + d) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) {s t L z : ℕ} (pay : Pay ℓ g d s t)
    (hL : L + (2 * s - 1) + (2 * t - 1) ≤ 2 * (ℓ + 1 + c + b + g + d) - 3)
    (hK : 2 * (ℓ + b + g + d) ≤ L + 1)
    (hq : 2 * (ℓ + g + c - 1) ≤ L + 2 * z) (hz : 3 * (z + 1) ≤ 2*ℓ) (big : 12 * z + 5 * ℓ + 1 ≤ g + c)
    (S : Finset V) (high : ¬ Col A S (2 * (ℓ + 1 + c + b + g + d) - 3)) : Has A c d π σ := by
  obtain ⟨B, -, -, bad, deg⟩ := crit o high
  by_contra no
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  have hs : g = 0 ∨ ℓ + g - 1 ≤ s := by
    rcases pay with p | p
    · exact p.1
    · rcases p.1 with h | h
      · exact .inl h
      · right
        omega
  obtain ⟨M, hM⟩ : ∃ M : Finset V, ∀ x, x ∈ M ↔ x ∈ B ∧
      (B.filter (fun y => A y x)).card < ℓ + c + b + g + d :=
    ⟨B.filter (fun x => (B.filter (fun y => A y x)).card < ℓ + c + b + g + d), fun x => by simp⟩
  have Mout : ∀ x ∈ M, ℓ + c + b + g + d ≤ (B.filter (A x)).card := by
    intro x hx
    obtain ⟨xB, h⟩ := (hM x).mp hx
    have := deg x xB
    omega
  let I := B.filter (fun x => s ≤ (B.filter (fun y => A y x)).card)
  let W := I.filter (fun x => t ≤ (B.filter (A x)).card)
  have hard : ¬ Col A W L := by
    intro col
    have c2 : Col A (I.filter (fun x => ¬ t ≤ (B.filter (A x)).card)) (2 * t - 1) := by
      have h := flipC (A := A) (lowCol (A := fun x y => A y x) (fun x y h h' => o _ _ h h') B t)
      obtain ⟨f, l, p⟩ := h
      have sub : I.filter (fun x => ¬ t ≤ (B.filter (A x)).card) ⊆
          B.filter (fun x => ¬ t ≤ (B.filter (A x)).card) := filter_subset_filter _ (filter_subset _ _)
      exact ⟨f, fun x hx => l x (sub hx), fun x hx y hy => p x (sub hx) y (sub hy)⟩
    have c3 : Col A I (L + (2 * t - 1)) := glue (p := fun x => t ≤ (B.filter (A x)).card) col c2
    exact bad (monoCol (glue (p := fun x => s ≤ (B.filter (fun y => A y x)).card) c3 (lowCol o B s))
      (by omega))
  obtain ⟨D, ds, -, nd, dd⟩ := crit o hard
  have Din : ∀ x ∈ D, s ≤ (B.filter (fun y => A y x)).card := fun x hx =>
    (mem_filter.mp (mem_filter.mp (ds hx)).1).2
  have Dout : ∀ x ∈ D, t ≤ (B.filter (A x)).card := fun x hx => (mem_filter.mp (ds hx)).2
  have DB : D ⊆ B := ds.trans ((filter_subset _ _).trans (filter_subset _ _))
  have MD : ¬ ∃ Q, Path A (D ∩ M) (ℓ + 1) Q := by
    refine closedThirds (q := ℓ + g + c - 1) o hz (by omega) inter_subset_left dd hq ?_ ?_
    · intro P p
      have pM : ∀ i < ℓ + 1, P i ∈ M := fun i hi => (mem_inter.mp (p.2.1 i hi)).2
      have pD : ∀ i < ℓ + 1, P i ∈ D := fun i hi => (mem_inter.mp (p.2.1 i hi)).1
      have i1 := card_le_card (filter_subset_filter (fun y => A y (P ℓ)) DB)
      by_contra h
      exact no (buildSave (B := B) o p.1 (fun i hi => p.2.2 i (by omega)) π σ hs
        (fun i hi => Din _ (pD i (by omega))) (fun i hi => Mout _ (pM i hi)) (by omega))
    · intro P p e eD a z
      have pM : ∀ i < ℓ + 1, P i ∈ M := fun i hi => (mem_inter.mp (p.2.1 i hi)).2
      obtain ⟨Q, q, last, front⟩ := slidePath (by omega)
        (show Path A D (ℓ + 1) P from ⟨p.1, fun i h => (mem_inter.mp (p.2.1 i h)).1, p.2.2⟩) eD z a
      have last : Q ℓ = e := last
      refine mem_inter.mpr ⟨eD, (hM e).mpr ⟨DB eD, ?_⟩⟩
      by_contra! rich
      refine no (buildRich (B := B) o q.1 (fun i hi => q.2.2 i (by omega)) hℓ π σ pay
        (fun i hi => Din _ (q.2.1 i (by omega))) (Dout _ (q.2.1 ℓ (by omega))) ?_ (by rw [last]; exact rich))
      intro i hi
      have := Mout _ (pM (i + 1) (by omega))
      rw [front i (by omega)]
      refine room (x := P (i + 1)) (m := ℓ) ?_ (fun h => irr _ (mem_filter.mp h).2) Xcard (by omega)
      rw [← front i (by omega)]
      exact mem_img (by omega)
  obtain ⟨R, hR⟩ : ∃ R : V → V → Prop, ∀ x y, R x y ↔ A x y ∧ x ∈ D ∧ y ∈ D := ⟨_, fun _ _ => Iff.rfl⟩
  have oR : ∀ x y, R x y → ¬ R y x := fun x y h h' => o _ _ ((hR _ _).mp h).1 ((hR _ _).mp h').1
  obtain ⟨f, bound, top⟩ := chooseTop R (ℓ + 1 + (b + (g + d))) (2 * ℓ + 1)
  have pos : ∀ x, 0 < f x → x ∈ D := by
    intro x hx
    by_contra out
    obtain ⟨pre, q, qt, paid⟩ := top.1 x hx
    have : supply R f q x = ∅ := by
      ext z
      simp [supply, hR, out]
    rw [this, card_empty] at paid
    obtain ⟨y, yx, -⟩ := pre (by omega)
    exact out ((hR _ _).mp yx).2.2
  have cap : ∀ n, ∀ x, f x = n → ℓ < f x → x ∈ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx big
      have xD := pos x (by omega)
      rw [hM]
      refine ⟨DB xD, ?_⟩
      by_contra rich
      obtain ⟨Q, qi, ql, st, qp, free⟩ := chain (A := A) (B := B) irr
        (fun x y h => ⟨((hR _ _).mp h).1, DB ((hR _ _).mp h).2.2⟩) top.1 big (fun y h1 h2 => by
          have := Mout y (ih (f y) (by omega) y rfl h1)
          omega)
      exact no (buildRich (B := B) o qi (fun i hi => ((hR _ _).mp (st i hi)).1) hℓ π σ pay
        (fun i hi => Din _ (pos _ (qp i hi.le))) (Dout _ (pos _ (qp ℓ le_rfl))) free
        (by rw [ql]; omega))
  have low : ∀ x, f x < 2 * ℓ + 1 := by
    intro x
    by_contra h
    have e : f x = 2 * ℓ + 1 := by have := bound x; omega
    obtain ⟨p, last, rank, step⟩ := traceRanks top.1 (2 * ℓ) x e
    refine MD ⟨fun i => p (i + ℓ), ?_, ?_, ?_⟩
    · intro i hi j hj q
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      have := congrArg f q
      rw [rank _ (by omega), rank _ (by omega)] at this
      omega
    · intro i hi
      have r := rank (i + ℓ) (by omega)
      exact mem_inter.mpr ⟨pos (p (i + ℓ)) (by omega), cap _ (p (i + ℓ)) rfl (by omega)⟩
    · intro i hi
      have := step (i + ℓ) (by omega)
      rw [show i + ℓ + 1 = i + 1 + ℓ by omega] at this
      exact ((hR _ _).mp this).1
  obtain ⟨color, proper⟩ := paint oR (show 2 ≤ ℓ + 1 + (b + (g + d)) by omega) (by omega) top low
  refine nd (monoCol (m := 2 * (ℓ + 1 + (b + (g + d))) - 3)
    ⟨fun x => (color x).val, fun x _ => (color x).2, ?_⟩ (by omega))
  intro x hx y hy a q
  refine proper x y ?_ (Fin.ext q)
  rw [fromRel_adj]
  exact ⟨by rintro rfl; exact o _ _ a a, .inl ((hR _ _).mpr ⟨a, hx, hy⟩)⟩

/-- Numerical conditions with a deficit `z`, `3(z+1) ≤ 2ℓ`, in the number of out-leaves. -/
def Thirds (ℓ c b g d : ℕ) : Prop :=
  ∃ z, 3 * (z + 1) ≤ 2*ℓ ∧ 12 * z + 5 * ℓ + 1 ≤ g + c ∧
    (((g = 0 ∨ d = 0) ∧ ℓ + g + d ≤ c + 1 ∧ ℓ + g ≤ b + 2 + z) ∨
    (1 ≤ g ∧ 1 ≤ d ∧ 2 * ℓ + g + d + min g d ≤ c + 3 ∧ 2 * ℓ + g + min g d ≤ b + 3 + z))

theorem catThirds [Fintype V] (o : ∀ x y, A x y → ¬ A y x) (hc : 1 ≤ c)
    (one : 1 ≤ b + g + d) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ) (fine : Thirds ℓ c b g d)
    (S : Finset V) (high : ¬ Col A S (2 * (ℓ + 1 + c + b + g + d) - 3)) : Has A c d π σ := by
  obtain ⟨z, hz, big, h⟩ := fine
  have hℓ : 1 ≤ ℓ := by omega
  by_cases g0 : g = 0
  · by_cases d0 : d = 0
    · exact catFine o hℓ hc one π σ (.inl ⟨g0, d0⟩) S high
    · exact thirdsRel (s := 0) (t := ℓ + d - 1) (L := 2 * b + 2 * c + 2) (z := z) o hℓ hc one π σ
        (.inr ⟨.inl g0, .inr le_rfl⟩) (by omega) (by omega) (by omega) hz big S high
  · by_cases d0 : d = 0
    · exact thirdsRel (s := ℓ + g - 1) (t := 0) (L := 2 * b + 2 * c + 2) (z := z) o hℓ hc one π σ
        (.inl ⟨.inr le_rfl, .inl d0⟩) (by omega) (by omega) (by omega) hz big S high
    · rcases le_total g d with q | q
      · exact thirdsRel (s := ℓ + g - 1) (t := ℓ + (g + d) - 1) (L := 2 * b + 2 * c + 5 - 2 * ℓ - 2 * g)
          (z := z) o hℓ hc one π σ (.inl ⟨.inr le_rfl, .inr le_rfl⟩) (by omega) (by omega) (by omega)
          hz big S high
      · exact thirdsRel (s := ℓ + (g + d) - 1) (t := ℓ + d - 1) (L := 2 * b + 2 * c + 5 - 2 * ℓ - 2 * d)
          (z := z) o hℓ hc one π σ (.inr ⟨.inr le_rfl, .inr le_rfl⟩) (by omega) (by omega) (by omega)
          hz big S high
end CLBurrCat
end
section

/-! # Two-step extension, official form. -/
open BurrFamilyTools
namespace CLBurrCat
open Finset SimpleGraph CLBurrThree
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {ℓ c b g d : ℕ}

theorem thirdsTree (hc : 1 ≤ c) (one : 1 ≤ b + g + d) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ)
    (fine : Thirds ℓ c b g d) (V : Type) [Fintype V] (G : Digraph V)
    (chi : ((2 * Fintype.card (Vert ℓ c b g d) - 2 : ℕ) : ℕ∞) ≤ (fromRel G.Adj).chromaticNumber) :
    ContainsSubdigraph G (tree c d π σ) := by
  rw [size] at chi
  let n := Fintype.equivFin V
  obtain ⟨A, hA⟩ : ∃ A : V → V → Prop, ∀ x y, A x y ↔ G.Adj x y ∧ x ≠ y ∧ (G.Adj y x → n x < n y) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have o : ∀ x y, A x y → ¬ A y x := by
    intro x y h h'
    obtain ⟨a, -, u⟩ := (hA _ _).mp h
    obtain ⟨a', -, u'⟩ := (hA _ _).mp h'
    exact lt_asymm (u a') (u' a)
  have high : ¬ Col A univ (2 * (ℓ + 1 + c + b + g + d) - 3) := by
    rintro ⟨f, lt, pr⟩
    have one : ∀ x y, x ≠ y → G.Adj x y → f x ≠ f y := by
      intro x y ne a
      by_cases back : G.Adj y x
      · rcases lt_trichotomy (n x) (n y) with q | q | q
        · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun _ => q⟩)
        · exact (ne (n.injective q)).elim
        · exact (pr y (mem_univ _) x (mem_univ _) ((hA _ _).mpr ⟨back, ne.symm, fun _ => q⟩)).symm
      · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun h => (back h).elim⟩)
    have col : (fromRel G.Adj).Colorable (2 * (ℓ + 1 + c + b + g + d) - 3) :=
      ⟨Coloring.mk (fun x => ⟨f x, lt x (mem_univ _)⟩) (by
        intro x y a e
        obtain ⟨ne, a⟩ := (fromRel_adj _ _ _).mp a
        have e := congrArg Fin.val e
        rcases a with a | a
        · exact one x y ne a e
        · exact one y x ne.symm a e.symm)⟩
    have le := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
    have : 2 * (ℓ + 1 + c + b + g + d) - 2 ≤ 2 * (ℓ + 1 + c + b + g + d) - 3 := by exact_mod_cast le
    omega
  obtain ⟨f, inj, hf⟩ := catThirds o hc one π σ fine univ high
  exact ⟨f, inj, fun x y h => ((hA _ _).mp (hf x y h)).1⟩

/-- Burr's bound, official definitions, for every copy `T` of the tree on `Fin k`. -/
theorem thirdsFin (hc : 1 ≤ c) (one : 1 ≤ b + g + d) (π : Fin b → Fin ℓ) (σ : Fin g → Fin ℓ)
    (fine : Thirds ℓ c b g d)
    (k : ℕ) (T : Digraph (Fin k)) (φ : Vert ℓ c b g d ≃ Fin k)
    (iso : ∀ x y, (tree c d π σ).Adj x y ↔ T.Adj (φ x) (φ y)) :
    k = ℓ + 1 + c + b + g + d ∧ IsOrientedTree T ∧ ∀ (V : Type) [Fintype V] (G : Digraph V),
      ((2 * k - 2 : ℕ) : ℕ∞) ≤ (fromRel G.Adj).chromaticNumber → ContainsSubdigraph G T := by
  have hk : Fintype.card (Vert ℓ c b g d) = k := by simpa using Fintype.card_congr φ
  refine ⟨hk ▸ size, ⟨?_, ?_⟩, ?_⟩
  · intro x y h h'
    rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, ← iso] at h h'
    exact asym π σ _ _ h h'
  · have e : fromRel (tree c d π σ).Adj ≃g fromRel T.Adj :=
      { toEquiv := φ
        map_rel_iff' := by
          intro x y
          simp only [fromRel_adj, iso, ne_eq, EmbeddingLike.apply_eq_iff_eq] }
    exact e.isTree_iff.mp (isOrientedTree π σ).2
  · intro V _ G chi
    rw [← hk] at chi
    obtain ⟨f, inj, hf⟩ := thirdsTree hc one π σ fine V G chi
    refine ⟨f ∘ φ.symm, inj.comp φ.symm.injective, ?_⟩
    intro x y h
    apply hf
    rw [iso]
    simpa using h

/-- One kind of extra leaf: about a third as many out-leaves as spine vertices are enough. -/
theorem oneThird (hℓ : 2 ≤ ℓ) (gd : g = 0 ∨ d = 0) (h1 : ℓ + g + d ≤ c + 1) (h2 : 13 * ℓ ≤ g + c + 11)
    (h3 : ℓ + 3 * g ≤ 3 * b + 3) : Thirds ℓ c b g d :=
  ⟨2 * ℓ / 3 - 1, by omega, by omega, .inl ⟨gd, h1, by omega⟩⟩
end CLBurrCat

end

/- Proof and Lean formalization of the extension below by Claude (CL-BURR-R27).
   The original closure and crown family are credited above. -/
/-!
# CL-BURR-R27: many terminal centres

The family of `CLBurrFam.crownFin` (Rafael Jerônimo de Lima e Silva with Codex): a directed spine of `ℓ`
vertices whose last vertex sends to `r` centres, `b` out-leaves on the spine, `c` in-leaves on the centres.
There the number of centres is bounded by `r ≤ 2b+1`. Here every centre receives a leaf and the bound is
replaced by `r ≤ 2b+2` or `ℓ+r ≤ 2b+c+5`.

A path state that misses the tree has at most `m` exits outside the closed set, for some `m < r`; its other
successors then have in-degree at most `ℓ+r+c-2-m`, hence a surplus of at least `2b+1+2m`. Double counting
of these arcs shows that the surplus outweighs the exits.
-/

open BurrFamilyTools
namespace CLBurrFam
open Finset SimpleGraph CLBurrThree
open scoped Classical
variable {V : Type} {A : V → V → Prop} {B H : Finset V} {ℓ r c b : ℕ}

/-- Hall for thresholds: if the `i`-th one is met by `r-i` candidates, the centres can be chosen. -/
theorem nested {F : Finset V} (w : V → ℕ) {θ : Fin r → ℕ}
    (h : ∀ i : Fin r, r - i.val ≤ (F.filter (fun e => θ i ≤ w e)).card) :
    ∃ f : Fin r → V, Function.Injective f ∧ ∀ i, f i ∈ F ∧ θ i ≤ w (f i) := by
  obtain ⟨f, fi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun i : Fin r => F.filter (fun e => θ i ≤ w e))).mp (by
      intro s
      rcases s.eq_empty_or_nonempty with rfl | ne
      · simp
      obtain ⟨i, hi, mini⟩ := exists_min_image s id ne
      have h1 : s.card ≤ r - i.val := by
        have h := card_le_card_of_injOn (s := s) (t := Finset.Ico i.val r) (fun j => j.val)
          (fun j hj => mem_coe.mpr (Finset.mem_Ico.mpr ⟨mini j hj, j.2⟩)) (fun _ _ _ _ e => Fin.ext e)
        rwa [Nat.card_Ico] at h
      have h2 : F.filter (fun e => θ i ≤ w e) ⊆ s.biUnion (fun i => F.filter (fun e => θ i ≤ w e)) :=
        subset_biUnion_of_mem (fun i => F.filter (fun e => θ i ≤ w e)) hi
      exact h1.trans ((h i).trans (card_le_card h2)))
  exact ⟨f, fi, fun i => mem_filter.mp (hf i)⟩

/-- Leaves of the first `i+1` centres. -/
def upTo (τ : Fin c → Fin r) (i : Fin r) : ℕ := (univ.filter (fun j => τ j ≤ i)).card

theorem upTo_le (τ : Fin c → Fin r) (sur : Function.Surjective τ) (i : Fin r) :
    upTo τ i + (r - 1 - i.val) ≤ c := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin c))) (fun j => τ j ≤ i)
  have h2 : (univ : Finset (Fin r)).filter (fun t => ¬ t ≤ i) ⊆
      (univ.filter (fun j => ¬ τ j ≤ i)).image τ := by
    intro t ht
    obtain ⟨j, rfl⟩ := sur t
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩)
  have h3 := (card_le_card h2).trans card_image_le
  have h4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin r))) (fun t => t ≤ i)
  have h5 := card_le_card_of_injOn (s := (univ : Finset (Fin r)).filter (fun t => t ≤ i))
    (t := range (i.val + 1)) (fun j => j.val)
    (fun j hj => by
      have h : j ≤ i := (mem_filter.mp (mem_coe.mp hj)).2
      exact mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le h)))
    (fun _ _ _ _ e => Fin.ext e)
  rw [card_range] at h5
  rw [card_univ, Fintype.card_fin] at h1 h4
  unfold upTo
  omega

/-- A state either yields the tree, or some threshold has few candidates. -/
theorem fewExits (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (π : Fin b → Fin ℓ) (τ : Fin c → Fin r)
    (sub : H ⊆ B) (rich : ∀ x ∈ H, ℓ+r+c+b-1 ≤ (B.filter (A x)).card)
    (no : ¬ Within A B (crown π τ).Adj) {P : ℕ → V} (p : Path A H ℓ P) :
    ∃ i : Fin r, ((B.filter (A (P (ℓ-1))) \ (range ℓ).image P).filter
      (fun e => ℓ+r-1+upTo τ i ≤ (B.filter (fun y => A y e)).card)).card ≤ r - 1 - i.val := by
  by_contra! many
  obtain ⟨f, fi, mf⟩ := nested (F := B.filter (A (P (ℓ-1))) \ (range ℓ).image P)
    (fun e => (B.filter (fun y => A y e)).card) (θ := fun i => ℓ+r-1+upTo τ i)
    (fun i => by have := many i; omega)
  have fm (i) := mem_sdiff.mp (mf i).1
  let Y := (range ℓ).image P
  let X := Y ∪ univ.image f
  have sz : X.card ≤ ℓ+r := by
    have w : (univ.image f).card ≤ r := by
      simpa using card_image_le (s := univ) (f := f)
    exact (card_union_le _ _).trans (Nat.add_le_add p.card.le w)
  obtain ⟨u, ui, mu⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun j : Fin c => B.filter (fun y => A y (f (τ j))) \ X)).mp (by
      intro s
      rcases s.eq_empty_or_nonempty with rfl | ne
      · simp
      obtain ⟨j, hj, maxi⟩ := exists_max_image s τ ne
      have h1 : s.card ≤ upTo τ (τ j) :=
        card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, maxi x hx⟩
      have h2 : upTo τ (τ j) ≤ (B.filter (fun y => A y (f (τ j))) \ X).card := by
        refine room (x := f (τ j)) (m := ℓ+r-1) (mem_union_right _ (mem_image_of_mem f (mem_univ _)))
          (fun z => o _ _ (mem_filter.mp z).2 (mem_filter.mp z).2) (by omega) ?_
        have := (mf (τ j)).2
        omega
      exact h1.trans (h2.trans (card_le_card
        (subset_biUnion_of_mem (fun j : Fin c => B.filter (fun y => A y (f (τ j))) \ X) hj))))
  have mu (j) := mem_sdiff.mp (mu j)
  let Z := X ∪ univ.image u
  have sz' : Z.card ≤ ℓ+r+c := by
    have w : (univ.image u).card ≤ c := by
      simpa using card_image_le (s := univ) (f := u)
    exact (card_union_le _ _).trans (Nat.add_le_add sz w)
  obtain ⟨g, gi, mg⟩ := pick (fun j : Fin b => B.filter (A (P (π j)))) Z (by
    intro j
    rw [Fintype.card_fin]
    have hi := rich _ (p.2.1 _ (π j).2)
    refine room (m := ℓ+r+c-1) (x := P (π j)) ?_ ?_ (by omega) (by omega)
    · exact mem_union_left _ (mem_union_left _ (mem_img (π j).2))
    exact fun z => o _ _ (mem_filter.mp z).2 (mem_filter.mp z).2)
  exact no (crownFit π τ (P := P) ⟨p.1, fun i hi => sub (p.2.1 i hi), p.2.2⟩ fi gi ui fm
    (fun i => ⟨(mg i).1, fun z => (mg i).2 (mem_union_left _ (mem_union_left _ z))⟩) mu
    (fun i j e => (mg j).2 (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, e⟩))))
    (fun i j e => (mg j).2 (mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, e⟩))))

/-- Abstract closure: exits of a state are paid by the surplus of its other successors.
`N` bounds in-degrees, `G` counts the successors that stay. -/
theorem paidEnds (o : ∀ x y, A x y → ¬ A y x) {N G t R : ℕ} (hℓ : 1 ≤ ℓ) (sub : H ⊆ B) (G1 : 1 ≤ G)
    (ends : ∀ P, Path A H ℓ P → ∃ m ≤ R, ∃ E : Finset V, E.card ≤ m ∧
      m + (ℓ-1) + G ≤ (B.filter (A (P (ℓ-1)))).card ∧
      ∀ e ∈ B, A (P (ℓ-1)) e → (∀ i < ℓ, P i ≠ e) → e ∉ E → e ∈ H ∧
        (B.filter (fun y => A y e)).card + m ≤ N ∧
        2*N + t + 1 ≤ (B.filter (A e)).card + (B.filter (fun y => A y e)).card)
    (win : R ≤ t + 1 ∨ N - 1 ≤ 2*G) :
    ¬ ∃ P, Path A H ℓ P := by
  intro ex
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  choose! μ μR X Xc Xd ok using ends
  let S := fun (P : ℕ → V) (e : V) => e ∈ B ∧ A (P (ℓ-1)) e ∧ (∀ i < ℓ, P i ≠ e) ∧ e ∉ X P
  let En := fun U : Finset V => B.filter (fun e => ∃ P, Path A U ℓ P ∧ S P e)
  have mono : ∀ {U U' : Finset V}, U ⊆ U' → En U ⊆ En U' := by
    intro U U' h e he
    obtain ⟨m, P, p, z⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨m, P, ⟨p.1, fun i hi => h (p.2.1 i hi), p.2.2⟩, z⟩
  obtain ⟨U, hu, mini⟩ := exists_min_image
    (H.powerset.filter (fun U => (∃ P, Path A U ℓ P) ∧ En U ⊆ U)) card
    ⟨H, mem_filter.mpr ⟨mem_powerset_self _, ex, by
      intro e he
      obtain ⟨m, P, p, z⟩ := mem_filter.mp he
      exact (ok P p e z.1 z.2.1 z.2.2.1 z.2.2.2).1⟩⟩
  obtain ⟨uh, ⟨P, p⟩, cl⟩ := mem_filter.mp hu
  rw [mem_powerset] at uh
  have up : ∀ {R}, Path A U ℓ R → Path A H ℓ R :=
    fun r => ⟨r.1, fun i hi => uh (r.2.1 i hi), r.2.2⟩
  -- the staying successors of a state
  let F := fun P : ℕ → V => (B.filter (A (P (ℓ-1))) \ (range ℓ).image P) \ X P
  have Fm : ∀ {P e}, e ∈ F P ↔ S P e := by
    intro P e
    simp only [F, S, mem_sdiff, mem_filter, mem_image, mem_range, not_exists, not_and]
    tauto
  have Fc : ∀ {P}, Path A U ℓ P → G ≤ (F P).card := by
    intro P p
    have h1 := Xd P (up p)
    have h2 := Xc P (up p)
    have h3 := le_card_sdiff (X P) (B.filter (A (P (ℓ-1))) \ (range ℓ).image P)
    have h4 : μ P + G ≤ (B.filter (A (P (ℓ-1))) \ (range ℓ).image P).card :=
      room (x := P (ℓ-1)) (m := ℓ-1) (mem_img (by omega)) (fun h => irr _ (mem_filter.mp h).2)
        (by rw [p.card]; omega) (by omega)
    change G ≤ ((B.filter (A (P (ℓ-1))) \ (range ℓ).image P) \ X P).card
    omega
  have step {R} (r : Path A U ℓ R) : ∃ e, S R e := by
    obtain ⟨e, he⟩ := card_pos.mp (show 0 < (F R).card by have := Fc r; omega)
    exact ⟨e, Fm.mp he⟩
  have suffix (t : ℕ) (ht : t ≤ ℓ) :
      ∃ R, Path A U ℓ R ∧ ∀ i < ℓ, ℓ ≤ i+t → R i ∈ En U := by
    induction t with
    | zero => exact ⟨P, p, fun i hi h => by omega⟩
    | succ t ih =>
      obtain ⟨R, r, tail⟩ := ih (by omega)
      obtain ⟨e, m⟩ := step r
      have me : e ∈ En U := mem_filter.mpr ⟨m.1, R, r, m⟩
      obtain ⟨Q, q, last, rest⟩ := slidePath hℓ r (cl me) m.2.2.1 m.2.1
      refine ⟨Q, q, fun i hi h => ?_⟩
      by_cases u : i+1 < ℓ
      · rw [rest i u]
        exact tail _ u (by omega)
      rw [show i = ℓ-1 by omega, last]
      exact me
  obtain ⟨R', r', tail⟩ := suffix ℓ le_rfl
  have eq : En U = U := eq_of_subset_of_card_le cl (mini _ (mem_filter.mpr
    ⟨mem_powerset.mpr (cl.trans uh), ⟨R', r'.1, fun i hi => tail i hi (by omega), r'.2.2⟩, mono cl⟩))
  have non : U.Nonempty := ⟨P 0, p.2.1 0 hℓ⟩
  have arr : ∀ x ∈ U, ∃ J, (Path A U ℓ J ∧ J (ℓ-1) = x) := by
    intro x hx
    have hx' : x ∈ En U := by rwa [eq]
    obtain ⟨-, Q, q, d⟩ := mem_filter.mp hx'
    obtain ⟨J, j, last, -⟩ := slidePath hℓ q hx d.2.2.1 d.2.1
    exact ⟨J, j, last⟩
  choose! J jp jl using arr
  -- in-degrees and surplus in `U`
  have sur : ∀ x ∈ U, (B.filter (fun y => A y x)).card ≤ N ∧
      2*N + t + 1 ≤ (B.filter (A x)).card + (B.filter (fun y => A y x)).card := by
    intro x hx
    have hx' : x ∈ En U := by rwa [eq]
    obtain ⟨-, Q, q, d⟩ := mem_filter.mp hx'
    have := ok Q (up q) x d.1 d.2.1 d.2.2.1 d.2.2.2
    omega
  let M := fun x => N - (B.filter (fun y => A y x)).card
  let m := fun x => μ (J x)
  have stay : ∀ x ∈ U, F (J x) ⊆ U.filter (A x) ∧ ∀ e ∈ F (J x), m x ≤ M e := by
    intro x hx
    have key : ∀ e ∈ F (J x), e ∈ U ∧ A x e ∧ m x ≤ M e := by
      intro e he
      have s := Fm.mp he
      have h1 := ok _ (up (jp x hx)) e s.1 s.2.1 s.2.2.1 s.2.2.2
      refine ⟨cl (mem_filter.mpr ⟨s.1, _, jp x hx, s⟩), ?_, ?_⟩
      · have := s.2.1
        rwa [jl x hx] at this
      · dsimp only [M, m]
        omega
    exact ⟨fun e he => mem_filter.mpr ⟨(key e he).1, (key e he).2.1⟩, fun e he => (key e he).2.2⟩
  have outs : ∀ x ∈ U, (B.filter (A x)).card ≤ (U.filter (A x)).card + m x := by
    intro x hx
    have h1 : B.filter (A x) ⊆ U.filter (A x) ∪ X (J x) := by
      intro e he
      obtain ⟨eB, a⟩ := mem_filter.mp he
      by_cases eX : e ∈ X (J x)
      · exact mem_union_right _ eX
      refine mem_union_left _ (mem_filter.mpr ⟨?_, a⟩)
      by_cases z : ∀ i < ℓ, J x i ≠ e
      · exact cl (mem_filter.mpr ⟨eB, _, jp x hx, eB, by rwa [jl x hx], z, eX⟩)
      · push Not at z
        obtain ⟨i, hi, rfl⟩ := z
        exact (jp x hx).2.1 _ hi
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 := Xc _ (up (jp x hx))
    dsimp only [m]
    omega
  -- balance: the exits pay for the whole surplus
  have bal : ∑ x ∈ U, (t + 1 + 2 * M x) ≤ ∑ x ∈ U, m x := by
    have h1 : ∑ x ∈ U, ((U.filter (fun y => A y x)).card + (t + 1 + 2 * M x)) ≤
        ∑ x ∈ U, ((U.filter (A x)).card + m x) := by
      refine sum_le_sum fun x hx => ?_
      have h1 := outs x hx
      have h2 := sur x hx
      have h3 := card_le_card (filter_subset_filter (fun y => A y x) (uh.trans sub))
      dsimp only [M]
      omega
    have h2 := dbl A U
    simp only [sum_add_distrib] at h1 ⊢
    omega
  have big : ∀ x ∈ U, m x ≤ R := fun x hx => μR _ (up (jp x hx))
  rcases win with w | w
  · -- few centres
    have h1 : ∀ x ∈ U, M x = 0 := by
      by_contra! h
      obtain ⟨x, hx, ne⟩ := h
      have := sum_lt_sum (s := U) (f := m) (g := fun x => t + 1 + 2 * M x)
        (fun y hy => by have := big y hy; omega) ⟨x, hx, by have := big x hx; omega⟩
      omega
    have h2 : ∀ x ∈ U, m x = 0 := by
      intro x hx
      obtain ⟨e, he⟩ := card_pos.mp (show 0 < (F (J x)).card by have := Fc (jp x hx); omega)
      have h3 := (stay x hx).2 e he
      have h4 := h1 e (mem_filter.mp ((stay x hx).1 he)).1
      omega
    have h3 := sum_lt_sum_of_nonempty non (f := m) (g := fun x => t + 1 + 2 * M x)
      (fun x hx => by have := h2 x hx; omega)
    omega
  · -- double counting
    have h1 : ∑ x ∈ U, G * m x ≤ ∑ x ∈ U, ∑ e ∈ U.filter (A x), M e := by
      refine sum_le_sum fun x hx => ?_
      have h2 : G * m x ≤ ∑ e ∈ F (J x), M e := by
        calc G * m x ≤ (F (J x)).card * m x := Nat.mul_le_mul_right _ (Fc (jp x hx))
          _ = ∑ _e ∈ F (J x), m x := by rw [sum_const, smul_eq_mul]
          _ ≤ _ := sum_le_sum (stay x hx).2
      exact h2.trans (sum_le_sum_of_subset (stay x hx).1)
    have h2 : ∑ x ∈ U, ∑ e ∈ U.filter (A x), M e =
        ∑ e ∈ U, (U.filter (fun y => A y e)).card * M e := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
    have h3 : ∑ e ∈ U, (U.filter (fun y => A y e)).card * M e ≤ ∑ e ∈ U, G * (2 * M e) := by
      refine sum_le_sum fun e he => ?_
      have h4 := card_le_card (filter_subset_filter (fun y => A y e) (uh.trans sub))
      rcases Nat.eq_zero_or_pos (M e) with z | z
      · rw [z]
        simp
      · have h5 : (U.filter (fun y => A y e)).card ≤ 2 * G := by
          dsimp only [M] at z
          omega
        calc _ ≤ 2 * G * M e := Nat.mul_le_mul_right _ h5
          _ = _ := by ring
    rw [h2] at h1
    have h4 := h1.trans h3
    rw [← mul_sum, ← mul_sum] at h4
    have h5 := Nat.le_of_mul_le_mul_left h4 G1
    rw [sum_add_distrib, sum_const, smul_eq_mul] at bal
    have h6 := card_pos.mpr non
    have h7 : 1 ≤ U.card * (t + 1) := Nat.mul_pos h6 (by omega)
    omega

/-- `manyEnds` with the new bound on the number of centres. -/
theorem wideEnds (o : ∀ x y, A x y → ¬ A y x)
    (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (cap : r ≤ 2*b+2 ∨ ℓ+r ≤ 2*b+c+5)
    (π : Fin b → Fin ℓ) (τ : Fin c → Fin r) (surj : Function.Surjective τ)
    (deg : ∀ x ∈ B, 2*(ℓ+r+c+b)-3 ≤ (B.filter (A x)).card + (B.filter (fun y => A y x)).card)
    (no : ¬ Within A B (crown π τ).Adj)
    (hb : H = B.filter (fun x => ℓ+r+c+b-1 ≤ (B.filter (A x)).card)) :
    ¬ ∃ P, Path A H ℓ P := by
  have sub : H ⊆ B := by rw [hb]; exact filter_subset _ _
  have rich (x) (hx : x ∈ H) : ℓ+r+c+b-1 ≤ (B.filter (A x)).card := by
    rw [hb] at hx
    exact (mem_filter.mp hx).2
  have rc : r ≤ c := by
    simpa using Fintype.card_le_of_surjective τ surj
  refine paidEnds (N := ℓ+r+c-2) (G := b+c+1) (t := 2*b) (R := r-1) o hℓ sub (by omega) ?_
    (by omega)
  intro P p
  obtain ⟨i, few⟩ := fewExits o hℓ π τ sub rich no p
  have h1 := rich _ (p.2.1 (ℓ-1) (by omega))
  have h2 := upTo_le τ surj i
  have h3 := i.2
  refine ⟨r-1-i.val, by omega, _, few, by omega, ?_⟩
  intro e em a n ne
  have lo : ¬ ℓ+r-1+upTo τ i ≤ (B.filter (fun y => A y e)).card := fun hi =>
    ne (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨em, a⟩, by
      intro m
      obtain ⟨i, hi, eq⟩ := mem_image.mp m
      exact n i (mem_range.mp hi) eq⟩, hi⟩)
  have := deg e em
  rw [hb]
  exact ⟨mem_filter.mpr ⟨em, by omega⟩, by omega, by omega⟩

theorem wideRel [Fintype V] (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ)
    (hr : 1 ≤ r) (cap : r ≤ 2*b+2 ∨ ℓ+r ≤ 2*b+c+5) (budget : ℓ ≤ 2*c+1)
    (π : Fin b → Fin ℓ) (τ : Fin c → Fin r) (surj : Function.Surjective τ)
    (S : Finset V) (high : ¬ Col A S (2*(ℓ+r+c+b)-3)) : Within A S (crown π τ).Adj := by
  obtain ⟨B, sub, _, bad, deg⟩ := crit o high
  suffices Within A B (crown π τ).Adj by
    obtain ⟨f, fi, m, a⟩ := this
    exact ⟨f, fi, fun i => sub (m i), a⟩
  by_contra no
  have rc : r ≤ c := by
    simpa using Fintype.card_le_of_surjective τ surj
  let h := fun x => ℓ+r+c+b-1 ≤ (B.filter (A x)).card
  have highCol : Col A (B.filter h) (ℓ-1) := by
    by_contra hi
    exact wideEnds o hℓ hr cap π τ surj deg no rfl (long o hℓ hi)
  let L := B.filter (fun x => ¬ h x)
  have inn : ∀ x ∈ L, ℓ+r+c+b-1 ≤ (B.filter (fun y => A y x)).card := by
    intro x hx
    obtain ⟨m, n⟩ := mem_filter.mp hx
    unfold h at n
    have := deg x m
    omega
  have lowCol := crownLow o hℓ hr π τ (filter_subset _ _) inn no
  exact bad (monoCol (glue (p := h) highCol lowCol) (by omega))
/-- Burr's bound for a directed spine with many terminal centres. -/
theorem wideTree (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (cap : r ≤ 2*b+2 ∨ ℓ+r ≤ 2*b+c+5) (budget : ℓ ≤ 2*c+1)
    (π : Fin b → Fin ℓ) (τ : Fin c → Fin r) (surj : Function.Surjective τ) (V : Type) [Fintype V] (D : Digraph V)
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
  obtain ⟨f,fi,_,fa⟩ := wideRel o hℓ hr cap budget π τ surj univ high
  exact ⟨f,fi,fun i j h => ((hA _ _).mp (fa i j h)).1⟩
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs

/-- Official form on `Fin k`. The two steps from `wideRel` follow `crownTree` and `crownFin`. -/
theorem wideFin (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (cap : r ≤ 2*b+2 ∨ ℓ+r ≤ 2*b+c+5) (budget : ℓ ≤ 2*c+1) (π : Fin b → Fin ℓ) (τ : Fin c → Fin r)
    (surj : Function.Surjective τ)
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
  obtain ⟨f,fi,fa⟩ := wideTree hℓ hr cap budget π τ surj V D (by rw [size]; exact high)
  exact ⟨f ∘ σ,fi.comp σ.injective,fun i j h => fa _ _ ((lab i j).mp h)⟩
end CLBurrFam

/- Proof and Lean formalization by Claude, CL-BURR-R28. -/
section
/-!
# CL-BURR-R28: one in-leaf at the end of a directed spine

A directed spine of `ℓ` vertices ends in `e`. There are `b` out-leaves on the spine, `d` out-leaves at `e`
and a single in-leaf, at `e`: an out-arborescence with unbranched interior, plus one opposite leaf.

The rank method is by Rafael Jerônimo de Lima e Silva (@rafajero) with Codex (B490-B493). The changes:
the ranks have no ceiling, from `ℓ+2` on a rank only asks for `d+ℓ-1` out-neighbours, and the certificate at
`q` asks for `q/2` further ones. Without the tree every vertex of rank above `ℓ` has all its in-neighbours in
the window of `ℓ` ranks below it. Ranks modulo `ℓ+1` are then a proper colouring.
-/

open BurrFamilyTools
namespace CLBurrTip
open Finset SimpleGraph CLBurrThree CLBurrFam CLBurrPath CLBurrCat
open CLBurrMid (room2 Xcard)
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {ℓ b d : ℕ}

/-- Leaves on the last `s` spine vertices. -/
def late (π : Fin b → Fin ℓ) (s : ℕ) : ℕ := (univ.filter (fun j => ℓ ≤ (π j).val + s)).card

/-- The leaves are not concentrated at the start of the spine. -/
def Slack (d : ℕ) (π : Fin b → Fin ℓ) : Prop :=
  ℓ ≤ 2*b+2 ∧ ∀ s, 1 ≤ s → s < ℓ → s ≤ 2 * (late π s + min d 1)

noncomputable def outs (A : V → V → Prop) (x : V) : Finset V := univ.filter (A x)
noncomputable def ins (A : V → V → Prop) (x : V) : Finset V := univ.filter (fun y => A y x)

theorem mem_outs {x y : V} : y ∈ outs A x ↔ A x y := by simp [outs]
theorem mem_ins {x y : V} : y ∈ ins A x ↔ A y x := by simp [ins]

/-- Leaves on the poor part of the window. -/
abbrev Poor (π : Fin b → Fin ℓ) (s : ℕ) := {j : Fin b // (π j).val + s < ℓ}

theorem poor_card (π : Fin b → Fin ℓ) (s : ℕ) : Fintype.card (Poor π s) + late π s = b := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin b))) (fun j => (π j).val + s < ℓ)
  rw [card_univ, Fintype.card_fin] at h
  rw [Fintype.card_subtype]
  simpa only [late, not_lt] using h

omit [Fintype V] in
theorem imc' {ι : Type} [Fintype ι] (f : ι → V) : (univ.image f).card ≤ Fintype.card ι := by
  simpa using card_image_le (s := (univ : Finset ι)) (f := f)

section place
variable (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (π : Fin b → Fin ℓ) {Q : ℕ → V} {s : ℕ}
  (qi : Set.InjOn Q (range (ℓ+1) : Set ℕ)) (st : ∀ i < ℓ, A (Q i) (Q (i+1)))
include o hℓ qi st

/-- In-leaf, poor leaves and leaves of the end. -/
theorem scarce (deg : 2*(ℓ+b+d+2) - 3 ≤ (outs A (Q ℓ)).card + (ins A (Q ℓ)).card)
    (tip : d+ℓ-1 ≤ (outs A (Q ℓ)).card) {y : V} (ya : A y (Q ℓ)) (yn : y ∉ (range (ℓ+1)).image Q)
    (poor : ∀ i < ℓ, i+s < ℓ → b+d+1 ≤ (outs A (Q i) \ (range (ℓ+1)).image Q).card + (s+1)/2)
    (sl : 0 < Fintype.card (Poor π s) → Fintype.card (Poor π s) + (s+1)/2 ≤ b + min d 1) :
    ∃ (u : V) (w : Poor π s → V) (v : Fin d → V), Function.Injective w ∧ Function.Injective v ∧
      A u (Q ℓ) ∧ (∀ j, A (Q (π j.1)) (w j)) ∧ (∀ j, A (Q ℓ) (v j)) ∧
      u ∉ (range (ℓ+1)).image Q ∧ (∀ j, w j ∉ (range (ℓ+1)).image Q) ∧
      (∀ j, v j ∉ (range (ℓ+1)).image Q) ∧ (∀ j, u ≠ w j) ∧ (∀ j, u ≠ v j) ∧ ∀ i j, w i ≠ v j := by
  set X := (range (ℓ+1)).image Q with hX
  set β := Fintype.card (Poor π s) with hβ
  have βb : β ≤ b := by have := poor_card π s; omega
  have pos (j : Poor π s) : 0 < β := Fintype.card_pos_iff.mpr ⟨j⟩
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  have uv : ∀ {u v}, A u (Q ℓ) → A (Q ℓ) v → u ≠ v := by
    rintro u v a a' rfl
    exact o _ _ a a'
  by_cases big : β + d + 1 ≤ (outs A (Q ℓ) \ X).card
  · -- the end has many exits: in-leaf first
    obtain ⟨w, wi, hw⟩ := pick (fun j : Poor π s => outs A (Q (π j.1))) (X ∪ {y}) (by
      intro j
      have h1 := poor _ (π j.1).2 j.2
      have h2 := sl (pos j)
      exact shrink (n := 1) (by omega) (by simp))
    obtain ⟨v, vi, hv⟩ := pick (fun _ : Fin d => outs A (Q ℓ)) (X ∪ univ.image w) (by
      intro _
      rw [Fintype.card_fin]
      exact shrink (n := β) (by omega) (imc' w))
    refine ⟨y, w, v, wi, vi, ya, fun j => mem_outs.mp (hw j).1, fun j => mem_outs.mp (hv j).1, yn,
      fun j h => (hw j).2 (mem_union_left _ h), fun j h => (hv j).2 (mem_union_left _ h),
      fun j h => (hw j).2 (mem_union_right _ (by simp [h])), fun j => uv ya (mem_outs.mp (hv j).1),
      fun i j h => (hv j).2 (mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, h⟩))⟩
  · -- the end has few exits, so many entries: in-leaf last
    obtain ⟨v, vi, hv⟩ := pick (fun _ : Fin d => outs A (Q ℓ)) X (by
      intro _
      rw [Fintype.card_fin]
      exact extOut (B := univ) o qi st hℓ (show ℓ + d - 1 ≤ (outs A (Q ℓ)).card by omega))
    obtain ⟨w, wi, hw⟩ := pick (fun j : Poor π s => outs A (Q (π j.1))) (X ∪ univ.image v) (by
      intro j
      have h1 := poor _ (π j.1).2 j.2
      have h2 := sl (pos j)
      exact shrink (n := d) (by omega) (imc v))
    have many : ℓ+2*b+2*d+1 ≤ ((outs A (Q ℓ) ∪ ins A (Q ℓ)) \ X).card := by
      refine room (x := Q ℓ) (m := ℓ) (mem_img (by omega)) ?_ (by simpa using Xcard) ?_
      · intro h
        rcases mem_union.mp h with h | h
        · exact irr _ (mem_outs.mp h)
        · exact irr _ (mem_ins.mp h)
      · rw [card_union_of_disjoint (disjoint_left.mpr fun z h h' => o _ _ (mem_outs.mp h) (mem_ins.mp h'))]
        omega
    rw [union_sdiff_distrib] at many
    have h1 := card_union_le (outs A (Q ℓ) \ X) (ins A (Q ℓ) \ X)
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (ins A (Q ℓ) \ (X ∪ (univ.image v ∪ univ.image w))).card from
      shrink (m := 1) (n := d + β) (by omega) ((card_union_le _ _).trans (Nat.add_le_add (imc v) (imc' w))))
    obtain ⟨um, un⟩ := mem_sdiff.mp hu
    refine ⟨u, w, v, wi, vi, mem_ins.mp um, fun j => mem_outs.mp (hw j).1, fun j => mem_outs.mp (hv j).1,
      fun h => un (mem_union_left _ h), fun j h => (hw j).2 (mem_union_left _ h), fun j => (hv j).2,
      fun j h => un (mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, h.symm⟩))),
      fun j => uv (mem_ins.mp um) (mem_outs.mp (hv j).1),
      fun i j h => (hw i).2 (mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, h.symm⟩))⟩

/-- A window whose late positions are rich carries the tree, if the end has an outside entry. -/
theorem place (deg : 2*(ℓ+b+d+2) - 3 ≤ (outs A (Q ℓ)).card + (ins A (Q ℓ)).card)
    (tip : d+ℓ-1 ≤ (outs A (Q ℓ)).card) {y : V} (ya : A y (Q ℓ)) (yn : y ∉ (range (ℓ+1)).image Q)
    (poor : ∀ i < ℓ, i+s < ℓ → b+d+1 ≤ (outs A (Q i) \ (range (ℓ+1)).image Q).card + (s+1)/2)
    (rich : ∀ i < ℓ, ℓ ≤ i+s → ℓ+b+d+1 ≤ (outs A (Q i)).card)
    (sl : 0 < Fintype.card (Poor π s) → Fintype.card (Poor π s) + (s+1)/2 ≤ b + min d 1) :
    Has A 1 d π (Fin.elim0 : Fin 0 → Fin ℓ) := by
  obtain ⟨u, w, v, wi, vi, ua, wa, va, uX, wX, vX, uw, uv, wv⟩ :=
    scarce o hℓ π qi st deg tip ya yn poor sl
  set X := (range (ℓ+1)).image Q with hX
  let Y := X ∪ ({u} ∪ (univ.image w ∪ univ.image v))
  have irr : ∀ x, ¬ A x x := fun x h => o _ _ h h
  have cnt := poor_card π s
  have Yc : Y.card ≤ ℓ+1+(1+(Fintype.card (Poor π s)+d)) :=
    (card_union_le _ _).trans (Nat.add_le_add Xcard ((card_union_le _ _).trans
      (Nat.add_le_add (by simp) ((card_union_le _ _).trans (Nat.add_le_add (imc' w) (imc v))))))
  have rest : Fintype.card {j : Fin b // ¬ (π j).val + s < ℓ} = late π s := by
    rw [Fintype.card_subtype]
    simp only [late, not_lt]
  obtain ⟨z, zi, hz⟩ := pick (fun j : {j : Fin b // ¬ (π j).val + s < ℓ} => outs A (Q (π j.1))) Y (by
    intro j
    rw [rest]
    have h1 := rich _ (π j.1).2 (not_lt.mp j.2)
    exact room (x := Q (π j.1)) (m := ℓ+1+Fintype.card (Poor π s)+d)
      (mem_union_left _ (mem_img (by omega))) (fun h => irr _ (mem_outs.mp h)) (by omega) (by omega))
  have zu (j) : u ≠ z j := fun h => (hz j).2 (mem_union_right _ (mem_union_left _ (by simp [h])))
  have zw (i j) : w i ≠ z j := fun h => (hz j).2 (mem_union_right _ (mem_union_right _
    (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, h⟩))))
  have zv (i j) : v i ≠ z j := fun h => (hz j).2 (mem_union_right _ (mem_union_right _
    (mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, h⟩))))
  let g : Fin b → V := fun j => if h : (π j).val + s < ℓ then w ⟨j, h⟩ else z ⟨j, h⟩
  have g1 {j} (h : (π j).val + s < ℓ) : g j = w ⟨j, h⟩ := dif_pos h
  have g2 {j} (h : ¬ (π j).val + s < ℓ) : g j = z ⟨j, h⟩ := dif_neg h
  refine assemble (r := fun _ => u) (w := g) (u := Fin.elim0) (v := v) π Fin.elim0 qi st
    (fun i j _ => Subsingleton.elim i j) ?_ (fun i => i.elim0) vi (fun _ => uX) ?_ (fun i => i.elim0) vX
    ?_ (fun _ j => j.elim0) (fun _ => uv) (fun _ j => j.elim0) ?_ (fun i => i.elim0) (fun _ => ua) ?_
    (fun i => i.elim0) va
  · intro i j h
    by_cases hi : (π i).val + s < ℓ <;> by_cases hj : (π j).val + s < ℓ
    · rw [g1 hi, g1 hj] at h
      exact congrArg Subtype.val (wi h)
    · rw [g1 hi, g2 hj] at h
      exact (zw _ _ h).elim
    · rw [g2 hi, g1 hj] at h
      exact (zw _ _ h.symm).elim
    · rw [g2 hi, g2 hj] at h
      exact congrArg Subtype.val (zi h)
  · intro j
    by_cases h : (π j).val + s < ℓ
    · rw [g1 h]
      exact wX _
    · rw [g2 h]
      exact fun m => (hz _).2 (mem_union_left _ m)
  · intro _ j
    by_cases h : (π j).val + s < ℓ
    · rw [g1 h]
      exact uw _
    · rw [g2 h]
      exact zu _
  · intro i j
    by_cases h : (π i).val + s < ℓ
    · rw [g1 h]
      exact wv _ _
    · rw [g2 h]
      exact (zv _ _).symm
  · intro j
    by_cases h : (π j).val + s < ℓ
    · rw [g1 h]
      exact wa ⟨j, h⟩
    · rw [g2 h]
      exact mem_outs.mp (hz _).1
end place

/-! ### Ranks -/

/-- Every rank above one has a predecessor one below. Ranks up to `ℓ+1` need a certificate, the
others only `d+ℓ-1` out-neighbours. -/
def Fea (A : V → V → Prop) (ℓ b d : ℕ) (f : V → ℕ) : Prop :=
  ∀ x, 0 < f x → (1 < f x → ∃ y, A y x ∧ f y + 1 = f x) ∧
    (f x ≤ ℓ+1 → ∃ q < f x, ℓ+b+d+2 + q/2 ≤ (supply A f q x).card + q + 1) ∧
    (ℓ+1 < f x → d+ℓ-1 ≤ (outs A x).card)

theorem trace {f : V → ℕ} (ok : Fea A ℓ b d f) (n : ℕ) : ∀ x, f x = n+1 →
    ∃ p : ℕ → V, p n = x ∧ (∀ i ≤ n, f (p i) = i+1) ∧ ∀ i < n, A (p i) (p (i+1)) := by
  induction n with
  | zero => exact fun x eq => ⟨fun _ => x, rfl, fun i hi => by simp [show i = 0 by omega, eq], fun i hi => by omega⟩
  | succ n ih =>
    intro x eq
    obtain ⟨y, e, prev⟩ := (ok x (by omega)).1 (by omega)
    obtain ⟨p, last, rank, step⟩ := ih y (by omega)
    refine ⟨fun i => if i = n+1 then x else p i, if_pos rfl, ?_, ?_⟩
    · intro i hi
      dsimp only
      split
      · subst i; exact eq
      · exact rank _ (by omega)
    · intro i hi
      by_cases z : i = n
      · subst i; simp [last, e]
      · simp only [if_neg (show i ≠ n+1 by omega), if_neg (show i+1 ≠ n+1 by omega)]
        exact step _ (by omega)

theorem bounded {f : V → ℕ} (ok : Fea A ℓ b d f) (x : V) : f x ≤ Fintype.card V := by
  rcases Nat.eq_zero_or_pos (f x) with h | h
  · omega
  obtain ⟨p, -, rank, -⟩ := trace ok (f x - 1) x (by omega)
  have := card_le_card_of_injOn (s := range (f x)) (t := (univ : Finset V)) p (fun _ _ => mem_coe.mpr (mem_univ _)) (by
    intro i hi j hj e
    have hi := mem_range.mp (mem_coe.mp hi)
    have hj := mem_range.mp (mem_coe.mp hj)
    have h1 := rank i (by omega)
    have h2 := rank j (by omega)
    rw [e] at h1
    omega)
  simpa using this

theorem peak (A : V → V → Prop) (ℓ b d : ℕ) : ∃ f, Fea A ℓ b d f ∧
    ∀ g, Fea A ℓ b d g → ∑ x, g x ≤ ∑ x, f x := by
  let S := univ.filter fun g : V → Fin (Fintype.card V + 1) => Fea A ℓ b d (fun x => (g x).val)
  have start : (fun _ => (0 : Fin (Fintype.card V + 1))) ∈ S :=
    mem_filter.mpr ⟨mem_univ _, by simp [Fea]⟩
  obtain ⟨g, hg, top⟩ := S.exists_max_image (fun u => ∑ x, (u x).val) ⟨_, start⟩
  refine ⟨fun x => (g x).val, (mem_filter.mp hg).2, fun f ok => ?_⟩
  exact top (fun x => ⟨f x, Nat.lt_succ_of_le (bounded ok x)⟩) (mem_filter.mpr ⟨mem_univ _, ok⟩)

section free
variable (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (π : Fin b → Fin ℓ) (slack : Slack d π)
  (deg : ∀ x, 2*(ℓ+b+d+2) - 3 ≤ (outs A x).card + (ins A x).card)
  (no : ¬ Has A 1 d π (Fin.elim0 : Fin 0 → Fin ℓ)) {f : V → ℕ} (ok : Fea A ℓ b d f)
include o hℓ slack deg no ok

/-- An out-neighbour `z` of a vertex of rank `n ≥ ℓ` receives arcs only from the window. -/
theorem gate {n : ℕ} (hn : ℓ ≤ n) {x z : V} (hx : f x = n)
    (cl : ∀ y, ℓ+1 ≤ f y → f y ≤ n → (ins A y).card ≤ ℓ) (a : A x z)
    (hz : f z + ℓ ≤ n ∨ n < f z) (tip : d+ℓ-1 ≤ (outs A z).card) :
    (ins A z).card ≤ ℓ ∧ ∀ y, A y z → n < f y + ℓ ∧ f y ≤ n := by
  obtain ⟨p, last, rank, step⟩ := trace ok (n-1) x (by omega)
  let s := n - ℓ
  let Q : ℕ → V := fun i => if i < ℓ then p (s+i) else z
  have Q1 {i} (h : i < ℓ) : Q i = p (s+i) := if_pos h
  have Q2 : Q ℓ = z := if_neg (lt_irrefl _)
  have rk {i} (h : i < ℓ) : f (Q i) = s+i+1 := by rw [Q1 h]; exact rank _ (by omega)
  have qi : Set.InjOn Q (range (ℓ+1) : Set ℕ) := by
    intro i hi j hj e
    have hi := mem_range.mp (mem_coe.mp hi)
    have hj := mem_range.mp (mem_coe.mp hj)
    have e := congrArg f e
    by_cases h1 : i < ℓ <;> by_cases h2 : j < ℓ
    · rw [rk h1, rk h2] at e; omega
    · rw [rk h1, show j = ℓ by omega, Q2] at e; omega
    · rw [rk h2, show i = ℓ by omega, Q2] at e; omega
    · omega
  have st : ∀ i < ℓ, A (Q i) (Q (i+1)) := by
    intro i hi
    by_cases h : i+1 < ℓ
    · rw [Q1 hi, Q1 h]
      exact step (s+i) (by omega)
    · rw [Q1 hi, show i+1 = ℓ by omega, Q2, show s+i = n-1 by omega, last]
      exact a
  have inside : ∀ y, A y z → y ∈ (range (ℓ+1)).image Q := by
    intro y ya
    by_contra yn
    refine no (place (s := s) o hℓ π qi st (deg _) (by rwa [Q2]) (y := y) (by rwa [Q2]) yn ?_ ?_ ?_)
    · intro i hi low
      have r := rk hi
      obtain ⟨q, qt, fee⟩ := (ok (Q i) (by omega)).2.1 (by omega)
      let I := (range ℓ \ range (q-s)).erase i
      have size : I.card + (q-s) + 1 = ℓ := by
        have ci : i ∈ range ℓ \ range (q-s) := mem_sdiff.mpr ⟨mem_range.mpr hi, by simp; omega⟩
        have h1 := card_sdiff_add_card_eq_card (range_mono (show q-s ≤ ℓ by omega))
        rw [card_range, card_range] at h1
        have h2 := card_erase_add_one ci
        change ((range ℓ \ range (q-s)).erase i).card + (q-s) + 1 = ℓ
        omega
      have sub : supply A f q (Q i) ⊆ (outs A (Q i) \ (range (ℓ+1)).image Q) ∪ (I.image Q ∪ {Q ℓ}) := by
        intro y hy
        obtain ⟨-, edge, big⟩ := mem_filter.mp hy
        by_cases used : y ∈ (range (ℓ+1)).image Q
        · refine mem_union_right _ ?_
          obtain ⟨j, hj, rfl⟩ := mem_image.mp used
          have hj := mem_range.mp hj
          by_cases jl : j < ℓ
          · have := rk jl
            have ne : j ≠ i := by rintro rfl; exact o _ _ edge edge
            exact mem_union_left _ (mem_image_of_mem _ (mem_erase.mpr ⟨ne, mem_sdiff.mpr
              ⟨mem_range.mpr jl, fun h => by have := mem_range.mp h; omega⟩⟩))
          · rw [show j = ℓ by omega]
            exact mem_union_right _ (mem_singleton_self _)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_outs.mpr edge, used⟩)
      have h1 := (card_le_card sub).trans (card_union_le _ _)
      have h2 := card_union_le (I.image Q) {Q ℓ}
      have h3 := card_image_le (s := I) (f := Q)
      rw [card_singleton] at h2
      omega
    · intro i hi high
      have r := rk hi
      have h1 := cl (Q i) (by omega) (by omega)
      have h2 := deg (Q i)
      omega
    · intro pos
      have cnt := poor_card π s
      obtain ⟨j⟩ := Fintype.card_pos_iff.mp pos
      have := j.2
      rcases Nat.eq_zero_or_pos s with h | h
      · omega
      · have := slack.2 s h (by omega)
        omega
  have nz : ∀ y, A y z → ∃ i < ℓ, Q i = y := by
    intro y ya
    obtain ⟨i, hi, e⟩ := mem_image.mp (inside y ya)
    have hi := mem_range.mp hi
    refine ⟨i, ?_, e⟩
    by_contra h
    rw [show i = ℓ by omega, Q2] at e
    subst e
    exact o _ _ ya ya
  constructor
  · have h : ins A z ⊆ (range ℓ).image Q := by
      intro y hy
      obtain ⟨i, hi, e⟩ := nz y (mem_ins.mp hy)
      exact mem_image.mpr ⟨i, mem_range.mpr hi, e⟩
    simpa using (card_le_card h).trans card_image_le
  · intro y ya
    obtain ⟨i, hi, rfl⟩ := nz y ya
    have := rk hi
    omega

/-- Vertices of rank above `ℓ` receive arcs only from the `ℓ` ranks below. -/
theorem closed : ∀ n, ∀ z, f z = n → ℓ+1 ≤ n →
    (ins A z).card ≤ ℓ ∧ ∀ y, A y z → n ≤ f y + ℓ ∧ f y < n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z hz hn
    obtain ⟨x, a, hx⟩ := (ok z (by omega)).1 (by omega)
    have tip : d+ℓ-1 ≤ (outs A z).card := by
      by_cases h : ℓ+1 < f z
      · exact (ok z (by omega)).2.2 h
      · obtain ⟨q, qt, fee⟩ := (ok z (by omega)).2.1 (by omega)
        have h1 : (supply A f q z).card ≤ (outs A z).card :=
          card_le_card fun y hy => mem_outs.mpr (mem_filter.mp hy).2.1
        have := slack.1
        omega
    obtain ⟨h1, h2⟩ := gate o hℓ π slack deg no ok (n := n-1) (by omega) (x := x) (z := z) (by omega)
      (fun y h h' => (ih (f y) (by omega) y rfl h).1) a (.inr (by omega)) tip
    exact ⟨h1, fun y ya => by have := h2 y ya; omega⟩

theorem richTop {z : V} (h : ℓ+1 ≤ f z) : d+ℓ-1 ≤ (outs A z).card := by
  have h1 := (closed o hℓ π slack deg no ok _ z rfl h).1
  have h2 := deg z
  omega

variable (top : ∀ g, Fea A ℓ b d g → ∑ x, g x ≤ ∑ x, f x)
include top

omit hℓ in
theorem separate (hℓ : 1 ≤ ℓ) {a c : V} (e : A a c) (pos : 0 < f a) : f a ≠ f c := by
  intro same
  let R := fun x y => A x y ∧ f x + 1 = f y
  let P y := Relation.ReflTransGen R c y
  have reach (y) (hy : P y) : c = y ∨ f c < f y := by
    induction hy with
    | refl => exact .inl rfl
    | @tail y z _ edge ih =>
      have eq : f y + 1 = f z := edge.2
      right
      rcases ih with rfl | lt <;> omega
  have pa : ¬ P a := by
    intro h
    rcases reach a h with rfl | lt
    · exact o _ _ e e
    · omega
  let g y := if P y then f y + 1 else f y
  have rise (y) : f y ≤ g y := by dsimp only [g]; split <;> omega
  have zero (y) (hy : 0 < g y) : 0 < f y := by
    by_cases py : P y
    · rcases reach y py with rfl | lt <;> omega
    · rwa [show g y = f y from if_neg py] at hy
  have up : Fea A ℓ b d g := by
    intro y hy
    obtain ⟨prior, cert, wide⟩ := ok y (zero y hy)
    refine ⟨?_, ?_, ?_⟩
    · intro big
      by_cases py : P y
      · rcases Relation.ReflTransGen.cases_tail py with eq | ⟨x, px, arc⟩
        · subst y
          exact ⟨a, e, by simp only [g, if_neg pa, if_pos py, same]⟩
        · exact ⟨x, arc.1, by simp only [g, if_pos (show P x from px), if_pos py, arc.2]⟩
      · have gy : g y = f y := if_neg py
        obtain ⟨x, xy, eq⟩ := prior (by omega)
        have px : ¬ P x := fun h => py (Relation.ReflTransGen.tail h ⟨xy, eq⟩)
        exact ⟨x, xy, by rw [gy, show g x = f x from if_neg px, eq]⟩
    · intro le
      obtain ⟨q, qt, paid⟩ := cert ((rise y).trans le)
      refine ⟨q, qt.trans_le (rise y), ?_⟩
      have sub : supply A f q y ⊆ supply A g q y := by
        intro z hz
        obtain ⟨zv, edge, rest⟩ := mem_filter.mp hz
        refine mem_filter.mpr ⟨zv, edge, ?_⟩
        rcases rest with hz | hz
        · exact .inl (Nat.eq_zero_of_not_pos fun h => (zero z h).ne' hz)
        · exact .inr (hz.trans_le (rise z))
      have := card_le_card sub
      omega
    · intro lt
      by_cases h : ℓ+1 ≤ f y
      · exact richTop o hℓ π slack deg no ok h
      · have : g y ≤ f y + 1 := by dsimp only [g]; split <;> omega
        omega
  have greater : ∑ y, f y < ∑ y, g y :=
    sum_lt_sum (fun y _ => rise y) ⟨c, mem_univ _, by simp [g, show P c from Relation.ReflTransGen.refl]⟩
  exact greater.not_ge (top g up)

omit hℓ slack deg no in
/-- A vertex of rank zero that cannot be raised. -/
theorem zeroCut {x : V} (zero : f x = 0) : ∃ q, (∀ y, A y x → f y ≤ q) ∧
    ((q ≤ ℓ ∧ (supply A f q x).card + q + 1 < ℓ+b+d+2 + q/2) ∨
      (ℓ+1 ≤ q ∧ (outs A x).card < d+ℓ-1)) := by
  let S := insert x (univ.filter fun y => A y x)
  obtain ⟨a, ha, mx⟩ := S.exists_max_image f ⟨x, mem_insert_self _ _⟩
  have upper (y) (h : A y x) : f y ≤ f a := mx y (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h⟩))
  refine ⟨f a, upper, ?_⟩
  by_contra! enough
  let g y := if y = x then f a + 1 else f y
  have gx : g x = f a + 1 := if_pos rfl
  have stay (y) (h : y ≠ x) : g y = f y := if_neg h
  have rise (y) : f y ≤ g y := by
    by_cases h : y = x
    · subst y; omega
    · rw [stay y h]
  have up : Fea A ℓ b d g := by
    intro y hy
    by_cases eq : y = x
    · subst y
      refine ⟨?_, ?_, ?_⟩
      · intro big
        have ne : a ≠ x := by intro h; rw [h] at gx; omega
        exact ⟨a, (mem_filter.mp ((mem_insert.mp ha).resolve_left ne)).2, by rw [stay a ne, gx]⟩
      · intro le
        refine ⟨f a, by omega, ?_⟩
        have sub : supply A f (f a) x ⊆ supply A g (f a) x := by
          intro z hz
          obtain ⟨zv, edge, rest⟩ := mem_filter.mp hz
          have ne : z ≠ x := by rintro rfl; exact o _ _ edge edge
          exact mem_filter.mpr ⟨zv, edge, by rw [stay z ne]; exact rest⟩
        have h1 := card_le_card sub
        have h2 := enough.1 (by omega)
        omega
      · intro lt
        exact enough.2 (by omega)
    · rw [stay y eq] at hy ⊢
      obtain ⟨pre, cert, wide⟩ := ok y hy
      refine ⟨?_, ?_, wide⟩
      · intro high
        obtain ⟨z, e, pz⟩ := pre high
        have ne : z ≠ x := by rintro rfl; omega
        exact ⟨z, e, by rw [stay z ne, pz]⟩
      · intro le
        obtain ⟨q, qt, paid⟩ := cert le
        refine ⟨q, qt, ?_⟩
        have sub : supply A f q y ⊆ supply A g q y := by
          intro z hz
          obtain ⟨zv, edge, rest⟩ := mem_filter.mp hz
          refine mem_filter.mpr ⟨zv, edge, ?_⟩
          by_cases ne : z = x
          · subst z; have := upper y edge; omega
          · rw [stay z ne]; exact rest
        have := card_le_card sub
        omega
  have greater : ∑ y, f y < ∑ y, g y := sum_lt_sum (fun y _ => rise y) ⟨x, mem_univ _, by omega⟩
  exact greater.not_ge (top g up)

/-- Without the tree, `2k-3` colours are enough. -/
theorem paint : Col A univ (2*(ℓ+b+d+2) - 3) := by
  set p := 2*(ℓ+b+d+2) - 3 with hp
  have cap := slack.1
  let G := fromRel A
  let Z := univ.filter fun x => f x = 0
  let lab : ℕ → ℕ := fun n => if n = 1 then 0 else 1 + n % (ℓ+1)
  have labt (n) : lab n < ℓ+2 := by
    dsimp only [lab]
    have := Nat.mod_lt n (show 0 < ℓ+1 by omega)
    split <;> omega
  let label (x : V) : Fin p := ⟨lab (f x), by have := labt (f x); omega⟩
  let forbid (x : V) := (univ.filter fun y => 0 < f y ∧ G.Adj x y).image label
  let L (x : V) := univ \ forbid x
  have total (x) : (L x).card + (forbid x).card = p := by
    simpa only [L, card_univ, Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ (forbid x))
  have count (U : Finset V) (sub : U ⊆ Z) (x) (hx : x ∈ U) : 2 * (U.filter (A x)).card < (L x).card := by
    have tot := total x
    obtain ⟨q, tp, ⟨ql, small⟩ | ⟨ql, small⟩⟩ := zeroCut o ok top (mem_filter.mp (sub hx)).2
    · let H := univ.filter fun y => A x y ∧ q < f y
      let D := univ.filter fun i : Fin p => ∃ n, 1 ≤ n ∧ n ≤ q ∧ i.val = lab n
      have dc : D.card ≤ q := by
        have h := card_le_card_of_injOn (s := D) (t := (Finset.Icc 1 q).image lab) Fin.val
          (fun i hi => by
            obtain ⟨-, n, h1, h2, e⟩ := mem_filter.mp (mem_coe.mp hi)
            exact mem_coe.mpr (mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨h1, h2⟩, e.symm⟩)) Fin.val_injective.injOn
        have h' := h.trans card_image_le
        rwa [Nat.card_Icc, Nat.add_sub_cancel] at h'
      have near : forbid x ⊆ D ∪ H.image label := by
        intro i hi
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hi
        obtain ⟨_, pos, adj⟩ := mem_filter.mp hy
        by_cases le : f y ≤ q
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, f y, pos, le, rfl⟩)
        · have edge := ((fromRel_adj _ _ _).mp adj).2.resolve_right fun e => le (tp y e)
          exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, edge, by omega⟩))
      have price := (card_le_card near).trans ((card_union_le _ _).trans (Nat.add_le_add dc card_image_le))
      have zero (z) (hz : z ∈ U.filter (A x)) : f z = 0 := (mem_filter.mp (sub (mem_filter.mp hz).1)).2
      have dis : Disjoint (U.filter (A x)) H := by
        refine disjoint_left.mpr fun z hz zh => ?_
        have := zero z hz
        have := (mem_filter.mp zh).2.2
        omega
      have inside : U.filter (A x) ∪ H ⊆ supply A f q x := by
        intro z hz
        rcases mem_union.mp hz with h | h
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2, .inl (zero z h)⟩
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1, .inr (mem_filter.mp h).2.2⟩
      have size := card_le_card inside
      rw [card_union_of_disjoint dis] at size
      omega
    · have h1 : (forbid x).card ≤ ℓ+2 := by
        have h := card_le_card_of_injOn (s := forbid x) (t := range (ℓ+2)) Fin.val
          (fun i hi => by
            obtain ⟨y, -, rfl⟩ := mem_image.mp (mem_coe.mp hi)
            exact mem_coe.mpr (mem_range.mpr (labt _))) Fin.val_injective.injOn
        rwa [card_range] at h
      have h2 : (U.filter (A x)).card ≤ (outs A x).card :=
        card_le_card fun z hz => mem_outs.mpr (mem_filter.mp hz).2
      omega
  have sparse (U : Finset V) (sub : U ⊆ Z) (ne : U.Nonempty) :
      ∃ x ∈ U, (U.filter (G.Adj x)).card < (L x).card := by
    by_contra! none
    have strict := sum_lt_sum_of_nonempty ne (fun x hx => (count U sub x hx).trans_le (none x hx))
    rw [← Finset.mul_sum] at strict
    exact strict.ne (sum_degrees A o U).symm
  obtain ⟨c, mem, diff⟩ := listColor G (show 0 < p by omega) L Z sparse
  have positive (x) (hx : x ∉ Z) : 0 < f x :=
    Nat.pos_of_ne_zero fun e => hx (mem_filter.mpr ⟨mem_univ _, e⟩)
  have cross (x y) (hx : x ∈ Z) (hy : y ∉ Z) (adj : G.Adj x y) : c x ≠ label y := by
    intro eq
    exact (mem_sdiff.mp (mem x hx)).2 (mem_image.mpr
      ⟨y, mem_filter.mpr ⟨mem_univ _, positive y hy, adj⟩, eq.symm⟩)
  have adj {x y} (a : A x y) : G.Adj x y :=
    (fromRel_adj _ _ _).mpr ⟨by rintro rfl; exact o _ _ a a, .inl a⟩
  -- the ranked part
  have ranked {x y} (a : A x y) (hx : 0 < f x) (hy : 0 < f y) : label x ≠ label y := by
    intro eq
    have ne := separate o π slack deg no ok top hℓ a hx
    have eq : lab (f x) = lab (f y) := congrArg Fin.val eq
    dsimp only [lab] at eq
    split_ifs at eq with h1 h2 h2
    · omega
    · omega
    · omega
    have eq : f x % (ℓ+1) = f y % (ℓ+1) := by omega
    by_cases high : ℓ+1 ≤ f y
    · have h := (closed o hℓ π slack deg no ok _ y rfl high).2 x a
      have h3 := Nat.sub_mod_eq_zero_of_mod_eq eq.symm
      rw [Nat.mod_eq_of_lt (by omega)] at h3
      omega
    · have far : f y + (ℓ+1) ≤ f x := by
        rw [Nat.mod_eq_of_lt (show f y < ℓ+1 by omega)] at eq
        have h3 := Nat.div_add_mod (f x) (ℓ+1)
        rcases Nat.eq_zero_or_pos (f x / (ℓ+1)) with h | h
        · rw [h] at h3; omega
        · have := Nat.mul_le_mul_left (ℓ+1) h
          omega
      obtain ⟨w, wy, hw⟩ := (ok y hy).1 (by omega)
      have tip : d+ℓ-1 ≤ (outs A y).card := by
        obtain ⟨q, qt, fee⟩ := (ok y hy).2.1 (by omega)
        have h1 : (supply A f q y).card ≤ (outs A y).card :=
          card_le_card fun z hz => mem_outs.mpr (mem_filter.mp hz).2.1
        omega
      have := (gate o hℓ π slack deg no ok (n := f x) (by omega) rfl
        (fun z h _ => (closed o hℓ π slack deg no ok _ z rfl h).1) a (.inl (by omega)) tip).2 w wy
      omega
  refine ⟨fun x => if x ∈ Z then (c x).val else (label x).val, ?_, ?_⟩
  · intro x _
    dsimp only
    split
    · exact (c x).2
    · exact (label x).2
  · intro x _ y _ a
    dsimp only
    split_ifs with hx hy hy
    · exact fun e => diff _ hx _ hy (adj a) (Fin.ext e)
    · exact fun e => cross _ _ hx hy (adj a) (Fin.ext e)
    · exact fun e => cross _ _ hy hx (adj a).symm (Fin.ext e.symm)
    · exact fun e => ranked a (positive x hx) (positive y hy) (Fin.ext e)
end free

omit [Fintype V] in
theorem tipRel (o : ∀ x y, A x y → ¬ A y x) (hℓ : 1 ≤ ℓ) (π : Fin b → Fin ℓ) (slack : Slack d π)
    (S : Finset V) (high : ¬ Col A S (2*(ℓ+b+d+2) - 3)) :
    Has A 1 d π (Fin.elim0 : Fin 0 → Fin ℓ) := by
  obtain ⟨B, -, -, bad, deg⟩ := crit o high
  let A' : B → B → Prop := fun x y => A x y
  have move (P : V → Prop) : (univ.filter (fun y : B => P y)).card = (B.filter P).card := by
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext y
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2, hz⟩
    · rintro ⟨yB, hy⟩
      exact ⟨⟨y, yB⟩, hy, rfl⟩
  by_contra no
  have no' : ¬ Has A' 1 d π (Fin.elim0 : Fin 0 → Fin ℓ) := by
    rintro ⟨f, fi, hf⟩
    exact no ⟨fun x => f x, Subtype.val_injective.comp fi, hf⟩
  obtain ⟨f, ok, top⟩ := peak A' ℓ b d
  obtain ⟨c, lt, pr⟩ := paint (A := A') (fun x y => o x y) hℓ π slack (fun x => by
    have h1 := move (A x)
    have h2 := move (fun y => A y x)
    have h3 := deg x x.2
    change _ ≤ (univ.filter (fun y : B => A x y)).card + (univ.filter (fun y : B => A y x)).card
    rw [h1, h2]
    exact h3) no' ok top
  refine bad ⟨fun x => if h : x ∈ B then c ⟨x, h⟩ else 0, ?_, ?_⟩
  · intro x hx
    simp only [hx, dif_pos]
    exact lt _ (mem_univ _)
  · intro x hx y hy a
    simp only [hx, hy, dif_pos]
    exact pr _ (mem_univ _) _ (mem_univ _) a

open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs

theorem tipTree (hℓ : 1 ≤ ℓ) (π : Fin b → Fin ℓ) (slack : Slack d π) (V : Type) [Fintype V] (G : Digraph V)
    (chi : ((2 * Fintype.card (Vert ℓ 1 b 0 d) - 2 : ℕ) : ℕ∞) ≤ (fromRel G.Adj).chromaticNumber) :
    ContainsSubdigraph G (tree 1 d π (Fin.elim0 : Fin 0 → Fin ℓ)) := by
  rw [size, show ℓ+1+1+b+0+d = ℓ+b+d+2 by omega] at chi
  let n := Fintype.equivFin V
  obtain ⟨A, hA⟩ : ∃ A : V → V → Prop, ∀ x y, A x y ↔ G.Adj x y ∧ x ≠ y ∧ (G.Adj y x → n x < n y) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have o : ∀ x y, A x y → ¬ A y x := by
    intro x y h h'
    obtain ⟨a, -, u⟩ := (hA _ _).mp h
    obtain ⟨a', -, u'⟩ := (hA _ _).mp h'
    exact lt_asymm (u a') (u' a)
  have high : ¬ Col A univ (2*(ℓ+b+d+2) - 3) := by
    rintro ⟨f, lt, pr⟩
    have one : ∀ x y, x ≠ y → G.Adj x y → f x ≠ f y := by
      intro x y ne a
      by_cases back : G.Adj y x
      · rcases lt_trichotomy (n x) (n y) with q | q | q
        · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun _ => q⟩)
        · exact (ne (n.injective q)).elim
        · exact (pr y (mem_univ _) x (mem_univ _) ((hA _ _).mpr ⟨back, ne.symm, fun _ => q⟩)).symm
      · exact pr x (mem_univ _) y (mem_univ _) ((hA _ _).mpr ⟨a, ne, fun h => (back h).elim⟩)
    have col : (fromRel G.Adj).Colorable (2*(ℓ+b+d+2) - 3) :=
      ⟨Coloring.mk (fun x => ⟨f x, lt x (mem_univ _)⟩) (by
        intro x y a e
        obtain ⟨ne, a⟩ := (fromRel_adj _ _ _).mp a
        have e := congrArg Fin.val e
        rcases a with a | a
        · exact one x y ne a e
        · exact one y x ne.symm a e.symm)⟩
    have le := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
    have : 2*(ℓ+b+d+2) - 2 ≤ 2*(ℓ+b+d+2) - 3 := by exact_mod_cast le
    omega
  obtain ⟨f, inj, hf⟩ := tipRel o hℓ π slack univ high
  exact ⟨f, inj, fun x y h => ((hA _ _).mp (hf x y h)).1⟩

/-- Burr's bound, official definitions, for every copy `T` of the tree on `Fin k`. -/
theorem tipFin (hℓ : 1 ≤ ℓ) (π : Fin b → Fin ℓ) (slack : Slack d π)
    (k : ℕ) (T : Digraph (Fin k)) (φ : Vert ℓ 1 b 0 d ≃ Fin k)
    (iso : ∀ x y, (tree 1 d π (Fin.elim0 : Fin 0 → Fin ℓ)).Adj x y ↔ T.Adj (φ x) (φ y)) :
    k = ℓ+b+d+2 ∧ IsOrientedTree T ∧ ∀ (V : Type) [Fintype V] (G : Digraph V),
      ((2 * k - 2 : ℕ) : ℕ∞) ≤ (fromRel G.Adj).chromaticNumber → ContainsSubdigraph G T := by
  have hk : Fintype.card (Vert ℓ 1 b 0 d) = k := by simpa using Fintype.card_congr φ
  refine ⟨by rw [← hk, size]; omega, ⟨?_, ?_⟩, ?_⟩
  · intro x y h h'
    rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, ← iso] at h h'
    exact asym π _ _ _ h h'
  · have e : fromRel (tree 1 d π (Fin.elim0 : Fin 0 → Fin ℓ)).Adj ≃g fromRel T.Adj :=
      { toEquiv := φ
        map_rel_iff' := by
          intro x y
          simp only [fromRel_adj, iso, ne_eq, EmbeddingLike.apply_eq_iff_eq] }
    exact e.isTree_iff.mp (isOrientedTree π _).2
  · intro V _ G chi
    rw [← hk] at chi
    obtain ⟨f, inj, hf⟩ := tipTree hℓ π slack V G chi
    refine ⟨f ∘ φ.symm, inj.comp φ.symm.injective, ?_⟩
    intro x y h
    apply hf
    rw [iso]
    simpa using h
end CLBurrTip
end

/- Start of the extension by Rafael Jerônimo de Lima e Silva and Codex. -/

section
/-!
## Increasing paths after the marked vertex

Rafael Jerônimo de Lima e Silva with Codex. We use Claude's uncapped
ranks from R28. A backward arc forces a path of unit increments.
Consequently the high vertices that have no increasing continuation of
length r need only r colours. The separate span condition in positivePaint
is an explicit hypothesis, not a general embedding result.
-/
namespace BurrHeight
open Finset SimpleGraph CLBurrTip CLBurrPath BurrFamilyTools.CLBurrThree
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {f : V → ℕ}
  {ℓ b d r : ℕ}

def Step (A : V → V → Prop) (f : V → ℕ) (x y : V) : Prop :=
  A x y ∧ f x + 1 = f y

/-- Raising the whole forward closure by an arbitrary positive amount. -/
theorem forcedPath (ok : Fea A ℓ b d f)
    (top : ∀ g, Fea A ℓ b d g → ∑ x, g x ≤ ∑ x, f x)
    {a c : V} (e : A a c) (lo : ℓ+1 < f c) (back : f c ≤ f a) :
    Relation.ReflTransGen (Step A f) c a := by
  by_contra na
  let P y := Relation.ReflTransGen (Step A f) c y
  have pc : P c := .refl
  have reach (y) (hy : P y) : f c ≤ f y := by
    induction hy with
    | refl => exact le_rfl
    | tail _ edge ih => have := edge.2; omega
  let g y := if P y then f y + (f a + 1 - f c) else f y
  have rise (y) : f y ≤ g y := by dsimp only [g]; split <;> omega
  have nz (y) (hy : 0 < g y) : 0 < f y := by
    by_cases py : P y
    · exact (Nat.zero_lt_of_lt lo).trans_le (reach y py)
    · rwa [show g y = f y from if_neg py] at hy
  have up : Fea A ℓ b d g := by
    intro y hy
    obtain ⟨prior, cert, wide⟩ := ok y (nz y hy)
    refine ⟨?_, ?_, ?_⟩
    · intro big
      by_cases py : P y
      · rcases Relation.ReflTransGen.cases_tail py with eq | ⟨x, px, arc⟩
        · subst y
          exact ⟨a, e, by simp only [g, if_neg (show ¬ P a from na), if_pos pc]; omega⟩
        · exact ⟨x, arc.1, by
            simp only [g, if_pos (show P x from px), if_pos py]; have := arc.2; omega⟩
      · have gy : g y = f y := if_neg py
        obtain ⟨x, xy, eq⟩ := prior (by omega)
        have px : ¬ P x := fun h => py (Relation.ReflTransGen.tail h ⟨xy, eq⟩)
        exact ⟨x, xy, by rw [gy, show g x = f x from if_neg px, eq]⟩
    · intro le
      obtain ⟨q, qt, paid⟩ := cert ((rise y).trans le)
      refine ⟨q, qt.trans_le (rise y), ?_⟩
      have sub : supply A f q y ⊆ supply A g q y := by
        intro z hz
        obtain ⟨zv, edge, rest⟩ := mem_filter.mp hz
        refine mem_filter.mpr ⟨zv, edge, ?_⟩
        rcases rest with hz | hz
        · exact .inl (Nat.eq_zero_of_not_pos fun h => (nz z h).ne' hz)
        · exact .inr (hz.trans_le (rise z))
      have := card_le_card sub
      omega
    · intro lt
      by_cases py : P y
      · exact wide (lo.trans_le (reach y py))
      · exact wide (by rwa [show g y = f y from if_neg py] at lt)
  have greater : ∑ y, f y < ∑ y, g y :=
    sum_lt_sum (fun y _ => rise y) ⟨c, mem_univ _, by simp only [g, if_pos pc]; omega⟩
  exact greater.not_ge (top g up)

def Climb (A : V → V → Prop) (f : V → ℕ) : ℕ → V → Prop
  | 0, _ => True
  | j+1, x => ∃ y, A x y ∧ f x < f y ∧ Climb A f j y

omit [Fintype V] in
theorem shorten {x : V} {m n : ℕ} (h : Climb A f n x) (le : m ≤ n) : Climb A f m x := by
  induction m generalizing x n with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨y,a,l,c⟩ := h
      exact ⟨y,a,l,ih c (by omega)⟩

omit [Fintype V] in
theorem prepend {x y : V} (path : Relation.ReflTransGen (Step A f) x y) :
    ∀ n, Climb A f n y → Climb A f (n + (f y - f x)) x := by
  induction path with
  | refl => simp
  | @tail a b _ e ih =>
    intro n h
    have H := ih (n+1) ⟨b,e.1,by have := e.2; omega,h⟩
    exact shorten H (by have := e.2; omega)

/-- No condition on the input degrees or on the existence of the target tree. -/
theorem shortPaint (o : ∀ x y, A x y → ¬ A y x) (ok : Fea A ℓ b d f)
    (top : ∀ g, Fea A ℓ b d g → ∑ x, g x ≤ ∑ x, f x) (r : ℕ) :
    Col A (univ.filter (fun x => ℓ+1 < f x ∧ ¬ Climb A f r x)) r := by
  let h (x : V) := (range r).filter (fun n => Climb A f n x)
  let c (x : V) := (h x).sup id
  let S := univ.filter (fun x => ℓ+1 < f x ∧ ¬ Climb A f r x)
  have exactH (x) (hx : x ∈ S) : c x < r ∧ Climb A f (c x) x := by
    have pos : 0 < r := Nat.pos_of_ne_zero (by
      intro eq; subst r; exact (mem_filter.mp hx).2.2 (by trivial))
    have ne : (h x).Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr pos,by trivial⟩⟩
    obtain ⟨n,hn,eq⟩ := Finset.exists_mem_eq_sup (h x) ne id
    have := mem_filter.mp hn
    dsimp only [c]
    rw [eq]
    exact ⟨mem_range.mp this.1,this.2⟩
  have grow (x) (hx : x ∈ S) (n) (hn : Climb A f n x) : n ≤ c x := by
    have lt : n < r := lt_of_not_ge fun ge => (mem_filter.mp hx).2.2 (shorten hn ge)
    exact le_sup (f := id) (show n ∈ h x from mem_filter.mpr ⟨mem_range.mpr lt,hn⟩)
  refine ⟨c,fun x hx => (exactH x hx).1,?_⟩
  intro x hx y hy a eq
  by_cases lt : f x < f y
  · have := grow x hx (c y+1) ⟨y,a,lt,(exactH y hy).2⟩
    omega
  · have p := forcedPath ok top a (mem_filter.mp hy).2.1 (le_of_not_gt lt)
    have strict : f y < f x := by
      have : y = x ∨ f y < f x := by
        clear eq hx hy a lt
        induction p with
        | refl => exact .inl rfl
        | tail _ e ih => right; have := e.2; rcases ih with rfl|h <;> omega
      exact this.resolve_left (by rintro rfl; exact o _ _ a a)
    have := grow y hy _ (prepend p _ (exactH x hx).2)
    omega

/-- The colours of low ranks are preserved, so the first case of zeroCut
still forbids at most q colours from ranks one through q. -/
theorem positivePaint (o : ∀ x y, A x y → ¬ A y x) (ok : Fea A ℓ b d f)
    (top : ∀ g, Fea A ℓ b d g → ∑ x, g x ≤ ∑ x, f x)
    (low : ∀ x y, A x y → 0 < f x → f x ≤ ℓ+1 → f x ≠ f y)
    (span : ∀ x y, A x y → ℓ+1 < f x → ℓ+1 < f y → Climb A f r x → Climb A f r y →
      f x ≠ f y ∧ f x ≤ f y + r ∧ f y ≤ f x + (ℓ+1)) :
    ∃ c : V → ℕ, (∀ x, 0 < f x → c x < ℓ+1 + (max (ℓ+1) r + 1) + r) ∧
      (∀ x, 0 < f x → f x ≤ ℓ+1 → c x = f x - 1) ∧
      ∀ x y, A x y → 0 < f x → 0 < f y → c x ≠ c y := by
  let m := max (ℓ+1) r + 1
  have mt : ℓ+1 < m := Nat.lt_succ_of_le (le_max_left _ _)
  have mr : r < m := Nat.lt_succ_of_le (le_max_right _ _)
  obtain ⟨a,al,ap⟩ := shortPaint o ok top r
  let c (x : V) := if f x ≤ ℓ+1 then f x - 1 else if Climb A f r x then
    ℓ+1 + f x % m else ℓ+1 + m + a x
  have mc (x) : f x % m < m := Nat.mod_lt _ (by omega)
  refine ⟨c,?_,fun x _ hx => if_pos hx,?_⟩
  · intro x pos
    change c x < ℓ+1 + m + r
    have := mc x
    dsimp only [c]
    split_ifs with h u
    · omega
    · omega
    · have := al x (mem_filter.mpr ⟨mem_univ _,by omega,u⟩)
      omega
  · intro x y e xp yp equ
    have mx := mc x
    have my := mc y
    dsimp only [c] at equ
    by_cases lx : f x ≤ ℓ+1
    · rw [if_pos lx] at equ
      by_cases ly : f y ≤ ℓ+1
      · rw [if_pos ly] at equ
        exact low x y e xp lx (by omega)
      · rw [if_neg ly] at equ; split at equ <;> omega
    · rw [if_neg lx] at equ
      by_cases ly : f y ≤ ℓ+1
      · rw [if_pos ly] at equ; split at equ <;> omega
      rw [if_neg ly] at equ
      split_ifs at equ with u v v
      · obtain ⟨ne,le,ge⟩ := span x y e (by omega) (by omega) u v
        have eq : f x % m = f y % m := by omega
        have h1 := Nat.sub_mod_eq_zero_of_mod_eq eq
        have h2 := Nat.sub_mod_eq_zero_of_mod_eq eq.symm
        rw [Nat.mod_eq_of_lt (by omega)] at h1 h2
        omega
      · omega
      · omega
      · exact ap x (mem_filter.mpr ⟨mem_univ _,by omega,u⟩) y
          (mem_filter.mpr ⟨mem_univ _,by omega,v⟩) e (by omega)

/-- Same positive rank is impossible if the last certified level meets
the relaxed degree requirement. Adapted from CLBurrTip.separate. -/
theorem splitLevels (o : ∀ x y, A x y → ¬ A y x) (ok : Fea A ℓ b d f)
    (top : ∀ g, Fea A ℓ b d g → ∑ x, g x ≤ ∑ x, f x)
    (budget : ℓ ≤ 2*b+4) {a c : V} (e : A a c) (pos : 0 < f a) : f a ≠ f c := by
  intro same
  let R := fun x y => A x y ∧ f x + 1 = f y
  let P y := Relation.ReflTransGen R c y
  have reach (y) (hy : P y) : c = y ∨ f c < f y := by
    induction hy with
    | refl => exact .inl rfl
    | @tail y z _ edge ih =>
      have eq : f y + 1 = f z := edge.2
      right
      rcases ih with rfl | lt <;> omega
  have pa : ¬ P a := by
    intro h
    rcases reach a h with rfl | lt
    · exact o _ _ e e
    · omega
  let g y := if P y then f y + 1 else f y
  have rise (y) : f y ≤ g y := by dsimp only [g]; split <;> omega
  have zero (y) (hy : 0 < g y) : 0 < f y := by
    by_cases py : P y
    · rcases reach y py with rfl | lt <;> omega
    · rwa [show g y = f y from if_neg py] at hy
  have up : Fea A ℓ b d g := by
    intro y hy
    obtain ⟨prior, cert, wide⟩ := ok y (zero y hy)
    refine ⟨?_, ?_, ?_⟩
    · intro big
      by_cases py : P y
      · rcases Relation.ReflTransGen.cases_tail py with eq | ⟨x, px, arc⟩
        · subst y
          exact ⟨a, e, by simp only [g, if_neg pa, if_pos py, same]⟩
        · exact ⟨x, arc.1, by simp only [g, if_pos (show P x from px), if_pos py, arc.2]⟩
      · have gy : g y = f y := if_neg py
        obtain ⟨x, xy, eq⟩ := prior (by omega)
        have px : ¬ P x := fun h => py (Relation.ReflTransGen.tail h ⟨xy, eq⟩)
        exact ⟨x, xy, by rw [gy, show g x = f x from if_neg px, eq]⟩
    · intro le
      obtain ⟨q, qt, paid⟩ := cert ((rise y).trans le)
      refine ⟨q, qt.trans_le (rise y), ?_⟩
      have sub : supply A f q y ⊆ supply A g q y := by
        intro z hz
        obtain ⟨zv, edge, rest⟩ := mem_filter.mp hz
        refine mem_filter.mpr ⟨zv, edge, ?_⟩
        rcases rest with hz | hz
        · exact .inl (Nat.eq_zero_of_not_pos fun h => (zero z h).ne' hz)
        · exact .inr (hz.trans_le (rise z))
      have := card_le_card sub
      omega
    · intro lt
      by_cases h : ℓ+1 ≤ f y
      · by_cases h' : ℓ+1 < f y
        · exact wide h'
        obtain ⟨q,hq,fee⟩ := cert (by omega)
        have : (supply A f q y).card ≤ (outs A y).card :=
          card_le_card fun _ z => mem_outs.mpr (mem_filter.mp z).2.1
        omega
      · have : g y ≤ f y + 1 := by dsimp only [g]; split <;> omega
        omega
  have greater : ∑ y, f y < ∑ y, g y :=
    sum_lt_sum (fun y _ => rise y) ⟨c, mem_univ _, by simp [g, show P c from Relation.ReflTransGen.refl]⟩
  exact greater.not_ge (top g up)

/-- Conditional colouring for an interior mark. Only arcs between high
vertices admitting increasing continuations need a span bound.
This extends Claude's zero-rank list argument in CLBurrTip.paint. -/
theorem spanPaint (o : ∀ x y, A x y → ¬ A y x) (ok : Fea A ℓ b d f)
    (top : ∀ g, Fea A ℓ b d g → ∑ x, g x ≤ ∑ x, f x)
    (nontrivial : 2 ≤ ℓ + d)
    (budget : ℓ+1 + (max (ℓ+1) r + 1) + r ≤ 2*b+4)
    (span : ∀ x y, A x y → ℓ+1 < f x → ℓ+1 < f y → Climb A f r x → Climb A f r y →
      f x ≤ f y + r ∧ f y ≤ f x + (ℓ+1)) :
    Col A univ (2*(ℓ+b+d+2) - 3) := by
  set p := 2*(ℓ+b+d+2) - 3 with hp
  set P := ℓ+1 + (max (ℓ+1) r + 1) + r with hP
  have sep := @splitLevels V _ A f ℓ b d o ok top (by omega)
  obtain ⟨lab,lt,cheap,adjacent⟩ := positivePaint (r := r) o ok top
    (fun _ _ e pos _ => sep e pos)
    (fun _ _ e h h' l l' => ⟨sep e (by omega),span _ _ e h h' l l'⟩)
  let G := fromRel A
  let Z := univ.filter fun x => f x = 0
  have labt (x : V) : (if 0 < f x then lab x else 0) < P := by
    split
    · exact lt x (by assumption)
    · omega
  have pm : P ≤ p := by omega
  let label (x : V) : Fin p := ⟨if 0 < f x then lab x else 0,(labt x).trans_le pm⟩
  have ranked {x y} (a : A x y) (hx : 0 < f x) (hy : 0 < f y) : label x ≠ label y := by
    intro eq
    have h := congrArg Fin.val eq
    exact adjacent x y a hx hy (by simpa only [label, if_pos hx, if_pos hy] using h)
  let forbid (x : V) := (univ.filter fun y => 0 < f y ∧ G.Adj x y).image label
  let L (x : V) := univ \ forbid x
  have total (x) : (L x).card + (forbid x).card = p := by
    simpa only [L, card_univ, Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ (forbid x))
  have count (U : Finset V) (sub : U ⊆ Z) (x) (hx : x ∈ U) : 2 * (U.filter (A x)).card < (L x).card := by
    have tot := total x
    obtain ⟨q, tp, ⟨ql, small⟩ | ⟨ql, small⟩⟩ := CLBurrTip.zeroCut o ok top (mem_filter.mp (sub hx)).2
    · let H := univ.filter fun y => A x y ∧ q < f y
      let D := univ.filter fun i : Fin p => i.val < q
      have dc : D.card ≤ q := by
        have h := card_le_card_of_injOn (s := D) (t := range q) Fin.val
          (fun _ hi => mem_range.mpr (mem_filter.mp hi).2) Fin.val_injective.injOn
        rwa [card_range] at h
      have near : forbid x ⊆ D ∪ H.image label := by
        intro i hi
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hi
        obtain ⟨_, pos, adj⟩ := mem_filter.mp hy
        by_cases le : f y ≤ q
        · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
          change (if 0 < f y then lab y else 0) < q
          rw [if_pos pos, cheap y pos (by omega)]
          omega
        · have edge := ((fromRel_adj _ _ _).mp adj).2.resolve_right fun e => le (tp y e)
          exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, edge, by omega⟩))
      have price := (card_le_card near).trans ((card_union_le _ _).trans (Nat.add_le_add dc card_image_le))
      have zero (z) (hz : z ∈ U.filter (A x)) : f z = 0 := (mem_filter.mp (sub (mem_filter.mp hz).1)).2
      have dis : Disjoint (U.filter (A x)) H := by
        refine disjoint_left.mpr fun z hz zh => ?_
        have := zero z hz
        have := (mem_filter.mp zh).2.2
        omega
      have inside : U.filter (A x) ∪ H ⊆ supply A f q x := by
        intro z hz
        rcases mem_union.mp hz with h | h
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2, .inl (zero z h)⟩
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1, .inr (mem_filter.mp h).2.2⟩
      have size := card_le_card inside
      rw [card_union_of_disjoint dis] at size
      omega
    · have h1 : (forbid x).card ≤ P := by
        have h := card_le_card_of_injOn (s := forbid x) (t := range (P)) Fin.val
          (fun i hi => by
            obtain ⟨y, -, rfl⟩ := mem_image.mp (mem_coe.mp hi)
            exact mem_coe.mpr (mem_range.mpr (labt _))) Fin.val_injective.injOn
        rwa [card_range] at h
      have h2 : (U.filter (A x)).card ≤ (outs A x).card :=
        card_le_card fun z hz => mem_outs.mpr (mem_filter.mp hz).2
      omega
  have sparse (U : Finset V) (sub : U ⊆ Z) (ne : U.Nonempty) :
      ∃ x ∈ U, (U.filter (G.Adj x)).card < (L x).card := by
    by_contra! none
    have strict := sum_lt_sum_of_nonempty ne (fun x hx => (count U sub x hx).trans_le (none x hx))
    rw [← Finset.mul_sum] at strict
    exact strict.ne (sum_degrees A o U).symm
  obtain ⟨c, mem, diff⟩ := listColor G (show 0 < p by omega) L Z sparse
  have positive (x) (hx : x ∉ Z) : 0 < f x :=
    Nat.pos_of_ne_zero fun e => hx (mem_filter.mpr ⟨mem_univ _, e⟩)
  have cross (x y) (hx : x ∈ Z) (hy : y ∉ Z) (adj : G.Adj x y) : c x ≠ label y := by
    intro eq
    exact (mem_sdiff.mp (mem x hx)).2 (mem_image.mpr
      ⟨y, mem_filter.mpr ⟨mem_univ _, positive y hy, adj⟩, eq.symm⟩)
  have adj {x y} (a : A x y) : G.Adj x y :=
    (fromRel_adj _ _ _).mpr ⟨by rintro rfl; exact o _ _ a a, .inl a⟩
  refine ⟨fun x => if x ∈ Z then (c x).val else (label x).val, ?_, ?_⟩
  · intro x _
    dsimp only
    split
    · exact (c x).2
    · exact (label x).2
  · intro x _ y _ a
    dsimp only
    split_ifs with hx hy hy
    · exact fun e => diff _ hx _ hy (adj a) (Fin.ext e)
    · exact fun e => cross _ _ hx hy (adj a) (Fin.ext e)
    · exact fun e => cross _ _ hy hx (adj a).symm (Fin.ext e.symm)
    · exact fun e => ranked a (positive x hx) (positive y hy) (Fin.ext e)
end BurrHeight
end

section
/-!
A graded version of B490–B491, by Rafael Jerônimo de Lima e Silva
with Codex. Claude's R28 half-rank saving applies at every level in
the bounded variant. The list proof and the path extraction follow
CLBurrPath, using the same listColor and sum_degrees credit as there.
-/
namespace BurrHalfPath
open Finset SimpleGraph CLBurrPath
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k c : ℕ}

def StrongRanks (A : V → V → Prop) (k : ℕ) (f : V → ℕ) :=
  ∀ x, 0 < f x →
    (1 < f x → ∃ y, A y x ∧ f y + 1 = f x) ∧
    ∃ q < f x, k + q/2 ≤ (supply A f q x).card + q + 1

def Maximum (A : V → V → Prop) (k : ℕ) (f : V → ℕ) :=
  StrongRanks A k f ∧ ∀ g : V → ℕ, (∀ x, g x ≤ k) → StrongRanks A k g →
    (∑ x, g x) ≤ ∑ x, f x

lemma chooseMaximum (A : V → V → Prop) (k : ℕ) :
    ∃ f, Maximum A k f := by
  let S := univ.filter fun g : V → Fin (k+1) => StrongRanks A k (fun x => (g x).val)
  have start : (fun _ => (0 : Fin (k+1))) ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp [StrongRanks]
  obtain ⟨g,hg,top⟩ := S.exists_max_image (fun u => ∑ x, (u x).val) ⟨_,start⟩
  refine ⟨fun x => (g x).val,(mem_filter.mp hg).2,?_⟩
  intro f bound ok
  exact top (fun x => ⟨f x,Nat.lt_succ_of_le (bound x)⟩)
    (mem_filter.mpr ⟨mem_univ _,ok⟩)

variable {f : V → ℕ}

/- Raise a vertex and all its tight successors. No positive certificate
   is lost, since no new vertex leaves rank zero. -/
lemma separateRanks (ori : ∀ x y, A x y → ¬ A y x)
    (peak : Maximum A k f) (low : ∀ x, f x < k) {a b : V}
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
  have up : StrongRanks A k g := by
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
    (peak : Maximum A k f) (low : ∀ x, f x < k) (x : V) (zero : f x=0) :
    ∃ q, (∀ y, A y x → f y ≤ q) ∧ (supply A f q x).card + q + 1 < k + q/2 := by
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
  have up : StrongRanks A k g := by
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
    (peak : Maximum A k f) : ∃ x, k ≤ f x := by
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

theorem gradedPath (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) (ck : c ≤ k) :
    ∃ p : ℕ → V, Set.InjOn p (range c : Set ℕ) ∧
      (∀ i, i+1 < c → A (p i) (p (i+1))) ∧
      ∀ i, i < c →
        k ≤ (univ.filter (A (p i))).card + 1 + (i+1)/2 ∧
        ∃ q ≤ i, k + q/2 ≤ (univ.filter (A (p i))).card + q + 1 ∧
          k + q/2 ≤ (univ.filter fun z => z ∉ (range c).image p ∧ A (p i) z).card + c := by
  obtain ⟨f,peak⟩ := chooseMaximum A k
  obtain ⟨x,large⟩ := reachesTop ori hk chi peak
  have weak : Feasible A k f := by
    intro z hz
    obtain ⟨u,q,h,a⟩ := peak.1 z hz
    exact ⟨u,q,h,by omega⟩
  obtain ⟨p,_,rank,step⟩ := traceRanks weak (f x-1) x (by omega)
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
  have deg : (supply A f q (p i)).card ≤ (univ.filter (A (p i))).card :=
    card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  refine ⟨by omega,q,by omega,by omega,?_⟩
  change k + q/2 ≤ W.card + c
  omega


end BurrHalfPath
end
