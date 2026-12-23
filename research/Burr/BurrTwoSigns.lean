import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith

/-!
# Reattaching leaves of both orientations

Rafael Jerônimo de Lima e Silva (@rafajero), Claude and Codex.
The two-order argument is due to Claude. Codex formalized it using the
coloring lemmas from @rafajero's ChainStar.lean, commit 9eaed9354bf475c08aa9dd76b1d9decdb2dbe813.
The relevant lemmas are included below in a separate namespace for standalone use.

Let k = q + a + b. Suppose a q-vertex core can be placed in any subset of the
host of chromatic number at least g, with q,g at least 2. At chromatic number
at least 2k + 2q + 2g - 7 we can also attach a outgoing and b incoming leaves
to arbitrary prescribed core vertices. We may choose the core placement.
The host is an asymmetric relation on a finite support. This is a partial
bound for oriented trees. The core predicate records the required arcs.
-/
namespace TwoSigns.Host
open Finset
open scoped Classical
variable {V : Type} {A R : V → V → Prop} {S U C W B H : Finset V}
 {x y z w : V} {n b d r : ℕ}

def Paint (A : V → V → Prop) (B : Finset V) (p : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ B, f x < p) ∧ ∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y

theorem splitColors {a b : ℕ} (h : Paint A C a) (j : Paint A (S \ C) b) :
    Paint A S (a+b) := by
  obtain ⟨f,u,p⟩ := h
  obtain ⟨g,v,q⟩ := j
  refine ⟨fun x => if x ∈ C then f x else a+g x,?_,?_⟩
  · intro x hx
    dsimp only
    split
    next h => exact (u x h).trans_le (Nat.le_add_right _ _)
    next h => exact Nat.add_lt_add_left (v x (mem_sdiff.mpr ⟨hx,h⟩)) _
  intro x hx y hy e
  dsimp only
  split_ifs with i l l
  · exact p _ i _ l e
  · have := u _ i
    omega
  · have := u _ l
    omega
  · exact fun z => q _ (mem_sdiff.mpr ⟨hx,i⟩) _ (mem_sdiff.mpr ⟨hy,l⟩) e
      (Nat.add_left_cancel z)

theorem addColor {v : V} {f : V → ℕ} {a t : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x)
    (small : ∀ x ∈ C, f x < t)
    (good : ∀ x ∈ C, ∀ y ∈ C, A x y → f x ≠ f y)
    (ha : a < t)
    (miss : ∀ y ∈ C, A v y ∨ A y v → f y ≠ a) :
    Paint A (insert v C) t := by
  refine ⟨fun x => if x = v then a else f x,?_,?_⟩
  · intro x hx
    dsimp only
    split
    · exact ha
    next ne => exact small _ ((mem_insert.mp hx).resolve_left ne)
  intro x hx y hy e
  dsimp only
  split_ifs with i j j
  · subst x y
    exact (ori _ _ e e).elim
  · subst x
    exact (miss _ ((mem_insert.mp hy).resolve_left j) (.inl e)).symm
  · subst y
    exact miss _ ((mem_insert.mp hx).resolve_left i) (.inr e)
  exact good _ ((mem_insert.mp hx).resolve_left i) _ ((mem_insert.mp hy).resolve_left j) e

theorem palette {v : V} {P : V → Prop} [DecidablePred P] {n : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x) (col : Paint A C n)
    (blocked : ¬ Paint A (insert v C) n)
    (cover : ∀ y ∈ C, A v y ∨ A y v → P y) :
    n ≤ (C.filter P).card := by
  obtain ⟨f,b,d⟩ := col
  have h : range n ⊆ (C.filter P).image f := by
    intro a ha
    by_contra h
    exact blocked (addColor ori b d (mem_range.mp ha) fun y hy e eq =>
      h (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,cover y hy e⟩,eq⟩))
  simpa only [card_range] using (card_le_card h).trans card_image_le

def Asym (A : V → V → Prop) := ∀ x y, A x y → ¬ A y x

theorem Paint.mono {a b : ℕ} (h : Paint A S a) (sub : C ⊆ S) (le : a ≤ b) :
    Paint A C b := by
  obtain ⟨f,d,c⟩ := h
  exact ⟨f,fun x hx => (d x (sub hx)).trans_le le,fun x hx y hy => c x (sub hx) y (sub hy)⟩

theorem Paint.rev {a : ℕ} (h : Paint A S a) : Paint (flip A) S a := by
  obtain ⟨f,d,c⟩ := h
  exact ⟨f,d,fun x hx y hy e => (c y hy x hx e).symm⟩

theorem clear {n : ℕ} : Paint A ∅ n := by
  exact ⟨fun _ => 0, by simp, by simp⟩

noncomputable def arcs (A : V → V → Prop) (H Y : Finset V) :=
  ∑ a ∈ H, (Y.filter (A a)).card

theorem reverseCount (A : V → V → Prop) (H Y : Finset V) : arcs A H Y = arcs (flip A) Y H := by
  simp only [arcs,card_filter,flip]
  exact sum_comm

noncomputable def bothDeg (A : V → V → Prop) (U : Finset V) (x : V) :=
  (U.filter (A x)).card + (U.filter (flip A x)).card

theorem bothMass (A : V → V → Prop) (U : Finset V) :
    (∑ x ∈ U, bothDeg A U x) = 2 * arcs A U U := by
  unfold bothDeg
  rw [sum_add_distrib,two_mul]
  exact congrArg (_ + ·) (reverseCount A U U).symm

theorem colorCore (o : Asym A) (no : ¬Paint A W n) :
    ∃ U ⊆ W, ¬Paint A U n ∧ ∀ x ∈ U, n ≤ bothDeg A U x := by
  obtain ⟨U,u,mini⟩ := exists_min_image (W.powerset.filter fun Z => ¬Paint A Z n)
    Finset.card ⟨W,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,no⟩⟩
  obtain ⟨s,q⟩ := mem_filter.mp u
  have sub := mem_powerset.mp s
  have small (x) (m : x ∈ U) : Paint A (U.erase x) n := by
    by_contra bad
    have := mini _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),bad⟩)
    exact (not_lt.mpr this) (card_lt_card (erase_ssubset m))
  refine ⟨U,sub,q,?_⟩
  intro x m
  have t : ¬Paint A (insert x (U.erase x)) n := by rwa [insert_erase m]
  have v := palette (P := fun y => A x y ∨ A y x) o (small x m) t (fun _ _ => id)
  apply v.trans
  apply le_trans _ (card_union_le (U.filter (A x)) (U.filter (flip A x)))
  apply card_le_card
  intro y hy
  obtain ⟨a,e|e⟩ := mem_filter.mp hy
  · exact mem_union_left _ (mem_filter.mpr ⟨(mem_erase.mp a).2,e⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨(mem_erase.mp a).2,e⟩)

end TwoSigns.Host

namespace TwoSigns
open Finset Host
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U : Finset V} {a b q g t : ℕ}

theorem sparse (o : Asym A) (h : ∀ x ∈ U, (U.filter (A x)).card ≤ t) :
    Paint A U (2*t+1) := by
  by_contra bad
  obtain ⟨B,sub,no,deg⟩ := colorCore o bad
  have pos : 0 < B.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (by
    intro e
    subst B
    exact no clear))
  have lo : B.card * (2*t+1) ≤ 2 * arcs A B B := by
    rw [← bothMass]
    simpa using sum_le_sum deg
  have hi : arcs A B B ≤ B.card*t := by
    have bound (x) (hx : x ∈ B) : (B.filter (A x)).card ≤ t :=
      (card_le_card (filter_subset_filter _ sub)).trans (h x (sub hx))
    simpa [arcs] using sum_le_sum bound
  have lt : B.card * (2*t) < B.card * (2*t+1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) pos
  rw [mul_left_comm] at lt
  omega

theorem chooseLists {I : Type} [Nonempty V] (D : Finset I) (L : I → Finset V)
    (room : ∀ i ∈ D, D.card ≤ (L i).card) :
    ∃ f : I → V, Set.InjOn f (D : Set I) ∧ ∀ i ∈ D, f i ∈ L i := by
  induction D using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary V, by simp, by simp⟩
  | @insert i D hi ih =>
    obtain ⟨f,inj,mem⟩ := ih fun j hj =>
      (card_le_card (subset_insert i D)).trans (room j (mem_insert_of_mem hj))
    have more := room i (mem_insert_self _ _)
    rw [card_insert_of_notMem hi] at more
    have miss : ¬ L i ⊆ D.image f := fun s => by
      have := (card_le_card s).trans card_image_le
      omega
    obtain ⟨v,hv,free⟩ := not_subset.mp miss
    let F := Function.update f i v
    have eq (j) (hj : j ∈ D) : F j = f j :=
      Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
    have fi : F i = v := Function.update_self _ _ _
    have sep (j) (hj : j ∈ D) : F j ≠ F i := by
      rw [eq j hj, fi]
      exact fun e => free (mem_image.mpr ⟨j,hj,e⟩)
    refine ⟨F, ?_, ?_⟩
    · intro j hj k hk e
      rcases mem_insert.mp hj with rfl|mj <;> rcases mem_insert.mp hk with rfl|mk
      · rfl
      · exact (sep k mk e.symm).elim
      · exact (sep j mj e).elim
      · rw [eq j mj, eq k mk] at e
        exact inj mj mk e
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rwa [fi]
      · rw [eq j hj]
        exact mem j hj

def Fits {n : ℕ} (A : V → V → Prop) (S : Finset V) (C : Fin q → V)
    (p : Fin n → Fin q) (f : Fin n → V) : Prop :=
  Function.Injective f ∧ ∀ i, f i ∈ S ∧ A (C (p i)) (f i) ∧ ∀ j, f i ≠ C j

theorem attach {n : ℕ} [Nonempty V] (o : Asym A)
    (C : Fin q → V) (p : Fin n → Fin q) (B : Finset V)
    (sub : univ.image C ⊆ B) (cap : ∀ i, B.card + n - 1 ≤ (S.filter (A (C i))).card) :
    ∃ f, Fits A S C p f ∧ ∀ i, f i ∉ B := by
  let L := fun i => S.filter (A (C (p i))) \ B
  have room (i : Fin n) (_ : i ∈ univ) : (univ : Finset (Fin n)).card ≤ (L i).card := by
    let x := C (p i)
    have m : x ∈ B := sub (mem_image_of_mem C (mem_univ (p i)))
    have lt : ((S.filter (A x)) ∩ B).card < B.card := by
      apply card_lt_card
      refine ⟨inter_subset_right,fun s => ?_⟩
      have loop := (mem_filter.mp (mem_inter.mp (s m)).1).2
      exact o _ _ loop loop
    have h := card_sdiff_add_card_inter (S.filter (A x)) B
    have d : B.card + n - 1 ≤ (S.filter (A x)).card := cap (p i)
    change (univ : Finset (Fin n)).card ≤ (S.filter (A x) \ B).card
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨f,inj,good⟩ := chooseLists univ L room
  have info (i) := mem_sdiff.mp (good i (mem_univ i))
  refine ⟨f,⟨fun i j => inj (mem_univ i) (mem_univ j),fun i => ?_⟩,fun i => (info i).2⟩
  exact ⟨(mem_filter.mp (info i).1).1,(mem_filter.mp (info i).1).2,
    fun j e => (info i).2 (e.symm ▸ sub (mem_image_of_mem C (mem_univ j)))⟩

def Rich (A : V → V → Prop) (S : Finset V) (q a b : ℕ) (v : V) :=
  q + a - 1 ≤ (S.filter (A v)).card ∧
  q + a + b - 1 ≤ (S.filter (flip A v)).card

theorem richCore (o : Asym A) (hq : 2 ≤ q) (hg : 2 ≤ g)
    (high : ¬ Paint A S (2*(q+a+b) + 2*q + 2*g - 8)) :
    (∃ U ⊆ S, ¬ Paint A U (g-1) ∧ ∀ v ∈ U, Rich A S q a b v) ∨
    (∃ U ⊆ S, ¬ Paint A U (g-1) ∧ ∀ v ∈ U, Rich (flip A) S q b a v) := by
  obtain ⟨D,ds,no,deg⟩ := colorCore o high
  let P := D.filter (Rich A S q a b)
  let Q := (D \ P).filter (Rich (flip A) S q b a)
  have ps : P ⊆ D := filter_subset _ _
  have qs : Q ⊆ D \ P := filter_subset _ _
  by_cases pp : Paint A P (g-1)
  case neg =>
    exact Or.inl ⟨P,ps.trans ds,pp,fun _ h => (mem_filter.mp h).2⟩
  by_cases qq : Paint A Q (g-1)
  case neg =>
    exact Or.inr ⟨Q,qs.trans (sdiff_subset.trans ds),qq,fun _ h => (mem_filter.mp h).2⟩
  let W := (D \ P) \ Q
  have ws : W ⊆ S := sdiff_subset.trans (sdiff_subset.trans ds)
  let X := W.filter (fun v => (S.filter (A v)).card ≤ q+a-2)
  have xc : Paint A X (2*(q+a-2)+1) := by
    apply sparse o
    intro v hv
    exact (card_le_card (filter_subset_filter _ ((filter_subset _ _).trans ws))).trans
      (mem_filter.mp hv).2
  have yc : Paint (flip A) (W \ X) (2*(q+b-2)+1) := by
    apply sparse (fun i j => o j i)
    intro v hv
    apply (card_le_card (filter_subset_filter _ (sdiff_subset.trans ws))).trans
    obtain ⟨w,nx⟩ := mem_sdiff.mp hv
    obtain ⟨dp,nq⟩ := mem_sdiff.mp w
    obtain ⟨d,np⟩ := mem_sdiff.mp dp
    have out : q+a-1 ≤ (S.filter (A v)).card := by
      by_contra! bad
      exact nx (mem_filter.mpr ⟨w,by omega⟩)
    have lo : (S.filter (flip A v)).card < q+a+b-1 := by
      by_contra! h
      exact np (mem_filter.mpr ⟨d,out,h⟩)
    have big : q+b+a-1 ≤ (S.filter (A v)).card := by
      have dv := deg v d
      unfold bothDeg at dv
      have := card_le_card (filter_subset_filter (A v) ds)
      have := card_le_card (filter_subset_filter (flip A v) ds)
      omega
    by_contra! h
    change q+b-2 < (S.filter (flip A v)).card at h
    have qi : q+b-1 ≤ (S.filter (flip A v)).card := by omega
    exact nq (mem_filter.mpr ⟨dp,qi,big⟩)
  have rest : Paint A W (2*(q+a-2)+1 + (2*(q+b-2)+1)) := splitColors xc yc.rev
  exact (no ((splitColors pp (splitColors qq rest)).mono Subset.rfl (by omega))).elim

theorem twoRounds (o : Asym A) (C : Fin q → V)
    (rich : ∀ i, Rich A S q a b (C i)) (p : Fin a → Fin q) (r : Fin b → Fin q)
    (hq : 2 ≤ q) :
    ∃ f h, Fits A S C p f ∧ Fits (flip A) S C r h ∧ ∀ i j, f i ≠ h j := by
  have : Nonempty V := ⟨C ⟨0,by omega⟩⟩
  let B := univ.image C
  have bound : B.card ≤ q := by simpa using (card_image_le (s := univ) (f := C))
  obtain ⟨f,ff,out⟩ := attach (S := S) o C p B Subset.rfl (fun i => by
    have t := (rich i).1
    omega)
  have more : (B ∪ univ.image f).card ≤ q+a := by
    apply (card_union_le _ _).trans
    exact Nat.add_le_add bound (by simpa using (card_image_le (s := univ) (f := f)))
  obtain ⟨h,hh,fresh⟩ := attach (S := S) (A := flip A) (fun i j => o j i) C r
    (B ∪ univ.image f) subset_union_left (fun i => by
      have t := (rich i).2
      omega)
  refine ⟨f,h,ff,hh,fun i j e => fresh j ?_⟩
  exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,e⟩)

/-- Core constraints may encode any prescribed oriented tree on q vertices.
    The ambient threshold is 2k+2q+2g−7, written as non-colorability one below. -/
theorem restoreBoth (o : Asym A) (hq : 2 ≤ q) (hg : 2 ≤ g)
    (core : (Fin q → V) → Prop)
    (universal : ∀ U ⊆ S, ¬ Paint A U (g-1) →
      ∃ C, Function.Injective C ∧ core C ∧ ∀ i, C i ∈ U)
    (p : Fin a → Fin q) (r : Fin b → Fin q)
    (high : ¬ Paint A S (2*(q+a+b) + 2*q + 2*g - 8)) :
    ∃ C f h, Function.Injective C ∧ core C ∧ (∀ i, C i ∈ S) ∧
      Fits A S C p f ∧ Fits (flip A) S C r h ∧ ∀ i j, f i ≠ h j := by
  rcases richCore o hq hg high with ⟨U,sub,bad,rich⟩|⟨U,sub,bad,rich⟩
  · obtain ⟨C,inj,c,mem⟩ := universal U sub bad
    obtain ⟨f,h,u,v,z⟩ := twoRounds o C (fun i => rich _ (mem i)) p r hq
    exact ⟨C,f,h,inj,c,fun i => sub (mem i),u,v,z⟩
  · obtain ⟨C,inj,c,mem⟩ := universal U sub bad
    obtain ⟨h,f,v,u,z⟩ := twoRounds (A := flip A) (fun i j => o j i) C
      (fun i => rich _ (mem i)) r p hq
    exact ⟨C,f,h,inj,c,fun i => sub (mem i),u,v,fun i j => (z j i).symm⟩

end TwoSigns
