import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
Scheduling bijections with cross conflicts, and the dual assignment of bundles to lines.

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
The Hall profile specializes the local reserve argument of HallReserve (HA01).
The insertion of a mark adapts the typed Hall construction of Q286.F09.
The quota lemmas are from the same authors’ Q286.F09 work on finite tree packing.
Mathlib supplies the finite marriage theorem. The results here concern the
allocation of prescribed sites and local disjoint stars only.
-/

open Finset
open scoped Classical
namespace SharedLines

section Marriage
variable {I X : Type} [Fintype I] [Fintype X]

/-- Input-only bounds on the two degrees of the forbidden relation. -/
def Profile (R : I → ℕ) (C : X → ℕ) : Prop :=
  ∀ s : ℕ, 0 < s → s ≤ Fintype.card I →
    (univ.filter fun i => Fintype.card X < R i + s).card < s ∨
    s ≤ (univ.filter fun x => C x < s).card

theorem profileOfSum (R : I → ℕ) (C : X → ℕ)
    (size : Fintype.card I = Fintype.card X)
    (h : ∀ i x, R i + C x ≤ Fintype.card X) : Profile R C := by
  intro s hs hsize
  by_cases u : (univ.filter fun i => Fintype.card X < R i + s).Nonempty
  · obtain ⟨i,hi⟩ := u
    have w := (mem_filter.mp hi).2
    right
    have a : s ≤ (univ : Finset X).card := by simpa [size] using hsize
    exact a.trans (card_le_card fun x hx => mem_filter.mpr ⟨hx, by have := h i x; omega⟩)
  · left
    rw [not_nonempty_iff_eq_empty.mp u, card_empty]
    exact hs

/-- A square profile gives a perfect assignment, also for empty types. -/
theorem matchProfile (bad : I → X → Prop) [dec : ∀ i x, Decidable (bad i x)]
    (R : I → ℕ) (C : X → ℕ)
    (size : Fintype.card I = Fintype.card X)
    (hr : ∀ i, (univ.filter (bad i)).card ≤ R i)
    (hc : ∀ x, (univ.filter fun i => bad i x).card ≤ C x)
    (p : Profile R C) : ∃ f : I ≃ X, ∀ i, ¬ bad i (f i) := by
  let N (i : I) := univ.filter fun x => ¬ bad i x
  have hall : ∀ S : Finset I, S.card ≤ (S.biUnion N).card := by
    intro S
    by_contra! fail
    rcases p S.card (by omega) (card_le_univ S) with few | many
    · apply (not_le.mpr few)
      apply card_le_card
      intro i hi
      have sub : N i ⊆ S.biUnion N := fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩
      have z := (card_le_card sub).trans_lt fail
      have e := card_filter_add_card_filter_not (s := univ) (bad i)
      rw [card_univ] at e
      unfold N at z
      exact mem_filter.mpr ⟨mem_univ _,by have := hr i; omega⟩
    · apply (not_le.mpr fail)
      apply many.trans
      apply card_le_card
      intro x hx
      have hxc := (mem_filter.mp hx).2
      by_contra h
      have sub : S ⊆ (univ.filter fun i => bad i x) := by
        intro i hi
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        by_contra hn
        exact h (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
      exact (not_le.mpr hxc) ((card_le_card sub).trans (hc x))
  obtain ⟨f,fi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,size⟩),
    fun i => (mem_filter.mp (hf i)).2⟩
end Marriage

section Conflicts
variable {M V : Type} [DecidableEq V] {I : M → Type} [∀ m, Fintype (I m)]
  (E : ∀ a b, I a → I b → Prop) (A : M → Finset V)

/-- Number of earlier positions incompatible with a fixed new position. -/
noncomputable def deg (a b : M) (i : I a) : ℕ := (univ.filter (E a b i)).card

noncomputable def rowLoss (a : M) (J : Finset M) (i : I a) : ℕ :=
  ∑ b ∈ J, min (deg E a b i) ((A a ∩ A b).card)

noncomputable def colLoss (a : M) (J : Finset M) (x : ↥(A a)) : ℕ :=
  ∑ b ∈ J, if (x : V) ∈ A b then
    (univ : Finset (I b)).sup (deg E b a) else 0

def Fits (a : M) (J : Finset M) : Prop :=
  Profile (rowLoss E A a J) (colLoss E A a J)

def Conflict (a b : M) (f : I b ≃ ↥(A b)) (i : I a) (x : ↥(A a)) : Prop :=
  ∃ j, E a b i j ∧ (f j : V) = (x : V)

theorem oneRow (a b : M) (f : I b ≃ ↥(A b)) (i : I a) :
    (univ.filter (Conflict E A a b f i)).card ≤
      min (deg E a b i) ((A a ∩ A b).card) := by
  let T := univ.filter (Conflict E A a b f i)
  refine le_min ?_ ?_
  · let U := (univ.filter (E a b i)).image fun j => (f j : V)
    have h : T.card ≤ U.card := by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro x hx
      obtain ⟨j,hj,he⟩ := (mem_filter.mp hx).2
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,he⟩
    exact h.trans card_image_le
  · apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro x hx
    obtain ⟨j,_,he⟩ := (mem_filter.mp hx).2
    exact mem_inter.mpr ⟨x.property,he ▸ (f j).property⟩

variable (hs : ∀ a b i j, E a b i j → E b a j i)

include hs in
theorem oneColumn (a b : M) (f : I b ≃ ↥(A b)) (x : ↥(A a)) :
    (univ.filter fun i => Conflict E A a b f i x).card ≤
      if (x : V) ∈ A b then (univ : Finset (I b)).sup (deg E b a) else 0 := by
  by_cases h : (x : V) ∈ A b
  · rw [if_pos h]
    let j := f.symm ⟨x.val,h⟩
    apply le_trans _ (le_sup (f := deg E b a) (mem_univ j))
    apply card_le_card
    intro i hi
    obtain ⟨k,he,hv⟩ := (mem_filter.mp hi).2
    have eq : k = j := f.injective (by simpa [j] using (Subtype.ext hv : f k = ⟨x.val,h⟩))
    exact mem_filter.mpr ⟨mem_univ _,eq ▸ hs a b i k he⟩
  · rw [if_neg h]
    have emp : (univ.filter fun i => Conflict E A a b f i x) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨k,_,hv⟩ := (mem_filter.mp hi).2
      exact h (hv ▸ (f k).property)
    rw [emp,card_empty]

theorem unionBound {X : Type} [Fintype X] (J : Finset M) (bad : M → X → Prop)
    (bound : M → ℕ) (h : ∀ b ∈ J, (univ.filter (bad b)).card ≤ bound b) :
    (univ.filter fun x => ∃ b ∈ J, bad b x).card ≤ ∑ b ∈ J, bound b := by
  let T (b : M) := univ.filter (bad b)
  have sub : (univ.filter fun x => ∃ b ∈ J, bad b x) ⊆ J.biUnion T := by
    intro x hx
    obtain ⟨b,hb,hx'⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨mem_univ _,hx'⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum h))

include hs in
theorem assignMark (card : ∀ m, Fintype.card (I m) = (A m).card)
    (a : M) (J : Finset M) (p : Fits E A a J)
    (f : ∀ m, I m ≃ ↥(A m)) :
    ∃ g : I a ≃ ↥(A a), ∀ i b, b ∈ J → ∀ j, E a b i j → (f b j : V) ≠ (g i : V) := by
  let bad (i : I a) (x : ↥(A a)) := ∃ b ∈ J, Conflict E A a b (f b) i x
  have r : ∀ i, (univ.filter (bad i)).card ≤ rowLoss E A a J i :=
    fun i => unionBound J (fun b => Conflict E A a b (f b) i) _ (fun b _ => oneRow E A a b (f b) i)
  have c : ∀ x, (univ.filter fun i => bad i x).card ≤ colLoss E A a J x :=
    fun x => unionBound J (fun b i => Conflict E A a b (f b) i x) _
      (fun b _ => oneColumn E A hs a b (f b) x)
  obtain ⟨g,hg⟩ := matchProfile bad
    (dec := fun i x => inferInstanceAs (Decidable (∃ b ∈ J, Conflict E A a b (f b) i x)))
    _ _ (by simpa using card a) r c p
  exact ⟨g,fun i b hb j he hv => hg i ⟨b,hb,j,he,hv⟩⟩

variable [DecidableEq M]

/-- A certificate independent of any of the bijections being constructed. -/
inductive Schedule : Finset M → Prop where
  | empty : Schedule ∅
  | next {a : M} {J : Finset M} (prev : Schedule J) (fresh : a ∉ J)
      (test : Fits E A a J) : Schedule (insert a J)

def Safe (K : Finset M) (f : ∀ m, I m ≃ ↥(A m)) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∀ i j, E a b i j → (f a i : V) ≠ (f b j : V)

include hs in
theorem schedule (card : ∀ m, Fintype.card (I m) = (A m).card)
    {K : Finset M} (ord : Schedule E A K) :
    ∃ f : ∀ m, I m ≃ ↥(A m), Safe E A K f := by
  induction ord with
  | empty =>
    exact ⟨fun m => Fintype.equivOfCardEq (by simpa using card m), by simp [Safe]⟩
  | @next a J _ fresh test ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := assignMark E A hs card a J test f
    let F := Function.update f a g
    have same : ∀ m ∈ J, F m = f m := by
      intro m hm
      have h : m ≠ a := fun e => fresh (e ▸ hm)
      simp [F,h]
    have atA : F a = g := by simp [F]
    refine ⟨F,?_⟩
    intro m hm n hn hmn i j h
    rcases mem_insert.mp hm with rfl | hmJ
    · have hj := (mem_insert.mp hn).resolve_left (Ne.symm hmn)
      rw [atA,same n hj]
      exact Ne.symm (hg i n hj j h)
    · rcases mem_insert.mp hn with rfl | hnJ
      · rw [same m hmJ,atA]
        exact hg j m hmJ i (hs m n i j h)
      · rw [same m hmJ,same n hnJ]
        exact hf m hmJ n hnJ hmn i j h

theorem peel (K : Finset M)
    (h : ∀ J ⊆ K, J.Nonempty → ∃ a ∈ J, Fits E A a (J.erase a)) :
    Schedule E A K := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    by_cases he : K.Nonempty
    · obtain ⟨a,ha,hf⟩ := h K Subset.rfl he
      have prev := ih _ (erase_ssubset ha)
        (fun J hJ => h J (hJ.trans (erase_subset a K)))
      exact (insert_erase ha) ▸ (Schedule.next prev (notMem_erase a K) hf)
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact Schedule.empty

omit [DecidableEq M] in
theorem dense (card : ∀ m, Fintype.card (I m) = (A m).card)
    (a : M) (J : Finset M) (D : ℕ)
    (fw : ∀ b ∈ J, ∀ i, deg E a b i ≤ D)
    (bw : ∀ b ∈ J, ∀ j, deg E b a j ≤ D)
    (size : 2 * (J.card * D) ≤ (A a).card) : Fits E A a J := by
  apply profileOfSum _ _ (by simpa using card a)
  intro i x
  have r : rowLoss E A a J i ≤ J.card * D := by
    calc
      _ ≤ ∑ _b ∈ J, D := sum_le_sum fun b hb => (min_le_left _ _).trans (fw b hb i)
      _ = _ := by simp
  have c : colLoss E A a J x ≤ J.card * D := by
    calc
      _ ≤ ∑ _b ∈ J, D := by
        apply sum_le_sum
        intro b hb
        split
        · exact Finset.sup_le fun j _ => bw b hb j
        · exact Nat.zero_le D
      _ = _ := by simp
  rw [Fintype.card_coe]
  omega

/-- No private support is required of the initial schedule. -/
theorem appendDense (card : ∀ m, Fintype.card (I m) = (A m).card)
    {S T : Finset M} (ord : Schedule E A S) (sep : Disjoint S T) (D : ℕ)
    (bound : ∀ a ∈ S ∪ T, ∀ b ∈ S ∪ T, a ≠ b → ∀ i, deg E a b i ≤ D)
    (size : ∀ a ∈ T, 2 * (((S ∪ T).card - 1) * D) ≤ (A a).card) :
    Schedule E A (S ∪ T) := by
  suffices ∀ J ⊆ T, Schedule E A (S ∪ J) from this T Subset.rfl
  intro J
  induction J using Finset.induction_on with
  | empty => intro _; simpa using ord
  | @insert a J ha ih =>
    intro sub
    have atT := sub (mem_insert_self a J)
    have atK := mem_union_right S atT
    have jsub : J ⊆ T := fun _ hb => sub (mem_insert_of_mem hb)
    have fresh : a ∉ S ∪ J := fun h =>
      ha ((mem_union.mp h).resolve_left (fun w => disjoint_left.mp sep w atT))
    have smaller : S ∪ J ⊆ S ∪ T := union_subset_union_right jsub
    have ne : ∀ b ∈ S ∪ J, a ≠ b := fun b hb eq => fresh (eq.symm ▸ hb)
    have lt : (S ∪ J).card < (S ∪ T).card :=
      card_lt_card ⟨smaller,fun h => fresh (h atK)⟩
    rw [union_insert]
    refine Schedule.next (ih jsub) fresh (dense E A card a _ D
      (fun b hb => bound a atK b (smaller hb) (ne b hb))
      (fun b hb => bound b (smaller hb) a atK (Ne.symm (ne b hb))) ?_)
    exact le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right D (by omega))) (size a atT)
end Conflicts

section Orders
variable {M V : Type} [DecidableEq V] {I : M → Type} [∀ a, Fintype (I a)]
  (E : ∀ a b, I a → I b → Prop) (A : M → Finset V)

/-- Passing the test survives deleting arbitrary predecessors. -/
theorem restrictFits {a : M} {B J : Finset M} (h : B ⊆ J) (test : Fits E A a J) :
    Fits E A a B := by
  intro s hp hn
  rcases test s hp hn with few | many
  · left
    apply lt_of_le_of_lt (card_le_card ?_) few
    intro i hi
    have r : rowLoss E A a B i ≤ rowLoss E A a J i :=
      sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2
      (Nat.add_le_add_right r s)⟩
  · right
    apply many.trans
    apply card_le_card
    intro x hx
    have c : colLoss E A a B x ≤ colLoss E A a J x :=
      sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
    exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt c (mem_filter.mp hx).2⟩

variable [DecidableEq M]

theorem rankSchedule (K : Finset M) (r : M → ℕ) (inj : Set.InjOn r K)
    (ok : ∀ a ∈ K, Fits E A a (K.filter fun b => r b < r a)) : Schedule E A K := by
  apply peel
  intro J sub ne
  obtain ⟨a,ha,hmax⟩ := J.exists_max_image r ne
  refine ⟨a,ha,restrictFits E A ?_ (ok a (sub ha))⟩
  intro b hb
  obtain ⟨n,hb⟩ := mem_erase.mp hb
  exact mem_filter.mpr ⟨sub hb,lt_of_le_of_ne (hmax b hb)
    (fun eq => n (inj (sub hb) (sub ha) eq))⟩

/-- Greedy elimination is complete for this certificate: every subset
inherits the restriction of a passing order. -/
theorem peelIff (K : Finset M) : Schedule E A K ↔
    ∀ J ⊆ K, J.Nonempty → ∃ a ∈ J, Fits E A a (J.erase a) := by
  refine ⟨?_,peel E A K⟩
  intro ord
  induction ord with
  | empty =>
    intro J h ne
    obtain ⟨a,ha⟩ := ne
    exact False.elim (notMem_empty a (h ha))
  | @next a S _ _ test ih =>
    intro J h ne
    by_cases hw : a ∈ J
    · refine ⟨a,hw,restrictFits E A ?_ test⟩
      intro b hb
      exact (mem_insert.mp (h (mem_of_mem_erase hb))).resolve_left (mem_erase.mp hb).1
    · exact ih J (fun b hb => (mem_insert.mp (h hb)).resolve_left
        (fun eq => hw (eq ▸ hb))) ne
end Orders

section Lines
variable {M V L : Type} [DecidableEq M] [DecidableEq V] {I : M → Type}
    [∀ a, Fintype (I a)] (row : ∀ a, I a → L) (A : M → Finset V)

/-- In this graph deg a b i is exactly the multiplicity of row a i in b. -/
def sameLine (a b : M) (i : I a) (j : I b) : Prop := row a i = row b j

/-- Fixed slots and a preassigned order, with no requirement of private lines. -/
theorem orderedLines (card : ∀ m, Fintype.card (I m) = (A m).card)
    (K : Finset M) (r : M → ℕ) (inj : Set.InjOn r K)
    (test : ∀ a ∈ K, Fits (sameLine row) A a (K.filter fun b => r b < r a)) :
    ∃ f : ∀ m, I m ≃ ↥(A m),
      ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∀ i j, row a i = row b j → (f a i : V) ≠ (f b j : V) :=
  schedule (sameLine row) A (fun _ _ _ _ h => Eq.symm h) card
    (rankSchedule (sameLine row) A K r inj test)

/-- Profiled small marks and arbitrary dense marks coexist in a single assignment. -/
theorem smallAndLarge (card : ∀ m, Fintype.card (I m) = (A m).card)
    {S T : Finset M} (ord : Schedule (sameLine row) A S) (sep : Disjoint S T) (D : ℕ)
    (cap : ∀ a ∈ S ∪ T, ∀ l, (univ.filter fun i => l = row a i).card ≤ D)
    (size : ∀ a ∈ T, 2 * (((S ∪ T).card - 1) * D) ≤ (A a).card) :
    ∃ f : ∀ m, I m ≃ ↥(A m),
      ∀ a ∈ S ∪ T, ∀ b ∈ S ∪ T, a ≠ b → ∀ i j, row a i = row b j →
        (f a i : V) ≠ (f b j : V) := by
  apply schedule (sameLine row) A (fun _ _ _ _ h => Eq.symm h) card
  apply appendDense _ _ card ord sep D _ size
  intro a _ b hb _ i
  apply le_trans (card_le_card ?_) (cap b hb (row a i))
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
end Lines

section Bundles
variable {M V L : Type} (B : M → L → Finset V)

/-- Bundles with a common site cannot be sent to the same physical line. -/
def overlaps (a b : M) (i j : L) : Prop := ∃ x ∈ B a i, x ∈ B b j

theorem overlapSymm (a b : M) (i j : L) (h : overlaps B a b i j) :
    overlaps B b a j i := by
  obtain ⟨x,hx,hx'⟩ := h
  exact ⟨x,hx',hx⟩

/-- Each site in the current bundle identifies at most one bundle of another mark. -/
theorem overlapBound [Fintype L] (a b : M) (i : L)
    (unique : ∀ j k x, x ∈ B b j → x ∈ B b k → j = k) :
    deg (I := fun _ => L) (overlaps B) a b i ≤ (B a i).card := by
  let S := univ.filter (overlaps B a b i)
  let T (x : V) := univ.filter fun j => x ∈ B b j
  have sub : S ⊆ (B a i).biUnion T := by
    intro j hj
    obtain ⟨x,hx,hj'⟩ := (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hj'⟩⟩
  calc
    _ ≤ ((B a i).biUnion T).card := card_le_card sub
    _ ≤ ∑ x ∈ B a i, (T x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ B a i, 1 := sum_le_sum fun x _ => card_le_one.mpr
      fun j hj k hk => unique j k x (mem_filter.mp hj).2 (mem_filter.mp hk).2
    _ = _ := by simp

/-- Relabel intact bundles, including empty ones. There is no lower bound on
the individual site lists, and the sets for distinct marks may coincide. -/
theorem permuteBundles [DecidableEq M] [DecidableEq L] [Fintype L]
    (K : Finset M) (D : ℕ) (size : 2 * ((K.card - 1) * D) ≤ Fintype.card L)
    (cap : ∀ a ∈ K, ∀ i, (B a i).card ≤ D)
    (uniq : ∀ b ∈ K, ∀ j k x, x ∈ B b j → x ∈ B b k → j = k) :
    ∃ p : M → Equiv.Perm L,
      ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∀ i j, p a i = p b j → Disjoint (B a i) (B b j) := by
  let A : M → Finset L := fun _ => univ
  have eq : ∀ a, Fintype.card L = (A a).card := by simp [A]
  have ord : Schedule (I := fun _ => L) (overlaps B) A K := by
    apply peel
    intro J sub ne
    obtain ⟨a,ha⟩ := ne
    refine ⟨a,ha,dense _ _ eq _ _ D ?_ ?_ ?_⟩
    · intro b hb i
      exact (overlapBound B a b i (uniq b (sub (mem_of_mem_erase hb)))).trans (cap a (sub ha) i)
    · intro b hb i
      exact (overlapBound B b a i (uniq a (sub ha))).trans (cap b (sub (mem_of_mem_erase hb)) i)
    · rw [← eq a]
      have h := card_le_card sub
      have e := card_erase_add_one ha
      exact le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right D (by omega))) size
  obtain ⟨f,hf⟩ := schedule _ _ (overlapSymm B) eq ord
  let u : ↥(univ : Finset L) ≃ L :=
    ⟨Subtype.val,fun l => ⟨l,mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
  refine ⟨fun a => (f a).trans u,?_⟩
  intro a ha b hb ne i j h
  rw [disjoint_left]
  intro x hx hx'
  exact hf a ha b hb ne i j ⟨x,hx,hx'⟩ h
end Bundles

section Classes
variable {M V L T : Type}
    (P : T → Finset L) (A : M → Finset V)

abbrev Slots (w : ∀ t, ↥(P t) → ℕ) := Σ t : T, Σ l : ↥(P t), Fin (w t l)

def physical (p : ∀ t, M → Equiv.Perm ↥(P t)) (m : M)
    {w : ∀ t, ↥(P t) → ℕ} (u : Slots P w) : L :=
  (p u.1 m u.2.1).val

theorem slotCount [Fintype T] (w : ∀ t, ↥(P t) → ℕ) :
    Fintype.card (Slots P w) = ∑ t, ∑ l : ↥(P t), w t l := by
  simp [Slots, Fintype.card_sigma]

variable [DecidableEq L] [DecidableEq M] [DecidableEq V]

/-- The sites can be assigned to abstract slots in *any* order. Only the
line labels within each class are permuted, independently for each mark. -/
theorem moveClasses (K : Finset M) (d : T → ℕ)
    (sep : ∀ t u, t ≠ u → Disjoint (P t) (P u))
    (room : ∀ t, 2 * ((K.card - 1) * d t) ≤ (P t).card)
    (w : M → ∀ t, ↥(P t) → ℕ) (cap : ∀ m ∈ K, ∀ t l, w m t l ≤ d t)
    (f : ∀ m, Slots P (w m) ≃ ↥(A m)) :
    ∃ p : ∀ t, M → Equiv.Perm ↥(P t),
      ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∀ i : Slots P (w a), ∀ j : Slots P (w b),
        physical P p a i = physical P p b j → (f a i : V) ≠ (f b j : V) := by
  let B (t : T) (m : M) (l : ↥(P t)) : Finset V :=
    univ.image fun x : Fin (w m t l) => (f m ⟨t,l,x⟩ : V)
  have bound (t : T) (m : M) (hm : m ∈ K) (l : ↥(P t)) :
      (B t m l).card ≤ d t :=
    card_image_le.trans (by simpa using cap m hm t l)
  have uniq (t : T) (m : M) (_hm : m ∈ K) (i j : ↥(P t)) (x : V)
      (hi : x ∈ B t m i) (hj : x ∈ B t m j) : i = j := by
    obtain ⟨a,_,ha⟩ := mem_image.mp hi
    obtain ⟨b,_,hb⟩ := mem_image.mp hj
    have he : (⟨t,i,a⟩ : Slots P (w m)) = ⟨t,j,b⟩ :=
      (f m).injective (Subtype.ext (ha.trans hb.symm))
    have he' := eq_of_heq (Sigma.mk.inj he).2
    exact (Sigma.mk.inj he').1
  choose p hp using fun t => permuteBundles (B t) K (d t)
    (by simpa using room t) (bound t) (uniq t)
  refine ⟨p,?_⟩
  intro a ha b hb ne i j
  obtain ⟨t,l,x⟩ := i
  obtain ⟨u,k,y⟩ := j
  intro eq
  change (p t a l).val = (p u b k).val at eq
  have tu : t = u := by
    by_contra diff
    exact disjoint_left.mp (sep t u diff) (p t a l).property (eq.symm ▸ (p u b k).property)
  subst u
  intro same
  exact disjoint_left.mp (hp t a ha b hb ne l k (Subtype.ext eq))
    (mem_image.mpr ⟨x,mem_univ _,same⟩)
    (mem_image.mpr ⟨y,mem_univ _,rfl⟩)
end Classes

section Quotas
/- Finite parity and quota lemmas of the Q286.F09 construction, included
with their original hypotheses to make this application self-contained. -/
/-- Allocate an even amount among classes with even upper capacities. -/
theorem evenSplit {I : Type} [DecidableEq I] (K : Finset I) (cap : I → ℕ)
    (n : ℕ) (he : n % 2 = 0) (hn : n ≤ 2 * ∑ i ∈ K, cap i) :
    ∃ b : I → ℕ, (∀ i, b i % 2 = 0) ∧
      (∀ i, b i ≤ 2 * cap i) ∧ (∀ i ∉ K, b i = 0) ∧
      (∑ i ∈ K, b i) = n := by
  induction K using Finset.induction_on generalizing n with
  | empty =>
    have hn0 : n = 0 := by simpa using hn
    subst n
    exact ⟨fun _ => 0, by simp, by simp, by simp, by simp⟩
  | @insert a K ha ih =>
    rw [sum_insert ha] at hn
    let t := min n (2*cap a)
    have ht : t % 2 = 0 := by
      unfold t
      by_cases h : n ≤ 2*cap a
      · rw [min_eq_left h]; exact he
      · rw [min_eq_right (by omega)]; omega
    have htn : t ≤ n := min_le_left _ _
    have htc : t ≤ 2*cap a := min_le_right _ _
    have hr : n-t ≤ 2 * ∑ i ∈ K, cap i := by
      dsimp [t]
      omega
    obtain ⟨b,hbe,hbc,hbz,hbs⟩ := ih (n-t) (by omega) hr
    let f := Function.update b a t
    refine ⟨f,?_,?_,?_,?_⟩
    · intro i; by_cases h : i=a <;> simp [f,h,ht,hbe]
    · intro i; by_cases h : i=a <;> simp [f,h,htc,hbc]
    · intro i hi
      have hne : i ≠ a := by aesop
      have hk : i ∉ K := by aesop
      simp [f,hne,hbz i hk]
    · rw [sum_insert ha]
      have hsum : ∑ i ∈ K, f i = ∑ i ∈ K, b i := by
        apply sum_congr rfl
        intro i hi
        have hne : i ≠ a := by aesop
        simp [f,hne]
      rw [hsum,hbs]
      simp [f]
      omega

/-- A class of m lines of type d can realize an even load at most 2m.
For d=2 all occupied lines are full; otherwise the remainder uses singleton
lines. -/
theorem typedQuota (m d n : ℕ) (hd : 2 ≤ d) (he : n % 2 = 0)
    (hn : n ≤ 2*m) (hm : d=2 ∨ 3*d ≤ m) :
    ∃ q r : ℕ, d*q+r=n ∧ q+r≤ m ∧ r<d ∧ (d=2 → r=0) := by
  let q := n/d
  let r := n%d
  have hqr : d*q+r=n := Nat.div_add_mod n d
  have hr : r<d := Nat.mod_lt _ (by omega)
  refine ⟨q,r,hqr,?_,hr,?_⟩
  · rcases hm with h|h
    · subst d
      have hr0 : r=0 := he
      omega
    · by_cases h2 : d=2
      · subst d
        have hr0 : r=0 := he
        omega
      · have h3 : 3*q ≤ d*q := Nat.mul_le_mul_right q (by omega)
        omega
  · intro h; subst d; exact he

/-- Produce actual disjoint full and singleton lines, not just counts. -/
theorem chooseTypedLines {L : Type} [DecidableEq L] (P : Finset L)
    (d n : ℕ) (hd : 2≤d) (he : n%2=0) (hn : n≤2*P.card)
    (hm : d=2 ∨ 3*d≤P.card) :
    ∃ C F : Finset L, C ⊆ P ∧ F ⊆ P ∧ Disjoint C F ∧
      d*C.card+F.card=n ∧ (d=2 → F=∅) := by
  obtain ⟨q,r,hqr,hqm,_,hzero⟩ := typedQuota P.card d n hd he hn hm
  obtain ⟨C,hC,hc⟩ := exists_subset_card_eq (s:=P) (n:=q) (by omega)
  have hr : r ≤ (P\C).card := by rw [card_sdiff_of_subset hC,hc]; omega
  obtain ⟨F,hF,hf⟩ := exists_subset_card_eq hr
  refine ⟨C,F,hC,hF.trans sdiff_subset,?_,?_,?_⟩
  · rw [disjoint_left]
    intro x hx hxf
    exact (mem_sdiff.mp (hF hxf)).2 hx
  · simpa [hc,hf] using hqr
  · intro h
    apply card_eq_zero.mp
    rw [hf,hzero h]

/-- A single even debt load can be distributed and realized using full
and singleton lines in any finite collection of eligible classes. -/
theorem chooseAllClasses {I L : Type} [DecidableEq I] [DecidableEq L]
    (K : Finset I) (P : I → Finset L) (d : I → ℕ) (n : ℕ)
    (he : n%2=0) (hn : n≤2*∑ i ∈ K,(P i).card)
    (hd : ∀ i ∈ K, 2≤d i) (hm : ∀ i ∈ K, d i=2 ∨ 3*d i≤(P i).card)
    (hdis : ∀ i ∈ K, ∀ j ∈ K, i≠j → Disjoint (P i) (P j)) :
    ∃ C F : I → Finset L,
      (∀ i ∈ K, C i ⊆ P i ∧ F i ⊆ P i ∧ Disjoint (C i) (F i) ∧
        (d i*(C i).card+(F i).card)%2=0 ∧ (d i=2 → F i=∅)) ∧
      (∑ i ∈ K, (d i*(C i).card+(F i).card))=n ∧
      (∀ i ∈ K, ∀ j ∈ K, i≠j → Disjoint (C i ∪ F i) (C j ∪ F j)) := by
  classical
  obtain ⟨b,hbe,hbc,_,hbs⟩ := evenSplit K (fun i => (P i).card) n he hn
  have hex (i : I) : ∃ C F : Finset L, i∈K →
      C ⊆ P i ∧ F ⊆ P i ∧ Disjoint C F ∧ d i*C.card+F.card=b i ∧
      (d i=2 → F=∅) := by
    by_cases hi : i∈K
    · obtain ⟨C,F,hC,hF,hCF,hcount,hzero⟩ :=
        chooseTypedLines (P i) (d i) (b i) (hd i hi) (hbe i) (hbc i) (hm i hi)
      exact ⟨C,F,fun _ => ⟨hC,hF,hCF,hcount,hzero⟩⟩
    · exact ⟨∅,∅,fun h => False.elim (hi h)⟩
  choose C F hCF using hex
  refine ⟨C,F,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hC,hF,hsep,hc,hz⟩ := hCF i hi
    exact ⟨hC,hF,hsep,by rw [hc]; exact hbe i,hz⟩
  · rw [←hbs]
    exact sum_congr rfl fun i hi => (hCF i hi).2.2.2.1
  · intro i hi j hj hne
    exact (hdis i hi j hj hne).mono
      (union_subset (hCF i hi).1 (hCF i hi).2.1)
      (union_subset (hCF j hj).1 (hCF j hj).2.1)

end Quotas

section Types
variable {M V L T : Type} [DecidableEq L] [Fintype T]

def weight (d : ℕ) (C F : Finset L) (l : L) : ℕ :=
  (if l ∈ C then d else 0) + (if l ∈ F then 1 else 0)

theorem weightSum (d : ℕ) {P C F : Finset L} (hc : C ⊆ P) (hf : F ⊆ P) :
    ∑ l : ↥P, weight d C F l.val = d * C.card + F.card := by
  rw [sum_coe_sort P (weight d C F)]
  unfold weight
  rw [sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
      inter_eq_right.mpr hc,inter_eq_right.mpr hf]
  simp [Nat.mul_comm]

/-- A physical line is either idle for this mark, a full centre, or
a singleton leaf. A class of degree two uses no singleton. -/
def Shape (d n : ℕ) : Prop := n = 0 ∨ n = d ∨ (d ≠ 2 ∧ n = 1)

theorem weightShape (d : ℕ) {C F : Finset L} (dis : Disjoint C F) (z : d = 2 → F = ∅)
    (l : L) : Shape d (weight d C F l) := by
  by_cases hc : l ∈ C
  · right
    left
    simp [weight,hc,disjoint_left.mp dis hc]
  · by_cases hf : l ∈ F
    · right
      right
      exact ⟨fun eq => notMem_empty l (z eq ▸ hf),by simp [weight,hc,hf]⟩
    · left
      simp [weight,hc,hf]

/-- Whole-list class allocation. The marks may have arbitrary even loads
from zero to twice the total number of lines. No private pool is assumed.
All line permutations precede the use of the bundles by a tree embedding. -/
theorem typedAssignment [DecidableEq T] [DecidableEq M] [DecidableEq V]
    (P : T → Finset L) (d : T → ℕ) (K : Finset M) (A : M → Finset V)
    (sep : ∀ t u, t ≠ u → Disjoint (P t) (P u))
    (hd : ∀ t, 2 ≤ d t) (hm : ∀ t, d t = 2 ∨ 3 * d t ≤ (P t).card)
    (room : ∀ t, 2 * ((K.card - 1) * d t) ≤ (P t).card)
    (even : ∀ m, (A m).card % 2 = 0)
    (fit : ∀ m, (A m).card ≤ 2 * ∑ t, (P t).card) :
    ∃ w : M → ∀ t, ↥(P t) → ℕ,
      (∀ m t l, Shape (d t) (w m t l)) ∧
      (∀ m t, (∑ l, w m t l) % 2 = 0) ∧
      (∀ m, ∑ t, ∑ l, w m t l = (A m).card) ∧
      ∃ (f : ∀ m, Slots P (w m) ≃ ↥(A m)) (p : ∀ t, M → Equiv.Perm ↥(P t)),
        ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∀ i : Slots P (w a), ∀ j : Slots P (w b),
          physical P p a i = physical P p b j → (f a i : V) ≠ (f b j : V) := by
  choose C F h using fun m => chooseAllClasses univ P d (A m).card (even m) (fit m)
    (fun i _ => hd i) (fun i _ => hm i) (fun i _ j _ ne => sep i j ne)
  let w (m : M) (t : T) (l : ↥(P t)) := weight (d t) (C m t) (F m t) l.val
  have mass (m : M) (t : T) :
      ∑ l, w m t l = d t * (C m t).card + (F m t).card := by
    obtain ⟨hc,hf,_⟩ := (h m).1 t (mem_univ t)
    exact weightSum (d t) hc hf
  have total (m : M) : ∑ t, ∑ l, w m t l = (A m).card :=
    (sum_congr rfl fun i _ => mass m i).trans (h m).2.1
  have shape (m : M) (t : T) (l : ↥(P t)) : Shape (d t) (w m t l) := by
    obtain ⟨_,_,ds,_,zero⟩ := (h m).1 t (mem_univ t)
    exact weightShape _ ds zero l.val
  have cap (m : M) (_ : m ∈ K) (t : T) (l : ↥(P t)) : w m t l ≤ d t := by
    have := hd t
    rcases shape m t l with h0 | h0 | ⟨_,h0⟩ <;> omega
  let f (m : M) : Slots P (w m) ≃ ↥(A m) :=
    Fintype.equivOfCardEq (by rw [slotCount,total,Fintype.card_coe])
  obtain ⟨p,hp⟩ := moveClasses P A K d sep room w cap f
  refine ⟨w,shape,?_,total,f,p,hp⟩
  intro m t
  rw [mass]
  exact ((h m).1 t (mem_univ t)).2.2.2.1
end Types

section Outputs
variable {M V L T : Type} [DecidableEq L] [DecidableEq M] [DecidableEq T]
    [DecidableEq V] [Fintype T] (P : T → Finset L) (d : T → ℕ)
    (K : Finset M) (A : M → Finset V)

/-- Actual lists, one set per mark per line. The last clause permits
any subsequent common permutation of the complete lists in a class. -/
theorem physicalLists
    (sep : ∀ t u, t ≠ u → Disjoint (P t) (P u))
    (hd : ∀ t, 2 ≤ d t) (hm : ∀ t, d t = 2 ∨ 3 * d t ≤ (P t).card)
    (room : ∀ t, 2 * ((K.card - 1) * d t) ≤ (P t).card)
    (even : ∀ m, (A m).card % 2 = 0)
    (fit : ∀ m, (A m).card ≤ 2 * ∑ t, (P t).card) :
    ∃ B : M → ∀ t, ↥(P t) → Finset V,
      (∀ m t l, Shape (d t) (B m t l).card) ∧
      (∀ m t, (∑ l, (B m t l).card) % 2 = 0) ∧
      (∀ m x, x ∈ A m ↔ ∃ t l, x ∈ B m t l) ∧
      (∀ m t u l k x, x ∈ B m t l → x ∈ B m u k →
        (⟨t,l⟩ : Σ i, ↥(P i)) = ⟨u,k⟩) ∧
      (∀ q : ∀ t, Equiv.Perm ↥(P t), ∀ a ∈ K, ∀ b ∈ K, a ≠ b →
        ∀ t l, Disjoint (B a t (q t l)) (B b t (q t l))) := by
  obtain ⟨w,shape,par,_,f,p,safe⟩ := typedAssignment P d K A sep hd hm room even fit
  let bag (m : M) (t : T) (l : ↥(P t)) :=
    univ.image fun x : Fin (w m t l) => (f m ⟨t,l,x⟩ : V)
  let B (m : M) (t : T) (l : ↥(P t)) := bag m t ((p t m).symm l)
  have count (m : M) (t : T) (l : ↥(P t)) :
      (B m t l).card = w m t ((p t m).symm l) := by
    unfold B bag
    rw [card_image_of_injective,card_univ,Fintype.card_fin]
    intro x y h
    have eq := (f m).injective (Subtype.ext h)
    exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj eq).2)).2
  refine ⟨B,?_,?_,?_,?_,?_⟩
  · intro m t l
    rw [count]
    exact shape _ _ _
  · intro m t
    simp_rw [count]
    rw [Equiv.sum_comp (p t m).symm (w m t)]
    exact par m t
  · intro m x
    constructor
    · intro hx
      obtain ⟨⟨t,l,i⟩,hi⟩ := (f m).surjective ⟨x,hx⟩
      refine ⟨t,p t m l,?_⟩
      unfold B
      rw [Equiv.symm_apply_apply]
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
    · rintro ⟨t,l,hx⟩
      obtain ⟨i,_,hi⟩ := mem_image.mp hx
      exact hi ▸ (f m ⟨t,(p t m).symm l,i⟩).property
  · intro m t u l k x h1 h2
    obtain ⟨i,_,hi⟩ := mem_image.mp h1
    obtain ⟨j,_,hj⟩ := mem_image.mp h2
    have eq := (f m).injective (Subtype.ext (hi.trans hj.symm))
    let label (s : Slots P (w m)) : Σ t, ↥(P t) := ⟨s.1,p s.1 m s.2.1⟩
    simpa [label] using congrArg label eq
  · intro q a ha b hb ne t l
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hy
    exact safe a ha b hb ne ⟨t,(p t a).symm (q t l),i⟩
      ⟨t,(p t b).symm (q t l),j⟩ (by simp [physical]) (hi.trans hj.symm)
end Outputs

/-- A linear class cutoff suffices for both quota and permutation bounds. -/
theorem cutoff (k D d m numerator denominator : ℕ) (pos : 0 < denominator)
    (hd : d ≤ D) (active : numerator ≤ denominator * m)
    (large : denominator * (max 3 (2 * (k - 1)) * D) ≤ numerator) :
    3 * d ≤ m ∧ 2 * ((k - 1) * d) ≤ m := by
  have h := Nat.le_of_mul_le_mul_left (large.trans active) pos
  constructor
  · exact (Nat.mul_le_mul (le_max_left _ _) hd).trans h
  · rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul (le_max_right _ _) hd).trans h

section Stars
variable {M V W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- Given disjoint offered stars, fill the appropriate centre or leaf
for every active mark. No assumption on unused positions is needed. -/
theorem fillLine (K : Finset M) (Q : M → Finset V) (d : ℕ)
    (shape : ∀ a, Shape d (Q a).card)
    (dis : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint (Q a) (Q b))
    (offer : M → W → Prop)
    (full : ∀ a ∈ K, ∃ c, offer a c ∧ G.degree c = d)
    (leaf : d ≠ 2 → ∀ a ∈ K, ∃ c, offer a c ∧ G.degree c = 1)
    (sep : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∀ c e, offer a c → offer b e →
      Disjoint (insert c (G.neighborSet c)) (insert e (G.neighborSet e))) :
    ∃ c : {a // a ∈ K ∧ (Q a).Nonempty} → W,
      (∀ i, offer i.val (c i)) ∧
      ∃ f : ∀ i, ↥(G.neighborSet (c i)) ≃ ↥(Q i.val),
        (∀ i j, i ≠ j →
          Disjoint (insert (c i) (G.neighborSet (c i))) (insert (c j) (G.neighborSet (c j)))) ∧
        ∀ i j, i ≠ j → ∀ x y, (f i x : V) ≠ (f j y : V) := by
  let U := {a // a ∈ K ∧ (Q a).Nonempty}
  have chooseCenter (i : U) : ∃ c, offer i.val c ∧ G.degree c = (Q i.val).card := by
    rcases shape i.val with h | h | ⟨n,h⟩
    · exact False.elim ((card_pos.mpr i.property.2).ne' h)
    · rw [h]; exact full _ i.property.1
    · rw [h]; exact leaf n _ i.property.1
  choose c hc using chooseCenter
  let f (i : U) : ↥(G.neighborSet (c i)) ≃ ↥(Q i.val) :=
    Fintype.equivOfCardEq (by rw [G.card_neighborSet_eq_degree,Fintype.card_coe,(hc i).2])
  refine ⟨c,fun i => (hc i).1,f,?_,?_⟩
  · intro i j ne
    exact sep _ i.property.1 _ j.property.1 (fun h => ne (Subtype.ext h)) _ _ (hc i).1 (hc j).1
  · intro i j ne x y eq
    exact disjoint_left.mp (dis _ i.property.1 _ j.property.1 (fun h => ne (Subtype.ext h)))
      (f i x).property (eq.symm ▸ (f j y).property)
end Stars
end SharedLines
