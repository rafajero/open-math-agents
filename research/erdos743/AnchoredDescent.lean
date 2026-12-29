import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum

/- Anchored Hall matchings and descent for isolated collisions.
   Rafael Jerônimo de Lima e Silva (@rafajero) and Codex.
   Motivated by the reduction of @MonMothma1ABY (#389073) of the
   low-degree question of @kkvirani (#383006). The tight set argument
   builds on PairDescent by the same research project.
   These auxiliary theorems require realizable edge sets and a residual
   matching. They do not construct the embeddings for general trees. -/
namespace XSPIN01
open Finset
variable {I E : Type} [DecidableEq I] [DecidableEq E]

def HallOn (K : I → Finset E) (S : Finset I) : Prop :=
  ∀ X ⊆ S, X.card ≤ (X.biUnion K).card

def residual (L : I → Finset E) (f : I → E) (B : Finset I) (i : I) :=
  L i \ B.image f

theorem largestTight {K : I → Finset E} {S : Finset I} (h : HallOn K S) :
    ∃ T ⊆ S, (T.biUnion K).card = T.card ∧
    ∀ X ⊆ S, (X.biUnion K).card = X.card → X ⊆ T := by
  let F := S.powerset.filter fun X => (X.biUnion K).card = X.card
  have hn : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨T,ht,hm⟩ := exists_max_image F Finset.card hn
  obtain ⟨ts,te⟩ := mem_filter.mp ht
  have st := mem_powerset.mp ts
  refine ⟨T,st,te,?_⟩
  intro X xs xe
  have su := union_subset xs st
  have hi := h (X ∩ T) (inter_subset_left.trans xs)
  have hu := h (X ∪ T) su
  have sub : (X ∩ T).biUnion K ⊆ X.biUnion K ∩ T.biUnion K :=
    subset_inter (biUnion_subset_biUnion_of_subset_left K inter_subset_left)
      (biUnion_subset_biUnion_of_subset_left K inter_subset_right)
  have a := card_le_card sub
  have b := card_union_add_card_inter X T
  have c := card_union_add_card_inter (X.biUnion K) (T.biUnion K)
  have he : ((X ∪ T).biUnion K).card = (X ∪ T).card := by
    rw [union_biUnion] at hu ⊢
    omega
  have size := hm (X ∪ T) (mem_filter.mpr ⟨mem_powerset.mpr su,he⟩)
  exact union_eq_right.mp (eq_of_subset_of_card_le subset_union_right size).symm

theorem extend {K : I → Finset E} {S T : Finset I} {i : I} {y : E}
    (h : HallOn K S) (big : ∀ X ⊆ S, (X.biUnion K).card = X.card → X ⊆ T)
    (hy : y ∈ K i) (out : y ∉ T.biUnion K) : HallOn K (insert i S) := by
  intro X hx
  by_cases hi : i ∈ X
  · have sub : X.erase i ⊆ S := by
      intro j hj
      exact (mem_insert.mp (hx (mem_of_mem_erase hj))).resolve_left (ne_of_mem_erase hj)
    have le := h _ sub
    have a := card_erase_add_one hi
    have m := biUnion_subset_biUnion_of_subset_left K (erase_subset i X)
    have b := card_le_card m
    by_cases eq : ((X.erase i).biUnion K).card = (X.erase i).card
    · have lt : ((X.erase i).biUnion K).card < (X.biUnion K).card := by
        apply card_lt_card
        refine ⟨m, fun back => out ?_⟩
        exact biUnion_subset_biUnion_of_subset_left K (big _ sub eq)
          (back (mem_biUnion.mpr ⟨i,hi,hy⟩))
      omega
    · omega
  · apply h
    intro j hj
    exact (mem_insert.mp (hx hj)).resolve_left (fun e => hi (e ▸ hj))

theorem chooseOn {K : I → Finset E} {S : Finset I} (h : HallOn K S) :
    ∃ g : ↥S → E, Function.Injective g ∧ ∀ i : ↥S, g i ∈ K i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun i : ↥S => K i)).mp
  intro X
  have m := h (X.image Subtype.val) (by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property)
  rw [card_image_of_injective _ Subtype.val_injective, image_biUnion] at m
  exact m

variable (L : I → Finset E) (f : I → E) (U : Finset I)

def Feasible (B : Finset I) : Prop :=
  HallOn (residual L f B) (U \ B)

theorem prune {B : Finset I} {i : I}
    (step : HallOn (residual L f B) (insert i (U \ B))) :
    Feasible L f U (B.erase i) := by
  intro X hx
  have sub : X ⊆ insert i (U \ B) := by
    intro j hj
    have := hx hj
    simp only [mem_insert,mem_sdiff,mem_erase] at *
    grind
  refine (step X sub).trans (card_le_card ?_)
  intro e he
  obtain ⟨j,hj,hv⟩ := mem_biUnion.mp he
  obtain ⟨p,q⟩ := mem_sdiff.mp hv
  exact mem_biUnion.mpr ⟨j,hj,mem_sdiff.mpr ⟨p,fun u => q (image_mono f (erase_subset i B) u)⟩⟩

/-- A smallest feasible frozen set gives a sharp certificate, even after losses. -/
theorem certificate {B : Finset I} (bu : B ⊆ U) (h : Feasible L f U B)
    (minimal : ∀ i ∈ B, ¬ Feasible L f U (B.erase i)) :
    ∃ X ⊆ U, B ⊆ X ∧ (X.biUnion L).card + B.card ≤ X.card + (B.image f).card := by
  obtain ⟨T,ht,te,big⟩ := largestTight h
  have sub : (T ∪ B).biUnion L ⊆ T.biUnion (residual L f B) ∪ B.image f := by
    intro e he
    obtain ⟨i,hi,ei⟩ := mem_biUnion.mp he
    by_cases eb : e ∈ B.image f
    · exact mem_union_right _ eb
    have ri : e ∈ residual L f B i := mem_sdiff.mpr ⟨ei,eb⟩
    apply mem_union_left
    rcases mem_union.mp hi with t | b
    · exact mem_biUnion.mpr ⟨i,t,ri⟩
    by_contra out
    exact minimal i b (prune L f U (extend h big ri out))
  have d : Disjoint T B := disjoint_left.mpr fun _ t b => (mem_sdiff.mp (ht t)).2 b
  refine ⟨T ∪ B, union_subset (ht.trans sdiff_subset) bu, subset_union_right, ?_⟩
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint d]
  omega

theorem realize {B : Finset I} (h : Feasible L f U B)
    (legal : ∀ i ∈ B, f i ∈ L i) :
    ∃ g : I → E, (∀ i ∈ U, g i ∈ L i) ∧
      ∀ i ∈ U, ∀ j ∈ U, i ≠ j → g i = g j → i ∈ B ∧ j ∈ B ∧ g i = f i ∧ g j = f j := by
  obtain ⟨a,inj,ok⟩ := chooseOn h
  let g := fun i => if hi : i ∈ U \ B then a ⟨i,hi⟩ else f i
  have fixed (i) (hi : i ∈ B) : g i = f i := by simp [g, hi]
  have free (i) (hi : i ∈ U \ B) : g i = a ⟨i,hi⟩ := dif_pos hi
  have unique (i) (hi : i ∈ U) (j) (hj : j ∈ U) (ne : i ≠ j) (eq : g i = g j) :
      i ∈ B := by
    by_contra ib
    have si := mem_sdiff.mpr ⟨hi,ib⟩
    rw [free i si] at eq
    by_cases jb : j ∈ B
    · rw [fixed j jb] at eq
      exact (mem_sdiff.mp (ok ⟨i,si⟩)).2 (mem_image.mpr ⟨j,jb,eq.symm⟩)
    · rw [free j (mem_sdiff.mpr ⟨hj,jb⟩)] at eq
      exact ne (congrArg Subtype.val (inj eq))
  refine ⟨g,?_,?_⟩
  · intro i hi
    by_cases ib : i ∈ B
    · rw [fixed i ib]
      exact legal i ib
    have si := mem_sdiff.mpr ⟨hi,ib⟩
    rw [free i si]
    exact (mem_sdiff.mp (ok ⟨i,si⟩)).1
  · intro i hi j hj ne eq
    have ib := unique i hi j hj ne eq
    have jb := unique j hj i hi ne.symm eq.symm
    exact ⟨ib,jb,fixed _ ib,fixed _ jb⟩

/-- A subfamily of the original anchors preserves every surviving collision,
    and its excess is the global Hall deficiency, witnessed on a cut. -/
theorem anchored {A : Finset I} (au : A ⊆ U)
    (legal : ∀ i ∈ A, f i ∈ L i) (start : Feasible L f U A) :
    ∃ B ⊆ A, ∃ g : I → E, (∀ i ∈ U, g i ∈ L i) ∧
      (∀ i ∈ U, ∀ j ∈ U, i ≠ j → g i = g j → i ∈ B ∧ j ∈ B ∧ g i = f i ∧ g j = f j) ∧
      (∀ X ⊆ U, X.card + (B.image f).card ≤ (X.biUnion L).card + B.card) ∧
      ∃ X ⊆ U, B ⊆ X ∧ X.card + (B.image f).card = (X.biUnion L).card + B.card := by
  classical
  let F := A.powerset.filter (Feasible L f U)
  obtain ⟨B,hb,hm⟩ := exists_min_image F Finset.card
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,start⟩⟩
  obtain ⟨ba,fe⟩ := mem_filter.mp hb
  have sub := mem_powerset.mp ba
  have minB : ∀ i ∈ B, ¬ Feasible L f U (B.erase i) := by
    intro i hi he
    have le := hm _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset i B).trans sub),he⟩)
    exact (not_lt_of_ge le) (card_erase_lt_of_mem hi)
  obtain ⟨T,tu,bt,eq⟩ := certificate L f U (sub.trans au) fe minB
  obtain ⟨g,hg,no⟩ := realize L f U fe (fun i hi => legal i (sub hi))
  have bound (X : Finset I) (xu : X ⊆ U) :
      X.card + (B.image f).card ≤ (X.biUnion L).card + B.card := by
    have a := fe (X \ B) (sdiff_subset_sdiff xu Subset.rfl)
    have inc : (X \ B).biUnion (residual L f B) ∪ B.image f ⊆
        X.biUnion L ∪ (B \ X).image f := by
      intro e he
      rcases mem_union.mp he with h | h
      · obtain ⟨i,hi,ei⟩ := mem_biUnion.mp h
        exact mem_union_left _ (mem_biUnion.mpr ⟨i,(mem_sdiff.mp hi).1,(mem_sdiff.mp ei).1⟩)
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      by_cases ix : i ∈ X
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i,ix,legal i (sub hi)⟩)
      exact mem_union_right _ (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hi,ix⟩,rfl⟩)
    have dis : Disjoint ((X \ B).biUnion (residual L f B)) (B.image f) := by
      apply disjoint_left.mpr
      intro e he eb
      obtain ⟨i,_,ei⟩ := mem_biUnion.mp he
      exact (mem_sdiff.mp ei).2 eb
    have d := (card_le_card inc).trans (card_union_le _ _)
    rw [card_union_of_disjoint dis] at d
    have c := card_sdiff_add_card_inter B X
    rw [inter_comm] at c
    have k := card_sdiff_add_card_inter X B
    have z : ((B \ X).image f).card ≤ (B \ X).card := card_image_le
    omega
  exact ⟨B,sub,g,hg,no,bound,T,tu,bt,le_antisymm (bound T tu) eq⟩

theorem drop {A : Finset I} (au : A ⊆ U)
    (legal : ∀ i ∈ A, f i ∈ L i) (start : Feasible L f U A)
    (gap : ∀ X ⊆ U, A ⊆ X → X.card + (A.image f).card < (X.biUnion L).card + A.card) :
    ∃ g : I → E, (∀ i ∈ U, g i ∈ L i) ∧ ∃ r ∈ A,
      ∀ i ∈ U, ∀ j ∈ U, i ≠ j → g i = g j →
        i ∈ A ∧ j ∈ A ∧ i ≠ r ∧ j ≠ r ∧ g i = f i ∧ g j = f j := by
  obtain ⟨B,ba,g,ok,no,_,X,xu,bx,eq⟩ := anchored L f U au legal start
  have ab : ¬ A ⊆ B := by
    intro le
    have e := Subset.antisymm le ba
    subst B
    exact (gap X xu bx).ne eq
  obtain ⟨r,ra,rb⟩ := not_subset.mp ab
  refine ⟨g,ok,r,ra,?_⟩
  intro i hi j hj ne same
  obtain ⟨bi,bj,gi,gj⟩ := no i hi j hj ne same
  exact ⟨ba bi,ba bj,fun e => rb (e ▸ bi),fun e => rb (e ▸ bj),gi,gj⟩

theorem seed {A : Finset I} (q : I → E)
    (ok : ∀ i ∈ U \ A, q i ∈ L i)
    (distinct : ∀ i ∈ U \ A, ∀ j ∈ U \ A, q i = q j → i = j)
    (avoid : ∀ i ∈ U \ A, q i ∉ A.image f) : Feasible L f U A := by
  intro X hx
  apply card_le_card_of_injOn q
  · intro i hi
    exact mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨ok i (hx hi),avoid i (hx hi)⟩⟩
  · intro i hi j hj eq
    exact distinct i (hx hi) j (hx hj) eq

def affected (U : Finset I) (F : I → Set E) : Set I :=
  {i | i ∈ U ∧ ∃ j ∈ U, i ≠ j ∧ ∃ e, e ∈ F i ∧ e ∈ F j}

theorem physical {A : Finset I} (au : A ⊆ U)
    (legal : ∀ i ∈ A, f i ∈ L i) (start : Feasible L f U A)
    (gap : ∀ X ⊆ U, A ⊆ X → X.card + (A.image f).card < (X.biUnion L).card + A.card)
    (F : I → E → Set E) (core : I → Set E)
    (apart : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ e ∈ core i, e ∉ core j)
    (fresh : ∀ i ∈ U, ∀ e ∈ L i, ∀ j ∈ U, e ∉ core j)
    (inside : ∀ i ∈ U, ∀ x ∈ L i, ∀ e ∈ F i x, e = x ∨ e ∈ core i)
    (color : I → Bool)
    (old : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → f i = f j → color i ≠ color j) :
    ∃ g : I → E, (∀ i ∈ U, g i ∈ L i) ∧
      affected U (fun i => F i (g i)) ⊂ (↑A : Set I) ∧
      ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ e ∈ F i (g i), e ∈ F j (g j) →
        e = f i ∧ e = f j ∧ color i ≠ color j := by
  obtain ⟨g,ok,r,ra,h⟩ := drop L f U au legal start gap
  have shared (i) (hi : i ∈ U) (j) (hj : j ∈ U) (ne : i ≠ j)
      (e) (ei : e ∈ F i (g i)) (ej : e ∈ F j (g j)) :
      e = g i ∧ e = g j := by
    rcases inside i hi _ (ok i hi) e ei with a|a <;>
      rcases inside j hj _ (ok j hj) e ej with b|b
    · exact ⟨a,b⟩
    · exact (fresh i hi _ (ok i hi) j hj (a ▸ b)).elim
    · exact (fresh j hj _ (ok j hj) i hi (b ▸ a)).elim
    · exact (apart i hi j hj ne e a b).elim
  have safe (i) (ii : i ∈ affected U (fun i => F i (g i))) : i ∈ A ∧ i ≠ r := by
    obtain ⟨hi,j,hj,ne,e,ei,ej⟩ := ii
    obtain ⟨a,b⟩ := shared i hi j hj ne e ei ej
    have z := h i hi j hj ne (a.symm.trans b)
    exact ⟨z.1,z.2.2.1⟩
  refine ⟨g,ok,⟨fun i hi => (safe i hi).1,fun back => (safe r (back ra)).2 rfl⟩,?_⟩
  intro i hi j hj ne e ei ej
  obtain ⟨a,b⟩ := shared i hi j hj ne e ei ej
  obtain ⟨ia,ja,_,_,gi,gj⟩ := h i hi j hj ne (a.symm.trans b)
  exact ⟨a.trans gi,b.trans gj,old i ia j ja ne ((a.trans gi).symm.trans (b.trans gj))⟩

end XSPIN01

namespace SP10
open Finset XSPIN01
variable {I E : Type} [DecidableEq I] [DecidableEq E]
variable (L : I → Finset E) (f : I → E) (U : Finset I)

/-- D contains the original protected pairs. Removed anchors need not remain legal. -/
theorem relative {A : Finset I} {D : Finset I} (da : (↑D : Set I) ⊂ (↑A : Set I))
    (legal : ∀ i ∈ D, f i ∈ L i) (start : Feasible L f U D)
    (F : I → E → Set E) (core : I → Set E)
    (apart : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ e ∈ core i, e ∉ core j)
    (fresh : ∀ i ∈ U, ∀ e ∈ L i, ∀ j ∈ U, e ∉ core j)
    (inside : ∀ i ∈ U, ∀ x ∈ L i, ∀ e ∈ F i x, e = x ∨ e ∈ core i)
    (color : I → Bool)
    (old : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → f i = f j → color i ≠ color j) :
    ∃ g : I → E, (∀ i ∈ U, g i ∈ L i) ∧
      affected U (fun i => F i (g i)) ⊂ (↑A : Set I) ∧
      ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ e ∈ F i (g i), e ∈ F j (g j) →
        e = f i ∧ e = f j ∧ color i ≠ color j := by
  obtain ⟨g,ok,h⟩ := realize L f U start legal
  have shared (i) (hi : i ∈ U) (j) (hj : j ∈ U) (ne : i ≠ j)
      (e) (ei : e ∈ F i (g i)) (ej : e ∈ F j (g j)) :
      e = g i ∧ e = g j := by
    rcases inside i hi _ (ok i hi) e ei with a|a <;>
      rcases inside j hj _ (ok j hj) e ej with b|b
    · exact ⟨a,b⟩
    · exact (fresh i hi _ (ok i hi) j hj (a ▸ b)).elim
    · exact (fresh j hj _ (ok j hj) i hi (b ▸ a)).elim
    · exact (apart i hi j hj ne e a b).elim
  have sub : affected U (fun i => F i (g i)) ⊆ (↑D : Set I) := by
    rintro i ⟨hi,j,hj,ne,e,ei,ej⟩
    obtain ⟨a,b⟩ := shared i hi j hj ne e ei ej
    exact (h i hi j hj ne (a.symm.trans b)).1
  refine ⟨g,ok,⟨sub.trans da.1,fun back => da.2 (back.trans sub)⟩,?_⟩
  intro i hi j hj ne e ei ej
  obtain ⟨a,b⟩ := shared i hi j hj ne e ei ej
  obtain ⟨ia,ja,gi,gj⟩ := h i hi j hj ne (a.symm.trans b)
  exact ⟨a.trans gi,b.trans gj,old i ia j ja ne ((a.trans gi).symm.trans (b.trans gj))⟩

/-- An exit from the largest remaining tight set suffices. -/
theorem unlock {D : Finset I} {i : I} (iu : i ∈ U) (id : i ∉ D)
    (h : HallOn (residual L f D) ((U \ D).erase i))
    (escape : ∀ T ⊆ (U \ D).erase i, (T.biUnion (residual L f D)).card = T.card →
      ∃ y ∈ residual L f D i, y ∉ T.biUnion (residual L f D)) :
    Feasible L f U D := by
  obtain ⟨T,ht,eq,big⟩ := largestTight h
  obtain ⟨y,hy,out⟩ := escape T ht eq
  have step := extend h big hy out
  rw [insert_erase (mem_sdiff.mpr ⟨iu,id⟩)] at step
  exact step

/-- Failure to insert one more row is witnessed on a tight cut of other rows. -/
theorem obstruction {D : Finset I} {i : I} (iu : i ∈ U) (id : i ∉ D)
    (h : HallOn (residual L f D) ((U \ D).erase i))
    (bad : ¬ Feasible L f U D) :
    ∃ T ⊆ (U \ D).erase i, (T.biUnion (residual L f D)).card = T.card ∧
      residual L f D i ⊆ T.biUnion (residual L f D) := by
  by_contra no
  apply bad
  apply unlock L f U iu id h
  intro T ht eq
  exact not_subset.mp (fun sub => no ⟨T,ht,eq,sub⟩)

/-- If the rows other than i already match and j has a fresh option,
shift j there and give its former option to i. No old anchor can be spent. -/
theorem transfer {D : Finset I} {i j : I} {v : E}
    (q : I → E) (hj : j ∈ (U \ D).erase i)
    (good : ∀ k ∈ (U \ D).erase i, q k ∈ residual L f D k)
    (inj : ∀ a ∈ (U \ D).erase i, ∀ b ∈ (U \ D).erase i, q a = q b → a = b)
    (use : q j ∈ residual L f D i) (new : v ∈ residual L f D j)
    (free : ∀ k ∈ (U \ D).erase i, q k ≠ v) :
    Feasible L f U D := by
  let g := fun k => if k = i then q j else if k = j then v else q k
  have ji := (mem_erase.mp hj).1
  have ok (k) (hk : k ∈ U \ D) : g k ∈ residual L f D k := by
    by_cases ki : k = i
    · subst k
      simpa [g] using use
    by_cases kj : k = j
    · subst k
      simpa [g,ji] using new
    simpa [g,ki,kj] using good k (mem_erase.mpr ⟨ki,hk⟩)
  refine seed L f U g (fun k hk => (mem_sdiff.mp (ok k hk)).1) ?_
    (fun k hk => (mem_sdiff.mp (ok k hk)).2)
  intro a ha b hb eq
  have ea : a ≠ i → a ∈ (U \ D).erase i := fun h => mem_erase.mpr ⟨h,ha⟩
  have eb : b ≠ i → b ∈ (U \ D).erase i := fun h => mem_erase.mpr ⟨h,hb⟩
  unfold g at eq
  split_ifs at eq <;> grind

/-- If an anchor can be released while its old resource remains protected,
the strict cut hypothesis of XSPIN01.physical follows. -/
theorem gap {A : Finset I} {i : I} (hi : i ∈ A)
    (same : (A.erase i).image f = A.image f)
    (step : Feasible L f U (A.erase i))
    (legal : ∀ j ∈ A.erase i, f j ∈ L j) :
    ∀ X ⊆ U, A ⊆ X → X.card + (A.image f).card < (X.biUnion L).card + A.card := by
  intro X xu ax
  let B := A.erase i
  have bx : B ⊆ X := (erase_subset _ _).trans ax
  have lt : B.card < A.card := card_erase_lt_of_mem hi
  have bound := step (X \ B) (sdiff_subset_sdiff xu (Subset.rfl : B ⊆ B))
  have sub : (X \ B).biUnion (residual L f B) ∪ B.image f ⊆ X.biUnion L := by
    intro e he
    rcases mem_union.mp he with h|h
    · obtain ⟨j,hj,k⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨j,(mem_sdiff.mp hj).1,(mem_sdiff.mp k).1⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_biUnion.mpr ⟨j,bx hj,legal j hj⟩
  have dis : Disjoint ((X \ B).biUnion (residual L f B)) (B.image f) := by
    apply disjoint_left.mpr
    intro e he m
    obtain ⟨_,_,h⟩ := mem_biUnion.mp he
    exact (mem_sdiff.mp h).2 m
  have le := card_le_card sub
  rw [card_union_of_disjoint dis,show B.image f = A.image f from same] at le
  have card := card_sdiff_add_card_eq_card bx
  change (X \ B).card ≤ ((X \ B).biUnion (residual L f B)).card at bound
  omega

end SP10
