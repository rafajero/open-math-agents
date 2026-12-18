import Mathlib

/-!
# Masked assignments, prescribed entries and simultaneous load bounds

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, Erdős 743.
Partial results. The forbidden matrix is fixed before counting. A switch
permutes auxiliary lists, not the vertices of a completed packing.
Uses Mathlib's permutation support and closure results (Hughes, Dillies,
Anderson, Pechersky) and the classical switching method.
-/

namespace E743.Switchings
open Equiv Equiv.Perm Finset
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
/-- Extension supported on the union, with designated sites frozen. -/
theorem extendMarks {J : Type} [Finite J] (f g : J → I)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (D : Set I) (agree : ∀ j, f j ∈ D ∨ g j ∈ D → f j = g j) :
    ∃ σ : Perm I, (∀ j, σ (f j) = g j) ∧
      (∀ x ∈ D, σ x = x) ∧ ∀ x, x ∉ Set.range f ∪ Set.range g → σ x = x := by
  classical
  let B := Set.range f ∪ Set.range g
  let u : J → B := fun j => ⟨f j,Or.inl ⟨j,rfl⟩⟩
  let v : J → B := fun j => ⟨g j,Or.inr ⟨j,rfl⟩⟩
  obtain ⟨e,he⟩ := exists_extending_pair u v
    (fun _ _ h => hf (congrArg Subtype.val h)) (fun _ _ h => hg (congrArg Subtype.val h))
  let σ := e.extendDomain (Equiv.refl B)
  have app (j : J) : σ (f j) = g j := by
    have h := e.extendDomain_apply_image (Equiv.refl B) (u j)
    rw [he] at h
    exact h
  have out (x : I) (h : x ∉ B) : σ x = x :=
    e.extendDomain_apply_not_subtype (Equiv.refl B) h
  refine ⟨σ,app,?_,out⟩
  intro x hx
  by_cases h : x ∈ B
  · rcases h with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact (app j).trans (agree j (.inl hx)).symm
    · rw [← agree j (.inr hx)]
      exact (app j).trans (agree j (.inr hx)).symm
  exact out x h

/-- Stability under a full cycle and a coprime swap, with both directions
of the generators required on the whole state space. -/
theorem blockStable (P : Perm I → Prop) (c : Perm I) (x : I) (n : ℕ)
    (cop : Nat.Coprime n (Fintype.card I)) (cyc : IsCycle c) (full : c.support = univ)
    (rot : ∀ σ, P (σ * c) ↔ P σ)
    (step : ∀ σ, P (σ * swap x ((c ^ n) x)) ↔ P σ) :
    ∀ τ σ, P (σ * τ) ↔ P σ := by
  intro τ
  have h : τ ∈ Subgroup.closure ({c,swap x ((c ^ n) x)} : Set (Perm I)) := by
    rw [closure_cycle_coprime_swap cop cyc full x]
    trivial
  induction h using Subgroup.closure_induction with
  | mem a ha =>
    rcases ha with rfl | ha
    · exact rot
    · rw [Set.mem_singleton_iff] at ha
      exact ha.symm ▸ step
  | one => simp
  | mul a b _ _ ha hb =>
    intro σ
    rw [← mul_assoc,hb,ha]
  | inv a _ ha =>
    intro σ
    simpa using (ha (σ * a⁻¹)).symm

/-- Support descent on the relative permutation, independently of a mask. -/
theorem fixMark (π : Perm I) (x : I) (h : π x ≠ x) :
    let ρ := swap x (π x) * π
    ρ x = x ∧ (∀ y, π y = y → ρ y = y) ∧ ρ.support.card < π.support.card := by
  refine ⟨by simp,?_,card_support_swap_mul h⟩
  intro y hy
  by_contra bad
  exact (mem_support.mp (mem_support_swap_mul_imp_mem_support_ne
    (mem_support.mpr bad)).1) hy

variable (B : I → Finset I)
def legal (σ : Perm I) : Prop := ∀ i, σ i ∉ B i
def choices (σ : Perm I) (F : Finset I) (i : I) : Finset I :=
  univ.filter fun h => h ∉ F ∧ σ h ∉ B i ∧ σ i ∉ B h

theorem plenty (a b d : ℕ) (row : ∀ i, (B i).card ≤ a)
    (col : ∀ j, (univ.filter fun i => j ∈ B i).card ≤ b)
    (room : d+a+b ≤ Fintype.card I) (σ : Perm I) (F : Finset I) (i : I) :
    d-F.card ≤ (choices B σ F i).card := by
  let X := univ.filter fun h => σ h ∈ B i
  let Y := univ.filter fun h => σ i ∈ B h
  have hx : X.card ≤ a :=
    (card_le_card_of_injOn σ (fun _ h => (mem_filter.mp h).2)
      (σ.injective.injOn)).trans (row i)
  have hy : Y.card ≤ b := col _
  have sub : univ ⊆ choices B σ F i ∪ F ∪ X ∪ Y := by
    intro h _
    simp only [mem_union,choices,mem_filter,mem_univ,true_and,X,Y]
    tauto
  have q := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ] at q
  have q' := card_union_le (choices B σ F i ∪ F) X
  have q'' := card_union_le (choices B σ F i) F
  omega

theorem allowed {σ : Perm I} {F : Finset I} {i h : I} (ok : legal B σ)
    (ch : h ∈ choices B σ F i) : legal B (σ * swap i h) := by
  obtain ⟨_,_,u,v⟩ := mem_filter.mp ch
  intro j
  by_cases e : j = i
  · simpa [e] using u
  by_cases f : j = h
  · subst j
    simpa using v
  simpa [swap_apply_of_ne_of_ne e f] using ok j

/-- Minimize the number of forbidden entries, preserving all fixed rows.
This gives existence even before defining a uniform distribution. -/
theorem complete (a b d : ℕ) (row : ∀ i, (B i).card ≤ a)
    (col : ∀ j, (univ.filter fun i => j ∈ B i).card ≤ b)
    (room : d+a+b ≤ Fintype.card I) (F : Finset I) (gap : F.card < d)
    (π : Perm I) (ok : ∀ i ∈ F, π i ∉ B i) :
    ∃ σ : Perm I, legal B σ ∧ ∀ i ∈ F, σ i = π i := by
  classical
  let W := univ.filter fun σ : Perm I => ∀ i ∈ F, σ i = π i
  let bad := fun σ : Perm I => univ.filter fun i => σ i ∈ B i
  obtain ⟨σ,hσ,minimal⟩ := exists_min_image W (fun σ => (bad σ).card)
    ⟨π,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩
  have fixed := (mem_filter.mp hσ).2
  refine ⟨σ,?_,fixed⟩
  intro i hi
  have fi : i ∉ F := fun h => ok i h (fixed i h ▸ hi)
  obtain ⟨h,hc⟩ := card_pos.mp (lt_of_lt_of_le (Nat.sub_pos_of_lt gap)
    (plenty B a b d row col room σ F i))
  obtain ⟨_,fh,sh,si⟩ := mem_filter.mp hc
  have hw : σ * swap i h ∈ W := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j hj
    rw [mul_apply,swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hj fi)
      (ne_of_mem_of_not_mem hj fh),fixed j hj]
  have sub : bad (σ * swap i h) ⊂ bad σ := by
    constructor
    · intro j hj
      obtain ⟨u,v⟩ := mem_filter.mp hj
      rw [mul_apply,swap_apply_def] at v
      split_ifs at v with e f
      · subst j; exact (sh v).elim
      · subst j; exact (si v).elim
      exact mem_filter.mpr ⟨u,v⟩
    · intro h'
      have v := (mem_filter.mp (h' (show i ∈ bad σ from mem_filter.mpr ⟨mem_univ _,hi⟩))).2
      exact sh (by simpa using v)
  exact (not_lt_of_ge (minimal _ hw)) (card_lt_card sub)


/-- An assignment carries both ordinary sites and any precomputed choices
of windows. H i gives the lists causing a specified hit in row i. -/
noncomputable def boards (H : I → Finset I) (F : Finset I) : Finset (Perm I) := by
  classical
  exact univ.filter fun σ => legal B σ ∧ ∀ i ∈ F, σ i ∈ H i

theorem mem_boards (H : I → Finset I) (F : Finset I) (σ : Perm I) :
    σ ∈ boards B H F ↔ legal B σ ∧ ∀ i ∈ F, σ i ∈ H i := by
  classical
  simp [boards]

/-- Switch at i and retain the old value j as a tag. The switched
permutation recovers the other row by inverse evaluation at j. -/
def tag (i : I) (p : (_ : Perm I) × I) : Perm I × I :=
  (p.1 * swap i p.2,p.1 i)

omit [Fintype I] in
theorem tag_injective (i : I) : Function.Injective (tag i) := by
  let undo := fun q : Perm I × I =>
    let h := q.1.symm q.2
    (⟨q.1 * swap i h,h⟩ : (_ : Perm I) × I)
  suffices Function.LeftInverse undo (tag i) from this.injective
  rintro ⟨σ,h⟩
  have e : (σ * swap i h).symm (σ i) = h := by
    apply (σ * swap i h).injective
    simp
  simp [undo,tag,e,mul_assoc]

theorem oneStep (a b d : ℕ) (row : ∀ i, (B i).card ≤ a)
    (col : ∀ j, (univ.filter fun i => j ∈ B i).card ≤ b)
    (room : d+a+b ≤ Fintype.card I) (H : I → Finset I) (F : Finset I)
    (i : I) (fi : i ∉ F) :
    (boards B H (insert i F)).card * (d-F.card) ≤
    (boards B H F).card * (H i).card := by
  classical
  let W := boards B H (insert i F)
  have sub : Set.MapsTo (tag i) ↑(W.sigma fun σ => choices B σ F i)
      ↑(boards B H F ×ˢ H i) := by
    rintro ⟨σ,h⟩ hp
    obtain ⟨hw,ch⟩ := mem_sigma.mp hp
    obtain ⟨ok,marked⟩ := (mem_boards B H _ σ).mp hw
    refine mem_product.mpr ⟨(mem_boards B H F _).mpr
      ⟨allowed B ok ch,?_⟩,marked i (mem_insert_self _ _)⟩
    intro j hj
    have fh := (mem_filter.mp ch).2.1
    change (σ * swap i h) j ∈ H j
    rw [mul_apply,swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hj fi)
      (ne_of_mem_of_not_mem hj fh)]
    exact marked j (mem_insert_of_mem hj)
  have inj := card_le_card_of_injOn _ sub (tag_injective i).injOn
  rw [card_sigma,card_product] at inj
  apply le_trans _ inj
  simpa only [sum_const,smul_eq_mul,W] using
    (sum_le_sum (s := W) (fun σ _ => plenty B a b d row col room σ F i))

end E743.Switchings



/-! Excess tickets for Hall and simultaneous intersection control.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
The single-omission step is adapted from E743.Masks.allocate (BF05).
The probability of each bad event is a separate input. -/
namespace E743.Surplus
open Finset
variable {I V C : Type} [DecidableEq V] [DecidableEq C]

/-- A site requests either a mask omitting one specified coordinate, or any
mask. Supply counts slots with multiplicities by giving copies distinct IDs. -/
theorem allocate [Fintype I] (req : I → Option C) (pool : Finset V)
    (mask : V → Finset C) (size : Fintype.card I ≤ pool.card)
    (bound : ∀ S : Finset C, S.Nonempty →
      (univ.filter fun i => ∃ a ∈ S, req i = some a).card +
      (pool.filter fun v => S ⊆ mask v).card ≤ pool.card) :
    ∃ f : I → V, Function.Injective f ∧
      ∀ i, f i ∈ pool ∧ ∀ a, req i = some a → a ∉ mask (f i) := by
  classical
  let A := fun i => pool.filter fun v => ∀ a, req i = some a → a ∉ mask v
  have hall : ∀ t : Finset I, t.card ≤ (t.biUnion A).card := by
    intro t
    by_cases hn : ∃ i ∈ t, req i = none
    · obtain ⟨i,hi,h⟩ := hn
      have sub : pool ⊆ t.biUnion A := by
        intro v hv
        exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hv,by simp [h]⟩⟩
      exact le_trans (card_le_univ _) (size.trans (card_le_card sub))
    by_cases he : t = ∅
    · simp [he]
    let S := t.biUnion fun i => (req i).toFinset
    have ht : t ⊆ univ.filter fun i => ∃ a ∈ S, req i = some a := by
      intro i hi
      cases hr : req i with
      | none => exact False.elim (hn ⟨i,hi,hr⟩)
      | some a =>
        exact mem_filter.mpr ⟨mem_univ _,a,mem_biUnion.mpr ⟨i,hi,by simp [hr]⟩,hr⟩
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
    obtain ⟨a,ha,_⟩ := (mem_filter.mp (ht hi)).2
    have sub : pool ⊆ t.biUnion A ∪ pool.filter (fun v => S ⊆ mask v) := by
      intro v hv
      by_cases h : S ⊆ mask v
      · exact mem_union_right _ (mem_filter.mpr ⟨hv,h⟩)
      obtain ⟨b,hb,hv'⟩ := not_subset.mp h
      obtain ⟨j,hj,hb'⟩ := mem_biUnion.mp hb
      have eq : req j = some b := by simpa [eq_comm] using hb'
      refine mem_union_left _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hv,?_⟩⟩)
      intro c hc
      rwa [Option.some.inj (hc.symm.trans eq)]
    have h := bound S ⟨a,ha⟩
    have s := (card_le_card sub).trans (card_union_le _ _)
    have l := card_le_card ht
    omega
  obtain ⟨f,hf,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨f,hf,fun i => mem_filter.mp (h i)⟩

theorem discard [Fintype I] (f : I → V) (inj : Function.Injective f)
    (pool : Finset V) (ok : ∀ i, f i ∈ pool) (p : V → Prop) [DecidablePred p] :
    (univ.filter fun i => p (f i)).card ≤ (pool.filter p).card ∧
    (pool.filter p).card ≤ (univ.filter fun i => p (f i)).card +
      (pool.card - Fintype.card I) := by
  classical
  let T := univ.image f
  have sub : T ⊆ pool := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ok i
  have e : T.filter p = (univ.filter fun i => p (f i)).image f := by
    ext v
    simp only [T,mem_filter,mem_image,mem_univ,true_and]
    grind
  have cover : pool.filter p ⊆ T.filter p ∪ (pool \ T) := by
    intro v hv
    obtain ⟨a,b⟩ := mem_filter.mp hv
    by_cases j : v ∈ T
    · exact mem_union_left _ (mem_filter.mpr ⟨j,b⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨a,j⟩)
  have h := (card_le_card cover).trans (card_union_le ..)
  have l := card_le_card (filter_subset_filter p sub)
  have t : T.card = Fintype.card I := (card_image_of_injective _ inj).trans card_univ
  rw [e,card_image_of_injective _ inj] at h l
  have z := card_sdiff_add_card_eq_card sub
  omega

theorem tickets [Fintype I] (req : I → Option C) (pool : Finset V)
    (mask : V → Finset C) (size : Fintype.card I ≤ pool.card)
    (mass : ∀ S : Finset C, S.Nonempty →
      (S.card+1)*(univ.filter fun i => ∃ a ∈ S, req i = some a).card ≤ S.card*pool.card)
    (tail : ∀ S : Finset C, S.Nonempty →
      (S.card+1)*(pool.filter fun v => S ⊆ mask v).card ≤ pool.card) :
    ∃ f : I → V, Function.Injective f ∧
      (∀ i, f i ∈ pool ∧ ∀ a, req i = some a → a ∉ mask (f i)) ∧
      ∀ S : Finset C,
       (univ.filter fun i => S ⊆ mask (f i)).card ≤ (pool.filter fun v => S ⊆ mask v).card ∧
       (pool.filter fun v => S ⊆ mask v).card ≤
        (univ.filter fun i => S ⊆ mask (f i)).card + (pool.card - Fintype.card I) := by
  have bd (S : Finset C) (ne : S.Nonempty) :
      (univ.filter fun i => ∃ a ∈ S, req i = some a).card +
      (pool.filter fun v => S ⊆ mask v).card ≤ pool.card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos S.card)
    rw [Nat.mul_add]
    exact (Nat.add_le_add (mass S ne) (tail S ne)).trans (by rw [Nat.succ_mul])
  obtain ⟨f,inj,h⟩ := allocate req pool mask size bd
  exact ⟨f,inj,h,fun S => discard f inj pool (fun i => (h i).1) (fun v => S ⊆ mask v)⟩

end E743.Surplus


/-! Parity correction by selecting original columns.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Erdős 743. -/
namespace E743.Parity
open Finset Module

theorem columns {I A : Type} [Fintype I] [Fintype A]
    (v : I → A → ZMod 2) :
    ∃ S : Finset I, S.card ≤ Fintype.card A ∧
      (∑ i ∈ S, v i) = ∑ i, v i := by
  classical
  obtain ⟨K,f,inj,sp,lin⟩ := exists_linearIndependent' (ZMod 2) v
  let := Fintype.ofInjective f inj
  have bound := lin.fintype_card_le_finrank
  rw [Module.finrank_pi] at bound
  have h : ∑ i, v i ∈ Submodule.span (ZMod 2) (Set.range (v ∘ f)) := by
    rw [sp]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp h
  let T := univ.filter fun j => c j = 1
  refine ⟨T.image f, card_image_le.trans ((card_le_univ _).trans bound),?_⟩
  rw [sum_image inj.injOn, ← hc]
  unfold T
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases two (c j) with h0 | h1
  · simp [h0]
  · simp [h1]

theorem correct {I A : Type} [Fintype A] (G : Finset I) (v : I → A → ZMod 2) :
    ∃ S : Finset I, S ⊆ G ∧ S.card ≤ Fintype.card A ∧
      ∀ a, (∑ i ∈ G, v i a) = ∑ i ∈ S, v i a := by
  classical
  obtain ⟨T,le,eq⟩ := columns (fun i : G => v i.val)
  refine ⟨T.image Subtype.val,?_,card_image_le.trans le,?_⟩
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact x.property
  · intro a
    rw [sum_image Subtype.val_injective.injOn, ← sum_attach G (fun i => v i a)]
    simpa [Finset.sum_apply] using congrFun eq.symm a

end E743.Parity


/-! Dyadic scale selection and simultaneous tests on a fixed ground set. -/
namespace E743.Scales
open Finset

theorem column (x : ℝ) (hx : 0 ≤ x) (f : ℕ → ℝ)
    (hf : ∀ j, 0 ≤ f j) (hd : ∀ j, 2 * f (j+1) = f j) (J : ℕ) :
    (∑ j ∈ range J, if f j ≤ x then f j else 0) ≤ 2*x := by
  let g (j : ℕ) := 2 * min x (f j)
  calc
    _ ≤ ∑ j ∈ range J, (g j - g (j+1)) := by
      apply sum_le_sum
      intro j _
      dsimp [g]
      split
      next h =>
        rw [min_eq_right h, min_eq_right (show f (j+1) ≤ x by linarith [hd j, hf j])]
        linarith [hd j]
      next h =>
        rw [min_eq_left (le_of_not_ge h)]
        linarith [min_le_left x (f (j+1))]
    _ = g 0 - g J := by simpa only [neg_sub_neg] using sum_range_sub (fun i => -g i) J
    _ ≤ _ := by
      dsimp [g]
      linarith [min_le_left x (f 0), le_min hx (hf J)]

theorem pick {V : Type} (s : Finset V) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (hd : ∀ j, 2 * f (j+1) = f j)
    (J : ℕ) (hJ : 0 < J) (h : ℝ) (bound : ∑ v ∈ s, x v ≤ 2*h) :
    ∃ j ∈ range J, f j * ((s.filter fun v => f j ≤ x v).card : ℝ) * J ≤ 4*h := by
  let w (j : ℕ) := f j * ((s.filter fun v => f j ≤ x v).card : ℝ)
  have hb : ∑ j ∈ range J, w j ≤ 4*h := by
    calc
      _ = ∑ j ∈ range J, ∑ v ∈ s, if f j ≤ x v then f j else 0 := by
        apply sum_congr rfl
        intro j _
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      _ = _ := sum_comm
      _ ≤ ∑ v ∈ s, 2*x v := sum_le_sum fun v _ => column _ (hx v) f hf hd J
      _ ≤ _ := by rw [← mul_sum]; linarith
  by_contra! hn
  have ht : ∑ _j ∈ range J, 4*h < ∑ j ∈ range J, w j * J :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hJ.ne') fun j hj => hn j hj
  rw [sum_const, card_range, nsmul_eq_mul, ← sum_mul, mul_comm] at ht
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg J))) ht

theorem edits {I V : Type} [DecidableEq V] (U : Finset V) (s : Finset I)
    (A B : I → Finset V) [DecidableEq I] [Fintype I] (E : Finset V) :
    let test (F : I → Finset V) := U.filter (fun v => ∀ i ∈ s, v ∈ F i)
    (test A).card ≤ (test B \ E).card + E.card + ∑ i ∈ s, (A i \ B i).card := by
  classical
  intro test
  have hl : test A ⊆ ((test B \ E) ∪ E) ∪ s.biUnion (fun i => A i \ B i) := by
    intro v hv
    obtain ⟨hu, ha⟩ := mem_filter.mp hv
    by_cases he : v ∈ E
    · exact mem_union_left _ (mem_union_right _ he)
    by_cases hb : ∀ i ∈ s, v ∈ B i
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hu,hb⟩,he⟩))
    push Not at hb
    obtain ⟨i,hi,hv'⟩ := hb
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨ha i hi,hv'⟩⟩)
  exact (card_le_card hl).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) card_biUnion_le))

end E743.Scales

/-! Fixed forbidden matrix. Uses E743.Switchings.oneStep and complete.
Double counting adapted from XG139 (MathlibScan3.factorialTail). -/
namespace E743.Switchings
open Finset Equiv
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] {Ω : Type*}
theorem productBound (B : I → Finset I) (a b d : ℕ) (row : ∀ i, (B i).card ≤ a)
    (col : ∀ j, (univ.filter fun i => j ∈ B i).card ≤ b)
    (room : d+a+b ≤ Fintype.card I) (H : I → Finset I)
    (F : Finset I) :
    (boards B H F).card * d.descFactorial F.card ≤
      (boards B H ∅).card * (∏ i ∈ F, (H i).card) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    rw [card_insert_of_notMem hi,Nat.descFactorial_succ,prod_insert hi,mul_comm (H i).card,← mul_assoc,← mul_assoc]
    calc
      _ ≤ (boards B H F).card * (H i).card * d.descFactorial F.card :=
        Nat.mul_le_mul_right _ (oneStep B a b d row col room H F i hi)
      _ = (boards B H F).card * d.descFactorial F.card * (H i).card := by ring
      _ ≤ _ := Nat.mul_le_mul ih le_rfl

theorem countTail {α : Type*} [DecidableEq α] (W : Finset Ω) (L : Finset α)
    (hits : Ω → Finset α) (r t : ℕ) (b : Finset α → ℕ)
    (hs : ∀ ω ∈ W, hits ω ⊆ L)
    (hc : ∀ J ∈ powersetCard r L, (W.filter fun ω => J ⊆ hits ω).card ≤ b J) :
    (W.filter fun ω => t ≤ (hits ω).card).card * t.choose r ≤
      ∑ J ∈ powersetCard r L, b J := by
  let B := W.filter fun ω => t ≤ (hits ω).card
  let R := fun (ω : Ω) (J : Finset α) => J ⊆ hits ω
  calc
    _ = ∑ _ω ∈ B, t.choose r := by simp [B]
    _ ≤ ∑ ω ∈ B, ((powersetCard r L).bipartiteAbove R ω).card := by
      refine sum_le_sum fun ω hω => ?_
      obtain ⟨hw, ht⟩ := mem_filter.mp hω
      apply (Nat.choose_le_choose r ht).trans
      rw [← card_powersetCard]
      exact card_le_card fun J hJ =>
        mem_filter.mpr ⟨powersetCard_mono (hs ω hw) hJ, (mem_powersetCard.mp hJ).1⟩
    _ = ∑ J ∈ powersetCard r L, (B.bipartiteBelow R J).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ ≤ _ := by
      refine sum_le_sum fun J hJ => le_trans (card_le_card ?_) (hc J hJ)
      intro ω hω
      obtain ⟨hw, hit⟩ := mem_filter.mp hω
      exact mem_filter.mpr ⟨(mem_filter.mp hw).1, hit⟩


theorem varying (B : I → Finset I) (a b d t q : ℕ)
    (row : ∀ i, (B i).card ≤ a)
    (col : ∀ j, (univ.filter fun i => j ∈ B i).card ≤ b)
    (room : d+a+b ≤ Fintype.card I) (pos : 0 < d)
    (H : V → I → Finset I)
    (budget : (∑ v, ∑ F ∈ powersetCard q univ, ∏ i ∈ F, (H v i).card) <
      t.choose q * d.descFactorial q) :
    ∃ σ : Perm I, legal B σ ∧ ∀ v, (univ.filter fun i => σ i ∈ H v i).card < t := by
  classical
  let W := univ.filter (legal B)
  let hit (v : V) (σ : Perm I) := univ.filter fun i => σ i ∈ H v i
  have ne : W.Nonempty := by
    obtain ⟨σ,hs,_⟩ := complete B a b d row col room ∅ (by simpa using pos) 1 (by simp)
    exact ⟨σ,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  have eq (v : V) (F : Finset I) :
      W.filter (fun σ => F ⊆ hit v σ) = boards B (H v) F := by
    ext σ
    simp [W,hit,mem_boards,Finset.subset_iff]
  have nil (v : V) : boards B (H v) ∅ = W := by
    ext σ
    simp [mem_boards,W]

  let bad (v : V) := W.filter (fun σ => t ≤ (hit v σ).card)
  have bound (v : V) : (bad v).card * (t.choose q * d.descFactorial q) ≤
      (∑ F ∈ powersetCard q univ, ∏ i ∈ F, (H v i).card) * W.card := by
    have h := countTail W univ (hit v) q t (fun F => (boards B (H v) F).card)
      (fun _ _ => subset_univ _) (fun F _ => by rw [eq])
    rw [← mul_assoc]
    apply (Nat.mul_le_mul_right _ h).trans
    rw [sum_mul, sum_mul]
    apply sum_le_sum
    intro F hf
    rw [mul_comm _ W.card]
    simpa only [nil,(mem_powersetCard.mp hf).2] using productBound B a b d row col room (H v) F
  by_contra! hn
  have cov : W ⊆ univ.biUnion bad := by
    intro σ hw
    obtain ⟨v,hv⟩ := hn σ (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨hw,hv⟩⟩
  have h := Nat.mul_le_mul_right (t.choose q * d.descFactorial q)
    ((card_le_card cov).trans card_biUnion_le)
  rw [sum_mul] at h
  have z := h.trans (sum_le_sum fun v _ => bound v)
  rw [← sum_mul, mul_comm W.card] at z
  exact (not_lt_of_ge z) (Nat.mul_lt_mul_of_pos_right budget (card_pos.mpr ne))

end E743.Switchings
