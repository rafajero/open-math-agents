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

/-- Ordered sampling without a regularity or independence assumption. -/
theorem falling (a b d s : ℕ) (row : ∀ i, (B i).card ≤ a)
    (col : ∀ j, (univ.filter fun i => j ∈ B i).card ≤ b)
    (room : d+a+b ≤ Fintype.card I) (H : I → Finset I)
    (cap : ∀ i, (H i).card ≤ s) (F : Finset I) :
    (boards B H F).card * d.descFactorial F.card ≤
      (boards B H ∅).card * s ^ F.card := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    rw [card_insert_of_notMem hi,Nat.descFactorial_succ,pow_succ,← mul_assoc,← mul_assoc]
    calc
      _ ≤ (boards B H F).card * (H i).card * d.descFactorial F.card :=
        Nat.mul_le_mul_right _ (oneStep B a b d row col room H F i hi)
      _ = (boards B H F).card * d.descFactorial F.card * (H i).card := by ring
      _ ≤ _ := Nat.mul_le_mul ih (cap i)


theorem pinMarks (a b d : ℕ) (row : ∀ i, (B i).card ≤ a)
    (col : ∀ j, (univ.filter fun i => j ∈ B i).card ≤ b)
    (room : d+a+b ≤ Fintype.card I) (F : Finset I) (gap : F.card < d)
    (g : F → I) (hg : Function.Injective g) (ok : ∀ i : F, g i ∉ B i) :
    ∃ σ : Perm I, legal B σ ∧ ∀ i : F, σ i = g i := by
  obtain ⟨π,hπ,_⟩ := extendMarks (fun x : F => (x : I)) g Subtype.val_injective hg
    ∅ (by simp)
  have hp (i : I) (hi : i ∈ F) : π i ∉ B i := by
    rw [show π i = g ⟨i,hi⟩ from hπ ⟨i,hi⟩]
    exact ok _
  obtain ⟨σ,hs,eq⟩ := complete B a b d row col room F gap π hp
  exact ⟨σ,hs,fun i => (eq _ i.property).trans (hπ i)⟩

variable {V : Type} [Fintype V]

/-- One assignment simultaneously controls the number of modified windows
touching each ordinary vertex. H v i lists the options touching v in row i. -/
theorem simultaneous (a b d s t : ℕ) (row : ∀ i, (B i).card ≤ a)
    (col : ∀ j, (univ.filter fun i => j ∈ B i).card ≤ b)
    (room : d+a+b ≤ Fintype.card I) (pos : 0 < d)
    (H : V → I → Finset I) (cap : ∀ v i, (H v i).card ≤ s)
    (small : Fintype.card V * (Fintype.card I).choose t * s^t < d.descFactorial t) :
    ∃ σ : Perm I, legal B σ ∧ ∀ v, (univ.filter fun i => σ i ∈ H v i).card < t := by
  classical
  let W := univ.filter (legal B)
  let P := powersetCard t (univ : Finset I)
  let E := fun v => P.biUnion fun F => boards B (H v) F
  have pW : 0 < W.card := by
    obtain ⟨σ,hs,_⟩ := complete B a b d row col room ∅ (by simpa using pos) 1 (by simp)
    exact card_pos.mpr ⟨σ,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  have bound (v : V) :
      (E v).card * d.descFactorial t ≤ P.card * (W.card * s^t) := by
    have hb (F : Finset I) (hf : F ∈ P) :
        (boards B (H v) F).card * d.descFactorial t ≤ W.card * s^t := by
      have eq : boards B (H v) ∅ = W := by ext; simp [mem_boards,W]
      have h := falling B a b d s row col room (H v) (cap v) F
      rwa [(mem_powersetCard.mp hf).2,eq] at h
    apply le_trans (Nat.mul_le_mul_right _ (card_biUnion_le (s := P)
      (t := fun F => boards B (H v) F)))
    rw [sum_mul]
    simpa using sum_le_sum hb
  have all : (univ.biUnion E).card * d.descFactorial t <
      W.card * d.descFactorial t := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ card_biUnion_le) ?_
    rw [sum_mul]
    apply lt_of_le_of_lt (sum_le_sum (fun v _ => bound v))
    rw [sum_const,smul_eq_mul,card_univ,show P.card = (Fintype.card I).choose t by
      simp [P]]
    refine lt_of_eq_of_lt ?_ (Nat.mul_lt_mul_of_pos_left small pW)
    ring
  have ns : ¬ W ⊆ univ.biUnion E :=
    fun h => (not_lt_of_ge (Nat.mul_le_mul_right _ (card_le_card h))) all
  obtain ⟨σ,hs,avoid⟩ := not_subset.mp ns
  refine ⟨σ,(mem_filter.mp hs).2,?_⟩
  intro v
  by_contra! many
  obtain ⟨F,sub,ct⟩ := exists_subset_card_eq many
  apply avoid
  refine mem_biUnion.mpr ⟨v,mem_univ _,mem_biUnion.mpr
    ⟨F,mem_powersetCard.mpr ⟨subset_univ _,ct⟩,?_⟩⟩
  exact (mem_boards B (H v) F σ).mpr
    ⟨(mem_filter.mp hs).2,fun _ h => (mem_filter.mp (sub h)).2⟩


/-- A forbidden row/list intersection is covered by one fiber per rigid site. -/
theorem fiberBound {U : Type} (R : Finset U) (S : I → Finset U) [DecidableEq U]
    (k : ℕ) (freq : ∀ v, (univ.filter fun j => v ∈ S j).card ≤ k) :
    (univ.filter fun j => ¬ Disjoint R (S j)).card ≤ R.card * k := by
  classical
  let L := fun v => univ.filter fun j => v ∈ S j
  have sub : (univ.filter fun j => ¬ Disjoint R (S j)) ⊆ R.biUnion L := by
    intro j hj
    obtain ⟨v,hr,hs⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨v,hr,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul R L k (fun v _ => freq v))

/-- Concrete incidence form: rigid branch sites versus ordinary block
sites, and a window bundle for each candidate assignment. -/
theorem place {U : Type} [Fintype U] [DecidableEq U]
    (R S : I → Finset U) (window : I → I → Finset U)
    (r k l m d s t : ℕ)
    (rs : ∀ i, (R i).card ≤ r) (ss : ∀ j, (S j).card ≤ l)
    (rf : ∀ v, (univ.filter fun i => v ∈ R i).card ≤ m)
    (sf : ∀ v, (univ.filter fun j => v ∈ S j).card ≤ k)
    (room : d+r*k+l*m ≤ Fintype.card I) (pos : 0 < d)
    (cap : ∀ v i, (univ.filter fun j => v ∈ window i j).card ≤ s)
    (small : Fintype.card U * (Fintype.card I).choose t * s^t < d.descFactorial t) :
    ∃ σ : Perm I, (∀ i, Disjoint (R i) (S (σ i))) ∧
      ∀ v, (univ.filter fun i => v ∈ window i (σ i)).card < t := by
  let ban := fun i => univ.filter fun j => ¬ Disjoint (R i) (S j)
  have row (i : I) : (ban i).card ≤ r*k :=
    (fiberBound (R i) S k sf).trans (Nat.mul_le_mul_right k (rs i))
  have col (j : I) : (univ.filter fun i => j ∈ ban i).card ≤ l*m := by
    have e : (univ.filter fun i => j ∈ ban i) = (univ.filter fun i => ¬ Disjoint (S j) (R i)) := by
      ext i
      simp only [ban,mem_filter,mem_univ,true_and]
      exact not_congr _root_.disjoint_comm
    rw [e]
    exact
      (fiberBound (S j) R m rf).trans (Nat.mul_le_mul_right m (ss j))
  obtain ⟨σ,hσ,h⟩ := simultaneous ban _ _ d s t row col room pos
    (fun v i => univ.filter fun j => v ∈ window i j) cap small
  exact ⟨σ,fun i => by simpa [ban] using hσ i, fun v => by simpa using h v⟩

end E743.Switchings
