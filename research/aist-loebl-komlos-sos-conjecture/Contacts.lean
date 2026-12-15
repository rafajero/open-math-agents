import Triples
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order

/-!
# LKS-09. Counting active contacts across a cut

@rafajero with Codex. This formalizes the incidence weights in §4 of
the written linear-bound argument.
-/

open Finset SimpleGraph LKS_H2

namespace LKS.Contacts

variable {α β : Type*} (active : α → β → Prop) [DecidableRel active]

/-- Each active incidence at the same low vertex gets an equal share
of one unit of weight. -/
def lowWeight (H : Finset α) (y : β) : ℚ :=
  1 / ((H.filter fun x => active x y).card : ℚ)

/-- Total weight of the active low neighbors of a high vertex. -/
def rowWeight (H : Finset α) (L : Finset β) (x : α) : ℚ :=
  ∑ y ∈ L.filter (active x), lowWeight active H y

/-- Summing by low vertices instead of high vertices gives at most
one unit of weight per low vertex. -/
theorem total_weight_le (H : Finset α) (L : Finset β) :
    (∑ x ∈ H, rowWeight active H L x) ≤ (L.card : ℚ) := by
  calc
    (∑ x ∈ H, rowWeight active H L x) =
        ∑ x ∈ H, ∑ y ∈ L, if active x y then lowWeight active H y else 0 := by
      simp only [rowWeight, sum_filter]
    _ = ∑ y ∈ L, ∑ _ ∈ H.filter (fun x => active x y), lowWeight active H y := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ _ ∈ L, (1 : ℚ) := by
      apply sum_le_sum
      intro y _
      simp only [sum_const, nsmul_eq_mul, lowWeight]
      rw [← mul_div_assoc, mul_one]
      by_cases hz : (H.filter fun x => active x y).card = 0
      · simp [hz]
      · rw [div_self (by exact_mod_cast hz)]
    _ = (L.card : ℚ) := by simp

/-- If at least twice as many low vertices are incident as the
maximum multiplicity of those incidences, the row has weight at least two. -/
theorem row_weight_ge_two (H : Finset α) (L : Finset β) (x : α) (t : ℕ)
    (xh : x ∈ H) (positive : 0 < t) (degree : 2*t ≤ (L.filter (active x)).card)
    (multiplicity : ∀ y ∈ L.filter (active x), (H.filter fun z => active z y).card ≤ t) :
    2 ≤ rowWeight active H L x := by
  have pos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast positive
  calc
    (2 : ℚ) ≤ ∑ _ ∈ L.filter (active x), (1 : ℚ) / (t : ℚ) := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, le_div_iff₀ pos]
      exact_mod_cast degree
    _ ≤ rowWeight active H L x := by
      apply sum_le_sum
      intro y hy
      have hit : x ∈ H.filter (fun z => active z y) := mem_filter.mpr ⟨xh,(mem_filter.mp hy).2⟩
      have hp : (0 : ℚ) < ((H.filter fun z => active z y).card : ℚ) := by
        exact_mod_cast card_pos.mpr ⟨x,hit⟩
      exact div_le_div_of_nonneg_left zero_le_one hp (by exact_mod_cast multiplicity y hy)

/-- The low side has at least two vertices for each qualifying high
vertex. The multiplicity bound may vary with the high vertex. -/
theorem card_of_rows (H U : Finset α) (L : Finset β) (sub : U ⊆ H)
    (good : ∀ x ∈ U, ∃ t : ℕ, 0 < t ∧ 2*t ≤ (L.filter (active x)).card ∧
      ∀ y ∈ L.filter (active x), (H.filter fun z => active z y).card ≤ t) :
    2*U.card ≤ L.card := by
  have rows : (∑ _ ∈ U, (2 : ℚ)) ≤ ∑ x ∈ U, rowWeight active H L x := by
    apply sum_le_sum
    intro x hx
    obtain ⟨t,pos,degree,mul⟩ := good x hx
    exact row_weight_ge_two active H L x t (sub hx) pos degree mul
  have full : (∑ x ∈ U, rowWeight active H L x) ≤ ∑ x ∈ H, rowWeight active H L x := by
    apply sum_le_sum_of_subset_of_nonneg sub
    intro x _ _
    exact sum_nonneg fun y _ => one_div_nonneg.mpr (Nat.cast_nonneg _)
  have bound := rows.trans (full.trans (total_weight_le active H L))
  simp only [sum_const, nsmul_eq_mul, mul_comm _ (2 : ℚ)] at bound
  exact_mod_cast bound

/-- A strict majority of qualifying high vertices is incompatible
with a low side no larger than the high side. -/
theorem majority_impossible (H U : Finset α) (L : Finset β) (sub : U ⊆ H)
    (balance : L.card ≤ H.card) (majority : H.card < 2*U.card)
    (good : ∀ x ∈ U, ∃ t : ℕ, 0 < t ∧ 2*t ≤ (L.filter (active x)).card ∧
      ∀ y ∈ L.filter (active x), (H.filter fun z => active z y).card ≤ t) : False :=
  majority.not_ge ((card_of_rows active H U L sub good).trans balance)

/-- Strict majorities in every part of a nonempty partition form
a strict majority of the high vertices. -/
theorem partition_impossible {ι : Type*} [DecidableEq α]
    (I : Finset ι) (nonempty : I.Nonempty) (H : Finset α) (L : Finset β)
    (A Q : ι → Finset α) (partition : H = I.biUnion A)
    (separate : (I : Set ι).PairwiseDisjoint A) (sub : ∀ i ∈ I, Q i ⊆ A i)
    (balance : L.card ≤ H.card) (majorities : ∀ i ∈ I, (A i).card < 2*(Q i).card)
    (good : ∀ i ∈ I, ∀ x ∈ Q i, ∃ t : ℕ, 0 < t ∧ 2*t ≤ (L.filter (active x)).card ∧
      ∀ y ∈ L.filter (active x), (H.filter fun z => active z y).card ≤ t) : False := by
  have separateQ : (I : Set ι).PairwiseDisjoint Q :=
    fun i hi j hj ne => Disjoint.mono (sub i hi) (sub j hj) (separate hi hj ne)
  apply majority_impossible active H (I.biUnion Q) L
  · intro x hx
    obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx
    rw [partition]
    exact mem_biUnion.mpr ⟨i,hi,sub i hi xi⟩
  · exact balance
  · have many : (∑ i ∈ I, (A i).card) < ∑ i ∈ I, 2*(Q i).card := by
      apply sum_lt_sum (fun i hi => (majorities i hi).le)
      obtain ⟨i,hi⟩ := nonempty
      exact ⟨i,hi,majorities i hi⟩
    rw [← mul_sum, ← card_biUnion separateQ, ← card_biUnion separate, ← partition] at many
    exact many
  · intro x hx
    obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx
    exact good i hi x xi

/-- At most one incidence at this low vertex comes from the current
part. Every other incidence is among the covered right vertices. -/
theorem covered_multiplicity [DecidableEq α] (H A B : Finset α) (x : α) (y : β)
    (unique : ∀ z ∈ A, active z y → z = x)
    (outside : ∀ z ∈ H, z ∉ A → active z y → z ∈ B) :
    (H.filter fun z => active z y).card ≤ B.card+1 := by
  have sub : H.filter (fun z => active z y) ⊆ insert x B := by
    intro z hz
    obtain ⟨zh,zy⟩ := mem_filter.mp hz
    by_cases za : z ∈ A
    · exact mem_insert.mpr (.inl (unique z za zy))
    exact mem_insert_of_mem (outside z zh za zy)
  exact (card_le_card sub).trans (card_insert_le _ _)

/-- A set of edges with no repeated left or right endpoint. -/
def IsMatching (rel : α → β → Prop) (U : Finset α) (V : Finset β)
    (M : Finset (α × β)) : Prop :=
  (∀ e ∈ M, e.1 ∈ U ∧ e.2 ∈ V ∧ rel e.1 e.2) ∧
    Set.InjOn Prod.fst (M : Set (α × β)) ∧ Set.InjOn Prod.snd (M : Set (α × β))

/-- A fresh projection value preserves injectivity when inserting
one element into a finite domain. -/
theorem insert_preserves_projection {γ : Type*} [DecidableEq α] [DecidableEq γ]
    {M : Finset α} {e : α} {proj : α → γ} (missing : e ∉ M)
    (inj : Set.InjOn proj (M : Set α)) (notUsed : proj e ∉ M.image proj) :
    Set.InjOn proj (↑(insert e M) : Set α) := by
  rw [coe_insert,Set.injOn_insert missing]
  refine ⟨inj,?_⟩
  rintro ⟨z,hz,eq⟩
  exact notUsed (mem_image.mpr ⟨z,hz,eq⟩)

/-- A maximum-cardinality matching either reaches the target or its
two endpoint sets cover all edges and are both smaller than the target. -/
theorem matching_or_small_cover [DecidableEq α] (rel : α → β → Prop) (U : Finset α) (V : Finset β) (t : ℕ) :
    (∃ M : Finset (α × β), t ≤ M.card ∧ IsMatching rel U V M) ∨
    (∃ C ⊆ U, ∃ B ⊆ V, C.card < t ∧ B.card < t ∧
      ∀ x ∈ U \ C, ∀ y ∈ V, rel x y → y ∈ B) := by
  classical
  let F := (U ×ˢ V).powerset.filter (IsMatching rel U V)
  have empty : ∅ ∈ F := by simp [F,IsMatching]
  obtain ⟨M,hm,maximal⟩ := exists_max_image F card ⟨∅,empty⟩
  obtain ⟨_,⟨edges,left,right⟩⟩ := mem_filter.mp hm
  by_cases h : t ≤ M.card
  · exact .inl ⟨M,h,edges,left,right⟩
  refine .inr ⟨M.image Prod.fst,?_,M.image Prod.snd,?_,
    card_image_le.trans_lt (Nat.lt_of_not_ge h),card_image_le.trans_lt (Nat.lt_of_not_ge h),?_⟩
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (edges e he).1
  · intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact (edges e he).2.1
  intro x hx y hy xy
  by_contra noRight
  obtain ⟨xu,noLeft⟩ := mem_sdiff.mp hx
  have missing : (x,y) ∉ M := fun hxy => noLeft (mem_image_of_mem _ hxy)
  have bigger : insert (x,y) M ∈ F := by
    apply mem_filter.mpr
    constructor
    · exact mem_powerset.mpr (insert_subset (mem_product.mpr ⟨xu,hy⟩) (mem_powerset.mp (mem_filter.mp hm).1))
    · refine ⟨?_,insert_preserves_projection missing left noLeft,insert_preserves_projection missing right noRight⟩
      intro e he
      rcases mem_insert.mp he with rfl | he
      · exact ⟨xu,hy,xy⟩
      exact edges e he
  have impossible := maximal _ bigger
  rw [card_insert_of_notMem missing] at impossible
  omega

section Graph

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
variable (inc : Fin n → Fin n → Prop) [DecidableRel inc]

/-- A contact can go directly to the other high vertex or through
a shared low vertex at which both incidences are active. -/
def contact (L : Finset (Fin n)) (x z : Fin n) : Prop :=
  G.Adj x z ∨ ∃ y ∈ L, inc x y ∧ inc z y

/-- At an uncovered high vertex, a small right cover bounds the
number of direct edges out of the part and the multiplicity of every
active low neighbor. A lower bound on total degree then gives the row quota. -/
theorem row_of_contact_cover (H L A B : Finset (Fin n)) (x : Fin n)
    (dis : Disjoint H L) (sub : A ⊆ H) (xa : x ∈ A)
    (coverNeighbors : G.neighborFinset x ⊆ H ∪ L)
    (real : ∀ y ∈ L, inc x y → G.Adj x y)
    (unique : ∀ y ∈ L, inc x y → ∀ z ∈ A, inc z y → z = x)
    (covered : ∀ z ∈ H \ A, contact G inc L x z → z ∈ B)
    (j k t : ℕ) (small : B.card < t) (high : k ≤ G.degree x)
    (inactive : (L.filter fun y => G.Adj x y ∧ ¬ inc x y).card ≤ j)
    (threshold : A.card+j+3*t ≤ k+2) :
    0 < t ∧ 2*t ≤ (L.filter (inc x)).card ∧
      ∀ y ∈ L.filter (inc x), (H.filter fun z => inc z y).card ≤ t := by
  have aBound : degIn G A x + 1 ≤ A.card := by
    have subErase : G.neighborFinset x ∩ A ⊆ A.erase x := by
      intro z hz
      obtain ⟨xz,za⟩ := mem_inter.mp hz
      exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp xz).ne.symm,za⟩
    exact (Nat.add_le_add_right (card_le_card subErase) 1).trans_eq (card_erase_add_one xa)
  have bBound : degIn G (H \ A) x ≤ B.card := by
    rw [degIn_eq_filter]
    apply card_le_card
    intro z hz
    obtain ⟨za,xz⟩ := mem_filter.mp hz
    exact covered z za (.inl xz)
  have total : G.degree x = degIn G A x + degIn G (H \ A) x + degIn G L x := by
    have eq : degIn G (H ∪ L) x = G.degree x := by
      unfold degIn
      rw [inter_eq_left.mpr coverNeighbors,card_neighborFinset_eq_degree]
    rw [degIn_union_of_disjoint G dis, ← union_sdiff_of_subset sub,
      degIn_union_of_disjoint G disjoint_sdiff_self_right] at eq
    exact eq.symm
  have activePart : (L.filter (G.Adj x)).filter (inc x) = L.filter (inc x) := by
    ext y
    simp only [mem_filter]
    exact ⟨fun ⟨⟨yl,_⟩,h⟩ => ⟨yl,h⟩,fun ⟨yl,h⟩ => ⟨⟨yl,real y yl h⟩,h⟩⟩
  have lowSplit : (L.filter (inc x)).card +
      (L.filter fun y => G.Adj x y ∧ ¬ inc x y).card = degIn G L x := by
    rw [degIn_eq_filter]
    have split := card_filter_add_card_filter_not (s := L.filter (G.Adj x)) (inc x)
    rwa [activePart,filter_filter] at split
  refine ⟨by omega,by omega,?_⟩
  intro y hy
  obtain ⟨yl,xy⟩ := mem_filter.mp hy
  refine (covered_multiplicity inc H A B x y (unique y yl xy) ?_).trans (by omega)
  intro z zh za zy
  exact covered z (mem_sdiff.mpr ⟨zh,za⟩) (.inr ⟨y,yl,xy,zy⟩)

/-- Some part reaches its contact matching target if every smaller
matching would leave a strict majority with the required row quota. -/
theorem find_part_matching {ι : Type*} (I : Finset ι) (nonempty : I.Nonempty)
    (H L : Finset (Fin n)) (A U : ι → Finset (Fin n)) (j t : ι → ℕ) (k : ℕ)
    (partition : H = I.biUnion A) (separate : (I : Set ι).PairwiseDisjoint A)
    (sub : ∀ i ∈ I, U i ⊆ A i) (dis : Disjoint H L) (balance : L.card ≤ H.card)
    (neighbors : ∀ x ∈ H, G.neighborFinset x ⊆ H ∪ L) (high : ∀ x ∈ H, k ≤ G.degree x)
    (real : ∀ x ∈ H, ∀ y ∈ L, inc x y → G.Adj x y)
    (unique : ∀ i ∈ I, ∀ x ∈ U i, ∀ y ∈ L, inc x y → ∀ z ∈ A i, inc z y → z = x)
    (inactive : ∀ i ∈ I, ∀ x ∈ U i, (L.filter fun y => G.Adj x y ∧ ¬ inc x y).card ≤ j i)
    (threshold : ∀ i ∈ I, (A i).card+j i+3*t i ≤ k+2)
    (majorities : ∀ i ∈ I, (A i).card+2*t i < 2*(U i).card+2) :
    ∃ i ∈ I, ∃ M : Finset (Fin n × Fin n),
      t i ≤ M.card ∧ IsMatching (contact G inc L) (U i) (H \ A i) M := by
  by_contra fail
  have covers (i) (hi : i ∈ I) :
      ∃ C ⊆ U i, ∃ B ⊆ H \ A i, C.card < t i ∧ B.card < t i ∧
        ∀ x ∈ U i \ C, ∀ z ∈ H \ A i, contact G inc L x z → z ∈ B := by
    rcases matching_or_small_cover (contact G inc L) (U i) (H \ A i) (t i) with yes | small
    · obtain ⟨M,mc,valid⟩ := yes
      exact (fail ⟨i,hi,M,mc,valid⟩).elim
    exact small
  choose! C cSub B _ cSmall bSmall covered using covers
  have aH (i) (hi : i ∈ I) : A i ⊆ H := by
    rw [partition]
    exact fun x h => mem_biUnion.mpr ⟨i,hi,h⟩
  refine partition_impossible inc I nonempty H L A (fun i => U i \ C i) partition separate
    (fun i hi => sdiff_subset.trans (sub i hi)) balance ?_ ?_
  · intro i hi
    have := card_sdiff_add_card_eq_card (cSub i hi)
    have := cSmall i hi
    have := majorities i hi
    omega
  intro i hi x hx
  have xu := (mem_sdiff.mp hx).1
  have xa := sub i hi xu
  have xh := aH i hi xa
  exact ⟨t i,row_of_contact_cover G inc H L (A i) (B i) x dis (aH i hi) xa
    (neighbors x xh) (real x xh) (unique i hi x xu) (covered i hi x hx)
    (j i) k (t i) (bSmall i hi) (high x xh) (inactive i hi x xu) (threshold i hi)⟩

omit [DecidableRel inc] in
/-- Use a direct edge whenever one exists. The shared low vertices
needed for the other matched pairs can be chosen without repetition. -/
theorem matching_witnesses (U V L : Finset (Fin n)) (M : Finset (Fin n × Fin n))
    (matching : IsMatching (contact G inc L) U V M)
    (unique : ∀ x ∈ U, ∀ y ∈ L, inc x y → ∀ z ∈ U, inc z y → z = x) :
    ∃ witness : M → Option (Fin n),
      (∀ e : M, match witness e with
        | none => G.Adj e.val.1 e.val.2
        | some y => ¬ G.Adj e.val.1 e.val.2 ∧ y ∈ L ∧ inc e.val.1 y ∧ inc e.val.2 y) ∧
      ∀ (e f : M) (y : Fin n), witness e = some y → witness f = some y → e = f := by
  have possible (e : M) : ∃ c : Option (Fin n), match c with
      | none => G.Adj e.val.1 e.val.2
      | some y => ¬ G.Adj e.val.1 e.val.2 ∧ y ∈ L ∧ inc e.val.1 y ∧ inc e.val.2 y := by
    by_cases direct : G.Adj e.val.1 e.val.2
    · exact ⟨none,direct⟩
    obtain ⟨y,yl,ey,fy⟩ := (matching.1 e e.property).2.2.resolve_left direct
    exact ⟨some y,direct,yl,ey,fy⟩
  choose witness valid using possible
  refine ⟨witness,valid,?_⟩
  intro e f y he hf
  have ep := valid e
  have fp := valid f
  rw [he] at ep
  rw [hf] at fp
  have roots := unique e.val.1 (matching.1 e e.property).1 y ep.2.1 ep.2.2.1
    f.val.1 (matching.1 f f.property).1 fp.2.2.1
  exact Subtype.ext (matching.2.1 f.property e.property roots).symm

end Graph

end LKS.Contacts
