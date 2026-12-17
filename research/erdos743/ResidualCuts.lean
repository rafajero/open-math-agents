import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Basic
/- Self-contained VH02. Definitions and peakExists from PairDescent (627ef998), contracted and compressed from Contract (45dffe05), by the same authors. -/
namespace E743.Cut
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
variable (L : I → Finset V)
def val (S : Finset I) : ℤ := (S.card : ℤ) - (S.biUnion L).card
def Peak (U S : Finset I) : Prop := S ⊆ U ∧ ∀ T ⊆ U, val L T ≤ val L S
omit [DecidableEq I] in
theorem peakExists (U : Finset I) : ∃ S, Peak L U S := by
  obtain ⟨S,h,k⟩ := exists_max_image U.powerset (val L) ⟨U,mem_powerset.mpr (by rfl)⟩
  exact ⟨S,mem_powerset.mp h,fun T ht => k T (mem_powerset.mpr ht)⟩

end E743.Cut

/-!
# Erdős 743 P3. Compress the residual Hall test to one cut per subset.
The residual indices are R. The replacement indices are D. Pick B ⊆ D.
Removing the entire candidate union of B from the residual lists
makes the worst residual inequality for B an ordinary Hall maximum.
-/
namespace E743.Cut
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
variable (K : I → Finset V) {R D B S : Finset I}
def trim (B : Finset I) (i : I) := K i \ B.biUnion K

theorem contracted (dis : Disjoint S B) :
    val K (S ∪ B) = val (trim K B) S + val K B := by
  have eq : S.biUnion (trim K B) = S.biUnion K \ B.biUnion K := by
    ext x
    simp only [trim,mem_biUnion,mem_sdiff]
    constructor
    · rintro ⟨i,hi,hx,w⟩
      exact ⟨⟨i,hi,hx⟩,w⟩
    rintro ⟨⟨i,hi,hx⟩,w⟩
    exact ⟨i,hi,hx,w⟩
  unfold val
  rw [card_union_of_disjoint dis,union_biUnion,eq]
  have := card_sdiff_add_card_inter (S.biUnion K) (B.biUnion K)
  have := card_union_add_card_inter (S.biUnion K) (B.biUnion K)
  omega

theorem compressed (dis : Disjoint R D) (d : ℤ) :
    (∀ X ⊆ R ∪ D, val K X < d) ↔
    ∀ B ⊆ D, ∃ A, Peak (trim K B) R A ∧ val K (A ∪ B) < d := by
  constructor
  · intro g B b
    obtain ⟨A,a⟩ := peakExists (trim K B) R
    exact ⟨A,a,g _ (union_subset_union a.1 b)⟩
  intro g X t
  have l : X ∩ R ⊆ R := inter_subset_right
  have r : X ∩ D ⊆ D := inter_subset_right
  obtain ⟨A,a,lt⟩ := g _ r
  rw [contracted K (dis.mono a.1 r)] at lt
  have e : X ∩ R ∪ X ∩ D = X := by rw [← inter_union_distrib_left,inter_eq_left.mpr t]
  rw [← e,contracted K (dis.mono l r)]
  have := a.2 _ l
  omega

end E743.Cut

/-!
# Residual Hall cuts with graded singleton bounds
Rafael Jerônimo de Lima e Silva (@rafajero), with Codex, VH02.
Uses E743-020 and E743-022. The grading is inspired by Burr's B504.
This is a test for a chosen family, not an existence theorem for improving triples.
-/
namespace E743.Cut
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
variable (K : I → Finset V) {R D : Finset I}

/-- A worst cut may be enlarged by every new row contained in its new union. -/
def saturated (D B : Finset I) : Prop :=
  ∀ i ∈ D, K i ⊆ B.biUnion K → i ∈ B

/-- Singleton maxima are computed just once. Row i must have slack < |B|. -/
def shortRows (R B : Finset I) (d : ℤ) : Prop :=
  ∀ i ∈ B, ∃ S ⊆ R, d < val K (S ∪ {i}) + (B.card : ℤ)

/-- Only closed blocks of sufficiently short rows need their contracted maximum. -/
theorem gradedCuts (dis : Disjoint R D) (d : ℤ) :
    (∀ X ⊆ R ∪ D, val K X < d) ↔
    ∀ B ⊆ D, saturated K D B → shortRows K R B d →
      ∃ A, Peak (trim K B) R A ∧ val K (A ∪ B) < d := by
  constructor
  · exact fun h B hb _ _ => (compressed K dis d).mp h B hb
  intro h X hx
  let S := X ∩ R
  let T := X ∩ D
  let B := D.filter fun i => K i ⊆ T.biUnion K
  have s : S ⊆ R := inter_subset_right
  have b : B ⊆ D := filter_subset _ _
  have sub : T ⊆ B := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_inter.mp hi).2, fun _ hv => mem_biUnion.mpr ⟨i, hi, hv⟩⟩
  have ne : B.biUnion K ⊆ T.biUnion K := by
    intro v hv
    obtain ⟨i, hi, vi⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp hi).2 vi
  have sat : saturated K D B :=
    fun _ hi le => mem_filter.mpr ⟨hi, fun _ hv => ne (le hv)⟩
  have join : S ∪ T = X := by
    unfold S T
    rw [← inter_union_distrib_left, inter_eq_left.mpr hx]
  have le : val K X ≤ val K (S ∪ B) := by
    rw [← join]
    have hc := card_le_card (union_subset_union (Subset.refl S) sub)
    have ha := card_le_card (union_subset_union (Subset.refl (S.biUnion K)) ne)
    unfold val
    rw [union_biUnion, union_biUnion]
    omega
  by_contra! fail
  have sh : shortRows K R B d := by
    intro i hi
    refine ⟨S, s, ?_⟩
    have small : ({i} : Finset I) ⊆ B := singleton_subset_iff.mpr hi
    have hu := union_subset_union (Subset.refl S) small
    have ha : (S ∪ {i}).biUnion K ⊆ (S ∪ B).biUnion K := by
      intro v hv
      obtain ⟨j, hj, vj⟩ := mem_biUnion.mp hv
      exact mem_biUnion.mpr ⟨j, hu hj, vj⟩
    have hc := card_le_card ha
    have hd := dis.mono s b
    unfold val at le fail ⊢
    rw [card_union_of_disjoint hd] at le
    rw [card_union_of_disjoint (hd.mono_right small), card_singleton]
    omega
  obtain ⟨A, a, lt⟩ := h B b sat sh
  have cmp := a.2 S s
  rw [contracted K (dis.mono a.1 b)] at lt
  rw [contracted K (dis.mono s b)] at le
  omega

end E743.Cut
