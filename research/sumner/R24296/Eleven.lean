import Thin
import QuartetClasses

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.HallCut
open Degrees QuartetClasses

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
  {L : Finset W} {n : ℕ}

/-- In a quartet of color classes of size at least two, if each predecessor
beats at least three members of a single class, there are at least eleven
predecessors with a unique successor in the quartet. -/
theorem eleven_thin_of_class_bounds (tour : G.IsTournament) (v : V)
    (degree : #(out G.Adj univ v) = 4)
    (two : ∀ q ∈ out G.Adj univ v, 2 ≤ #(colorClass G v q))
    (hits : ∀ x, G.Adj x v → ∃ q ∈ out G.Adj univ v,
      3 ≤ #(out G.Adj (colorClass G v q) x)) :
    11 ≤ #(thin G v) := by
  let Q := out G.Adj univ v
  let H := Q.filter fun q => 3 ≤ #(colorClass G v q)
  let R := Q \ H
  let B := H.biUnion (colorClass G v)
  let C := R.biUnion (colorClass G v)
  have qSize : Q.card = 4 := degree
  have subHQ : H ⊆ Q := filter_subset _ _
  have hCount : 3 * H.card ≤ B.card := by
    have bound := sum_le_sum (s := H) (f := fun _ => 3)
      (g := fun q => #(colorClass G v q)) (fun q hq => (mem_filter.mp hq).2)
    rw [show B = H.biUnion _ from rfl, card_biUnion
      (fun _ _ _ _ ne => colorClass_disjoint v ne)]
    simpa [Nat.mul_comm] using bound
  have rCount : 2 * (4 - H.card) ≤ C.card := by
    have bound := sum_le_sum (s := R) (f := fun _ => 2)
      (g := fun q => #(colorClass G v q)) (fun q hq => two q (mem_sdiff.mp hq).1)
    have size : R.card = 4 - H.card := by
      rw [show R = Q \ H from rfl, card_sdiff_of_subset subHQ, qSize]
    rw [show C = R.biUnion _ from rfl, card_biUnion
      (fun _ _ _ _ ne => colorClass_disjoint v ne)]
    simpa [Nat.mul_comm, size] using bound
  have hNonempty : H.Nonempty := by
    obtain ⟨q, hq⟩ := card_pos.mp (show 0 < Q.card by omega)
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #(colorClass G v q) from by have := two q hq; omega)
    obtain ⟨r, hr, many⟩ := hits x (mem_filter.mp (mem_filter.mp hx).1).2
    exact ⟨r, mem_filter.mpr ⟨hr, many.trans (card_le_card (filter_subset _ _))⟩⟩
  have bCount : 7 ≤ B.card := by
    have nonempty : B.Nonempty := card_pos.mp (by have := card_pos.mpr hNonempty; omega)
    obtain ⟨x, hx, low⟩ := exists_at_most_average tour B nonempty
    obtain ⟨q, _, hxq⟩ := mem_biUnion.mp hx
    obtain ⟨r, hr, many⟩ := hits x (mem_filter.mp (mem_filter.mp hxq).1).2
    have rH : r ∈ H := mem_filter.mpr ⟨hr, many.trans (card_le_card (filter_subset _ _))⟩
    have bound := many.trans (card_le_card (filter_subset_filter _ (subset_biUnion_of_mem _ rH)))
    change 3 ≤ #(out G.Adj B x) at bound
    omega
  have disjoint : Disjoint B C := disjoint_left.mpr (by
    intro x hx hy
    obtain ⟨q, hq, hxq⟩ := mem_biUnion.mp hx
    obtain ⟨r, hr, hxr⟩ := mem_biUnion.mp hy
    have ne : q ≠ r := fun eq => (mem_sdiff.mp hr).2 (eq ▸ hq)
    exact disjoint_left.mp (colorClass_disjoint v ne) hxq hxr)
  have total := card_le_card (show B ∪ C ⊆ thin G v from by
    intro x hx
    have inClass : ∃ q, x ∈ colorClass G v q := by
      rcases mem_union.mp hx with hb | hc
      · obtain ⟨q, _, hq⟩ := mem_biUnion.mp hb
        exact ⟨q, hq⟩
      · obtain ⟨q, _, hq⟩ := mem_biUnion.mp hc
        exact ⟨q, hq⟩
    obtain ⟨q, hq⟩ := inClass
    obtain ⟨prec, mask⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp prec).2, by rw [mask, card_singleton]⟩)
  rw [card_union_of_disjoint disjoint] at total
  have hSize : H.card ≤ 4 := (card_le_card subHQ).trans qSize.le
  by_cases small : H.card ≤ 2 <;> omega

/-- A failed embedding with an outdegree-four pivot and three sink leaves
with distinct parents forces at least eleven predecessors of the pivot to
beat exactly one of its successors. -/
theorem eleven_thin_of_three_sink_parents
    (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (v : V) (degree : #(out G.Adj univ v) = 4)
    (plan : LeafPlan D L) (sink : ∀ l, plan.sink l = true)
    (three : L.card = 3) (parents : Function.Injective plan.parent)
    (bad : ¬ Embeds D G) : 11 ≤ #(thin G v) := by
  classical
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp (show 1 < L.card by omega)
  let K : Finset W := {a,b}
  have sub : K ⊆ L := insert_subset ha (singleton_subset_iff.mpr hb)
  let lift (l : K) : L := ⟨l.val, sub l.property⟩
  let plan₂ : LeafPlan D K :=
    { parent := fun l => ⟨(plan.parent (lift l)).val,
        mem_compl.mpr (fun h => mem_compl.mp (plan.parent (lift l)).property (sub h))⟩
      sink := fun l => plan.sink (lift l)
      arcs := fun l x => plan.arcs (lift l) x }
  let i : K := ⟨a, mem_insert_self _ _⟩
  let j : K := ⟨b, mem_insert_of_mem (mem_singleton_self _)⟩
  have distinct : plan₂.parent i ≠ plan₂.parent j := by
    intro equal
    have same : plan.parent (lift i) = plan.parent (lift j) :=
      Subtype.ext (congrArg (fun z : ↥(Kᶜ) => z.val) equal)
    exact ab (congrArg Subtype.val (parents same))
  have noPin : ¬ HasPinnedSink D G v := by
    rintro ⟨_, _, _, f, fi, _⟩
    exact bad ⟨f, fi⟩
  have common (x : V) : ∃ q, G.Adj v q ∧ G.Adj x q := by
    by_cases hx : x = v
    · subst x
      obtain ⟨q, hq⟩ := card_pos.mp (show 0 < #(out G.Adj univ v) by omega)
      exact ⟨q, (mem_filter.mp hq).2, (mem_filter.mp hq).2⟩
    · exact AbsorbingPairs.common_outneighbor_of_noSinkAbsorption (by omega) tour
        ⟨a, sink_of_plan plan ⟨a,ha⟩ (sink ⟨a,ha⟩)⟩ exc (Ne.symm hx)
  apply eleven_thin_of_class_bounds tour v degree
  · intro q hq
    exact two_in_every_color_class (by omega) ih pat tree host tour exc (card_pair ab)
      plan₂ (fun l => sink (lift l)) i j distinct v q degree.le (mem_filter.mp hq).2 noPin
  · intro x xv
    by_contra! fewer
    have parentCount : #(univ.image plan.parent) = 3 := by
      rw [card_image_of_injective _ parents, card_univ, Fintype.card_coe, three]
    apply bad (embeds_of_small_classes hn ih pat tree host tour v x degree xv common plan sink three _)
    intro q vq
    rw [parentCount]
    have eq : univ.filter (fun y => G.Adj y v ∧ G.Adj x y ∧
        out G.Adj (out G.Adj univ v) y = {q}) = out G.Adj (colorClass G v q) x := by
      ext y
      constructor
      · intro hy
        obtain ⟨_, yv, xy, mask⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, yv⟩, mask⟩, xy⟩
      · intro hy
        obtain ⟨prec, xy⟩ := mem_filter.mp hy
        obtain ⟨yv, mask⟩ := mem_filter.mp prec
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp yv).2, xy, mask⟩
    rw [eq]
    exact fewer q (mem_filter.mpr ⟨mem_univ _, vq⟩)

#print axioms eleven_thin_of_class_bounds
#print axioms eleven_thin_of_three_sink_parents
end SumnerLowDegree.HallCut
