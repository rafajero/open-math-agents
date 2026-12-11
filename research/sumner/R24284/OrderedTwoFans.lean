import HeavyPairFans
import OrderedPacking

open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FanResidual
open Degrees HallCut

/-- Vertices that may still be needed when blocks of size t are placed
before every strictly smaller block. -/
def atLeastSize {W : Type} [DecidableEq W] (blocks : Finset (Finset W)) (t : ℕ) : Finset W :=
  (blocks.filter (fun B => t ≤ B.card)).biUnion id

/-- A size-ordered cover certifies the hereditary packing condition.
No disjointness of the cover is needed. -/
theorem fits_of_ordered_cover {W : Type} [DecidableEq W] {D : Digraph W}
    {A : Finset W} {u : ℕ} (blocks : Finset (Finset W))
    (cover : ∀ x ∈ A, ∃ B ∈ blocks, x ∈ B)
    (separated : ∀ B ∈ blocks, ∀ x ∈ B, ∀ y ∈ A \ B, ¬D.Adj x y ∧ ¬D.Adj y x)
    (capacity : ∀ B ∈ blocks, (atLeastSize blocks B.card).card + (B.card - 2) ≤ u) :
    FitsAvailableRoom D A u := by
  classical
  intro S sub nonempty
  let active := blocks.filter (fun B => (S ∩ B).Nonempty)
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨C,hC,xc⟩ := cover x (sub hx)
  have ac : C ∈ active := mem_filter.mpr ⟨hC,x,mem_inter.mpr ⟨hx,xc⟩⟩
  obtain ⟨B,hB,minimal⟩ := exists_min_image active Finset.card ⟨C,ac⟩
  obtain ⟨member,meets⟩ := mem_filter.mp hB
  have bound : S ⊆ atLeastSize blocks B.card := by
    intro y hy
    obtain ⟨E,e,ye⟩ := cover y (sub hy)
    have ae : E ∈ active := mem_filter.mpr ⟨e,y,mem_inter.mpr ⟨hy,ye⟩⟩
    exact mem_biUnion.mpr ⟨E,mem_filter.mpr ⟨e,minimal E ae⟩,ye⟩
  refine ⟨S ∩ B,inter_subset_left,meets,?_,?_⟩
  · exact le_trans (Nat.add_le_add (card_le_card bound)
      (Nat.sub_le_sub_right (card_le_card (show S ∩ B ⊆ B from inter_subset_right)) 2))
      (capacity B member)
  · intro i hi j hj
    obtain ⟨js,jn⟩ := mem_sdiff.mp hj
    exact separated B member i (mem_inter.mp hi).2 j
      (mem_sdiff.mpr ⟨sub js,fun jb => jn (mem_inter.mpr ⟨js,jb⟩)⟩)

theorem embeds_of_ordered_two_fans
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (core : 5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    (exc : AbsorbingPairs.NoSinkAbsorption G D n) (v : V) (degree : #(out G.Adj univ v) = 4)
    (p r : W) (pr : p ≠ r) (fanP : IsTerminalParent D p) (fanR : IsTerminalParent D r)
    (two : 2 ≤ #(out D.Adj univ p)) (ordered : #(out D.Adj univ r) ≤ #(out D.Adj univ p))
    (blocks : Finset (Finset W))
    (cover : ∀ x ∈ twoFanCore D p r, ∃ B ∈ blocks, x ∈ B)
    (separated : ∀ B ∈ blocks, ∀ i ∈ B, ∀ j ∈ twoFanCore D p r \ B,
      ¬D.Adj i j ∧ ¬D.Adj j i)
    (capacity : ∀ B ∈ blocks, (atLeastSize blocks B.card).card + (B.card - 2) ≤ n-1) :
    Embeds D G := by
  by_contra bad
  obtain ⟨x,y,xy,xv,yv,largeX,largeY,common⟩ :=
    forced_pair_with_scores hn ih pat tree host tour core exc v degree p r fanP fanR pr two bad
  have size := two_fan_core_card pat p r pr fanP fanR
  obtain ⟨f,hf⟩ := pack_by_available_room ih tree tour (twoFanCore D p r)
    (inc G.Adj univ x ∩ inc G.Adj univ y) (by omega)
    (fits_of_ordered_cover blocks cover separated (fun B hb => (capacity B hb).trans common))
  obtain ⟨_,_,_,F,inj,_⟩ :=
    pinned_sink_of_two_fan_core tour p r pr fanP fanR x y v xy xv yv f hf (by omega) largeY
  exact bad ⟨F,inj⟩


#print axioms fits_of_ordered_cover
#print axioms embeds_of_ordered_two_fans
end SumnerLowDegree.FanResidual
