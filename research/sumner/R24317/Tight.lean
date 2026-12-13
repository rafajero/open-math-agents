import Pin
namespace SumnerLowDegree.Pin
open Finset Triple Degrees Run Frontier Pivot
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

set_option maxHeartbeats 2200000 in
theorem starTight (T : Tour R) {S U : Finset V} (us : U ⊆ S) {s t k : ℕ}
    (lo : 2 ≤ s) (_oth : 2 ≤ t) (room : 2*s+k ≤ U.card+3) (many : 0<k)
    (few : U.card < k*s) (limit : U.card ≤ s+254) (budget : s+k+6+(2*t-2) ≤ U.card)
    {B C : Finset V → V → Prop}
    (sb : ∀ r ∈ U, ∀ Y ⊆ out R U r, Y.card=s-1 → B (insert r Y) r)
    (sc : SupplyAt S t C) : ∃ p ∈ U, ForkIn R B C s t U p := by
  classical
  let E := U.filter fun v => (out R U v).card ≤ s-2
  have ec : E.card ≤ 2*(s-2)+1 := Terminal.low R T U (s-2)
  obtain ⟨K,ks,kc⟩ := exists_subset_card_eq (s:=U \ E) (show k ≤ (U \ E).card by
    have := diff_room U E
    omega)
  obtain ⟨r,hr,best⟩ := exists_min_image K (fun x => (missed R U K 0 x).card)
    (card_pos.mp (by omega))
  have min := sum_le_sum best
  rw [sum_const,smul_eq_mul,kc] at min
  have cap := incidences R T U K 0
  have marks : (missed R U K 0 r).card ≤ s-1 := by
    by_contra! bad
    have g := Nat.mul_le_mul_left k (show s ≤ (missed R U K 0 r).card by omega)
    omega
  have ru := (mem_sdiff.mp (ks hr)).1
  have o : s-1 ≤ (out R U r).card := by
    by_contra! h
    exact (mem_sdiff.mp (ks hr)).2 (mem_filter.mpr ⟨ru,by omega⟩)
  have sub : missed R U K 0 r ⊆ out R U r := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩
  obtain ⟨Y,may,ys,yc⟩ := exists_subsuperset_card_eq sub (by omega) o
  have ro : r ∉ Y := fun h => T.1 r (mem_filter.mp (ys h)).2
  let X := insert r Y
  have xs : X ⊆ U := insert_subset ru (ys.trans (filter_subset _ _))
  have xc : X.card=s := by unfold X; rw [card_insert_of_notMem ro]; omega
  let I := inc R U r
  have isub : I ⊆ U := filter_subset _ _
  have ic : I.card ≤ 254 := by have := Degrees.split R T ru; unfold I; omega
  obtain ⟨J,ji,jc,L,_,z,hit⟩ := innerSharp R T I 7
  have empty : L = ∅ := by
    rcases z with e|e
    · exact e
    change 128*(L.card+1) ≤ I.card+1 at e
    rw [← card_eq_zero]; omega
  let P := inc R K r ∪ J
  have pi : P ⊆ I := union_subset (filter_subset_filter _ (ks.trans sdiff_subset)) ji
  have pc : P.card ≤ k+6 := by
    have h := card_union_le (inc R K r) J
    have g : (inc R K r).card < K.card := by
      apply card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨filter_subset _ _,?_⟩
      intro eq
      have m : r ∈ inc R K r := eq.symm ▸ hr
      exact T.1 r (mem_filter.mp m).2
    unfold P; omega
  have sep : Disjoint X I := by
    apply disjoint_left.mpr
    intro a ha h
    have ar := (mem_filter.mp h).2
    rcases mem_insert.mp ha with e|e
    · subst a; exact T.1 _ ar
    have ne : r ≠ a := fun e => T.1 _ (e ▸ ar)
    exact (T.2 r a ne).mp (mem_filter.mp (ys e)).2 ar
  obtain ⟨Z,zs,zc,y,hy,cy⟩ := sc (U \ (X ∪ P)) (sdiff_subset.trans us) (by
    have := card_union_le X P
    have := diff_room U (X ∪ P)
    omega)
  obtain ⟨yu,yf⟩ := mem_sdiff.mp (zs hy)
  have yx : y ∉ X := fun h => yf (mem_union_left _ h)
  have yp : y ∉ P := fun h => yf (mem_union_right _ h)
  have found : ∃ p ∈ P, R p y := by
    by_cases ry : R r y
    · have pos : 0 < (inc R (inc R K y) r).card := by
        by_contra! h
        exact yx (mem_insert_of_mem (may (mem_filter.mpr ⟨yu,ry,h⟩)))
      obtain ⟨p,hp⟩ := card_pos.mp pos
      obtain ⟨a,b⟩ := mem_filter.mp hp
      obtain ⟨c,d⟩ := mem_filter.mp a
      exact ⟨p,mem_union_left _ (mem_filter.mpr ⟨c,b⟩),d⟩
    have ne : y ≠ r := fun e => yx (mem_insert.mpr (Or.inl e))
    obtain ⟨p,hp,w⟩ := hit y (mem_filter.mpr ⟨yu,(T.2 y r ne).mpr ry⟩)
      (by simp [empty]) (fun a => yp (mem_union_right _ a))
    exact ⟨p,mem_union_right _ hp,w⟩
  obtain ⟨p,hp,w⟩ := found
  exact ⟨p,isub (pi hp),X,xs,Z,zs.trans sdiff_subset,xc,zc,
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp (zs b)).2 (mem_union_left _ a),
    fun a => disjoint_left.mp sep a (pi hp),fun a => (mem_sdiff.mp (zs a)).2 (mem_union_right _ hp),
    r,mem_insert_self _ _,y,hy,sb r ru Y ys yc,cy,(mem_filter.mp (pi hp)).2,w⟩

#print axioms starTight
end SumnerLowDegree.Pin

open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Pin
open Triple Degrees Mixed Run Pivot Sequence
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

theorem tightFork [DecidableRel G.Adj] {n k : ℕ} (ih : Induction.SmallerSumner n)
    (tree : IsOrientedTree D) (tour : G.IsTournament) {B C : Finset W} {v w : W}
    (hv : v ∈ B) (hw : w ∈ C) (cn : C.card < n) (star : IsFan D B v) {U : Finset V}
    (lo : 2 ≤ B.card) (oth : 2 ≤ C.card) (room : 2*B.card+k ≤ U.card+3) (many : 0<k)
    (few : U.card < k*B.card) (lim : U.card ≤ B.card+254)
    (budget : B.card+k+6+(2*C.card-2) ≤ U.card) :
    ∃ p ∈ U, ForkIn G.Adj (Copy D G B v) (Copy D G C w) B.card C.card U p :=
  starTight G.Adj tour (subset_univ U) lo oth room many few lim budget
    (fun _ _ _ ys yc => putFan tree tour hv star ys yc)
    (fun _ _ h => fit ih tree tour hw cn (by omega))

#print axioms tightFork
end SumnerLowDegree.Pin
