import OrderedPacking
import FanReservoir
import RigidRoot
import ThreeLeafPin

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.SingleCenterPacking
open Degrees HallCut

/-- Vertices isolated within a side supply the spare room needed to pack
larger pieces before those isolated vertices are placed. -/
theorem fits_of_isolated_slack {W : Type} [DecidableEq W] {D : Digraph W}
    {A Q : Finset W} {m : ℕ} (qa : Q ⊆ A) (room : m-2 ≤ Q.card)
    (alone : ∀ x ∈ Q, ∀ y ∈ A, x ≠ y → ¬ D.Adj x y ∧ ¬ D.Adj y x)
    (pieces : FanResidual.HasSmallPieces D (A \ Q) m) :
    FanResidual.FitsAvailableRoom D A A.card := by
  classical
  intro S sa pos
  by_cases found : (S ∩ Q).Nonempty
  · obtain ⟨x,hx⟩ := found
    obtain ⟨xs,xq⟩ := mem_inter.mp hx
    refine ⟨{x},singleton_subset_iff.mpr xs,⟨x,mem_singleton_self _⟩,
      by simpa using card_le_card sa,?_⟩
    intro u hu y hy
    have ux := mem_singleton.mp hu
    subst u
    obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
    exact alone x xq y (sa ys) (fun e => yn (mem_singleton.mpr e.symm))
  · have sub : S ⊆ A \ Q := by
      intro x xs
      exact mem_sdiff.mpr ⟨sa xs,fun xq => found ⟨x,mem_inter.mpr ⟨xs,xq⟩⟩⟩
    obtain ⟨B,bs,bp,bm,cross⟩ := pieces S sub pos
    have cap := card_le_card sub
    rw [card_sdiff_of_subset qa] at cap
    have := card_le_card qa
    exact ⟨B,bs,bp,by omega,cross⟩

variable {V : Type} [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

/-- Both positive demands can use the one-vertex saving in `FanReservoir`.
For a single positive demand use the low-score bound directly. -/
theorem exists_center_with_room (tour : G.IsTournament) (U : Finset V) (pos : U.Nonempty)
    (i o : ℕ) (room : 2*i + 2*o ≤ U.card + 1)
    (boundary : (0 < i ∧ 0 < o) ∨ 2*i + 2*o ≤ U.card) :
    ∃ x ∈ U, i ≤ #(inc G.Adj U x) ∧ o ≤ #(out G.Adj U x) := by
  classical
  by_cases ip : 0 < i <;> by_cases op : 0 < o
  · obtain ⟨x,hx,outRoom,inRoom⟩ :=
      FanReservoir.exists_reservoir_center tour U op ip (by omega)
    exact ⟨x,hx,inRoom,outRoom⟩
  · have cap := boundary.resolve_left (fun both => op both.2)
    have few : #(U.filter (fun x => #(inc G.Adj U x) < i)) < 2*i :=
      FanReservoir.low_score_card_lt_on (fun a b => G.Adj b a)
        (Reversal.reverseTour G.Adj tour) U ip
    by_contra! bad
    have all : U ⊆ U.filter (fun x => #(inc G.Adj U x) < i) := by
      intro x hx
      refine mem_filter.mpr ⟨hx,?_⟩
      by_contra! enough
      have h := bad x hx enough
      omega
    have := card_le_card all
    omega
  · have cap := boundary.resolve_left (fun both => ip both.1)
    have few := FanReservoir.low_score_card_lt_on G.Adj tour U op
    by_contra! bad
    have all : U ⊆ U.filter (fun x => #(out G.Adj U x) < o) := by
      intro x hx
      exact mem_filter.mpr ⟨hx,by have h := bad x hx (by omega); omega⟩
    have := card_le_card all
    omega
  · obtain ⟨x,hx⟩ := pos
    exact ⟨x,hx,by omega,by omega⟩

variable [Fintype V] {W : Type} [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj]

/-- Pack the incoming and outgoing parts of an induced subforest into the
corresponding neighborhoods of a fixed center. -/
theorem pack_at_center {n : ℕ} (ih : Induction.SmallerSumner n)
    (tree : IsOrientedTree D) (tour : G.IsTournament)
    (A B C : Finset W) (z : A) (part : B ∪ C = A.erase z.val) (dis : Disjoint B C)
    (cross : ∀ a ∈ B, ∀ b ∈ C, ¬ D.Adj a b ∧ ¬ D.Adj b a)
    (toCenter : ∀ a : A, D.Adj a.val z.val → a.val ∈ B)
    (fromCenter : ∀ a : A, D.Adj z.val a.val → a.val ∈ C)
    (small : A.card ≤ n) (U : Finset V) (x : V) (hx : x ∈ U)
    (roomB : FanResidual.FitsAvailableRoom D B #(inc G.Adj U x))
    (roomC : FanResidual.FitsAvailableRoom D C #(out G.Adj U x)) :
    ∃ f : RigidRoot.onSet D A →g RigidRoot.onSet G U, Function.Injective f := by
  classical
  have subB : B ⊆ A.erase z.val := by rw [← part]; exact subset_union_left
  have subC : C ⊆ A.erase z.val := by rw [← part]; exact subset_union_right
  have erased : (A.erase z.val).card = A.card - 1 := card_erase_of_mem z.property
  have pos : 0 < A.card := card_pos.mpr ⟨z.val,z.property⟩
  have sizeB := card_le_card subB
  have sizeC := card_le_card subC
  obtain ⟨f,fi⟩ := FanResidual.pack_by_available_room ih tree tour B
    (inc G.Adj U x) (by omega) roomB
  obtain ⟨g,gi⟩ := FanResidual.pack_by_available_room ih tree tour C
    (out G.Adj U x) (by omega) roomC
  let F (a : B) : U := ⟨(f a).val,(mem_filter.mp (f a).property).1⟩
  let H (a : C) : U := ⟨(g a).val,(mem_filter.mp (g a).property).1⟩
  have F_in (a : B) : G.Adj (F a).val x := (mem_filter.mp (f a).property).2
  have H_out (a : C) : G.Adj x (H a).val := (mem_filter.mp (g a).property).2
  let center : U := ⟨x,hx⟩
  have F_ne (a : B) : F a ≠ center := by
    intro e
    have eq : (F a).val = x := congrArg Subtype.val e
    exact tour.1 x (eq ▸ F_in a)
  have H_ne (a : C) : H a ≠ center := by
    intro e
    have eq : (H a).val = x := congrArg Subtype.val e
    exact tour.1 x (eq ▸ H_out a)
  have apart (a : B) (b : C) : F a ≠ H b := by
    intro eq
    have av := F_in a
    have xv := H_out b
    have xb : x ≠ (H b).val := fun e => tour.1 _ (e ▸ xv)
    exact (tour.2 _ _ xb).mp xv (congrArg Subtype.val eq ▸ av)
  have branches (a : A) (ne : a ≠ z) : a.val ∈ B ∨ a.val ∈ C :=
    mem_union.mp (part.symm ▸ mem_erase.mpr ⟨fun e => ne (Subtype.ext e),a.property⟩)
  let image (a : A) : U := if az : a = z then center else
    if ab : a.val ∈ B then F ⟨a.val,ab⟩ else H ⟨a.val,(branches a az).resolve_left ab⟩
  have root : image z = center := dif_pos rfl
  have left (a : A) (ha : a.val ∈ B) : image a = F ⟨a.val,ha⟩ := by
    have az : a ≠ z := fun e => (mem_erase.mp (subB ha)).1 (congrArg Subtype.val e)
    simp [image,az,ha]
  have right (a : A) (ha : a.val ∈ C) : image a = H ⟨a.val,ha⟩ := by
    have az : a ≠ z := fun e => (mem_erase.mp (subC ha)).1 (congrArg Subtype.val e)
    have ab : a.val ∉ B := fun hb => disjoint_left.mp dis hb ha
    simp [image,az,ab]
  have rootFresh {a : A} (az : a ≠ z) : image a ≠ center := by
    rcases branches a az with ab | ac
    · rw [left a ab]; exact F_ne _
    · rw [right a ac]; exact H_ne _
  refine ⟨⟨image,?_⟩,?_⟩
  · intro a b arc
    change D.Adj a.val b.val at arc
    change G.Adj (image a).val (image b).val
    by_cases az : a = z
    · subst a
      have bc := fromCenter b arc
      rw [root,right b bc]
      exact H_out _
    by_cases bz : b = z
    · subst b
      have ab := toCenter a arc
      rw [left a ab,root]
      exact F_in _
    rcases branches a az with ab | ac <;> rcases branches b bz with bb | bc
    · rw [left a ab,left b bb]
      exact f.map_adj' (u := ⟨_,ab⟩) (v := ⟨_,bb⟩) arc
    · exact ((cross _ ab _ bc).1 arc).elim
    · exact ((cross _ bb _ ac).2 arc).elim
    · rw [right a ac,right b bc]
      exact g.map_adj' (u := ⟨_,ac⟩) (v := ⟨_,bc⟩) arc
  · intro a b eq
    change image a = image b at eq
    by_cases az : a = z
    · by_contra ne
      exact rootFresh (fun bz => ne (az.trans bz.symm)) (by simpa only [az,root] using eq.symm)
    by_cases bz : b = z
    · exact (rootFresh az (by simpa only [bz,root] using eq)).elim
    rcases branches a az with ab | ac <;> rcases branches b bz with bb | bc
    · rw [left a ab,left b bb] at eq
      have values : (f ⟨a.val,ab⟩).val = (f ⟨b.val,bb⟩).val :=
        congrArg (fun w : U => w.val) eq
      exact Subtype.ext (congrArg (fun w : B => w.val) (fi (Subtype.ext values)))
    · exact (apart ⟨_,ab⟩ ⟨_,bc⟩ ((left a ab).symm.trans (eq.trans (right b bc)))).elim
    · exact (apart ⟨_,bb⟩ ⟨_,ac⟩ ((left b bb).symm.trans (eq.symm.trans (right a ac)))).elim
    · rw [right a ac,right b bc] at eq
      have values : (g ⟨a.val,ac⟩).val = (g ⟨b.val,bc⟩).val :=
        congrArg (fun w : U => w.val) eq
      exact Subtype.ext (congrArg (fun w : C => w.val) (gi (Subtype.ext values)))

/-- The two directional packing budgets can be chosen independently.  They
need not coincide with the orders of the two parts. -/
theorem pack_around_center {n : ℕ} (ih : Induction.SmallerSumner n)
    (tree : IsOrientedTree D) (tour : G.IsTournament)
    (A B C : Finset W) (z : A) (part : B ∪ C = A.erase z.val) (dis : Disjoint B C)
    (cross : ∀ a ∈ B, ∀ b ∈ C, ¬ D.Adj a b ∧ ¬ D.Adj b a)
    (toCenter : ∀ a : A, D.Adj a.val z.val → a.val ∈ B)
    (fromCenter : ∀ a : A, D.Adj z.val a.val → a.val ∈ C)
    (small : A.card ≤ n) (U : Finset V) (pos : U.Nonempty) (i o : ℕ)
    (room : 2*i + 2*o ≤ U.card + 1)
    (boundary : (0 < i ∧ 0 < o) ∨ 2*i + 2*o ≤ U.card)
    (roomB : FanResidual.FitsAvailableRoom D B i)
    (roomC : FanResidual.FitsAvailableRoom D C o) :
    ∃ f : RigidRoot.onSet D A →g RigidRoot.onSet G U, Function.Injective f := by
  obtain ⟨x,hx,inRoom,outRoom⟩ := exists_center_with_room tour U pos i o room boundary
  apply pack_at_center ih tree tour A B C z part dis cross toCenter fromCenter small U x hx
  · intro S sub ne
    obtain ⟨T,ts,tp,cap,separate⟩ := roomB S sub ne
    exact ⟨T,ts,tp,cap.trans inRoom,separate⟩
  · intro S sub ne
    obtain ⟨T,ts,tp,cap,separate⟩ := roomC S sub ne
    exact ⟨T,ts,tp,cap.trans outRoom,separate⟩

/-- If the pieces on each side of a vertex pack within their respective
orders, then the whole tree embeds under smaller-order Sumner induction. -/
theorem embeds_of_center_with_exact_room {n : ℕ} (hn : 2 ≤ n)
    (ih : Induction.SmallerSumner n) (pat : Fintype.card W = n)
    (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (B C : Finset W) (z : W) (part : B ∪ C = univ.erase z) (dis : Disjoint B C)
    (cross : ∀ a ∈ B, ∀ b ∈ C, ¬ D.Adj a b ∧ ¬ D.Adj b a)
    (toCenter : ∀ a, D.Adj a z → a ∈ B) (fromCenter : ∀ a, D.Adj z a → a ∈ C)
    (roomB : FanResidual.FitsAvailableRoom D B B.card)
    (roomC : FanResidual.FitsAvailableRoom D C C.card) : Embeds D G := by
  classical
  have size : B.card + C.card = n-1 := by
    rw [← card_union_of_disjoint dis, part, card_erase_of_mem (mem_univ z),card_univ,pat]
  have pos : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ,host]; omega)
  obtain ⟨f,fi⟩ := pack_around_center ih tree tour univ B C ⟨z,mem_univ z⟩ part dis cross
    (fun a => toCenter a.val) (fun a => fromCenter a.val) (by simp [pat]) univ pos B.card C.card
    (by rw [card_univ,host]; omega) (Or.inr (by rw [card_univ,host]; omega)) roomB roomC
  let g : D →g G := ⟨fun a => (f ⟨a,mem_univ a⟩).val,
    fun {a b} arc => f.map_adj' (u := ⟨a,mem_univ a⟩) (v := ⟨b,mem_univ b⟩) arc⟩
  exact ⟨g,fun _ _ eq => congrArg Subtype.val (fi (Subtype.ext eq))⟩

/-- At an outdegree-four pivot, two deferred sibling sinks buy the sharp
one-vertex saving if the pruned center has two nonempty directions. -/
theorem embeds_of_pruned_center_with_exact_room {n : ℕ} (hn : 5 ≤ n)
    (ih : Induction.SmallerSumner n) (pat : Fintype.card W = n)
    (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (v : V) (four : #(out G.Adj univ v) = 4) {L : Finset W} (two : L.card = 2)
    (P : LeafPlan D L) (p : ↥(Lᶜ)) (siblings : ∀ l, P.parent l = p ∧ P.sink l = true)
    (B C : Finset W) (z : ↥(Lᶜ)) (part : B ∪ C = (Lᶜ).erase z.val) (dis : Disjoint B C)
    (cross : ∀ a ∈ B, ∀ b ∈ C, ¬ D.Adj a b ∧ ¬ D.Adj b a)
    (toCenter : ∀ a : ↥(Lᶜ), D.Adj a.val z.val → a.val ∈ B)
    (fromCenter : ∀ a : ↥(Lᶜ), D.Adj z.val a.val → a.val ∈ C)
    (bpos : B.Nonempty) (cpos : C.Nonempty)
    (roomB : FanResidual.FitsAvailableRoom D B B.card)
    (roomC : FanResidual.FitsAvailableRoom D C C.card) : Embeds D G := by
  classical
  let I := inc G.Adj univ v
  have core : (Lᶜ).card = n-2 := by rw [card_compl,pat,two]
  have size : B.card + C.card = n-3 := by
    rw [← card_union_of_disjoint dis,part,card_erase_of_mem z.property,core]
    omega
  have sizeI := Degrees.split G.Adj tour (mem_univ v)
  rw [card_univ,host,four] at sizeI
  change 4 + I.card + 1 = 2*n-2 at sizeI
  obtain ⟨g,gi⟩ := pack_around_center ih tree tour (Lᶜ) B C z part dis cross toCenter fromCenter
    (by omega) I (card_pos.mp (by omega)) B.card C.card (by omega)
    (Or.inl ⟨card_pos.mpr bpos,card_pos.mpr cpos⟩) roomB roomC
  let f : ThreeLeafPin.Copy D L G := ⟨fun a => (g a).val,fun {_ _} arc => g.map_adj' arc⟩
  have fi : Function.Injective f := fun _ _ e => gi (Subtype.ext e)
  have ordinary (a : ↥(Lᶜ)) : G.Adj (f a) v := (mem_filter.mp (g a).property).2
  by_contra bad
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < L.card by omega)
  let l : L := ⟨s,hs⟩
  have parent := congrArg Subtype.val (siblings l).1
  have ps : D.Adj p.val s := ((P.arcs l p.val).1).mpr ⟨parent.symm,(siblings l).2⟩
  have leaf : (∀ a, D.Adj a s → a = p.val) ∧ (∀ a, ¬ D.Adj s a) :=
    ⟨fun a as' => ((P.arcs l a).1.mp as').1.trans parent,
      fun a sa => by simpa [(siblings l).2] using ((P.arcs l a).2.mp sa).2⟩
  obtain ⟨q,vq,pq,_,_⟩ := FilteredFanWitness.common_scored_successor (by omega) ih pat tree host
    tour p.val s ps leaf bad v (f p)
  let K := coreImage (fun a => f a)
  have vq' : v ≠ q := fun e => tour.1 q (e ▸ vq)
  have vFree : v ∉ K := by
    rintro used
    obtain ⟨a,_,eq⟩ := mem_image.mp used
    exact tour.1 v (eq ▸ ordinary a)
  have qFree : q ∉ K := by
    rintro used
    obtain ⟨a,_,eq⟩ := mem_image.mp used
    exact (tour.2 v q vq').mp vq (eq ▸ ordinary a)
  have sub : ({v,q} : Finset V) ⊆ out G.Adj Kᶜ (f p) :=
    insert_subset (mem_filter.mpr ⟨mem_compl.mpr vFree,ordinary p⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_compl.mpr qFree,pq⟩))
  have count := card_le_card sub
  rw [card_pair vq'] at count
  have few := ThreeLeafPin.few_free P p siblings f fi bad
  change #(out G.Adj Kᶜ (f p)) < L.card at few
  omega

#print axioms fits_of_isolated_slack
#print axioms exists_center_with_room
#print axioms pack_at_center
#print axioms pack_around_center
#print axioms embeds_of_center_with_exact_room
#print axioms embeds_of_pruned_center_with_exact_room

end SumnerLowDegree.SingleCenterPacking
