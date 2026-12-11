import VirtualSiblings

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.BinaryChildSwitch
open Degrees HallCut VirtualSource

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}
    {n : ℕ} {p u y z : ↥(Lᶜ)} {v : V}

/-- Move the binary source to the former image of a pendant sink child.
A color beaten by that image takes the child, while the pivot and a second
color take the deferred siblings. No assumption on the size or orientation
of an attaching region is needed. -/
theorem embeds_of_dominant_pendant_child (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2) (P : LeafPlan D L)
    (siblings : ∀ l, P.parent l = p ∧ P.sink l = true)
    (f : ThreeLeafPin.Copy D L (virtual G v)) (fi : Function.Injective f) (uv : f u = v)
    (zone : ∀ a, f a = v ∨ G.Adj (f a) v)
    (uy : D.Adj u.val y.val) (uz : D.Adj u.val z.val)
    (binary : ∀ b : ↥(Lᶜ), D.Adj u.val b.val → b = y ∨ b = z)
    (sink : ∀ a : ↥(Lᶜ), ¬ D.Adj y.val a.val)
    (parent : ∀ a : ↥(Lᶜ), D.Adj a.val y.val → a = u)
    (yp : y ≠ p) (dominant : G.Adj (f y) (f z))
    (wide : 2 ≤ #(out G.Adj (out G.Adj univ v) (f y))) : Embeds D G := by
  classical
  by_contra bad
  have yv : f y ≠ v := (f.map_adj' uy).1
  have zv : f z ≠ v := (f.map_adj' uz).1
  have yu : y ≠ u := fun eq => yv (eq ▸ uv)
  have zy : z ≠ y := fun eq => tour.1 (f y) (eq ▸ dominant)
  have source (a : ↥(Lᶜ)) (au : D.Adj a.val u.val) : False :=
    (f.map_adj' au).1 uv
  have ord (a : ↥(Lᶜ)) (au : a ≠ u) : G.Adj (f a) v :=
    (zone a).resolve_left (fun e => au (fi (e.trans uv.symm)))
  obtain ⟨r,vr,rp⟩ : ∃ r, G.Adj v r ∧
      G.Adj (if p = u then f y else f p) r := by
    by_cases pu : p = u
    · obtain ⟨r,hr⟩ := card_pos.mp (show 0 < #(out G.Adj (out G.Adj univ v) (f y)) by omega)
      exact ⟨r,(mem_filter.mp (mem_filter.mp hr).1).2,by simpa [pu] using (mem_filter.mp hr).2⟩
    · obtain ⟨l,hl⟩ := card_pos.mp (show 0 < L.card by omega)
      let a : L := ⟨l,hl⟩
      have par := congrArg Subtype.val (siblings a).1
      have pa : D.Adj p.val l := ((P.arcs a p.val).1).mpr ⟨par.symm,(siblings a).2⟩
      have leaf : (∀ x, D.Adj x l → x = p.val) ∧ (∀ x, ¬ D.Adj l x) :=
        ⟨fun x xa => ((P.arcs a x).1.mp xa).1.trans par,
          (sink_of_plan P a (siblings a).2).2⟩
      obtain ⟨r,vr,pr,_,_⟩ := FilteredFanWitness.common_scored_successor (by omega)
        ih pat tree host tour p.val l pa leaf bad v (f p)
      exact ⟨r,vr,by simpa [pu] using pr⟩
  let S := out G.Adj (out G.Adj univ v) (f y)
  obtain ⟨q,hq,qr⟩ : ∃ q ∈ S, q ≠ r := by
    by_contra! only
    have cap := card_le_card (show S ⊆ {r} from fun a ha => mem_singleton.mpr (only a ha))
    rw [card_singleton] at cap
    exact (not_le_of_gt wide) cap
  have vq := (mem_filter.mp (mem_filter.mp hq).1).2
  have yq := (mem_filter.mp hq).2
  have freshColor {c : V} (vc : G.Adj v c) (a : ↥(Lᶜ)) : f a ≠ c := by
    intro eq
    have cv : c ≠ v := fun e => tour.1 v (e ▸ vc)
    rcases zone a with av | av
    · exact cv (eq.symm.trans av)
    · exact (tour.2 _ _ cv.symm).mp vc (eq ▸ av)
  have qFree : q ∉ coreImage (fun a => f a) := by
    rintro h
    obtain ⟨a,_,eq⟩ := mem_image.mp h
    exact freshColor vq a eq
  have qv : q ≠ v := fun e => tour.1 v (e ▸ vq)
  obtain ⟨g,gi,first,imageG⟩ := exists_core_image_switch f fi y q (sink y) qFree
    (fun a ya => (sink a ya).elim) (fun a ay => ⟨qv,Or.inl ((parent a ay).symm ▸ uv)⟩)
  have oldYFree : f y ∉ coreImage (fun a => g a) := by
    simp [imageG,freshColor vq y]
  obtain ⟨h,hi,second,_⟩ := exists_core_image_switch g gi u (f y) (source u) oldYFree
    (fun a ua => by
      rcases binary a ua with rfl | rfl
      · rw [first,if_pos rfl]
        exact ⟨qv,Or.inr yq⟩
      · rw [first,if_neg zy]
        exact ⟨zv,Or.inr dominant⟩)
    (fun a au => (source a au).elim)
  have value (a : ↥(Lᶜ)) : h a = if a = u then f y else if a = y then q else f a := by
    rw [second, first]
  have inside (a : ↥(Lᶜ)) : h a = q ∨ G.Adj (h a) v := by
    rw [value]
    by_cases au : a = u
    · exact Or.inr (by simpa only [if_pos au] using ord y yu)
    · by_cases ay : a = y
      · exact Or.inl (by simp only [if_neg au,if_pos ay])
      · exact Or.inr (by simpa only [if_neg au,if_neg ay] using ord a au)
  have noPivot (a : ↥(Lᶜ)) : h a ≠ v := by
    intro e
    exact (inside a).elim (fun aq => qv (aq.symm.trans e))
      (fun av => tour.1 v (by simpa only [e] using av))
  let k : ThreeLeafPin.Copy D L G := ⟨h,fun {a b} ab => (h.map_adj' ab).2.resolve_left (noPivot a)⟩
  have hParent : h p = if p = u then f y else f p := by
    simp [value,yp.symm]
  have parentPivot : G.Adj (h p) v := by
    rw [hParent]
    by_cases pu : p = u
    · simpa only [if_pos pu] using ord y yu
    · simpa only [if_neg pu] using ord p pu
  have vFree : v ∉ coreImage (fun a => k a) := by
    rintro used
    obtain ⟨a,_,eq⟩ := mem_image.mp used
    exact noPivot a eq
  have rv : r ≠ v := fun e => tour.1 v (e ▸ vr)
  have rFree : r ∉ coreImage (fun a => k a) := by
    rintro used
    obtain ⟨a,_,eq⟩ := mem_image.mp used
    have hits : h a = r := eq
    exact (inside a).elim (fun aq => qr (aq.symm.trans hits))
      (fun av => (tour.2 _ _ rv.symm).mp vr (hits ▸ av))
  have sub : ({v,r} : Finset V) ⊆ out G.Adj (coreImage (fun a => k a))ᶜ (k p) :=
    insert_subset (mem_filter.mpr ⟨mem_compl.mpr vFree,parentPivot⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_compl.mpr rFree,hParent.symm ▸ rp⟩))
  have count := card_le_card sub
  rw [card_pair rv.symm] at count
  have few := ThreeLeafPin.few_free P p siblings k hi bad
  omega

#print axioms embeds_of_dominant_pendant_child

end SumnerLowDegree.BinaryChildSwitch
