import BinarySource
import HallCutScores

open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
  (embeds_induced_forest_of_ih)

namespace SumnerLowDegree.BinaryBranchReserve
open Degrees HallCut VirtualSource

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {L : Finset W} {n : ℕ} {p u : ↥(Lᶜ)} {v : V} {B C : Finset W}

/-- Fix the retained branch `C`. A free ordinary vertex that beats its
attachment cannot have enough free ordinary successors to embed the other
branch `B`: such an embedding would leave a position beating all children
of the virtual source. The other bounds count those competing positions
and the free ordinary successors of the attachment image. -/
theorem fixed_branch_reserve (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2) (P : LeafPlan D L)
    (siblings : ∀ l, P.parent l = p ∧ P.sink l = true)
    (incoming : ∃ r : ↥(Lᶜ), D.Adj r.val p.val) (bad : ¬ Embeds D G)
    (four : #(out G.Adj univ v) = 4) (source : ∀ a : ↥(Lᶜ), ¬ D.Adj a.val u.val)
    (partition : B ∪ C = (Lᶜ).erase u.val) (disjoint : Disjoint B C)
    (separate : ∀ a ∈ B, ∀ d ∈ C, ¬ D.Adj a d ∧ ¬ D.Adj d a)
    (sizeB : 2 ≤ B.card) (z : C)
    (only : ∀ d : C, D.Adj u.val d.val → d = z)
    (g : RigidRoot.onSet D C →g G) (gi : Function.Injective g)
    (ordinary : ∀ d : C, G.Adj (g d) v) :
    let R := inc G.Adj univ v \ (univ.image (fun d : C => g d))
    (∀ t ∈ inc G.Adj R (g z), #(out G.Adj R t) ≤ 2 * B.card - 3) ∧
    #(inc G.Adj R (g z)) ≤ 4 * B.card - 5 ∧
    C.card + 4 ≤ #(out G.Adj R (g z)) + 2 * B.card := by
  classical
  let I := inc G.Adj univ v
  let K := univ.image (fun d : C => g d)
  let R := I \ K
  let A := inc G.Adj R (g z)
  have coreSize : (Lᶜ).card = n-2 := by rw [card_compl,pat,two]
  have cutSize : B.card + C.card = n-3 := by
    rw [← card_union_of_disjoint disjoint,partition,card_erase_of_mem u.property,coreSize]
    omega
  have ksub : K ⊆ I := by
    rintro w hw
    obtain ⟨d,_,rfl⟩ := mem_image.mp hw
    exact mem_filter.mpr ⟨mem_univ _,ordinary d⟩
  have sizeK : K.card = C.card := by
    rw [show K = univ.image (fun d : C => g d) from rfl,
      card_image_of_injective _ gi,card_univ,Fintype.card_coe]
  have sizeI := Degrees.split G.Adj tour (mem_univ v)
  rw [card_univ,host,four] at sizeI
  have sizeR : R.card + C.card = 2*n-7 := by
    rw [show R = I \ K from rfl,card_sdiff_of_subset ksub,sizeK]
    have bound := card_le_card ksub
    change 4 + I.card + 1 = _ at sizeI
    rw [sizeK] at bound
    omega
  have part (a : ↥(Lᶜ)) (au : a ≠ u) (aB : a.val ∉ B) : a.val ∈ C := by
    have h : a.val ∈ B ∪ C := partition.symm ▸
      mem_erase.mpr ⟨fun eq => au (Subtype.ext eq),a.property⟩
    exact (mem_union.mp h).resolve_left aB
  have score (t : V) (ht : t ∈ A) : #(out G.Adj R t) ≤ 2 * B.card - 3 := by
    by_contra! large
    let U := out G.Adj R t
    have tR : t ∈ R := (mem_filter.mp ht).1
    have tz : G.Adj t (g z) := (mem_filter.mp ht).2
    have tI := (mem_sdiff.mp tR).1
    have tv : t ≠ v := fun eq => tour.1 v (eq ▸ (mem_filter.mp tI).2)
    have tK := (mem_sdiff.mp tR).2
    have enough : 2 * B.card - 2 ≤ U.card := by
      change 2 * B.card - 3 < U.card at large
      omega
    obtain ⟨h,hi⟩ := embeds_induced_forest_of_ih ih tree (A := B) (by omega) (by omega)
      tour (U := U) (by omega) enough
    have hR (a : B) : (h a).val ∈ R := (mem_filter.mp (h a).property).1
    have hv (a : B) : G.Adj (h a).val v := (mem_filter.mp (mem_sdiff.mp (hR a)).1).2
    have ht' (a : B) : G.Adj t (h a).val := (mem_filter.mp (h a).property).2
    have gK (d : C) : g d ∈ K := mem_image_of_mem _ (mem_univ d)
    let f (a : ↥(Lᶜ)) : V :=
      if au : a = u then v else
        if aB : a.val ∈ B then (h ⟨a.val,aB⟩).val else g ⟨a.val,part a au aB⟩
    have fu : f u = v := by simp [f]
    have fOrd (a : ↥(Lᶜ)) (au : a ≠ u) : G.Adj (f a) v := by
      by_cases aB : a.val ∈ B
      · simpa only [f,dif_neg au,dif_pos aB] using hv ⟨a.val,aB⟩
      · simpa only [f,dif_neg au,dif_neg aB] using ordinary ⟨a.val,part a au aB⟩
    have fv (a : ↥(Lᶜ)) (au : a ≠ u) : f a ≠ v := fun eq => tour.1 v (eq ▸ fOrd a au)
    have inj : Function.Injective f := by
      intro a d eq
      by_cases au : a = u
      · subst a
        by_contra ad
        exact fv d (Ne.symm ad) (eq.symm.trans fu)
      by_cases du : d = u
      · subst d
        exact (fv a au (eq.trans fu)).elim
      by_cases aB : a.val ∈ B <;> by_cases dB : d.val ∈ B
      · simp only [f,dif_neg au,dif_neg du,dif_pos aB,dif_pos dB] at eq
        exact Subtype.ext (congrArg (fun w : B => w.val) (hi (Subtype.ext eq)))
      · simp only [f,dif_neg au,dif_neg du,dif_pos aB,dif_neg dB] at eq
        exact ((mem_sdiff.mp (hR ⟨a.val,aB⟩)).2 (eq.symm ▸ gK ⟨d.val,part d du dB⟩)).elim
      · simp only [f,dif_neg au,dif_neg du,dif_neg aB,dif_pos dB] at eq
        exact ((mem_sdiff.mp (hR ⟨d.val,dB⟩)).2 (eq ▸ gK ⟨a.val,part a au aB⟩)).elim
      · simp only [f,dif_neg au,dif_neg du,dif_neg aB,dif_neg dB] at eq
        exact Subtype.ext (congrArg (fun w : C => w.val) (gi eq))
    let F : ThreeLeafPin.Copy D L (virtual G v) := ⟨f,by
      intro a d ad
      have du : d ≠ u := fun eq => source a (eq ▸ ad)
      refine ⟨fv d du,?_⟩
      by_cases au : a = u
      · exact Or.inl (au.symm ▸ fu)
      apply Or.inr
      by_cases aB : a.val ∈ B <;> by_cases dB : d.val ∈ B
      · simpa only [f,dif_neg au,dif_neg du,dif_pos aB,dif_pos dB] using
          h.map_adj' (u := ⟨a.val,aB⟩) (v := ⟨d.val,dB⟩) ad
      · exact ((separate _ aB _ (part d du dB)).1 ad).elim
      · exact ((separate _ dB _ (part a au aB)).2 ad).elim
      · simpa only [f,dif_neg au,dif_neg du,dif_neg aB,dif_neg dB] using
          g.map_adj' (u := ⟨a.val,part a au aB⟩) (v := ⟨d.val,part d du dB⟩) ad⟩
    have free (a : ↥(Lᶜ)) : F a ≠ t := by
      change f a ≠ t
      by_cases au : a = u
      · simpa only [f,dif_pos au] using tv.symm
      by_cases aB : a.val ∈ B
      · exact fun eq => tour.1 t ((show (h ⟨a.val,aB⟩).val = t by
          simpa only [f,dif_neg au,dif_pos aB] using eq) ▸ ht' ⟨a.val,aB⟩)
      · exact fun eq => tK ((show g ⟨a.val,part a au aB⟩ = t by
          simpa only [f,dif_neg au,dif_neg aB] using eq) ▸ gK ⟨a.val,part a au aB⟩)
    have zone (a : ↥(Lᶜ)) : F a = v ∨ G.Adj (F a) v := by
      by_cases au : a = u
      · exact Or.inl (au.symm ▸ fu)
      · exact Or.inr (fOrd a au)
    obtain ⟨a,ua,at'⟩ := BinarySource.children_cover_unused_ordinary hn ih pat tree host tour
      two P siblings incoming bad F inj fu zone t (mem_filter.mp tI).2 free
    have au : a ≠ u := fun eq => source u (eq ▸ ua)
    have ta : G.Adj t (F a) := by
      by_cases aB : a.val ∈ B
      · change G.Adj t (f a)
        simpa only [f,dif_neg au,dif_pos aB] using ht' ⟨a.val,aB⟩
      · change G.Adj t (f a)
        have az := only ⟨a.val,part a au aB⟩ ua
        simpa only [f,dif_neg au,dif_neg aB,az] using tz
    exact (tour.2 _ _ (free a).symm).mp ta at'
  have cap : A.card ≤ 4 * B.card - 5 := by
    by_cases nonempty : A.Nonempty
    · let rev : Digraph V := ⟨fun x y => G.Adj y x⟩
      let _ : DecidableRel rev.Adj := fun x y => inferInstanceAs (Decidable (G.Adj y x))
      obtain ⟨t,ht,avg⟩ := exists_at_most_average (G := rev)
        (Reversal.reverseTour G.Adj tour) A nonempty
      change 2 * #(inc G.Adj A t) + 1 ≤ A.card at avg
      have internal := Degrees.split G.Adj tour ht
      have sub : out G.Adj A t ⊆ out G.Adj R t := by
        intro w hw
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hw).1).1,(mem_filter.mp hw).2⟩
      have room := card_le_card sub
      have bound := score t ht
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]
  have zR : g z ∉ R := fun h => (mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_univ z))
  have cover : A ∪ out G.Adj R (g z) = R := by
    ext w
    by_cases wR : w ∈ R
    · have wz : w ≠ g z := fun eq => zR (eq ▸ wR)
      simp only [A,mem_union,inc,out,mem_filter,wR,true_and,iff_true]
      exact (em (G.Adj w (g z))).imp id ((tour.2 _ _ wz.symm).mpr)
    · simp [A,inc,out,wR]
  have dis : Disjoint A (out G.Adj R (g z)) := by
    apply disjoint_left.mpr
    intro w hw ho
    have wR : w ∈ R := (mem_filter.mp hw).1
    have wz : w ≠ g z := fun eq => zR (eq ▸ wR)
    exact (tour.2 _ _ wz).mp (mem_filter.mp hw).2 (mem_filter.mp ho).2
  have count := card_union_of_disjoint dis
  rw [cover] at count
  change (∀ t ∈ A, #(out G.Adj R t) ≤ 2 * B.card - 3) ∧
    A.card ≤ 4 * B.card - 5 ∧ C.card + 4 ≤ #(out G.Adj R (g z)) + 2 * B.card
  exact ⟨score,cap,by omega⟩

#print axioms fixed_branch_reserve

end SumnerLowDegree.BinaryBranchReserve
