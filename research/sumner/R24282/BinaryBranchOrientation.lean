import BinaryBranchReserve

open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
  (embeds_induced_forest_of_ih)

namespace SumnerLowDegree.BinaryBranchOrientation
open Degrees HallCut VirtualSource

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {L : Finset W} {n : ℕ} {p u : ↥(Lᶜ)} {v : V} {B C : Finset W}

omit [Fintype V] in
/-- At most `b` vertices dominate a subtournament on at most `4*b-5`
vertices when `b` is at least two. -/
private theorem dominating_set (tour : G.IsTournament) (b : ℕ) (hb : 2 ≤ b)
    (A : Finset V) (small : A.card ≤ 4*b-5) :
    ∃ T ⊆ A, T.card ≤ b ∧ ∀ t ∈ A \ T, ∃ q ∈ T, G.Adj q t := by
  classical
  induction b using Nat.strong_induction_on generalizing A with
  | h b ih =>
    by_cases nonempty : A.Nonempty
    · let rev : Digraph V := ⟨fun x y => G.Adj y x⟩
      let _ : DecidableRel rev.Adj := fun x y => inferInstanceAs (Decidable (G.Adj y x))
      obtain ⟨x,hx,avg⟩ := exists_at_most_average (G := rev)
        (Reversal.reverseTour G.Adj tour) A nonempty
      let R := inc G.Adj A x
      change 2 * R.card + 1 ≤ A.card at avg
      have rsub : R ⊆ A := filter_subset _ _
      have xR : x ∉ R := fun h => tour.1 x (mem_filter.mp h).2
      have extend (S : Finset V) (sub : S ⊆ R) (size : S.card < b)
          (dom : ∀ t ∈ R \ S, ∃ q ∈ S, G.Adj q t) :
          ∃ T ⊆ A, T.card ≤ b ∧ ∀ t ∈ A \ T, ∃ q ∈ T, G.Adj q t := by
        refine ⟨insert x S,insert_subset hx (sub.trans rsub),?_,?_⟩
        · rw [card_insert_of_notMem (fun hxS => xR (sub hxS))]
          omega
        intro t ht
        have ⟨tA,tn⟩ := mem_sdiff.mp ht
        have tn' : t ≠ x ∧ t ∉ S := by simpa only [mem_insert,not_or] using tn
        by_cases tr : t ∈ R
        · obtain ⟨q,hq,qt⟩ := dom t (mem_sdiff.mpr ⟨tr,tn'.2⟩)
          exact ⟨q,mem_insert_of_mem hq,qt⟩
        · exact ⟨x,mem_insert_self _ _,(tour.2 _ _ tn'.1.symm).mpr
            (fun tx => tr (mem_filter.mpr ⟨tA,tx⟩))⟩
      by_cases base : b = 2
      · exact extend R Subset.rfl (by omega) fun _ ht =>
          ((mem_sdiff.mp ht).2 (mem_sdiff.mp ht).1).elim
      · obtain ⟨T,sub,size,dom⟩ := ih (b-1) (by omega) (by omega) R (by omega)
        exact extend T sub (by omega) dom
    · exact ⟨∅,empty_subset _,by simp,by simp [not_nonempty_iff_eq_empty.mp nonempty]⟩

/-- Keep the ordinary copy of `C` and choose a disjoint ordinary copy of
`B` whose attachment image is beaten by the fixed attachment image of `C`.
The new copy avoids the prescribed positions, within the deletion budget. -/
theorem fixed_branch_dominates_other (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2) (P : LeafPlan D L)
    (siblings : ∀ l, P.parent l = p ∧ P.sink l = true)
    (incoming : ∃ r : ↥(Lᶜ), D.Adj r.val p.val) (bad : ¬ Embeds D G)
    (four : #(out G.Adj univ v) = 4) (source : ∀ a : ↥(Lᶜ), ¬ D.Adj a.val u.val)
    (partition : B ∪ C = (Lᶜ).erase u.val) (disjoint : Disjoint B C)
    (separate : ∀ a ∈ B, ∀ d ∈ C, ¬ D.Adj a d ∧ ¬ D.Adj d a)
    (sizeB : 2 ≤ B.card) (y : B) (z : C)
    (children : ∀ a : ↥(Lᶜ), D.Adj u.val a.val ↔ a.val = y.val ∨ a.val = z.val)
    (g : RigidRoot.onSet D C →g G) (gi : Function.Injective g)
    (ordinary : ∀ d : C, G.Adj (g d) v) (S : Finset V)
    (room : B.card + S.card ≤ C.card + 1) :
    let R := inc G.Adj univ v \ (univ.image (fun d : C => g d))
    ∃ h : RigidRoot.onSet D B →g G, Function.Injective h ∧
      (∀ a : B, h a ∈ R \ S) ∧ G.Adj (g z) (h y) := by
  classical
  let I := inc G.Adj univ v
  let K := univ.image (fun d : C => g d)
  let R := I \ K
  let A := inc G.Adj R (g z)
  have retained {x : W} (hx : x ∈ B ∪ C) : x ∈ Lᶜ := (mem_erase.mp (partition ▸ hx)).2
  have onlyC (d : C) (ud : D.Adj u.val d.val) : d = z := by
    let a : ↥(Lᶜ) := ⟨d.val,retained (mem_union_right _ d.property)⟩
    rcases (children a).mp ud with dy | dz
    · exact (disjoint_left.mp disjoint (dy.symm ▸ y.property) d.property).elim
    · exact Subtype.ext dz
  have reserve := BinaryBranchReserve.fixed_branch_reserve hn ih pat tree host tour two P
    siblings incoming bad four source partition disjoint separate sizeB z onlyC g gi ordinary
  obtain ⟨T,tA,tSize,dom⟩ := dominating_set tour B.card sizeB A reserve.2.1
  let U := (R \ T) \ S
  have gK (d : C) : g d ∈ K := mem_image_of_mem _ (mem_univ d)
  have kI : K ⊆ I := by
    rintro w hw
    obtain ⟨d,_,rfl⟩ := mem_image.mp hw
    exact mem_filter.mpr ⟨mem_univ _,ordinary d⟩
  have tR : T ⊆ R := tA.trans (filter_subset _ _)
  have coreSize : (Lᶜ).card = n-2 := by rw [card_compl,pat,two]
  have cutSize : B.card + C.card = n-3 := by
    rw [← card_union_of_disjoint disjoint,partition,card_erase_of_mem u.property,coreSize]
    omega
  have sizeK : K.card = C.card := by
    rw [show K = univ.image (fun d : C => g d) from rfl,
      card_image_of_injective _ gi,card_univ,Fintype.card_coe]
  have sizeI := Degrees.split G.Adj tour (mem_univ v)
  rw [card_univ,host,four] at sizeI
  change 4 + I.card + 1 = 2*n-2 at sizeI
  have sizeR : R.card = I.card - K.card := card_sdiff_of_subset kI
  have sizeRT : (R \ T).card = R.card - T.card := card_sdiff_of_subset tR
  have sizeU : (R \ T).card - S.card ≤ U.card := le_card_sdiff ..
  have kBound := card_le_card kI
  have tBound := card_le_card tR
  obtain ⟨h,hi⟩ := embeds_induced_forest_of_ih ih tree (A := B) (by omega) (by omega)
    tour (U := U) (by omega) (by omega)
  have hRT (a : B) : (h a).val ∈ R \ T := (mem_sdiff.mp (h a).property).1
  have hR (a : B) : (h a).val ∈ R := (mem_sdiff.mp (hRT a)).1
  have hv (a : B) : G.Adj (h a).val v := (mem_filter.mp (mem_sdiff.mp (hR a)).1).2
  have part (a : ↥(Lᶜ)) (au : a ≠ u) (aB : a.val ∉ B) : a.val ∈ C := by
    have h : a.val ∈ B ∪ C := partition.symm ▸
      mem_erase.mpr ⟨fun eq => au (Subtype.ext eq),a.property⟩
    exact (mem_union.mp h).resolve_left aB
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
  have zone (a : ↥(Lᶜ)) : F a = v ∨ G.Adj (F a) v := by
    by_cases au : a = u
    · exact Or.inl (au.symm ▸ fu)
    · exact Or.inr (fOrd a au)
  have hWins (t : V) (ht : t ∈ T) : G.Adj (h y).val t := by
    have tI := (mem_sdiff.mp (tR ht)).1
    have tv := (mem_filter.mp tI).2
    have tK := (mem_sdiff.mp (tR ht)).2
    have fresh (a : ↥(Lᶜ)) : F a ≠ t := by
      change f a ≠ t
      by_cases au : a = u
      · simpa only [f,dif_pos au] using (fun e : v = t => tour.1 v (e.symm ▸ tv))
      by_cases aB : a.val ∈ B
      · simp only [f,dif_neg au,dif_pos aB]
        exact fun eq => (mem_sdiff.mp (hRT ⟨a.val,aB⟩)).2 (eq.symm ▸ ht)
      · simp only [f,dif_neg au,dif_neg aB]
        exact fun eq => tK (eq ▸ gK ⟨a.val,part a au aB⟩)
    obtain ⟨a,ua,at'⟩ := BinarySource.children_cover_unused_ordinary hn ih pat tree host tour
      two P siblings incoming bad F inj fu zone t tv fresh
    have au : a ≠ u := fun eq => source u (eq ▸ ua)
    change G.Adj (f a) t at at'
    rcases (children a).mp ua with ay | az
    · have aB : a.val ∈ B := ay.symm ▸ y.property
      have eq : (⟨a.val,aB⟩ : B) = y := Subtype.ext ay
      simpa only [f,dif_neg au,dif_pos aB,eq] using at'
    · have aB : a.val ∉ B := fun aB => disjoint_left.mp disjoint aB (az.symm ▸ z.property)
      have eq : (⟨a.val,part a au aB⟩ : C) = z := Subtype.ext az
      have zt : G.Adj (g z) t := by simpa only [f,dif_neg au,dif_neg aB,eq] using at'
      have tz := (mem_filter.mp (tA ht)).2
      have ne : t ≠ g z := fun e => tour.1 (g z) (e ▸ tz)
      exact ((tour.2 _ _ ne).mp tz zt).elim
  have yNotA : (h y).val ∉ A := by
    intro hy
    obtain ⟨t,ht,ty⟩ := dom (h y).val (mem_sdiff.mpr ⟨hy,(mem_sdiff.mp (hRT y)).2⟩)
    have ne : t ≠ (h y).val := fun e => tour.1 (h y).val (e ▸ ty)
    exact (tour.2 _ _ ne).mp ty (hWins t ht)
  have ne : (h y).val ≠ g z := fun eq => (mem_sdiff.mp (hR y)).2 (eq.symm ▸ gK z)
  have zy : G.Adj (g z) (h y).val :=
    (tour.2 _ _ ne.symm).mpr (fun yz => yNotA (mem_filter.mpr ⟨hR y,yz⟩))
  refine ⟨⟨fun a => (h a).val,fun {_ _} arc => h.map_adj' arc⟩,
    fun _ _ eq => hi (Subtype.ext eq),?_,zy⟩
  exact fun a => mem_sdiff.mpr ⟨hR a,(mem_sdiff.mp (h a).property).2⟩

#print axioms dominating_set
#print axioms fixed_branch_dominates_other

end SumnerLowDegree.BinaryBranchOrientation
