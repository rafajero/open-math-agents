import Flexible
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Leaves
open Triple Degrees Mixed Run Pivot
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

set_option maxHeartbeats 3000000 in
theorem lift [DecidableRel G.Adj] {n : ℕ} (ih : Induction.SmallerSumner n)
    (tree : IsOrientedTree D) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W} (plan : Layout D o u v w A B C)
    {E : Finset W} (_sub : E ⊆ B ∪ C) (ec : E.card ≤ 1) (hn : 2 < n)
    (closed : ∀ i ∈ B ∪ C, ∀ j ∈ E, D.Adj i j → i ∈ E)
    (ve : v ∉ E) (we : w ∉ E)
    {P U : Finset V} (big : 2 ≤ P.card) (us : U ⊆ Common G.Adj univ P)
    (fitRest : ∃ f : W → V, (∀ i ∈ insert o ((B ∪ C) \ E), f i ∈ U) ∧
      (∀ i ∈ insert o ((B ∪ C) \ E), ∀ j ∈ insert o ((B ∪ C) \ E), f i = f j → i=j) ∧
      (∀ i ∈ insert o ((B ∪ C) \ E), ∀ j ∈ insert o ((B ∪ C) \ E), D.Adj i j → G.Adj (f i) (f j))) :
    ∃ p ∈ U, Flex G.Adj univ P U (Copy D G B v) (Copy D G C w) B.card C.card p := by
  classical
  let T := B ∪ C
  let L := insert o (T \ E)
  obtain ⟨f,fm,fi,fa⟩ := fitRest
  have bc := (disjoint_union_left.mp plan.ac).2
  have vt : v ∈ T := mem_union_left _ plan.mid
  have wt : w ∈ T := mem_union_right _ plan.right
  have ne : w ≠ v := fun e => disjoint_left.mp bc plan.mid (e ▸ plan.right)
  have ol : o ∈ L := mem_insert_self _ _
  have ot : o ∉ T := by
    have h : o ∉ A ∪ B ∪ C := by rw [plan.part]; simp
    simp only [mem_union,not_or] at h
    simp [T,h.1.2,h.2]
  have edge (z : V) (hz : z ∈ U) : ∀ r ∈ P, G.Adj r z := by
    have a := us hz
    simp only [Common,mem_filter] at a
    exact a.2
  have rem (i : W) (it : i ∈ T) (ie : i ∉ E) : i ∈ L :=
    mem_insert_of_mem (mem_sdiff.mpr ⟨it,ie⟩)
  have outside (i : W) (hi : i ∈ L) : f i ∉ P :=
    fun h => tour.1 _ ((edge _ (fm i hi)) _ h)
  let F := ((T.erase v).erase w).image f
  have fc : F.card+2 ≤ B.card+C.card := by
    have sz : T.card = B.card+C.card := card_union_of_disjoint bc
    have t := card_erase_add_one vt
    have r := card_erase_add_one (mem_erase.mpr ⟨ne,wt⟩ : w ∈ T.erase v)
    have c : F.card ≤ ((T.erase v).erase w).card := card_image_le
    omega
  refine ⟨f o,fm o ol,?_⟩
  intro J jp good
  have jsize : 2 ≤ J.card := by rcases good with rfl|h <;> omega
  refine ⟨F,subset_univ _,fc,?_⟩
  have edge' (z : V) (hz : z ∈ U) : ∀ r ∈ J, G.Adj r z := fun r hr => edge z hz r (jp hr)
  have outside' (i : W) (hi : i ∈ L) : f i ∉ J := fun h => outside i hi (jp h)
  intro q hq
  have get : ∃ g : W → V, (∀ i ∈ E, g i ∈ J.erase q) ∧
      (∀ i ∈ E, ∀ j ∈ E, g i=g j → i=j) ∧
      (∀ i ∈ E, ∀ j ∈ E, D.Adj i j → G.Adj (g i) (g j)) := by
    rcases eq_empty_or_nonempty E with e|⟨i,hi⟩
    · exact ⟨f,by simp [e]⟩
    have room : max 1 (2*E.card-2) ≤ (J.erase q).card := by
      by_cases z : q ∈ J
      · rw [card_erase_of_mem z]; omega
      rw [erase_eq_of_notMem z]; omega
    obtain ⟨_,a,_,_,_,g,_,gm,gi,ga⟩ := fit ih tree tour hi (by omega) room
    exact ⟨g,fun i h => a (gm i h),gi,ga⟩
  obtain ⟨g,gm,gi,ga⟩ := get
  let h (i : W) := if i ∈ E then g i else f i
  have inj (i : W) (it : i ∈ T) (j : W) (jt : j ∈ T) (eq : h i=h j) : i=j := by
    unfold h at eq
    split at eq <;> rename_i ie <;> split at eq <;> rename_i je
    · exact gi i ie j je eq
    · exact (outside' j (rem j jt je) (eq ▸ (mem_erase.mp (gm i ie)).2)).elim
    · exact (outside' i (rem i it ie) (eq.symm ▸ (mem_erase.mp (gm j je)).2)).elim
    exact fi i (rem i it ie) j (rem j jt je) eq
  have arc (i : W) (it : i ∈ T) (j : W) (jt : j ∈ T) (a : D.Adj i j) : G.Adj (h i) (h j) := by
    unfold h
    split <;> rename_i ie <;> split <;> rename_i je
    · exact ga i ie j je a
    · exact (edge' _ (fm j (rem j jt je))) _ (mem_erase.mp (gm i ie)).2
    · exact (ie (closed i it j je a)).elim
    exact fa i (rem i it ie) j (rem j jt je) a
  have avoid (i : W) (it : i ∈ T) : h i ≠ q := by
    by_cases ie : i ∈ E
    · simpa [h,ie] using (mem_erase.mp (gm i ie)).1
    rw [show h i = f i by simp [h,ie]]
    intro eq
    rcases mem_insert.mp hq with e|e
    · exact ot ((fi i (rem i it ie) o ol (eq.trans e)) ▸ it)
    exact outside' i (rem i it ie) (eq.symm ▸ e)
  have exit (i : W) (it : i ∈ T) (ie : i ∉ E) (a : D.Adj o i) :
      h i ∈ out G.Adj U (f o) ∧ G.Adj q (h i) := by
    simp only [h,if_neg ie]
    have b := fm i (rem i it ie)
    have c := fa o ol i (rem i it ie) a
    refine ⟨mem_filter.mpr ⟨b,c⟩,?_⟩
    rcases mem_insert.mp hq with e|e
    · exact e.symm ▸ c
    exact (edge' _ b) _ e
  have x := exit v vt ve plan.exitB
  have y := exit w wt we plan.exitC
  let M := insert (f o) J ∪ out G.Adj U (f o) ∪ F
  have im (i : W) (it : i ∈ T) : h i ∈ M := by
    by_cases ie : i ∈ E
    · simp only [h,if_pos ie]
      exact mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_erase.mp (gm i ie)).2))
    by_cases a : i=v
    · subst i; exact mem_union_left _ (mem_union_right _ x.1)
    by_cases b : i=w
    · subst i; exact mem_union_left _ (mem_union_right _ y.1)
    simp only [h,if_neg ie]
    exact mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,it⟩⟩))
  have part (J : Finset W) (jt : J ⊆ T) (r : W) (jr : r ∈ J) :
      J.image h ⊆ M ∧ (J.image h).card=J.card ∧ q ∉ J.image h ∧ h r ∈ J.image h ∧
      Copy D G J r (J.image h) (h r) := by
    refine ⟨image_subset_iff.mpr (fun i hi => im i (jt hi)),
       card_image_of_injOn (fun i a j b => inj i (jt a) j (jt b)),?_,mem_image_of_mem _ jr,
       h,rfl,fun _ a => mem_image_of_mem _ a,fun i a j b => inj i (jt a) j (jt b),
       fun i a j b => arc i (jt a) j (jt b)⟩
    rintro z
    obtain ⟨i,hi,e⟩ := mem_image.mp z
    exact avoid i (jt hi) e
  obtain ⟨bs,bsz,bq,bx,bcopy⟩ := part B subset_union_left v plan.mid
  obtain ⟨cs,csz,cq,cy,ccopy⟩ := part C subset_union_right w plan.right
  refine ⟨_,bs,_,cs,bsz,csz,?_,bq,cq,_,bx,_,cy,bcopy,ccopy,x.2,y.2⟩
  apply disjoint_left.mpr
  intro z i j
  obtain ⟨r,hr,rfl⟩ := mem_image.mp i
  obtain ⟨t,ht,e⟩ := mem_image.mp j
  exact disjoint_left.mp bc hr ((inj t (mem_union_right _ ht) r (mem_union_left _ hr) e) ▸ ht)

#print axioms lift
end SumnerLowDegree.Leaves
