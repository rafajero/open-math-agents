import TripleReserve
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
  (embeds_induced_forest_of_ih)
namespace SumnerLowDegree.HallCut
open Degrees ThreeLeafPin
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] [DecidableEq V]
  {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
  {L : Finset W} {n : ℕ}

/-- An arbitrary part of the retained forest can be moved into the free
positions excluding the locked pair if every crossing edge goes from it to a selected parent
and the part itself contains a selected parent. -/
theorem embeds_of_wide_boundary (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (v : V) (degree : #(out G.Adj univ v) ≤ 4)
    (plan : LeafPlan D L) (sink : ∀ l, plan.sink l = true) (three : L.card = 3)
    (A : Finset W) (fit : 2*A.card ≤ n+1)
    (i : L) (inside : (plan.parent i).val ∈ A)
    (unique : ∀ l r, (plan.parent l).val ∈ A → plan.parent l = plan.parent r → l = r)
    (closed : ∀ a b : ↥(Lᶜ), D.Adj a.val b.val → b.val ∈ A → a.val ∈ A)
    (boundary : ∀ a b : ↥(Lᶜ), D.Adj a.val b.val → a.val ∈ A → b.val ∉ A →
      ∃ l, plan.parent l = b) : Embeds D G := by
  classical
  by_contra bad
  have common (x : V) : ∃ q, G.Adj v q ∧ G.Adj x q := by
    obtain ⟨q,h,k,_⟩ := FilteredFanWitness.common_scored_successor (by omega) ih pat tree
      host tour (plan.parent i).val i.val ((plan.arcs i _).1.mpr ⟨rfl,sink i⟩)
      ⟨fun a e => ((plan.arcs i a).1.mp e).1,fun a e => by
        have := ((plan.arcs i a).2.mp e).2
        simp [sink] at this⟩ bad v x
    exact ⟨q,h,k⟩
  obtain ⟨f,fi,ord⟩ := copy_omitting_one hn ih pat tree host tour three v v degree
  have fv (a) := (tour.2 _ _ (ord a).1).mpr (ord a).2.1
  let C := coreImage (fun a => f a)
  obtain ⟨q,vq,pair⟩ := triple_common_pair tour v common plan sink three f fi
    (fun a => ⟨(ord a).1,(ord a).2.1⟩) bad
  let R : Finset V := {v,q}
  let F := Cᶜ \ R
  have rc : R.card = 2 := card_pair (fun e => tour.1 q (e ▸ vq))
  have unused : R ⊆ Cᶜ := by
    rw [show R = out G.Adj Cᶜ (f (plan.parent i)) from (pair i).symm]
    exact filter_subset _ _
  have cap : F.card = n-1 := by
    have cc : C.card = n-3 := by
      unfold C coreImage
      rw [card_image_of_injective _ fi,card_univ,Fintype.card_coe,card_compl,pat,three]
    unfold F
    rw [card_sdiff_of_subset unused,card_compl,host,cc,rc]
    omega
  have beats (x : V) (hx : x ∈ F) (l : L) : G.Adj x (f (plan.parent l)) := by
    obtain ⟨free,nr⟩ := mem_sdiff.mp hx
    have ne : x ≠ f (plan.parent l) := fun e => mem_compl.mp free
      (mem_image.mpr ⟨_,mem_univ _,e.symm⟩)
    apply (tour.2 _ _ ne).mpr
    intro loss
    apply nr
    rw [show R = out G.Adj Cᶜ (f (plan.parent l)) from (pair l).symm]
    exact mem_filter.mpr ⟨free,loss⟩
  obtain ⟨g,gi⟩ := embeds_induced_forest_of_ih ih tree (A := A)
    (card_pos.mpr ⟨_,inside⟩) (by omega) tour (U := F) (by omega) (by omega)
  have fresh (a : A) := mem_compl.mp (mem_sdiff.mp (g a).property).1
  have diff (a : A) (b : ↥(Lᶜ)) : (g a).val ≠ f b :=
    fun e => fresh a (mem_image.mpr ⟨b,mem_univ _,e.symm⟩)
  let h (a : ↥(Lᶜ)) := if m : a.val ∈ A then (g ⟨a.val,m⟩).val else f a
  have hi : Function.Injective h := by
    intro a b e
    unfold h at e
    split at e <;> split at e
    · exact Subtype.ext (congrArg (fun x : A => x.val) (gi (Subtype.ext e)))
    · exact diff _ _ e |>.elim
    · exact diff _ _ e.symm |>.elim
    · exact fi e
  have hom (a b : ↥(Lᶜ)) (ab : D.Adj a.val b.val) : G.Adj (h a) (h b) := by
    by_cases ha : a.val ∈ A
    · rw [show h a = (g ⟨a.val,ha⟩).val by simp [h,ha]]
      by_cases hb : b.val ∈ A
      · simp only [h,dif_pos hb]
        exact g.map_adj' (u := ⟨a.val,ha⟩) (v := ⟨b.val,hb⟩) ab
      · simp only [h,dif_neg hb]
        obtain ⟨l,rfl⟩ := boundary a b ab ha hb
        exact beats _ (g _).property l
    · have hb : b.val ∉ A := fun m => ha (closed a b ab m)
      simp only [h,dif_neg ha,dif_neg hb]
      exact f.map_adj' (u := a) (v := b) ab
  let j : Copy D L G := ⟨h,fun e => hom _ _ e⟩
  let E := univ.filter (fun l : L => (plan.parent l).val ∉ A)
  have few : E.card ≤ 2 := by
    have sub : E ⊆ univ.erase i := by
      intro l hl
      exact mem_erase.mpr ⟨fun e => (mem_filter.mp hl).2 (e.symm ▸ inside),mem_univ _⟩
    have le := card_le_card sub
    simpa [card_erase_of_mem (mem_univ i),three] using le
  obtain ⟨e⟩ : Nonempty (E ↪ R) := Function.Embedding.nonempty_iff_card_le.mpr (by
    simpa [rc] using few)
  let u (l : L) := if hl : l ∈ E then (e ⟨l,hl⟩).val else f (plan.parent l)
  have old (l : L) : f (plan.parent l) ∈ C := mem_image.mpr ⟨_,mem_univ _,rfl⟩
  have outside (a : E) (l : L) : (e a).val ≠ f (plan.parent l) :=
    fun eq => mem_compl.mp (unused (e a).property) (eq.symm ▸ old l)
  have inner (l : L) (hl : l ∉ E) : (plan.parent l).val ∈ A := by
    simpa [E] using hl
  have ui : Function.Injective u := by
    intro l r eq
    unfold u at eq
    split at eq <;> split at eq
    · exact congrArg (fun x : E => x.val) (e.injective (Subtype.ext eq))
    · exact (outside _ _ eq).elim
    · exact (outside _ _ eq.symm).elim
    · exact unique l r (inner l (by assumption)) (fi eq)
  apply bad (extends_core_matching plan j hi u ui _)
  intro l
  simp only [slots,label,sink,if_true]
  change u l ∈ out G.Adj (coreImage h)ᶜ (h (plan.parent l))
  apply mem_filter.mpr
  constructor
  · apply mem_compl.mpr
    intro used
    obtain ⟨b,_,eq⟩ := mem_image.mp used
    unfold h u at eq
    split at eq <;> split at eq
    · exact (mem_sdiff.mp (g _).property).2 (eq.symm ▸ (e _).property)
    · exact diff _ _ eq
    · exact mem_compl.mp (unused (e _).property) (mem_image.mpr ⟨b,mem_univ _,eq⟩)
    · rename_i hb hl
      exact hb ((fi eq).symm ▸ inner l hl)
  · by_cases hl : l ∈ E
    · have no := (mem_filter.mp hl).2
      simp only [h,u,dif_pos hl,dif_neg no]
      have mem : (e ⟨l,hl⟩).val ∈ out G.Adj Cᶜ (f (plan.parent l)) := by
        rw [show out G.Adj Cᶜ (f (plan.parent l)) = R from pair l]
        exact (e _).property
      exact (mem_filter.mp mem).2
    · simp only [h,u,dif_neg hl,dif_pos (inner l hl)]
      exact beats _ (g _).property l

#print axioms embeds_of_wide_boundary
end SumnerLowDegree.HallCut
