import FanReservoir
import HallCutResidual
import SingleCenterPacking
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_induced_forest_of_ih)
namespace SumnerLowDegree.HallCut
open Degrees
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] [DecidableEq V]
  {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj]
  {L : Finset W} {n : ℕ}

/-- Large scores on the retained parents suffice. Each absent parent costs at
least one omitted leaf, more than its contribution to the average score. -/
theorem embeds_of_parent_count (pat : Fintype.card W = n) (tour : G.IsTournament)
    (plan : LeafPlan D L) (sink : ∀ l, plan.sink l = true)
    (f : Digraph.Hom (⟨fun a b : ↥(Lᶜ) => D.Adj a.val b.val⟩ : Digraph ↥(Lᶜ)) G)
    (hf : Function.Injective f) {d : ℕ}
    (scores : ∀ l, d ≤ #(out G.Adj univ (f (plan.parent l))))
    (bound : 2*n < 2*d + (univ.image plan.parent).card + 3) : Embeds D G := by
  classical
  let C := coreImage (fun x => f x)
  let opt := fun l => slots G Cᶜ (label plan (fun x => f x) l)
  by_contra bad
  obtain ⟨S,deficit⟩ : ∃ S : Finset L, (S.biUnion opt).card < S.card := by
    by_contra! hall
    obtain ⟨g,inj,ok⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' opt).mp hall
    exact bad (extends_core_matching plan f hf g inj ok)
  let P := (S.image plan.parent).image fun x => f x
  let K := C ∪ S.biUnion opt
  have rep (x : V) (hx : x ∈ P) : ∃ l ∈ S, f (plan.parent l) = x := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨l,hl,rfl⟩ := mem_image.mp ha
    exact ⟨l,hl,rfl⟩
  have sub : P ⊆ K := by
    intro x hx
    obtain ⟨l,_,rfl⟩ := rep x hx
    exact mem_union_left _ (mem_image_of_mem (fun a => f a) (mem_univ _))
  have ne : P.Nonempty := by
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨_,mem_image_of_mem _ (mem_image_of_mem plan.parent hl)⟩
  have high : ∀ z ∈ P, d ≤ #(out G.Adj univ z) := by
    intro z hz
    obtain ⟨l,_,rfl⟩ := rep z hz
    exact scores l
  have stay : ∀ z ∈ P, ∀ w, G.Adj z w → w ∈ K := by
    intro z hz w h
    obtain ⟨l,hl,rfl⟩ := rep z hz
    by_cases hw : w ∈ C
    · exact mem_union_left _ hw
    · refine mem_union_right _ (mem_biUnion.mpr ⟨l,hl,?_⟩)
      simpa [opt,slots,label,sink] using (show w ∈ out G.Adj Cᶜ (f (plan.parent l)) from
        mem_filter.mpr ⟨mem_compl.mpr hw,h⟩)
  have deg := outdegree_bound_of_parent_set tour sub ne high stay
  have cover : univ.image plan.parent ⊆ S.image plan.parent ∪ Sᶜ.image plan.parent := by
    intro p hp
    obtain ⟨l,_,rfl⟩ := mem_image.mp hp
    by_cases h : l ∈ S
    · exact mem_union_left _ (mem_image_of_mem _ h)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_compl.mpr h))
  have tot := (card_le_card cover).trans (card_union_le _ _)
  have rem : (Sᶜ.image plan.parent).card ≤ Sᶜ.card := card_image_le
  rw [card_compl,Fintype.card_coe] at rem
  have pc : P.card = (S.image plan.parent).card := card_image_of_injective _ hf
  have cc : C.card = n-L.card := by
    simp only [C,coreImage,card_image_of_injective _ hf,card_univ,Fintype.card_coe,card_compl,pat]
  have kc : K.card ≤ C.card + (S.biUnion opt).card := card_union_le _ _
  have sl : S.card ≤ L.card := by simpa using card_le_univ S
  have ln := card_le_univ L
  omega

#print axioms embeds_of_parent_count


/-- A high-score pool of the inductive size is enough when many parents
are represented among the deferred sink leaves. -/
theorem embeds_of_parent_pool (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (tour : G.IsTournament)
    (plan : LeafPlan D L) (sink : ∀ l, plan.sink l = true)
    (pos : 0 < L.card) (small : L.card < n) {d : ℕ}
    (bound : 2*n < 2*d + (univ.image plan.parent).card + 3)
    (U : Finset V) (up : 0 < U.card) (room : 2*(n-L.card)-2 ≤ U.card)
    (high : ∀ x ∈ U, d ≤ #(out G.Adj univ x)) : Embeds D G := by
  have sz : (Lᶜ).card = n - L.card := by rw [card_compl,pat]
  obtain ⟨g,gi⟩ := embeds_induced_forest_of_ih ih tree (A := Lᶜ)
    (by omega) (by omega) tour (U := U) up (by omega)
  let f : Digraph.Hom (⟨fun a b : ↥(Lᶜ) => D.Adj a.val b.val⟩ : Digraph ↥(Lᶜ)) G :=
    ⟨fun a => (g a).val,fun h => g.map_adj' h⟩
  exact embeds_of_parent_count pat tour plan sink f (fun _ _ e => gi (Subtype.ext e))
    (fun l => high _ (g (plan.parent l)).property) bound

variable [DecidableRel D.Adj]
/-- Either an intermediate score places a chosen center, or the remaining
high scores give Hall on a possibly unrelated collection of sink leaves. -/
theorem embeds_of_center_or_parent_pool (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (tour : G.IsTournament)
    (host : Fintype.card V = 2*n-2)
    (plan : LeafPlan D L) (sink : ∀ l, plan.sink l = true)
    {k i d : ℕ} (kp : 0 < k) (kl : k ≤ L.card) (small : L.card < n)
    (bound : 2*n < 2*d + (univ.image plan.parent).card + 3)
    (window : i+d ≤ 2*n-2)
    (B C : Finset W) (z : W) (part : B ∪ C = univ.erase z) (dis : Disjoint B C)
    (cross : ∀ a ∈ B, ∀ b ∈ C, ¬ D.Adj a b ∧ ¬ D.Adj b a)
    (toCenter : ∀ a, D.Adj a z → a ∈ B) (fromCenter : ∀ a, D.Adj z a → a ∈ C)
    (roomB : FanResidual.FitsAvailableRoom D B i)
    (roomC : FanResidual.FitsAvailableRoom D C k) : Embeds D G := by
  classical
  let U := univ.filter (fun x => k ≤ #(out G.Adj univ x))
  have low := FanReservoir.low_score_card_lt_on G.Adj tour univ kp
  have sz : U.card + #{x | #(out G.Adj univ x) < k} = 2*n-2 := by
    unfold U
    simp only [← not_le]
    rw [card_filter_add_card_filter_not,card_univ,host]
  by_cases allHigh : ∀ x ∈ U, d ≤ #(out G.Adj univ x)
  · exact embeds_of_parent_pool ih pat tree tour plan sink (by omega) small bound U
      (by omega) (by omega) allHigh
  push Not at allHigh
  obtain ⟨x,hx,below⟩ := allHigh
  have outs : k ≤ #(out G.Adj univ x) := (mem_filter.mp hx).2
  have split := Degrees.split G.Adj tour (mem_univ x)
  rw [card_univ,host] at split
  have mono (A : Finset W) {s t : ℕ} (fits : FanResidual.FitsAvailableRoom D A s)
      (h : s ≤ t) : FanResidual.FitsAvailableRoom D A t := by
    intro R sub ne
    obtain ⟨T,tr,p,cap,sep⟩ := fits R sub ne
    exact ⟨T,tr,p,cap.trans h,sep⟩
  obtain ⟨f,fi⟩ := SingleCenterPacking.pack_at_center ih tree tour univ B C ⟨z,mem_univ z⟩
    part dis cross (fun a => toCenter a.val) (fun a => fromCenter a.val) (by simp [pat])
    univ x (mem_univ x) (mono B roomB (by omega)) (mono C roomC outs)
  let g : D →g G := ⟨fun a => (f ⟨a,mem_univ a⟩).val,
    fun {a b} arc => f.map_adj' (u := ⟨a,mem_univ a⟩) (v := ⟨b,mem_univ b⟩) arc⟩
  exact ⟨g,fun _ _ eq => congrArg Subtype.val (fi (Subtype.ext eq))⟩

#print axioms embeds_of_parent_pool
#print axioms embeds_of_center_or_parent_pool
end SumnerLowDegree.HallCut
