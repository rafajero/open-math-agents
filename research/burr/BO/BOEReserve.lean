import SpineBound
/- BO. Seed the expanding pool with vertices of high global outdegree.
   An asymmetric internal graph saves half the previous degree margin. -/
namespace BurrP1.Twin.Spine.Multi
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {D t : ℕ}

include ori in
theorem seed (H : Finset V)
    (large : ∀ x ∈ H, D + (t-1)/2 < (out A univ x).card) :
    Expand (Thirteen.flip A) D t H := by
  intro U sub ne sz
  by_contra! low
  have pay : ∀ x ∈ U, (t-1)/2+1 ≤
      (U.filter (BurrP1.Batch.arc (⟨A⟩ : Digraph V) true x)).card := by
    intro x hx
    have h := large x (sub hx)
    have e : (out A univ x \ U).card ≤ D := low x hx
    have a := card_sdiff_add_card_inter (out A univ x) U
    apply le_trans (b := (out A univ x ∩ U).card) (by omega)
    apply card_le_card
    intro y hy
    obtain ⟨v,u⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨u,(mem_filter.mp v).2⟩
  have := BurrP1.Batch.LocalMove.pressure (⟨A⟩ : Digraph V) true ori U ne pay
  omega

include ori in
theorem reserve (_ht : 0<t) :
    ∃ F, Expand (Thirteen.flip A) D t F ∧ ∀ x ∉ F,
      (out A univ x \ F).card ≤ D ∧ (out A univ x).card ≤ D + (t-1)/2 := by
  let H := univ.filter fun x => D + (t-1)/2 < (out A univ x).card
  let R := Thirteen.flip A
  let choices := univ.filter fun F => Expand R D t F ∧ H ⊆ F
  have rich : Expand R D t H := seed A ori H (fun _ h => (mem_filter.mp h).2)
  have ne : choices.Nonempty := ⟨H,mem_filter.mpr ⟨mem_univ _,rich,Subset.rfl⟩⟩
  obtain ⟨F,hF,best⟩ := choices.exists_max_image Finset.card ne
  obtain ⟨exp,sub⟩ := (mem_filter.mp hF).2
  refine ⟨F,exp,fun x hx => ⟨?_,le_of_not_gt fun e => hx (sub (mem_filter.mpr ⟨mem_univ _,e⟩))⟩⟩
  by_contra! many
  have bigger : Expand R D t (insert x F) := by
    intro U su nu sz
    by_cases xu : x ∈ U
    · refine ⟨x,xu,many.trans_le (card_le_card ?_)⟩
      intro y hy
      obtain ⟨o,p⟩ := mem_sdiff.mp hy
      refine mem_sdiff.mpr ⟨o,fun yu => p ((mem_insert.mp (su yu)).resolve_left ?_)⟩
      rintro rfl
      exact ori _ _ (mem_filter.mp o).2 (mem_filter.mp o).2
    exact exp U (fun y hy => (mem_insert.mp (su hy)).resolve_left (fun e => xu (e ▸ hy))) nu sz
  exact (card_lt_card (ssubset_insert hx)).not_ge
    (best _ (mem_filter.mpr ⟨mem_univ _,bigger,sub.trans (subset_insert _ _)⟩))

#print axioms seed
#print axioms reserve
end BurrP1.Twin.Spine.Multi
