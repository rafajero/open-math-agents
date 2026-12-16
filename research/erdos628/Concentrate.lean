import PairGlue
/- Erdős 628 P42. Rafael Jerônimo (@rafajero) with Codex.
   Extracts the residual selection in Large.large (P35) for a prescribed
   set of unremoved label pairs, with no bound on the original support. -/
namespace E628.Concentrate
open Finset

theorem select {T : Type} [DecidableEq T] {D U : Finset T} (l r : T → Fin 5)
    (us : U ⊆ D) (lf : ((D \ U).image l).card ≤ 2)
    (alt : U.card ≤ 3 ∨ (U.card ≤ 4 ∧ ∀ c, (U.filter fun x => l x = c).card ≤ 3) ∨
      (U.card ≤ 5 ∧ ∀ c, (U.filter fun x => l x = c).card ≤ 2)) :
    ∃ U ⊆ D, ∃ J ⊆ U, ((D \ U).image l).card ≤ 2 ∧ ((U \ J).image r).card ≤ 2 ∧
      Set.InjOn l (J : Set T) ∧ Set.InjOn r (J : Set T) := by
  have pick : ∃ J ⊆ U, ((U \ J).image r).card ≤ 2 ∧
      Set.InjOn l (J : Set T) ∧ Set.InjOn r (J : Set T) := by
    by_cases tiny : U.card ≤ 3
    · obtain ⟨J,ju,eq⟩ := exists_subset_card_eq (min_le_left U.card 1)
      have one := card_le_one.mp (show J.card ≤ 1 by omega)
      refine ⟨J,ju,card_image_le.trans ?_,fun _ hx _ hy _ => one _ hx _ hy,
        fun _ hx _ hy _ => one _ hx _ hy⟩
      rw [card_sdiff_of_subset ju]
      omega
    rcases alt.resolve_left tiny with ⟨four,lim⟩|⟨five,lim⟩
    · exact Large.four l r (by omega) lim
    · exact Nine.trim (m:=2) l r five lim
  obtain ⟨J,ju,h⟩ := pick
  exact ⟨U,us,J,ju,lf,h⟩

#print axioms select
end E628.Concentrate
