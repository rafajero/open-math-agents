import Agree
/- Erdős 628. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.Large
open Finset E628.Block E628.Nine
variable {V : Type} [DecidableEq V] {S T : Finset V}

theorem four (f g : V → Fin 5) (sz : T.card = 4)
    (bound : ∀ c, (T.filter fun x => f x = c).card ≤ 3) :
    ∃ J ⊆ T, ((T \ J).image g).card ≤ 2 ∧ Set.InjOn f (J : Set V) ∧
      Set.InjOn g (J : Set V) := by
  by_cases tiny : (T.image g).card ≤ 2
  · exact ⟨∅,empty_subset _,by simpa using tiny,by simp,by simp⟩
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨v,hv,ne⟩ : ∃ v ∈ T, f v ≠ f u := by
    by_contra! bad
    have h : T ⊆ T.filter fun x => f x = f u := fun _ hx => mem_filter.mpr ⟨hx,bad _ hx⟩
    have e := (card_le_card h).trans (bound _)
    omega
  have good : ∃ x ∈ T, ∃ y ∈ T, f x ≠ f y ∧ g x ≠ g y := by
    by_cases n : g v ≠ g u
    · exact ⟨v,hv,u,hu,ne,n⟩
    push Not at n
    have more : ∃ z ∈ T, g z ≠ g u := by
      by_contra! bad
      have h : T.image g ⊆ {g u} := by
        intro i hi
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
        exact mem_singleton.mpr (bad x hx)
      exact tiny ((card_le_card h).trans (by simp))
    obtain ⟨z,hz,m⟩ := more
    by_cases h : f z = f u
    · exact ⟨z,hz,v,hv,by rw [h]; exact ne.symm,by rw [n];exact m⟩
    exact ⟨z,hz,u,hu,h,m⟩
  obtain ⟨x,hx,y,hy,a,b⟩ := good
  have xy : x ≠ y := fun e => a (congrArg f e)
  have inc : ({x,y} : Finset V) ⊆ T := insert_subset hx (singleton_subset_iff.mpr hy)
  refine ⟨{x,y},inc,card_image_le.trans ?_,?_,?_⟩
  · rw [card_sdiff_of_subset inc,card_pair xy,sz]
  all_goals
    intro r hr s hs eq
    simp only [mem_coe,mem_insert,mem_singleton] at hr hs
    rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> first | rfl | contradiction | exact False.elim (a eq.symm) | exact False.elim (b eq.symm)

theorem large (f g : V → Fin 5) (sz : S.card ≤ 10)
    (heavy : ¬ ∀ c, (S.filter fun x => f x = c).card ≤ 2) :
    ∃ U ⊆ S, ∃ J ⊆ U, ((S \ U).image f).card ≤ 2 ∧ ((U \ J).image g).card ≤ 2 ∧
      Set.InjOn f (J : Set V) ∧ Set.InjOn g (J : Set V) := by
  push Not at heavy
  obtain ⟨c,hc⟩ := heavy
  let R := S.filter fun x => f x ≠ c
  have r : R.card ≤ 7 := by
    have e : (S.filter fun x => f x = c).card + R.card = S.card := card_filter_add_card_filter_not _
    omega
  obtain ⟨d,_,mx⟩ := exists_max_image (univ : Finset (Fin 5))
    (fun i => (R.filter fun x => f x = i).card) univ_nonempty
  let U := R.filter fun x => f x ≠ d
  have ur : U ⊆ R := filter_subset _ _
  have us : U ⊆ S := ur.trans (filter_subset _ _)
  have cost : ((S \ U).image f).card ≤ 2 := by
    have inc : (S \ U).image f ⊆ {c,d} := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      simp only [mem_insert,mem_singleton]
      by_contra! no
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr
        ⟨mem_filter.mpr ⟨(mem_sdiff.mp hx).1,no.1⟩,no.2⟩)
    exact (card_le_card inc).trans ((card_insert_le _ _).trans (by simp))
  have b (i) : U.card + (U.filter fun x => f x = i).card ≤ 7 := by
    have v := (card_le_card (filter_subset_filter (fun x => f x = i) ur)).trans (mx i (mem_univ _))
    have e : (R.filter fun x => f x = d).card + U.card = R.card := card_filter_add_card_filter_not _
    omega
  have sm : U.card ≤ 5 := by
    by_contra! bad
    have h := card_le_mul_card_image (f:=f) U 1 (fun i _ => by have z := b i;omega)
    have h' := card_le_univ (U.image f)
    rw [Fintype.card_fin] at h'
    omega
  have done' : ∃ J ⊆ U, ((U \ J).image g).card ≤ 2 ∧ Set.InjOn f (J : Set V) ∧
      Set.InjOn g (J : Set V) := by
    by_cases tiny : U.card ≤ 3
    · obtain ⟨J,ju,eq⟩ := exists_subset_card_eq (min_le_left U.card 1)
      have one := card_le_one.mp (show J.card ≤ 1 by omega)
      refine ⟨J,ju,card_image_le.trans ?_,fun _ hx _ hy _ => one _ hx _ hy,
        fun _ hx _ hy _ => one _ hx _ hy⟩
      rw [card_sdiff_of_subset ju]
      omega
    by_cases eq : U.card = 4
    · exact four f g eq (fun i => by have z := b i; omega)
    exact trim (m:=2) f g sm (fun i => by have z := b i; omega)
  obtain ⟨J,ju,u⟩ := done'
  exact ⟨U,us,J,ju,cost,u⟩
#print axioms four
#print axioms large
end E628.Large
