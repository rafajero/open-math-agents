import Align

/- Erdős 628 P25. Rafael Jerônimo (@rafajero) with Codex.
   Combinatorial preparation for P24. Uses TihanySeparator.paint
   of @rautej1 from the R3.H2 reduction of @yuka30240. -/
namespace E628.Nine
open Finset E628.Block E628.Partners E628.Align
open TihanySeparator (paint)
variable {V : Type} [DecidableEq V]
variable {S T U : Finset V} {k m : ℕ}

/-- Choose the largest class twice in succession. Every remaining
class fits separately in each of the two removed classes. -/
theorem largestTwo (hk : 0 < k) (f : V → Fin k) (S : Finset V) :
    ∃ U ⊆ S, ((S \ U).image f).card ≤ 2 ∧
      ∀ c, U.card + 2 * (U.filter fun x => f x = c).card ≤ S.card := by
  let count := fun (L : Finset V) (c : Fin k) => (L.filter fun x => f x = c).card
  have ne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
  obtain ⟨p,_,mp⟩ := exists_max_image _ (count S) ne
  let R := S.filter fun x => f x ≠ p
  obtain ⟨q,_,mq⟩ := exists_max_image _ (count R) ne
  let U := R.filter fun x => f x ≠ q
  have ur : U ⊆ R := filter_subset _ _
  have us : U ⊆ S := ur.trans (filter_subset _ _)
  refine ⟨U,us,?_,?_⟩
  · have sub : (S \ U).image f ⊆ {p,q} := by
      intro c hc
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
      obtain ⟨xs,no⟩ := mem_sdiff.mp hx
      simp only [mem_insert,mem_singleton]
      by_contra! bad
      exact no (mem_filter.mpr ⟨mem_filter.mpr ⟨xs,bad.1⟩,bad.2⟩)
    simpa using (card_le_card sub).trans (card_insert_le p {q})
  · intro c
    have h : count S p + R.card = S.card := card_filter_add_card_filter_not (fun x => f x = p)
    have j : count R q + U.card = R.card := card_filter_add_card_filter_not (fun x => f x = q)
    have cp : count U c ≤ count S p :=
      (card_le_card (filter_subset_filter (fun x => f x = c) us)).trans (mp c (mem_univ _))
    have cq : count U c ≤ count R q :=
      (card_le_card (filter_subset_filter (fun x => f x = c) ur)).trans (mq c (mem_univ _))
    change U.card + 2 * count U c ≤ S.card
    omega

theorem firstTwo (f : V → Fin 5) (few : S.card ≤ 9) :
    ∃ U ⊆ S, ((S \ U).image f).card ≤ 2 ∧ U.card ≤ 5 ∧
      (U.card ≤ 3 ∨ ∀ c, (U.filter fun x => f x = c).card ≤ 2) := by
  obtain ⟨U,us,cost,all⟩ := largestTwo (by decide) f S
  refine ⟨U,us,cost,?_,?_⟩
  · by_contra! bad
    have fail : ¬ Set.InjOn f (U : Set V) := by
      intro inj
      have h := card_le_univ (U.image f)
      rw [card_image_of_injOn inj,Fintype.card_fin] at h
      omega
    obtain ⟨c,hc⟩ := High.removePair f fail
    have h : (U.filter fun x => f x = c).card + (U.filter fun x => f x ≠ c).card = U.card :=
      card_filter_add_card_filter_not _
    have b := all c
    omega
  · by_cases small : U.card ≤ 3
    · exact Or.inl small
    · exact Or.inr fun c => by have h := all c; omega

#print axioms largestTwo
#print axioms firstTwo

/-- Remove at most m labels of g to make both restrictions injective.
Only f has a multiplicity bound. When g is already injective, keep one
endpoint of a repeated f-pair after applying the induction hypothesis. -/
theorem trim {α β : Type} [DecidableEq α] [DecidableEq β] (f : V → α) (g : V → β)
    (few : T.card ≤ 2*m + 1) (light : ∀ c, (T.filter fun x => f x = c).card ≤ 2) :
    ∃ J ⊆ T, ((T \ J).image g).card ≤ m ∧ Set.InjOn f (J : Set V) ∧
      Set.InjOn g (J : Set V) := by
  induction m generalizing T with
  | zero =>
    have one := card_le_one.mp (show T.card ≤ 1 by omega)
    exact ⟨T,Subset.refl _,by simp,fun _ hx _ hy _ => one _ hx _ hy,fun _ hx _ hy _ => one _ hx _ hy⟩
  | succ m ih =>
    by_cases both : Set.InjOn f (T : Set V) ∧ Set.InjOn g (T : Set V)
    · exact ⟨T,Subset.refl _,by simp,both⟩
    have step : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧
        (g x = g y ∨ (f x = f y ∧ Set.InjOn g (T : Set V))) := by
      by_cases good : Set.InjOn g (T : Set V)
      · have fail : ¬ Set.InjOn f (T : Set V) := fun h => both ⟨h,good⟩
        unfold Set.InjOn at fail
        push Not at fail
        obtain ⟨x,hx,y,hy,eq,ne⟩ := fail
        exact ⟨x,hx,y,hy,ne,Or.inr ⟨eq,good⟩⟩
      · unfold Set.InjOn at good
        push Not at good
        obtain ⟨x,hx,y,hy,eq,ne⟩ := good
        exact ⟨x,hx,y,hy,ne,Or.inl eq⟩
    obtain ⟨x,hx,y,hy,ne,alt⟩ := step
    let R := T \ {x,y}
    have rt : R ⊆ T := sdiff_subset
    have xy : ({x,y} : Finset V) ⊆ T := insert_subset hx (singleton_subset_iff.mpr hy)
    have small : R.card ≤ 2*m+1 := by
      unfold R
      rw [card_sdiff_of_subset xy,card_pair ne]
      omega
    obtain ⟨J,jr,used,fi,gi⟩ := ih small (fun c =>
      (card_le_card (filter_subset_filter (fun u => f u = c) rt)).trans (light c))
    have jt := jr.trans rt
    have cost {L : Finset V} (jl : J ⊆ L) (keep : g x = g y ∨ y ∈ L) :
        ((T \ L).image g).card ≤ m + 1 := by
      have inc : (T \ L).image g ⊆ insert (g x) ((R \ J).image g) := by
        intro i hi
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
        obtain ⟨zt,zl⟩ := mem_sdiff.mp hz
        by_cases hit : z ∈ ({x,y} : Finset V)
        · simp only [mem_insert,mem_singleton] at hit
          rcases hit with rfl|rfl
          · exact mem_insert_self _ _
          · exact mem_insert.mpr (Or.inl (keep.resolve_right zl).symm)
        exact mem_insert_of_mem (mem_image_of_mem g (mem_sdiff.mpr
          ⟨mem_sdiff.mpr ⟨zt,hit⟩,fun zj => zl (jl zj)⟩))
      exact ((card_le_card inc).trans (card_insert_le _ _)).trans (Nat.add_le_add_right used 1)
    rcases alt with same|⟨same,good⟩
    · exact ⟨J,jt,cost (Subset.refl _) (Or.inl same),fi,gi⟩
    · have sub : ({x,y} : Finset V) ⊆ T.filter fun z => f z = f y :=
        insert_subset (mem_filter.mpr ⟨hx,same⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,rfl⟩))
      have full := eq_of_subset_of_card_le sub (by rw [card_pair ne]; exact light _)
      have out : y ∉ J := fun h => (mem_sdiff.mp (jr h)).2
        (mem_insert_of_mem (mem_singleton_self _))
      have inc := insert_subset hy jt
      refine ⟨insert y J,inc,cost (subset_insert _ _) (Or.inr (mem_insert_self _ _)),?_,
        good.mono inc⟩
      rw [coe_insert,Set.injOn_insert (show y ∉ (J : Set V) from out)]
      refine ⟨fi,?_⟩
      rintro ⟨z,hz,eq⟩
      have rz := mem_sdiff.mp (jr hz)
      exact rz.2 (full.symm.subset (mem_filter.mpr ⟨rz.1,eq⟩))

#print axioms trim

theorem fourClasses (f g : V → Fin 5) (few : S.card ≤ 9) :
    ∃ U ⊆ S, ∃ J ⊆ U, ((S \ U).image f).card ≤ 2 ∧ ((U \ J).image g).card ≤ 2 ∧
      Set.InjOn f (J : Set V) ∧ Set.InjOn g (J : Set V) := by
  obtain ⟨U,us,cost,size,alt⟩ := firstTwo f few
  refine ⟨U,us,?_⟩
  rcases alt with tiny|light
  · obtain ⟨J,ju,eq⟩ := exists_subset_card_eq (min_le_left U.card 1)
    have one := card_le_one.mp (show J.card ≤ 1 by omega)
    refine ⟨J,ju,cost,card_image_le.trans ?_,fun _ hx _ hy _ => one _ hx _ hy,
      fun _ hx _ hy _ => one _ hx _ hy⟩
    rw [card_sdiff_of_subset ju]
    omega
  · obtain ⟨J,ju,small,fi,gi⟩ := trim (m:=2) f g size light
    exact ⟨J,ju,cost,small,fi,gi⟩

variable [Fintype V] (G : SimpleGraph V) {W A B : Finset V}

/-- Two five-colourable closed sides of a separation of order at most
nine fit into seven colours. -/
theorem nineGlue (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card ≤ 9)
    (left : rk G (W \ B) ≤ 5) (right : rk G (W \ A) ≤ 5) : rk G W ≤ 7 := by
  obtain ⟨f,hf,_,_⟩ := paint G (by decide : 0 < 5) univ
    (S:=W \ B) (by simpa [rk] using left)
  obtain ⟨g,hg,_,_⟩ := paint G (by decide : 0 < 5) univ
    (S:=W \ A) (by simpa [rk] using right)
  obtain ⟨U,us,J,ju,uf,jg,fi,gi⟩ := fourClasses f g sz
  exact alignTwo G dis anti hf hg us ju uf jg fi gi

/-- No criticality or clique-number assumption on this branch. -/
theorem highSplit (rank : 8 ≤ rk G W) (aw : A ⊆ W) (bw : B ⊆ W)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (sz : (W \ (A ∪ B)).card ≤ 9)
    (la : 3 ≤ rk G A) (lb : 3 ≤ rk G B) : Split G W 6 3 := by
  by_contra ns
  have up := nineGlue G dis anti sz (Nat.le_of_lt_succ (lowOutside G ns bw lb))
    (Nat.le_of_lt_succ (lowOutside G ns aw la))
  omega

#print axioms fourClasses
#print axioms nineGlue
#print axioms highSplit
end E628.Nine
