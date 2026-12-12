import Strip
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Strip
open Degrees
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

def forward (G : Digraph V) [DecidableRel G.Adj] (r : V → ℤ) :=
  (univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2 ∧ r p.1 < r p.2

omit [DecidableEq V] in
theorem best (G : Digraph V) [DecidableRel G.Adj] :
    ∃ r : V → ℤ, Function.Injective r ∧ ∀ t : V → ℤ, Function.Injective t →
      (forward G t).card ≤ (forward G r).card := by
  classical
  let r : V → ℤ := fun v => ((Fintype.equivFin V v).val : ℤ)
  have ri : Function.Injective r := by
    intro x y eq
    apply (Fintype.equivFin V).injective
    exact Fin.ext (Int.ofNat_inj.mp eq)
  let S := (univ : Finset (Finset (V × V))).filter fun F =>
    ∃ t : V → ℤ, Function.Injective t ∧ F = forward G t
  obtain ⟨F,m,max⟩ := exists_max_image S Finset.card
    ⟨forward G r,mem_filter.mpr ⟨mem_univ _,r,ri,rfl⟩⟩
  obtain ⟨t,ti,rfl⟩ := (mem_filter.mp m).2
  exact ⟨t,ti,fun u ui => max _ (mem_filter.mpr ⟨mem_univ _,u,ui,rfl⟩)⟩

theorem score_split (G : Digraph V) [DecidableRel G.Adj] (r : V → ℤ) (u : V) :
    (forward G r).card =
    ((forward G r).filter fun p => p.1 ≠ u ∧ p.2 ≠ u).card +
    (inc G.Adj (before r u) u).card + (out G.Adj (after r u) u).card := by
  let A := (forward G r).filter fun p => p.1 ≠ u ∧ p.2 ≠ u
  let B := (inc G.Adj (before r u) u).image fun x => (x,u)
  let C := (out G.Adj (after r u) u).image fun y => (u,y)
  have eq : forward G r = A ∪ B ∪ C := by
    ext ⟨x,y⟩
    simp [A,B,C,forward,before,after,inc,out]
    by_cases e : x = u <;> by_cases f : y = u <;> simp [e,f] <;> tauto
  have sep : Disjoint A B := by
    apply disjoint_left.mpr
    rintro p m n
    obtain ⟨x,_,rfl⟩ := mem_image.mp n
    exact (mem_filter.mp m).2.2 rfl
  have apart : Disjoint (A ∪ B) C := by
    apply disjoint_left.mpr
    rintro p m n
    obtain ⟨y,h,rfl⟩ := mem_image.mp n
    rcases mem_union.mp m with a|b
    · exact (mem_filter.mp a).2.1 rfl
    obtain ⟨x,k,e⟩ := mem_image.mp b
    have eq : x = u := (Prod.mk.inj e).1
    exact lt_irrefl _ (show r u < r u by simpa only [eq] using (mem_filter.mp (mem_filter.mp k).1).2)
  calc
    _ = (A ∪ B ∪ C).card := congrArg Finset.card eq
    _ = _ := by
      rw [card_union_of_disjoint apart,card_union_of_disjoint sep]
      unfold B C
      rw [card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).1),
          card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)]

theorem exists_balanced (tour : G.IsTournament) : ∃ r, Balanced G r := by
  obtain ⟨r,ri,optimal⟩ := best G
  have move (u : V) (z : ℤ) (free : ∀ y, r y ≠ z) :
      (inc G.Adj (before (Function.update r u z) u) u).card +
      (out G.Adj (after (Function.update r u z) u) u).card ≤
      (inc G.Adj (before r u) u).card + (out G.Adj (after r u) u).card := by
    let t := Function.update r u z
    have ti : Function.Injective t := by
      intro x y h
      by_cases a : x = u <;> by_cases b : y = u <;> simp [t,a,b] at h ⊢
      · exact (free y h.symm).elim
      · exact (free x h).elim
      · exact ri h
    have same : ((forward G t).filter fun p => p.1 ≠ u ∧ p.2 ≠ u) =
        ((forward G r).filter fun p => p.1 ≠ u ∧ p.2 ≠ u) := by
      ext ⟨x,y⟩
      by_cases a : x = u <;> by_cases b : y = u <;> simp [forward,t,a,b]
    have m := optimal t ti
    rw [score_split G t,score_split G r u,same] at m
    unfold t at m
    omega
  refine ⟨r,ri,?_,?_⟩
  · intro u
    obtain ⟨x,_,least⟩ := exists_min_image univ r ⟨u,mem_univ _⟩
    have m := move u (r x-1) (fun y => by have := least y (mem_univ _); omega)
    have le : out G.Adj (before r u) u ∪ out G.Adj (after r u) u ⊆
        out G.Adj (after (Function.update r u (r x-1)) u) u := by
      intro y hy
      have h : G.Adj u y := (mem_union.mp hy).elim (fun e => (mem_filter.mp e).2) (fun e => (mem_filter.mp e).2)
      have ne : y ≠ u := fun e => tour.1 u (e ▸ h)
      apply mem_filter.mpr
      exact ⟨by simp [after,ne]; have := least y (mem_univ _); omega,h⟩
    have sep : Disjoint (before r u) (after r u) :=
      disjoint_left.mpr fun _ a b => (not_lt.mpr (le_of_lt (mem_filter.mp a).2)) (mem_filter.mp b).2
    have b := card_le_card le
    rw [card_union_of_disjoint (show Disjoint (out G.Adj (before r u) u) (out G.Adj (after r u) u) from sep.mono (filter_subset _ _) (filter_subset _ _))] at b
    have cover : before r u ⊆ inc G.Adj (before r u) u ∪ out G.Adj (before r u) u := by
      intro y hy
      have ne : y ≠ u := fun e => lt_irrefl _ (show r u < r u by simpa only [e] using (mem_filter.mp hy).2)
      by_cases h : G.Adj u y
      · exact mem_union_right _ (mem_filter.mpr ⟨hy,h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hy,(tour.2 _ _ ne).mpr h⟩)
    have := (card_le_card cover).trans (card_union_le _ _)
    omega
  · intro u
    obtain ⟨x,_,greatest⟩ := exists_max_image univ r ⟨u,mem_univ _⟩
    have m := move u (r x+1) (fun y => by have := greatest y (mem_univ _); omega)
    have le : inc G.Adj (before r u) u ∪ inc G.Adj (after r u) u ⊆
        inc G.Adj (before (Function.update r u (r x+1)) u) u := by
      intro y hy
      have h : G.Adj y u := (mem_union.mp hy).elim (fun e => (mem_filter.mp e).2) (fun e => (mem_filter.mp e).2)
      have ne : y ≠ u := fun e => tour.1 u (e ▸ h)
      apply mem_filter.mpr
      exact ⟨by simp [before,ne]; have := greatest y (mem_univ _); omega,h⟩
    have sep : Disjoint (before r u) (after r u) :=
      disjoint_left.mpr fun _ a b => (not_lt.mpr (le_of_lt (mem_filter.mp a).2)) (mem_filter.mp b).2
    have b := card_le_card le
    rw [card_union_of_disjoint (show Disjoint (inc G.Adj (before r u) u) (inc G.Adj (after r u) u) from sep.mono (filter_subset _ _) (filter_subset _ _))] at b
    have cover : after r u ⊆ out G.Adj (after r u) u ∪ inc G.Adj (after r u) u := by
      intro y hy
      have ne : y ≠ u := fun e => lt_irrefl _ (show r u < r u by simpa only [e] using (mem_filter.mp hy).2)
      by_cases h : G.Adj y u
      · exact mem_union_right _ (mem_filter.mpr ⟨hy,h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hy,(tour.2 _ _ ne.symm).mpr h⟩)
    have := (card_le_card cover).trans (card_union_le _ _)
    omega

#print axioms best
#print axioms score_split
#print axioms exists_balanced
end SumnerLowDegree.Strip
