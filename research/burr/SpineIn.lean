import SpineBound
/- A second application of the rank argument. Grow a path backwards,
   starting at the sink. Low indegree costs two units per predecessor. -/
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {c d m : ℕ}

set_option maxHeartbeats 950000 in
theorem backwards (hc : 0 < c) (room : c ≤ 2*m+2)
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    SpinePath (Thirteen.flip A) univ (fun x => 2*(inc A univ x).card) (2*m+1) c := by
  let h := fun x => 2*(inc A univ x).card
  let R := Thirteen.flip A
  by_contra no
  obtain ⟨f,opt⟩ := best R univ h (2*m+1) hc no
  have bd (x) : f x < c := bounded R _ _ _ hc no opt.1 x
  let p (x : V) : Fin (2*m+1) := ⟨f x-1,by have := bd x;omega⟩
  have pc : Proper A (Mark f) p := by
    apply reverseProper
    intro x a y b e eq
    have u := (mem_filter.mp a).2
    have v := (mem_filter.mp b).2
    have := congrArg Fin.val eq
    dsimp only [p] at this
    exact apart R opt u v e (by omega)
  let B := univ \ Mark f
  let extra := fun x => (Mark f).filter (fun y => A x y)
  have zero {x} (u : x ∈ B) : f x=0 := by
    have z : ¬0 < f x := fun a => (mem_sdiff.mp u).2 (mem_filter.mpr ⟨mem_univ _,a⟩)
    omega
  refine (biPaint (fromRel A) (m:=m) (B:=B) (F:=Mark f)
    (Finset.disjoint_left.mpr (fun _ u => (mem_sdiff.mp u).2))
      (inc A univ) (fun _ => ∅) extra p ?_ ?_ ?_ pc).elim ?_
  · intro x a
    have z := zero a
    have low := start R _ _ _ opt (mem_univ _) z
    have fee : ((extra x).image p).card ≤ 2*m-h x := by
      apply smallImage
      intro y hy
      obtain ⟨b,e⟩ := mem_filter.mp hy
      have pos := (mem_filter.mp b).2
      have ne : y ≠ x := by rintro rfl;omega
      have := promote R _ _ _ opt (show R y x from e) ne pos (mem_univ _) (.inl z)
      dsimp only [p];omega
    unfold h at low fee
    rw [card_empty];omega
  · intro x a y b e
    rcases ((fromRel_adj _ _ _).mp e).2 with t|t
    · exact .inr (.inl (mem_filter.mpr ⟨mem_univ _,t⟩))
    exact .inl (mem_filter.mpr ⟨mem_univ _,t⟩)
  · intro x a y b e
    rcases ((fromRel_adj _ _ _).mp e).2 with t|t
    · exact .inr (.inr (mem_filter.mpr ⟨b,t⟩))
    exact .inl (mem_filter.mpr ⟨mem_univ _,t⟩)
  intro g k
  obtain ⟨_,pg⟩ := k
  have all (z : V) : z ∈ B ∪ Mark f := by by_cases a : z ∈ Mark f <;> simp [B,a]
  have col : (fromRel A).Colorable (2*m+1) :=
    ⟨Coloring.mk g (fun {x y} e => pg _ (all x) _ (all y) e)⟩
  have lt : 2*m+2 ≤ 2*m+1 := by
    exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  omega

omit [Fintype V] in
include ori in
theorem missTwo (p : Fin c → V) (pi : Function.Injective p)
    (path : ∀ i j, i.val+1=j.val → A (p j) (p i))
    (F : Finset V) (i : Fin c) (pos : 0 < i.val) :
    (inc A F (p i)).card + 2 ≤ (inc A F (p i) \ univ.image p).card+c := by
  let j : Fin c := ⟨i.val-1,by omega⟩
  have a : A (p i) (p j) := path j i (by dsimp only [j];omega)
  have ji : p j ≠ p i := pi.ne (by apply Fin.ne_of_val_ne;dsimp only [j];omega)
  let P := univ.image p
  let I := inc A F (p i)
  have sub : I ∩ P ⊆ (P.erase (p i)).erase (p j) := by
    intro v h
    obtain ⟨u,w⟩ := mem_inter.mp h
    have e := (mem_filter.mp u).2
    apply mem_erase.mpr
    refine ⟨?_,mem_erase.mpr ⟨?_,w⟩⟩
    · rintro rfl;exact ori _ _ a e
    rintro rfl;exact ori _ _ e e
  have ip : p i ∈ P := mem_image_of_mem _ (mem_univ _)
  have jp : p j ∈ P.erase (p i) := mem_erase.mpr ⟨ji,mem_image_of_mem _ (mem_univ _)⟩
  have tot : P.card ≤ c := card_image_le.trans (by simp)
  have := card_erase_add_one ip
  have := card_erase_add_one jp
  have := card_le_card sub
  have := card_sdiff_add_card_inter I P
  change I.card + 2 ≤ (I \ P).card+c
  omega
#print axioms backwards
#print axioms missTwo
end BurrP1.Twin.Spine
