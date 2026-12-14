import StageRank
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x) {m s c d : ℕ}

include ori in
theorem longStage (hc : 0 < c) (room : c ≤ 2*m+2)
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ s f, Stage A m s f ∧ ∃ v, c ≤ f v := by
  by_contra! bd
  obtain ⟨f,ok⟩ := stages A ori bd c
  have cap := bd c f ok
  let p (x : V) : Fin (2*m+1) := ⟨f x-1,by have := cap x;omega⟩
  have pc : Proper A (Mark f) p := by
    intro x a y b e eq
    have u := (mem_filter.mp a).2
    have v := (mem_filter.mp b).2
    have := congrArg Fin.val eq
    dsimp only [p] at this
    rcases ((fromRel_adj _ _ _).mp e).2 with z|z
    · exact ok.low _ _ z u (cap x).le (by omega)
    exact ok.low _ _ z v (cap y).le (by omega)
  let B := univ \ Mark f
  let extra := fun x => (Mark f).filter (fun y => A x y)
  refine (biPaint (fromRel A) (m:=m) (B:=B) (F:=Mark f)
    (Finset.disjoint_left.mpr (fun _ u => (mem_sdiff.mp u).2))
      (inc A B) (inc A (Mark f)) extra p ?_ ?_ ?_ pc).elim ?_
  · intro x a
    have z : f x=0 := Nat.eq_zero_of_not_pos fun h =>
      (mem_sdiff.mp a).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    have fee : ((extra x).image p).card ≤ m-(inc A B x).card := by
      apply smallImage
      intro y hy
      obtain ⟨b,e⟩ := mem_filter.mp hy
      have pos := (mem_filter.mp b).2
      have bill : (inc A B x).card + f y ≤ m := ok.fee x y z e pos (cap y)
      dsimp only [p];omega
    have dis : Disjoint (inc A B x) (inc A (Mark f) x) :=
      Finset.disjoint_left.mpr fun _ h t => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_filter.mp t).1
    have sub : inc A B x ∪ inc A (Mark f) x ⊆ inc A univ x := union_subset
      (filter_subset_filter _ (subset_univ _)) (filter_subset_filter _ (subset_univ _))
    have h := (card_le_card sub).trans (ok.small x z hc)
    rw [card_union_of_disjoint dis] at h
    omega
  · intro x a y b e
    rcases ((fromRel_adj _ _ _).mp e).2 with t|t
    · exact .inr (.inl (mem_filter.mpr ⟨a,t⟩))
    exact .inl (mem_filter.mpr ⟨b,t⟩)
  · intro x a y b e
    rcases ((fromRel_adj _ _ _).mp e).2 with t|t
    · exact .inr (.inr (mem_filter.mpr ⟨b,t⟩))
    exact .inr (.inl (mem_filter.mpr ⟨b,t⟩))
  intro g k
  obtain ⟨_,pg⟩ := k
  have all (z : V) : z ∈ B ∪ Mark f := by by_cases a : z ∈ Mark f <;> simp [B,a]
  have col : (fromRel A).Colorable (2*m+1) :=
    ⟨Coloring.mk g (fun {x y} e => pg _ (all x) _ (all y) e)⟩
  have lt : 2*m+2 ≤ 2*m+1 := by
    exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  omega

include ori in
theorem roomOutside {f : V → ℕ} (safe : Safe A m s f) (p : Fin c → V)
    (r : ∀ i, f (p i) = i.val+1) (i : Fin c) :
    m+2 ≤ (inc A univ (p i) \ univ.image p).card+c := by
  obtain ⟨t,_,lt,cnt⟩ := safe (p i) (by rw [r];omega)
  rw [r] at lt
  let S := univ.filter (fun j : Fin c => t ≤ j.val)
  have si : i ∈ S := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have size : S.card ≤ c-t := by
    have sub : S.image Fin.val ⊆ Ico t c := by
      intro z h
      obtain ⟨v,u,rfl⟩ := mem_image.mp h
      exact mem_Ico.mpr ⟨(mem_filter.mp u).2,v.isLt⟩
    have := card_le_card sub
    rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at this
    exact this
  let I := inc A (pool f t) (p i)
  let P := univ.image p
  have sub : I ∩ P ⊆ (S.erase i).image p := by
    intro v h
    obtain ⟨a,b⟩ := mem_inter.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp b
    obtain ⟨w,e⟩ := mem_filter.mp a
    have q := (mem_filter.mp w).2
    rw [r] at q
    have ne : j ≠ i := by rintro rfl;exact ori _ _ e e
    exact mem_image.mpr ⟨j,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩,rfl⟩
  have a := (card_le_card sub).trans card_image_le
  have b := card_erase_add_one si
  have h := card_sdiff_add_card_inter I P
  have z : I \ P ⊆ inc A univ (p i) \ univ.image p :=
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl
  have := card_le_card z
  change m+1 ≤ I.card+t at cnt
  omega

include ori in
theorem stocked (hc : 0 < c) (room : c ≤ 2*m+2)
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ p : Fin c → V, Function.Injective p ∧
      (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧
      ∀ i, m+2 ≤ (inc A univ (p i) \ univ.image p).card+c := by
  obtain ⟨s,f,ok,v,h⟩ := longStage A ori hc room chi
  obtain ⟨q,_,r,e⟩ := traceRank _ _ _ _ ok.path (f v-1) v (by omega)
  let p := fun i : Fin c => q i.val
  have rank (i : Fin c) : f (p i)=i.val+1 := r _ (by omega)
  refine ⟨p,?_,?_,roomOutside A ori ok.safe p rank⟩
  · intro i j eq
    have := rank i
    rw [eq,rank] at this
    exact Fin.ext (by omega)
  intro i j eq
  unfold p
  rw [← eq]
  exact e i.val (by omega)
#print axioms longStage
#print axioms roomOutside
#print axioms stocked
end BurrP1.Twin.Spine
