import ForkPaint
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x) {m s c d : ℕ}


namespace Fork
include ori in
theorem slots {f : V → ℕ} (safe : Safe A m s f) (p : Fin c → V)
    (pi : Function.Injective p)
    (path : ∀ i j, i.val+1=j.val → A (p j) (p i))
    (r : ∀ i, f (p i) = i.val+1) (w : V) (rw1 : f w=1)
    (no : ∀ i : Fin c, i.val=0 → ¬ A w (p i)) (i : Fin c) :
    m+2 ≤ (inc A univ (p i) \ insert w (univ.image p)).card+c := by
  obtain ⟨t,_,lt,cnt⟩ := safe (p i) (by rw [r];omega)
  rw [r] at lt
  by_cases hit : w ∈ inc A (pool f t) (p i)
  · obtain ⟨inpool,arc⟩ := mem_filter.mp hit
    have := (mem_filter.mp inpool).2
    have zero : t=0 := by omega
    have pos : 0 < i.val := Nat.pos_of_ne_zero (fun e => no _ e arc)
    have sub : inc A (pool f t) (p i) ⊆ inc A univ (p i) :=
      filter_subset_filter _ (subset_univ _)
    have lose : inc A univ (p i) \ univ.image p ⊆
        insert w (inc A univ (p i) \ insert w (univ.image p)) := by
      intro x a
      obtain ⟨b,n⟩ := mem_sdiff.mp a
      by_cases e : x=w
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨b,fun h => n ((mem_insert.mp h).resolve_left e)⟩)
    have a := (card_le_card lose).trans (card_insert_le _ _)
    have b := card_le_card sub
    have u := missTwo A ori p pi path univ i pos
    omega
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
  have z : I \ P ⊆ inc A univ (p i) \ insert w (univ.image p) := by
    intro v h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2⟩,?_⟩
    intro u
    have eq := (mem_insert.mp u).resolve_right b
    exact hit (eq ▸ a)
  have := card_le_card z
  change m+1 ≤ I.card+t at cnt
  omega

include ori in
theorem splitPair (hc : 1 < c) (room : c ≤ 2*m+2)
    (chi : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ (p : Fin c → V) (w : V), Function.Injective p ∧ (∀ i, p i ≠ w) ∧
      (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧
      (∀ i : Fin c, i.val=1 → A (p i) w) ∧
      (∀ i, m+2 ≤ (inc A univ (p i) \ insert w (univ.image p)).card+c) ∧
      m+1 ≤ (inc A univ w \ insert w (univ.image p)).card+c := by
  obtain ⟨s,f,ok,v,h⟩ := longFork A ori hc room chi
  have valid : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f := by
    intro x a
    refine ⟨mem_univ _,by omega,fun b => ?_⟩
    obtain ⟨y,e,r⟩ := (ok.path x b).1
    exact ⟨y,e,by omega⟩
  obtain ⟨q,_,r,e⟩ := traceRank _ _ _ _ valid (f v-1) v (by omega)
  have one : f (q 1)=2 := r 1 (by omega)
  obtain ⟨y,w,ay,aw,ry,rw1,ne,no⟩ :
      ∃ y w, A (q 1) y ∧ A (q 1) w ∧ f y=1 ∧ f w=1 ∧ y ≠ w ∧ ¬ A w y := by
    obtain ⟨y,w,a,b,g,l,n⟩ := (ok.path (q 1) (by omega)).2 (by omega)
    by_cases u : A w y
    · exact ⟨w,y,b,a,l,g,n.symm,ori _ _ u⟩
    exact ⟨y,w,a,b,g,l,n,u⟩
  let p := fun i : Fin c => if i.val=0 then y else q i.val
  have rank (i : Fin c) : f (p i)=i.val+1 := by
    unfold p;split
    next z => rw [ry,z]
    exact r _ (by omega)
  have pi : Function.Injective p := by
    intro i j eq
    have := rank i
    rw [eq,rank] at this
    exact Fin.ext (by omega)
  have path (i j : Fin c) (a : i.val+1=j.val) : A (p j) (p i) := by
    simp only [p,if_neg (show j.val ≠ 0 by omega)]
    by_cases b : i.val=0
    · rw [if_pos b,show j.val=1 by omega];exact ay
    rw [if_neg b,← a]
    exact e i.val (by omega)
  refine ⟨p,w,pi,?_,path,?_,slots A ori ok.safe p pi path rank w rw1 ?_,?_⟩
  · intro i eq
    have := rank i
    rw [eq,rw1] at this
    exact ne ((show p i=y from if_pos (by omega)).symm.trans eq)
  · intro i u
    simpa [p,u] using aw
  · intro i u
    rw [show p i=y from if_pos u]
    exact no
  obtain ⟨t,_,b,cnt⟩ := ok.safe w (by omega)
  have a := card_le_card (show inc A (pool f t) w ⊆ inc A univ w from
    filter_subset_filter _ (subset_univ _))
  let I := inc A univ w
  have sub : I ∩ insert w (univ.image p) ⊆ univ.image p := by
    intro z u
    obtain ⟨i,j⟩ := mem_inter.mp u
    apply (mem_insert.mp j).resolve_left
    rintro rfl
    exact ori _ _ (mem_filter.mp i).2 (mem_filter.mp i).2
  have size : (univ.image p).card ≤ c := card_image_le.trans (by simp)
  have h1 := (card_le_card sub).trans size
  have h2 := card_sdiff_add_card_inter I (insert w (univ.image p))
  unfold I at *
  omega
#print axioms slots
#print axioms splitPair
end Fork
end BurrP1.Twin.Spine
