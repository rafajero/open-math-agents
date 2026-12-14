import ThirdSlots
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x) {m s c d : ℕ}


namespace Third
include ori in
theorem splitPair (hc : 2 < c) (room : c ≤ 2*m+2)
    (chi : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ (p : Fin c → V) (w : V), Function.Injective p ∧ (∀ i, p i ≠ w) ∧
      (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧
      (∀ i : Fin c, i.val=2 → A (p i) w) ∧
      (∀ i, m+2 ≤ (inc A univ (p i) \ insert w (univ.image p)).card+c) ∧
      m+1 ≤ (inc A univ w \ insert w (univ.image p)).card+c := by
  obtain ⟨s,f,ok,v,h⟩ := longFork A ori (show 1 < c by omega) room chi
  have valid : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f := by
    intro x a
    refine ⟨mem_univ _,by omega,fun b => ?_⟩
    obtain ⟨y,e,r⟩ := (ok.path x b).1
    exact ⟨y,e,by omega⟩
  obtain ⟨q,_,r,e⟩ := traceRank _ _ _ _ valid (f v-1) v (by omega)
  have two : f (q 2)=3 := r 2 (by omega)
  obtain ⟨x,z,w,yx,xz,yw,xr,zr,fw,tw,wx,wz,av,no⟩ := pick A ori ok.path (q 2) two
  let p := fun i : Fin c => if i.val=0 then z else if i.val=1 then x else q i.val
  have rank (i : Fin c) : f (p i)=i.val+1 := by
    unfold p;split_ifs <;> first | omega | exact r _ (by omega)
  have pi : Function.Injective p := by
    intro i j eq
    have := rank i
    rw [eq,rank] at this
    exact Fin.ext (by omega)
  have path (i j : Fin c) (a : i.val+1=j.val) : A (p j) (p i) := by
    by_cases b : i.val=0
    · simpa [p,b,show j.val=1 by omega] using xz
    by_cases d : i.val=1
    · simpa [p,d,show j.val=2 by omega] using yx
    simpa [Thirteen.flip,p,b,d,show j.val ≠ 0 by omega,show j.val ≠ 1 by omega,a] using e i.val (by omega)
  let y : Fin c := ⟨2,hc⟩
  have py : p y=q 2 := by simp [p,y]
  refine ⟨p,w,pi,?_,path,?_,slots A ori ok.safe p path rank w fw tw ?_ y rfl ?_,?_⟩
  · intro i eq
    have := rank i
    rw [eq] at this
    by_cases b : i.val=0
    · exact wz (by simpa [p,b] using eq.symm)
    exact wx (by simpa [p,show i.val=1 by omega] using eq.symm)
  · intro i u
    simpa [p,u] using yw
  · intro i u
    simpa [p,u] using av
  · intro i u
    simpa [p,u,py] using no
  obtain ⟨t,_,b,cnt⟩ := ok.safe w fw
  let I := inc A (pool f t) w
  let S := univ.filter (fun i : Fin c => t ≤ i.val)
  have sub : I ∩ insert w (univ.image p) ⊆ S.image p := by
    intro v hv
    obtain ⟨a,l⟩ := mem_inter.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp ((mem_insert.mp l).resolve_left (by
      rintro rfl;exact ori _ _ (mem_filter.mp a).2 (mem_filter.mp a).2))
    have h := (mem_filter.mp (mem_filter.mp a).1).2
    rw [rank] at h
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩
  have h1 := (card_le_card sub).trans card_image_le
  have h2 := card_sdiff_add_card_inter I (insert w (univ.image p))
  have h3 : S.image Fin.val ⊆ Ico t c := by
    intro v hv
    obtain ⟨j,h,rfl⟩ := mem_image.mp hv
    exact mem_Ico.mpr ⟨(mem_filter.mp h).2,j.isLt⟩
  have size := card_le_card h3
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at size
  have h4 := card_le_card (show I \ insert w (univ.image p) ⊆ inc A univ w \ insert w (univ.image p)
    from sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  change m+1 ≤ I.card+t at cnt
  omega
#print axioms splitPair
end Third
end BurrP1.Twin.Spine
