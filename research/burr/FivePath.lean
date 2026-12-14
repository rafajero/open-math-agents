import Four
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {d : ℕ}

def ReadyFive (d : ℕ) :=
  ∃ p : Fin 5 → V, Function.Injective p ∧
    (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧
    ∀ i : Fin 5, 0 < i.val → d ≤ (inc A univ (p i) \ univ.image p).card

set_option maxHeartbeats 3500000 in
include ori in
theorem readyFive (chi : ((2*(d+3)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ReadyFive A d := by
  let H := univ.filter fun x => d+3 ≤ (inc A univ x).card
  let B := univ \ H
  let R := Thirteen.flip A
  by_contra no
  have bad : ¬ SpinePath R H (fun _ => 0) 0 5 := by
    rintro ⟨p,pi,h,e⟩
    apply no
    refine ⟨p,pi,e,fun i a => ?_⟩
    have := (mem_filter.mp (h i).1).2
    have := missTwo A ori p pi e univ i a
    omega
  obtain ⟨f,opt⟩ := best R H (fun _ => 0) 0 (by decide : 0 < 5) bad
  have bd (x) := bounded R _ _ _ (by decide : 0 < 5) bad opt.1 x
  have pos (x) (h : x ∈ H) : 0 < f x := Nat.pos_of_ne_zero
    (fun z => (Nat.not_lt_zero _ (start R _ _ _ opt h z)))
  have small (x) (h : x ∈ B) : (inc A univ x).card < d+3 :=
    lt_of_not_ge fun a => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,a⟩)
  let Rich := fun x => x ∈ B ∧ d+2 ≤ (inc A B x).card
  have outward {x y} (h : Rich x) (a : y ∈ H) (e : (fromRel A).Adj x y) : A x y := by
    rcases ((fromRel_adj _ _ _).mp e).2 with u|u
    · exact u
    have := small _ h.1
    have := h.2
    have sub : inc A B x ⊆ inc A univ x := filter_subset_filter _ (subset_univ _)
    have eq := eq_of_subset_of_card_le sub (by omega)
    have v : y ∈ inc A univ x := mem_filter.mpr ⟨mem_univ _,u⟩
    rw [← eq] at v
    exact False.elim ((mem_sdiff.mp (mem_filter.mp v).1).2 a)
  let X := B.filter fun x => Rich x ∧ ∃ y ∈ H, A x y ∧ f y=3
  let F := H ∪ X
  let C := univ \ F
  let g := fun x => if x ∈ H then f x else 4
  have gx (x) (h : x ∈ X) : g x=4 := if_neg (mem_sdiff.mp (mem_filter.mp h).1).2
  have gh (x) (h : x ∈ H) : g x=f x := if_pos h
  have cap (x) (h : x ∈ F) : 0 < g x ∧ g x ≤ 4 := by
    rcases mem_union.mp h with a|a
    · rw [gh _ a];exact ⟨pos _ a,by have := bd x;omega⟩
    rw [gx _ a];decide
  have stop {x y} (a : Rich x) (b : y ∈ F) (xy : A x y) (four : g y=4) : False := by
    obtain ⟨z,zh,yz,z3⟩ : ∃ z ∈ H, A y z ∧ f z=3 := by
      rcases mem_union.mp b with t|t
      · rw [gh _ t] at four
        obtain ⟨z,e,v⟩ := (opt.1 y (by omega)).2.2 (by omega)
        exact ⟨z,(opt.1 z (by omega)).1,e,by omega⟩
      exact (mem_filter.mp t).2.2
    obtain ⟨q,qz,r,s⟩ := traceRank R _ _ _ opt.1 2 z z3
    let p := fun i : Fin 5 => if i.val=4 then x else if i.val=3 then y else q i.val
    have lo (i : Fin 5) (h : i.val < 3) : p i ∈ H ∧ g (p i)=i.val+1 := by
      simp only [p,if_neg (show i.val ≠ 4 by omega),if_neg (show i.val ≠ 3 by omega)]
      have u := r i.val (by omega)
      have v := (opt.1 (q i.val) (by omega)).1
      exact ⟨v,(gh _ v).trans u⟩
    have top (i : Fin 5) (h : i.val=4) : p i=x := if_pos h
    have mid (i : Fin 5) (h : i.val=3) : p i=y := by simp [p,h]
    have ranks (i : Fin 5) (h : i.val<4) : g (p i)=i.val+1 := by
      by_cases t : i.val=3
      · rw [mid _ t,four,t]
      exact (lo i (by omega)).2
    have ne (i : Fin 5) (h : i.val<4) : p i ≠ x := by
      by_cases t : i.val=3
      · rw [mid _ t];intro e; rw [e] at xy;exact ori _ _ xy xy
      intro e
      exact (mem_sdiff.mp a.1).2 (e ▸ (lo i (by omega)).1)
    have inj : Function.Injective p := by
      intro i j e
      by_cases t : i.val=4
      · by_cases u : j.val=4
        · exact Fin.ext (by omega)
        exact False.elim (ne j (by omega) (e.symm.trans (top i t)))
      by_cases u : j.val=4
      · exact False.elim (ne i (by omega) (e.trans (top j u)))
      have v := ranks i (by omega)
      rw [e,ranks j (by omega)] at v
      exact Fin.ext (by omega)
    have path (i j : Fin 5) (h : i.val+1=j.val) : A (p j) (p i) := by
      by_cases t : j.val=4
      · rw [top _ t,mid _ (by omega)];exact xy
      by_cases u : j.val=3
      · rw [mid _ u,show p i=z by simp [p,show i.val=2 by omega,qz]];exact yz
      rw [show p j=q j.val by simp [p,t,u],show p i=q i.val by simp [p,show i.val ≠ 4 by omega,show i.val ≠ 3 by omega],← h]
      exact s i.val (by omega)
    apply no
    refine ⟨p,inj,path,fun i h => ?_⟩
    by_cases t : p i ∈ H
    · have := (mem_filter.mp t).2
      have := missTwo A ori p inj path univ i h
      omega
    have high : Rich (p i) := by
      by_cases u : i.val=4
      · rw [top i u];exact a
      by_cases w : i.val=3
      · rw [mid _ w] at t ⊢
        exact (mem_filter.mp ((mem_union.mp b).resolve_left t)).2.1
      exact False.elim (t (lo _ (by omega)).1)
    have good : inc A B (p i) \ ({x,y} : Finset V) ⊆ inc A univ (p i) \ univ.image p := by
      intro v hv
      obtain ⟨k,l⟩ := mem_sdiff.mp hv
      obtain ⟨vb,arc⟩ := mem_filter.mp k
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,arc⟩,?_⟩
      intro u
      obtain ⟨j,_,e⟩ := mem_image.mp u
      by_cases w : j.val=4
      · exact l (by rw [← e,top _ w];simp)
      by_cases w : j.val=3
      · exact l (by rw [← e,mid _ w];simp)
      exact (mem_sdiff.mp vb).2 (e ▸ (lo _ (by omega)).1)
    have := card_le_card good
    have := card_sdiff_add_card_inter (inc A B (p i)) ({x,y} : Finset V)
    have := card_le_card (show inc A B (p i) ∩ ({x,y} : Finset V) ⊆ {x,y} from inter_subset_right)
    have bound : ({x,y} : Finset V).card ≤ 2 := by
      exact (card_insert_le _ _).trans (by simp)
    have := high.2
    omega
  let col := fun x => (⟨g x-1,by unfold g;have := bd x;split <;> omega⟩ : Fin (2*(d+3)+1))
  let N := fun x => F.filter ((fromRel A).Adj x)
  have budget (x) (hx : x ∈ C) : 2*(inc A C x).card + (∅ : Finset V).card + ((N x).image col).card ≤ 2*(d+3) := by
    have sub : C ⊆ B := sdiff_subset_sdiff Subset.rfl (subset_union_left)
    have a := small x (sub hx)
    have v : inc A C x ⊆ inc A univ x := filter_subset_filter _ (subset_univ _)
    have := card_le_card v
    rw [card_empty]
    by_cases cheap : (inc A C x).card ≤ d+1
    · have fee : ((N x).image col).card ≤ 4 := by
        apply smallImage
        intro y h
        change g y - 1 < 4
        have := cap y (mem_filter.mp h).1
        omega
      omega
    have eq := eq_of_subset_of_card_le v (by omega)
    have rich : Rich x := ⟨sub hx,le_trans (by omega : d+2 ≤ (inc A C x).card)
      (card_le_card (filter_subset_filter _ sub))⟩
    have fee : ((N x).image col).card ≤ 2 := by
      apply smallImage
      intro y h
      obtain ⟨b,e⟩ := mem_filter.mp h
      have xy : A x y := by
        rcases ((fromRel_adj _ _ _).mp e).2 with u|u
        · exact u
        have w : y ∈ inc A univ x := mem_filter.mpr ⟨mem_univ _,u⟩
        rw [← eq] at w
        exact False.elim ((mem_sdiff.mp (mem_filter.mp w).1).2 b)
      change g y-1 < 2
      have := cap y b
      have no4 : g y ≠ 4 := stop rich b xy
      by_contra! high
      have three : g y=3 := by omega
      have yh := (mem_union.mp b).resolve_right (fun z => by have := gx y z;omega)
      exact (mem_sdiff.mp hx).2 (mem_union_right _ (mem_filter.mpr
        ⟨rich.1,rich,y,yh,xy,(gh _ yh).symm.trans three⟩))
    omega
  have pc : Proper A F col := by
    intro x hx y hy e eq
    have := congrArg Fin.val eq
    change g x-1=g y-1 at this
    have aa := cap x hx
    have bb := cap y hy
    have same : g x=g y := by omega
    rcases mem_union.mp hx with a|a
    · rcases mem_union.mp hy with b|b
      · rw [gh _ a,gh _ b] at same
        exact apart R opt (pos _ a) (pos _ b) (by
          obtain ⟨ne,t⟩ := (fromRel_adj _ _ _).mp e
          exact (fromRel_adj _ _ _).mpr ⟨ne,t.symm⟩) same
      have ry := (mem_filter.mp b).2.1
      exact stop ry hx (outward ry a e.symm) (same.trans (gx _ b))
    have rx := (mem_filter.mp a).2.1
    have yy := same.symm.trans (gx _ a)
    rcases ((fromRel_adj _ _ _).mp e).2 with u|u
    · exact stop rx hy u yy
    rcases mem_union.mp hy with b|b
    · exact stop rx hy (outward rx b e) yy
    exact stop (mem_filter.mp b).2.1 hx u (gx _ a)
  obtain ⟨g,_,pg⟩ := biPaint (fromRel A) (m:=d+3) (B:=C) (F:=F)
    (Finset.disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2))
    (inc A C) (fun _ => ∅) N col budget
    (by
      intro x a y b e
      rcases ((fromRel_adj _ _ _).mp e).2 with t|t
      · exact .inr (.inl (mem_filter.mpr ⟨a,t⟩))
      exact .inl (mem_filter.mpr ⟨b,t⟩))
    (fun _ _ _ b e => .inr (.inr (mem_filter.mpr ⟨b,e⟩))) pc
  have all (z : V) : z ∈ C ∪ F := by by_cases t : z ∈ F <;> simp [C,t]
  have color : (fromRel A).Colorable (2*(d+3)+1) :=
    ⟨Coloring.mk g (fun {x y} a => pg _ (all x) _ (all y) a)⟩
  have lt : 2*(d+3)+2 ≤ 2*(d+3)+1 := by
    exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr color)
  omega
#print axioms readyFive
end BurrP1.Twin.Spine
