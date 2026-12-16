import CGBundle
/- Burr • P02.1.4 L13.5 • CH • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial results. -/
-- CHSwap
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  {b c s : ℕ}
set_option maxHeartbeats 2500000

/-- Replace the beginning of the prefix by the rich path into a,
then a and y. The former penultimate vertex z becomes the parent of y.
Its outgoing arcs avoid the new prefix except at y. -/
theorem swapSix (Z F H U : Finset V) (f : V→ℕ) (P6 P7 P8 : Finset V)
    (p : V→Fin (2*(b+c-1)+5+s)) (paint : Painted A Z F H f P6 P7 P8 b c s (s+6) p)
    (off : ∀ z∈U,paintRank f P6 P7 P8 s z=0) (sub : U⊆Z \ (F ∪ H))
    (hc : s+9≤c) (x y z a : V) (hy : y∈P7 ∨ y∈P8) (yx : A y x)
    (ha : a∈H) (ay : A a y) (hz : z∈P6) (zy : A z y) :
    Entry A Z F U x (s+6) b c s := by
  obtain ⟨ym,yu,y6,y0,_,_⟩ := topFacts A Z F H U f P6 P7 P8 p paint off y hy
  obtain ⟨zm,z0,_,_,deg,avoid⟩ := paint.lay.mem6 z hz
  obtain ⟨r,ri,rich,walk,link⟩ := paint.group.path a ha
  have safe (w) (hw : w∈Rich A Z F H) : w∈Z \ F ∧ w∉U := by
    have pos := richMarked A Z F H paint.group f paint.opt w hw
    refine ⟨(mem_filter.mp hw).1,fun wu => ?_⟩
    have zero := off w wu
    rw [oldMark A Z F H f P6 P7 P8 paint.lay w pos] at zero
    omega
  have pre : Prefix A Z F U a r := ⟨ri,fun k => safe _ (rich k),walk,link⟩
  have au : a∉U := fun h => (mem_sdiff.mp (sub h)).2 (mem_union_right _ ha)
  have fresh : a∉univ.image r := by
    intro h
    obtain ⟨k,_,eq⟩ := mem_image.mp h
    have outside := (mem_sdiff.mp (richPoint A Z F H paint.group _ (rich k)).1).2
    rw [eq] at outside
    exact outside (mem_union_right _ ha)
  obtain ⟨q,qp,old,last⟩ :=
    appendPrefix A Z F U y a r pre (paint.group.sub ha) au fresh ay
  let W := Rich A Z F H ∪ H
  have inW (w) (hw : w∈univ.image q) : w∈W := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hw
    by_cases h : k.val<s+5
    · rw [old k h]
      exact mem_union_left _ (rich _)
    rw [last k (by omega)]
    exact mem_union_right _ ha
  have outside (w) (wz : w∈Z \ (F ∪ H)) (zero : f w=0) : w∉W := by
    intro h
    rcases mem_union.mp h with wr|wh
    · have := richMarked A Z F H paint.group f paint.opt w wr
      omega
    exact (mem_sdiff.mp wz).2 (mem_union_right _ wh)
  have yf : y∈Z \ F :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp ym).1,fun h => (mem_sdiff.mp ym).2 (mem_union_left _ h)⟩
  obtain ⟨t,tp,prev,final⟩ := appendPrefix A Z F U x y q qp yf yu
    (fun h => outside y ym y0 (inW y h)) yx
  have part (w) (hw : w∈univ.image t) : w=y ∨ w∈W := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hw
    by_cases h : k.val<s+6
    · rw [prev k h]
      exact .inr (inW _ (mem_image_of_mem _ (mem_univ _)))
    exact .inl (final k (by omega))
  have zu : z∉U := by
    intro h
    have zero := off z h
    rw [paintRank,if_pos hz] at zero
    omega
  have zt : z∉univ.image t := by
    intro h
    exact y6 (((part z h).resolve_right (outside z zm z0)) ▸ hz)
  have cost : out A univ z ⊆ insert y (out A univ z \ univ.image t) := by
    intro w hw
    by_cases onPath : w∈univ.image t
    · exact mem_insert.mpr (.inl ((part w onPath).resolve_right
        (fun wh => avoid w wh (mem_filter.mp hw).2)))
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨hw,onPath⟩)
  refine ⟨s+7,by omega,by omega,fun _ => le_rfl,t,tp,fun _ =>
    ⟨by omega,z,zu,zt,?_,?_⟩⟩
  · rw [dif_pos (by omega : s+6<s+7),final _ rfl]
    exact zy
  have := (card_le_card cost).trans (card_insert_le _ _)
  omega
#print axioms swapSix
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CHGenuine
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
omit [Fintype V] [DecidableRel A] in
theorem addStart (Z F U : Finset V) (x a : V) (q : Fin (n+1)→V)
    (pr : Prefix A Z F U x q) (mem : a∈Z \ F) (au : a∉U)
    (fresh : a∉univ.image q) (e : A a (q 0)) :
    ∃ r : Fin (n+2)→V, Prefix A Z F U x r ∧ ∀ k,r (Fin.succ k)=q k := by
  let r : Fin (n+2)→V := Fin.cons a q
  have ri : Function.Injective r := by
    apply Fin.cons_injective_iff.mpr
    refine ⟨?_,pr.1⟩
    rintro ⟨k,h⟩
    exact fresh (mem_image.mpr ⟨k,mem_univ _,h⟩)
  have old (k : Fin (n+1)) : r (Fin.succ k)=q k := Fin.cons_succ (α:=fun _ => V) a q k
  have first : r 0=a := Fin.cons_zero (α:=fun _ => V) a q
  refine ⟨r,⟨ri,?_,?_,?_⟩,old⟩
  · intro k
    cases k using Fin.cases with
    | zero => rw [first];exact ⟨mem,au⟩
    | succ k => rw [old];exact pr.2.1 k
  · intro k l eq
    cases l using Fin.cases with
    | zero => simp at eq
    | succ l =>
      rw [old]
      cases k using Fin.cases with
      | zero =>
        rw [first,show l=0 from (by simpa using eq)]
        exact e
      | succ k => rw [old];exact pr.2.2.1 _ _ (by simpa using eq)
  intro k eq
  cases k using Fin.cases with
  | zero => simp at eq
  | succ k => rw [old];exact pr.2.2.2 _ (by simpa using eq)
#print axioms addStart
theorem genuineSix
(Z F H U : Finset V) (f : V→ℕ) (P6 P7 P8 : Finset V)
    (p : V→Fin (2*(b+c-1)+5+s)) (paint : Painted A Z F H f P6 P7 P8 b c s (s+6) p)
    (off : ∀ z∈U,paintRank f P6 P7 P8 s z=0) (sub : U⊆Z \ (F ∪ H))
    (hc : s+9≤c) (exp : Expand (Thirteen.flip A) (b+c-1) 2 F)
    (x y z a : V) (hy : y∈P7 ∨ y∈P8) (yx : A y x) (ha : a∈H) (ay : A a y)
    (hz : f z=s+6) (zy : A z y) : Entry A Z F U x (s+6) b c s := by
  obtain ⟨my,yu,y6,fy,_⟩ := topFacts A Z F H U f P6 P7 P8 p paint off y hy
  obtain ⟨q,prep,rich,tail⟩ := sixthTrack A Z F H U f P6 P7 P8 p paint off y z zy (.inr hz)
  have fresh : y∉univ.image q := by
    intro h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact Nat.ne_of_gt (richMarked A Z F H paint.group f paint.opt _ ((rich k).resolve_right y6)) fy
  have sub' : Z \ (F∪H)⊆Z \ F :=
    fun _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun e => (mem_sdiff.mp h).2 (mem_union_left _ e)⟩
  obtain ⟨r,pre,old,last⟩ := appendPrefix A Z F U x y q prep (sub' my) yu fresh yx
  have au : a∉U := fun h => (mem_sdiff.mp (sub h)).2 (mem_union_right _ ha)
  have ar : a∉univ.image r := by
    intro h
    obtain ⟨k,_,eq⟩ := mem_image.mp h
    rw [← eq] at ha
    by_cases kq : k.val<s+6
    · rw [old k kq] at ha
      have mem : q ⟨k.val,kq⟩ ∈ Z \ (F∪H) :=
        (rich _).elim (fun h => (richPoint A Z F H paint.group _ h).1)
          (fun h => (paint.lay.mem6 _ h).1)
      exact (mem_sdiff.mp mem).2 (mem_union_right _ ha)
    rw [last k (by omega)] at ha
    exact (mem_sdiff.mp my).2 (mem_union_right _ ha)
  by_cases first : A a (r 0)
  · obtain ⟨t,path,shift⟩ := addStart A Z F U x a r pre (paint.group.sub ha) au ar first
    refine ⟨s+8,by omega,le_rfl,fun _ => by omega,t,path,fun _ => ?_⟩
    apply offerF A Z F U (sub.trans sub') exp x t path (by omega) (by omega)
    rw [dif_pos (by omega : s+6<s+8)]
    let k : Fin (s+7) := ⟨s+5,by omega⟩
    change (inc A F (t k.succ)).Nonempty
    rw [shift,old k (by dsimp [k];omega)]
    apply (richPoint A Z F H paint.group _ ((rich _).resolve_right ?_)).2
    rw [tail _ rfl]
    intro h
    have := (paint.lay.mem6 _ h).2.1
    omega
  refine ⟨s+7,by omega,by omega,fun _ => le_rfl,r,pre,fun _ => ⟨by omega,a,au,ar,?_,?_⟩⟩
  · rw [dif_pos (by omega : s+6<s+7),last _ rfl]
    exact ay
  have ss : out A univ a ∩ univ.image r ⊂ univ.image r := by
    refine ⟨inter_subset_right,fun h => first ?_⟩
    exact (mem_filter.mp (mem_inter.mp (h (mem_image.mpr ⟨0,mem_univ _,rfl⟩))).1).2
  have := card_lt_card ss
  have cap : (univ.image r).card ≤ s+7 := card_image_le.trans (by simp)
  have := card_sdiff_add_card_inter (out A univ a) (univ.image r)
  have := paint.group.degree a ha
  omega
#print axioms genuineSix
theorem specialEntry
(Z F H U : Finset V) (f : V→ℕ) (P6 P7 P8 : Finset V)
    (p : V→Fin (2*(b+c-1)+5+s)) (paint : Painted A Z F H f P6 P7 P8 b c s (s+6) p)
    (off : ∀ z∈U,paintRank f P6 P7 P8 s z=0) (sub : U⊆Z \ (F ∪ H))
    (hc : s+9≤c) (exp : Expand (Thirteen.flip A) (b+c-1) 2 F)
    (x : V) (sp : Special A H P7 P8 x) : Entry A Z F U x (s+6) b c s := by
  obtain ⟨y,hy,yx,a,mem⟩ := sp
  obtain ⟨ha,ay⟩ := mem_filter.mp mem
  obtain ⟨_,_,_,_,_,z,zy,hz⟩ := topFacts A Z F H U f P6 P7 P8 p paint off y hy
  rcases hz with h|h
  · exact swapSix A Z F H U f P6 P7 P8 p paint off sub hc x y z a hy yx ha ay h zy
  exact genuineSix A Z F H U f P6 P7 P8 p paint off sub hc exp x y z a hy yx ha ay h zy
#print axioms specialEntry
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
