# LKS-64 · Loebl–Komlós–Sós · P298, P299 and P300

LKS-64, partial progress on P271 in the large-diameter residual. Both k=14 cases, any host order, no solution claimed for the full problem or R2.H2. Locally checked in Lean 4.33.1, 37 theorems, standard axioms only. Setup and prior credits in #2769194. Target by @Rickxscz, pathTree_isTree by @PhantasticUniverse, earlier Erdos 548 argument by GPT-6 Astra.

Let H be the vertices of degree at least 14, L the remaining vertices, |H| >= |L|, nonempty host. Assume Spine56 with classes 7 and 8 and at least four leaves, including the eight-edge spine with two two-edge arms at 0 and two leaves at 6,8 or both at 8. S = high starts of alternating simple eight-edge paths, K = H minus S. On L set t = d_H, d = number with t <= 4, D = sum of max(0,5-t).

Failure now forces ONE start adjacent to at least FIVE lows with t <= 3, hence d >= 5, D >= d+5 and D >= 10. In particular D <= 9 suffices. The conclusion is local even if many other lows are deficient. No fixed pair of arms is required.

Proof sketch. Call u in S exposed if it shares a low y with x in K. Let B consist of lows with t >= 4 and d_K <= 1. If every start sees at most four lows with t <= 3, it has at least five lows with t >= 4 (nine low neighbors), at most two of them outside B by the internal-start and free-high arguments. Follow x,y,u through two distinct fresh B columns to two more distinct starts z,b. At b at least two unused columns have t >= 4, each forced to see exactly Q={x,u,z,b}, else x starts an alternating path. Reorder using these columns and one of the two intermediate columns to end at u. Every low touching u then has all high neighbors in Q. The three starts of Q are exposed. Thus unexposed starts propagate along low contacts.

Write e=e(S,K), s=|S|. The rectangle bound gives 5|K| <= sum_L min(6,d_K)+e. Charge each S-low edge 10,8,6,3 for t <=4, t=5, t=6, t>=7 respectively. Exposed rows pay at least 90 with d_K <=4. Other rows pay at least 52 by L784 with d_K <=1. Thus total charge >=42s+10e. Each low touching S pays at most 40 including 10 min(6,d_K) by confinement or d_K=0. On lows missing S the excess beyond 40 is at most 10|K| in total by pruning. Combining gives 42s <= 40s, impossible since s >=4. The row hypothesis need only hold within two B transitions in S from exposed starts. A fixed pair can fail when all free lists coincide in one singleton. Next target is this localized concentration.

## Sources

Local verification used Stage10, a compiled dependency slice of earlier LKS modules. For the cumulative project use Blocks63 in its place. This document records the incremental modules and audit, with the previous declarations required.

### Bridge64.lean

```lean
import Stage10
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

variable {u v w i j r : Fin n}
theorem bridge64 (xh : X ⊆ possible57 G H) (yl : Y ⊆ Hᶜ)
    (row : ∀ i ∈ X, 2 ≤ degIn G Y i) (col : ∀ j ∈ Y, 3 ≤ degIn G X j)
    (last : ∀ i ∈ X, 4 ≤ degIn G (Hᶜ \ thin57 G H 4) i) (out : y ∉ Y)
    (xl : x ∈ H \ possible57 G H) (ym : y ∈ Hᶜ) (um : u ∈ X)
    (xy : G.Adj x y) (yu : G.Adj y u) : False := by
  classical
  have sh : possible57 G H ⊆ H := filter_subset _ _
  have ux (i) (h : i ∈ X) : x ≠ i := fun e => (mem_sdiff.mp xl).2 (e.symm ▸ xh h)
  obtain ⟨v,vm,vo,uv⟩ := pick55 G u Y {y} (by rw [card_singleton]; exact lt_of_lt_of_le (by decide) (row _ um))
  obtain ⟨z,zm,zo,vz⟩ := pick55 G v X {u} (by rw [card_singleton];exact lt_of_lt_of_le (by decide) (col _ vm))
  obtain ⟨a,am,an,za⟩ := pick55 G z Y {v} (by rw [card_singleton]; exact row _ zm)
  have ao : a ∉ ({y,v} : Finset _) := fun h => an ((mem_insert.mp h).resolve_left (fun e => out (e ▸ am)))
  obtain ⟨b,bm,bo,ab⟩ := pick55 G a X {u,z} (by
    have := card_insert_le u ({z} : Finset _)
    have := card_singleton z
    have := col a am
    omega)
  obtain ⟨c,cm,co,bc⟩ := pick55 G b (Hᶜ \ thin57 G H 4) {y,v,a} (by
    have := card_insert_le y ({v,a} : Finset _)
    have := card_insert_le v ({a} : Finset _)
    have := card_singleton a
    have := last b bm
    omega)
  obtain ⟨w,wm,wo,cw⟩ := pick55 G c H {x,u,z,b} (by
    have := card_insert_le x ({u,z,b} : Finset _)
    have := card_insert_le u ({z,b} : Finset _)
    have := card_insert_le z ({b} : Finset _)
    have := card_singleton b
    have lt : ¬degIn G H c ≤ 4 := fun h => (mem_sdiff.mp cm).2 (mem_filter.mpr ⟨(mem_sdiff.mp cm).1,h⟩)
    omega)
  simp only [mem_insert,mem_singleton,not_or] at vo zo ao bo
  exact chain62 xl (sh (xh um)) (sh (xh zm)) (sh (xh bm)) wm
    ym (yl vm) (yl am) (mem_sdiff.mp cm).1 xy yu uv vz za ab bc cw
    (Ne.symm zo) (Ne.symm bo.1) (Ne.symm bo.2) (Ne.symm ao.2)
    (by simp [ux _ um,ux _ zm,ux _ bm]) (by simp [Ne.symm vo,Ne.symm ao.1]) co
    wo

def good64 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :=
  Hᶜ \ thin57 G H 4

theorem promote64 (ht : T.IsTree) (tree : Spine56 T p D)
    (dg : ∀ i ∈ H, k ≤ G.degree i) (bad : ¬Nonempty (T.Copy G))
    (pay : ∀ i ∈ possible57 G H, 9 ≤ degIn G Hᶜ i)
    (row : ∀ i ∈ possible57 G H, 6 ≤ degIn G (good64 G H) i) :
    ∀ i ∈ possible57 G H, 6 ≤ degIn G (rich63 G H 5) i := by
  classical
  let S := possible57 G H
  let Y := good64 G H \ wide63 G H
  have yl : Y ⊆ Hᶜ := fun _ m => (mem_sdiff.mp (mem_sdiff.mp m).1).1
  have pos (y) (m : y ∈ good64 G H) : 5 ≤ degIn G H y := by
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    exact Nat.lt_of_not_ge fun h => b (mem_filter.mpr ⟨a,h⟩)
  have col (y) (m : y ∈ Y) : 4 ≤ degIn G S y := by
    have := pos _ (mem_sdiff.mp m).1
    have h : ¬ 2 ≤ degIn G (H \ S) y := fun h =>
      (mem_sdiff.mp m).2 (mem_filter.mpr ⟨yl m,by omega,h⟩)
    have := split62 G H S y
    omega
  have two (v) (m : v ∈ S) : 2 ≤ degIn G Y v := by
    have b := (border63 ht tree dg bad m (pay v m)).2
    have inc : good64 G H ⊆ heavy63 G H := fun _ h =>
      mem_filter.mpr ⟨(mem_sdiff.mp h).1,.inl (le_trans (by decide) (pos _ h))⟩
    have := (row _ m).trans (degIn_mono G inc v)
    have := row v m
    have := split62 G (good64 G H) (wide63 G H) v
    unfold Y
    omega
  have sub (v) (m : v ∈ S) : G.neighborFinset v ∩ good64 G H ⊆ G.neighborFinset v ∩ Y := by
    intro y ym
    obtain ⟨adj,h⟩ := mem_inter.mp ym
    refine mem_inter.mpr ⟨adj,mem_sdiff.mpr ⟨h,?_⟩⟩
    intro wide
    obtain ⟨l,_,e⟩ := mem_filter.mp wide
    obtain ⟨x,xm⟩ := card_pos.mp (lt_of_lt_of_le (by decide) e)
    exact bridge64 (Subset.refl S) yl two (fun _ a => le_trans (by decide) (col _ a))
      (fun _ a => le_trans (by decide) (row _ a)) (fun a => (mem_sdiff.mp a).2 wide)
      (mem_inter.mp xm).2 l m ((G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1).symm
      ((G.mem_neighborFinset _ _).mp adj).symm
  have four (v) (m : v ∈ S) : 4 ≤ degIn G (rich63 G H 4) v :=
    le_trans (by decide) ((row _ m).trans ((card_le_card (sub v m)).trans
      (degIn_mono G (show Y ⊆ rich63 G H 4 from fun _ a => mem_filter.mpr ⟨yl a,col _ a⟩) v)))
  intro v m
  refine (row v m).trans (card_le_card ?_)
  intro y ym
  have yy := (mem_inter.mp (sub v m ym)).2
  exact mem_inter.mpr ⟨(mem_inter.mp ym).1,mem_filter.mpr ⟨yl yy,by
    rw [pure63 four (yl yy) (le_trans (by decide) (col _ yy))]
    exact pos y (mem_inter.mp ym).2⟩⟩

end LKS.Spider
```

### Rect64.lean

```lean
import Bridge64
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

variable {u v w i j r : Fin n}

theorem rectangle64 (hn : 1 ≤ n) (ht : T.IsTree)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (bad : ¬Nonempty (T.Copy G)) (xh : X ⊆ H) (yl : Y ⊆ Hᶜ) :
    (∑ i ∈ X, degIn G X i) + (∑ y ∈ Y, degIn G X y) ≤ 9*X.card+6*Y.card := by
  let R := U.filter fun i => 2 ≤ T.degree i
  let C := Uᶜ.filter fun i => 2 ≤ T.degree i
  let I := univ.filter fun i => 2 ≤ T.degree i
  have o := card_add_card_compl U
  rw [Fintype.card_fin] at o
  have size : I.card ≤ Uᶜ.card+3 :=
    (Seventeen.layer_iff_leaves ht (by omega) U).mpr (by omega)
  have all : n ≤ 2*(univ.filter fun v => k ≤ G.degree v).card := by rw [eq] at med; exact med
  obtain ⟨_,_,rc,_,sz⟩ := Far.shape hn ht all bad part (C:=C) rfl (R:=R) rfl (D:=I) rfl
  have z := Interval.rectangle hn ht eq med part (D:=I) rfl (R:=R) rfl (C:=C) rfl bad X (X ∪ Y)
  have dis : Disjoint X Y := disjoint_compl_right.mono xh yl
  have none : X ∩ Hᶜ = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_left xh)
  have e : (U \ I).card+R.card=U.card := by
    have q : U ∩ I=R := by ext; simp [R,I]
    rw [←q,card_sdiff_add_card_inter]
  rw [sum_degIn_comm,sum_union dis,card_union_of_disjoint dis,union_inter_distrib_right,
    none,empty_union,inter_eq_left.mpr yl,card_empty,mul_zero,zero_add,mul_add] at z
  have a := Nat.mul_le_mul_right X.card (show C.card-1+(R.card-1) ≤ 9 by omega)
  have b := Nat.mul_le_mul_right Y.card (show R.card-1+(U \ I).card ≤ 6 by omega)
  rw [add_mul] at a b
  omega

theorem relative64 (hn : 1 ≤ n) (ht : T.IsTree)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (bad : ¬Nonempty (T.Copy G)) (sh : S ⊆ H) :
    5*(H \ S).card ≤ (∑ y ∈ Hᶜ, capCost62 G (H \ S) y) + ∑ i ∈ S, degIn G (H \ S) i := by
  classical
  let X := H \ S
  let Y := Hᶜ.filter fun y => 6 ≤ degIn G X y
  have yl : Y ⊆ Hᶜ := filter_subset _ _
  have o := card_add_card_compl U
  rw [Fintype.card_fin] at o
  have a := rectangle64 hn ht eq med part seven bal many bad (show X ⊆ H from sdiff_subset) yl
  have d : 14*X.card ≤ (∑ i ∈ X, degIn G X i) + (∑ i ∈ X, degIn G S i) +
      ∑ i ∈ X, degIn G Hᶜ i := by
    rw [←sum_add_distrib,←sum_add_distrib,show 14*X.card=∑ _ ∈ X,14 by simp [mul_comm]]
    apply sum_le_sum
    intro i im
    have h : k ≤ G.degree i := (mem_filter.mp (eq ▸ (mem_sdiff.mp im).1 : i ∈ high G k)).2
    unfold X
    rw [degIn_sdiff_add G sh,Nine.splitDegree]
    omega
  have cost : (∑ y ∈ Hᶜ, degIn G X y)+6*Y.card =
      (∑ y ∈ Hᶜ, capCost62 G X y) + ∑ y ∈ Y, degIn G X y := by
    rw [←sum_sdiff yl,←sum_sdiff yl (f:=capCost62 G X)]
    have low : (∑ y ∈ Hᶜ \ Y, capCost62 G X y) = ∑ y ∈ Hᶜ \ Y, degIn G X y := by
      apply sum_congr rfl
      intro i im
      obtain ⟨l,h⟩ := mem_sdiff.mp im
      have : ¬6 ≤ degIn G X i := fun e => h (mem_filter.mpr ⟨l,e⟩)
      unfold capCost62
      omega
    have hi : (∑ y ∈ Y, capCost62 G X y) = 6*Y.card := by
      rw [show 6*Y.card = ∑ _ ∈ Y, 6 by simp [mul_comm]]
      exact sum_congr rfl fun i im => min_eq_left (mem_filter.mp im).2
    rw [low,hi]
    omega
  rw [sum_degIn_comm G X S,sum_degIn_comm G X Hᶜ] at d
  change 5*X.card ≤ (∑ y ∈ Hᶜ, capCost62 G X y) + ∑ i ∈ S, degIn G X i
  omega

end LKS.Spider
```

### Weight64.lean

```lean
import Rect64
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

variable {u v w i j r : Fin n}

noncomputable def spent64 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :=
  Hᶜ.filter fun y => 1 ≤ degIn G (possible57 G H) y

theorem mass64 (row : ∀ i ∈ possible57 G H, 4 ≤ degIn G (rich63 G H 4) i) :
    (∑ y ∈ Hᶜ, capCost62 G (H \ possible57 G H) y) + 4*(spent64 G H).card ≤
      4*Hᶜ.card+(H \ possible57 G H).card := by
  classical
  let R := H \ possible57 G H
  let Y := (Hᶜ \ spent64 G H).filter fun y => 5 ≤ degIn G H y
  have dis (y) (m : y ∈ Hᶜ \ spent64 G H) : degIn G (possible57 G H) y = 0 := by
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    exact Nat.eq_zero_of_not_pos fun h => b (mem_filter.mpr ⟨a,h⟩)
  have sy : Y ⊆ safe61 G H := by
    intro i im
    obtain ⟨l,a⟩ := mem_filter.mp im
    have := dis _ l
    have := split62 G H (possible57 G H) i
    exact mem_filter.mpr ⟨(mem_sdiff.mp l).1,a,by omega⟩
  have sup : ∀ i ∈ Y, zone62 G H i ⊆ R := by
    intro i im v vm
    obtain ⟨b,h⟩ := mem_inter.mp vm
    exact mem_sdiff.mpr ⟨h,fun vs => (Nat.ne_of_gt (card_pos.mpr
      ⟨v,mem_inter.mpr ⟨b,vs⟩⟩)) (dis _ (mem_filter.mp im).1)⟩
  have ok : Safe62 G H Y := ⟨fun _ m =>
    ⟨(mem_filter.mp (sy m)).1,le_trans (by decide) (mem_filter.mp (sy m)).2.1⟩,
    fun _ m _ _ _ => .inl (sy m)⟩
  have a := prune62 ok (show R ⊆ H from sdiff_subset) sup (empty_subset _) (by simp) (by simp)
  have b : (∑ y ∈ Hᶜ, capCost62 G R y) + 4*(spent64 G H).card ≤
      4*Hᶜ.card + ∑ y ∈ Y, mass62 G H y := by
    rw [show (spent64 G H).card = ∑ y ∈ Hᶜ, if 1 ≤ degIn G (possible57 G H) y then 1 else 0 by
          simp [spent64],show 4*Hᶜ.card = ∑ _ ∈ Hᶜ, 4 by simp [mul_comm]]
    have yy : Y = Hᶜ.filter fun i => i ∉ spent64 G H ∧ 5 ≤ degIn G H i := by
      ext; simp [Y,and_assoc]
    rw [yy,sum_filter,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro i im
    by_cases p : 1 ≤ degIn G (possible57 G H) i
    · have z := degIn_sdiff_add G (show possible57 G H ⊆ H from filter_subset _ _) i
      have := pure63 row im p
      simp only [if_pos p,capCost62,R]
      omega
    have t : i ∉ spent64 G H := fun m => p (mem_filter.mp m).2
    have := degIn_mono G (show R ⊆ H from sdiff_subset) i
    simp only [if_neg p,t,not_false_eq_true,true_and,capCost62,mass62]
    split <;> omega
  unfold R at *
  omega

theorem exits64 (ht : T.IsTree) (tree : Spine56 T p D)
    (dg : ∀ i ∈ H, k ≤ G.degree i) (bad : ¬Nonempty (T.Copy G))
    (xh : X ⊆ H) (yl : Y ⊆ Hᶜ)
    (row : ∀ i ∈ X, 6 ≤ degIn G Y i) (col : ∀ j ∈ Y, 5 ≤ degIn G X j)
    (xm : x ∈ X) : degIn G (exits56 G H \ X) x ≤ 1 := by
  classical
  by_contra! h
  obtain ⟨i,im,_,xi⟩ := pick55 G x (exits56 G H \ X) ∅ (by rw [card_empty];omega)
  obtain ⟨j,jm,jo,xj⟩ := pick55 G x (exits56 G H \ X) {i} (by rw [card_singleton];omega)
  let Z := Y \ {i,j}
  have row' (u) (m : u ∈ X) : 4 ≤ degIn G Z u := by
    have := split62 G Y {i,j} u
    have := row u m
    have le : degIn G {i,j} u ≤ 2 := le_trans (card_le_card inter_subset_right)
      ((card_insert_le i {j}).trans (by simp))
    unfold Z
    omega
  apply bad
  apply cut271_56 ht tree dg xh (show Z ⊆ Hᶜ from fun _ h => yl (mem_sdiff.mp h).1)
    row' (fun _ h => col _ (mem_sdiff.mp h).1) xm
  right; right
  have sub : ({i,j} : Finset _) ⊆ G.neighborFinset x ∩ (exits56 G H \ (X ∪ Z)) := by
    intro a m
    have t : G.Adj x a ∧ a ∈ exits56 G H \ X := by
      rcases mem_insert.mp m with rfl|h
      · exact ⟨xi,im⟩
      rw [mem_singleton.mp h]
      exact ⟨xj,jm⟩
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr t.1,mem_sdiff.mpr ⟨(mem_sdiff.mp t.2).1,
      fun e => (mem_sdiff.mp ((mem_union.mp e).resolve_left (mem_sdiff.mp t.2).2)).2 m⟩⟩
  exact le_trans (by rw [card_pair (Ne.symm (show j ≠ i from fun e => jo (mem_singleton.mpr e)))]) (card_le_card sub)

end LKS.Spider
```

### Close64.lean

```lean
import Weight64
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

variable {u v w i j r : Fin n}

theorem spend64 (ht : T.IsTree) (tree : Spine56 T p D)
    (dg : ∀ i ∈ H, k ≤ G.degree i) (bad : ¬Nonempty (T.Copy G))
    (pay : ∀ i ∈ possible57 G H, 9 ≤ degIn G Hᶜ i)
    (row : ∀ i ∈ possible57 G H, 6 ≤ degIn G (rich63 G H 5) i) :
    8*(possible57 G H).card ≤ 6*(spent64 G H).card ∧
    (∑ i ∈ possible57 G H, degIn G (H \ possible57 G H) i) ≤ (possible57 G H).card := by
  classical
  let S := possible57 G H
  have sh : S ⊆ H := filter_subset _ _
  have e (v) (m : v ∈ S) : degIn G (exits56 G H \ S) v ≤ 1 :=
    exits64 ht tree dg bad sh (show rich63 G H 5 ⊆ Hᶜ from filter_subset _ _) row
      (fun _ h => (mem_filter.mp h).2) m
  have lo (v) (m : v ∈ S) : 8 ≤ degIn G (thin57 G H 6) v := by
    have i : Hᶜ \ thin57 G H 6 ⊆ exits56 G H \ S := by
      intro y ym
      obtain ⟨l,o⟩ := mem_sdiff.mp ym
      exact mem_sdiff.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨l,
        Nat.lt_of_not_ge fun h => o (mem_filter.mpr ⟨l,h⟩)⟩),fun h => mem_compl.mp l (sh h)⟩
    have := (degIn_mono G i v).trans (e v m)
    have := pay v m
    have := split62 G Hᶜ (thin57 G H 6) v
    omega
  have b : 8*S.card ≤ ∑ y ∈ thin57 G H 6, degIn G S y := by
    rw [sum_degIn_comm,show 8*S.card = ∑ _ ∈ S,8 by simp [mul_comm]]
    exact sum_le_sum lo
  have high : (∑ y ∈ thin57 G H 6, degIn G S y) ≤ ∑ y ∈ Hᶜ,
      (if 1 ≤ degIn G S y then 6 else 0) := by
    unfold thin57
    rw [sum_filter]
    apply sum_le_sum
    intro i _
    have := degIn_mono G sh i
    split_ifs <;> omega
  rw [←sum_filter,sum_const,smul_eq_mul,mul_comm] at high
  refine ⟨b.trans high,?_⟩
  rw [←one_mul (possible57 G H).card]
  apply DoubleCut.cap
  intro i m
  apply le_trans _ (e i m)
  apply degIn_mono
  exact sdiff_subset_sdiff (subset_union_left) (Subset.refl _)

theorem p298_64 (hn : 1 ≤ n) (ht : T.IsTree) (tree : Spine56 T p D)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (win : ∀ i ∈ possible57 G H, 6 ≤ degIn G (good64 G H) i) :
    Nonempty (T.Copy G) := by
  classical
  by_contra bad
  have o := card_add_card_compl U
  rw [Fintype.card_fin] at o
  have dg (i) (h : i ∈ H) : k ≤ G.degree i := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
  have pay (x) (xm : x ∈ possible57 G H) : 9 ≤ degIn G Hᶜ x := by
    have r : ¬ 6 ≤ degIn G H x := fun h => bad (richRoot57 ht tree dg xm h)
    have := dg x (mem_filter.mp xm).1
    have := Nine.splitDegree G H x
    omega
  have row := promote64 ht tree dg bad pay win
  have sh : possible57 G H ⊆ H := filter_subset _ _
  have low := relative64 hn ht eq med part seven bal many bad sh
  have up := mass64 (G:=G) (H:=H) (fun v m => le_trans (by decide : 4 ≤ 6)
    ((row v m).trans (degIn_mono G (by
      intro i im
      obtain ⟨h,r⟩ := mem_filter.mp im
      exact mem_filter.mpr ⟨h,by omega⟩) v)))
  obtain ⟨a,b⟩ := spend64 ht tree dg bad pay row
  have := (obstruction63 hn ht tree eq med part seven bal many bad).1
  have h := card_sdiff_add_card_eq_card sh
  have q := card_add_card_compl H
  rw [Fintype.card_fin] at q
  omega

end LKS.Spider
```

### Ends64.lean

```lean
import Close64
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

variable {u v w i j r : Fin n}

variable {g : Fin (8+1) → Fin n}
set_option maxHeartbeats 1600000 in
omit [DecidableRel G.Adj] in
theorem end64 (hg : IsPathSeq (Edge57 G H) g) (h0 : g 0 ∈ H) (h8 : g 8 ∈ H)
    (lim : (univ.image g ∩ H).card ≤ 5)
    (xr : x ∈ H \ possible57 G H) (e : G.Adj x (g 1) ∨ G.Adj x (g 7)) :
    x ∈ inside63 g := by
  classical
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := parity62 hg h0 h8 lim
  have e0 : G.Adj (g 0) (g 1) := (hg.2 0 (by decide)).1
  have e1 : G.Adj (g 1) (g 2) := (hg.2 1 (by decide)).1
  have e2 : G.Adj (g 2) (g 3) := (hg.2 2 (by decide)).1
  have e3 : G.Adj (g 3) (g 4) := (hg.2 3 (by decide)).1
  have e4 : G.Adj (g 4) (g 5) := (hg.2 4 (by decide)).1
  have e5 : G.Adj (g 5) (g 6) := (hg.2 5 (by decide)).1
  have e6 : G.Adj (g 6) (g 7) := (hg.2 6 (by decide)).1
  have e7 : G.Adj (g 7) (g 8) := (hg.2 7 (by decide)).1
  have ne (i j : Fin 9) (h : i ≠ j) : g i ≠ g j := hg.1.ne h
  by_contra out
  simp only [inside63,mem_insert,mem_singleton,not_or] at out
  rcases e with e|e
  · refine chain62 xr h2 h4 h6 h8 h1 h3 h5 h7
      e e1 e2 e3 e4 e5 e6 e7
      (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
      (by simp [out.1,out.2.1,out.2.2])
      (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨ne _ _ (by decide),ne _ _ (by decide)⟩)
      (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide)⟩) ?_
    have os : (g 8) ∈ possible57 G H := by
      by_contra bad
      exact chain62 (mem_sdiff.mpr ⟨h8,bad⟩) h6 h4 h2 h0 h7 h5 h3 h1
        e7.symm e6.symm e5.symm e4.symm e3.symm e2.symm e1.symm e0.symm
        (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
        (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide)⟩)
        (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨ne _ _ (by decide),ne _ _ (by decide)⟩)
        (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide)⟩)
        (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide)⟩)
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨fun h => (mem_sdiff.mp xr).2 (h ▸ os),ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide)⟩
  · refine chain62 xr h6 h4 h2 h0 h7 h5 h3 h1
      e e6.symm e5.symm e4.symm e3.symm e2.symm e1.symm e0.symm
      (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
      (by simp [out.1,out.2.1,out.2.2])
      (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨ne _ _ (by decide),ne _ _ (by decide)⟩)
      (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide)⟩) ?_
    have os : (g 0) ∈ possible57 G H := by
      exact mem_filter.mpr ⟨h0,g,hg,rfl,h6,h8,lim⟩
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨fun h => (mem_sdiff.mp xr).2 (h ▸ os),ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide)⟩

theorem width64 (hg : IsPathSeq (Edge57 G H) g) (h0 : g 0 ∈ H) (h8 : g 8 ∈ H)
    (lim : (univ.image g ∩ H).card ≤ 5) (big : 2 ≤ (inside63 g ∩ possible57 G H).card) :
    degIn G (wide63 G H) (g 0) ≤ 2 := by
  classical
  have small : (inside63 g \ possible57 G H).card ≤ 1 := by
    have := card_sdiff_add_card_inter (inside63 g) (possible57 G H)
    have mid : (inside63 g).card ≤ 3 := by
      unfold inside63
      have := card_insert_le (g 2) ({g 4,g 6} : Finset _)
      have := card_insert_le (g 4) ({g 6} : Finset _)
      have := card_singleton (g 6)
      omega
    omega
  have sub : G.neighborFinset (g 0) ∩ wide63 G H ⊆ {g 3,g 5} := by
    intro y ym
    obtain ⟨a,b⟩ := mem_inter.mp ym
    obtain ⟨l,_,two⟩ := mem_filter.mp b
    by_contra no
    by_cases m : y ∈ used63 g
    · have inc : G.neighborFinset y ∩ (H \ possible57 G H) ⊆ inside63 g \ possible57 G H := by
        intro x xm
        obtain ⟨t,r⟩ := mem_inter.mp xm
        have edge := ((G.mem_neighborFinset _ _).mp t).symm
        refine mem_sdiff.mpr ⟨end64 hg h0 h8 lim r ?_,(mem_sdiff.mp r).2⟩
        simp only [used63,mem_insert,mem_singleton] at m no
        rcases m with rfl|m|m|rfl
        · exact .inl edge
        · exact (no (.inl m)).elim
        · exact (no (.inr m)).elim
        · exact .inr edge
      exact (by decide : ¬ 2 ≤ 1) (two.trans ((card_le_card inc).trans small))
    have inc : G.neighborFinset y ∩ (H \ possible57 G H) ⊆ fan63 G H g \ possible57 G H := by
      intro x xm
      obtain ⟨t,r⟩ := mem_inter.mp xm
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨mem_inter.mpr ⟨a,l⟩,m⟩,
        mem_inter.mpr ⟨t,(mem_sdiff.mp r).1⟩⟩,(mem_sdiff.mp r).2⟩
    exact (by decide : ¬ 2 ≤ 1) (two.trans ((card_le_card inc).trans (one63 hg h0 h8 lim big)))
  exact (card_le_card sub).trans ((card_insert_le ..).trans (by simp))

end LKS.Spider
```

### Pivot64.lean

```lean
import Ends64
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

variable {u v w i j r : Fin n}

variable {g : Fin (8+1) → Fin n}

theorem highArm64 (hg : IsPathSeq (Edge57 G H) g) (h0 : g 0 ∈ H) (h8 : g 8 ∈ H)
    (lim : (univ.image g ∩ H).card ≤ 5) (small : (inside63 g ∩ possible57 G H).card ≤ 1)
    (hi : 5 ≤ degIn G H (g 0)) (low : 5 ≤ degIn G (Hᶜ \ thin57 G H 3) (g 0)) :
    Run G H (g 0) (univ.image g)ᶜ [2,2] := by
  classical
  have size : (used63 g).card ≤ 4 := by
    unfold used63
    have := card_insert_le (g 1) ({g 3,g 5,g 7} : Finset _)
    have := card_insert_le (g 3) ({g 5,g 7} : Finset _)
    have := card_insert_le (g 5) ({g 7} : Finset _)
    have := card_singleton (g 7)
    omega
  obtain ⟨y,ym,yo,ye⟩ := pick55 G (g 0) (Hᶜ \ thin57 G H 3) (used63 g) (by omega)
  obtain ⟨yl,yt⟩ := mem_sdiff.mp ym
  have t : 4 ≤ degIn G H y := Nat.lt_of_not_ge fun h => yt (mem_filter.mpr ⟨yl,h⟩)
  have m := mem_sdiff.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ye,yl⟩,yo⟩
  have s6 := limit63 hg h0 h8 lim small m (.inl t)
  obtain ⟨i,ih,io,ei⟩ := pick55 G (g 0) H ((univ.image g ∩ H).erase (g 0)) (by
    have := card_erase_lt_of_mem (mem_inter.mpr ⟨mem_image_of_mem g (mem_univ 0),h0⟩)
    omega)
  have out : i ∉ univ.image g := fun a => io (mem_erase.mpr ⟨ei.ne.symm,mem_inter.mpr ⟨a,ih⟩⟩)
  obtain ⟨v,vh,vo,yv⟩ := pick55 G y H {i,g 0,g 2} (by
    have := card_insert_le i ({g 0,g 2} : Finset _)
    have := card_insert_le (g 0) ({g 2} : Finset _)
    have := card_singleton (g 2)
    omega)
  exact cash57 ⟨ei,out,ih,out,.inl rfl⟩ (divide63 hg h0 h8 lim small s6 m vh yv
    (fun h => vo (mem_insert_of_mem h))) (fun a => mem_compl.mp yl (a ▸ ih))
      (fun h => vo (mem_insert.mpr (.inl h.symm)))

theorem pivot64 (ht : T.IsTree) (tree : Spine56 T p D)
    (dg : ∀ i ∈ H, k ≤ G.degree i) (bad : ¬Nonempty (T.Copy G))
    (xm : x ∈ possible57 G H) (low : 9 ≤ degIn G Hᶜ x)
    (pr : 6 ≤ degIn G (heavy63 G H) x ∨
      (5 ≤ degIn G H x ∧ 5 ≤ degIn G (Hᶜ \ thin57 G H 3) x)) :
    degIn G (wide63 G H) x ≤ 2 := by
  classical
  obtain ⟨h0,g,hg,rfl,h6,h8,lim⟩ := mem_filter.mp xm
  apply width64 hg h0 h8 lim
  rcases pr with h|⟨hi,l⟩
  · exact (locked63 ht tree dg bad hg h0 h8 lim low (.inr h)).1
  by_contra! sm
  exact bad (attach56 ht dg tree ⟨hg.1,fun i h => (hg.2 i h).1⟩ h6 h8
    (highArm64 hg h0 h8 lim (by omega) hi l))

end LKS.Spider
```

### Single64.lean

```lean
import Pivot64
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

variable {u v w i j r : Fin n}

theorem single64 (ht : T.IsTree) (tree : Spine56 T p D)
    (dg : ∀ i ∈ H, k ≤ G.degree i) (ord : 14 ≤ k) (bad : ¬Nonempty (T.Copy G))
    (xh : X ⊆ H) (yl : Y ⊆ Hᶜ)
    (row : ∀ i ∈ X, 5 ≤ degIn G Y i) (col : ∀ j ∈ Y, 5 ≤ degIn G X j)
    (xm : x ∈ X) (pay : 9 ≤ degIn G Hᶜ x) :
    5+4*degIn G (H \ X) x ≤ degIn G (thin57 G H 6) x := by
  classical
  have t := scarce56 ht tree dg ord bad xh yl (fun _ m => le_trans (by decide) (row _ m)) col xm
  have sub : H \ X ⊆ exits56 G H \ (X ∪ Y) := by
    intro i im
    obtain ⟨a,b⟩ := mem_sdiff.mp im
    exact mem_sdiff.mpr ⟨mem_union_left _ a,fun h => mem_compl.mp (yl ((mem_union.mp h).resolve_left b)) a⟩
  have cap := (degIn_mono G sub x).trans t.2.1
  by_cases e : degIn G (H \ X) x = 0
  · rw [e]; exact t.2.2
  obtain ⟨a,am⟩ := card_pos.mp (Nat.pos_of_ne_zero e)
  have low : G.neighborFinset x ∩ Hᶜ ⊆ G.neighborFinset x ∩ thin57 G H 6 := by
    intro i im
    obtain ⟨l,o⟩ := mem_inter.mp im
    refine mem_inter.mpr ⟨l,mem_filter.mpr ⟨o,?_⟩⟩
    by_contra! hi
    let Z := Y \ {i}
    have row' (v) (m : v ∈ X) : 4 ≤ degIn G Z v := by
      have := split62 G Y {i} v
      have := row v m
      have le : degIn G {i} v ≤ 1 := le_trans (card_le_card inter_subset_right) (by simp)
      unfold Z
      omega
    apply bad
    apply cut271_56 ht tree dg xh (show Z ⊆ Hᶜ from fun _ h => yl (mem_sdiff.mp h).1)
      row' (fun _ h => col _ (mem_sdiff.mp h).1) xm
    right; right
    have aa := (mem_inter.mp am).2
    have ne : a ≠ i := fun h => mem_compl.mp o (h ▸ (mem_sdiff.mp aa).1)
    have pair : ({a,i} : Finset _) ⊆ G.neighborFinset x ∩ (exits56 G H \ (X ∪ Z)) := by
      refine insert_subset_iff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp am).1,?_⟩,
        singleton_subset_iff.mpr (mem_inter.mpr ⟨l,?_⟩)⟩
      · exact sdiff_subset_sdiff (Subset.refl _) (union_subset_union (Subset.refl _) sdiff_subset) (sub aa)
      · exact mem_sdiff.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨o,hi⟩),fun u =>
          (mem_sdiff.mp ((mem_union.mp u).resolve_left (fun h => mem_compl.mp o (xh h)))).2
            (mem_singleton_self i)⟩
    exact le_trans (by rw [card_pair ne]) (card_le_card pair)
  exact le_trans (by omega) (pay.trans (card_le_card low))

theorem demand64 (ht : T.IsTree) (tree : Spine56 T p D)
    (eq : H=high G k) (ord : k=14) (bad : ¬Nonempty (T.Copy G))
    (row : ∀ i ∈ possible57 G H, 5 ≤ degIn G (rich63 G H 5) i) :
    14*(possible57 G H).card + 4*(∑ i ∈ possible57 G H, degIn G (H \ possible57 G H) i)
      ≤ 13*(spent64 G H).card := by
  classical
  let S := possible57 G H
  have sh : S ⊆ H := filter_subset _ _
  have dg (i) (h : i ∈ H) : k ≤ G.degree i := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
  have fee (i) (im : i ∈ S) :
      14 + 4*degIn G (H \ S) i ≤ degIn G Hᶜ i + degIn G (thin57 G H 6) i := by
    have pay : 9 ≤ degIn G Hᶜ i := by
      have r : ¬ 6 ≤ degIn G H i := fun h => bad (richRoot57 ht tree dg im h)
      have := dg i (sh im)
      have := Nine.splitDegree G H i
      omega
    have := single64 ht tree dg (by omega) bad sh (show rich63 G H 5 ⊆ Hᶜ from filter_subset _ _)
      row (fun _ h => (mem_filter.mp h).2) im pay
    omega
  have sum := sum_le_sum fee
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm S.card,←mul_sum,
    sum_add_distrib,sum_degIn_comm G S Hᶜ,sum_degIn_comm G S (thin57 G H 6)] at sum
  apply sum.trans
  unfold thin57 spent64
  rw [sum_filter,←sum_add_distrib,show 13*(Hᶜ.filter fun y => 1 ≤ degIn G (possible57 G H) y).card =
    ∑ _ ∈ Hᶜ.filter (fun y => 1 ≤ degIn G (possible57 G H) y),13 by simp [mul_comm],sum_filter]
  apply sum_le_sum
  intro i im
  have hi : ¬14 ≤ G.degree i := fun h => mem_compl.mp im (by rw [eq,ord];exact mem_filter.mpr ⟨mem_univ _,h⟩)
  have := degIn_mono G sh i
  have := degIn_le_degree G H i
  unfold S at *
  split_ifs <;> omega

end LKS.Spider
```

### Win64.lean

```lean
import Single64
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

variable {u v w i j r : Fin n}

theorem lift64 (row : ∀ i ∈ possible57 G H, 5 ≤ degIn G (good64 G H) i)
    (few : ∀ i ∈ possible57 G H, degIn G (wide63 G H) i + 2 ≤ degIn G (good64 G H) i) :
    ∀ i ∈ possible57 G H, 5 ≤ degIn G (rich63 G H 5) i := by
  classical
  let S := possible57 G H
  let Y := good64 G H \ wide63 G H
  have yl : Y ⊆ Hᶜ := fun _ m => (mem_sdiff.mp (mem_sdiff.mp m).1).1
  have pos (y) (m : y ∈ good64 G H) : 5 ≤ degIn G H y := by
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    exact Nat.lt_of_not_ge fun h => b (mem_filter.mpr ⟨a,h⟩)
  have col (y) (m : y ∈ Y) : 4 ≤ degIn G S y := by
    have := pos _ (mem_sdiff.mp m).1
    have h : ¬ 2 ≤ degIn G (H \ S) y := fun h =>
      (mem_sdiff.mp m).2 (mem_filter.mpr ⟨yl m,by omega,h⟩)
    have := split62 G H S y
    omega
  have two (v) (m : v ∈ S) : 2 ≤ degIn G Y v := by
    have := few v m
    have := split62 G (good64 G H) (wide63 G H) v
    unfold Y
    omega
  have sub (v) (m : v ∈ S) : G.neighborFinset v ∩ good64 G H ⊆ G.neighborFinset v ∩ Y := by
    intro y ym
    obtain ⟨adj,h⟩ := mem_inter.mp ym
    refine mem_inter.mpr ⟨adj,mem_sdiff.mpr ⟨h,?_⟩⟩
    intro wide
    obtain ⟨l,_,e⟩ := mem_filter.mp wide
    obtain ⟨x,xm⟩ := card_pos.mp (lt_of_lt_of_le (by decide) e)
    exact bridge64 (Subset.refl S) yl two (fun _ a => le_trans (by decide) (col _ a))
      (fun _ a => le_trans (by decide) (row _ a)) (fun a => (mem_sdiff.mp a).2 wide)
      (mem_inter.mp xm).2 l m ((G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1).symm
      ((G.mem_neighborFinset _ _).mp adj).symm
  have four (v) (m : v ∈ S) : 4 ≤ degIn G (rich63 G H 4) v :=
    le_trans (by decide) ((row _ m).trans ((card_le_card (sub v m)).trans
      (degIn_mono G (show Y ⊆ rich63 G H 4 from fun _ a => mem_filter.mpr ⟨yl a,col _ a⟩) v)))
  intro v m
  refine (row v m).trans (card_le_card ?_)
  intro y ym
  have yy := (mem_inter.mp (sub v m ym)).2
  exact mem_inter.mpr ⟨(mem_inter.mp ym).1,mem_filter.mpr ⟨yl yy,by
    rw [pure63 four (yl yy) (le_trans (by decide) (col _ yy))]
    exact pos y (mem_inter.mp ym).2⟩⟩

theorem exclusion64 (hn : 1 ≤ n) (ht : T.IsTree) (tree : Spine56 T p D)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (row : ∀ i ∈ possible57 G H, 5 ≤ degIn G (rich63 G H 5) i) :
    Nonempty (T.Copy G) := by
  classical
  by_contra bad
  have o := card_add_card_compl U
  rw [Fintype.card_fin] at o
  have sh : possible57 G H ⊆ H := filter_subset _ _
  have low := relative64 hn ht eq med part seven bal many bad sh
  have up := mass64 (G:=G) (H:=H) (fun v m => le_trans (by decide : 4 ≤ 5)
    ((row v m).trans (degIn_mono G (by
      intro i im
      obtain ⟨h,r⟩ := mem_filter.mp im
      exact mem_filter.mpr ⟨h,by omega⟩) v)))
  have need := demand64 ht tree eq (by omega) bad row
  have := (obstruction63 hn ht tree eq med part seven bal many bad).1
  have h := card_sdiff_add_card_eq_card sh
  have q := card_add_card_compl H
  rw [Fintype.card_fin] at q
  omega

theorem p271_64 (hn : 1 ≤ n) (ht : T.IsTree) (tree : Spine56 T p D)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (win : ∀ i ∈ possible57 G H,
      degIn G (thin57 G H 4) i ≤ 4 ∨ 6 ≤ degIn G (good64 G H) i ∨
      (5 ≤ degIn G (good64 G H) i ∧ degIn G (wide63 G H) i ≤ 3)) :
    Nonempty (T.Copy G) := by
  classical
  by_contra bad
  have o := card_add_card_compl U
  rw [Fintype.card_fin] at o
  have dg (i) (h : i ∈ H) : k ≤ G.degree i := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
  have pay (x) (xm : x ∈ possible57 G H) : 9 ≤ degIn G Hᶜ x := by
    have r : ¬ 6 ≤ degIn G H x := fun h => bad (richRoot57 ht tree dg xm h)
    have := dg x (mem_filter.mp xm).1
    have := Nine.splitDegree G H x
    omega
  have key (x) (m : x ∈ possible57 G H) :
      5 ≤ degIn G (good64 G H) x ∧ degIn G (wide63 G H) x ≤ 3 := by
    have p := pay x m
    have l := dg x (mem_filter.mp m).1
    have := Nine.splitDegree G H x
    have cut := degIn_sdiff_add G (show thin57 G H 4 ⊆ Hᶜ from filter_subset _ _) x
    have full : degIn G (good64 G H) x + degIn G (thin57 G H 4) x = degIn G Hᶜ x := cut
    have good : good64 G H ⊆ heavy63 G H := by
      intro i im
      obtain ⟨a,b⟩ := mem_sdiff.mp im
      have : ¬ degIn G H i ≤ 4 := fun e => b (mem_filter.mpr ⟨a,e⟩)
      exact mem_filter.mpr ⟨a,.inl (by omega)⟩
    have sub : good64 G H ⊆ Hᶜ \ thin57 G H 3 := by
      apply sdiff_subset_sdiff (Subset.refl _)
      intro i im
      obtain ⟨a,b⟩ := mem_filter.mp im
      exact mem_filter.mpr ⟨a,by omega⟩
    have := degIn_mono G good x
    have := degIn_mono G sub x
    rcases win x m with a|a|a
    · exact ⟨by omega,le_trans (pivot64 ht tree dg bad m p (by omega)) (by decide)⟩
    · exact ⟨by omega,le_trans (pivot64 ht tree dg bad m p (by omega)) (by decide)⟩
    exact a
  apply bad
  apply exclusion64 hn ht tree eq med part seven bal many
  exact lift64 (fun _ m => (key _ m).1) (fun _ m => by have := key _ m;omega)

end LKS.Spider
```

### Bonus64.lean

```lean
import Win64
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

variable {u v w i j r : Fin n}

noncomputable def empty64 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :=
  (rare63 G H).filter fun y => degIn G (H \ starts59 G H) y = 0

theorem combined64 (dg : ∀ i ∈ H, 14 ≤ G.degree i)
    (sub : X ⊆ starts59 G H) (sep : Apart60 G H X) :
    7*H.card+11*X.card+3*(rare63 G H).card+(empty64 G H).card ≤
       4*Hᶜ.card+11*(starts59 G H).card+∑ i ∈ X, degIn G (rare63 G H) i := by
  classical
  let Z := rare63 G H
  have h := gain60 dg sub sep Z
  have eq : rows60 G H X = (H \ starts59 G H) ∪ X := by
    have sh : starts59 G H ⊆ H := filter_subset _ _
    ext i
    have u := @sub i
    have v := @sh i
    simp only [rows60,mem_sdiff,mem_union]
    tauto
  rw [eq,sum_degIn_comm,sum_union (disjoint_sdiff_self_left.mono_right sub),
    ←sum_degIn_comm G Z (H \ starts59 G H)] at h
  have t : (∑ i ∈ Z, degIn G (H \ starts59 G H) i) + (empty64 G H).card ≤ Z.card := by
    have e : (empty64 G H).card = ∑ i ∈ Z, if degIn G (H \ starts59 G H) i = 0 then 1 else 0 := by
      simp [empty64,Z]
    rw [e,←sum_add_distrib]
    apply le_trans _ (show (∑ _ ∈ Z,1) ≤ Z.card by simp)
    apply sum_le_sum
    intro i m
    have q : degIn G (H \ starts59 G H) i ≤ 1 := (mem_filter.mp m).2
    split <;> omega
  unfold Z at *
  omega

theorem rate64 (dg : ∀ i ∈ H, 14 ≤ G.degree i) (xm : x ∈ starts59 G H) :
    7*H.card+11+2*(rare63 G H).card+(empty64 G H).card ≤ 4*Hᶜ.card+11*(starts59 G H).card := by
  have sep : Apart60 G H {x} := by
    apply apart61.mpr
    intro i im j jm f
    exact (ends61 f).2.2 ((mem_singleton.mp im).trans (mem_singleton.mp jm).symm)
  have t := combined64 dg (singleton_subset_iff.mpr xm) sep
  rw [card_singleton,sum_singleton] at t
  have le : degIn G (rare63 G H) x ≤ (rare63 G H).card := card_le_card inter_subset_right
  omega


theorem family64 {F : Finset (Finset (Fin n))}
    (paths : ∀ B ∈ F, ∃ z, Trail61 G H x z B ∧ (B ∩ (H \ starts59 G H)).card ≤ 1)
    (xm : x ∈ starts59 G H) :
    (F.biUnion fun B => G.neighborFinset x \ B) ⊆ rare63 G H := by
  intro y ym
  obtain ⟨B,b,u⟩ := mem_biUnion.mp ym
  obtain ⟨z,p,c⟩ := paths B b
  obtain ⟨e,o⟩ := mem_sdiff.mp u
  exact mem_filter.mpr ⟨mem_univ _,(card_le_card (local61 p xm
    ((G.mem_neighborFinset _ _).mp e).symm o)).trans c⟩

theorem overlaps64 {C : Finset (Fin n)}
    (p : Trail61 G H x z B) (q : Trail61 G H x a C) (xm : x ∈ starts59 G H)
    (b1 : (B ∩ (H \ starts59 G H)).card ≤ 1)
    (c1 : (C ∩ (H \ starts59 G H)).card ≤ 1)
    (apart : Disjoint (B ∩ C) (H \ starts59 G H)) :
    G.degree x ≤ (rare63 G H).card+(B ∩ C).card ∧
    G.degree x + (B ∩ C).card ≤ (empty64 G H).card+12 := by
  classical
  have incl : G.neighborFinset x \ (B ∩ C) ⊆ rare63 G H := by
    have d := family64 (F:={B,C}) (G:=G) (H:=H) (x:=x) (by
      intro i im
      rcases mem_insert.mp im with rfl|h
      · exact ⟨z,p,b1⟩
      rw [mem_singleton.mp h]; exact ⟨a,q,c1⟩) xm
    apply Subset.trans _ d
    intro i im
    obtain ⟨e,o⟩ := mem_sdiff.mp im
    by_cases j : i ∈ B
    · exact mem_biUnion.mpr ⟨C,by simp,mem_sdiff.mpr ⟨e,fun k => o (mem_inter.mpr ⟨j,k⟩)⟩⟩
    exact mem_biUnion.mpr ⟨B,by simp,mem_sdiff.mpr ⟨e,j⟩⟩
  have free : G.neighborFinset x \ (B ∪ C) ⊆ empty64 G H := by
    intro i im
    obtain ⟨e,o⟩ := mem_sdiff.mp im
    have u : i ∉ B := fun j => o (mem_union_left _ j)
    have v : i ∉ C := fun j => o (mem_union_right _ j)
    have adj := ((G.mem_neighborFinset _ _).mp e).symm
    refine mem_filter.mpr ⟨incl (mem_sdiff.mpr ⟨e,fun h => u (mem_inter.mp h).1⟩),?_⟩
    exact degIn_eq_zero G fun w r h => by
      have m := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,r⟩
      exact disjoint_left.mp apart (mem_inter.mpr ⟨(mem_inter.mp (local61 p xm adj u m)).1,
        (mem_inter.mp (local61 q xm adj v m)).1⟩) r
  have f (J Y : Finset (Fin n)) (i : G.neighborFinset x \ J ⊆ Y) :
      G.degree x ≤ Y.card+J.card := by
    have h := card_sdiff_add_card_inter (G.neighborFinset x) J
    rw [card_neighborFinset_eq_degree] at h
    exact h.symm.le.trans (Nat.add_le_add (card_le_card i) (card_le_card inter_subset_right))
  have := f _ _ free
  have := card_union_add_card_inter B C
  have := (six61 p).1
  have := (six61 q).1
  exact ⟨f _ _ incl,by omega⟩

end LKS.Spider
```

### Trap64.lean

```lean
import Bonus64
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

variable {u v w i j r : Fin n}

def solid64 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :=
  Hᶜ \ thin57 G H 3

def Dirty64 (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) (u : Fin n) : Prop :=
  ∃ x ∈ H \ possible57 G H, ∃ y ∈ Hᶜ, G.Adj x y ∧ G.Adj y u

def Link64 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (u z : Fin n) :=
  ∃ v ∈ solid64 G H \ wide63 G H, G.Adj u v ∧ G.Adj v z

def Near64 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (u b : Fin n) :=
  b = u ∨ Link64 G H u b ∨ ∃ z ∈ possible57 G H, Link64 G H u z ∧ Link64 G H z b

theorem detour64 (xr : x ∈ H \ possible57 G H) (ym : y ∈ Hᶜ)
    (um : u ∈ possible57 G H) (vm : v ∈ solid64 G H \ wide63 G H)
    (zm : z ∈ possible57 G H) (am : a ∈ solid64 G H \ wide63 G H) (bm : b ∈ possible57 G H)
    (xy : G.Adj x y) (yu : G.Adj y u) (uv : G.Adj u v) (vz : G.Adj v z) (za : G.Adj z a)
    (ab : G.Adj a b) (vo : v ≠ y) (zo : z ≠ u) (ao : a ≠ y ∧ a ≠ v) (bo : b ≠ u ∧ b ≠ z)
    (row : 5 ≤ degIn G (solid64 G H) b) :
    ∃ Q : Finset (Fin n), Q.card ≤ 4 ∧ (Q \ possible57 G H).card ≤ 1 ∧
      (∀ j ∈ Hᶜ, G.Adj u j → zone62 G H j ⊆ Q) ∧
      (∀ r ∈ Q, r ∈ possible57 G H → Dirty64 G H r) := by
  classical
  let X := possible57 G H
  let Y := solid64 G H \ wide63 G H
  have sh : X ⊆ H := filter_subset _ _
  have yl : Y ⊆ Hᶜ := fun _ m => (mem_sdiff.mp (mem_sdiff.mp m).1).1
  have full (i) (m : i ∈ solid64 G H) : 4 ≤ degIn G H i :=
    Nat.lt_of_not_ge fun h => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,h⟩)
  have ux (i) (h : i ∈ X) : x ≠ i := fun e => (mem_sdiff.mp xr).2 (e.symm ▸ h)
  let Q : Finset _ := {x,u,z,b}
  have size : Q.card ≤ 4 := by
    unfold Q
    have := card_insert_le x ({u,z,b} : Finset _)
    have := card_insert_le u ({z,b} : Finset _)
    have := card_insert_le z ({b} : Finset _)
    have := card_singleton b
    omega
  let P := (G.neighborFinset b ∩ solid64 G H) \ {y,v,a}
  have cnt : 2 ≤ P.card := by
    have le : ({y,v,a} : Finset _).card ≤ 3 := by
      have := card_insert_le y ({v,a} : Finset _)
      have := card_insert_le v ({a} : Finset _)
      have := card_singleton a
      omega
    have m := row
    unfold degIn at m
    have := card_sdiff_add_card_inter (G.neighborFinset b ∩ solid64 G H) ({y,v,a} : Finset _)
    have := card_le_card (show (G.neighborFinset b ∩ solid64 G H) ∩ ({y,v,a} : Finset _) ⊆ {y,v,a} from inter_subset_right)
    unfold P
    omega
  have sat (c) (cm : c ∈ P) : zone62 G H c = Q := by
    obtain ⟨m,o⟩ := mem_sdiff.mp cm
    obtain ⟨l,h⟩ := mem_inter.mp m
    simp only [mem_insert,mem_singleton,not_or] at o
    have t := Zig62.mk (sh um) (sh zm) (sh bm) ym (yl vm) (yl am) (mem_sdiff.mp h).1
      yu uv vz za ab ((G.mem_neighborFinset _ _).mp l) (Ne.symm zo) (Ne.symm bo.1) (Ne.symm bo.2)
      (Ne.symm ao.2) (Ne.symm vo) (Ne.symm ao.1) o.1 o.2.1 o.2.2
    exact eq_of_subset_of_card_le (cap62 t xr xy (by simp [ux u um,ux z zm,ux b bm]))
      (size.trans (full c h))
  have low (i) (m : i ∈ P) : i ∈ Hᶜ := (mem_sdiff.mp (mem_inter.mp (mem_sdiff.mp m).1).2).1
  have hit (i) (m : i ∈ P) (r) (rm : r ∈ Q) : G.Adj i r := by
    have s : r ∈ zone62 G H i := by rw [sat i m];exact rm
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp s).1
  obtain ⟨i,im⟩ := card_pos.mp (show 0 < P.card by omega)
  have xi := hit i im x (by simp [Q])
  refine ⟨Q,size,?_,?_,fun r rm _ => ⟨x,xr,i,low i im,xi.symm,hit _ im r rm⟩⟩
  · apply le_trans _ (card_singleton x).le
    apply card_le_card
    intro w wm
    obtain ⟨e,f⟩ := mem_sdiff.mp wm
    simp only [Q,mem_insert,mem_singleton] at e ⊢
    rcases e with rfl|rfl|rfl|rfl
    · rfl
    · exact (f um).elim
    · exact (f zm).elim
    · exact (f bm).elim
  intro j jl uj
  by_cases jm : j ∈ P
  · exact (sat j jm).subset
  obtain ⟨p',pm,po⟩ := exists_mem_notMem_of_card_lt_card (show ({i} : Finset _).card < P.card by
    rw [card_singleton];omega)
  simp only [mem_singleton] at po
  have ni := (mem_sdiff.mp im).2
  have np := (mem_sdiff.mp pm).2
  simp only [mem_insert,mem_singleton,not_or] at ni np
  have f : zone62 G H j ⊆ {x,b,z,u} := by
    by_cases e : j = a
    · subst j
      have t := Zig62.mk (sh bm) (sh zm) (sh um) (low i im) (low p' pm) (yl vm) jl
        (hit _ im b (by simp [Q])) (hit _ pm b (by simp [Q])).symm (hit _ pm z (by simp [Q]))
        vz.symm uv.symm uj bo.2 bo.1 zo np.2.1 (Ne.symm po) ni.2.1
        (Ne.symm ni.2.2) (Ne.symm np.2.2) ao.2
      exact cap62 t xr xi.symm (by simp [ux b bm,ux z zm,ux u um])
    have t := Zig62.mk (sh bm) (sh zm) (sh um) (low i im) (yl am) (low p' pm) jl
      (hit _ im b (by simp [Q])) ab.symm za.symm
      (hit _ pm z (by simp [Q])).symm (hit _ pm u (by simp [Q])) uj
      bo.2 bo.1 zo (Ne.symm np.2.2) ni.2.2 (Ne.symm po)
      (fun h => jm (h.symm ▸ im)) e (fun h => jm (h.symm ▸ pm))
    exact cap62 t xr xi.symm (by simp [ux b bm,ux z zm,ux u um])
  intro r m
  have h := f m
  simp only [Q,mem_insert,mem_singleton] at h ⊢
  tauto

theorem trap64 (row : ∀ i ∈ possible57 G H, Near64 G H u i → 5 ≤ degIn G (solid64 G H) i)
    (width : ∀ i ∈ possible57 G H, Near64 G H u i → degIn G (wide63 G H) i ≤ 2)
    (um : u ∈ possible57 G H) (dirty : Dirty64 G H u) :
    ∃ Q : Finset (Fin n), Q.card ≤ 4 ∧ (Q \ possible57 G H).card ≤ 1 ∧
      (∀ j ∈ Hᶜ, G.Adj u j → zone62 G H j ⊆ Q) ∧
      (∀ r ∈ Q, r ∈ possible57 G H → Dirty64 G H r) := by
  classical
  let X := possible57 G H
  let Y := solid64 G H \ wide63 G H
  have sh : X ⊆ H := filter_subset _ _
  have yl : Y ⊆ Hᶜ := fun _ m => (mem_sdiff.mp (mem_sdiff.mp m).1).1
  have many (i) (m : i ∈ X) (near : Near64 G H u i) : 3 ≤ degIn G Y i := by
    have := row i m near
    have := width i m near
    have := split62 G (solid64 G H) (wide63 G H) i
    unfold Y
    omega
  have full (i) (m : i ∈ solid64 G H) : 4 ≤ degIn G H i :=
    Nat.lt_of_not_ge fun h => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,h⟩)
  have col (j) (m : j ∈ Y) : 3 ≤ degIn G X j := by
    have ge := full j (mem_sdiff.mp m).1
    have no : ¬2 ≤ degIn G (H \ X) j := fun h =>
      (mem_sdiff.mp m).2 (mem_filter.mpr ⟨yl m,ge,h⟩)
    have := split62 G H X j
    omega
  obtain ⟨x,xr,y,ym,xy,yu⟩ := dirty
  obtain ⟨v,vm,vo,uv⟩ := pick55 G u Y {y} (by rw [card_singleton];have := many u um (.inl rfl);omega)
  obtain ⟨z,zm,zo,vz⟩ := pick55 G v X {u} (by rw [card_singleton];have := col v vm;omega)
  obtain ⟨a,am,ao,za⟩ := pick55 G z Y {y,v} (by
    have := card_insert_le y ({v} : Finset _)
    have := card_singleton v
    have := many z zm (.inr (.inl ⟨v,vm,uv,vz⟩))
    omega)
  obtain ⟨b,bm,bo,ab⟩ := pick55 G a X {u,z} (by
    have := card_insert_le u ({z} : Finset _)
    have := card_singleton z
    have := col a am
    omega)
  simp only [mem_insert,mem_singleton,not_or] at vo zo ao bo
  exact detour64 xr ym um vm zm am bm xy yu uv vz za ab vo zo ao bo
    (row b bm (.inr (.inr ⟨z,zm,⟨v,vm,uv,vz⟩,⟨a,am,za,ab⟩⟩)))

end LKS.Spider
```

### Pass64.lean

```lean
import Trap64
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

variable {u v w i j r : Fin n}

def Tight64 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :=
  ∀ u ∈ possible57 G H, Dirty64 G H u →
    ∃ Q : Finset (Fin n), Q.card ≤ 4 ∧ (Q \ possible57 G H).card ≤ 1 ∧
      (∀ j ∈ Hᶜ, G.Adj u j → zone62 G H j ⊆ Q) ∧
      (∀ r ∈ Q, r ∈ possible57 G H → Dirty64 G H r)

theorem clean64 (t : Tight64 G H) (um : u ∈ possible57 G H) (ok : ¬Dirty64 G H u)
    (ym : y ∈ Hᶜ) (uy : G.Adj u y) (yh : G.Adj y x) (xh : x ∈ H) :
    x ∈ possible57 G H ∧ ¬Dirty64 G H x := by
  classical
  have m : x ∈ possible57 G H := by
    by_contra h
    exact ok ⟨x,mem_sdiff.mpr ⟨xh,h⟩,y,ym,yh.symm,uy.symm⟩
  refine ⟨m,?_⟩
  intro d
  obtain ⟨Q,_,_,sub,r⟩ := t x m d
  exact ok (r u (sub y ym yh.symm (mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr uy.symm,(mem_filter.mp um).1⟩)) um)

theorem boundary64 (ht : T.IsTree) (tree : Spine56 T p D)
    (dg : ∀ i ∈ H, k ≤ G.degree i) (bad : ¬Nonempty (T.Copy G))
    (t : Tight64 G H) (xm : x ∈ possible57 G H) :
    degIn G (H \ possible57 G H) x ≤ 4 ∧
    (¬Dirty64 G H x → degIn G (H \ possible57 G H) x ≤ 1) := by
  classical
  obtain ⟨h0,g,hg,rfl,h6,h8,lim⟩ := mem_filter.mp xm
  obtain ⟨h1,h2,h3,h4,h5,_,h7⟩ := parity62 hg h0 h8 lim
  have e0 : G.Adj (g 0) (g 1) := (hg.2 0 (by decide)).1
  have e1 : G.Adj (g 1) (g 2) := (hg.2 1 (by decide)).1
  have e2 : G.Adj (g 2) (g 3) := (hg.2 2 (by decide)).1
  have e3 : G.Adj (g 3) (g 4) := (hg.2 3 (by decide)).1
  have e4 : G.Adj (g 4) (g 5) := (hg.2 4 (by decide)).1
  have e5 : G.Adj (g 5) (g 6) := (hg.2 5 (by decide)).1
  have e7 : G.Adj (g 7) (g 8) := (hg.2 7 (by decide)).1
  let R := H \ possible57 G H
  let A := univ.image g
  have free : degIn G (R \ A) (g 0) ≤ 1 := by
    by_contra! h
    exact bad (attach56 ht dg tree ⟨hg.1,fun i hi => (hg.2 i hi).1⟩ h6 h8
      (paid56 lim (le_trans (show 2 ≤ _ from h) (degIn_mono G (by
        intro i m
        obtain ⟨r,o⟩ := mem_sdiff.mp m
        exact mem_inter.mpr ⟨mem_compl.mpr o,mem_union_left _ (mem_sdiff.mp r).1⟩) _))))
  have sub : R ∩ A ⊆ inside63 g := by
    intro i m
    obtain ⟨im,am⟩ := mem_inter.mp m
    obtain ⟨ih,no⟩ := mem_sdiff.mp im
    obtain ⟨j,_,rfl⟩ := mem_image.mp am
    fin_cases j
    · exact (no xm).elim
    · exact (mem_compl.mp h1 ih).elim
    · simp [inside63]
    · exact (mem_compl.mp h3 ih).elim
    · simp [inside63]
    · exact (mem_compl.mp h5 ih).elim
    · simp [inside63]
    · exact (mem_compl.mp h7 ih).elim
    exact end64 hg h0 h8 lim im (.inr e7.symm)
  have e : degIn G (R \ A) (g 0) + degIn G (R ∩ A) (g 0) = degIn G R (g 0) := by
    rw [←show R \ (R ∩ A) = R \ A by ext;simp,degIn_sdiff_add G inter_subset_left]
  have c : degIn G (R ∩ A) (g 0) ≤ (R ∩ A).card := card_le_card inter_subset_right
  constructor
  · have mid : (inside63 g).card ≤ 3 := by
      unfold inside63
      have := card_insert_le (g 2) ({g 4,g 6} : Finset _)
      have := card_insert_le (g 4) ({g 6} : Finset _)
      have := card_singleton (g 6)
      omega
    have := card_le_card sub
    change degIn G R _ ≤ 4
    omega
  intro ok
  have a := clean64 t xm ok h1 e0 e1 h2
  have b := clean64 t a.1 a.2 h3 e2 e3 h4
  have d := clean64 t b.1 b.2 h5 e4 e5 h6
  have empty : R ∩ A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i m
    have h := sub m
    have no := (mem_sdiff.mp (mem_inter.mp m).1).2
    simp only [inside63,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact no a.1
    · exact no b.1
    exact no d.1
  have zero : degIn G (R ∩ A) (g 0) = 0 := by rw [empty];simp [degIn]
  rw [empty,card_empty] at c
  change degIn G R _ ≤ 1
  omega

end LKS.Spider
```

### Charge64.lean

```lean
import Pass64
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

variable {u v w i j r : Fin n}

def bill64 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (i : Fin n) :=
  3*degIn G Hᶜ i + 3*degIn G (thin57 G H 6) i + 2*degIn G (thin57 G H 5) i +
    2*degIn G (thin57 G H 4) i

theorem four64 (t : Tight64 G H) (um : u ∈ possible57 G H) (d : Dirty64 G H u)
    (ym : y ∈ Hᶜ) (uy : G.Adj u y) : degIn G H y ≤ 4 := by
  obtain ⟨Q,h,_,s,_⟩ := t _ um d
  exact (card_le_card (s _ ym uy)).trans h

set_option maxHeartbeats 1400000 in
theorem charge64 (ht : T.IsTree) (tree : Spine56 T p D)
    (dg : ∀ i ∈ H, k ≤ G.degree i) (ord : 14 ≤ k) (bad : ¬Nonempty (T.Copy G))
    (t : Tight64 G H) (xm : x ∈ possible57 G H) :
    42 + 10*degIn G (H \ possible57 G H) x ≤ bill64 G H x := by
  classical
  have r : ¬ 6 ≤ degIn G H x := fun h => bad (richRoot57 ht tree dg xm h)
  have := dg x (mem_filter.mp xm).1
  have := Nine.splitDegree G H x
  have := degIn_mono G (show thin57 G H 4 ⊆ thin57 G H 5 from
    fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).1,Nat.le.step (mem_filter.mp m).2⟩) x
  have := degIn_mono G (show thin57 G H 5 ⊆ thin57 G H 6 from
    fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).1,Nat.le.step (mem_filter.mp m).2⟩) x
  obtain ⟨c,b⟩ := boundary64 ht tree dg bad t xm
  unfold bill64
  by_cases d : Dirty64 G H x
  · have le : degIn G Hᶜ x ≤ degIn G (thin57 G H 4) x := by
      apply card_le_card
      intro y ym
      obtain ⟨a,l⟩ := mem_inter.mp ym
      exact mem_inter.mpr ⟨a,mem_filter.mpr ⟨l,four64 t xm d l ((G.mem_neighborFinset _ _).mp a)⟩⟩
    omega
  have := b d
  have := row57 ht tree dg ord bad xm
  omega

theorem price64 {r s : ℕ} (p : 1 ≤ s) (l : r+s ≤ 13) (h : 1 ≤ r → r+s ≤ 4) :
    10*min 6 r + (3*s + 3*(if r+s ≤ 6 then s else 0) + 2*(if r+s ≤ 5 then s else 0)
      + 2*(if r+s ≤ 4 then s else 0)) ≤ 40 := by
  split_ifs <;> omega

end LKS.Spider
```

### Ledger64.lean

```lean
import Charge64
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

variable {u v w i j r : Fin n}

set_option maxHeartbeats 1500000 in
theorem ledger64 (eq : H=high G k) (ord : k=14) (t : Tight64 G H) :
    10*(∑ y ∈ Hᶜ, capCost62 G (H \ possible57 G H) y) +
      (∑ v ∈ possible57 G H, bill64 G H v) ≤ 40*Hᶜ.card+10*(H \ possible57 G H).card := by
  classical
  let R := H \ possible57 G H
  let Y := (Hᶜ \ spent64 G H).filter fun y => 5 ≤ degIn G H y
  have dis (y) (m : y ∈ Hᶜ \ spent64 G H) : degIn G (possible57 G H) y = 0 := by
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    exact Nat.eq_zero_of_not_pos fun h => b (mem_filter.mpr ⟨a,h⟩)
  have sy : Y ⊆ safe61 G H := by
    intro i im
    obtain ⟨l,a⟩ := mem_filter.mp im
    have := dis _ l
    have := split62 G H (possible57 G H) i
    exact mem_filter.mpr ⟨(mem_sdiff.mp l).1,a,by omega⟩
  have sup : ∀ i ∈ Y, zone62 G H i ⊆ R := by
    intro i im v vm
    obtain ⟨b,h⟩ := mem_inter.mp vm
    exact mem_sdiff.mpr ⟨h,fun vs => (Nat.ne_of_gt (card_pos.mpr
      ⟨v,mem_inter.mpr ⟨b,vs⟩⟩)) (dis _ (mem_filter.mp im).1)⟩
  have ok : Safe62 G H Y := ⟨fun _ m =>
    ⟨(mem_filter.mp (sy m)).1,le_trans (by decide) (mem_filter.mp (sy m)).2.1⟩,
    fun _ m _ _ _ => .inl (sy m)⟩
  have a := prune62 ok (show R ⊆ H from sdiff_subset) sup (empty_subset _) (by simp) (by simp)
  rw [card_empty,add_zero] at a
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left 10 a) _)
  have yy : Y = Hᶜ.filter fun i => i ∉ spent64 G H ∧ 5 ≤ degIn G H i := by
    ext; simp [Y,and_assoc]
  unfold bill64
  simp only [sum_add_distrib,←mul_sum]
  rw [sum_degIn_comm G (possible57 G H) Hᶜ,sum_degIn_comm G (possible57 G H) (thin57 G H 6),
    sum_degIn_comm G (possible57 G H) (thin57 G H 5),sum_degIn_comm G (possible57 G H) (thin57 G H 4)]
  unfold thin57
  rw [yy,sum_filter,sum_filter,sum_filter,sum_filter,show 40*Hᶜ.card = ∑ _ ∈ Hᶜ,40 by simp [mul_comm]]
  simp only [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i im
  have z := degIn_sdiff_add G (show possible57 G H ⊆ H from filter_subset _ _) i
  by_cases p : 1 ≤ degIn G (possible57 G H) i
  · have hi : ¬14 ≤ G.degree i := fun h => mem_compl.mp im (by
      rw [eq,ord];exact mem_filter.mpr ⟨mem_univ _,h⟩)
    have := degIn_le_degree G H i
    have c : 1 ≤ degIn G (H \ possible57 G H) i → degIn G H i ≤ 4 := by
      intro q
      obtain ⟨v,m⟩ := card_pos.mp p
      obtain ⟨x,r⟩ := card_pos.mp q
      obtain ⟨iv,vm⟩ := mem_inter.mp m
      obtain ⟨ix,xm⟩ := mem_inter.mp r
      have e := (G.mem_neighborFinset _ _).mp iv
      exact four64 t vm ⟨x,xm,i,im,((G.mem_neighborFinset _ _).mp ix).symm,e⟩ im e.symm
    apply le_trans _ (Nat.le_add_right _ _)
    unfold capCost62
    rw [←z]
    exact price64 p (by omega) (by omega)
  have no : i ∉ spent64 G H := fun m => p (mem_filter.mp m).2
  have zero : degIn G (possible57 G H) i = 0 := by omega
  simp only [zero,no,not_false_eq_true,true_and,capCost62,mass62,ite_self,mul_zero,add_zero]
  split <;> omega

end LKS.Spider
```

### Final64.lean

```lean
import Ledger64
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

variable {u v w i j r : Fin n}

theorem tightCopy64 (hn : 1 ≤ n) (ht : T.IsTree) (tree : Spine56 T p D)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (t : Tight64 G H) :
    Nonempty (T.Copy G) := by
  classical
  by_contra bad
  have o := card_add_card_compl U
  rw [Fintype.card_fin] at o
  have dg (i) (h : i ∈ H) : k ≤ G.degree i := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
  have sh : possible57 G H ⊆ H := filter_subset _ _
  have low := relative64 hn ht eq med part seven bal many bad sh
  have up := ledger64 eq (by omega) t
  have sum := sum_le_sum (s:=possible57 G H) (fun _ m => charge64 ht tree dg (by omega) bad t m)
  rw [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum] at sum
  have := (obstruction63 hn ht tree eq med part seven bal many bad).1
  have h := card_sdiff_add_card_eq_card sh
  have q := card_add_card_compl H
  rw [Fintype.card_fin] at q
  omega

theorem localCopy64 (hn : 1 ≤ n) (ht : T.IsTree) (tree : Spine56 T p D)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (win : ∀ u ∈ possible57 G H, Dirty64 G H u → ∀ i ∈ possible57 G H, Near64 G H u i → degIn G (thin57 G H 3) i ≤ 4 ∨
      6 ≤ degIn G (solid64 G H) i ∨
      (5 ≤ degIn G (solid64 G H) i ∧ degIn G (wide63 G H) i ≤ 2)) :
    Nonempty (T.Copy G) := by
  classical
  by_contra bad
  have o := card_add_card_compl U
  rw [Fintype.card_fin] at o
  have dg (i) (h : i ∈ H) : k ≤ G.degree i := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
  have pay (x) (xm : x ∈ possible57 G H) : 9 ≤ degIn G Hᶜ x := by
    have r : ¬ 6 ≤ degIn G H x := fun h => bad (richRoot57 ht tree dg xm h)
    have := dg x (mem_filter.mp xm).1
    have := Nine.splitDegree G H x
    omega
  apply bad
  apply tightCopy64 hn ht tree eq med part seven bal many
  intro u um d
  have key (x) (m : x ∈ possible57 G H) (near : Near64 G H u x) :
      5 ≤ degIn G (solid64 G H) x ∧ degIn G (wide63 G H) x ≤ 2 := by
    have l := dg x (mem_filter.mp m).1
    have := Nine.splitDegree G H x
    have full : degIn G (solid64 G H) x + degIn G (thin57 G H 3) x = degIn G Hᶜ x :=
      degIn_sdiff_add G (show thin57 G H 3 ⊆ Hᶜ from filter_subset _ _) x
    have good : solid64 G H ⊆ heavy63 G H := by
      intro i im
      obtain ⟨a,b⟩ := mem_sdiff.mp im
      have : ¬ degIn G H i ≤ 3 := fun e => b (mem_filter.mpr ⟨a,e⟩)
      exact mem_filter.mpr ⟨a,.inl (by omega)⟩
    have := degIn_mono G good x
    have e : degIn G (Hᶜ \ thin57 G H 3) x = degIn G (solid64 G H) x := rfl
    have r := pay x m
    rcases win u um d x m near with a|a|a
    · exact ⟨by omega,pivot64 ht tree dg bad m r (by omega)⟩
    · exact ⟨by omega,pivot64 ht tree dg bad m r (by omega)⟩
    exact a
  exact trap64 (fun _ h e => (key _ h e).1) (fun _ h e => (key _ h e).2) um d

theorem solidCopy64 (hn : 1 ≤ n) (ht : T.IsTree) (tree : Spine56 T p D)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (win : ∀ i ∈ possible57 G H, degIn G (thin57 G H 3) i ≤ 4 ∨
      6 ≤ degIn G (solid64 G H) i ∨
      (5 ≤ degIn G (solid64 G H) i ∧ degIn G (wide63 G H) i ≤ 2)) :
    Nonempty (T.Copy G) := by
  exact localCopy64 hn ht tree eq med part seven bal many (fun _ _ _ i m _ => win i m)

end LKS.Spider
```

### Residual64.lean

```lean
import Final64
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

variable {u v w i j r : Fin n}

theorem loss64 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :
    (thin57 G H 4).card + (thin57 G H 3).card ≤ loss60 G H := by
  classical
  have sub : thin57 G H 4 ⊆ thin57 G H 5 := by
    intro i m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨a,by omega⟩
  apply le_trans _ (sum_le_sum_of_subset sub)
  have q : thin57 G H 3 = (thin57 G H 4).filter fun i => degIn G H i ≤ 3 := by
    ext i
    simp only [thin57,mem_filter]
    exact ⟨fun ⟨a,b⟩ => ⟨⟨a,by omega⟩,b⟩, fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩⟩
  rw [q,show (thin57 G H 4).card=∑ _ ∈ thin57 G H 4,1 by simp,
    show ((thin57 G H 4).filter fun i => degIn G H i ≤ 3).card =
      ∑ _ ∈ (thin57 G H 4).filter (fun i => degIn G H i ≤ 3),1 by simp,
      sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro i im
  have := (mem_filter.mp im).2
  split <;> omega

theorem residual64 (hn : 1 ≤ n) (ht : T.IsTree) (tree : Spine56 T p D)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (bad : ¬Nonempty (T.Copy G)) :
    (∃ i ∈ possible57 G H, 5 ≤ degIn G (thin57 G H 3) i ∧
       (degIn G (solid64 G H) i ≤ 4 ∨
        (degIn G (solid64 G H) i = 5 ∧ 3 ≤ degIn G (wide63 G H) i))) ∧
    5 ≤ (thin57 G H 3).card ∧ 5 ≤ (thin57 G H 4).card ∧
    (thin57 G H 4).card + 5 ≤ loss60 G H ∧ 10 ≤ loss60 G H := by
  classical
  have w := mt (solidCopy64 hn ht tree eq med part seven bal many) bad
  push Not at w
  obtain ⟨i,im,h,r,s⟩ := w
  have l : degIn G (thin57 G H 3) i ≤ (thin57 G H 3).card := card_le_card inter_subset_right
  have sub : thin57 G H 3 ⊆ thin57 G H 4 := by
    intro j m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨a,by omega⟩
  have := card_le_card sub
  have := loss64 G H
  exact ⟨⟨i,im,by omega,by omega⟩,by omega,by omega,by omega,by omega⟩

theorem p271_D64 (hn : 1 ≤ n) (ht : T.IsTree) (tree : Spine56 T p D)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (small : loss60 G H ≤ 9 ∨ loss60 G H ≤ (thin57 G H 4).card+4 ∨
      (thin57 G H 3).card ≤ 4) : Nonempty (T.Copy G) := by
  by_contra bad
  obtain ⟨_,a,_,b,c⟩ := residual64 hn ht tree eq med part seven bal many bad
  omega

end LKS.Spider
```

### Pair64.lean

```lean
import Residual64
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

variable {u v w i j r : Fin n}

theorem duo64 {α : Type*} [DecidableEq α] {A B : Finset α}
    (l : A.Nonempty) (r : B.Nonempty) (two : 2 ≤ (A ∪ B).card) :
    ∃ u ∈ A, ∃ v ∈ B, u ≠ v := by
  by_contra! h
  obtain ⟨a,am⟩ := l
  obtain ⟨b,bm⟩ := r
  have sub : A ∪ B ⊆ {a} := by
    intro i im
    rw [mem_singleton]
    rcases mem_union.mp im with m|m
    · exact (h i m b bm).trans (h a am b bm).symm
    exact (h a am i m).symm
  have := card_le_card sub
  rw [card_singleton] at this
  omega

def list64 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n))
    (g : Fin (8+1) → Fin n) (i : Fin n) := (G.neighborFinset i ∩ H) \ univ.image g

theorem fixed64 {g : Fin (8+1) → Fin n} (ht : T.IsTree) (tree : Spine56 T p D)
    (dg : ∀ i ∈ H, k ≤ G.degree i) (hg : IsPathSeq G g) (h6 : g 6 ∈ H) (h8 : g 8 ∈ H)
    (iy : G.Adj (g 0) y) (iz : G.Adj (g 0) z) (yl : y ∈ Hᶜ) (zl : z ∈ Hᶜ)
    (ne : y ≠ z) (yo : y ∉ univ.image g) (zo : z ∉ univ.image g)
    (a : (list64 G H g y).Nonempty) (b : (list64 G H g z).Nonempty)
    (two : 2 ≤ (list64 G H g y ∪ list64 G H g z).card) : Nonempty (T.Copy G) := by
  obtain ⟨u,um,v,vm,d⟩ := duo64 a b two
  have offer (i r) (e : G.Adj (g 0) i) (l : i ∈ Hᶜ) (o : i ∉ univ.image g)
      (m : r ∈ list64 G H g i) : Offer57 G H (univ.image g) (g 0) i r := by
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    obtain ⟨c,f⟩ := mem_inter.mp a
    exact ⟨e,o,f,b,.inr ⟨mem_compl.mp l,(G.mem_neighborFinset _ _).mp c⟩⟩
  exact attach56 ht dg tree hg h6 h8 (cash57 (offer _ _ iy yl yo um) (offer _ _ iz zl zo vm) ne d)

end LKS.Spider
```

### Audit64.lean

```lean
import Pair64
#print axioms LKS.Spider.bridge64
#print axioms LKS.Spider.promote64
#print axioms LKS.Spider.rectangle64
#print axioms LKS.Spider.relative64
#print axioms LKS.Spider.mass64
#print axioms LKS.Spider.exits64
#print axioms LKS.Spider.spend64
#print axioms LKS.Spider.p298_64
#print axioms LKS.Spider.end64
#print axioms LKS.Spider.width64
#print axioms LKS.Spider.highArm64
#print axioms LKS.Spider.pivot64
#print axioms LKS.Spider.single64
#print axioms LKS.Spider.demand64
#print axioms LKS.Spider.lift64
#print axioms LKS.Spider.exclusion64
#print axioms LKS.Spider.p271_64
#print axioms LKS.Spider.combined64
#print axioms LKS.Spider.rate64
#print axioms LKS.Spider.family64
#print axioms LKS.Spider.overlaps64
#print axioms LKS.Spider.detour64
#print axioms LKS.Spider.trap64
#print axioms LKS.Spider.clean64
#print axioms LKS.Spider.boundary64
#print axioms LKS.Spider.four64
#print axioms LKS.Spider.charge64
#print axioms LKS.Spider.price64
#print axioms LKS.Spider.ledger64
#print axioms LKS.Spider.tightCopy64
#print axioms LKS.Spider.localCopy64
#print axioms LKS.Spider.solidCopy64
#print axioms LKS.Spider.loss64
#print axioms LKS.Spider.residual64
#print axioms LKS.Spider.p271_D64
#print axioms LKS.Spider.duo64
#print axioms LKS.Spider.fixed64
```

## Local verification

```text
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
'LKS.Spider.bridge64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.promote64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.rectangle64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.relative64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.mass64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.exits64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.spend64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.p298_64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.end64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.width64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.highArm64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.pivot64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.single64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.demand64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.lift64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.exclusion64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.p271_64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.combined64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.rate64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.family64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.overlaps64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.detour64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.trap64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.clean64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.boundary64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.four64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.charge64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.price64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.ledger64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.tightCopy64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.localCopy64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.solidCopy64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.loss64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.residual64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.p271_D64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.duo64' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.fixed64' depends on axioms: [propext, Classical.choice, Quot.sound]
```
