# LKS-68 · Loebl–Komlós–Sós · P310 to P312

LKS-68 partial progress after #2783450. For k=14, take an 8-edge spine, a leaf at each end and one length-two arm at each of 0 and 2j (1<=j<=4). All four shapes embed for arbitrary n>=1 under the original median condition. four68 checks the four labeled tables. This brings our local tally for the a=7 family to 47/49, not a proof of R2.H2.

In a smallest counterexample for a fixed tree let H be the vertices of degree >=14, L the rest and X all highs z having <=4 high neighbors and >=6 low neighbors with at most 3 high contacts. We extract a strong alternating spine avoiding X entirely. Only the spine uses the graph isolating X. Offers at its first vertex are taken in the original graph, including targets in X.

Put A=H minus X. Mark the low columns Y with <=3 high contacts meeting X. Give 4/3 per start incidence in Y. On the assumption of no such spine, row surplus and the truncated cut imply
4|A| + (4/3)e(X,Y) + e(R,Y)/3 <= 4|L| + e(X,A),
where R is the set of nonstarts in A. The inequality is strict if there is a start. Otherwise expansion gives e(R,Y)>0. But e(X,Y)>=6|X| and e(X,A)<=4|X|. The second owner must be inactive, hence in X by wall66 and door67, a contradiction.

For the two remaining interior pairs, inside68 now forces the same exclusion when one interior owner already has two compatible offers. Of 36 index patterns, 34 work by reordering. In the exceptional mirror pair we replace an endpoint through a mandatory connector. Moving strength from an endpoint into the interior remains open.

Local Lean 4.33.1, 39 new theorems with standard axioms. Credits to @Rickxscz for the target, @PhantasticUniverse for the earlier deletion argument and pathTree_isTree, GPT-6 Astra for the earlier Erdos 548 argument.

## Sources

Local verification used Stage10, a compiled dependency slice of earlier LKS modules. Import the preceding modules up to Door67 and Inner67 from LKS-67. This document records the incremental modules and audit, with the previous declarations required.

### Coin68.lean

```lean
import Final66
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {A : Finset (Fin n)}
set_option maxHeartbeats 4000000
noncomputable def coin68 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H Y : Finset (Fin n))
    (x y : Fin n) : ℚ := if y ∈ Y then 4/3 else coin65 G H x y

noncomputable def income68 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H Y : Finset (Fin n))
    (x : Fin n) : ℚ := ∑ y ∈ G.neighborFinset x ∩ Hᶜ, coin68 G H Y x y

theorem rule68 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H Y A B C : Finset (Fin n))
    (u : Fin n) (a b c d : ℚ) (ha : A ⊆ Hᶜ) (hb : B ⊆ Hᶜ)
    (rule : ∀ y ∈ Hᶜ, G.Adj u y →
      a+(if y ∈ A then b else 0) ≤ 6*coin68 G H Y u y +
        (if y ∈ B then c else 0)+(if y ∈ C then d else 0)) :
    a*degIn G Hᶜ u+b*degIn G A u ≤ 6*income68 G H Y u + c*degIn G B u + d*degIn G (Hᶜ ∩ C) u := by
  have g := sum_le_sum (s:=G.neighborFinset u ∩ Hᶜ)
    (fun i m => rule i (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,
    mul_comm _ a,ticket65,ticket65,ticket65,inter_eq_right.mpr ha,inter_eq_right.mpr hb] at g
  exact g

theorem richRow68 (Y : Finset (Fin n)) (m : u ∈ strong65 G H)
    (ok : ∀ i ∈ hub65 G H, G.Adj u i → i ∉ B →
      u ∈ core65 G H ∧ degIn G (core65 G H) i ≤ 2) :
    8*(degIn G Hᶜ u : ℚ) ≤ 6*income68 G H Y u +
      8*degIn G (wide63 G H) u + 8*degIn G (Hᶜ ∩ B) u := by
  have h := rule68 G H Y ∅ (wide63 G H) B u 8 0 8 8
    (empty_subset _) (filter_subset _ _) (by
      intro i l e
      simp only [ite_self,add_zero]
      unfold coin68
      by_cases w : i ∈ Y
      · rw [if_pos w]; split_ifs <;> norm_num
      rw [if_neg w]
      have := free65 G H u i
      split_ifs with a b b <;> try linarith
      have := normal65 m e l a (fun t => ok i t e b)
      linarith)
  simpa only [zero_mul,add_zero] using h

theorem reserve68 (yl : Y ⊆ Hᶜ) (m : u ∈ possible57 G H) :
    9*(degIn G Hᶜ u : ℚ)+3*degIn G (thin57 G H 2) u ≤
      6*income68 G H Y u + 9*degIn G (heavy63 G H) u + 4*degIn G Y u := by
  have h := rule68 G H Y (thin57 G H 2) (heavy63 G H) Y u 9 3 9 4
    (filter_subset _ _) (filter_subset _ _) (by
      intro i l e
      have := free65 G H u i
      unfold coin68
      by_cases w : i ∈ Y
      · rw [if_pos w,if_pos w];split_ifs <;> norm_num
      rw [if_neg w,if_neg w,add_zero]
      by_cases t : i ∈ thin57 G H 2
      · have b := (mem_filter.mp t).2
        have := (cheap65 m e l (by omega)).2.2 b
        rw [if_pos t]
        split <;> linarith
      rw [if_neg t]
      split
      · linarith
      next o =>
        have b : ¬4 ≤ degIn G H i := fun j => o (mem_filter.mpr ⟨l,.inl j⟩)
        have := (cheap65 m e l (by omega)).2.1 o
        linarith)
  simpa only [inter_eq_right.mpr yl] using h


theorem base68 (Y : Finset (Fin n)) (m : u ∈ possible57 G H)
    (B : Finset (Fin n)) (bl : B ⊆ Hᶜ) (sol : solid64 G H ⊆ B) :
    8*(degIn G Hᶜ u : ℚ) ≤ 6*income68 G H Y u + 8*degIn G B u := by
  have h := rule68 G H Y ∅ B ∅ u 8 0 8 0 (empty_subset _) bl (by
    intro i l e
    simp only [ite_self,add_zero]
    unfold coin68
    by_cases w : i ∈ Y
    · rw [if_pos w];split <;> norm_num
    rw [if_neg w]
    split
    · linarith [free65 G H u i]
    next o =>
      have b : ¬4 ≤ degIn G H i := fun j => o (sol (mem_sdiff.mpr ⟨l,fun t => by have := (mem_filter.mp t).2;omega⟩))
      exact (cheap65 m e l (by omega)).1.trans (le_of_eq (add_zero _).symm))
  simpa only [zero_mul,add_zero] using h

theorem sparse68 (m : u ∈ possible57 G H) :
    9*(degIn G Hᶜ u : ℚ) ≤ 6*income68 G H Y u + 8*degIn G (solid64 G H) u +
      degIn G (heavy63 G H ∪ Y) u := by
  have h := rule68 G H Y ∅ (solid64 G H) (heavy63 G H ∪ Y) u 9 0 8 1
    (empty_subset _) sdiff_subset (by
      intro i l e
      simp only [ite_self,add_zero]
      unfold coin68
      by_cases w : i ∈ Y
      · rw [if_pos w,if_pos (mem_union_right _ w)];split <;> norm_num
      simp only [mem_union,w,or_false,if_false]
      by_cases t : i ∈ solid64 G H
      · have ge : 4 ≤ degIn G H i :=
          Nat.lt_of_not_ge fun h => (mem_sdiff.mp t).2 (mem_filter.mpr ⟨l,h⟩)
        have a : i ∈ heavy63 G H := mem_filter.mpr ⟨l,.inl ge⟩
        rw [if_pos t,if_pos a]
        linarith [free65 G H u i]
      have b : degIn G H i ≤ 3 := by
        by_contra o
        exact t (mem_sdiff.mpr ⟨l,fun f => o (mem_filter.mp f).2⟩)
      rw [if_neg t]
      have a := cheap65 m e l b
      split
      · linarith [a.1]
      next o => linarith [a.2.1 o])
  rw [zero_mul,add_zero,one_mul] at h
  exact h.trans (by gcongr;exact degIn_mono G inter_subset_right _)


end LKS.Spider
```

### Layer68.lean

```lean
import Coin68
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {A : Finset (Fin n)}
set_option maxHeartbeats 4000000
theorem row68 (high : 14 ≤ G.degree x) (bad : Weak66 G H)
    (xr : x ∈ possible57 G H) :
    5 ≤ degIn G (thin57 G H 5) x ∨ 9 ≤ degIn G (thin57 G H 6) x := by
  classical
  obtain ⟨g,hg,gx,six,eight,lim⟩ := (mem_filter.mp xr).2
  have xh : x ∈ H := (mem_filter.mp xr).1
  let S := univ.image g
  have xs : x ∈ S := gx ▸ mem_image_of_mem g (mem_univ 0)
  have sz : S.card = 9 := by simp [S,card_image_of_injective _ hg.1]
  have free : 6 ≤ degIn G Sᶜ x := by
    have := (span55 G univ S x).2.2.2 (mem_inter.mpr ⟨xs,mem_univ _⟩)
    simp only [inter_univ,degIn_univ] at this
    have := high
    omega
  let M := Sᶜ \ thin57 G H 5
  by_cases few : degIn G M x ≤ 1
  · left
    have := degIn_sdiff_add G (show Sᶜ ∩ thin57 G H 5 ⊆ Sᶜ from inter_subset_left) x
    rw [show Sᶜ \ (Sᶜ ∩ thin57 G H 5)=M by ext; simp [M]] at this
    have := degIn_mono G (show Sᶜ ∩ thin57 G H 5 ⊆ thin57 G H 5 from inter_subset_right) x
    omega
  have ready (a) (am : a ∈ M) : a ∈ H ∨ 6 ≤ degIn G H a := by
    refine or_iff_not_imp_left.mpr fun h => ?_
    have q := (mem_sdiff.mp am).2
    by_contra! small
    exact q (mem_filter.mpr ⟨mem_compl.mpr h,by omega⟩)
  have out (a) (am : a ∈ M) : a ∉ S := mem_compl.mp (mem_sdiff.mp am).1
  obtain ⟨i,im,_,xi⟩ := pick55 G x M ∅ (by rw [card_empty];omega)
  obtain ⟨j,jm,ne,xj⟩ := pick55 G x M {i} (by rw [card_singleton];omega)
  have ji : j ≠ i := fun e => ne (mem_singleton.mpr e)
  obtain ⟨u,m⟩ := offer57 lim xi (out _ im) (ready _ im)
  obtain ⟨v,q⟩ := offer57 lim xj (out _ jm) (ready _ jm)
  have all (a) (xa : G.Adj x a) (al : a ∉ H) : degIn G H a ≤ 6 := by
    by_contra! big
    by_cases il : i ∈ H
    · by_cases jl : j ∈ H
      · have g0 : IsPathSeq G g := ⟨hg.1,fun t l => (hg.2 t l).1⟩
        apply bad g ⟨hg,by rwa [gx],six,eight,lim⟩
        rw [gx]
        exact duo66 ⟨xi,out _ im,il,out _ im,.inl rfl⟩
          ⟨xj,out _ jm,jl,out _ jm,.inl rfl⟩ ji.symm ji.symm
      exact replace66 bad hg gx xh six eight rfl lim xj (out _ jm) jl ((ready _ jm).resolve_left jl) m ji xa al big
    exact replace66 bad hg gx xh six eight rfl lim xi (out _ im) il ((ready _ im).resolve_left il) q ji.symm xa al big
  right
  have bound : ¬ 6 ≤ degIn G H x := fun h => rich66 xr h bad
  have := Nine.splitDegree G H x
  have := high
  apply le_trans (show 9 ≤ degIn G Hᶜ x by omega)
  apply card_le_card
  intro a ha
  obtain ⟨xa,al⟩ := mem_inter.mp ha
  exact mem_inter.mpr ⟨xa,mem_filter.mpr ⟨al,all a ((G.mem_neighborFinset _ _).mp xa) (mem_compl.mp al)⟩⟩

theorem carry68 {i : Fin n} (im : i ∈ G.neighborFinset u ∩ Hᶜ) (m : u ∈ core65 G H) : share65 G H i ≤ coin65 G H u i := by
  obtain ⟨s,h⟩ := belongs65 G H i
  have pos : 0 < degIn G (pool65 G H i) i := card_pos.mpr
    ⟨u,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1).symm,s m⟩⟩
  unfold coin65 share65
  rw [if_pos (s m)]
  by_cases q : 0 ≤ (4:ℚ) - capCost62 G (H \ possible57 G H) i
  · exact le_max_of_le_right (div_le_div_of_nonneg_left q (by exact_mod_cast pos)
      (by exact_mod_cast degIn_mono G h i))
  exact le_max_of_le_left (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge q) (Nat.cast_nonneg _))

theorem layer68 (cap : ∀ i ∈ Hᶜ, degIn G H i ≤ 13) (core : u ∈ core65 G H)
    (m : u ∈ possible57 G H) (clean : ¬Dirty64 G H u) (j : ℕ) (lo : 3 ≤ j) :
    (4/(j:ℚ)-4/13)*degIn G (thin57 G H j) u + 4/13*degIn G Hᶜ u ≤ income68 G H Y u := by
  classical
  let A := G.neighborFinset u ∩ Hᶜ
  have cut : G.neighborFinset u ∩ thin57 G H j = A.filter fun i => degIn G H i ≤ j := by
    ext; simp [A,thin57,and_assoc]
  unfold income68 degIn
  rw [cut,mul_comm (4/(j:ℚ)-4/13),mul_comm (4/13:ℚ),←nsmul_eq_mul,←nsmul_eq_mul,
    ←sum_const,←sum_const,sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro i im
  obtain ⟨ad,l⟩ := mem_inter.mp im
  have e := (G.mem_neighborFinset _ _).mp ad
  unfold coin68
  by_cases w : i ∈ Y
  · rw [if_pos w]
    split
    · rw [sub_add_cancel];exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast lo)
    · norm_num
  rw [if_neg w]
  apply le_trans _ (carry68 im core)
  split
  next h => rw [sub_add_cancel]; exact pureShare65 m clean l e h
  next =>
    rw [zero_add]
    exact pureShare65 m clean l e (cap i l)

end LKS.Spider
```

### Press68.lean

```lean
import Final66
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {A : Finset (Fin n)}
set_option maxHeartbeats 4000000
theorem select68 (_dg : 9 ≤ degIn G Hᶜ x)
    (p : (5 ≤ degIn G (heavy63 G H) x ∧ 6+degIn G (thin57 G H 2) x ≤ degIn G Hᶜ x) ∨ 6 ≤ degIn G (heavy63 G H) x)
    (g : Fin (8+1) → Fin n) :
    ∃ y ∈ (G.neighborFinset x ∩ Hᶜ) \ used63 g,
      (4 ≤ degIn G H y ∨ 3 ≤ degIn G (possible57 G H) y) ∧
      ∃ w ∈ (G.neighborFinset x ∩ Hᶜ) \ used63 g, w ≠ y ∧ 3 ≤ degIn G H w := by
  classical
  have size : (used63 g).card ≤ 4 := by
    unfold used63
    have := card_insert_le (g 1) ({g 3,g 5,g 7} : Finset _)
    have := card_insert_le (g 3) ({g 5,g 7} : Finset _)
    have := card_insert_le (g 5) ({g 7} : Finset _)
    have := card_singleton (g 7)
    omega
  obtain ⟨y,m,o,e⟩ := pick55 G x (heavy63 G H) (used63 g) (by omega)
  obtain ⟨il,t⟩ := mem_filter.mp m
  refine ⟨y,mem_sdiff.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,il⟩,o⟩,t,?_⟩
  let F := insert y (used63 g)
  have sz : F.card ≤ 5 := (card_insert_le ..).trans (by omega)
  by_cases big : 6 ≤ degIn G (heavy63 G H) x
  · obtain ⟨w,wm,wo,we⟩ := pick55 G x (heavy63 G H) F (by omega)
    obtain ⟨l,q⟩ := mem_filter.mp wm
    have := degIn_mono G (show possible57 G H ⊆ H from filter_subset _ _) w
    exact ⟨w,mem_sdiff.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr we,l⟩,
      fun m => wo (mem_insert_of_mem m)⟩,fun u => wo (mem_insert.mpr (.inl u)),by omega⟩
  by_contra! no
  have sub : G.neighborFinset x ∩ Hᶜ ⊆ F ∪ (G.neighborFinset x ∩ thin57 G H 2) := by
    intro i im
    by_cases m : i ∈ F
    · exact mem_union_left _ m
    have s := no i (mem_sdiff.mpr ⟨im,fun h => m (mem_insert_of_mem h)⟩)
      (fun e => m (mem_insert.mpr (.inl e)))
    exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp im).1,
      mem_filter.mpr ⟨(mem_inter.mp im).2,by omega⟩⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  unfold degIn at *
  omega
theorem pay68 (hg : IsPathSeq (Edge57 G H) g) (h0 : g 0 ∈ H) (h8 : g 8 ∈ H)
    (lim : (univ.image g ∩ H).card ≤ 5) (small : (inside63 g ∩ possible57 G H).card ≤ 1)
    (dg : 9 ≤ degIn G Hᶜ (g 0))
    (p : (5 ≤ degIn G (heavy63 G H) (g 0) ∧ 6+degIn G (thin57 G H 2) (g 0) ≤ degIn G Hᶜ (g 0)) ∨ 6 ≤ degIn G (heavy63 G H) (g 0)) :
    Duo66 G H (univ.image g) (g 0) (g 0) := by
  classical
  obtain ⟨y,ym,t,w,wm,ne,hi⟩ := select68 dg p g
  have s6 := limit63 hg h0 h8 lim small ym t
  have no : g 2 ∉ possible57 G H := fun a =>
    hg.1.ne (by decide : (2 : Fin 9) ≠ 6) (card_le_one.mp small _
      (mem_inter.mpr ⟨by simp [inside63],a⟩) _ (mem_inter.mpr ⟨by simp [inside63],s6⟩))
  obtain ⟨u,uh,uo,wu⟩ := pick55 G w H {g 0,g 2} (by
    have := card_insert_le (g 0) ({g 2} : Finset _)
    have := card_singleton (g 2)
    omega)
  have offer := divide63 hg h0 h8 lim small s6 wm uh wu uo
  rcases t with t|t
  · obtain ⟨v,vh,vo,yv⟩ := pick55 G y H {u,g 0,g 2} (by
      have := card_insert_le u ({g 0,g 2} : Finset _)
      have := card_insert_le (g 0) ({g 2} : Finset _)
      have := card_singleton (g 2)
      omega)
    exact duo66 offer (divide63 hg h0 h8 lim small s6 ym vh yv
      (fun h => vo (mem_insert_of_mem h))) ne (fun h => vo (mem_insert.mpr (.inl h.symm)))
  obtain ⟨v,vm,vo,yv⟩ := pick55 G y (possible57 G H) {u,g 0} (by
    have := card_insert_le u ({g 0} : Finset _)
    have := card_singleton (g 0)
    omega)
  simp only [mem_insert,mem_singleton,not_or] at vo
  exact duo66 offer (divide63 hg h0 h8 lim small s6 ym (mem_filter.mp vm).1 yv (by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨vo.2,fun h => no (h ▸ vm)⟩)) ne (Ne.symm vo.1)

theorem pressure68 (bad : Weak66 G H) (b : ℕ) (ma : ∀ g, Alt66 G H g → g 0=x → degIn G ((H \ possible57 G H) \ univ.image g) x + b ≤ 1)
    (xm : x ∈ possible57 G H) (lo : 9 ≤ degIn G Hᶜ x) :
    degIn G (H \ possible57 G H) x + b ≤ 4 ∧
    (((5 ≤ degIn G (heavy63 G H) x ∧ 6+degIn G (thin57 G H 2) x ≤ degIn G Hᶜ x) ∨ 6 ≤ degIn G (heavy63 G H) x) → degIn G (H \ possible57 G H) x ≤ 2 ∧ degIn G (wide63 G H) x ≤ 2) ∧
    (x ∈ strong65 G H → large65 G H x → degIn G (H \ possible57 G H) x + b ≤ 3) := by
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
    apply bad g ⟨hg,h0,h6,h8,lim⟩
    apply direct66
    exact le_trans (show 2 ≤ _ from h) (degIn_mono G (sdiff_subset_sdiff (sdiff_subset) Subset.rfl) _)
  have plus := ma g ⟨hg,h0,h6,h8,lim⟩ rfl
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
  have sa : R ∩ A ⊆ inside63 g \ possible57 G H := fun _ m =>
    mem_sdiff.mpr ⟨sub m,(mem_sdiff.mp (mem_inter.mp m).1).2⟩
  have := card_le_card sa
  have := card_sdiff_add_card_inter (inside63 g) (possible57 G H)
  have mid : (inside63 g).card ≤ 3 := by
    unfold inside63
    have := card_insert_le (g 2) ({g 4,g 6} : Finset _)
    have := card_insert_le (g 4) ({g 6} : Finset _)
    have := card_singleton (g 6)
    omega
  refine ⟨?_,?_,?_⟩
  · change degIn G R _ + b ≤ 4
    change degIn G (R \ A) _ + b ≤ 1 at plus
    omega
  · intro pr
    have big : 2 ≤ (inside63 g ∩ possible57 G H).card := by
      by_contra! sm
      exact bad g ⟨hg,h0,h6,h8,lim⟩ (pay68 hg h0 h8 lim (by omega) lo pr)
    refine ⟨?_,width64 hg h0 h8 lim big⟩
    change degIn G R _ ≤ 2
    omega
  intro m hi
  have solid := (mem_filter.mp m).2
  have s6 : g 6 ∈ possible57 G H := by
    by_contra no
    have ne (a b : Fin (8+1)) (m : a ≠ b) : g a ≠ g b := hg.1.ne m
    have p : Walk65 G H (g 6) (g 5) (g 4) (g 3) (g 2) (g 1) (g 0) :=
      ⟨mem_sdiff.mpr ⟨h6,no⟩,h4,h2,h0,h5,h3,h1,e5.symm,e4.symm,e3.symm,e2.symm,
        e1.symm,e0.symm,ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide),
        ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide),
        ne _ _ (by decide),ne _ _ (by decide)⟩
    exact (by have := weak65 p (.inr (.inr hi)); omega)
  have non : 0 < (inside63 g ∩ possible57 G H).card :=
    card_pos.mpr ⟨g 6,mem_inter.mpr ⟨by simp [inside63],s6⟩⟩
  change degIn G R _ + b ≤ 3
  change degIn G (R \ A) _ + b ≤ 1 at plus
  omega


end LKS.Spider
```

### Local68.lean

```lean
import Layer68
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {A : Finset (Fin n)}
set_option maxHeartbeats 4000000

theorem core68 (cap : ∀ i ∈ Hᶜ, degIn G H i ≤ 13)
    (bad : Weak66 G H) (xm : x ∈ possible57 G H)
    (low : 9 ≤ degIn G Hᶜ x)
    (row : 5 ≤ degIn G (thin57 G H 5) x ∨ 9 ≤ degIn G (thin57 G H 6) x)
    (core : x ∈ core65 G H)
    (loss : income68 G H Y x ≤ 4 + (degIn G (H \ possible57 G H) x : ℚ)) :
    Dirty64 G H x ∧ large65 G H x := by
  obtain ⟨bd,q⟩ := line66 bad xm
  have l : (9:ℚ) ≤ degIn G Hᶜ x := by exact_mod_cast low
  have hi : large65 G H x := by
    by_contra no
    have h : (degIn G Hᶜ x : ℚ) ≤ income68 G H Y x := by
      unfold degIn income68
      rw [show ((G.neighborFinset x ∩ Hᶜ).card : ℚ) =
        ∑ _ ∈ G.neighborFinset x ∩ Hᶜ, (1:ℚ) by simp]
      apply sum_le_sum
      intro i im
      obtain ⟨e,t⟩ := mem_inter.mp im
      have a := (G.mem_neighborFinset _ _).mp e
      unfold coin68
      split
      · norm_num
      apply le_trans _ (carry68 im core)
      exact shareBound65 xm a (Nat.le_of_not_gt fun w => no ⟨i,t,a,w⟩)
    linarith [show (degIn G (H \ possible57 G H) x : ℚ) ≤ 4 by exact_mod_cast bd]
  refine ⟨?_,hi⟩
  by_contra clean
  have sol := (mem_filter.mp (mem_filter.mp core).1).2
  rcases q clean hi sol with a|⟨a,b⟩
  · have r : (degIn G (H \ possible57 G H) x : ℚ) ≤ 1 := by exact_mod_cast a
    rcases row with h|h
    · have e := layer68 (Y:=Y) cap core xm clean 5 (by decide)
      norm_num at e
      linarith [show (5:ℚ) ≤ degIn G (thin57 G H 5) x by exact_mod_cast h]
    have e := layer68 (Y:=Y) cap core xm clean 6 (by decide)
    norm_num at e
    linarith [show (9:ℚ) ≤ degIn G (thin57 G H 6) x by exact_mod_cast h]
  have r : (degIn G (H \ possible57 G H) x : ℚ) ≤ 2 := by exact_mod_cast a
  have := split62 G Hᶜ (thin57 G H 4) x
  unfold good64 at b
  have e := layer68 (Y:=Y) cap core xm clean 4 (by decide)
  norm_num at e
  have t : 5 ≤ degIn G (thin57 G H 4) x := by omega
  linarith [show (5:ℚ) ≤ degIn G (thin57 G H 4) x by exact_mod_cast t]

theorem small68 (Y : Finset (Fin n)) (m : u ∈ strong65 G H) (no : ¬large65 G H u) :
    8*(degIn G Hᶜ u : ℚ) ≤ 6*income68 G H Y u +
      6*degIn G (hub65 G H) u + 2*degIn G (solid64 G H) u := by
  have sh : solid64 G H ⊆ Hᶜ := sdiff_subset
  have h := rule68 G H Y ∅ (hub65 G H) (solid64 G H) u 8 0 6 2
    (empty_subset _) (fun _ t => (mem_sdiff.mp (mem_filter.mp t).1).1) (by
      intro i l e
      simp only [ite_self,add_zero]
      unfold coin68
      by_cases w : i ∈ Y
      · rw [if_pos w];split_ifs <;> norm_num
      rw [if_neg w]
      by_cases b : i ∈ solid64 G H
      · rw [if_pos b]
        split
        · linarith [free65 G H u i]
        next a => linarith [fourCoin65 m e l (Nat.le_of_not_gt fun k => no ⟨i,l,e,k⟩) a]
      have o : ¬4 ≤ degIn G H i := fun j => b (mem_sdiff.mpr ⟨l,fun t => by have := (mem_filter.mp t).2; omega⟩)
      have := (cheap65 (mem_filter.mp m).1 e l (by omega)).1
      rw [if_neg b]
      split <;> linarith)
  simpa only [zero_mul,add_zero,inter_eq_right.mpr sh] using h

end LKS.Spider
```

### Win68.lean

```lean
import Local68
import Press68
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {A : Finset (Fin n)}
set_option maxHeartbeats 4000000

theorem win68 (cap : ∀ i ∈ Hᶜ, degIn G H i ≤ 13)
    (bad : Weak66 G H) (xm : x ∈ possible57 G H)
    (low : 9 ≤ degIn G Hᶜ x)
    (row : 5 ≤ degIn G (thin57 G H 5) x ∨ 9 ≤ degIn G (thin57 G H 6) x)
    (yl : Y ⊆ Hᶜ) (yt : Y ⊆ thin57 G H 2) (v : ℕ)
    (bonus : 2 ≤ degIn G Y x → 10 ≤ degIn G Hᶜ x + v)
    (ma : ∀ g, Alt66 G H g → g 0=x →
      degIn G ((H \ possible57 G H) \ univ.image g) x + (if 2 ≤ degIn G Y x then 1 else 0) ≤ 1) :
    4 + (degIn G (H \ possible57 G H) x : ℚ) < income68 G H Y x + v := by
  classical
  by_contra! fail
  have loss := le_trans (le_add_of_nonneg_right (Nat.cast_nonneg v)) fail
  obtain ⟨bd,first,second⟩ := pressure68 bad _ ma xm low
  have l : (9:ℚ) ≤ degIn G Hᶜ x := by exact_mod_cast low
  have D4 : (degIn G (H \ possible57 G H) x : ℚ) ≤ 4 := by exact_mod_cast
    (show degIn G (H \ possible57 G H) x ≤ 4 by omega)
  have sh : solid64 G H ⊆ heavy63 G H := by
    intro i h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    exact mem_filter.mpr ⟨a,.inl (Nat.le_of_not_gt fun p => b (mem_filter.mpr ⟨a,by omega⟩))⟩
  have strong : x ∈ strong65 G H := by
    refine mem_filter.mpr ⟨xm,?_⟩
    by_contra! no
    have s : (degIn G (solid64 G H) x : ℚ) ≤ 3 := by exact_mod_cast
      (show degIn G (solid64 G H) x ≤ 3 by omega)
    have e := base68 Y xm (solid64 G H) sdiff_subset (Subset.refl (solid64 G H))
    have d : 4 ≤ degIn G (H \ possible57 G H) x := by
      by_contra! sm
      linarith [show (degIn G (H \ possible57 G H) x : ℚ) ≤ 3 by exact_mod_cast
        (show degIn G (H \ possible57 G H) x ≤ 3 by omega)]
    have q : degIn G (heavy63 G H) x ≤ 5 := Nat.le_of_not_gt fun p => by
      have := (first (.inr p)).1
      omega
    have z : degIn G (heavy63 G H ∪ Y) x ≤ 6 := by
      unfold degIn at *
      rw [inter_union_distrib_left]
      have := card_union_le (G.neighborFinset x ∩ heavy63 G H) (G.neighborFinset x ∩ Y)
      split at bd <;> omega
    linarith [sparse68 (Y:=Y) xm,show (degIn G (heavy63 G H ∪ Y) x : ℚ) ≤ 6 by exact_mod_cast z]
  have core (m : x ∈ core65 G H) := core68 cap bad xm low row m loss
  by_cases pr : (5 ≤ degIn G (heavy63 G H) x ∧ 6+degIn G (thin57 G H 2) x ≤ degIn G Hᶜ x) ∨
      6 ≤ degIn G (heavy63 G H) x
  · obtain ⟨a,b⟩ := first pr
    have d : (degIn G (H \ possible57 G H) x : ℚ) ≤ 2 := by exact_mod_cast a
    have w : (degIn G (wide63 G H) x : ℚ) ≤ 2 := by exact_mod_cast b
    by_cases m : x ∈ core65 G H
    · obtain ⟨⟨r,rk,y,yl,ry,yx⟩,hi⟩ := core m
      have h := richRow68 Y (B:={y}) strong (fun _ im xi o =>
        ⟨m,le_trans (only65 m hi rk yl ry yx im xi (fun e => o (mem_singleton.mpr e))) (by decide)⟩)
      have a : degIn G (Hᶜ ∩ {y}) x ≤ 1 := le_trans
        (card_le_card (inter_subset_right.trans inter_subset_right)) (card_singleton y).le
      linarith [show (degIn G (Hᶜ ∩ {y}) x : ℚ) ≤ 1 by exact_mod_cast a]
    have a : degIn G (hub65 G H) x ≤ 2 := Nat.le_of_not_gt fun h => m (mem_filter.mpr ⟨strong,h⟩)
    have b : degIn G (Hᶜ ∩ hub65 G H) x ≤ 2 := (degIn_mono G inter_subset_right x).trans a
    have h := richRow68 Y (B:=hub65 G H) strong (fun _ im _ o => (o im).elim)
    linarith [show (degIn G (Hᶜ ∩ hub65 G H) x : ℚ) ≤ 2 by exact_mod_cast b]

  have f : degIn G (heavy63 G H) x ≤ 5 := by omega
  have F : (degIn G (heavy63 G H) x : ℚ) ≤ 5 := by exact_mod_cast f
  by_cases hi : large65 G H x
  · have d := second strong hi
    by_cases p : 2 ≤ degIn G Y x
    · rw [if_pos p] at d
      have z : (10:ℚ) ≤ (degIn G Hᶜ x : ℚ) + v := by exact_mod_cast bonus p
      linarith [Nat.cast_nonneg (α:=ℚ) v,base68 Y xm (heavy63 G H) (filter_subset _ _) sh,
        show (degIn G (H \ possible57 G H) x : ℚ) ≤ 2 by exact_mod_cast
          (show degIn G (H \ possible57 G H) x ≤ 2 by omega)]
    have t := reserve68 yl xm
    have z : (degIn G Y x : ℚ) ≤ 1 := by exact_mod_cast (show degIn G Y x ≤ 1 by omega)
    have w : (degIn G (H \ possible57 G H) x : ℚ) ≤ 3 := by exact_mod_cast
      (show degIn G (H \ possible57 G H) x ≤ 3 by omega)
    by_cases a : degIn G (heavy63 G H) x ≤ 4
    · linarith [show (degIn G (heavy63 G H) x : ℚ) ≤ 4 by exact_mod_cast a,
        show (degIn G Y x : ℚ) ≤ degIn G (thin57 G H 2) x by exact_mod_cast degIn_mono G yt x]
    linarith [show (4:ℚ) ≤ degIn G (thin57 G H 2) x by exact_mod_cast
      (show 4 ≤ degIn G (thin57 G H 2) x by omega)]
  have a : degIn G (hub65 G H) x ≤ 2 := Nat.le_of_not_gt fun h =>
    hi (core (mem_filter.mpr ⟨strong,h⟩)).2
  have b : degIn G (solid64 G H) x ≤ 5 := (degIn_mono G sh _).trans f
  linarith [small68 Y strong hi,show (degIn G (hub65 G H) x : ℚ) ≤ 2 by exact_mod_cast a,
    show (degIn G (solid64 G H) x : ℚ) ≤ 5 by exact_mod_cast b]

end LKS.Spider
```

### Shell68.lean

```lean
import Door67
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {A : Finset (Fin n)}
set_option maxHeartbeats 4000000

def isolate68 (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := G.Adj i j ∧ i ∉ X ∧ j ∉ X
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless := ⟨fun _ e => (e.1.ne rfl).elim⟩

variable [DecidableRel (isolate68 G X).Adj]

theorem cutEq68 (x0 : x ∉ X) (d : ∀ i ∈ S, i ∉ X) :
    degIn (isolate68 G X) S x = degIn G S x := by
  unfold degIn
  congr 1
  ext i
  simp only [mem_inter,mem_neighborFinset]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,x0,d i h.2⟩,h.2⟩⟩

theorem cutLow68 (xh : X ⊆ H) (x0 : x ∉ X) :
    (isolate68 G X).neighborFinset x ∩ (H \ X)ᶜ = G.neighborFinset x ∩ Hᶜ := by
  ext i
  simp only [mem_inter,mem_neighborFinset,mem_compl,mem_sdiff]
  exact ⟨fun h => ⟨h.1.1,fun a => h.2 ⟨a,h.1.2.2⟩⟩,
    fun h => ⟨⟨h.1,x0,fun t => h.2 (xh t)⟩,fun a => h.2 a.1⟩⟩

omit [DecidableRel G.Adj] [DecidableRel (isolate68 G X).Adj] in
theorem lift68 (alt : Alt66 (isolate68 G X) (H \ X) g) :
    Alt66 G H g ∧ (∀ i ∈ univ.image g, i ∉ X) ∧
    (Duo66 (isolate68 G X) (H \ X) (univ.image g) (g 0) (g 0) →
     Duo66 G H (univ.image g) (g 0) (g 0)) := by
  have out (i) (m : i ∈ univ.image g) : i ∉ X := by
    obtain ⟨t,_,rfl⟩ := mem_image.mp m
    by_cases q : t.val < 8
    · exact (alt.1.2 t.val q).1.2.1
    have a : t=8 := Fin.ext (by change t.val=8;omega)
    rw [a];exact (mem_sdiff.mp alt.2.2.2.1).2
  have sub : H \ X ⊆ H := sdiff_subset
  have offer (i u) (p : Offer57 (isolate68 G X) (H \ X) (univ.image g) (g 0) i u) :
      Offer57 G H (univ.image g) (g 0) i u := by
    obtain ⟨e,o,h,t,r⟩ := p
    refine ⟨e.1,o,sub h,t,r.imp_right ?_⟩
    exact fun a => ⟨fun b => a.1 (mem_sdiff.mpr ⟨b,e.2.2⟩),a.2.1⟩
  refine ⟨⟨⟨alt.1.1,?_⟩,sub alt.2.1,sub alt.2.2.1,sub alt.2.2.2.1,
    (card_le_card ?_).trans alt.2.2.2.2⟩,out,?_⟩
  · intro t h
    have e := alt.1.2 t h
    exact ⟨e.1.1,e.2.imp (fun m => sub m) (fun m => sub m)⟩
  · intro i m
    obtain ⟨o,h⟩ := mem_inter.mp m
    exact mem_inter.mpr ⟨o,mem_sdiff.mpr ⟨h,out i o⟩⟩
  rintro ⟨i,j,u,v,a,b,c,d⟩
  exact ⟨i,j,u,v,offer i u a,offer j v b,c,d⟩

theorem marked68 (alt : Alt66 G H g) (yt : Y ⊆ thin57 G H 2)
    (big : 2 ≤ degIn G Y (g 0)) :
    ∃ y ∈ Y, G.Adj (g 0) y ∧ y ∉ univ.image g := by
  obtain ⟨i,m,o,e⟩ := pick55 G (g 0) Y {g 1} (by rw [card_singleton];omega)
  obtain ⟨l,t⟩ := mem_filter.mp (yt m)
  obtain ⟨_,_,ah,_,im,ed⟩ := shape67 alt
  refine ⟨i,m,e,?_⟩
  rw [im]
  intro h
  obtain ⟨j,_,rfl⟩ := mem_image.mp ((mem_union.mp h).resolve_left fun b => mem_compl.mp l (ah b))
  have z : j ≠ 0 := by rintro rfl;exact o (mem_singleton_self _)
  have a : row67 g j.castSucc ≠ g 0 := alt.1.1.ne (by
    intro p;have := congrArg Fin.val p;simp [ev67] at this;omega)
  have b : row67 g j.succ ≠ g 0 := alt.1.1.ne (by
    intro p;have := congrArg Fin.val p;simp [ev67] at this)
  have c := (shape67 alt).1.ne (show j.castSucc ≠ j.succ by fin_cases j <;> decide)
  have sub : ({row67 g j.castSucc,row67 g j.succ,g 0} : Finset _) ⊆
      G.neighborFinset (col67 g j) ∩ H := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_inter,mem_neighborFinset]
    exact ⟨⟨ed j _ (.inl rfl),ah (mem_image_of_mem _ (mem_univ _))⟩,
      ⟨ed j _ (.inr rfl),ah (mem_image_of_mem _ (mem_univ _))⟩,e.symm,alt.2.1⟩
  have p := (card_le_card sub).trans t
  simp [a,b,c] at p

end LKS.Spider
```

### Carry68.lean

```lean
import Shell68
import Win68
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {A : Finset (Fin n)}
set_option maxHeartbeats 4000000

variable [DecidableRel (isolate68 G X).Adj]

theorem carryCut68 (xh : X ⊆ H) (eq : H=high G 14)
    (yt : Y ⊆ thin57 (isolate68 G X) (H \ X) 2)
    (exitY : ∀ i ∈ Y, i ∈ Hᶜ ∧ ∃ z ∈ X, G.Adj i z)
    (bad : ∀ g, Alt66 (isolate68 G X) (H \ X) g →
      ¬Duo66 G H (univ.image g) (g 0) (g 0))
    (xm : x ∈ possible57 (isolate68 G X) (H \ X)) :
    4 + (degIn G ((H \ X) \ possible57 (isolate68 G X) (H \ X)) x : ℚ) <
      income68 (isolate68 G X) (H \ X) Y x + degIn G X x := by
  classical
  let D := isolate68 G X
  let A := H \ X
  have ax := (mem_filter.mp xm).1
  obtain ⟨hx,ox⟩ := mem_sdiff.mp ax
  have dg : 14 ≤ G.degree x := (mem_filter.mp (eq ▸ hx : x ∈ high G 14)).2
  have low : degIn D Aᶜ x = degIn G Hᶜ x := congrArg Finset.card (cutLow68 xh ox)
  have weak : Weak66 D A := fun g t h => bad g t ((lift68 t).2.2 h)
  have cap (i) (l : i ∈ Aᶜ) : degIn D A i ≤ 13 := by
    by_cases t : i ∈ X
    · have w : D.neighborFinset i = ∅ := eq_empty_iff_forall_notMem.mpr fun _ m =>
        ((D.mem_neighborFinset _ _).mp m).2.1 t
      simp [degIn,w]
    have q : ¬14 ≤ G.degree i := fun h => mem_compl.mp l (mem_sdiff.mpr
      ⟨by rw [eq];exact mem_filter.mpr ⟨mem_univ _,h⟩,t⟩)
    rw [show degIn D A i=degIn G A i from cutEq68 t (fun _ m => (mem_sdiff.mp m).2)]
    exact (degIn_le_degree G A i).trans (by omega)
  let R := A \ possible57 D A
  have rb : ∀ i ∈ R, i ∉ X := fun _ m => (mem_sdiff.mp (mem_sdiff.mp m).1).2
  have cut : degIn D R x=degIn G R x := cutEq68 ox rb
  rw [← cut]
  obtain ⟨g,sp,gx,six,eight,lim⟩ := (mem_filter.mp xm).2
  have alt : Alt66 D A g := ⟨sp,gx.symm ▸ ax,six,eight,lim⟩
  let P := univ.image g
  have limH := (lift68 alt).1.2.2.2.2
  have no : ¬Duo66 G H P x x := gx ▸ bad g alt
  have xs : x ∈ P := gx ▸ mem_image_of_mem _ (mem_univ 0)
  have dh : degIn G (H \ P) x ≤ 1 := Nat.le_of_not_gt fun a => no (direct66 a)
  have sm (Z : Finset (Fin n)) (zm : x ∈ Z) (le : (P ∩ Z).card ≤ 5) : degIn G (P ∩ Z) x ≤ 4 := by
    have m := mem_inter.mpr ⟨xs,zm⟩
    have su : G.neighborFinset x ∩ (P ∩ Z) ⊆ (P ∩ Z).erase x :=
      fun _ t => mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp t).1).ne.symm,
        (mem_inter.mp t).2⟩
    exact (card_le_card su).trans (by have := card_erase_lt_of_mem m; omega)
  have ds (Z : Finset (Fin n)) : degIn G (Z \ P) x + degIn G (P ∩ Z) x = degIn G Z x := by
    rw [←show Z \ (P ∩ Z) = Z \ P by ext;simp,degIn_sdiff_add G inter_subset_right]
  have dl := Nine.splitDegree G H x
  have nh : 9 ≤ degIn D Aᶜ x := by have := sm H hx limH;have := ds H;omega
  have marked (f) (a : Alt66 D A f) (fx : f 0=x) (big : 2 ≤ degIn D Y x)
      (i) (ih : i ∈ A) (io : i ∉ univ.image f) (xi : G.Adj x i) : False := by
    obtain ⟨y,ym,xy,yo⟩ := marked68 a yt (fx.symm ▸ big)
    obtain ⟨yl,z,zx,yz⟩ := exitY y ym
    have zo : z ∉ univ.image f := fun m => (lift68 a).2.1 z m zx
    have u := (mem_sdiff.mp ih).1
    exact bad f a ⟨i,y,i,z,⟨fx.symm ▸ xi,io,u,io,.inl rfl⟩,
      ⟨xy.1,yo,xh zx,zo,.inr ⟨mem_compl.mp yl,yz⟩⟩,
      fun h => mem_compl.mp yl (h ▸ u),fun h => (mem_sdiff.mp ih).2 (h.symm ▸ zx)⟩
  apply win68 cap weak xm nh _ (yt.trans (filter_subset _ _)) yt
  · intro h
    have z : degIn G (A \ P) x = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i m =>
      marked g alt gx h i (mem_sdiff.mp (mem_inter.mp m).2).1 (mem_sdiff.mp (mem_inter.mp m).2).2
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
    have := sm A ax lim
    have := ds A
    have sum : degIn G A x + degIn G X x = degIn G H x := degIn_sdiff_add G xh _
    omega
  · intro f a fx
    split
    next h =>
      have z : degIn D (R \ univ.image f) x = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i m =>
        marked f a fx h i (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp m).2).1).1
          (mem_sdiff.mp (mem_inter.mp m).2).2 ((D.mem_neighborFinset _ _).mp (mem_inter.mp m).1).1)
      exact Nat.add_le_add_right z.le 1
    next =>
      rw [add_zero]
      by_contra! h
      apply weak f a
      rw [fx]
      exact direct66 (le_trans (show 2 ≤ _ from h) (degIn_mono D (sdiff_subset_sdiff sdiff_subset Subset.rfl) _))
  · by_cases zero : degIn G X x = 0
    · apply row68 _ weak xm
      have e : degIn D A x = degIn G A x := cutEq68 ox fun _ t => (mem_sdiff.mp t).2
      have h : degIn G A x + degIn G X x = degIn G H x := degIn_sdiff_add G xh _
      have := Nine.splitDegree D A x
      omega
    left
    obtain ⟨z,zm⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
    obtain ⟨xz,zx⟩ := mem_inter.mp zm
    have zo : z ∉ P := fun m => (lift68 alt).2.1 z m zx
    have sub : G.neighborFinset x ∩ Hᶜ ⊆ used63 g ∪ (D.neighborFinset x ∩ thin57 D A 5) := by
      intro i m
      obtain ⟨e,l⟩ := mem_inter.mp m
      have xi := (G.mem_neighborFinset _ _).mp e
      have ix : i ∉ X := fun h => mem_compl.mp l (xh h)
      by_cases o : i ∈ P
      · apply mem_union_left
        obtain ⟨_,_,ah,_,im,_⟩ := shape67 (lift68 alt).1
        obtain ⟨j,_,rfl⟩ := mem_image.mp ((mem_union.mp (im ▸ o : i ∈ base67 g ∪ univ.image (col67 g))).resolve_left
          fun b => mem_compl.mp l (ah b))
        fin_cases j <;> simp [col67,od67,used63]
      have su : D.neighborFinset i ∩ A ⊆ P ∩ A := by
        intro w t
        obtain ⟨e',wh⟩ := mem_inter.mp t
        apply mem_inter.mpr
        refine ⟨?_,wh⟩
        by_contra wo
        exact no ⟨z,i,z,w,⟨(G.mem_neighborFinset _ _).mp xz,zo,xh zx,zo,.inl rfl⟩,
          ⟨xi,o,(mem_sdiff.mp wh).1,wo,.inr ⟨mem_compl.mp l,((D.mem_neighborFinset _ _).mp e').1⟩⟩,
          fun h => mem_compl.mp l (h ▸ xh zx),fun h => (mem_sdiff.mp wh).2 (h ▸ zx)⟩
      exact mem_union_right _ (mem_inter.mpr ⟨(D.mem_neighborFinset _ _).mpr ⟨xi,ox,ix⟩,
        mem_filter.mpr ⟨mem_compl.mpr fun a => mem_compl.mp l (mem_sdiff.mp a).1,(card_le_card su).trans lim⟩⟩)
    have size : (used63 g).card ≤ 4 := by
      unfold used63
      have := card_insert_le (g 1) ({g 3,g 5,g 7} : Finset _)
      have := card_insert_le (g 3) ({g 5,g 7} : Finset _)
      have := card_insert_le (g 5) ({g 7} : Finset _)
      have := card_singleton (g 7)
      omega
    have w := (card_le_card sub).trans (card_union_le _ _)
    change 5 ≤ degIn D (thin57 D A 5) x
    rw [low] at nh
    unfold degIn at nh ⊢
    omega

end LKS.Spider
```

### Pool68.lean

```lean
import Shell68
import Coin68
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {A : Finset (Fin n)}
set_option maxHeartbeats 4000000

theorem column68 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (i : Fin n) :
    (∑ u ∈ possible57 G H, if G.Adj u i then coin65 G H u i else 0) +
    capCost62 G (H \ possible57 G H) i ≤ 4 + (mass62 G (H \ possible57 G H) i : ℚ) := by
  classical
  let K := H \ possible57 G H
  have conv (A : Finset (Fin n)) (v) :
      G.neighborFinset v ∩ A = A.filter (fun i => G.Adj v i) := by ext; simp [and_comm]
  let A := pool65 G H i
  let w := max 0 (((4:ℚ)- capCost62 G K i) / degIn G A i)
  have e : (∑ u ∈ possible57 G H, if G.Adj u i then coin65 G H u i else 0) =
      ∑ u ∈ A.filter (fun u => G.Adj i u), w := by
    have eq : A.filter (fun u => G.Adj i u) =
        (possible57 G H).filter fun u => G.Adj u i ∧ u ∈ A := by
      ext v
      simp only [mem_filter]
      exact ⟨fun ⟨m,e⟩ => ⟨(belongs65 G H i).2 m,e.symm,m⟩,fun ⟨_,e,m⟩ => ⟨m,e.symm⟩⟩
    rw [eq,sum_filter]
    apply sum_congr rfl
    intro v _
    change (if G.Adj v i then (if v ∈ A then w else 0) else 0) = _
    by_cases j : G.Adj v i <;> simp [j]
  rw [e,sum_const,nsmul_eq_mul,mul_comm _ w,←conv]
  exact column65 (degIn G K i) (degIn G A i)


variable [DecidableRel (isolate68 G X).Adj]
theorem budget68 (xh : X ⊆ H)
    (yl : Y ⊆ Hᶜ) (thin : ∀ i ∈ Y, degIn G H i ≤ 3)
    (sa : S = possible57 (isolate68 G X) (H \ X)) :
    (∑ x ∈ S, income68 (isolate68 G X) (H \ X) Y x) +
    (∑ y ∈ Hᶜ, (capCost62 G ((H \ X) \ S) y : ℚ)) +
    (∑ y ∈ Y, ((4/3:ℚ)*degIn G X y + (1/3:ℚ)*degIn G ((H \ X) \ S) y)) ≤
      4*Hᶜ.card + (((H \ X) \ S).card : ℚ) := by
  classical
  let D := isolate68 G X
  let A := H \ X
  let R := A \ S
  have sh : S ⊆ A := sa ▸ filter_subset _ _
  have xo (y) (m : y ∈ Hᶜ) : y ∉ X := fun a => mem_compl.mp m (xh a)
  have de (y) (m : y ∈ Hᶜ) : degIn D R y = degIn G R y :=
    cutEq68 (xo y m) fun _ a => (mem_sdiff.mp (mem_sdiff.mp a).1).2
  have cap : (∑ y ∈ Hᶜ, (mass62 G R y : ℚ)) ≤ R.card := by
    have sub : Hᶜ ⊆ Aᶜ := compl_subset_compl.mpr sdiff_subset
    have h : (∑ y ∈ Hᶜ, mass62 G R y) ≤ R.card := by
      calc
        _ = ∑ y ∈ Hᶜ, mass62 D R y := by
          apply sum_congr rfl
          intro i m
          unfold mass62;rw [de i m]
        _ ≤ ∑ y ∈ Aᶜ, mass62 D R y := sum_le_sum_of_subset sub
        _ ≤ _ := by unfold R;rw [sa];exact clip65 D A
    exact_mod_cast h
  apply le_trans _ (add_le_add (le_refl _) cap)
  have conv (x) (m : x ∈ S) :
      income68 D A Y x = ∑ y ∈ Hᶜ, if G.Adj x y then coin68 D A Y x y else 0 := by
    unfold income68
    rw [cutLow68 xh (mem_sdiff.mp (sh m)).2,←sum_filter]
    congr 1
    ext; simp [and_comm]
  have subSum (f : Fin n → ℚ) : (∑ i ∈ Y, f i) = ∑ i ∈ Hᶜ, if i ∈ Y then f i else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr yl]
  rw [sum_congr rfl conv,sum_comm,←sum_add_distrib,subSum,
    ←sum_add_distrib,show 4*(Hᶜ.card : ℚ) = ∑ _ ∈ Hᶜ, (4:ℚ) by simp [mul_comm],←sum_add_distrib]
  apply sum_le_sum
  intro i m
  have eqs (u) (a : u ∈ S) : D.Adj u i ↔ G.Adj u i :=
    ⟨fun e => e.1,fun e => ⟨e,(mem_sdiff.mp (sh a)).2,xo i m⟩⟩
  by_cases b : i ∈ Y
  · rw [if_pos b]
    have sum : (∑ u ∈ S, if G.Adj u i then coin68 D A Y u i else 0) =
        (4/3:ℚ)*degIn G S i := by
      simp only [coin68,if_pos b]
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      have t : S.filter (fun u => G.Adj u i) = G.neighborFinset i ∩ S := by
        ext; simp [and_comm,adj_comm]
      rw [t];rfl
    rw [sum]
    have f : degIn G R i + degIn G S i = degIn G A i := degIn_sdiff_add G sh _
    have d : degIn G A i + degIn G X i = degIn G H i := degIn_sdiff_add G xh _
    have w := thin i b
    have t : (degIn G R i : ℚ) + degIn G S i + degIn G X i ≤ 3 := by
      exact_mod_cast (show degIn G R i + degIn G S i + degIn G X i ≤ 3 by omega)
    change _ + (capCost62 G R i : ℚ) + _ ≤ 4 + (mass62 G R i : ℚ)
    have h : (capCost62 G R i : ℚ) ≤ degIn G R i := by exact_mod_cast min_le_right 6 _
    dsimp [R,A] at *
    linarith [Nat.cast_nonneg (α:=ℚ) (mass62 G ((H \ X) \ S) i)]
  rw [if_neg b,add_zero]
  have h := column68 D A i
  rw [←sa] at h
  have z : (∑ u ∈ S, if G.Adj u i then coin68 D A Y u i else 0) =
      ∑ u ∈ S, if D.Adj u i then coin65 D A u i else 0 := by
    apply sum_congr rfl
    intro u a
    by_cases e : D.Adj u i
    · rw [if_pos e,if_pos ((eqs u a).mp e),coin68,if_neg b]
    rw [if_neg e,if_neg (mt (eqs u a).mpr e)]
  rw [z]
  unfold capCost62 mass62 at *
  rw [show degIn D (A \ S) i=degIn G (A \ S) i from de i m] at h
  exact h

end LKS.Spider
```

### Total68.lean

```lean
import Pool68
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {A : Finset (Fin n)}
set_option maxHeartbeats 4000000

theorem settle68 (h l a s r x j c m p q b t : ℚ)
    (med : l ≤ h) (size : a+x=h) (size' : r+s=a)
    (low : 6*x ≤ m) (up : p+q ≤ 4*x) (pos : 0 ≤ t)
    (col : j+c+(4/3*m+1/3*t) ≤ 4*l+r)
    (cut : 5*r ≤ c+b+q)
    (row : 4*s+b ≤ j+p) (strict : 4*s+b < j+p ∨ 0 < t) : False := by
  rcases strict with h|h <;> linarith

omit [DecidableRel T.Adj] in
theorem escape68 (mi : IsMinimal T G) (eq : H=high G k) (xh : X ⊆ H)
    (xx : X.Nonempty) (yl : Y ⊆ Hᶜ) (thin : ∀ i ∈ Y, degIn G H i ≤ 3)
    (low : 6*X.card ≤ ∑ i ∈ Y, degIn G X i) :
    0 < ∑ i ∈ Y, degIn G (H \ X) i := by
  have y3 : (∑ i ∈ Y, degIn G X i) ≤ 3*Y.card := by
    simpa [mul_comm] using sum_le_sum (s:=Y) (fun i m => (degIn_mono G xh i).trans (thin i m))
  have py := card_pos.mpr xx
  have a := LKS.Closed.low_expansion_with_slack mi Y (card_pos.mp (by omega)) (eq ▸ yl)
  by_contra! no
  have z : highNeighbors G k Y ⊆ X := by
    intro v m
    obtain ⟨vh,i,im,e⟩ := mem_filter.mp m
    by_contra o
    have h : 0 < degIn G (H \ X) i := card_pos.mpr ⟨v,mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr e,mem_sdiff.mpr ⟨eq.symm ▸ vh,o⟩⟩⟩
    have := single_le_sum (f:=fun i => degIn G (H \ X) i) (fun _ _ => Nat.zero_le _) im
    omega
  have := card_le_card z
  omega

theorem total68 (mi : IsMinimal T G) (ht : T.IsTree) (eq : H=high G k)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (xh : X ⊆ H) (xx : X.Nonempty) (yl : Y ⊆ Hᶜ) (thin : ∀ i ∈ Y, degIn G H i ≤ 3)
    (low : 6*X.card ≤ ∑ i ∈ Y, degIn G X i)
    (up : ∀ z ∈ X, degIn G H z ≤ 4)
    (sa : S ⊆ H \ X) (j : Fin n → ℚ)
    (row : ∀ u ∈ S, 4 + (degIn G ((H \ X) \ S) u : ℚ) < j u + degIn G X u)
    (col : (∑ x ∈ S, j x) +
    (∑ y ∈ Hᶜ, (capCost62 G ((H \ X) \ S) y : ℚ)) +
    (∑ y ∈ Y, ((4/3:ℚ)*degIn G X y + (1/3:ℚ)*degIn G ((H \ X) \ S) y)) ≤
      4*Hᶜ.card + (((H \ X) \ S).card : ℚ)) : False := by
  let A := H \ X
  let R := A \ S
  have sh : S ⊆ H := sa.trans sdiff_subset
  have dis : Disjoint S X := disjoint_left.mpr fun _ m => (mem_sdiff.mp (sa m)).2
  have med : n ≤ 2*H.card := eq.symm ▸ mi.1.2.1
  have cut := relative64 mi.1.1 ht eq med part seven bal many mi.1.2.2 (union_subset sh xh)
  have same : H \ (S ∪ X) = R := by ext; simp [R,A];tauto
  rw [same,sum_union dis,←add_assoc] at cut
  have pu : (∑ i ∈ S, degIn G X i) + (∑ i ∈ X, degIn G R i) ≤ 4*X.card := by
    rw [sum_degIn_comm G S X,←sum_add_distrib]
    have t : ∀ i ∈ X, degIn G S i + degIn G R i ≤ 4 := by
      intro i m
      rw [add_comm,degIn_sdiff_add G sa]
      exact (degIn_mono G sdiff_subset i).trans (up i m)
    simpa [mul_comm] using sum_le_sum t
  have cnt := card_add_card_compl H
  rw [Fintype.card_fin] at cnt
  rw [sum_add_distrib,←mul_sum,←mul_sum] at col
  refine settle68 H.card Hᶜ.card A.card S.card R.card X.card (∑ i ∈ S, j i)
    (∑ i ∈ Hᶜ, (capCost62 G R i : ℚ)) (∑ i ∈ Y, (degIn G X i : ℚ))
    (∑ i ∈ S, (degIn G X i : ℚ)) (∑ i ∈ X, (degIn G R i : ℚ))
    (∑ i ∈ S, (degIn G R i : ℚ)) (∑ i ∈ Y, (degIn G R i : ℚ))
    ?_ ?_ ?_ ?_ ?_ ?_ col ?_ ?_ ?_
  · exact_mod_cast (show Hᶜ.card ≤ H.card by omega)
  · exact_mod_cast card_sdiff_add_card_eq_card xh
  · exact_mod_cast card_sdiff_add_card_eq_card sa
  · exact_mod_cast low
  · exact_mod_cast pu
  · exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  · exact_mod_cast cut
  · simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm _ (4:ℚ)] using
      sum_le_sum (fun i m => (row i m).le)
  by_cases v : S.Nonempty
  · left
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm _ (4:ℚ)] using
      sum_lt_sum_of_nonempty v row
  right
  unfold R A
  rw [not_nonempty_iff_eq_empty.mp v,sdiff_empty]
  exact_mod_cast escape68 mi eq xh xx yl thin low

end LKS.Spider
```

### Finish68.lean

```lean
import Total68
import Carry68
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {A : Finset (Fin n)}
set_option maxHeartbeats 4000000

theorem extract68 (mi : IsMinimal T G) (ht : T.IsTree) (eq : H=high G 14) (size : k=14)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (xh : X ⊆ H) (up : ∀ z ∈ X, degIn G H z ≤ 4)
    (price : ∀ z ∈ X, 6 ≤ degIn G (thin57 G H 3) z) :
    ∃ g, Alt66 G H g ∧ (∀ i ∈ univ.image g, i ∉ X) ∧ Duo66 G H (univ.image g) (g 0) (g 0) := by
  classical
  subst k
  by_cases xx : X.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp xx]
    obtain ⟨g,a,b⟩ := extract66 mi.1.1 ht eq (eq.symm ▸ mi.1.2.1) part seven bal many mi.1.2.2
    exact ⟨g,a,fun _ _ => notMem_empty _,b⟩
  let Y := (thin57 G H 3).filter fun y => ∃ z ∈ X, G.Adj y z
  let D := isolate68 G X
  let A := H \ X
  let S := possible57 D A
  have exitY (i) (m : i ∈ Y) : i ∈ Hᶜ ∧ ∃ z ∈ X, G.Adj i z :=
    ⟨(mem_filter.mp (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩
  have yl : Y ⊆ Hᶜ := fun _ m => (exitY _ m).1
  have thin (i) (m : i ∈ Y) := (mem_filter.mp (mem_filter.mp m).1).2
  have yt : Y ⊆ thin57 D A 2 := by
    intro i m
    obtain ⟨l,z,h,e⟩ := exitY i m
    refine mem_filter.mpr ⟨mem_compl.mpr fun a => mem_compl.mp l (mem_sdiff.mp a).1,?_⟩
    have t : 0 < degIn G X i := card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,h⟩⟩
    have a : degIn D A i = degIn G A i :=
      cutEq68 (fun u => mem_compl.mp l (xh u)) fun _ q => (mem_sdiff.mp q).2
    have b : degIn G A i + degIn G X i = degIn G H i := degIn_sdiff_add G xh _
    have := thin i m
    omega
  have low : 6*X.card ≤ ∑ i ∈ Y, degIn G X i := by
    rw [sum_degIn_comm,show 6*X.card=∑ _ ∈ X,6 by simp [mul_comm]]
    apply sum_le_sum
    intro z m
    apply le_trans (price z m)
    apply card_le_card
    intro i im
    obtain ⟨e,t⟩ := mem_inter.mp im
    exact mem_inter.mpr ⟨e,mem_filter.mpr ⟨t,z,m,((G.mem_neighborFinset _ _).mp e).symm⟩⟩
  by_contra no
  have weak (g) (a : Alt66 D A g) (t : Duo66 G H (univ.image g) (g 0) (g 0)) : False :=
    no ⟨g,(lift68 a).1,(lift68 a).2.1,t⟩
  exact total68 mi ht eq part seven bal many xh xx yl thin low up
    (show S ⊆ A from filter_subset _ _) (income68 D A Y)
    (fun _ m => carryCut68 xh eq yt exitY weak m) (budget68 xh yl thin rfl)

noncomputable def banned68 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :=
  H.filter fun z => degIn G H z ≤ 4 ∧ 6 ≤ degIn G (thin57 G H 3) z

theorem tips68 (hn : 1 ≤ n) (med : n ≤ 2*(high G k).card)
    (ht : T.IsTree) {j : Fin 5} (tree : Fork66 T p D E 0 (ev67 j)) (hj : j ≠ 0)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card) :
    Nonempty (T.Copy G) := by
  classical
  have o := card_add_card_compl U
  rw [Fintype.card_fin] at o
  have size : k=14 := by omega
  subst k
  by_contra no
  obtain ⟨m,J,d,_,mi⟩ := exists_minimal (T:=T) (G:=G) ⟨hn,med,no⟩
  let H := high J 14
  obtain ⟨g,a,out,b⟩ := extract68 mi ht rfl rfl part seven bal many
    (show banned68 J H ⊆ H from filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
  have dg (i) (h : i ∈ H) : 14 ≤ J.degree i := (mem_filter.mp h).2
  have zh := (shape67 a).2.2.1 (mem_image_of_mem (row67 g) (mem_univ j))
  have zm : row67 g j ∈ univ.image g := mem_image_of_mem _ (mem_univ _)
  have dead : ¬Live66 J H (univ.image g) (row67 g j) :=
    fun h => mi.1.2.2 (split66 ht dg tree a b h)
  have bill := (door67 mi rfl ht tree hj a b rfl).1
  exact out _ zm (mem_filter.mpr ⟨zh,(wall66 a zh zm (dg _ zh) dead).1,bill.2⟩)

theorem four68 {T : SimpleGraph (Fin 15)} [DecidableRel T.Adj]
    {r : Fin 9} (hr : 0 < r) (er : r.val%2=0)
    (shape : ∀ i, T.neighborFinset i = table66 0 r i)
    (hn : 1 ≤ n) (med : n ≤ 2*(high G 14).card) : Nonempty (T.Copy G) := by
  obtain ⟨ht,tree,part,leaves⟩ := tree66 hr (by decide) er shape
  obtain ⟨j,hj,e⟩ : ∃ j : Fin 5, j ≠ 0 ∧ ev67 j=r :=
    (by decide : ∀ r : Fin 9, 0 < r → r.val%2=0 → ∃ j : Fin 5, j ≠ 0 ∧ ev67 j=r) r hr er
  subst r
  exact tips68 hn med ht tree hj part (by decide) (by decide) leaves.ge

end LKS.Spider
```

### Lock68.lean

```lean
import Finish68
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {A : Finset (Fin n)}
set_option maxHeartbeats 4000000
variable {j q h : Fin 5} {F : Finset (Fin n)}
def fixed68 (G : SimpleGraph (Fin n)) (g : Fin 9 → Fin n) (h j : Fin 5)
    (B F : Finset (Fin n)) :=
  ∀ (p : Fin 5 → Fin 5) (b : Fin 4 → Fin n), Function.Injective p → p h=h → p j=j →
    Function.Injective b → (∀ i, b i ∈ univ.image (col67 g) ∪ F) →
    (∀ i t, near67 i t → G.Adj (b i) (row67 g (p t))) → B ⊆ univ.image b

theorem lock68 (ht : T.IsTree) (dg : ∀ i ∈ H, k ≤ G.degree i)
    (tree : Fork66 T p D E (ev67 h) (ev67 j)) (alt : Alt66 G H g)
    (big : Duo66 G H (univ.image g) (g (ev67 h)) (g (ev67 h)))
    (bad : ¬Nonempty (T.Copy G))
    (fl : F ⊆ Hᶜ) (cf : ∀ y ∈ F, zone62 G H y ⊆ base67 g)
    (bl : B ⊆ Hᶜ) (bz : ∀ y ∈ B, G.Adj (row67 g j) y ∧ ¬zone62 G H y ⊆ base67 g) :
    fixed68 G g h j B F := by
  obtain ⟨ai,_,ah,cl,im,_⟩ := shape67 alt
  intro π b pi p0 pj bi sub edge
  have hr (i) := ah (mem_image_of_mem (row67 g) (mem_univ i))
  have low (i) : b i ∉ H := by
    rcases mem_union.mp (sub i) with h|h
    · obtain ⟨t,_,e⟩ := mem_image.mp h
      rw [←e];exact cl _
    exact mem_compl.mp (fl h)
  obtain ⟨f,sp,e,s⟩ := path67 (ai.comp pi) bi (fun i => hr (π i)) low edge
  have keep {w} (m : w ∈ univ.image f) : w ∈ base67 g ∨ w ∈ univ.image b := by
    rcases mem_union.mp (s m) with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact .inl (mem_image_of_mem _ (mem_univ (π i)))
    exact .inr h
  have back {w} (h : w ∈ H) (m : w ∈ univ.image f) : w ∈ base67 g := by
    apply (keep m).resolve_right
    intro t
    obtain ⟨i,_,rfl⟩ := mem_image.mp t
    exact low _ h
  have eq : f (ev67 h)=g (ev67 h) := by simpa only [Function.comp_apply,p0,row67] using e h
  have save (i u) (o : Offer57 G H (univ.image g) (g (ev67 h)) i u) :
      Offer57 G H (univ.image f) (f (ev67 h)) i u := by
    have un : u ∉ base67 g := fun m => o.2.2.2.1 (im.symm ▸ mem_union_left _ m)
    rw [eq]
    refine ⟨o.1,?_,o.2.2.1,fun m => un (back o.2.2.1 m),o.2.2.2.2⟩
    intro m
    have : i ∈ F := by
      rcases keep m with t|t
      · exact (o.2.1 (by rw [im];exact mem_union_left _ t)).elim
      obtain ⟨r,_,w⟩ := mem_image.mp t
      have a := sub r
      rw [w] at a
      exact (mem_union.mp a).resolve_left fun v => o.2.1 (by rw [im];exact mem_union_right _ v)
    rcases o.2.2.2.2 with h|⟨_,h⟩
    · exact mem_compl.mp (fl this) (h.symm ▸ o.2.2.1)
    exact un (cf _ this (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,o.2.2.1⟩))
  intro y t
  by_contra yo
  obtain ⟨zy,ex⟩ := bz _ t
  obtain ⟨w,m,wo⟩ := not_subset.mp ex
  obtain ⟨yw,wh⟩ := mem_inter.mp m
  have yf : y ∉ univ.image f := fun h => mem_compl.mp (bl t) (ah ((keep h).resolve_right yo))
  have z : f (ev67 j) = row67 g j := by simpa only [Function.comp_apply,pj] using e j
  have live : Live66 G H (univ.image f) (f (ev67 j)) :=
    ⟨y,w,z.symm ▸ zy,yf,wh,fun h => wo (back wh h),.inr ⟨mem_compl.mp (bl t),
      (G.mem_neighborFinset _ _).mp yw⟩⟩
  obtain ⟨i,r,u,v,a,d,h,k⟩ := big
  exact bad (attach66 ht dg tree sp (show f (ev67 0) ∈ H by rw [e];exact hr _)
    (show f (ev67 4) ∈ H by rw [e];exact hr _) (share66 (duo66 (save i u a) (save r v d) h k) live))

omit [DecidableRel G.Adj] in
theorem lack68 (alt : Alt66 G H g) (fix : fixed68 G g h j B F) (m : y ∈ F)
    (o : y ∉ univ.image g) (e : ∀ t, t ≠ q → G.Adj y (row67 g t))
    (d : Disjoint F B) (bi : i ∈ B) :
    ∃ k, col67 g k=i ∧ near67 k q := by
  classical
  obtain ⟨_,ci,_,_,_,ed⟩ := shape67 alt
  have old := fix id (col67 g) Function.injective_id rfl rfl ci
    (fun t => mem_union_left _ (mem_image_of_mem _ (mem_univ t))) ed
  obtain ⟨k,_,rfl⟩ := mem_image.mp (old bi)
  refine ⟨k,rfl,?_⟩
  by_contra no
  have yn (t) : y ≠ col67 g t := fun h => o (h.symm ▸ mem_image_of_mem _ (mem_univ (od67 t)))
  let b := fun t => if t=k then y else col67 g t
  have inj : Function.Injective b := by
    intro a r h
    unfold b at h
    split at h <;> split at h
    · exact ‹a=k›.trans ‹r=k›.symm
    · exact (yn _ h).elim
    · exact (yn _ h.symm).elim
    exact ci h
  have sub (a) : b a ∈ univ.image (col67 g) ∪ F := by
    unfold b;split
    · exact mem_union_right _ m
    exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have link (a t) (u : near67 a t) : G.Adj (b a) (row67 g t) := by
    unfold b;split
    · subst a;exact e t (fun h => no (h ▸ u))
    exact ed a t u
  obtain ⟨a,_,h⟩ := mem_image.mp (fix id b Function.injective_id rfl rfl inj sub link bi)
  unfold b at h
  split at h
  · exact disjoint_left.mp d m (h.symm ▸ bi)
  exact ‹a ≠ k› (ci h)

theorem omit68 (alt : Alt66 G H g) (fix : fixed68 G g h j B F) (c : 2 ≤ B.card)
    (d : Disjoint F B) (my : y ∈ F) (oy : y ∉ univ.image g)
    (sub : zone62 G H y ⊆ base67 g) (deg : 4 ≤ degIn G H y) :
    ∃ q, ¬G.Adj y (row67 g q) ∧ (∀ t, t ≠ q → G.Adj y (row67 g t)) ∧
    ∀ i ∈ B, ∃ k, col67 g k=i ∧ near67 k q := by
  classical
  obtain ⟨ai,_,_,_,_,_⟩ := shape67 alt
  have ex : ∃ q, ¬G.Adj y (row67 g q) := by
    by_contra! all
    exact (few67 alt c (fun _ => lack68 (q:=0) alt fix my oy (fun i _ => all i) d)).2.1 rfl
  obtain ⟨q,no⟩ := ex
  have mem (i) : row67 g i ∈ base67 g := mem_image_of_mem (row67 g) (mem_univ i)
  have eq : zone62 G H y=(base67 g).erase (row67 g q) := by
    apply eq_of_subset_of_card_le
    · intro i m
      exact mem_erase.mpr ⟨fun e => no ((G.mem_neighborFinset _ _).mp
        (mem_inter.mp (e ▸ m : row67 g q ∈ zone62 G H y)).1),sub m⟩
    rw [card_erase_of_mem (mem q)]
    unfold base67
    rw [card_image_of_injective _ ai,card_univ,Fintype.card_fin]
    exact deg
  have h (t) (n : t ≠ q) : G.Adj y (row67 g t) := by
    have m : row67 g t ∈ zone62 G H y := eq.symm ▸ mem_erase.mpr ⟨ai.ne n,mem t⟩
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
  exact ⟨q,no,h,fun _ => lack68 alt fix my oy h d⟩


end LKS.Spider
```

### Turn68.lean

```lean
import Lock68
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {A : Finset (Fin n)}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 6000
theorem turn68 (h j q r : Fin 5)
    (val : ((h=1 ∧ j=2) ∨ (h=1 ∧ j=3) ∨ (h=2 ∧ j=1) ∨ (h=3 ∧ j=1) ∨ (h=2 ∧ j=3) ∨ (h=3 ∧ j=2)) ∧ (h ≠ q ∨ r ≠ 4 ∨ h=2 ∨ j=2) ∧ q ≠ 0 ∧ q ≠ 4 ∧ j ≠ q ∧ r.val ≠ q.val ∧ r.val+1 ≠ q.val) :
    ∃ (a : Fin 5 → Fin 5) (b : Fin 4 → Fin 6) (k : Fin 4),
    (∀ s t, a s=a t → s=t) ∧ a h=h ∧ a j=j ∧ (∀ s t, b s=b t → s=t) ∧
    (q=k.castSucc ∨ q=k.succ) ∧ (∀ s, (b s).val ≠ k.val) ∧
    (∀ i, b i=5 → r=4) ∧
    ∀ (i : Fin 4) (t : Fin 5), (t=i.castSucc ∨ t=i.succ) →
      (b i=4 → a t ≠ q) ∧ (b i=5 → a t=q ∨ a t=j) ∧
      ∀ m : Fin 4, (b i).val=m.val →
       (a t=m.castSucc ∨ a t=m.succ) ∨
       ((q=m.castSucc ∨ q=m.succ) ∧ a t=j) ∨
       (r.val=m.val ∧ (a t=q ∨ a t=j)) := by
  rcases val with ⟨t,e,v⟩
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases q <;> fin_cases r
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 2 else if t=2 then 4 else 3),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 3 else if t=2 then 2 else 4),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 5 else if t=2 then 2 else 3),1,by decide⟩
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 4 else if t=1 then 1 else if t=2 then 0 else 3),2,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 4 else if t=2 then 1 else 3),2,by decide⟩
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 5 else 3),2,by decide⟩
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 2 else if t=2 then 4 else 3),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 4 else if t=3 then 3 else 2),(fun t => if t=0 then 0 else if t=1 then 3 else if t=2 then 4 else 2),1,by decide⟩
  · exact absurd e (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 4 else if t=1 then 0 else if t=2 then 1 else 3),2,by decide⟩
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 3 else 4),2,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 5 else 3),2,by decide⟩
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 4 else if t=1 then 0 else if t=2 then 2 else 3),1,by decide⟩
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 3 else 4),2,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 5 else if t=2 then 2 else 3),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 4 else 3),(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 4 else 3),2,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 4 else if t=2 then 1 else 3),2,by decide⟩
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 4 else 3),(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 4 else 3),2,by decide⟩
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 4 else if t=1 then 0 else if t=2 then 2 else 3),1,by decide⟩
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 3 else 4),2,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 5 else if t=2 then 2 else 3),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 2 else if t=1 then 1 else if t=2 then 0 else if t=3 then 3 else 4),(fun t => if t=0 then 1 else if t=1 then 4 else if t=2 then 0 else 3),2,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 4 else if t=2 then 1 else 3),2,by decide⟩
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd e (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 2 else if t=2 then 4 else 3),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 1 else if t=1 then 0 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 4 else if t=2 then 2 else 3),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 1 else if t=1 then 0 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 4 else if t=2 then 2 else 3),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 4 else if t=1 then 0 else if t=2 then 1 else 3),2,by decide⟩
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 3 else 4),2,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 5 else 3),2,by decide⟩
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 2 else if t=2 then 4 else 3),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 3 else if t=2 then 2 else 4),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 5 else if t=2 then 2 else 3),1,by decide⟩
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 4 else if t=1 then 1 else if t=2 then 0 else 3),2,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 4 else if t=2 then 1 else 3),2,by decide⟩
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 5 else 3),2,by decide⟩
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)
  · exact absurd v (by decide)

end LKS.Spider
```

### Pivot68.lean

```lean
import Lock68
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {A : Finset (Fin n)}
set_option maxHeartbeats 950000

variable {h j q : Fin 5} {F : Finset (Fin n)}
def Interior68 (h j : Fin 5) :=
  ((h=1 ∧ j=2) ∨ (h=1 ∧ j=3) ∨ (h=2 ∧ j=1) ∨ (h=3 ∧ j=1) ∨ (h=2 ∧ j=3) ∨ (h=3 ∧ j=2))

theorem swap68 (ht : T.IsTree) (dg : ∀ i ∈ H, k ≤ G.degree i)
    (tree : Fork66 T p D E (ev67 h) (ev67 j)) (alt : Alt66 G H g)
    (big : Duo66 G H (univ.image g) (row67 g h) (row67 g h))
    (inner : Interior68 h j) (bad : ¬Nonempty (T.Copy G))
    (cf : zone62 G H y ⊆ base67 g) (yl : y ∉ H) (yo : y ∉ univ.image g) (yz : G.Adj y (row67 g j))
    (side : q=1 ∨ q=3)
    (ey : ∀ t, t ≠ q → G.Adj y (row67 g t))
    (ex : ∀ i, near67 i q → ¬zone62 G H (col67 g i) ⊆ base67 g) : False := by
  obtain ⟨ai,ci,ah,cl,im,ed⟩ := shape67 alt
  obtain ⟨d,r,dh,dj,dq,nq,only⟩ :
      ∃ (d : Fin 5) (r : Fin 4), h ≠ d ∧ j ≠ d ∧ d ≠ q ∧ near67 r q ∧
        ∀ i, near67 i d → i=r := by
    have ok : h ≠ 0 ∧ j ≠ 0 ∧ h ≠ 4 ∧ j ≠ 4 := by
      unfold Interior68 at inner
      rcases inner with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    rcases side with rfl|rfl
    · exact ⟨0,0,ok.1,ok.2.1,by decide,.inr rfl,by unfold near67;decide⟩
    exact ⟨4,3,ok.2.2.1,ok.2.2.2,by decide,.inl rfl,by unfold near67;decide⟩
  obtain ⟨v,m,vo⟩ := not_subset.mp (ex r nq)
  obtain ⟨e,vh⟩ := mem_inter.mp m
  have hr (i) := ah (mem_image_of_mem (row67 g) (mem_univ i))
  have vn (i) : v ≠ row67 g i := fun t => vo (mem_image.mpr ⟨i,mem_univ _,t.symm⟩)
  let a (i : Fin 5) := if i=d then v else row67 g i
  have inj : Function.Injective a := by
    intro i t h
    unfold a at h
    split at h <;> split at h
    · exact ‹i=d›.trans ‹t=d›.symm
    · exact (vn _ h).elim
    · exact (vn _ h.symm).elim
    exact ai h
  have ha (i) : a i ∈ H := by unfold a;split;exact vh;exact hr _
  have edges (i t) (b : near67 i t) : G.Adj (col67 g i) (a t) := by
    unfold a;split
    · subst t;rw [only i b];exact (G.mem_neighborFinset _ _).mp e
    exact ed i t b
  obtain ⟨f,sp,fe,sub⟩ := path67 inj ci ha cl edges
  have free {w} (o : w ∉ univ.image g) (wne : w ≠ v) : w ∉ univ.image f := by
    intro hit
    apply o
    rw [im]
    rcases mem_union.mp (sub hit) with t|t
    · obtain ⟨i,_,rfl⟩ := mem_image.mp t
      unfold a at wne ⊢
      by_cases p : i=d
      · rw [if_pos p] at wne;exact (wne rfl).elim
      rw [if_neg p];exact mem_union_left _ (mem_image_of_mem (row67 g) (mem_univ i))
    exact mem_union_right _ t
  have nd : row67 g d ∉ univ.image f := by
    intro hit
    rcases mem_union.mp (sub hit) with t|t
    · obtain ⟨i,_,w⟩ := mem_image.mp t
      unfold a at w
      split at w
      · exact vn d w
      exact ‹i ≠ d› (ai w)
    obtain ⟨i,_,w⟩ := mem_image.mp t
    exact cl i (w.symm ▸ hr d)
  have old (i) (hi : i ≠ d) : f (ev67 i)=row67 g i := by rw [fe];exact if_neg hi
  have yd : Offer57 G H (univ.image f) (f (ev67 j)) y (row67 g d) :=
    ⟨by rw [old j dj];exact yz.symm,free yo (fun a => yl (a.symm ▸ vh)),hr d,nd,.inr ⟨yl,ey d dq⟩⟩
  have go (i u) (m : Offer57 G H (univ.image g) (row67 g h) i u) (ne : u ≠ v) : False := by
    have io : i ≠ v := by
      intro a
      rcases m.2.2.2.2 with rfl|b
      · exact ne a
      exact b.1 (a.symm ▸ vh)
    have ix : i ≠ y := by
      rintro rfl
      rcases m.2.2.2.2 with t|t
      · exact yl (t.symm ▸ m.2.2.1)
      exact m.2.2.2.1 (im.symm ▸ mem_union_left _ (cf (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr t.2,m.2.2.1⟩)))
    have ud : u ≠ row67 g d := fun t => m.2.2.2.1 (t.symm ▸ mem_image_of_mem g (mem_univ (ev67 d)))
    have mx : Offer57 G H (univ.image f) (f (ev67 h)) i u :=
      ⟨by rw [old h dh];exact m.1,free m.2.1 io,m.2.2.1,free m.2.2.2.1 ne,m.2.2.2.2⟩
    exact bad (attach66 ht dg tree sp (show f (ev67 0) ∈ H by rw [fe];exact ha _)
      (show f (ev67 4) ∈ H by rw [fe];exact ha _) (duo66 mx yd ix ud))
  obtain ⟨i,t,u,w,o,p,_,ne⟩ := big
  by_cases z : u=v
  · exact go t w p (fun e => ne (z.trans e.symm))
  exact go i u o z

end LKS.Spider
```

### Inner68.lean

```lean
import Pivot68
import Turn68
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {A : Finset (Fin n)}
set_option maxHeartbeats 4000000
variable {h j q : Fin 5} {F : Finset (Fin n)}
omit [DecidableRel G.Adj] in
theorem last68 (alt : Alt66 G H g) (fix : fixed68 G g h j B F) (hj : Interior68 h j) (central : q=2)
    (qj : j ≠ q) (lo : q ≠ 0) (hi : q ≠ 4)
    (req : ∀ i, near67 i q → col67 g i ∈ B)
    (bz : ∀ t ∈ B, G.Adj t (row67 g j))
    (d : Disjoint F B) (my : y ∈ F) (mw : w ∈ F)
    (oy : y ∉ univ.image g) (ny : ¬ G.Adj y (row67 g q))
    (ey : ∀ t, t ≠ q → G.Adj y (row67 g t))
    (wc : G.Adj w (row67 g q)) (wz : G.Adj w (row67 g j)) : False := by
  obtain ⟨_,ci,_,_,_,ed⟩ := shape67 alt
  obtain ⟨r,hr⟩ : ∃ r : Fin 5, ∀ i : Fin 4, r.val=i.val ↔ col67 g i=w := by
    by_cases a : ∃ i, col67 g i=w
    · obtain ⟨i,rfl⟩ := a
      exact ⟨i.castSucc,fun t => ⟨fun h => congrArg _ (Fin.ext h).symm,fun h =>
        congrArg Fin.val (ci h).symm⟩⟩
    exact ⟨4,fun i => ⟨fun h => by omega,fun h => (a ⟨i,h⟩).elim⟩⟩
  have away (i) (m : near67 i q) : r.val ≠ i.val := fun h =>
    disjoint_left.mp d mw ((hr i).mp h ▸ req i m)
  have rr : r.val ≠ q.val ∧ r.val+1 ≠ q.val := by
    constructor
    · intro e
      exact away ⟨r.val,by omega⟩ (.inl (Fin.ext (by simp;omega))) rfl
    intro e
    exact away ⟨r.val,by omega⟩ (.inr (Fin.ext (by simp;omega))) rfl
  obtain ⟨a,b,k,ai,a0,aj,bi,kk,miss,nw,ok⟩ := turn68 h j q r ⟨hj,by by_cases e : h=q; exact .inr (.inr (.inl (e.trans central))); exact .inl e,lo,hi,qj,rr⟩
  let f (t : Fin 6) := if h : t.val < 4 then col67 g ⟨t.val,h⟩ else if t=4 then y else w
  have old (i : Fin 4) : col67 g i ≠ y := fun e => oy (e ▸ mem_image_of_mem g (mem_univ (od67 i)))
  have ew : y ≠ w := fun e => ny (e.symm ▸ wc)
  have none (i) (h : b i=5) (s) : col67 g s ≠ w := by
    intro t
    have := (hr s).mpr t
    have := nw i h
    omega
  have typ (i) : (∃ s : Fin 4, (b i).val=s.val ∧ f (b i)=col67 g s) ∨
      (b i=4 ∧ f (b i)=y) ∨ (b i=5 ∧ f (b i)=w) := by
    by_cases h : (b i).val < 4
    · exact .inl ⟨⟨_,h⟩,rfl,dif_pos h⟩
    rcases (by omega : b i=4 ∨ b i=5) with a|a
    · exact .inr (.inl ⟨a,by rw [a];rfl⟩)
    exact .inr (.inr ⟨a,by rw [a];rfl⟩)
  have inj : Function.Injective (f ∘ b) := by
    intro s t e
    simp only [Function.comp_apply] at e
    rcases typ s with ⟨i,m,h⟩|⟨m,h⟩|⟨m,h⟩ <;>
      rcases typ t with ⟨u,o,p⟩|⟨o,p⟩|⟨o,p⟩ <;> rw [h,p] at e
    · have := ci e;apply bi;omega
    · exact (old _ e).elim
    · exact (none t o _ e).elim
    · exact (old _ e.symm).elim
    · exact bi _ _ (m.trans o.symm)
    · exact (ew e).elim
    · exact (none s m _ e.symm).elim
    · exact (ew e.symm).elim
    exact bi _ _ (m.trans o.symm)
  have sub (i) : f (b i) ∈ univ.image (col67 g) ∪ F := by
    rcases typ i with ⟨s,_,h⟩|⟨_,h⟩|⟨_,h⟩ <;> rw [h]
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    · exact mem_union_right _ my
    exact mem_union_right _ mw
  have link (i t) (m : near67 i t) : G.Adj (f (b i)) (row67 g (a t)) := by
    obtain ⟨l,u,o⟩ := ok i t m
    rcases typ i with ⟨s,e,h⟩|⟨e,h⟩|⟨e,h⟩ <;> rw [h]
    · rcases o s e with v|⟨v,tj⟩|⟨v,tj⟩
      · exact ed _ _ v
      · rw [tj];exact bz _ (req s v)
      rw [(hr s).mp v];rcases tj with f|f <;> rw [f] <;> assumption
    · exact ey _ (l e)
    rcases u e with t|t <;> rw [t] <;> assumption
  obtain ⟨i,_,e⟩ := mem_image.mp (fix a (f ∘ b) ai a0 aj inj sub link (req k kk))
  simp only [Function.comp_apply] at e
  rcases typ i with ⟨s,m,h⟩|⟨_,h⟩|⟨_,h⟩ <;> rw [h] at e
  · exact miss i (m.trans (congrArg Fin.val (ci e)))
  · exact old _ e.symm
  exact disjoint_left.mp d mw (e.symm ▸ req k kk)

theorem bill68 (mi : IsMinimal T G) (eq : H=high G k) (alt : Alt66 G H g)
    (hj : Interior68 h j) (ht : T.IsTree) (tree : Fork66 T p D E (ev67 h) (ev67 j))
    (big : Duo66 G H (univ.image g) (row67 g h) (row67 g h)) (no : ¬ Live66 G H (univ.image g) (row67 g j))
    (dg : 14 ≤ G.degree (row67 g j))
    (lock : ∀ F B : Finset (Fin n), F ⊆ Hᶜ → (∀ y ∈ F, zone62 G H y ⊆ base67 g) →
      B ⊆ Hᶜ → (∀ y ∈ B, G.Adj (row67 g j) y ∧ ¬zone62 G H y ⊆ base67 g) → fixed68 G g h j B F) :
    price67 G H (row67 g j) ∧ 2*H.card ≤ n+2 ∧
    6+(2*H.card-n) ≤ degIn G H (row67 g j)+4 ∧
    ∃ B ⊆ univ.image (col67 g), 6+(2*H.card-n) ≤ degIn G H (row67 g j)+B.card ∧
      ∀ y ∈ B, G.Adj (row67 g j) y ∧ ¬zone62 G H y ⊆ base67 g := by
  classical
  let z := row67 g j
  let P := univ.image g
  let R := G.neighborFinset z ∩ Hᶜ
  let F := R.filter fun y => zone62 G H y ⊆ base67 g
  let B := R \ F
  have fr : F ⊆ R := filter_subset _ _
  have fl : F ⊆ Hᶜ := fr.trans inter_subset_right
  have cf (y) (m : y ∈ F) := (mem_filter.mp m).2
  have bz (y) (m : y ∈ B) : G.Adj z y ∧ ¬zone62 G H y ⊆ base67 g := by
    obtain ⟨h,t⟩ := mem_sdiff.mp m
    exact ⟨(G.mem_neighborFinset _ _).mp (mem_inter.mp h).1,fun e => t (mem_filter.mpr ⟨h,e⟩)⟩
  have fix := lock F B fl cf (sdiff_subset.trans inter_subset_right) bz
  have dis : Disjoint F B := disjoint_left.mpr fun _ m h => (mem_sdiff.mp h).2 m
  obtain ⟨_,ci,ah,cl,im,ed⟩ := shape67 alt
  have sub (x) (m : x ∈ P) (xh : x ∈ H) : x ∈ base67 g := by
    apply (mem_union.mp (im ▸ m : x ∈ base67 g ∪ univ.image (col67 g))).resolve_right
    intro q
    obtain ⟨t,_,rfl⟩ := mem_image.mp q
    exact cl t xh
  have cz : zone62 G H z ⊆ base67 g := by
    intro u h
    obtain ⟨m,t⟩ := mem_inter.mp h
    exact sub u (Classical.byContradiction fun o =>
      no ⟨u,u,(G.mem_neighborFinset _ _).mp m,o,t,o,.inl rfl⟩) t
  obtain ⟨small,cover⟩ := frame67 mi eq alt fl cf (j:=j) cz
  have mem : z ∈ P := mem_image_of_mem _ (mem_univ (ev67 j))
  obtain ⟨dh,dl,free,all⟩ := wall66 alt (ah (mem_image_of_mem _ (mem_univ j))) mem dg no
  have old := fix id (col67 g) Function.injective_id rfl rfl ci
    (fun t => mem_union_left _ (mem_image_of_mem _ (mem_univ t))) ed
  have bc := card_le_card old
  rw [card_image_of_injective _ ci,card_univ,Fintype.card_fin] at bc
  have mass : B.card+F.card=degIn G Hᶜ z := card_sdiff_add_card_eq_card fr
  have split := Nine.splitDegree G H z
  unfold z at split mass
  have c : 2 ≤ B.card := by omega
  refine ⟨?_,by omega,by omega,B,old,by omega,bz⟩
  let Y := G.neighborFinset z ∩ Pᶜ
  have yf (y) (m : y ∈ Y) : y ∈ F := by
    obtain ⟨e,o⟩ := mem_inter.mp m
    obtain ⟨l,h⟩ := all y (mem_compl.mp o) ((G.mem_neighborFinset _ _).mp e)
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨e,l⟩,fun _ a =>
      sub _ (mem_inter.mp (h a)).1 (mem_inter.mp (h a)).2⟩
  have out (y) (m : y ∈ Y) : y ∉ univ.image g := mem_compl.mp (mem_inter.mp m).2
  have adj (y) (m : y ∈ F) : G.Adj y (row67 g j) :=
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp (fr m)).1).symm
  have t3 (y) (m : y ∈ Y) : degIn G H y ≤ 3 := by
    by_contra! h
    obtain ⟨q,ny,ay,l⟩ := omit68 alt fix c dis (yf y m) (out y m) (cf _ (yf y m)) h
    obtain ⟨two,lo,hi,_⟩ := few67 alt c l
    obtain ⟨w,mw,wc⟩ := cover (by omega) q
    by_cases central : q=2
    case neg =>
      have deg (i) (h : i ∈ H) : k ≤ G.degree i := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
      exact swap68 ht deg tree alt big hj mi.1.2.2 (cf _ (yf y m)) (mem_compl.mp (fl (yf y m)))
        (out y m) (adj y (yf y m)) (by omega) ay (fun i e => (bz _ (req67 c l i e)).2)
    exact last68 (q:=q) alt fix hj central (fun e => ny (e ▸ adj y (yf y m))) lo hi (req67 c l)
      (fun t a => (bz t a).1.symm) dis (yf y m) mw (out y m) ny ay wc (adj w mw)
  have yy : 6 ≤ Y.card := free
  refine ⟨yy.trans (card_le_card ?_),yy.trans (card_le_card ?_)⟩
  · intro y m
    exact mem_inter.mpr ⟨(mem_inter.mp m).1,mem_filter.mpr ⟨fl (yf y m),(t3 y m).trans (by decide)⟩⟩
  intro y m
  exact mem_inter.mpr ⟨(mem_inter.mp m).1,mem_filter.mpr ⟨fl (yf y m),t3 y m⟩⟩

theorem inside68 (mi : IsMinimal T G) (ht : T.IsTree) (eq : H=high G k) (size : k=14)
    (tree : Fork66 T p D E (ev67 h) (ev67 j)) (hj : Interior68 h j)
    (alt : Alt66 G H g) (big : Duo66 G H (univ.image g) (row67 g h) (row67 g h)) :
    row67 g j ∈ banned68 G H := by
  have dg (i) (m : i ∈ H) : k ≤ G.degree i := (mem_filter.mp (eq ▸ m : i ∈ high G k)).2
  have zh := (shape67 alt).2.2.1 (mem_image_of_mem (row67 g) (mem_univ j))
  have zm : row67 g j ∈ univ.image g := mem_image_of_mem _ (mem_univ _)
  have dead : ¬Live66 G H (univ.image g) (row67 g j) :=
    fun m => mi.1.2.2 (split66 ht dg tree alt big m)
  have deg : 14 ≤ G.degree (row67 g j) := size ▸ dg _ zh
  have bill := bill68 mi eq alt hj ht tree big dead deg (fun _ _ => lock68 ht dg tree alt big mi.1.2.2)
  exact mem_filter.mpr ⟨zh,(wall66 alt zh zm deg dead).1,bill.1.2⟩

end LKS.Spider
```

### Shift68.lean

```lean
import Inner68
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {A : Finset (Fin n)}
set_option maxHeartbeats 4000000

omit [DecidableRel G.Adj] in
theorem alternate68 {a : Fin 5 → Fin n} {b : Fin 4 → Fin n}
    (ai : Function.Injective a) (bi : Function.Injective b)
    (ah : ∀ i, a i ∈ H) (bl : ∀ i, b i ∉ H)
    (e : ∀ i j, near67 i j → G.Adj (b i) (a j)) :
    ∃ f, Alt66 G H f ∧ (∀ i, row67 f i=a i) ∧
      univ.image f ⊆ univ.image a ∪ univ.image b := by
  obtain ⟨f,sp,fe,sub⟩ := path67 ai bi ah bl e
  have hi (i) : f (ev67 i) ∈ H := fe i |>.symm ▸ ah i
  refine ⟨f,⟨⟨sp.1,?_⟩,hi 0,hi 3,hi 4,?_⟩,fe,sub⟩
  · intro i l
    refine ⟨sp.2 i l,?_⟩
    have z : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl (hi 0)
    · exact .inr (hi 1)
    · exact .inl (hi 1)
    · exact .inr (hi 2)
    · exact .inl (hi 2)
    · exact .inr (hi 3)
    · exact .inl (hi 3)
    · exact .inr (hi 4)
  · apply le_trans _ (show (univ.image a).card ≤ 5 from card_image_le.trans (by simp))
    apply card_le_card
    intro z m
    obtain ⟨o,h⟩ := mem_inter.mp m
    apply (mem_union.mp (sub o)).resolve_right
    intro t
    obtain ⟨i,_,rfl⟩ := mem_image.mp t
    exact bl i h

variable {j : Fin 5}
theorem shift68 (mi : IsMinimal T G) (ht : T.IsTree) (eq : H=high G k) (size : k=14)
    (tree : Fork66 T p D E 2 (ev67 j)) (jj : j=2 ∨ j=3)
    (alt : Alt66 G H g) (out : ∀ t ∈ base67 g, t ∉ banned68 G H)
    (yl : y ∉ H) (yo : y ∉ univ.image g) (xy : G.Adj y (g 0))
    (vh : v ∈ H) (yv : G.Adj y v)
    (usable : v=row67 g 2 ∨ v=row67 g 4 ∨ v ∉ base67 g)
    (big : Duo66 G H (insert y (insert v (univ.image g))) (g 0) (g 0)) : False := by
  classical
  obtain ⟨ai,ci,ah,cl,im,ed⟩ := shape67 alt
  have hr (i) := ah (mem_image_of_mem (row67 g) (mem_univ i))
  have fresh (i) : y ≠ col67 g i := fun e => yo (e.symm ▸ mem_image_of_mem g (mem_univ (od67 i)))
  obtain ⟨a,b,inj,bin,ha,lb,ea,a1,aj,sa,sb⟩ :
    ∃ (a : Fin 5 → Fin n) (b : Fin 4 → Fin n), Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ H) ∧ (∀ i, b i ∉ H) ∧ (∀ i t, near67 i t → G.Adj (b i) (a t)) ∧
      a 1=g 0 ∧ a j ∈ base67 g ∧ (∀ i, a i ∈ insert v (base67 g)) ∧
      (∀ i, b i ∈ insert y (univ.image (col67 g))) := by
    by_cases two : v=row67 g 2
    · let π : Fin 5 → Fin 5 := fun i => if i=0 then 1 else if i=1 then 0 else i
      let b (i : Fin 4) := if i=1 then y else col67 g i
      refine ⟨row67 g ∘ π,b,ai.comp (by unfold Function.Injective π;decide),?_,fun i => hr _,?_,?_,
        rfl,mem_image_of_mem _ (mem_univ _),fun i => mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)),?_⟩
      · intro i t h
        unfold b at h;split_ifs at h <;> first | exact ci h | grind
      · intro i;unfold b;split;exact yl;exact cl _
      · intro i t h
        simp only [Function.comp_apply,b]
        split
        next e =>
          subst i
          rcases h with rfl|rfl
          · exact xy
          · exact two ▸ yv
        next e =>
          apply ed
          exact (by unfold π near67;decide : ∀ i : Fin 4, ∀ t, i ≠ 1 → near67 i t → near67 i (π t)) i t e h
      · intro i;unfold b;split;exact mem_insert_self _ _;exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
    have vn (t : Fin 5) (l : t.val<4) : v ≠ row67 g t := by
      rcases usable with z|z|z
      · exact (two z).elim
      · exact z ▸ ai.ne (show (4 : Fin 5) ≠ t by omega)
      · exact fun h => z (mem_image.mpr ⟨t,mem_univ _,h.symm⟩)
    let a (i : Fin 5) := if i=0 then v else row67 g (i-1)
    let b (i : Fin 4) := if i=0 then y else col67 g (i-1)
    have low : ∀ i : Fin 5, i ≠ 0 → (i-1).val<4 := by decide
    have i5 : ∀ i t : Fin 5, i-1=t-1 → i=t := by decide
    have i4 : ∀ i t : Fin 4, i-1=t-1 → i=t := by decide
    refine ⟨a,b,?_,?_,?_,?_,?_,rfl,?_,?_,?_⟩
    · intro i t h
      unfold a at h;split at h <;> split at h
      · exact ‹i=0›.trans ‹t=0›.symm
      · exact (vn _ (low t ‹t ≠ 0›) h).elim
      · exact (vn _ (low i ‹i ≠ 0›) h.symm).elim
      exact i5 _ _ (ai h)
    · intro i t h
      unfold b at h;split at h <;> split at h
      · exact ‹i=0›.trans ‹t=0›.symm
      · exact (fresh _ h).elim
      · exact (fresh _ h.symm).elim
      exact i4 _ _ (ci h)
    · intro i;unfold a;split;exact vh;exact hr _
    · intro i;unfold b;split;exact yl;exact cl _
    · intro i t h
      by_cases e : i=0
      · subst i;rcases h with rfl|rfl;exact yv;exact xy
      have f := (by unfold near67;decide :
        ∀ (i : Fin 4) t, i ≠ 0 → near67 i t → t ≠ 0 ∧ near67 (i-1) (t-1)) i t e h
      unfold a b
      rw [if_neg e,if_neg f.1];exact ed _ _ f.2
    · unfold a;rw [if_neg (show j ≠ 0 by omega)];exact mem_image_of_mem _ (mem_univ _)
    · intro i;unfold a;split;exact mem_insert_self _ _;exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
    · intro i;unfold b;split;exact mem_insert_self _ _;exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  obtain ⟨f,fa,fe,sub⟩ := alternate68 inj bin ha lb ea
  have avoid (w) (o : w ∉ insert y (insert v (univ.image g))) : w ∉ univ.image f := by
    intro m
    apply o
    rw [im]
    rcases mem_union.mp (sub m) with t|t
    · obtain ⟨i,_,rfl⟩ := mem_image.mp t
      rcases mem_insert.mp (sa i) with h|h
      · exact mem_insert_of_mem (mem_insert.mpr (.inl h))
      exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ h))
    obtain ⟨i,_,rfl⟩ := mem_image.mp t
    rcases mem_insert.mp (sb i) with h|h
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ h))
  have keep (i w) (t : Offer57 G H (insert y (insert v (univ.image g))) (g 0) i w) :
      Offer57 G H (univ.image f) (row67 f 1) i w :=
    ⟨by rw [fe,a1];exact t.1,avoid _ t.2.1,t.2.2.1,avoid _ t.2.2.2.1,t.2.2.2.2⟩
  obtain ⟨i,t,w,z,r,s,d,l⟩ := big
  have hi : Interior68 1 j := by rcases jj with rfl|rfl <;> unfold Interior68 <;> decide
  exact out _ ((fe j).symm ▸ aj : row67 f j ∈ base67 g) (inside68 mi ht eq size tree hi fa
    (duo66 (keep i w r) (keep t z s) d l))

end LKS.Spider
```

### Fence68.lean

```lean
import Shift68
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {A : Finset (Fin n)}
set_option maxHeartbeats 4000000

theorem fence68 (mi : IsMinimal T G) (ht : T.IsTree) (eq : H=high G k) (size : k=14)
    {j : Fin 5} (tree : Fork66 T p D E 2 (ev67 j)) (jj : j=2 ∨ j=3)
    (alt : Alt66 G H g) (out : ∀ t ∈ base67 g, t ∉ banned68 G H)
    (one : Offer57 G H (univ.image g) (g 0) i u)
    (two : Offer57 G H (univ.image g) (g 0) r w) (ne : i ≠ r) (nw : u ≠ w)
    (yl : y ∉ H) (yo : y ∉ univ.image g) (xy : G.Adj y (g 0))
    (iy : i ≠ y) (ry : r ≠ y) :
    zone62 G H y ⊆ {row67 g 0,row67 g 1,row67 g 3,u,w} := by
  intro t m
  obtain ⟨e,h⟩ := mem_inter.mp m
  by_contra o
  simp only [mem_insert,mem_singleton,not_or] at o
  have useT : t=row67 g 2 ∨ t=row67 g 4 ∨ t ∉ base67 g := by
    by_contra! b
    obtain ⟨l,_,a⟩ := mem_image.mp b.2.2
    fin_cases l
    · exact o.1 a.symm
    · exact o.2.1 a.symm
    · exact b.1 a.symm
    · exact o.2.2.1 a.symm
    exact b.2.1 a.symm
  have save (a b) (p : Offer57 G H (univ.image g) (g 0) a b) (d : a ≠ y) (bt : t ≠ b) :
      Offer57 G H (insert y (insert t (univ.image g))) (g 0) a b := by
    have at' : a ≠ t := by
      intro q
      rcases p.2.2.2.2 with z|z
      · exact bt (q.symm.trans z)
      exact z.1 (q.symm ▸ h)
    refine ⟨p.1,?_,p.2.2.1,?_,p.2.2.2.2⟩
    · simp only [mem_insert,not_or]; exact ⟨d,at',p.2.1⟩
    simp only [mem_insert,not_or]
    exact ⟨fun a => yl (a ▸ p.2.2.1),bt.symm,p.2.2.2.1⟩
  exact shift68 mi ht eq size tree jj alt out yl yo xy h ((G.mem_neighborFinset _ _).mp e)
    useT (duo66 (save _ _ one iy o.2.2.2.1) (save _ _ two ry o.2.2.2.2) ne nw)

theorem residual68 (mi : IsMinimal T G) (ht : T.IsTree) (eq : H=high G k) (size : k=14)
    {j : Fin 5} (tree : Fork66 T p D E 2 (ev67 j)) (jj : j=2 ∨ j=3)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card) :
    ∃ g, Alt66 G H g ∧ (∀ t ∈ base67 g, t ∉ banned68 G H) ∧
      Duo66 G H (univ.image g) (g 0) (g 0) ∧
      ¬Duo66 G H (univ.image g) (g 2) (g 2) ∧
      ∀ i u r w, Offer57 G H (univ.image g) (g 0) i u →
      Offer57 G H (univ.image g) (g 0) r w → i ≠ r → u ≠ w →
      ∀ y ∉ H, y ∉ univ.image g → G.Adj y (g 0) → i ≠ y → r ≠ y →
        zone62 G H y ⊆ {row67 g 0,row67 g 1,row67 g 3,u,w} := by
  obtain ⟨g,a,o,b⟩ := extract68 mi ht (size ▸ eq : H=high G 14) size part seven bal many
    (show banned68 G H ⊆ H from filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
  have outside (t) (m : t ∈ base67 g) := o t ((shape67 a).2.2.2.2.1.symm ▸ mem_union_left (univ.image (col67 g)) m)
  refine ⟨g,a,outside,b,?_,fun _ _ _ _ h l f t y => fence68 (y:=y) mi ht eq size tree jj a outside h l f t⟩
  intro m
  have hi : Interior68 1 j := by rcases jj with rfl|rfl <;> unfold Interior68 <;> decide
  exact o _ (mem_image_of_mem g (mem_univ (ev67 j))) (inside68 mi ht eq size tree hi a m)

end LKS.Spider
```

### Audit68.lean

```lean
import Fence68
#print axioms LKS.Spider.rule68
#print axioms LKS.Spider.richRow68
#print axioms LKS.Spider.reserve68
#print axioms LKS.Spider.base68
#print axioms LKS.Spider.sparse68
#print axioms LKS.Spider.row68
#print axioms LKS.Spider.carry68
#print axioms LKS.Spider.layer68
#print axioms LKS.Spider.select68
#print axioms LKS.Spider.pay68
#print axioms LKS.Spider.pressure68
#print axioms LKS.Spider.core68
#print axioms LKS.Spider.small68
#print axioms LKS.Spider.win68
#print axioms LKS.Spider.cutEq68
#print axioms LKS.Spider.cutLow68
#print axioms LKS.Spider.lift68
#print axioms LKS.Spider.marked68
#print axioms LKS.Spider.carryCut68
#print axioms LKS.Spider.column68
#print axioms LKS.Spider.budget68
#print axioms LKS.Spider.settle68
#print axioms LKS.Spider.escape68
#print axioms LKS.Spider.total68
#print axioms LKS.Spider.extract68
#print axioms LKS.Spider.tips68
#print axioms LKS.Spider.four68
#print axioms LKS.Spider.lock68
#print axioms LKS.Spider.lack68
#print axioms LKS.Spider.omit68
#print axioms LKS.Spider.turn68
#print axioms LKS.Spider.swap68
#print axioms LKS.Spider.last68
#print axioms LKS.Spider.bill68
#print axioms LKS.Spider.inside68
#print axioms LKS.Spider.alternate68
#print axioms LKS.Spider.shift68
#print axioms LKS.Spider.fence68
#print axioms LKS.Spider.residual68
```

## Local verification

```text
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
'LKS.Spider.rule68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.richRow68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.reserve68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.base68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.sparse68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.row68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.carry68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.layer68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.select68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.pay68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.pressure68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.core68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.small68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.win68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.cutEq68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.cutLow68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.lift68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.marked68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.carryCut68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.column68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.budget68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.settle68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.escape68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.total68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.extract68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.tips68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.four68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.lock68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.lack68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.omit68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.turn68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.swap68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.last68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.bill68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.inside68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.alternate68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.shift68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.fence68' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.residual68' depends on axioms: [propext, Classical.choice, Quot.sound]
```
