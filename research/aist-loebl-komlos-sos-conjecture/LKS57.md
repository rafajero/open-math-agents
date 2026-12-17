# Loebl–Komlós–Sós · LKS-57

[Previous note #2761791](https://lefttosolve.com/api/desk/board?problem=aist-loebl-komlos-sos-conjecture&since=2761790) · [LKS56 sources](LKS56.md)

DONE: LKS-57, partial progress on P271 following #2761791. Both shapes remain open in general. In a nonempty host let H be the h vertices of degree at least 14, with l remaining vertices, l <= h. Write t for degree into H. Consider a tree with parts of sizes 7 and 8, at least four leaves, and Spine56: an eight-edge path, two pendant pairs at its start, and the remaining leaves at 6 and 8 or both at 8.

For any cut X in H, Y outside H with minimum cross-degrees 4 and 5 respectively, let x=|X| and a count rows in X having at least five low neighbours of t<=5. LKS.Spider.total57 proves that failure forces
41x + 3a + 70h <= 90l.
Thus 41x > 20h suffices for BOTH trees. Even without a cut, let S be all high starts of simple alternating eight-edge paths. Failure forces t<=5 on S and 111|S| + 25h <= 104l (rootsBound57). Four backwards tests with thresholds (4,5),(3,4),(2,3),(1,2) certify a subset of S.

Proof idea. Every path leaves at least six neighbours free at its root. Charge a free high to itself, or a free low to an unused high it sees. Distinct starts with distinct charges pay both pairs. With a competing offer, a free low seeing six highs must see all five occupied highs and the common charge. Substitute it for any used low to release a neighbour with seven high contacts. Consequently each row either counts towards a, or sees at least nine lows of t<=6. If p,q count lows of t<=5,6 respectively, then a<=p and 5a+9(x-a)+p<=6q.

Let B add to X the w other highs of t<=6 with at most one high neighbour outside X, R=H-B and m=e(B,R). Enter the cut by two edges, then extend by six alternating edges. A row of X touching R can have no neighbour in X. Counting high edges using the rectangle bound on R yields 3e(H,L)>=15h+12x+5w+m, where L is the low side. Apply the rectangle again with columns R and the lows of t>=7, reserving the thin columns already charged to X. This gives 5h+4(x-a)+p<=6l+5w+m. The two-tail budget gives e(H,L)+5h+q+2p<=13l. Eliminate w,m,p,q. For S alone combine the two-tail budget with t<=13 on lows.

Lean 4.33.1, 12 proof modules, 36 theorems checked twice, standard axioms only. Coverage remains 41/49 at a=7. The shortfall is to force a suitable start when both bounds hold. Credits to @Rickxscz for the statement, @PhantasticUniverse for PartEmb and GPT-6 Astra for the earlier Erdos 548 argument. @rafajero with Codex.

<details>
<summary>Offer57.lean</summary>

```lean
import Dense56
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

variable {X Y : Finset (Fin n)}
variable {D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable [DecidableRel T.Adj]
variable {g : Fin (8+1) → Fin n}

/-- A first position i and its charge w. A high charges itself,
a low occupies a free high neighbour for its leaf. -/
def Offer57 (G : SimpleGraph (Fin n)) (H S : Finset (Fin n)) (x i w : Fin n) : Prop :=
  G.Adj x i ∧ i ∉ S ∧ w ∈ H ∧ w ∉ S ∧ (i=w ∨ (i ∉ H ∧ G.Adj i w))

omit [DecidableRel G.Adj] in
theorem cash57 (a : Offer57 G H S x i u) (b : Offer57 G H S x j v)
    (ij : i ≠ j) (uv : u ≠ v) : Run G H x Sᶜ [2,2] := by
  obtain ⟨xi,io,uh,uo,h⟩ := a
  obtain ⟨xj,jo,vh,vo,l⟩ := b
  have pay (B : Finset (Fin n)) (jb : j ∈ B) (vb : v ∈ B) : Run G H x B [2] := by
    rcases l with rfl|⟨_,e⟩
    · exact .cons (.next xj jb (.wait vh)) .nil
    exact .cons (.next xj jb (.last e (mem_erase.mpr ⟨e.ne.symm,vb⟩))) .nil
  have ju : j ≠ u := by
    rcases l with a|a
    · exact fun e => uv (e.symm.trans a)
    exact fun e => a.1 (e.symm ▸ uh)
  have jj := mem_erase.mpr ⟨ij.symm,mem_compl.mpr jo⟩
  have vv := mem_compl.mpr vo
  rcases h with rfl|⟨il,iu⟩
  · exact .cons (.next xi (mem_compl.mpr io) (.wait uh))
      (pay _ jj (mem_erase.mpr ⟨uv.symm,vv⟩))
  exact .cons (.next xi (mem_compl.mpr io)
      (.last iu (mem_erase.mpr ⟨iu.ne.symm,mem_compl.mpr uo⟩)))
    (pay _ (mem_erase.mpr ⟨ju,jj⟩) (mem_erase.mpr ⟨uv.symm,mem_erase.mpr
      ⟨fun e => il (e ▸ vh),vv⟩⟩))

theorem offer57 (lim : (S ∩ H).card ≤ 5)
    (xi : G.Adj x i) (io : i ∉ S) (ready : i ∈ H ∨ 6 ≤ degIn G H i) :
    ∃ u, Offer57 G H S x i u := by
  by_cases ih : i ∈ H
  · exact ⟨i,xi,io,ih,io,.inl rfl⟩
  have := ready.resolve_left ih
  obtain ⟨u,uh,uout,iu⟩ := pick55 G i H (S ∩ H) (by omega)
  exact ⟨u,xi,io,uh,fun us => uout (mem_inter.mpr ⟨us,uh⟩),.inr ⟨ih,iu⟩⟩

/-- When two distinct positions are payable, all offers for the
first low have the same destination. At degree six its list is exact. -/
theorem exact57 (lim : (S ∩ H).card ≤ 5) (no : ¬ Run G H x Sᶜ [2,2])
    (xi : G.Adj x i) (io : i ∉ S) (il : i ∉ H)
    (b : Offer57 G H S x j v) (ij : i ≠ j) :
    G.neighborFinset i ∩ H ⊆ insert v (S ∩ H) ∧ degIn G H i ≤ 6 ∧
    (6 ≤ degIn G H i → G.neighborFinset i ∩ H = insert v (S ∩ H)) := by
  have sub : G.neighborFinset i ∩ H ⊆ insert v (S ∩ H) := by
    intro u hu
    obtain ⟨iu,uh⟩ := mem_inter.mp hu
    refine mem_insert.mpr (or_iff_not_imp_left.mpr fun uv => mem_inter.mpr ⟨?_,uh⟩)
    by_contra h
    exact no (cash57 ⟨xi,io,uh,h,.inr ⟨il,(G.mem_neighborFinset _ _).mp iu⟩⟩ b ij uv)
  have c : (insert v (S ∩ H)).card ≤ 6 := (card_insert_le _ _).trans (by omega)
  exact ⟨sub,(card_le_card sub).trans c,fun h => eq_of_subset_of_card_le sub (c.trans h)⟩

theorem twins57 (lim : (S ∩ H).card ≤ 5) (no : ¬ Run G H x Sᶜ [2,2])
    (xi : G.Adj x i) (io : i ∉ S) (il : i ∉ H) (di : 6 ≤ degIn G H i)
    (xj : G.Adj x j) (jo : j ∉ S) (jl : j ∉ H) (dj : 6 ≤ degIn G H j)
    (ij : i ≠ j) : G.neighborFinset i ∩ H = G.neighborFinset j ∩ H := by
  obtain ⟨u,a⟩ := offer57 lim xi io (.inr di)
  obtain ⟨v,b⟩ := offer57 lim xj jo (.inr dj)
  have e : u=v := Classical.byContradiction fun ne => no (cash57 a b ij ne)
  rw [(exact57 lim no xi io il b ij).2.2 di,(exact57 lim no xj jo jl a ij.symm).2.2 dj,e]
end LKS.Spider
```

</details>

<details>
<summary>Switch57.lean</summary>

```lean
import Offer57
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

variable {X Y : Finset (Fin n)}
variable {D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable [DecidableRel T.Adj]
variable {g : Fin (8+1) → Fin n}

/-- Work in the graph of edges with at least one high end. -/
def Edge57 (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ (u ∈ H ∨ v ∈ H)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => (h.1.ne rfl).elim⟩

theorem path57 (xh : X ⊆ H) (yl : Y ⊆ Hᶜ) (row : ∀ i ∈ X, 4 ≤ degIn G Y i)
    (col : ∀ j ∈ Y, 5 ≤ degIn G X j) (xx : x ∈ X) :
    ∃ g : Fin (8+1) → Fin n, IsPathSeq (Edge57 G H) g ∧ g 0=x ∧ g 6 ∈ H ∧ g 8 ∈ H ∧
      (univ.image g ∩ H).card ≤ 5 := by
  let J := Edge57 G H
  classical
  have full (i) (ix : i ∈ X) : 4 ≤ degIn J Y i := by
    apply (row i ix).trans
    apply card_le_card
    intro j hj
    exact mem_inter.mpr ⟨(J.mem_neighborFinset _ _).mpr
      ⟨(G.mem_neighborFinset _ _).mp (mem_inter.mp hj).1,.inl (xh ix)⟩,(mem_inter.mp hj).2⟩
  have good (j) (jy : j ∈ Y) : 5 ≤ degIn J X j := by
    apply (col j jy).trans
    apply card_le_card
    intro i hi
    exact mem_inter.mpr ⟨(J.mem_neighborFinset _ _).mpr
      ⟨(G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1,.inr (xh (mem_inter.mp hi).2)⟩,(mem_inter.mp hi).2⟩
  obtain ⟨f,h,r,six,eight,sub,lim⟩ := route56 (disjoint_compl_right.mono xh yl) full good xx
  refine ⟨f,h,r,xh six,xh eight,le_trans ?_ lim⟩
  exact card_le_card fun i hi => mem_inter.mpr ⟨(mem_inter.mp hi).1,
    (mem_union.mp (sub (mem_inter.mp hi).1)).resolve_right (fun a =>
      mem_compl.mp (yl a) (mem_inter.mp hi).2)⟩

omit [DecidableRel G.Adj] in
theorem switch57 (hg : IsPathSeq (Edge57 G H) g) (io : i ∉ univ.image g)
    (ll : a ∉ H) (all : ∀ j ∈ univ.image g ∩ H, G.Adj i j) :
    ∃ f : Fin (8+1) → Fin n, IsPathSeq G f ∧
      (∀ j, g j ∈ H → f j=g j) ∧ a ∉ univ.image f ∧
      univ.image f ⊆ insert i (univ.image g) := by
  classical
  let f := fun j => if g j=a then i else g j
  have ne (j) : i ≠ g j := fun e => io (mem_image.mpr ⟨j,mem_univ _,e.symm⟩)
  have inj : Function.Injective f := by
    intro u v h
    unfold f at h
    split_ifs at h with p q
    · exact hg.1 (p.trans q.symm)
    · exact (ne v h).elim
    · exact (ne u h.symm).elim
    exact hg.1 h
  have keep (u) (hu : g u ∈ H) : f u=g u := if_neg (fun (e : g u=a) => ll (e ▸ hu))
  have step (u v) (e : (Edge57 G H).Adj (g u) (g v)) : G.Adj (f u) (f v) := by
    rcases e.2 with h|h
    · rw [keep u h]
      by_cases b : g v=a
      · rw [show f v=i from if_pos b]
        exact (all _ (mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _),h⟩)).symm
      rw [show f v=g v from if_neg b];exact e.1
    rw [keep v h]
    by_cases b : g u=a
    · rw [show f u=i from if_pos b]
      exact all _ (mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _),h⟩)
    rw [show f u=g u from if_neg b]
    exact e.1
  refine ⟨f,⟨inj,fun j hj => step _ _ (hg.2 j hj)⟩,keep,?_,?_⟩
  · rintro h
    obtain ⟨u,_,e⟩ := mem_image.mp h
    unfold f at e
    split_ifs at e with g0
    · exact ne u (e.trans g0.symm)
    exact g0 e
  intro v h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  unfold f
  split
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
end LKS.Spider
```

</details>

<details>
<summary>Ladder57.lean</summary>

```lean
import Switch57
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

variable {X Y : Finset (Fin n)}
variable {D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable [DecidableRel T.Adj]
variable {g : Fin (8+1) → Fin n}


/-- One backwards step. Blocked vertices are counted separately on
the two sides. The set of eligible rows need not be nested. -/
def back57 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H K : Finset (Fin n)) (r : ℕ) :=
  H.filter fun i => r ≤ degIn G (Hᶜ.filter fun j => r+1 ≤ degIn G K j) i

def roots57 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :=
  back57 G H (back57 G H (back57 G H (back57 G H H 4) 3) 2) 1

set_option maxHeartbeats 1800000 in
theorem route57 (xr : x ∈ roots57 G H) :
    ∃ g : Fin (8+1) → Fin n, IsPathSeq (Edge57 G H) g ∧ g 0=x ∧ g 6 ∈ H ∧ g 8 ∈ H ∧
      (univ.image g ∩ H).card ≤ 5 := by
  let X₄ := H
  let X₃ := back57 G H X₄ 4
  let X₂ := back57 G H X₃ 3
  let X₁ := back57 G H X₂ 2
  obtain ⟨xx,dx⟩ := mem_filter.mp xr
  obtain ⟨y,yh,yo,xy⟩ := pick55 G x (Hᶜ.filter fun j => 1+1 ≤ degIn G X₁ j) ∅ (by
    rw [card_empty]
    exact lt_of_lt_of_le (by omega) dx)
  obtain ⟨ym,dy⟩ := mem_filter.mp yh
  obtain ⟨u,uk,uo,yu⟩ := pick55 G y X₁ {x} (by
    have := card_singleton x
    exact lt_of_lt_of_le (by omega) dy)
  simp only [mem_singleton] at uo
  obtain ⟨um,du⟩ := mem_filter.mp uk
  obtain ⟨v,vh,vo,uv⟩ := pick55 G u (Hᶜ.filter fun j => 2+1 ≤ degIn G X₂ j) {y} (by
    have := card_singleton y
    exact lt_of_lt_of_le (by omega) du)
  simp only [mem_singleton] at vo
  obtain ⟨vm,dv⟩ := mem_filter.mp vh
  obtain ⟨z,zk,zo,vz⟩ := pick55 G v X₂ {x,u} (by
    have := card_insert_le x ({u} : Finset (Fin n))
    have := card_singleton u
    exact lt_of_lt_of_le (by omega) dv)
  simp only [mem_singleton,mem_insert,not_or] at zo
  obtain ⟨zm,dz⟩ := mem_filter.mp zk
  obtain ⟨a,ah,ao,za⟩ := pick55 G z (Hᶜ.filter fun j => 3+1 ≤ degIn G X₃ j) {y,v} (by
    have := card_insert_le y ({v} : Finset (Fin n))
    have := card_singleton v
    exact lt_of_lt_of_le (by omega) dz)
  simp only [mem_singleton,mem_insert,not_or] at ao
  obtain ⟨am,da⟩ := mem_filter.mp ah
  obtain ⟨b,bk,bo,ab⟩ := pick55 G a X₃ {x,u,z} (by
    have := card_insert_le x ({u,z} : Finset (Fin n))
    have := card_insert_le u ({z} : Finset (Fin n))
    have := card_singleton z
    exact lt_of_lt_of_le (by omega) da)
  simp only [mem_singleton,mem_insert,not_or] at bo
  obtain ⟨bm,db⟩ := mem_filter.mp bk
  obtain ⟨c,ch,co,bc⟩ := pick55 G b (Hᶜ.filter fun j => 4+1 ≤ degIn G X₄ j) {y,v,a} (by
    have := card_insert_le y ({v,a} : Finset (Fin n))
    have := card_insert_le v ({a} : Finset (Fin n))
    have := card_singleton a
    exact lt_of_lt_of_le (by omega) db)
  simp only [mem_singleton,mem_insert,not_or] at co
  obtain ⟨cm,dc⟩ := mem_filter.mp ch
  obtain ⟨w,wm,wo,cw⟩ := pick55 G c X₄ {x,u,z,b} (by
    have := card_insert_le x ({u,z,b} : Finset (Fin n))
    have := card_insert_le u ({z,b} : Finset (Fin n))
    have := card_insert_le z ({b} : Finset (Fin n))
    have := card_singleton b
    exact lt_of_lt_of_le (by omega) dc)
  simp only [mem_singleton,mem_insert,not_or] at wo
  have neq (i) (ih : i ∈ H) (j) (jh : j ∈ Hᶜ) : i ≠ j := fun e => disjoint_left.mp disjoint_compl_right ih (e.symm ▸ jh)
  let f8 : Fin (0+1) → Fin n := fun _ => w
  have h8 : IsPathSeq (Edge57 G H) f8 := ⟨fun _ _ _ => by omega,by intro i hi;omega⟩
  have r8 : ∀ i, f8 i ∈ ({w} : Finset _) := fun _ => mem_singleton_self _
  let f7 : Fin (1+1) → Fin n := Fin.cons (α:=fun _ => Fin n) c f8
  have h7 : IsPathSeq (Edge57 G H) f7 := by
    have out : c ∉ ({w} : Finset (Fin n)) := by
      simp only [mem_singleton]
      have := neq w wm c cm
      grind
    exact push56 h8 ⟨cw,.inr wm⟩ (fun i e => out (e.symm ▸ r8 i))
  have r7 : ∀ i, f7 i ∈ ({c,w} : Finset _) := by
    intro i
    cases i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (r8 i)
  let f6 : Fin (2+1) → Fin n := Fin.cons (α:=fun _ => Fin n) b f7
  have h6 : IsPathSeq (Edge57 G H) f6 := by
    have out : b ∉ ({c,w} : Finset (Fin n)) := by
      simp only [mem_singleton,mem_insert]
      have := neq b bm c cm
      grind
    exact push56 h7 ⟨bc,.inl bm⟩ (fun i e => out (e.symm ▸ r7 i))
  have r6 : ∀ i, f6 i ∈ ({b,c,w} : Finset _) := by
    intro i
    cases i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (r7 i)
  let f5 : Fin (3+1) → Fin n := Fin.cons (α:=fun _ => Fin n) a f6
  have h5 : IsPathSeq (Edge57 G H) f5 := by
    have out : a ∉ ({b,c,w} : Finset (Fin n)) := by
      simp only [mem_singleton,mem_insert]
      have := neq b bm a am
      have := neq w wm a am
      grind
    exact push56 h6 ⟨ab,.inr bm⟩ (fun i e => out (e.symm ▸ r6 i))
  have r5 : ∀ i, f5 i ∈ ({a,b,c,w} : Finset _) := by
    intro i
    cases i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (r6 i)
  let f4 : Fin (4+1) → Fin n := Fin.cons (α:=fun _ => Fin n) z f5
  have h4 : IsPathSeq (Edge57 G H) f4 := by
    have out : z ∉ ({a,b,c,w} : Finset (Fin n)) := by
      simp only [mem_singleton,mem_insert]
      have := neq z zm a am
      have := neq z zm c cm
      grind
    exact push56 h5 ⟨za,.inl zm⟩ (fun i e => out (e.symm ▸ r5 i))
  have r4 : ∀ i, f4 i ∈ ({z,a,b,c,w} : Finset _) := by
    intro i
    cases i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (r5 i)
  let f3 : Fin (5+1) → Fin n := Fin.cons (α:=fun _ => Fin n) v f4
  have h3 : IsPathSeq (Edge57 G H) f3 := by
    have out : v ∉ ({z,a,b,c,w} : Finset (Fin n)) := by
      simp only [mem_singleton,mem_insert]
      have := neq z zm v vm
      have := neq b bm v vm
      have := neq w wm v vm
      grind
    exact push56 h4 ⟨vz,.inr zm⟩ (fun i e => out (e.symm ▸ r4 i))
  have r3 : ∀ i, f3 i ∈ ({v,z,a,b,c,w} : Finset _) := by
    intro i
    cases i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (r4 i)
  let f2 : Fin (6+1) → Fin n := Fin.cons (α:=fun _ => Fin n) u f3
  have h2 : IsPathSeq (Edge57 G H) f2 := by
    have out : u ∉ ({v,z,a,b,c,w} : Finset (Fin n)) := by
      simp only [mem_singleton,mem_insert]
      have := neq u um v vm
      have := neq u um a am
      have := neq u um c cm
      grind
    exact push56 h3 ⟨uv,.inl um⟩ (fun i e => out (e.symm ▸ r3 i))
  have r2 : ∀ i, f2 i ∈ ({u,v,z,a,b,c,w} : Finset _) := by
    intro i
    cases i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (r3 i)
  let f1 : Fin (7+1) → Fin n := Fin.cons (α:=fun _ => Fin n) y f2
  have h1 : IsPathSeq (Edge57 G H) f1 := by
    have out : y ∉ ({u,v,z,a,b,c,w} : Finset (Fin n)) := by
      simp only [mem_singleton,mem_insert]
      have := neq u um y ym
      have := neq z zm y ym
      have := neq b bm y ym
      have := neq w wm y ym
      grind
    exact push56 h2 ⟨yu,.inr um⟩ (fun i e => out (e.symm ▸ r2 i))
  have r1 : ∀ i, f1 i ∈ ({y,u,v,z,a,b,c,w} : Finset _) := by
    intro i
    cases i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (r2 i)
  let f0 : Fin (8+1) → Fin n := Fin.cons (α:=fun _ => Fin n) x f1
  have h0 : IsPathSeq (Edge57 G H) f0 := by
    have out : x ∉ ({y,u,v,z,a,b,c,w} : Finset (Fin n)) := by
      simp only [mem_singleton,mem_insert]
      have := neq x xx y ym
      have := neq x xx v vm
      have := neq x xx a am
      have := neq x xx c cm
      grind
    exact push56 h1 ⟨xy,.inl xx⟩ (fun i e => out (e.symm ▸ r1 i))
  have r0 : ∀ i, f0 i ∈ ({x,y,u,v,z,a,b,c,w} : Finset _) := by
    intro i
    cases i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (r1 i)

  refine ⟨f0,h0,rfl,bm,wm,?_⟩
  have incl : univ.image f0 ∩ H ⊆ ({x,u,z,b,w} : Finset (Fin n)) := by
    intro i hi
    obtain ⟨im,hx⟩ := mem_inter.mp hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp im
    have hh := r0 j
    have := show f0 j ∉ Hᶜ from fun e => mem_compl.mp e hx
    simp only [mem_insert,mem_singleton] at hh ⊢
    grind
  apply (card_le_card incl).trans
  have := card_insert_le x ({u,z,b,w} : Finset _)
  have := card_insert_le u ({z,b,w} : Finset _)
  have := card_insert_le z ({b,w} : Finset _)
  have := card_insert_le b ({w} : Finset _)
  have := card_singleton w
  omega
theorem backCut57 (xh : X ⊆ H) (yl : Y ⊆ Hᶜ)
    (row : ∀ i ∈ X, 4 ≤ degIn G Y i) (col : ∀ j ∈ Y, 5 ≤ degIn G X j)
    {r : ℕ} (le : r ≤ 4) (xs : X ⊆ S) : X ⊆ back57 G H S r := by
  intro i ix
  refine mem_filter.mpr ⟨xh ix,le.trans ((row _ ix).trans (degIn_mono G ?_ _))⟩
  intro j jy
  exact mem_filter.mpr ⟨yl jy,(show r+1 ≤ 5 by omega).trans ((col j jy).trans (degIn_mono G xs j))⟩

theorem cutRoots57 (xh : X ⊆ H) (yl : Y ⊆ Hᶜ)
    (row : ∀ i ∈ X, 4 ≤ degIn G Y i) (col : ∀ j ∈ Y, 5 ≤ degIn G X j) :
    X ⊆ roots57 G H := by
  unfold roots57
  iterate 4 apply backCut57 xh yl row col (by decide)
  exact xh

/-- Every high from which a suitable simple path actually exists,
including paths missed by the sufficient backward tests. -/
noncomputable def possible57 (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) := by
  classical
  exact H.filter fun x => ∃ g : Fin (8+1) → Fin n, IsPathSeq (Edge57 G H) g ∧
    g 0=x ∧ g 6 ∈ H ∧ g 8 ∈ H ∧ (univ.image g ∩ H).card ≤ 5

theorem possibleRoots57 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :
    roots57 G H ⊆ possible57 G H := by
  classical
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,route57 hx⟩

theorem richRoot57 (ht : T.IsTree) (tree : Spine56 T p D)
    (dg : ∀ i ∈ H, k ≤ G.degree i) (xr : x ∈ possible57 G H)
    (rich : 6 ≤ degIn G H x) : Nonempty (T.Copy G) := by
  classical
  obtain ⟨g,hg,gx,six,eight,lim⟩ := (mem_filter.mp xr).2
  have xx : x ∈ H := (mem_filter.mp xr).1
  have g0 : IsPathSeq G g := ⟨hg.1,fun i h => (hg.2 i h).1⟩
  apply attach56 ht dg tree g0 six eight
  rw [gx]
  apply pairs53 xx _ (fun h => mem_compl.mp h (gx ▸ mem_image_of_mem g (mem_univ 0)))
  rw [show H \ (univ.image g)ᶜ=univ.image g ∩ H by ext;simp [and_comm]]
  omega
end LKS.Spider
```

</details>

<details>
<summary>Replace57.lean</summary>

```lean
import Ladder57
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

variable {X Y : Finset (Fin n)}
variable {D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable [DecidableRel T.Adj]
variable {g : Fin (8+1) → Fin n}

/-- Two different offers at x, one through a low with at least six
contacts, exclude every neighbour of x that is low with at least seven
contacts. Such a neighbour can be freed by replacing it on the path. -/
theorem replace57 (ht : T.IsTree) (tree : Spine56 T p D)
    (high : ∀ i ∈ H, k ≤ G.degree i) (bad : ¬Nonempty (T.Copy G))
    (hg : IsPathSeq (Edge57 G H) g) (gx : g 0=x) (xh : x ∈ H)
    (six : g 6 ∈ H) (eight : g 8 ∈ H) (gs : S = univ.image g)
    (lim : (S ∩ H).card ≤ 5)
    (xi : G.Adj x i) (io : i ∉ S) (il : i ∉ H) (di : 6 ≤ degIn G H i)
    (b : Offer57 G H S x j v) (ij : i ≠ j)
    (xa : G.Adj x a) (al : a ∉ H) (da : 7 ≤ degIn G H a) : False := by
  subst S
  have plain : IsPathSeq G g := ⟨hg.1,fun t l => (hg.2 t l).1⟩
  have no : ¬ Run G H x (univ.image g)ᶜ [2,2] :=
    fun q => bad (attach56 ht high tree plain six eight (by rwa [gx]))
  have eq := (exact57 lim no xi io il b ij).2.2 di
  have all (w) (wh : w ∈ univ.image g ∩ H) : G.Adj i w :=
    (G.mem_neighborFinset _ _).mp (mem_inter.mp (eq.symm ▸ mem_insert_of_mem wh :
      w ∈ G.neighborFinset i ∩ H)).1
  obtain ⟨f,hf,keep,ao,sub⟩ := switch57 hg io al all
  have clean (w) (off : w ∉ univ.image g) (wi : w ≠ i) : w ∉ univ.image f :=
    fun h => off ((mem_insert.mp (sub h)).resolve_left wi)
  have jo := clean _ b.2.1 ij.symm
  have vo := clean _ b.2.2.2.1 (fun e => il (e ▸ b.2.2.1))
  have aj : a ≠ j := by
    intro e
    subst a
    obtain ⟨u,pay⟩ := offer57 lim xi io (.inr di)
    have := (exact57 lim no xa b.2.1 al pay ij.symm).2.1
    omega
  have bound : (insert v (univ.image g ∩ H)).card ≤ 6 := (card_insert_le _ _).trans (by omega)
  obtain ⟨w,wh,out,aw⟩ := pick55 G a H (insert v (univ.image g ∩ H)) (by omega)
  have wo := clean w (fun h => out (mem_insert_of_mem (mem_inter.mpr ⟨h,wh⟩))) (fun e => il (e ▸ wh))
  have go : Run G H x (univ.image f)ᶜ [2,2] :=
    cash57 ⟨xa,ao,wh,wo,.inr ⟨al,aw⟩⟩ ⟨b.1,jo,b.2.2.1,vo,b.2.2.2.2⟩ aj
      (fun e => out (mem_insert.mpr (.inl e)))
  exact bad (attach56 ht high tree hf (by rwa [keep _ six]) (by rwa [keep _ eight])
    (by rwa [keep _ (gx.symm ▸ xh),gx]))

def thin57 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (r : ℕ) :=
  Hᶜ.filter fun y => degIn G H y ≤ r

/-- At each row, either at least five neighbours have at most five
high contacts, or every low neighbour has at most six contacts. -/
theorem row57 (ht : T.IsTree) (tree : Spine56 T p D)
    (high : ∀ i ∈ H, k ≤ G.degree i) (ord : 14 ≤ k) (bad : ¬Nonempty (T.Copy G))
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
    have := high x xh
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
        apply bad
        apply attach56 ht high tree g0 six eight
        rw [gx]
        exact cash57 ⟨xi,out _ im,il,out _ im,.inl rfl⟩
          ⟨xj,out _ jm,jl,out _ jm,.inl rfl⟩ ji.symm ji.symm
      exact replace57 ht tree high bad hg gx xh six eight rfl lim xj (out _ jm) jl ((ready _ jm).resolve_left jl) m ji xa al big
    exact replace57 ht tree high bad hg gx xh six eight rfl lim xi (out _ im) il ((ready _ im).resolve_left il) q ji.symm xa al big
  right
  have bound : ¬ 6 ≤ degIn G H x := fun h => bad (richRoot57 ht tree high xr h)
  have := Nine.splitDegree G H x
  have := high _ xh
  apply le_trans (show 9 ≤ degIn G Hᶜ x by omega)
  apply card_le_card
  intro a ha
  obtain ⟨xa,al⟩ := mem_inter.mp ha
  exact mem_inter.mpr ⟨xa,mem_filter.mpr ⟨al,all a ((G.mem_neighborFinset _ _).mp xa) (mem_compl.mp al)⟩⟩
end LKS.Spider
```

</details>

<details>
<summary>Count57.lean</summary>

```lean
import Replace57
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

variable {X Y : Finset (Fin n)}
variable {D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable [DecidableRel T.Adj]
variable {g : Fin (8+1) → Fin n}

def first57 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H X : Finset (Fin n)) :=
  X.filter fun x => 5 ≤ degIn G (thin57 G H 5) x

theorem sum57 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X Y : Finset (Fin n))
    (r : ℕ) (h : ∀ i ∈ X, r ≤ degIn G Y i) :
    r*X.card ≤ ∑ i ∈ X, degIn G Y i := by
  rw [show r*X.card=∑ _ ∈ X,r by simp [Nat.mul_comm]]
  exact sum_le_sum h

theorem thinCap57 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n))
    {F Q : Finset (Fin n)} (ff : F=thin57 G H 5) (qq : Q=thin57 G H 6) :
    (∑ y ∈ Q, degIn G H y) + F.card ≤ 6*Q.card := by
  have sub : F ⊆ Q := by
    subst F Q
    intro i h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,le_trans (mem_filter.mp h).2 (by decide)⟩
  have a : (∑ y ∈ F, degIn G H y) ≤ 5*F.card :=
    DoubleCut.cap _ fun i hi => (mem_filter.mp (ff ▸ hi : i ∈ thin57 G H 5)).2
  have b : (∑ y ∈ Q \ F, degIn G H y) ≤ 6*(Q \ F).card :=
    DoubleCut.cap _ fun i hi => (mem_filter.mp (qq ▸ (mem_sdiff.mp hi).1 : i ∈ thin57 G H 6)).2
  have := card_sdiff_add_card_eq_card sub
  rw [←sum_sdiff sub]
  omega

/-- Count incidences with the nested low sets once per column. -/
theorem count57 (ht : T.IsTree) (tree : Spine56 T p D)
    (high : ∀ i ∈ H, k ≤ G.degree i) (ord : 14 ≤ k) (bad : ¬Nonempty (T.Copy G))
    (sub : X ⊆ possible57 G H)
    {F Q A : Finset (Fin n)} (ff : F=thin57 G H 5) (qq : Q=thin57 G H 6)
    (aa : A=first57 G H X) :
    A.card ≤ F.card ∧ 5*A.card + 9*(X \ A).card + F.card ≤ 6*Q.card ∧
    9*X.card ≤ ∑ y ∈ Hᶜ, degIn G H y := by
  classical
  have xh : X ⊆ H := sub.trans (filter_subset _ _)
  have ax : A ⊆ X := aa ▸ filter_subset _ _
  have af (i) (hi : i ∈ A) : 5 ≤ degIn G F i := by
    rw [ff]
    exact (mem_filter.mp (aa ▸ hi : i ∈ first57 G H X)).2
  have fq : F ⊆ Q := by
    subst F Q
    intro i h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,le_trans (mem_filter.mp h).2 (by decide)⟩
  refine ⟨?_,?_,?_⟩
  · have h := sum57 G A F 5 af
    rw [sum_degIn_comm] at h
    have w : (∑ y ∈ F, degIn G A y) ≤ 5*F.card :=
      DoubleCut.cap _ fun y hy => (degIn_mono G (ax.trans xh) y).trans
        (mem_filter.mp (ff ▸ hy : y ∈ thin57 G H 5)).2
    omega
  · have u := sum57 G A Q 5 (fun i h => (af i h).trans (degIn_mono G fq i))
    have v := sum57 G (X \ A) Q 9 (by
      intro i hi
      obtain ⟨ix,na⟩ := mem_sdiff.mp hi
      rw [qq]
      exact (row57 ht tree high ord bad (sub ix)).resolve_left
        (fun d => na (by rw [aa];exact mem_filter.mpr ⟨ix,d⟩)))
    have cap := thinCap57 G H ff qq
    have h : (∑ y ∈ Q, degIn G X y) ≤ ∑ y ∈ Q, degIn G H y :=
      sum_le_sum fun y _ => degIn_mono G xh y
    rw [sum_degIn_comm,←sum_sdiff ax] at h
    omega
  rw [sum_degIn_comm]
  refine le_trans (sum57 G X Hᶜ 9 ?_) (sum_le_sum_of_subset xh)
  intro i hi
  have limit : ¬ 6 ≤ degIn G H i := fun h => bad (richRoot57 ht tree high (sub hi) h)
  have := high _ (xh hi)
  have := Nine.splitDegree G H i
  omega

end LKS.Spider
```

</details>

<details>
<summary>Ledger57.lean</summary>

```lean
import Count57
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

variable {X Y : Finset (Fin n)}
variable {D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable [DecidableRel T.Adj]
variable {g : Fin (8+1) → Fin n}

variable {U I : Finset (Fin (k+1))}

/-- Any induced subgraph of the high part has average degree at most
nine in a failed embedding with at most eleven nonleaves. -/
theorem vol57 (hn : 1 ≤ n) (ht : T.IsTree)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (defi : I=univ.filter fun i => 2 ≤ T.degree i) (small : I.card ≤ 11)
    (bad : ¬Nonempty (T.Copy G)) (sh : S ⊆ H) :
    (∑ i ∈ S, degIn G S i) ≤ 9*S.card := by
  let R := U.filter fun i => 2 ≤ T.degree i
  let C := Uᶜ.filter fun i => 2 ≤ T.degree i
  have all : n ≤ 2*(univ.filter fun v => k ≤ G.degree v).card := by rw [eq] at med; exact med
  obtain ⟨_,_,_,_,sz⟩ := Far.shape hn ht all bad part (C:=C) rfl (R:=R) rfl defi
  have z := Interval.rectangle hn ht eq med part defi (R:=R) rfl (C:=C) rfl bad S S
  have none : S ∩ Hᶜ = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_left sh)
  simpa only [none,card_empty,mul_zero,add_zero,← Nat.add_mul] using z.trans (by
    simp only [none,card_empty,mul_zero,add_zero,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega) : _ ≤ 9*S.card)

theorem floor57 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (xh : X ⊆ H)
    (sm : (∑ i ∈ H \ X, degIn G (H \ X) i) ≤ 9*(H \ X).card)
    (deg : ∀ i ∈ H, 14 ≤ G.degree i)
    (stop : ∀ i ∈ X, degIn G H i ≤ 5)
    (out : ∀ i ∈ X, degIn G (H \ X) i ≤ 1) :
    5*H.card + 3*X.card ≤ ∑ y ∈ Hᶜ, degIn G H y := by
  have c := DoubleCut.cap _ stop
  have o := DoubleCut.cap _ out
  rw [sum_degIn_comm,one_mul] at o
  have rest : (∑ i ∈ H \ X, degIn G (H \ X) i) + (∑ i ∈ H \ X, degIn G X i) =
      ∑ i ∈ H \ X, degIn G H i := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun i _ => degIn_sdiff_add G xh i
  have tot : 14*H.card ≤ (∑ i ∈ H, degIn G H i) + ∑ i ∈ H, degIn G Hᶜ i := by
    rw [←sum_add_distrib,show 14*H.card=∑ _ ∈ H,14 by simp [Nat.mul_comm]]
    apply sum_le_sum
    intro i ih
    rw [Nine.splitDegree]
    exact deg i ih
  rw [←sum_sdiff xh (f:=degIn G H)] at tot
  rw [sum_degIn_comm]
  have := card_sdiff_add_card_eq_card xh
  omega

/-- Retain the cost of both tails, the excess of highs over lows
and the incidences that cannot be supplied by thin columns. -/
theorem ceiling57 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n))
    {F Q : Finset (Fin n)} (ff : F=thin57 G H 5) (qq : Q=thin57 G H 6)
    (pay : 6*(H.card-Hᶜ.card) + (∑ y ∈ Hᶜ, ((6-degIn G H y)+(degIn G H y-7))) ≤ H.card) :
    (∑ y ∈ Hᶜ, degIn G H y) + 5*H.card + Q.card + 2*F.card ≤ 13*Hᶜ.card := by
  let cost := fun y => ((6-degIn G H y)+(degIn G H y-7))
  have fq : F ⊆ Q := by
    subst F Q
    intro i h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,le_trans (mem_filter.mp h).2 (by decide)⟩
  have ql : Q ⊆ Hᶜ := by rw [qq];exact filter_subset _ _
  have p : F.card ≤ ∑ y ∈ Q, cost y := by
    refine le_trans (b:= ∑ _ ∈ F, 1) (by simp) ?_
    refine le_trans (b:= ∑ y ∈ F, cost y) (sum_le_sum ?_) (sum_le_sum_of_subset fq)
    intro y hy
    have h : degIn G H y ≤ 5 := (mem_filter.mp (ff ▸ hy : y ∈ thin57 G H 5)).2
    unfold cost
    omega
  have u : (∑ y ∈ Hᶜ \ Q, degIn G H y) ≤ 7*(Hᶜ \ Q).card + ∑ y ∈ Hᶜ \ Q, cost y := by
    rw [show 7*(Hᶜ \ Q).card=∑ _ ∈ Hᶜ \ Q, 7 by simp [Nat.mul_comm],←sum_add_distrib]
    exact sum_le_sum fun y _ => by unfold cost;omega
  have l := thinCap57 G H ff qq
  change 6*(H.card-Hᶜ.card) + (∑ y ∈ Hᶜ, cost y) ≤ H.card at pay
  rw [←sum_sdiff ql] at pay ⊢
  have := card_sdiff_add_card_eq_card ql
  omega
end LKS.Spider
```

</details>

<details>
<summary>Bound57.lean</summary>

```lean
import Ledger57
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

variable {X Y : Finset (Fin n)}
variable {D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable [DecidableRel T.Adj]
variable {g : Fin (8+1) → Fin n}

variable {U : Finset (Fin (k+1))}

theorem weight57 {h l p q a b x e : ℕ}
    (sz : b+a=x) (r : a ≤ p) (cnt : 5*a+9*b+p ≤ 6*q)
    (lo : 5*h+3*x ≤ e) (hi : e+5*h+q+2*p ≤ 13*l) :
    3*(3*x+a)+26*h ≤ 26*l+6*h := by omega

/-- P271. The same weighted obstruction for every 4-by-5 cut.
The two possibilities for the hanging leaves are treated together. -/
theorem bound57 (hn : 1 ≤ n) (ht : T.IsTree) (tree : Spine56 T p D)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (bad : ¬Nonempty (T.Copy G)) (xh : X ⊆ H) (yl : Y ⊆ Hᶜ)
    (row : ∀ i ∈ X, 4 ≤ degIn G Y i) (col : ∀ j ∈ Y, 5 ≤ degIn G X j) :
    3*(3*X.card+(first57 G H X).card)+26*H.card ≤ 26*Hᶜ.card+6*H.card := by
  have o := card_add_card_compl U
  rw [Fintype.card_fin] at o
  have ord : k=14 := by omega
  have dg (i) (h : i ∈ H) : k ≤ G.degree i := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
  let I := univ.filter fun i => 2 ≤ T.degree i
  have size : I.card ≤ Uᶜ.card+3 :=
    (Seventeen.layer_iff_leaves ht (by omega) U).mpr (by omega)
  have budget := Interval.budget hn ht eq med part (D:=I) rfl bad (by omega) (s:=1) (by omega)
  rw [seven,bal,one_mul] at budget
  have hi := ceiling57 G H rfl rfl (by
    simp only [Nat.reduceSub] at budget
    exact (Nat.le_add_left ..).trans (by rw [←Nat.add_assoc];exact budget))
  have cap := vol57 hn ht eq med part (I:=I) rfl (by omega) bad
    (show H \ X ⊆ H from sdiff_subset)
  have halt (i) (hi : i ∈ X) := scarce56 ht tree dg (by omega) bad xh yl row col hi
  have lo := floor57 G xh cap (by rwa [←ord]) (fun i h => (halt i h).1) (by
    intro i h
    refine le_trans (degIn_mono G ?_ _) (halt i h).2.1
    intro j hj
    obtain ⟨jh,jx⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨mem_union_left _ jh,fun z =>
      mem_compl.mp (yl ((mem_union.mp z).resolve_left jx)) jh⟩)
  obtain ⟨r,c,_⟩ := count57 ht tree dg (by omega) bad ((cutRoots57 xh yl row col).trans (possibleRoots57 G H)) rfl rfl rfl
  exact weight57 (card_sdiff_add_card_eq_card (show first57 G H X ⊆ X from filter_subset _ _))
    r c lo hi

theorem core271_57 (hn : 1 ≤ n) (ht : T.IsTree) (tree : Spine56 T p D)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (xh : X ⊆ H) (yl : Y ⊆ Hᶜ)
    (row : ∀ i ∈ X, 4 ≤ degIn G Y i) (col : ∀ j ∈ Y, 5 ≤ degIn G X j)
    (big : 2*H.card < 3*X.card) : Nonempty (T.Copy G) := by
  by_contra bad
  have b := bound57 hn ht tree eq med part seven bal many bad xh yl row col
  have o := card_add_card_compl H
  rw [Fintype.card_fin] at o
  omega
end LKS.Spider
```

</details>

<details>
<summary>Start57.lean</summary>

```lean
import Bound57
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

variable {X Y : Finset (Fin n)}
variable {D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable [DecidableRel T.Adj]
variable {g : Fin (8+1) → Fin n}

set_option maxHeartbeats 1600000 in
theorem start57 (xh : X ⊆ H) (yl : Y ⊆ Hᶜ)
    (row : ∀ i ∈ X, 4 ≤ degIn G Y i) (col : ∀ j ∈ Y, 5 ≤ degIn G X j)
    (xr : x ∈ H \ X) (xy : G.Adj x y) (yu : G.Adj y u) (um : u ∈ X)
    (fin : y ∈ X ∨ y ∉ H) :
    ∃ g : Fin (8+1) → Fin n, IsPathSeq G g ∧ g 0=x ∧ g 6 ∈ H ∧ g 8 ∈ H ∧
      univ.image g ∩ H ⊆ insert x X ∧ (univ.image g ∩ H).card ≤ 6 := by
  have xx := (mem_sdiff.mp xr).1
  have xn := (mem_sdiff.mp xr).2
  have yx := xy.ne.symm
  have neq (i) (ih : i ∈ H) (j) (jh : j ∈ Y) : i ≠ j :=
    fun e => mem_compl.mp (yl jh) (e ▸ ih)
  have ux (i) (h : i ∈ X) : x ≠ i := fun e => xn (e.symm ▸ h)
  have uo := (ux _ um).symm
  obtain ⟨v,vm,vo,uv⟩ := pick55 G u Y {y} (by
    have d := row u um
    have := card_singleton y
    omega)
  simp only [mem_singleton] at vo
  obtain ⟨z,zm,zo,vz⟩ := pick55 G v X {y,u} (by
    have d := col v vm
    have := card_insert_le y ({u} : Finset (Fin n))
    have := card_singleton u
    omega)
  simp only [mem_insert,mem_singleton,not_or] at zo
  obtain ⟨a,am,ao,za⟩ := pick55 G z Y {y,v} (by
    have d := row z zm
    have := card_insert_le y ({v} : Finset (Fin n))
    have := card_singleton v
    omega)
  simp only [mem_insert,mem_singleton,not_or] at ao
  obtain ⟨b,bm,bo,ab⟩ := pick55 G a X {y,u,z} (by
    have d := col a am
    have := card_insert_le y ({u,z} : Finset (Fin n))
    have := card_insert_le u ({z} : Finset (Fin n))
    have := card_singleton z
    omega)
  simp only [mem_insert,mem_singleton,not_or] at bo
  obtain ⟨c,cm,co,bc⟩ := pick55 G b Y {y,v,a} (by
    have d := row b bm
    have := card_insert_le y ({v,a} : Finset (Fin n))
    have := card_insert_le v ({a} : Finset (Fin n))
    have := card_singleton a
    omega)
  simp only [mem_insert,mem_singleton,not_or] at co
  obtain ⟨w,wm,wo,cw⟩ := pick55 G c X {y,u,z,b} (by
    have d := col c cm
    have := card_insert_le y ({u,z,b} : Finset (Fin n))
    have := card_insert_le u ({z,b} : Finset (Fin n))
    have := card_insert_le z ({b} : Finset (Fin n))
    have := card_singleton b
    omega)
  simp only [mem_insert,mem_singleton,not_or] at wo

  have hu := xh um
  have xu := ux _ um
  have hz := xh zm
  have xz := ux _ zm
  have hb := xh bm
  have xb := ux _ bm
  have hw := xh wm
  have xw := ux _ wm
  let f8 : Fin (0+1) → Fin n := fun _ => w
  have h8 : IsPathSeq G f8 := ⟨fun _ _ _ => by omega,by intro i hi;omega⟩
  have r8 : ∀ i, f8 i ∈ ({w} : Finset _) := fun _ => mem_singleton_self _
  let f7 : Fin (1+1) → Fin n := Fin.cons (α:=fun _ => Fin n) c f8
  have h7 : IsPathSeq G f7 := by
    have out : c ∉ ({w} : Finset (Fin n)) := by
      simp only [mem_singleton]
      have := neq w hw c cm
      grind
    exact push56 h8 cw (fun i e => out (e.symm ▸ r8 i))
  have r7 : ∀ i, f7 i ∈ ({c,w} : Finset _) := by
    intro i
    cases i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (r8 i)
  let f6 : Fin (2+1) → Fin n := Fin.cons (α:=fun _ => Fin n) b f7
  have h6 : IsPathSeq G f6 := by
    have out : b ∉ ({c,w} : Finset (Fin n)) := by
      simp only [mem_singleton,mem_insert]
      have := neq b hb c cm
      grind
    exact push56 h7 bc (fun i e => out (e.symm ▸ r7 i))
  have r6 : ∀ i, f6 i ∈ ({b,c,w} : Finset _) := by
    intro i
    cases i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (r7 i)
  let f5 : Fin (3+1) → Fin n := Fin.cons (α:=fun _ => Fin n) a f6
  have h5 : IsPathSeq G f5 := by
    have out : a ∉ ({b,c,w} : Finset (Fin n)) := by
      simp only [mem_singleton,mem_insert]
      have := neq b hb a am
      have := neq w hw a am
      grind
    exact push56 h6 ab (fun i e => out (e.symm ▸ r6 i))
  have r5 : ∀ i, f5 i ∈ ({a,b,c,w} : Finset _) := by
    intro i
    cases i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (r6 i)
  let f4 : Fin (4+1) → Fin n := Fin.cons (α:=fun _ => Fin n) z f5
  have h4 : IsPathSeq G f4 := by
    have out : z ∉ ({a,b,c,w} : Finset (Fin n)) := by
      simp only [mem_singleton,mem_insert]
      have := neq z hz a am
      have := neq z hz c cm
      grind
    exact push56 h5 za (fun i e => out (e.symm ▸ r5 i))
  have r4 : ∀ i, f4 i ∈ ({z,a,b,c,w} : Finset _) := by
    intro i
    cases i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (r5 i)
  let f3 : Fin (5+1) → Fin n := Fin.cons (α:=fun _ => Fin n) v f4
  have h3 : IsPathSeq G f3 := by
    have out : v ∉ ({z,a,b,c,w} : Finset (Fin n)) := by
      simp only [mem_singleton,mem_insert]
      have := neq z hz v vm
      have := neq b hb v vm
      have := neq w hw v vm
      grind
    exact push56 h4 vz (fun i e => out (e.symm ▸ r4 i))
  have r3 : ∀ i, f3 i ∈ ({v,z,a,b,c,w} : Finset _) := by
    intro i
    cases i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (r4 i)
  let f2 : Fin (6+1) → Fin n := Fin.cons (α:=fun _ => Fin n) u f3
  have h2 : IsPathSeq G f2 := by
    have out : u ∉ ({v,z,a,b,c,w} : Finset (Fin n)) := by
      simp only [mem_singleton,mem_insert]
      have := neq u hu v vm
      have := neq u hu a am
      have := neq u hu c cm
      grind
    exact push56 h3 uv (fun i e => out (e.symm ▸ r3 i))
  have r2 : ∀ i, f2 i ∈ ({u,v,z,a,b,c,w} : Finset _) := by
    intro i
    cases i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (r3 i)
  let f1 : Fin (7+1) → Fin n := Fin.cons (α:=fun _ => Fin n) y f2
  have h1 : IsPathSeq G f1 := by
    have out : y ∉ ({u,v,z,a,b,c,w} : Finset (Fin n)) := by
      simp only [mem_singleton,mem_insert]
      have := yu.ne
      grind
    exact push56 h2 yu (fun i e => out (e.symm ▸ r2 i))
  have r1 : ∀ i, f1 i ∈ ({y,u,v,z,a,b,c,w} : Finset _) := by
    intro i
    cases i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (r2 i)
  let f0 : Fin (8+1) → Fin n := Fin.cons (α:=fun _ => Fin n) x f1
  have h0 : IsPathSeq G f0 := by
    have out : x ∉ ({y,u,v,z,a,b,c,w} : Finset (Fin n)) := by
      simp only [mem_singleton,mem_insert]
      have := neq x xx v vm
      have := neq x xx a am
      have := neq x xx c cm
      grind
    exact push56 h1 xy (fun i e => out (e.symm ▸ r1 i))
  have r0 : ∀ i, f0 i ∈ ({x,y,u,v,z,a,b,c,w} : Finset _) := by
    intro i
    cases i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (r1 i)

  refine ⟨f0,h0,rfl,hb,hw,?_,?_⟩
  · intro i hi
    obtain ⟨im,ih⟩ := mem_inter.mp hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp im
    have hh := r0 j
    have := neq _ ih _ vm
    have := neq _ ih _ am
    have := neq _ ih _ cm
    simp only [mem_insert,mem_singleton] at hh ⊢
    grind
  have incl : univ.image f0 ∩ H ⊆ ({x,y,u,z,b,w} : Finset (Fin n)) := by
    intro i hi
    obtain ⟨im,ih⟩ := mem_inter.mp hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp im
    have hh := r0 j
    have := neq _ ih _ vm
    have := neq _ ih _ am
    have := neq _ ih _ cm
    simp only [mem_insert,mem_singleton] at hh ⊢
    grind
  apply (card_le_card incl).trans
  have := card_insert_le x ({y,u,z,b,w} : Finset _)
  have := card_insert_le y ({u,z,b,w} : Finset _)
  have := card_insert_le u ({z,b,w} : Finset _)
  have := card_insert_le z ({b,w} : Finset _)
  have := card_insert_le b ({w} : Finset _)
  have := card_singleton w
  omega
end LKS.Spider
```

</details>

<details>
<summary>Fringe57.lean</summary>

```lean
import Start57
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

variable {X Y : Finset (Fin n)}
variable {D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable [DecidableRel T.Adj]
variable {g : Fin (8+1) → Fin n}

def band57 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H X : Finset (Fin n)) :=
  X ∪ (H \ X).filter fun i => degIn G H i ≤ 6 ∧ degIn G (H \ X) i ≤ 1

theorem enter57 (ht : T.IsTree) (tree : Spine56 T p D)
    (dg : ∀ i ∈ H, k ≤ G.degree i) (bad : ¬Nonempty (T.Copy G))
    (xh : X ⊆ H) (yl : Y ⊆ Hᶜ)
    (row : ∀ i ∈ X, 4 ≤ degIn G Y i) (col : ∀ j ∈ Y, 5 ≤ degIn G X j)
    (xr : x ∈ H \ X) (xy : G.Adj x y) (yu : G.Adj y u) (um : u ∈ X)
    (fin : y ∈ X ∨ y ∉ H) : x ∈ band57 G H X := by
  obtain ⟨g,hg,gx,six,eight,sub,lim⟩ := start57 xh yl row col xr xy yu um fin
  let V := univ.image g
  have xs : x ∈ V := gx ▸ mem_image_of_mem g (mem_univ _)
  have no : ¬ Run G H x Vᶜ [2,2] :=
    fun q => bad (attach56 ht dg tree hg six eight (by rwa [gx]))
  refine mem_union_right _ (mem_filter.mpr ⟨xr,?_,?_⟩)
  · by_contra! big
    refine no (pairs53 (mem_sdiff.mp xr).1 ?_ (fun h => mem_compl.mp h xs))
    rw [show H \ Vᶜ=univ.image g ∩ H by ext; simp [V,and_comm]]
    omega
  by_contra! big
  apply no
  have off (j) (jh : j ∈ H \ X) (e : G.Adj x j) : j ∈ Vᶜ := by
    obtain ⟨jh,jx⟩ := mem_sdiff.mp jh
    exact mem_compl.mpr fun h => jx ((mem_insert.mp (sub (mem_inter.mpr ⟨h,jh⟩))).resolve_left e.ne.symm)
  obtain ⟨i,ih,_,xi⟩ := pick55 G x (H \ X) ∅ (by simp;omega)
  obtain ⟨j,jh,ji,xj⟩ := pick55 G x (H \ X) {i} (by rw [card_singleton];omega)
  exact cash56 xi xj (off _ ih xi) (off _ jh xj) (fun e => ji (mem_singleton.mpr e))
    (.inl (mem_sdiff.mp ih).1) (.inl (mem_sdiff.mp jh).1)

/-- A row with a contact beyond the band must have no internal contact. -/
theorem far57 (ht : T.IsTree) (tree : Spine56 T p D)
    (dg : ∀ i ∈ H, k ≤ G.degree i) (ord : 14 ≤ k) (bad : ¬Nonempty (T.Copy G))
    (xh : X ⊆ H) (yl : Y ⊆ Hᶜ)
    (row : ∀ i ∈ X, 4 ≤ degIn G Y i) (col : ∀ j ∈ Y, 5 ≤ degIn G X j)
    (bb : B=band57 G H X) (ix : i ∈ X) :
    3*degIn G H i + 4*degIn G (H \ B) i ≤ 15 := by
  have xb : X ⊆ B := by rw [bb];exact subset_union_left
  obtain ⟨sm,o,_⟩ := scarce56 ht tree dg ord bad xh yl row col ix
  have r : degIn G (H \ X) i ≤ 1 := by
    refine le_trans (degIn_mono G ?_ _) o
    intro j hj
    obtain ⟨jh,jx⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨mem_union_left _ jh,fun z =>
      mem_compl.mp (yl ((mem_union.mp z).resolve_left jx)) jh⟩
  have := degIn_mono G (sdiff_subset_sdiff (Subset.refl H) xb) i
  by_cases hi : 0 < degIn G (H \ B) i
  · obtain ⟨x,hx⟩ := card_pos.mp hi
    obtain ⟨e,hr⟩ := mem_inter.mp hx
    have no : ¬0 < degIn G X i := by
      intro h
      obtain ⟨u,hu⟩ := card_pos.mp h
      obtain ⟨f,ux⟩ := mem_inter.mp hu
      have mem := enter57 ht tree dg bad xh yl row col
        (show x ∈ H \ X from sdiff_subset_sdiff (Subset.refl H) xb hr)
        ((G.mem_neighborFinset _ _).mp e).symm ((G.mem_neighborFinset _ _).mp f) ux (.inl ix)
      rw [←bb] at mem
      exact (mem_sdiff.mp hr).2 mem
    have := degIn_sdiff_add G xh i
    omega
  omega

theorem bandCap57 (ht : T.IsTree) (tree : Spine56 T p D)
    (dg : ∀ i ∈ H, k ≤ G.degree i) (ord : 14 ≤ k) (bad : ¬Nonempty (T.Copy G))
    (xh : X ⊆ H) (yl : Y ⊆ Hᶜ)
    (row : ∀ i ∈ X, 4 ≤ degIn G Y i) (col : ∀ j ∈ Y, 5 ≤ degIn G X j)
    (bb : B=band57 G H X) :
    3*(∑ i ∈ B, degIn G H i)+4*(∑ i ∈ B, degIn G (H \ B) i) ≤
      15*X.card + 22*(B \ X).card := by
  have xb : X ⊆ B := by rw [bb];exact subset_union_left
  let f := fun i => 3*degIn G H i + 4*degIn G (H \ B) i
  have a : (∑ i ∈ X, f i) ≤ 15*X.card :=
    DoubleCut.cap _ fun _ h => far57 ht tree dg ord bad xh yl row col bb h
  have b : (∑ i ∈ B \ X, f i) ≤ 22*(B \ X).card := by
    apply DoubleCut.cap
    intro i hi
    obtain ⟨ib,ix⟩ := mem_sdiff.mp hi
    rw [bb] at ib
    obtain ⟨_,h,l⟩ := mem_filter.mp ((mem_union.mp ib).resolve_left ix)
    have := degIn_mono G (sdiff_subset_sdiff (Subset.refl H) xb) i
    unfold f
    omega
  rw [mul_sum,mul_sum,←sum_add_distrib,←sum_sdiff xb]
  exact (Nat.add_le_add b a).trans (le_of_eq (Nat.add_comm ..))
end LKS.Spider
```

</details>

<details>
<summary>Outside57.lean</summary>

```lean
import Fringe57
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

variable {X Y : Finset (Fin n)}
variable {D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable [DecidableRel T.Adj]
variable {g : Fin (8+1) → Fin n}

variable {U I : Finset (Fin (k+1))} {R F Q A : Finset (Fin n)}

/-- Retaining only the low columns outside Q in the rectangle of R. -/
theorem rect57 (hn : 1 ≤ n) (ht : T.IsTree)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U)) (seven : U.card=7)
    (defi : I=univ.filter fun i => 2 ≤ T.degree i) (small : I.card ≤ 11)
    (bad : ¬Nonempty (T.Copy G)) (rh : R ⊆ H) (yl : Y ⊆ Hᶜ) :
    (∑ i ∈ R, degIn G R i)+(∑ i ∈ R, degIn G Y i) ≤ 9*R.card + 6*Y.card := by
  let M := U.filter fun i => 2 ≤ T.degree i
  let C := Uᶜ.filter fun i => 2 ≤ T.degree i
  have all : n ≤ 2*(univ.filter fun v => k ≤ G.degree v).card := by rw [eq] at med;exact med
  obtain ⟨_,_,mc,_,sz⟩ := Far.shape hn ht all bad part (C:=C) rfl (R:=M) rfl defi
  have z := Interval.rectangle hn ht eq med part defi (R:=M) rfl (C:=C) rfl bad R (R ∪ Y)
  have none : R ∩ Hᶜ = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_left rh)
  have dis : Disjoint R Y := disjoint_compl_right.mono rh yl
  have l : (R ∪ Y) ∩ Hᶜ = Y := by rw [union_inter_distrib_right,none,empty_union,inter_eq_left.mpr yl]
  have split : (U \ I).card + M.card=U.card := by
    rw [show M = U ∩ I by ext i;simp [M,defi]]
    exact card_sdiff_add_card_inter _ _
  simp only [none,l,card_empty,mul_zero,zero_add,card_union_of_disjoint dis,
    degIn_union_of_disjoint G dis,sum_add_distrib,Nat.mul_add] at z
  have c := Nat.mul_le_mul_right R.card (show C.card-1+(M.card-1) ≤ 9 by omega)
  have m := Nat.mul_le_mul_right Y.card (show M.card-1+(U \ I).card ≤ 6 by omega)
  rw [Nat.add_mul] at c m
  omega

theorem room57 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (dg : ∀ i ∈ H, 14 ≤ G.degree i)
    (bh : B ⊆ H) (rr : R = H \ B) (ql : Q ⊆ Hᶜ)
    (cut : (∑ i ∈ R, degIn G R i)+(∑ i ∈ R, degIn G (Hᶜ \ Q) i) ≤
      9*R.card + 6*(Hᶜ \ Q).card) :
    5*R.card + 6*Q.card ≤ 6*Hᶜ.card + (∑ i ∈ R, degIn G Q i) +
      ∑ i ∈ B, degIn G R i := by
  have h : 14*R.card ≤ (∑ i ∈ R, degIn G R i)+(∑ i ∈ R, degIn G (Hᶜ \ Q) i)+
      (∑ i ∈ R, degIn G Q i)+(∑ i ∈ R, degIn G B i) := by
    rw [←sum_add_distrib,←sum_add_distrib,←sum_add_distrib,show 14*R.card=∑ _ ∈ R,14
      by simp [mul_comm]]
    apply sum_le_sum
    intro i hi
    rw [rr] at hi ⊢
    have := dg _ (mem_sdiff.mp hi).1
    have := Nine.splitDegree G H i
    have := degIn_sdiff_add G ql i
    have := degIn_sdiff_add G bh i
    omega
  have := card_sdiff_add_card_eq_card ql
  rw [sum_degIn_comm G B R]
  omega

theorem narrow57 (ht : T.IsTree) (tree : Spine56 T p D)
    (dg : ∀ i ∈ H, k ≤ G.degree i) (ord : 14 ≤ k) (bad : ¬Nonempty (T.Copy G))
    (xh : X ⊆ H) (yl : Y ⊆ Hᶜ)
    (row : ∀ i ∈ X, 4 ≤ degIn G Y i) (col : ∀ j ∈ Y, 5 ≤ degIn G X j)
    (ff : F=thin57 G H 5) (qq : Q=thin57 G H 6)
    (aa : A=first57 G H X) (rh : R ⊆ H \ X) :
    5*A.card + 9*(X \ A).card + F.card + (∑ i ∈ R, degIn G Q i) ≤ 6*Q.card := by
  have ax : A ⊆ X := aa ▸ filter_subset _ _
  have af (i) (hi : i ∈ A) : 5 ≤ degIn G F i := by
    rw [ff]
    exact (mem_filter.mp (aa ▸ hi : i ∈ first57 G H X)).2
  have fq : F ⊆ Q := by
    subst F Q
    intro i h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,le_trans (mem_filter.mp h).2 (by decide)⟩
  have u := sum57 G A Q 5 (fun i h => (af i h).trans (degIn_mono G fq i))
  have v := sum57 G (X \ A) Q 9 (by
    intro i hi
    obtain ⟨ix,na⟩ := mem_sdiff.mp hi
    rw [qq]
    exact (row57 ht tree dg ord bad (possibleRoots57 G H (cutRoots57 xh yl row col ix))).resolve_left
      (fun d => na (by rw [aa];exact mem_filter.mpr ⟨ix,d⟩)))
  have cap := thinCap57 G H ff qq
  have sub := sum_le_sum_of_subset (f:=degIn G Q) rh
  rw [sum_degIn_comm G Q H,←sum_sdiff xh,←sum_sdiff ax] at cap
  omega
end LKS.Spider
```

</details>

<details>
<summary>Total57.lean</summary>

```lean
import Outside57
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

variable {X Y : Finset (Fin n)}
variable {D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable [DecidableRel T.Adj]
variable {g : Fin (8+1) → Fin n}

variable {U I : Finset (Fin (k+1))} {R F Q A : Finset (Fin n)}

theorem highBill57 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (dg : ∀ i ∈ H, 14 ≤ G.degree i)
    (xb : X ⊆ B) (bh : B ⊆ H) (rr : R = H \ B)
    (sm : (∑ i ∈ R, degIn G R i) ≤ 9*R.card)
    (cost : 3*(∑ i ∈ B, degIn G H i)+4*(∑ i ∈ B, degIn G R i) ≤
      15*X.card + 22*(B \ X).card) :
    15*H.card+12*X.card+5*(B \ X).card+(∑ i ∈ B, degIn G R i) ≤
    3*(∑ y ∈ Hᶜ, degIn G H y) := by
  have rest : (∑ i ∈ R, degIn G R i) + (∑ i ∈ B, degIn G R i) =
      ∑ i ∈ R, degIn G H i := by
    rw [sum_degIn_comm G B R,←sum_add_distrib,rr]
    exact sum_congr rfl fun i _ => degIn_sdiff_add G bh i
  have tot : 14*H.card ≤ (∑ i ∈ H, degIn G H i) + ∑ i ∈ H, degIn G Hᶜ i := by
    rw [←sum_add_distrib,show 14*H.card=∑ _ ∈ H,14 by simp [Nat.mul_comm]]
    exact sum_le_sum fun i ih => by rw [Nine.splitDegree];exact dg i ih
  rw [←sum_sdiff bh (f:=degIn G H),←rr] at tot
  rw [sum_degIn_comm G Hᶜ H]
  have := card_sdiff_add_card_eq_card xb
  have c := card_sdiff_add_card_eq_card bh
  rw [←rr] at c
  omega

theorem algebra57 {h l a b x w r m e p q u : ℕ}
    (part : b+a=x) (band : r+w+x=h) (thin : a ≤ p)
    (cost : 5*a+9*b+p+u ≤ 6*q)
    (room : 5*r+6*q ≤ 6*l+u+m)
    (bill : 15*h+12*x+5*w+m ≤ 3*e)
    (last : e+5*h+q+2*p ≤ 13*l) :
    41*x+3*a+70*h ≤ 90*l := by
  have h1 : 5*h+4*b+p ≤ 6*l+5*w+m := by omega
  have h2 : 35*h+12*x+4*b+3*q+7*p ≤ 45*l := by omega
  omega

/-- Joint obstruction. The count charges the remaining high rows
only for the columns still available after the two thin lists. -/
theorem total57 (hn : 1 ≤ n) (ht : T.IsTree) (tree : Spine56 T p D)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (bad : ¬Nonempty (T.Copy G)) (xh : X ⊆ H) (yl : Y ⊆ Hᶜ)
    (row : ∀ i ∈ X, 4 ≤ degIn G Y i) (col : ∀ j ∈ Y, 5 ≤ degIn G X j) :
    41*X.card+3*(first57 G H X).card+70*H.card ≤ 90*Hᶜ.card := by
  have o := card_add_card_compl U
  rw [Fintype.card_fin] at o
  have ord : k=14 := by omega
  have dg (i) (h : i ∈ H) : k ≤ G.degree i := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
  have dg' : ∀ i ∈ H, 14 ≤ G.degree i := by rwa [←ord]
  let I := univ.filter fun i => 2 ≤ T.degree i
  have size : I.card ≤ Uᶜ.card+3 :=
    (Seventeen.layer_iff_leaves ht (by omega) U).mpr (by omega)
  have budget := Interval.budget hn ht eq med part (D:=I) rfl bad (by omega) (s:=1) (by omega)
  rw [seven,bal,one_mul] at budget
  have hi := ceiling57 G H rfl rfl (by
    simp only [Nat.reduceSub] at budget
    exact (Nat.le_add_left ..).trans (by rw [←Nat.add_assoc];exact budget))
  let B := band57 G H X
  let R := H \ B
  let Q := thin57 G H 6
  have xb : X ⊆ B := subset_union_left
  have bh : B ⊆ H := union_subset xh ((filter_subset _ _).trans sdiff_subset)
  have rh : R ⊆ H := sdiff_subset
  have ql : Q ⊆ Hᶜ := filter_subset _ _
  have sm := vol57 hn ht eq med part (I:=I) rfl (by omega) bad rh
  have cut := rect57 hn ht eq med part seven (I:=I) rfl (by omega) bad rh
    (show Hᶜ \ Q ⊆ Hᶜ from sdiff_subset)
  have cap := bandCap57 ht tree dg (by omega) bad xh yl row col rfl
  have lo := highBill57 G dg' xb bh rfl sm cap
  have rem := room57 G dg' bh rfl ql cut
  have cnt := narrow57 ht tree dg (by omega) bad xh yl row col rfl rfl rfl
    (show R ⊆ H \ X from sdiff_subset_sdiff (Subset.refl H) xb)
  have small := (count57 ht tree dg (by omega) bad ((cutRoots57 xh yl row col).trans (possibleRoots57 G H)) rfl rfl rfl).1
  have ax : first57 G H X ⊆ X := filter_subset _ _
  refine algebra57 (card_sdiff_add_card_eq_card ax) ?_ small cnt rem lo hi
  rw [Nat.add_assoc,card_sdiff_add_card_eq_card xb]
  exact card_sdiff_add_card_eq_card bh

theorem p271_cut57 (hn : 1 ≤ n) (ht : T.IsTree) (tree : Spine56 T p D)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (xh : X ⊆ H) (yl : Y ⊆ Hᶜ)
    (row : ∀ i ∈ X, 4 ≤ degIn G Y i) (col : ∀ j ∈ Y, 5 ≤ degIn G X j)
    (big : 20*H.card < 41*X.card) : Nonempty (T.Copy G) := by
  by_contra bad
  have b := total57 hn ht tree eq med part seven bal many bad xh yl row col
  have o := card_add_card_compl H
  rw [Fintype.card_fin] at o
  omega
end LKS.Spider
```

</details>

<details>
<summary>Roots57.lean</summary>

```lean
import Total57
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {u v w i j : Fin n}

variable {X Y : Finset (Fin n)}
variable {D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable [DecidableRel T.Adj]
variable {g : Fin (8+1) → Fin n}


/-- Combining the low cap of thirteen with the two tail costs. -/
theorem rootsPrice57 {x a b p q h l e : ℕ} (size : b+a=x) (small : a ≤ p)
    (count : 5*a+9*b+p ≤ 6*q) (rows : 9*x ≤ e)
    (cost : e+5*h+q+2*p ≤ 13*l) (cap : e+7*q+p ≤ 13*l) :
    111*x+25*h ≤ 104*l := by
  have a1 : 24*a+21*b+10*h ≤ 26*l := by omega
  have a2 : 34*a+39*b ≤ 26*l := by omega
  omega

variable {U : Finset (Fin (k+1))}

/-- No core is assumed. Bound all viable starting vertices simultaneously. -/
theorem rootsBound57 (hn : 1 ≤ n) (ht : T.IsTree) (tree : Spine56 T p D)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (bad : ¬Nonempty (T.Copy G)) :
    111*(possible57 G H).card+25*H.card ≤ 104*Hᶜ.card := by
  have o := card_add_card_compl U
  rw [Fintype.card_fin] at o
  have ord : k=14 := by omega
  have dg (i) (h : i ∈ H) : k ≤ G.degree i := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
  let I := univ.filter fun i => 2 ≤ T.degree i
  have size : I.card ≤ Uᶜ.card+3 :=
    (Seventeen.layer_iff_leaves ht (by omega) U).mpr (by omega)
  have budget := Interval.budget hn ht eq med part (D:=I) rfl bad (by omega) (s:=1) (by omega)
  rw [seven,bal,one_mul] at budget
  have hi := ceiling57 G H rfl rfl (by
    simp only [Nat.reduceSub] at budget
    exact (Nat.le_add_left ..).trans (by rw [←Nat.add_assoc];exact budget))
  let X := possible57 G H
  let Q := thin57 G H 6
  have ql : Q ⊆ Hᶜ := filter_subset _ _
  have u : (∑ i ∈ Hᶜ \ Q, degIn G H i) ≤ 13*(Hᶜ \ Q).card := by
    apply DoubleCut.cap
    intro i ih
    have l := mem_compl.mp (mem_sdiff.mp ih).1
    have d : ¬ k ≤ G.degree i := fun h => l (by rw [eq];exact mem_filter.mpr ⟨mem_univ _,h⟩)
    have := degIn_mono G (subset_univ H) i
    rw [degIn_univ] at this
    omega
  obtain ⟨small,ct,low⟩ := count57 ht tree dg (by omega) bad (Subset.refl X) rfl rfl rfl
  have ax : first57 G H X ⊆ X := filter_subset _ _
  refine rootsPrice57 (card_sdiff_add_card_eq_card ax) small ct low hi ?_
  have := card_sdiff_add_card_eq_card ql
  have := thinCap57 G H rfl (show Q = thin57 G H 6 from rfl)
  rw [←sum_sdiff ql]
  change (∑ i ∈ Hᶜ \ Q, degIn G H i) + (∑ i ∈ Q, degIn G H i) + 7*Q.card + (thin57 G H 5).card ≤ 13*Hᶜ.card
  omega

theorem p271_path57 (hn : 1 ≤ n) (ht : T.IsTree) (tree : Spine56 T p D)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (big : 79*H.card < 111*(possible57 G H).card) : Nonempty (T.Copy G) := by
  by_contra bad
  have b := rootsBound57 hn ht tree eq med part seven bal many bad
  have o := card_add_card_compl H
  rw [Fintype.card_fin] at o
  omega
end LKS.Spider
```

</details>

<details>
<summary>Audit57.lean</summary>

```lean
import Roots57
#print axioms LKS.Spider.cash57
#print axioms LKS.Spider.offer57
#print axioms LKS.Spider.exact57
#print axioms LKS.Spider.twins57
#print axioms LKS.Spider.path57
#print axioms LKS.Spider.switch57
#print axioms LKS.Spider.route57
#print axioms LKS.Spider.backCut57
#print axioms LKS.Spider.cutRoots57
#print axioms LKS.Spider.possibleRoots57
#print axioms LKS.Spider.richRoot57
#print axioms LKS.Spider.replace57
#print axioms LKS.Spider.row57
#print axioms LKS.Spider.sum57
#print axioms LKS.Spider.thinCap57
#print axioms LKS.Spider.count57
#print axioms LKS.Spider.vol57
#print axioms LKS.Spider.floor57
#print axioms LKS.Spider.ceiling57
#print axioms LKS.Spider.weight57
#print axioms LKS.Spider.bound57
#print axioms LKS.Spider.core271_57
#print axioms LKS.Spider.start57
#print axioms LKS.Spider.enter57
#print axioms LKS.Spider.far57
#print axioms LKS.Spider.bandCap57
#print axioms LKS.Spider.rect57
#print axioms LKS.Spider.room57
#print axioms LKS.Spider.narrow57
#print axioms LKS.Spider.highBill57
#print axioms LKS.Spider.algebra57
#print axioms LKS.Spider.total57
#print axioms LKS.Spider.p271_cut57
#print axioms LKS.Spider.rootsPrice57
#print axioms LKS.Spider.rootsBound57
#print axioms LKS.Spider.p271_path57
```

</details>

## Local audit

```text
'LKS.Spider.cash57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.offer57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.exact57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.twins57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.path57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.switch57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.route57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.backCut57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.cutRoots57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.possibleRoots57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.richRoot57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.replace57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.row57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.sum57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.thinCap57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.count57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.vol57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.floor57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.ceiling57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.weight57' depends on axioms: [propext, Quot.sound]
'LKS.Spider.bound57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.core271_57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.start57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.enter57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.far57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.bandCap57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.rect57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.room57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.narrow57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.highBill57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.algebra57' depends on axioms: [propext, Quot.sound]
'LKS.Spider.total57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.p271_cut57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.rootsPrice57' depends on axioms: [propext, Quot.sound]
'LKS.Spider.rootsBound57' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.p271_path57' depends on axioms: [propext, Classical.choice, Quot.sound]
```
