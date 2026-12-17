# Loebl–Komlós–Sós · LKS-62

[Previous note #2766884](https://lefttosolve.com/api/desk/board?problem=aist-loebl-komlos-sos-conjecture&since=2766883) · [LKS61 sources](LKS61.md)

DONE: LKS-62. Partial progress. Both P271 trees now embed at every host order if there are at most TWO alternating starts. The general case remains open. No official proof submission.

Use the LKS-61 notation. H consists of vertices of degree at least 14, L is its complement, h>=l. The two 15-vertex trees have classes 7,8 and Spine56. S and M denote high starts of simple 8-edge paths alternating high and low, respectively having all even positions high. Put t(y)=degree into H, D=sum over lows of max(0,5-t). Let Y be the lows with at least four contacts in H minus S, C=L minus Y.

1. Saturation. A simple u-i-z-j-v with three highs each seeing four columns of Y and i,j in Y lies in a K(4,t') incidence component of H versus Y, t'>=4. Pick distinct fresh end columns. A fourth high outside S at one end forces the opposite column into those four highs, or we extend to a forbidden start. Reverse and substitute to include the middle columns. The four highs Q are outside S. Every low touching Q sees no other highs. A common neighbour of Q and an external high outside M must lie IN Q (emptiness would be too strong).

2. With p such components and X any subset of M with no two ends of a mixed path, failure forces
|M|+h+2p <= l+D+2e(S,C),
18h+22p+11|X|+d(X) <= 15l+11D+22e(S,C),
where d(X) sums positive deficits from four contacts into (H minus M) union X over ALL vertices. Apply Lists.bound after deleting blocks and charge each block column once in D. No nonempty cut needed.

3. A different count closes small S. On Y with t>=5 the sum of min(6,t)-4 is at most h. Peel a column with at most two shared highs and pay with private highs. In the remaining core no high can see four columns, by rotating a path with four columns and three intervening highs. Each column pays at most t/3. Even with one extra arbitrary low of t=4, or one marked eligible column of t=5, we can reserve one more unit. Since failure requires sum min(6,t)>=5h by the two-tail budget, some low has t>=5 and at most three contacts outside S. Hence at least two starts touch it.

4. If |S|=2 take a witnessing alternating path from v. Its reverse starts at the other member. Every low neighbour of v outside the four used columns sees at most three highs by rotations (rotate62). In the capped sum, any column outside the eligible family has t<=5 and if t=5 must touch both starts. Thus sum min(6,t) + deg_L(v) <= 4l+h+8, charging at most two to each used column. This forces deg_L(v)<=8 whereas richRoot57 requires at least nine on failure. See p271_three62 and p271_62. Next: control rotations shared by three or more starts.

Lean 4.33.1, 37 local theorems, standard axioms only. Credits: @Rickxscz for the statement, @PhantasticUniverse for pathTree_isTree, GPT-6 Astra for the earlier Erdos 548 argument behind Lists.bound.

<details>
<summary>Path62.lean</summary>

```lean
import End61
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}


variable {u v w i j r : Fin n}
set_option maxHeartbeats 2200000 in
omit [DecidableRel G.Adj] in
theorem chain62 (xr : x ∈ H \ possible57 G H) (um : u ∈ H) (zm : z ∈ H)
    (bm : b ∈ H) (wm : w ∈ H) (ym : y ∈ Hᶜ) (vm : v ∈ Hᶜ)
    (am : a ∈ Hᶜ) (cm : c ∈ Hᶜ)
    (xy : G.Adj x y) (yu : G.Adj y u) (uv : G.Adj u v) (vz : G.Adj v z)
    (za : G.Adj z a) (ab : G.Adj a b) (bc : G.Adj b c) (cw : G.Adj c w)
    (uz : u ≠ z) (ub : u ≠ b) (zb : z ≠ b) (va : v ≠ a)
    (xo : x ∉ ({u,z,b} : Finset _)) (yo : y ∉ ({v,a} : Finset _))
    (co : c ∉ ({y,v,a} : Finset _)) (wo : w ∉ ({x,u,z,b} : Finset _)) : False := by
  classical
  have xx := (mem_sdiff.mp xr).1
  simp only [mem_insert,mem_singleton,not_or] at xo yo co wo
  apply (mem_sdiff.mp xr).2
  refine mem_filter.mpr ⟨xx,?_⟩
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
end LKS.Spider
```

</details>

<details>
<summary>Span62.lean</summary>

```lean
import Path62
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

variable {u v w i j r : Fin n}

structure Zig62 (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) (y u i z j v c : Fin n) : Prop where
  uh : u ∈ H
  zh : z ∈ H
  vh : v ∈ H
  yl : y ∈ Hᶜ
  il : i ∈ Hᶜ
  jl : j ∈ Hᶜ
  cl : c ∈ Hᶜ
  yu : G.Adj y u
  ui : G.Adj u i
  iz : G.Adj i z
  zj : G.Adj z j
  jv : G.Adj j v
  vc : G.Adj v c
  uz : u ≠ z
  uv : u ≠ v
  zv : z ≠ v
  ij : i ≠ j
  yi : y ≠ i
  yj : y ≠ j
  cy : c ≠ y
  ci : c ≠ i
  cj : c ≠ j

omit [DecidableRel G.Adj] in
theorem flip62 (t : Zig62 G H y u i z j v c) : Zig62 G H c v j z i u y :=
  ⟨t.vh,t.zh,t.uh,t.cl,t.jl,t.il,t.yl,t.vc.symm,t.jv.symm,t.zj.symm,t.iz.symm,
   t.ui.symm,t.yu.symm,t.zv.symm,t.uv.symm,t.uz.symm,t.ij.symm,t.cj,t.ci,t.cy.symm,t.yj,t.yi⟩

def zone62 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n))
    (i : Fin n) := G.neighborFinset i ∩ H

theorem cap62 (t : Zig62 G H y u i z j v c) (xr : x ∈ H \ possible57 G H)
    (xy : G.Adj x y) (xo : x ∉ ({u,z,v} : Finset _)) :
    zone62 G H c ⊆ {x,u,z,v} := by
  intro w wm
  by_contra wo
  exact chain62 xr t.uh t.zh t.vh (mem_inter.mp wm).2 t.yl t.il t.jl t.cl xy t.yu t.ui t.iz
    t.zj t.jv t.vc ((G.mem_neighborFinset _ _).mp (mem_inter.mp wm).1) t.uz t.uv t.zv t.ij xo
    (by simp [t.yi,t.yj]) (by simp [t.cy,t.ci,t.cj]) wo

theorem size62 (i : Fin n) (k : 4 ≤ degIn G (H \ possible57 G H) i)
    (q : zone62 G H i ⊆ X) (l : X.card ≤ 4) :
    zone62 G H i = X ∧ X ⊆ H \ possible57 G H ∧ X.card = 4 := by
  have e : G.neighborFinset i ∩ (H \ possible57 G H) ⊆ zone62 G H i :=
    inter_subset_inter (Subset.refl _) sdiff_subset
  have t := card_le_card (e.trans q)
  unfold degIn at k
  have eq := eq_of_subset_of_card_le (e.trans q) (by omega)
  exact ⟨eq_of_subset_of_card_le q (by have := card_le_card e; omega),
    fun _ m => (mem_inter.mp (eq.symm ▸ m : _ ∈ G.neighborFinset i ∩ (H \ possible57 G H))).2,
    by omega⟩

theorem pairBlock62 (t : Zig62 G H y u i z j v c)
    (ky : 4 ≤ degIn G (H \ possible57 G H) y)
    (kc : 4 ≤ degIn G (H \ possible57 G H) c) :
    ∃ x ∈ H \ possible57 G H, x ∉ ({u,z,v} : Finset _) ∧
      zone62 G H c = {x,u,z,v} ∧ zone62 G H y = {x,u,z,v} ∧
      ({x,u,z,v} : Finset _).card = 4 ∧ ({x,u,z,v} : Finset _) ⊆ H \ possible57 G H := by
  obtain ⟨x,xh,xo,yx⟩ := pick55 G y (H \ possible57 G H) {u,z,v} (by
    have := card_insert_le u ({z,v} : Finset _)
    have := card_insert_le z ({v} : Finset _)
    have := card_singleton v
    omega)
  have lim : ({x,u,z,v} : Finset _).card ≤ 4 := by
    have := card_insert_le x ({u,z,v} : Finset _)
    have := card_insert_le u ({z,v} : Finset _)
    have := card_insert_le z ({v} : Finset _)
    have := card_singleton v
    omega
  obtain ⟨ec,sub,sz⟩ := size62 _ kc (cap62 t xh yx.symm xo) lim
  have cx : G.Adj c x := (G.mem_neighborFinset _ _).mp (mem_inter.mp
    (ec.symm ▸ mem_insert_self _ _ : x ∈ zone62 G H c)).1
  have e : ({v,z,u} : Finset _) = {u,z,v} := by ext; simp; tauto
  have l := cap62 (flip62 t) xh cx.symm (by rwa [e])
  rw [e] at l
  exact ⟨x,xh,xo,ec,(size62 _ ky l lim).1,sz,sub⟩

end LKS.Spider
```

</details>

<details>
<summary>Fork62.lean</summary>

```lean
import Span62
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

variable {u v w i j r : Fin n}
noncomputable def good62 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :=
  Hᶜ.filter fun y => 4 ≤ degIn G (H \ possible57 G H) y

def Safe62 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H Y : Finset (Fin n)) :=
  (∀ i ∈ Y, i ∈ Hᶜ ∧ 4 ≤ degIn G H i) ∧
    ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → i ∈ safe61 G H ∨ j ∈ safe61 G H

theorem both62 (t : Zig62 G H y u i z j v c)
    (my : y ∈ safe61 G H) (mc : 4 ≤ degIn G H c) : False := by
  obtain ⟨_,ky,hy⟩ := mem_filter.mp my
  obtain ⟨x,xh,xo,yx⟩ := pick55 G y (H \ possible57 G H) {u,z,v} (by
    have := card_insert_le u ({z,v} : Finset _)
    have := card_insert_le z ({v} : Finset _)
    have := card_singleton v
    omega)
  have lim : ({x,u,z,v} : Finset _).card ≤ 4 := by
    have := card_insert_le x ({u,z,v} : Finset _)
    have := card_insert_le u ({z,v} : Finset _)
    have := card_insert_le z ({v} : Finset _)
    have := card_singleton v
    omega
  change 4 ≤ (zone62 G H c).card at mc
  have ec := eq_of_subset_of_card_le (cap62 t xh yx.symm xo) (lim.trans mc)
  have cx : G.Adj c x := (G.mem_neighborFinset _ _).mp (mem_inter.mp
    (ec.symm ▸ mem_insert_self _ _ : x ∈ zone62 G H c)).1
  have e : ({v,z,u} : Finset _) = {u,z,v} := by ext; simp; tauto
  have l := cap62 (flip62 t) xh cx.symm (by rwa [e])
  rw [e] at l
  have := (card_le_card l).trans lim
  change 5 ≤ (zone62 G H y).card at ky
  omega

theorem forbid62 (ok : Safe62 G H Y) (t : Zig62 G H y u i z j v c)
    (my : y ∈ Y) (mc : c ∈ Y) : False := by
  rcases ok.2 c mc y my t.cy with h|h
  · exact both62 (flip62 t) h (ok.1 _ my).2
  exact both62 t h (ok.1 _ mc).2

def twins62 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H Y : Finset (Fin n)) (y : Fin n) :=
  (zone62 G H y).filter fun a => 2 ≤ degIn G Y a

theorem second62 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H Y : Finset (Fin n))
    (y : Fin n) (s : 3 ≤ (twins62 G H Y y).card) (u z : Fin n) :
    ∃ v ∈ H, v ≠ u ∧ v ≠ z ∧ G.Adj v y ∧ ∃ c ∈ Y, c ≠ y ∧ G.Adj v c := by
  obtain ⟨v,m,o⟩ := not_subset.mp (show ¬ twins62 G H Y y ⊆ {u,z} from by
    intro k
    have := card_le_card k
    have := card_insert_le u ({z} : Finset _)
    have := card_singleton z
    omega)
  obtain ⟨a,b⟩ := mem_filter.mp m
  obtain ⟨c,cm,co,vc⟩ := pick55 G v Y {y} (by rw [card_singleton];omega)
  simp only [mem_insert,mem_singleton,not_or] at o co
  exact ⟨v,(mem_inter.mp a).2,o.1,o.2,((G.mem_neighborFinset _ _).mp (mem_inter.mp a).1).symm,c,cm,co,vc⟩

theorem hub62 (ok : Safe62 G H Y) (sp : Finset (Fin n)) (one : sp.card ≤ 1)
    (rep : ∀ i ∈ Y, i ∉ sp → 3 ≤ (twins62 G H Y i).card)
    (zh : z ∈ H) : degIn G Y z ≤ 3 := by
  by_contra! big
  have low (i) (im : i ∈ Y) : i ∈ Hᶜ := (ok.1 _ im).1
  obtain ⟨i,im,io,zi⟩ := pick55 G z Y sp (by omega)
  obtain ⟨u,uh,_,uz,ui,y,ym,yi,uy⟩ := second62 G H Y i (rep i im io) z z
  obtain ⟨j,jm,jo,zj⟩ := pick55 G z Y (insert i (insert y sp)) (by
    have := card_insert_le i (insert y sp)
    have := card_insert_le y sp
    omega)
  simp only [mem_insert,not_or] at jo
  obtain ⟨v,vh,vu,vz,vj,c,cm,cj,vc⟩ := second62 G H Y j (rep j jm jo.2.2) u z
  obtain ⟨w,wm,wo,zw⟩ := pick55 G z Y {i,y,j} (by
    have := card_insert_le i ({y,j} : Finset _)
    have := card_insert_le y ({j} : Finset _)
    have := card_singleton j
    omega)
  simp only [mem_insert,mem_singleton,not_or] at wo
  by_cases cy : c=y
  · subst c
    exact forbid62 ok (Zig62.mk uh vh zh (low i im) (low y ym) (low j jm) (low w wm)
      ui.symm uy vc.symm vj zj.symm zw vu.symm uz vz (Ne.symm jo.2.1) yi.symm (Ne.symm jo.1)
      wo.1 wo.2.1 wo.2.2) im wm
  by_cases ci : c=i
  · subst c
    exact forbid62 ok (Zig62.mk uh vh zh (low y ym) (low i im) (low j jm) (low w wm)
      uy.symm ui vc.symm vj zj.symm zw vu.symm uz vz (Ne.symm jo.1) yi (Ne.symm jo.2.1)
      wo.2.1 wo.1 wo.2.2) ym wm
  exact forbid62 ok (Zig62.mk uh zh vh (low y ym) (low i im) (low j jm) (low c cm)
    uy.symm ui zi.symm zj vj.symm vc uz vu.symm vz.symm (Ne.symm jo.1) yi (Ne.symm jo.2.1) cy ci cj) ym cm

end LKS.Spider
```

</details>

<details>
<summary>Weight62.lean</summary>

```lean
import Fork62
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

def mass62 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (i : Fin n) :=
  min 6 (degIn G H i) - 4

theorem prune62 {X Y : Finset (Fin n)} (ok : Safe62 G H Y) (sh : X ⊆ H)
    (support : ∀ i ∈ Y, zone62 G H i ⊆ X)
    (sp : B ⊆ Y) (one : B.card ≤ 1) (cheap : ∀ i ∈ B, degIn G H i ≤ 5) :
    (∑ i ∈ Y, mass62 G H i) + B.card ≤ X.card := by
  classical
  by_cases all : ∀ i ∈ Y, i ∉ B → 3 ≤ (twins62 G H Y i).card
  · have cap : (∑ v ∈ X, degIn G Y v) ≤ 3*X.card :=
      DoubleCut.cap _ fun _ m => hub62 ok B one all (sh m)
    rw [sum_degIn_comm] at cap
    have low : (∑ i ∈ Y, (3*mass62 G H i + if i ∈ B then 2 else 0)) ≤
        ∑ i ∈ Y, degIn G X i := by
      apply sum_le_sum
      intro i im
      have ge : 4 ≤ degIn G H i :=
        (ok.1 _ im).2
      have eq : degIn G H i ≤ degIn G X i := card_le_card fun j jm =>
        mem_inter.mpr ⟨(mem_inter.mp jm).1,support i im jm⟩
      unfold mass62
      split
      · have := cheap i (by assumption)
        omega
      · omega
    rw [sum_add_distrib,←mul_sum,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sp,
      sum_const,nsmul_eq_mul,Nat.cast_id] at low
    omega
  push Not at all
  obtain ⟨i,im,io,lt⟩ := all
  let P := zone62 G H i \ twins62 G H Y i
  have px : P ⊆ X := sdiff_subset.trans (support _ im)
  have sz : mass62 G H i ≤ P.card := by
    have k : P.card + (twins62 G H Y i).card = degIn G H i :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    unfold mass62
    omega
  have ok' : Safe62 G H (Y.erase i) :=
    ⟨fun _ m => ok.1 _ (mem_erase.mp m).2,fun j jm k km => ok.2 j (mem_erase.mp jm).2 k (mem_erase.mp km).2⟩
  have supp (j) (jm : j ∈ Y.erase i) : zone62 G H j ⊆ X \ P := by
    intro v vm
    obtain ⟨ne,jy⟩ := mem_erase.mp jm
    refine mem_sdiff.mpr ⟨support _ jy vm,?_⟩
    intro h
    obtain ⟨vi,no⟩ := mem_sdiff.mp h
    apply no
    refine mem_filter.mpr ⟨vi,?_⟩
    have sub : ({j,i} : Finset _) ⊆ G.neighborFinset v ∩ Y :=
      insert_subset (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1).symm,jy⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp vi).1).symm,im⟩))
    exact le_trans (by simp [ne]) (card_le_card sub)
  have sp' : B ⊆ Y.erase i := fun j jm =>
    mem_erase.mpr ⟨fun e => io (e ▸ jm),sp jm⟩
  have h := prune62 ok' (sdiff_subset.trans sh) supp sp' one cheap
  have := card_sdiff_add_card_eq_card px
  rw [←sum_erase_add _ _ im]
  omega
termination_by Y.card
decreasing_by exact card_lt_card (erase_ssubset im)

end LKS.Spider
```

</details>

<details>
<summary>Scale62.lean</summary>

```lean
import Weight62
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

theorem safeCost62 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :
    (∑ y ∈ safe61 G H, mass62 G H y) ≤ H.card := by
  have ok : Safe62 G H (safe61 G H) := by
    constructor
    · intro i im
      obtain ⟨il,k,_⟩ := mem_filter.mp im
      exact ⟨il,by omega⟩
    · exact fun _ im _ _ _ => .inl im
  simpa using prune62 ok (Subset.refl H) (fun _ _ => inter_subset_right)
    (empty_subset _) (by simp) (by simp)

theorem strictCost62 (xm : x ∈ Hᶜ ∧ 4 ≤ degIn G H x) (small : degIn G H x ≤ 5) :
    (∑ y ∈ safe61 G H, mass62 G H y) + 1 ≤ H.card := by
  let Z := insert x (safe61 G H)
  have ok : Safe62 G H Z := by
    constructor
    · intro i im
      rcases mem_insert.mp im with rfl|m
      · exact xm
      obtain ⟨il,k,_⟩ := mem_filter.mp m
      exact ⟨il,by omega⟩
    · intro i im j jm ne
      rcases mem_insert.mp im with rfl|m
      · exact .inr ((mem_insert.mp jm).resolve_left ne.symm)
      exact .inl m
  have k := prune62 ok (Subset.refl H) (fun _ _ => inter_subset_right)
    (singleton_subset_iff.mpr (mem_insert_self x (safe61 G H))) (by simp)
    (by intro i im; rwa [mem_singleton.mp im])
  rw [card_singleton] at k
  exact le_trans (Nat.add_le_add (sum_le_sum_of_subset (subset_insert x (safe61 G H))) (le_refl _)) k

def capCost62 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (y : Fin n) :=
  min 6 (degIn G H y)

theorem lossLower62 (hn : 1 ≤ n) (ht : T.IsTree)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (bad : ¬Nonempty (T.Copy G)) :
    5*H.card ≤ ∑ i ∈ Hᶜ, capCost62 G H i := by
  have o := card_add_card_compl U
  rw [Fintype.card_fin] at o
  let I := univ.filter fun i => 2 ≤ T.degree i
  have size : I.card ≤ Uᶜ.card+3 :=
    (Seventeen.layer_iff_leaves ht (by omega) U).mpr (by omega)
  have budget := Interval.budget hn ht eq med part (D:=I) rfl bad (by omega) (s:=1) (by omega)
  rw [seven,bal,one_mul] at budget
  have lo : 6*Hᶜ.card ≤ (∑ i ∈ Hᶜ, capCost62 G H i) +
      ∑ i ∈ Hᶜ, ((7-1 - degIn G H i) + (degIn G H i - (8-1))) := by
    rw [←sum_add_distrib,show 6*Hᶜ.card = ∑ _ ∈ Hᶜ,6 by simp [mul_comm]]
    apply sum_le_sum
    intro i _
    unfold capCost62
    omega
  omega

theorem scarce62 (med : Hᶜ.card ≤ H.card) (pos : 0 < H.card)
    (lo : 5*H.card ≤ ∑ i ∈ Hᶜ, capCost62 G H i) :
    ∃ i ∈ Hᶜ, 5 ≤ degIn G H i ∧ degIn G (H \ possible57 G H) i ≤ 3 := by
  by_contra! no
  let Y := safe61 G H
  have yl : Y ⊆ Hᶜ := filter_subset _ _
  have hi (i) (m : i ∈ Hᶜ \ Y) : degIn G H i ≤ 4 := by
    obtain ⟨il,out⟩ := mem_sdiff.mp m
    exact le_of_not_gt fun r => out (mem_filter.mpr ⟨il,r,no i il (by omega)⟩)
  have a : (∑ i ∈ Y, capCost62 G H i) = 4*Y.card+∑ i ∈ Y, mass62 G H i := by
    rw [show 4*Y.card = ∑ _ ∈ Y,4 by simp [mul_comm],←sum_add_distrib]
    apply sum_congr rfl
    intro i im
    have g := (mem_filter.mp im).2.1
    unfold capCost62 mass62
    omega
  have b : (∑ i ∈ Hᶜ \ Y, capCost62 G H i) ≤ 4*(Hᶜ \ Y).card :=
    DoubleCut.cap _ fun i im => (min_le_right ..).trans (hi i im)
  have e := card_sdiff_add_card_eq_card yl
  rw [←sum_sdiff yl,a] at lo
  have t : (∑ i ∈ Y, mass62 G H i) ≤ H.card := safeCost62 G H
  have gap (i) (m : i ∈ Hᶜ) (d : 4 ≤ degIn G H i) : 6 ≤ degIn G H i := by
    by_contra! l
    have im : i ∈ Hᶜ ∧ 4 ≤ degIn G H i := ⟨m,d⟩
    have p := strictCost62 im (by omega)
    unfold Y at *
    omega
  have b' : (∑ i ∈ Hᶜ \ Y, capCost62 G H i) ≤ 3*(Hᶜ \ Y).card := by
    apply DoubleCut.cap
    intro i im
    have := gap i (mem_sdiff.mp im).1
    have := hi i im
    unfold capCost62
    omega
  have c : 2*Y.card ≤ ∑ i ∈ Y, mass62 G H i := by
    rw [show 2*Y.card=∑ _ ∈ Y,2 by simp [mul_comm]]
    apply sum_le_sum
    intro i im
    have h := (mem_filter.mp im).2.1
    have := gap i (yl im) (by omega)
    unfold mass62
    omega
  omega

end LKS.Spider
```

</details>

<details>
<summary>Tile62.lean</summary>

```lean
import Scale62
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}


variable {u v w i j r : Fin n}
def Tile62 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H Q : Finset (Fin n)) :=
  Q.card=4 ∧ Q ⊆ H \ possible57 G H ∧
    4 ≤ ((good62 G H).filter fun i => zone62 G H i=Q).card

theorem inside62 (e : zone62 G H i = X) (m : z ∈ X) : G.Adj i z :=
  (G.mem_neighborFinset _ _).mp (mem_inter.mp (e.symm ▸ m : z ∈ zone62 G H i)).1

theorem tile62 (xh : X ⊆ H) (gy : Y ⊆ good62 G H) (heavy : ∀ i ∈ X, 4 ≤ degIn G Y i)
    (f : (pathTree 4).Copy G) (high : ∀ i ∈ central61, f i ∈ X)
    (low : ∀ i ∈ central61ᶜ, f i ∈ Y) :
    ∃ Q, Tile62 G H Q ∧ f 0 ∈ Q ∧ f 2 ∈ Q ∧ f 4 ∈ Q ∧
      zone62 G H (f 1)=Q ∧ zone62 G H (f 3)=Q := by
  have yl : Y ⊆ Hᶜ := gy.trans (filter_subset _ _)
  have g (i) (m : i ∈ Y) := (mem_filter.mp (gy m)).2
  let u := f 0
  let v := f 1
  let z := f 2
  let a := f 3
  let b := f 4
  have ux : u ∈ X := high 0 (by decide)
  have bx : b ∈ X := high 4 (by decide)
  have um := xh ux
  have zm : z ∈ H := xh (high 2 (by decide))
  have bm := xh bx
  have vm : v ∈ Hᶜ := yl (low 1 (by decide))
  have am : a ∈ Hᶜ := yl (low 3 (by decide))
  have uv : G.Adj u v := f.toHom.map_adj (show (pathTree 4).Adj 0 1 from .inl rfl)
  have vz : G.Adj v z := f.toHom.map_adj (show (pathTree 4).Adj 1 2 from .inl rfl)
  have za : G.Adj z a := f.toHom.map_adj (show (pathTree 4).Adj 2 3 from .inl rfl)
  have ab : G.Adj a b := f.toHom.map_adj (show (pathTree 4).Adj 3 4 from .inl rfl)
  have uz : u ≠ z := fun e => (by decide : (0 : Fin 5) ≠ 2) (f.injective e)
  have ub : u ≠ b := fun e => (by decide : (0 : Fin 5) ≠ 4) (f.injective e)
  have zb : z ≠ b := fun e => (by decide : (2 : Fin 5) ≠ 4) (f.injective e)
  have va : v ≠ a := fun e => (by decide : (1 : Fin 5) ≠ 3) (f.injective e)
  obtain ⟨y,yh,yo,yu'⟩ := pick55 G u Y {v,a} (by
    have := card_insert_le v ({a} : Finset _)
    have := card_singleton a
    have := heavy _ ux
    omega)
  have ym := yl yh
  have yu := yu'.symm
  obtain ⟨c,ch,co,bc⟩ := pick55 G b Y {y,v,a} (by
    have := card_insert_le y ({v,a} : Finset _)
    have := card_insert_le v ({a} : Finset _)
    have := card_singleton a
    have := heavy _ bx
    omega)
  have cm := yl ch

  simp only [mem_insert,mem_singleton,not_or] at yo co
  have vv : v ∈ Y := low 1 (by decide)
  have aa : a ∈ Y := low 3 (by decide)
  have t : Zig62 G H y u v z a b c :=
    ⟨um,zm,bm,ym,vm,am,cm,yu,uv,vz,za,ab,bc,uz,ub,zb,va,yo.1,yo.2,co.1,co.2.1,co.2.2⟩
  obtain ⟨r,rr,ro,ec,ey,sz,sub⟩ := pairBlock62 t (g y yh) (g c ch)
  have yz : G.Adj y z := inside62 ey (by simp)
  have cz : G.Adj c z := inside62 ec (by simp)
  have t1 : Zig62 G H v u y z a b c :=
    ⟨um,zm,bm,vm,ym,am,cm,uv.symm,yu.symm,yz,za,ab,bc,uz,ub,zb,t.yj,t.yi.symm,va,t.ci,t.cy,t.cj⟩
  have t2 : Zig62 G H y u v z c b a :=
    ⟨um,zm,bm,ym,vm,cm,am,yu,uv,vz,cz.symm,bc.symm,ab.symm,uz,ub,zb,t.ci.symm,t.yi,t.cy.symm,t.yj.symm,va.symm,t.cj.symm⟩
  let Q : Finset _ := {r,u,z,b}
  have ev : zone62 G H v=Q := by
    obtain ⟨_,_,_,e,h,_⟩ := pairBlock62 t1 (g v vv) (g c ch)
    exact h.trans (e.symm.trans ec)
  have ea : zone62 G H a=Q := by
    obtain ⟨_,_,_,e,h,_⟩ := pairBlock62 t2 (g y yh) (g a aa)
    exact e.trans (h.symm.trans ey)
  refine ⟨Q,⟨sz,sub,?_⟩,show u ∈ Q by simp [Q],show z ∈ Q by simp [Q],
    show b ∈ Q by simp [Q],ev,ea⟩
  have inc : ({c,y,v,a} : Finset _) ⊆ ((good62 G H).filter fun i => zone62 G H i=Q) :=
    insert_subset (mem_filter.mpr ⟨gy ch,ec⟩) (insert_subset (mem_filter.mpr ⟨gy yh,ey⟩)
      (insert_subset (mem_filter.mpr ⟨gy vv,ev⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨gy aa,ea⟩))))
  exact le_trans (by simp [t.cy,t.ci,t.cj,t.yi,t.yj,va]) (card_le_card inc)

end LKS.Spider
```

</details>

<details>
<summary>Seal62.lean</summary>

```lean
import Tile62
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}


variable {Q : Finset (Fin n)} {u v w i j r : Fin n}
omit [DecidableRel G.Adj] in
theorem tail62 (um : u ∈ H) (zm : z ∈ H) (bm : b ∈ H) (wm : w ∈ H)
    (vm : v ∈ Hᶜ) (am : a ∈ Hᶜ) (cm : c ∈ Hᶜ)
    (uv : G.Adj u v) (vz : G.Adj v z) (za : G.Adj z a) (ab : G.Adj a b)
    (bc : G.Adj b c) (cw : G.Adj c w)
    (uz : u ≠ z) (ub : u ≠ b) (zb : z ≠ b) (va : v ≠ a)
    (co : c ∉ ({v,a} : Finset _)) (wo : w ∉ ({u,z,b} : Finset _)) :
    ∃ B ⊆ ({u,v,z,a,b,c,w} : Finset _), Trail61 G H u w B := by
  simp only [mem_insert,mem_singleton,not_or] at co wo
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

  refine ⟨(univ.image f2).erase u,?_,f2,⟨h2.1,fun i hi => (h2.2 i hi).1⟩,rfl,rfl,um,zm,bm,wm,rfl⟩
  intro i im
  obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_erase.mp im).2
  exact r2 j

theorem three62 (X : Finset (Fin n)) (x : Fin n) (big : 4 ≤ X.card) :
    ∃ y ∈ X, ∃ z ∈ X, ∃ w ∈ X, y ≠ x ∧ z ≠ x ∧ z ≠ y ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z := by
  obtain ⟨y,ym,yo⟩ := not_subset.mp (show ¬ X ⊆ {x} from fun h => by
    have := card_le_card h; rw [card_singleton] at this; omega)
  obtain ⟨z,zm,zo⟩ := not_subset.mp (show ¬ X ⊆ {x,y} from fun h => by
    have := card_le_card h; have := card_insert_le x ({y} : Finset _); have := card_singleton y;omega)
  obtain ⟨w,wm,wo⟩ := not_subset.mp (show ¬ X ⊆ {x,y,z} from fun h => by
    have := card_le_card h; have := card_insert_le x ({y,z} : Finset _)
    have := card_insert_le y ({z} : Finset _); have := card_singleton z;omega)
  simp only [mem_insert,mem_singleton,not_or] at yo zo wo
  exact ⟨y,ym,z,zm,w,wm,yo,zo.1,zo.2,wo.1,wo.2.1,wo.2.2⟩

theorem seal62 (t : Tile62 G H Q) (uq : u ∈ Q)
    (xh : x ∈ H) (out : x ∉ Q) (xy : G.Adj x y) (yu : G.Adj y u) :
    y ∈ H ∧ (y ∈ Q ∨ x ∈ starts59 G H) := by
  classical
  obtain ⟨sz,sub,ct⟩ := t
  obtain ⟨z,zq,b,bq,w,wq,zu,bu,bz,wu,wz,wb⟩ := three62 Q u sz.ge
  obtain ⟨v,vm,a,am,c,cm,vy,ay,av,cy,cv,ca⟩ := three62 _ y ct
  have hi (i) (m : i ∈ Q) := (mem_sdiff.mp (sub m)).1
  have low (j) (m : j ∈ (good62 G H).filter fun i => zone62 G H i=Q) : j ∈ Hᶜ :=
    (mem_filter.mp (mem_filter.mp m).1).1
  have vu := inside62 (mem_filter.mp vm).2 uq
  have vz := inside62 (mem_filter.mp vm).2 zq
  have az := inside62 (mem_filter.mp am).2 zq
  have ab := inside62 (mem_filter.mp am).2 bq
  have cb := inside62 (mem_filter.mp cm).2 bq
  have cw := inside62 (mem_filter.mp cm).2 wq
  have xo (i) (m : i ∈ Q) : x ≠ i := fun e => out (e.symm ▸ m)
  have xl (i) (m : i ∈ Hᶜ) : x ≠ i := fun e => mem_compl.mp m (e ▸ xh)
  constructor
  · by_contra yl
    exact chain62 (sub wq) (hi b bq) (hi z zq) (hi u uq) xh (low c cm) (low a am)
      (low v vm) (mem_compl.mpr yl) cw.symm cb ab.symm az vz.symm vu yu.symm xy.symm
      bz bu zu av (by simp [wb,wz,wu]) (by simp [ca,cv])
      (by simp [cy.symm,ay.symm,vy.symm]) (by simp [xo _ wq,xo _ bq,xo _ zq,xo _ uq])
  · obtain ⟨B,bs,k⟩ := tail62 (hi _ uq) (hi _ zq) (hi _ bq) (hi _ wq)
      (low _ vm) (low _ am) (low _ cm) vu.symm vz az.symm ab cb.symm cw
      zu.symm bu.symm bz.symm av.symm (by simp [cv,ca]) (by simp [wu,wz,wb])
    by_cases h : y ∈ Q
    · exact .inl h
    right
    have yo (i) (m : i ∈ Q) : y ≠ i := fun e => h (e.symm ▸ m)
    by_contra no
    rcases block61 k (mem_sdiff.mpr ⟨xh,no⟩) (xo _ uq) xy yu with m|m
    · have := bs m
      simp [xo _ uq,xo _ zq,xo _ bq,xo _ wq,xl _ (low _ vm),xl _ (low _ am),xl _ (low _ cm)] at this
    · have := bs m
      simp [yu.ne,vy.symm,ay.symm,cy.symm,yo _ zq,yo _ bq,yo _ wq] at this
end LKS.Spider
```

</details>

<details>
<summary>Group62.lean</summary>

```lean
import Seal62
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

variable {Q W : Finset (Fin n)}

theorem same62 (t : Tile62 G H Q) (a : x ∈ Q) (g : y ∈ good62 G H)
    (e : G.Adj x y) : zone62 G H y = Q := by
  refine (size62 _ (mem_filter.mp g).2 ?_ t.1.le).1
  intro z zm
  obtain ⟨m,zh⟩ := mem_inter.mp zm
  by_contra out
  exact mem_compl.mp (mem_filter.mp g).1
    (seal62 t a zh out ((G.mem_neighborFinset _ _).mp m).symm e.symm).1

theorem unique62 (t : Tile62 G H Q) (s : Tile62 G H W) (a : x ∈ Q) (b : x ∈ W) :
    Q=W := by
  obtain ⟨i,im⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<4) t.2.2)
  obtain ⟨g,e⟩ := mem_filter.mp im
  exact e.symm.trans (same62 s b g (inside62 e a).symm)

noncomputable def clan62 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) := by
  classical
  exact H.powerset.filter (Tile62 G H)

noncomputable def rows62 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :=
  (clan62 G H).biUnion id

noncomputable def cols62 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :=
  (good62 G H).filter fun y => zone62 G H y ∈ clan62 G H

theorem union62 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :
    rows62 G H ⊆ H ∧ (rows62 G H).card=4*(clan62 G H).card ∧
    4*(clan62 G H).card ≤ (cols62 G H).card := by
  classical
  have tile (Q) (m : Q ∈ clan62 G H) : Tile62 G H Q := (mem_filter.mp m).2
  refine ⟨?_,?_,?_⟩
  · intro i im
    obtain ⟨q,qm,m⟩ := mem_biUnion.mp im
    exact (mem_sdiff.mp ((tile _ qm).2.1 m)).1
  · unfold rows62
    rw [card_biUnion]
    · rw [show 4*(clan62 G H).card=∑ _ ∈ clan62 G H,4 by simp [mul_comm]]
      exact sum_congr rfl fun i m => (tile i m).1
    intro i im j jm ne
    exact Finset.disjoint_left.mpr fun _ a b => ne (unique62 (tile i im) (tile j jm) a b)
  let F (q : Finset (Fin n)) := (good62 G H).filter fun i => zone62 G H i=q
  have inc : (clan62 G H).biUnion F ⊆ cols62 G H := by
    intro i m
    obtain ⟨q,qm,f⟩ := mem_biUnion.mp m
    exact mem_filter.mpr ⟨(mem_filter.mp f).1,(mem_filter.mp f).2.symm ▸ qm⟩
  apply le_trans _ (card_le_card inc)
  rw [card_biUnion]
  · rw [show 4*(clan62 G H).card=∑ _ ∈ clan62 G H,4 by simp [mul_comm]]
    exact sum_le_sum fun i m => (tile i m).2.2
  intro i _ j _ ne
  exact Finset.disjoint_left.mpr fun _ a b => ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)

theorem column62 (ym : y ∈ cols62 G H) : degIn G H y = 4 := by
  classical
  exact (show Tile62 G H (zone62 G H y) from (mem_filter.mp (mem_filter.mp ym).2).2).1

theorem off62 (im : x ∈ rows62 G H) (ym : y ∈ good62 G H) (e : G.Adj x y) :
    y ∈ cols62 G H := by
  classical
  obtain ⟨q,qm,xq⟩ := mem_biUnion.mp im
  have t : Tile62 G H q := (mem_filter.mp qm).2
  exact mem_filter.mpr ⟨ym,(same62 t xq ym e).symm ▸ qm⟩

theorem remainder62 (ax : X ⊆ H \ rows62 G H) (gy : Y ⊆ good62 G H)
    (heavy : ∀ i ∈ X, 4 ≤ degIn G Y i) :
    (∑ i ∈ X, degIn G Y i) ≤ X.card+2*Y.card := by
  classical
  have p := Lists.bound _ (pathTree_isTree 4) (by simp) central61 (by
    intro i j e
    change i.val+1=j.val ∨ j.val+1=i.val at e
    revert e
    revert j i
    decide) G X Y (by
      rintro ⟨f,a,b⟩
      obtain ⟨q,t,m,_⟩ := tile62 (ax.trans sdiff_subset) gy heavy f a b
      have cm : q ∈ clan62 G H := mem_filter.mpr ⟨mem_powerset.mpr
        (t.2.1.trans sdiff_subset),t⟩
      exact (mem_sdiff.mp (ax (a 0 (by decide)))).2 (mem_biUnion.mpr ⟨q,cm,m⟩))
  rw [show central61.card=3 by decide,show central61ᶜ.card=2 by decide] at p
  simpa [degIn] using p

end LKS.Spider
```

</details>

<details>
<summary>Count62.lean</summary>

```lean
import Group62
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

theorem count62 (eY : Y=good62 G H) (eX : X=rows62 G H) (eB : B=cols62 G H)
    (A : Finset (Fin n)) (eA : A=core61 G (H \ X) (Y \ B))
    (pay : ∀ i ∈ starts59 G H, 5 ≤ degIn G Hᶜ i) :
    (∑ i ∈ Hᶜ, degIn G H i)+2*A.card ≤ 3*(H \ X).card+2*(Y \ B).card+
       4*B.card+(∑ i ∈ Hᶜ \ Y, degIn G H i) ∧
    2*(starts59 G H).card ≤ 2*A.card+2*X.card+(∑ i ∈ Hᶜ \ Y, degIn G H i) := by
  classical
  subst X Y B A
  let Y := good62 G H
  let B := cols62 G H
  let X := rows62 G H
  let A := core61 G (H \ X) (Y \ B)
  let M := starts59 G H
  have yl : Y ⊆ Hᶜ := filter_subset _ _
  have byy : B ⊆ Y := filter_subset _ _
  have xh : X ⊆ H := (union62 G H).1
  have ax : A ⊆ H \ X := filter_subset _ _
  have mh : M ⊆ H := filter_subset _ _
  have light (i) (ih : i ∈ H \ X) (out : i ∉ A) : degIn G (Y \ B) i ≤ 3 :=
    le_of_not_gt fun t => out (mem_filter.mpr ⟨ih,t⟩)
  constructor
  · have col : (∑ i ∈ B, degIn G H i) = 4*B.card := by
      rw [show 4*B.card=∑ _ ∈ B,4 by simp [mul_comm]]
      exact sum_congr rfl fun _ m => column62 m
    have z : (∑ i ∈ X, degIn G (Y \ B) i) = 0 := by
      apply sum_eq_zero
      intro i im
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro j jm
      obtain ⟨e,m⟩ := mem_inter.mp jm
      exact (mem_sdiff.mp m).2 (off62 im (mem_sdiff.mp m).1 ((G.mem_neighborFinset _ _).mp e))
    have b := remainder62 ax (show Y \ B ⊆ good62 G H from sdiff_subset)
      (fun _ m => (mem_filter.mp m).2)
    have s : (∑ i ∈ (H \ X) \ A, degIn G (Y \ B) i) ≤ 3*((H \ X) \ A).card :=
      DoubleCut.cap _ fun i im => light i (mem_sdiff.mp im).1 (mem_sdiff.mp im).2
    have := card_sdiff_add_card_eq_card ax
    rw [←sum_sdiff yl,←sum_sdiff byy,col,sum_degIn_comm G (Y \ B) H,←sum_sdiff xh,z,←sum_sdiff ax]
    unfold A X B Y at *
    omega
  have b : 2*(M \ (A ∪ X)).card ≤ ∑ i ∈ Hᶜ \ Y, degIn G H i := by
    rw [sum_degIn_comm]
    refine le_trans (sum57 _ _ _ _ ?_) (sum_le_sum_of_subset (sdiff_subset.trans mh))
    intro i im
    obtain ⟨m,o⟩ := mem_sdiff.mp im
    have out : i ∉ X := fun z => o (mem_union_right _ z)
    have h := light i (mem_sdiff.mpr ⟨mh m,out⟩) (fun z => o (mem_union_left _ z))
    have t := pay _ m
    have e : G.neighborFinset i ∩ Hᶜ ⊆
        (G.neighborFinset i ∩ (Hᶜ \ Y)) ∪ (G.neighborFinset i ∩ (Y \ B)) := by
      intro j jm
      obtain ⟨a,l⟩ := mem_inter.mp jm
      by_cases w : j ∈ Y
      · refine mem_union_right _ (mem_inter.mpr ⟨a,mem_sdiff.mpr ⟨w,fun f => out ?_⟩⟩)
        exact mem_biUnion.mpr ⟨zone62 G H j,(mem_filter.mp f).2,
          mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp a).symm,mh m⟩⟩
      exact mem_union_left _ (mem_inter.mpr ⟨a,mem_sdiff.mpr ⟨l,w⟩⟩)
    have := (card_le_card e).trans (card_union_le _ _)
    unfold degIn at h t ⊢
    omega
  have := card_sdiff_add_card_inter M (A ∪ X)
  have := (card_le_card (show M ∩ (A ∪ X) ⊆ A ∪ X from inter_subset_right)).trans (card_union_le _ _)
  unfold M A X B Y at *
  omega

end LKS.Spider
```

</details>

<details>
<summary>Tax62.lean</summary>

```lean
import Count62
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

theorem bill62 (im : x ∈ Hᶜ \ good62 G H) :
    degIn G H x ≤ 1+(5-degIn G H x)+2*degIn G (possible57 G H) x := by
  let S := possible57 G H
  have sub : G.neighborFinset x ∩ H ⊆
      (G.neighborFinset x ∩ (H \ S)) ∪ (G.neighborFinset x ∩ S) := by
    intro j jm
    simp only [mem_inter,mem_union,mem_sdiff] at jm ⊢
    tauto
  have t : degIn G H x ≤ degIn G (H \ S) x+degIn G S x :=
    (card_le_card sub).trans (card_union_le _ _)
  have no : ¬4 ≤ degIn G (H \ S) x :=
    fun h => (mem_sdiff.mp im).2 (mem_filter.mpr ⟨(mem_sdiff.mp im).1,h⟩)
  unfold S at *
  omega

theorem tax62 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :
    (cols62 G H).card + (∑ i ∈ Hᶜ \ good62 G H, degIn G H i) ≤
      (Hᶜ \ good62 G H).card + loss60 G H +
      2*∑ i ∈ Hᶜ \ good62 G H, degIn G (possible57 G H) i := by
  have u := sum_le_sum (s:=Hᶜ \ good62 G H) (fun _ im => bill62 im)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one] at u
  have d : loss60 G H = ∑ i ∈ Hᶜ, (5-degIn G H i) := by
    apply sum_subset (show thin57 G H 5 ⊆ Hᶜ from filter_subset _ _)
    intro i im out
    have : ¬degIn G H i ≤ 5 := fun h => out (mem_filter.mpr ⟨im,h⟩)
    omega
  rw [←sum_sdiff (show good62 G H ⊆ Hᶜ from filter_subset _ _),
    ←sum_sdiff (show cols62 G H ⊆ good62 G H from filter_subset _ _)] at d
  have c : (∑ i ∈ cols62 G H, (5-degIn G H i)) = (cols62 G H).card := by
    rw [show (cols62 G H).card=∑ _ ∈ cols62 G H,1 by simp]
    exact sum_congr rfl fun i im => by rw [column62 im]
  simp only [Nat.cast_id] at u
  omega

theorem raw62 (lo : 5*H.card ≤ ∑ i ∈ Hᶜ, capCost62 G H i)
    (pay : ∀ i ∈ starts59 G H, 5 ≤ degIn G Hᶜ i) :
    (starts59 G H).card+H.card+2*(clan62 G H).card+(Hᶜ \ good62 G H).card ≤
    Hᶜ.card+(cols62 G H).card+∑ i ∈ Hᶜ \ good62 G H, degIn G H i := by
  obtain ⟨a,b⟩ := count62 rfl rfl rfl _ rfl pay
  have u : 5*H.card ≤ ∑ i ∈ Hᶜ, degIn G H i :=
    lo.trans (sum_le_sum fun _ _ => min_le_right ..)
  obtain ⟨xh,sz,_⟩ := union62 G H
  have := card_sdiff_add_card_eq_card xh
  have := card_sdiff_add_card_eq_card (show good62 G H ⊆ Hᶜ from filter_subset _ _)
  have := card_sdiff_add_card_eq_card (show cols62 G H ⊆ good62 G H from filter_subset _ _)
  omega

end LKS.Spider
```

</details>

<details>
<summary>Parity62.lean</summary>

```lean
import Tax62
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}


variable {g : Fin (8+1) → Fin n}
set_option maxHeartbeats 1600000 in
omit [DecidableRel G.Adj] in
theorem parity62 (hg : IsPathSeq (Edge57 G H) g) (h0 : g 0 ∈ H) (h8 : g 8 ∈ H)
    (lim : (univ.image g ∩ H).card ≤ 5) :
    g 1 ∈ Hᶜ ∧ g 2 ∈ H ∧ g 3 ∈ Hᶜ ∧ g 4 ∈ H ∧ g 5 ∈ Hᶜ ∧ g 6 ∈ H ∧ g 7 ∈ Hᶜ := by
  classical
  have he : (univ.image g ∩ H).card = ∑ i ∈ univ.image g, if i ∈ H then 1 else 0 := by rw [←sum_filter,filter_mem_eq_inter];simp
  rw [he,sum_image (hg.1.injOn)] at lim
  rw [show (univ : Finset (Fin (8+1))) = {0,1,2,3,4,5,6,7,8} by decide,sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),sum_singleton] at lim

  have a1 : g 1 ∈ H ∨ g 2 ∈ H := (hg.2 1 (by decide)).2
  have a2 : g 2 ∈ H ∨ g 3 ∈ H := (hg.2 2 (by decide)).2
  have a3 : g 3 ∈ H ∨ g 4 ∈ H := (hg.2 3 (by decide)).2
  have a4 : g 4 ∈ H ∨ g 5 ∈ H := (hg.2 4 (by decide)).2
  have a5 : g 5 ∈ H ∨ g 6 ∈ H := (hg.2 5 (by decide)).2
  have a6 : g 6 ∈ H ∨ g 7 ∈ H := (hg.2 6 (by decide)).2
  simp only [mem_compl]
  grind

end LKS.Spider
```

</details>

<details>
<summary>Two62.lean</summary>

```lean
import Parity62
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}


variable {g : Fin (8+1) → Fin n}

set_option maxHeartbeats 1200000 in
theorem rotate62 (hg : IsPathSeq (Edge57 G H) g) (h0 : g 0 ∈ H) (h8 : g 8 ∈ H)
    (lim : (univ.image g ∩ H).card ≤ 5) (sm : (possible57 G H).card ≤ 2)
    (hy : y ∈ Hᶜ) (ey : G.Adj (g 0) y) (yo : y ∉ ({g 1,g 3,g 5,g 7} : Finset _)) :
    degIn G H y ≤ 3 := by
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
  have s0 : g 0 ∈ possible57 G H := mem_filter.mpr ⟨h0,g,hg,rfl,h6,h8,lim⟩
  have s8 : g 8 ∈ possible57 G H := by
    by_contra no
    exact chain62
      (mem_sdiff.mpr ⟨h8,no⟩) h6 h4 h2 h0 h7 h5 h3 h1
      e7.symm e6.symm e5.symm e4.symm e3.symm e2.symm e1.symm e0.symm
      (hg.1.ne (by decide : (6 : Fin 9) ≠ 4)) (hg.1.ne (by decide : (6 : Fin 9) ≠ 2)) (hg.1.ne (by decide : (4 : Fin 9) ≠ 2)) (hg.1.ne (by decide : (5 : Fin 9) ≠ 3))
      (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨(hg.1.ne (by decide : (8 : Fin 9) ≠ 6)),(hg.1.ne (by decide : (8 : Fin 9) ≠ 4)),(hg.1.ne (by decide : (8 : Fin 9) ≠ 2))⟩)
      (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨(hg.1.ne (by decide : (7 : Fin 9) ≠ 5)),(hg.1.ne (by decide : (7 : Fin 9) ≠ 3))⟩)
      (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨(hg.1.ne (by decide : (1 : Fin 9) ≠ 7)),(hg.1.ne (by decide : (1 : Fin 9) ≠ 5)),(hg.1.ne (by decide : (1 : Fin 9) ≠ 3))⟩)
      (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨(hg.1.ne (by decide : (0 : Fin 9) ≠ 8)),(hg.1.ne (by decide : (0 : Fin 9) ≠ 6)),(hg.1.ne (by decide : (0 : Fin 9) ≠ 4)),(hg.1.ne (by decide : (0 : Fin 9) ≠ 2))⟩)
  have eq : ({g 0,g 8} : Finset _) = possible57 G H := eq_of_subset_of_card_le
    (insert_subset s0 (singleton_subset_iff.mpr s8)) (by
      rw [card_insert_of_notMem (by simpa using (hg.1.ne (by decide : (0 : Fin 9) ≠ 8))),card_singleton]
      exact sm)
  have rs : g 2 ∈ H \ possible57 G H := mem_sdiff.mpr ⟨h2,by
    rw [←eq]
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨hg.1.ne (by decide),hg.1.ne (by decide)⟩⟩
  simp only [mem_insert,mem_singleton,not_or] at yo
  obtain ⟨ny1,ny3,ny5,ny7⟩ := yo
  have sub : zone62 G H y ⊆ {g 0,g 2,g 6} := by
    intro x xm
    obtain ⟨e,hx⟩ := mem_inter.mp xm
    have ed := (G.mem_neighborFinset _ _).mp e
    by_contra out
    simp only [mem_insert,mem_singleton,not_or] at out
    obtain ⟨nx0,nx2,nx6⟩ := out
    by_cases nx8 : x=g 8
    · subst x
      exact chain62
        rs h4 h6 h8 h0 h3 h5 h7 hy
        e2 e3 e4 e5 e6 e7 ed.symm ey.symm
        (hg.1.ne (by decide : (4 : Fin 9) ≠ 6)) (hg.1.ne (by decide : (4 : Fin 9) ≠ 8)) (hg.1.ne (by decide : (6 : Fin 9) ≠ 8)) (hg.1.ne (by decide : (5 : Fin 9) ≠ 7))
        (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨(hg.1.ne (by decide : (2 : Fin 9) ≠ 4)),(hg.1.ne (by decide : (2 : Fin 9) ≠ 6)),(hg.1.ne (by decide : (2 : Fin 9) ≠ 8))⟩)
        (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨(hg.1.ne (by decide : (3 : Fin 9) ≠ 5)),(hg.1.ne (by decide : (3 : Fin 9) ≠ 7))⟩)
        (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨ny3,ny5,ny7⟩)
        (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨(hg.1.ne (by decide : (0 : Fin 9) ≠ 2)),(hg.1.ne (by decide : (0 : Fin 9) ≠ 4)),(hg.1.ne (by decide : (0 : Fin 9) ≠ 6)),(hg.1.ne (by decide : (0 : Fin 9) ≠ 8))⟩)
    by_cases nx4 : x=g 4
    · subst x
      exact chain62
        rs h0 h4 h6 h8 h1 hy h5 h7
        e1.symm e0.symm ey ed e4 e5 e6 e7
        (hg.1.ne (by decide : (0 : Fin 9) ≠ 4)) (hg.1.ne (by decide : (0 : Fin 9) ≠ 6)) (hg.1.ne (by decide : (4 : Fin 9) ≠ 6)) ny5
        (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨(hg.1.ne (by decide : (2 : Fin 9) ≠ 0)),(hg.1.ne (by decide : (2 : Fin 9) ≠ 4)),(hg.1.ne (by decide : (2 : Fin 9) ≠ 6))⟩)
        (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨(Ne.symm ny1),(hg.1.ne (by decide : (1 : Fin 9) ≠ 5))⟩)
        (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨(hg.1.ne (by decide : (7 : Fin 9) ≠ 1)),(Ne.symm ny7),(hg.1.ne (by decide : (7 : Fin 9) ≠ 5))⟩)
        (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨(hg.1.ne (by decide : (8 : Fin 9) ≠ 2)),(hg.1.ne (by decide : (8 : Fin 9) ≠ 0)),(hg.1.ne (by decide : (8 : Fin 9) ≠ 4)),(hg.1.ne (by decide : (8 : Fin 9) ≠ 6))⟩)
    have off : x ∈ H \ possible57 G H :=
      mem_sdiff.mpr ⟨hx,by rw [←eq];simp [nx0,nx8]⟩
    exact chain62
      off h0 h2 h4 h6 hy h1 h3 h5
      ed.symm ey.symm e0 e1 e2 e3 e4 e5
      (hg.1.ne (by decide : (0 : Fin 9) ≠ 2)) (hg.1.ne (by decide : (0 : Fin 9) ≠ 4)) (hg.1.ne (by decide : (2 : Fin 9) ≠ 4)) (hg.1.ne (by decide : (1 : Fin 9) ≠ 3))
      (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨nx0,nx2,nx4⟩)
      (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨ny1,ny3⟩)
      (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨(Ne.symm ny5),(hg.1.ne (by decide : (5 : Fin 9) ≠ 1)),(hg.1.ne (by decide : (5 : Fin 9) ≠ 3))⟩)
      (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨(Ne.symm nx6),(hg.1.ne (by decide : (6 : Fin 9) ≠ 0)),(hg.1.ne (by decide : (6 : Fin 9) ≠ 2)),(hg.1.ne (by decide : (6 : Fin 9) ≠ 4))⟩)
  apply (card_le_card sub).trans
  have := card_insert_le (g 0) ({g 2,g 6} : Finset _)
  have := card_insert_le (g 2) ({g 6} : Finset _)
  have := card_singleton (g 6)
  omega

end LKS.Spider
```

</details>

<details>
<summary>Expense62.lean</summary>

```lean
import Two62
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

theorem split62 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H S : Finset (Fin n)) (x : Fin n) :
    degIn G H x ≤ degIn G (H \ S) x+degIn G S x := by
  have sub : G.neighborFinset x ∩ H ⊆
      (G.neighborFinset x ∩ (H \ S)) ∪ (G.neighborFinset x ∩ S) := by
    intro j jm
    simp only [mem_inter,mem_union,mem_sdiff] at jm ⊢
    tauto
  exact (card_le_card sub).trans (card_union_le _ _)

theorem twoCost62 (sm : (possible57 G H).card ≤ 2) (xm : x ∈ possible57 G H) :
    (∑ y ∈ Hᶜ, capCost62 G H y) + degIn G Hᶜ x ≤ 4*Hᶜ.card+H.card+8 := by
  classical
  obtain ⟨g,hg,rfl,_,h8,lim⟩ := (mem_filter.mp xm).2
  let S := possible57 G H
  let P : Finset _ := {g 1,g 3,g 5,g 7}
  let Y := safe61 G H
  let N := G.neighborFinset (g 0)
  have sm' : S.card ≤ 2 := sm
  have point (y) (yl : y ∈ Hᶜ) :
      capCost62 G H y + (if y ∈ N then 1 else 0) ≤
      4 + (if y ∈ Y then mass62 G H y else 0) + (if y ∈ P then 2 else 0) := by
    have h : y ∈ N → y ∉ P → degIn G H y ≤ 3 :=
      fun m out => rotate62 hg (mem_filter.mp xm).1 h8 lim sm yl ((G.mem_neighborFinset _ _).mp m) out
    have t := split62 G H S y
    have d : degIn G S y ≤ S.card := card_le_card inter_subset_right
    have miss (o : y ∉ N) : degIn G S y < S.card := by
      apply card_lt_card
      refine ⟨inter_subset_right,fun sub => o ?_⟩
      exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp (sub xm)).1).symm
    have bad (out : y ∉ Y) : 5 ≤ degIn G H y → degIn G (H \ S) y ≤ 3 :=
      fun a => le_of_not_gt fun b => out (mem_filter.mpr ⟨yl,a,b⟩)
    unfold capCost62 mass62
    split_ifs <;> grind
  have u := sum_le_sum point
  have yl : Y ⊆ Hᶜ := filter_subset _ _
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,←sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr yl,
    inter_comm Hᶜ N,sum_const,sum_const,sum_const] at u
  simp only [nsmul_eq_mul,Nat.cast_id,mul_one] at u
  have r : (Hᶜ ∩ P).card ≤ 4 := by
    apply (card_le_card inter_subset_right).trans
    unfold P
    have := card_insert_le (g 1) ({g 3,g 5,g 7} : Finset _)
    have := card_insert_le (g 3) ({g 5,g 7} : Finset _)
    have := card_insert_le (g 5) ({g 7} : Finset _)
    have := card_singleton (g 7)
    omega
  have h : (∑ i ∈ Y, mass62 G H i) ≤ H.card := safeCost62 G H
  change _ + (N ∩ Hᶜ).card ≤ _
  omega

end LKS.Spider
```

</details>

<details>
<summary>End62.lean</summary>

```lean
import Expense62
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}

theorem exceptional62 (hn : 1 ≤ n) (ht : T.IsTree)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (bad : ¬Nonempty (T.Copy G)) :
    ∃ i ∈ Hᶜ, 5 ≤ degIn G H i ∧ degIn G (H \ possible57 G H) i ≤ 3 ∧
      2 ≤ degIn G (possible57 G H) i := by
  have z := card_add_card_compl H
  rw [Fintype.card_fin] at z
  obtain ⟨i,im,a,b⟩ := scarce62 (by omega) (by omega) (lossLower62 hn ht eq med part seven bal many bad)
  have := split62 G H (possible57 G H) i
  exact ⟨i,im,a,b,by omega⟩

theorem p271_three62 (hn : 1 ≤ n) (ht : T.IsTree) (tree : Spine56 T p D)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (small : (possible57 G H).card ≤ 2) : Nonempty (T.Copy G) := by
  classical
  by_contra bad
  have o := card_add_card_compl U
  rw [Fintype.card_fin] at o
  have ord : k=14 := by omega
  have dg (i) (h : i ∈ H) : k ≤ G.degree i := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
  obtain ⟨y,_,_,_,sy⟩ := exceptional62 hn ht eq med part seven bal many bad
  have sz : degIn G (possible57 G H) y ≤ (possible57 G H).card := card_le_card inter_subset_right
  obtain ⟨x,xm⟩ := card_pos.mp (show 0 < (possible57 G H).card by omega)
  have xh := (mem_filter.mp xm).1
  have r : ¬ 6 ≤ degIn G H x := fun h => bad (richRoot57 ht tree dg xm h)
  have z := card_add_card_compl H
  rw [Fintype.card_fin] at z
  have := dg x xh
  have := Nine.splitDegree G H x
  have := lossLower62 hn ht eq med part seven bal many bad
  have := twoCost62 small xm
  omega

theorem liability62 (hn : 1 ≤ n) (ht : T.IsTree) (tree : Spine56 T p D)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (bad : ¬Nonempty (T.Copy G)) :
    (starts59 G H).card+H.card+2*(clan62 G H).card ≤ Hᶜ.card+loss60 G H+
      2*∑ i ∈ Hᶜ \ good62 G H, degIn G (possible57 G H) i := by
  classical
  have o := card_add_card_compl U
  rw [Fintype.card_fin] at o
  have ord : k=14 := by omega
  have dg (i) (h : i ∈ H) : k ≤ G.degree i := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
  have pay : ∀ i ∈ starts59 G H, 5 ≤ degIn G Hᶜ i := by
    intro i im
    obtain ⟨ih,w⟩ := mem_filter.mp im
    have u : ¬ 10 ≤ degIn G H i := fun h => bad (richCopy59 ht tree dg ih h w)
    have := dg i ih
    have := Nine.splitDegree G H i
    omega
  have := raw62 (lossLower62 hn ht eq med part seven bal many bad) pay
  have := tax62 G H
  omega

theorem p271_62 (hn : 1 ≤ n) (ht : T.IsTree) (tree : Spine56 T p D)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (sub : X ⊆ starts59 G H) (sep : Apart60 G H X)
    (strong : 15*Hᶜ.card+11*loss60 G H+22*(∑ i ∈ Hᶜ \ good62 G H, degIn G (possible57 G H) i)
      < 18*H.card + 22*(clan62 G H).card + 11*X.card + debt61 G H X) : Nonempty (T.Copy G) := by
  by_contra bad
  have o := card_add_card_compl U
  rw [Fintype.card_fin] at o
  have dg (i) (h : i ∈ H) : 14 ≤ G.degree i := by
    have u : k ≤ G.degree i := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
    omega
  have h := liability62 hn ht tree eq med part seven bal many bad
  have := budget61 dg sub sep
  omega

end LKS.Spider
```

</details>

<details>
<summary>Audit62.lean</summary>

```lean
import End62
#print axioms LKS.Spider.chain62
#print axioms LKS.Spider.flip62
#print axioms LKS.Spider.cap62
#print axioms LKS.Spider.size62
#print axioms LKS.Spider.pairBlock62
#print axioms LKS.Spider.both62
#print axioms LKS.Spider.forbid62
#print axioms LKS.Spider.second62
#print axioms LKS.Spider.hub62
#print axioms LKS.Spider.prune62
#print axioms LKS.Spider.safeCost62
#print axioms LKS.Spider.strictCost62
#print axioms LKS.Spider.lossLower62
#print axioms LKS.Spider.scarce62
#print axioms LKS.Spider.inside62
#print axioms LKS.Spider.tile62
#print axioms LKS.Spider.tail62
#print axioms LKS.Spider.three62
#print axioms LKS.Spider.seal62
#print axioms LKS.Spider.same62
#print axioms LKS.Spider.unique62
#print axioms LKS.Spider.union62
#print axioms LKS.Spider.column62
#print axioms LKS.Spider.off62
#print axioms LKS.Spider.remainder62
#print axioms LKS.Spider.count62
#print axioms LKS.Spider.bill62
#print axioms LKS.Spider.tax62
#print axioms LKS.Spider.raw62
#print axioms LKS.Spider.parity62
#print axioms LKS.Spider.rotate62
#print axioms LKS.Spider.split62
#print axioms LKS.Spider.twoCost62
#print axioms LKS.Spider.exceptional62
#print axioms LKS.Spider.p271_three62
#print axioms LKS.Spider.liability62
#print axioms LKS.Spider.p271_62
```

</details>

## Local audit

```text
'LKS.Spider.chain62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.flip62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.cap62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.size62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.pairBlock62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.both62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.forbid62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.second62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.hub62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.prune62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.safeCost62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.strictCost62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.lossLower62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.scarce62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.inside62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.tile62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.tail62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.three62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.seal62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.same62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.unique62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.union62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.column62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.off62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.remainder62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.count62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.bill62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.tax62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.raw62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.parity62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.rotate62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.split62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.twoCost62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.exceptional62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.p271_three62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.liability62' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.p271_62' depends on axioms: [propext, Classical.choice, Quot.sound]
```
