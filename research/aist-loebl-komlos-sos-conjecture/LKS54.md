# Loebl–Komlós–Sós · LKS-54

[Previous note #2757477](https://lefttosolve.com/api/desk/board?problem=aist-loebl-komlos-sos-conjecture&since=2757476) · [LKS53 sources](LKS53.md)

DONE: LKS-54, partial result following #2757477. LKS.Spider.p270_54 proves the two-hub tree with a two-edge bridge and pendant lengths [2,2] and [3,5] at the two ends. The host is any nonempty simple graph with at least half its vertices of degree at least 14. The tree has parts A,B of sizes 7,8 with degrees at most two in B, four leaves and the displayed disjoint covering decomposition.

In a minimal failure use contact53 to place the bridge at x,y,z with x high. When z is high, a free low neighbour with a second free high neighbour permits a two-step start and a deferred leaf. Then five54 supplies the length-five arm. If there is no such low neighbour, minimality bounds the private lows by five, leaving at least six high starts. Draw the short arm, then use long53 with four starts. At least two high neighbours survive at x.

When z is low, protect one free high neighbour b of z for the longer arm. A high neighbour of x seeing another high distinct from x would give the previous case. Thus free highs see neither y nor both x and b. Even after removing x,y,z,b they retain degree at least twelve. Draw the short arm, restore b and start the other arm there. The reserved vertex has degree at least nine. Every other remaining high has ten neighbours even without b. A failed four-step continuation forces exactly two highs and at most nine lows in the closed component by four53 and minimality. The second high would need ten lows, a contradiction. Finish the two pairs at x and use join53.

Lean 4.33.1, six new proof modules, nine theorems checked twice, standard axioms only. Separate finite classification for the a=7 layer of this family now covers 39 of 49 profiles. Four with a common parent of the pairs and six with distinct parents remain. The general conjecture remains open. Credits to @Rickxscz for the statement, @PhantasticUniverse for PartEmb and the earlier deletion argument, and GPT-6 Astra for the earlier Erdos 548 argument used in the series. @rafajero with Codex.

<details>
<summary>Five54.lean</summary>

```lean
import Final53
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

/-- Continuation at a prescribed high vertex after spending at most three high positions. -/
theorem five54 (min : IsMinimal T G) (eq : H=high G k)
    (miss : x ∉ S) (used : (H \ S).card ≤ 3)
    (deg : ∀ i ∈ S ∩ H, 10 ≤ degIn G S i)
    (zh : z ∈ S ∩ H) : Can G H (S.erase z) z 5 := by
  by_contra no
  obtain ⟨zs,zH⟩ := mem_inter.mp zh
  obtain ⟨C,c,zc,pc⟩ := component G H zs
  have loc := inside47 c deg
  have hi : (C ∩ H).Nonempty := ⟨z,mem_inter.mpr ⟨zc,zH⟩⟩
  have bound := surplus min eq c miss used ⟨z,zc⟩
  have rate := rate53 pc c.1 loc zc hi (t:=1) no
  have floor := floor53 hi loc
  have len := card_sdiff_add_card_inter C H
  have dense (i) (ih : i ∈ C ∩ H) (j) (jc : j ∈ C) (ij : i ≠ j) : G.Adj i j := by
    have sub : G.neighborFinset i ∩ C ⊆ C.erase i := fun _ h =>
      mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).ne.symm,(mem_inter.mp h).2⟩
    have := card_erase_add_one (mem_inter.mp ih).1
    have di := loc i ih
    unfold degIn at di
    have e := eq_of_subset_of_card_le sub (by omega)
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (e.symm ▸ mem_erase.mpr ⟨ij.symm,jc⟩ :
      j ∈ G.neighborFinset i ∩ C)).1
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (C \ H).card by omega)
  obtain ⟨yc,yl⟩ := mem_sdiff.mp hy
  have zy := dense z (mem_inter.mpr ⟨zc,zH⟩) y yc (fun e => yl (e ▸ zH))
  have := card_erase_add_one (show z ∈ C ∩ H from mem_inter.mpr ⟨zc,zH⟩)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((C ∩ H).erase z).card by omega)
  obtain ⟨uz,uw⟩ := mem_erase.mp hu
  have uy := dense u uw y yc (fun e => yl (e ▸ (mem_inter.mp uw).2))
  let D := (C.erase z).erase y
  have yy := mem_erase.mpr ⟨zy.ne.symm,yc⟩
  have ud : u ∈ D := mem_erase.mpr ⟨uy.ne,mem_erase.mpr ⟨uz,(mem_inter.mp uw).1⟩⟩
  obtain ⟨P,p,up,pp⟩ := component G H ud
  have ds : D ⊆ (S.erase z).erase y := erase_subset_erase _ (erase_subset_erase _ c.1)
  have hd (v) (vh : v ∈ D ∩ H) : 8 ≤ degIn G D v := by
    have l := loc v (mem_inter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_inter.mp vh).1).2).2,(mem_inter.mp vh).2⟩)
    have e := degStep G v z (C.erase z)
    have f := degStep G v y D
    rw [insert_erase zc] at e
    rw [show insert y D=C.erase z from insert_erase yy] at f
    omega
  have hp : (P ∩ H).Nonempty := ⟨u,mem_inter.mpr ⟨up,(mem_inter.mp uw).2⟩⟩
  have rp := short53 pp (p.1.trans ds) (inside47 p hd) up hp
    (fun go => no (.step zy (mem_erase.mpr ⟨zy.ne.symm,c.1 yc⟩) (.step uy.symm (ds ud) go)))
  have inc : P \ H ⊆ (C \ H).erase y := by
    intro i h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    obtain ⟨iy,ic⟩ := mem_erase.mp (p.1 a)
    exact mem_erase.mpr ⟨iy,mem_sdiff.mpr ⟨(mem_erase.mp ic).2,b⟩⟩
  have := (card_le_card inc).trans_lt (card_erase_lt_of_mem hy)
  have := card_pos.mpr hp
  omega
end LKS.Spider
```

</details>

<details>
<summary>High54.lean</summary>

```lean
import Five54
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

/-- A high hub can pay both odd arms and itself with at most seven highs. -/
theorem high54 (min : IsMinimal T G) (eq : H=high G k)
    (miss : x ∉ S) (used : (H \ S).card ≤ 2)
    (deg : ∀ i ∈ S ∩ H, 12 ≤ degIn G S i) (zh : z ∈ S ∩ H) :
    ∃ W B, Draw G H (S.erase z) z 3 W ∧ Draw G H W z 5 B ∧
      (H \ B).card ≤ (H \ S).card+7 := by
  obtain ⟨zs,zH⟩ := mem_inter.mp zh
  let V := S.erase z
  have zv : z ∉ V := notMem_erase _ _
  have cost : (H \ V).card ≤ (H \ S).card+1 := charge49 H S z
  have cap : (H \ V).card ≤ 3 := by omega
  by_cases easy : ∃ w ∈ V, w ∉ H ∧ G.Adj z w ∧ ∃ u ∈ V, u ∈ H ∧ G.Adj w u
  · obtain ⟨w,wv,wl,zw,u,uv,uh,wu⟩ := easy
    let R := S.erase w
    let D := R.erase u
    have ws := (mem_erase.mp wv).2
    have ur : u ∈ R := mem_erase.mpr ⟨wu.ne.symm,(mem_erase.mp uv).2⟩
    have dz : z ∈ D := mem_erase.mpr ⟨(mem_erase.mp uv).1.symm,mem_erase.mpr ⟨zw.ne,zs⟩⟩
    have ds : D ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have small : (H \ D).card ≤ (H \ S).card+1 := by
      apply (charge49 H R u).trans
      unfold R
      rw [sub49 wl]
    have room (i) (ih : i ∈ D ∩ H) : 10 ≤ degIn G D i := by
      have := deg i (mem_inter.mpr ⟨ds (mem_inter.mp ih).1,(mem_inter.mp ih).2⟩)
      have e := degStep G i w R
      have f := degStep G i u D
      rw [show insert w R=S from insert_erase ws] at e
      rw [show insert u D=R from insert_erase ur] at f
      omega
    have go := five54 min eq (fun h => miss (ds h)) (by omega) room (mem_inter.mpr ⟨dz,zH⟩)
    obtain ⟨B,p,h,_⟩ := reserve go (by decide)
    have := charge49 H D z
    refine ⟨D.erase z,B,?_,p,by omega⟩
    rw [show D.erase z = (V.erase w).erase u by ext; simp only [D,R,V,mem_erase];tauto]
    exact .next zw wv (.next wu (mem_erase.mpr ⟨wu.ne.symm,uv⟩) (.wait uh))
  have sub : (G.neighborFinset z ∩ V) \ H ⊆ privateLows G k (H \ V) := by
    intro w hw
    obtain ⟨h,wl⟩ := mem_sdiff.mp hw
    obtain ⟨zw,wv⟩ := mem_inter.mp h
    refine mem_filter.mpr ⟨by rw [←eq];exact mem_compl.mpr wl,?_⟩
    intro u hu wu
    rw [←eq] at hu
    obtain ⟨uh,un⟩ := mem_sdiff.mp hu
    exact un (mem_sdiff.mpr ⟨uh,fun uv => easy ⟨w,wv,wl,
      (G.mem_neighborFinset _ _).mp zw,u,uv,uh,wu⟩⟩)
  have live (i) (ih : i ∈ S ∩ H) : 11 ≤ degIn G V i := by
    have e := degStep G i z V
    rw [show insert z V=S from insert_erase zs] at e
    have := deg i ih
    omega
  have room (i) (ih : i ∈ V ∩ H) : 11 ≤ degIn G V i :=
    live i (mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp ih).1).2,(mem_inter.mp ih).2⟩)
  have start : 6 ≤ degIn G (V ∩ H) z := by
    have q := (card_le_card sub).trans_lt (private_lt min _ ⟨z,mem_sdiff.mpr ⟨zH,zv⟩⟩)
    have l := card_sdiff_add_card_inter (G.neighborFinset z ∩ V) H
    rw [inter_assoc] at l
    have m := live z zh
    unfold degIn at *
    omega
  have go := rooted min eq zv cap room start (by decide) (t:=1) (by decide)
    (.inl ⟨by decide,by decide⟩)
  obtain ⟨W,p,h,d⟩ := reserve go (by decide)
  have step := update (x:=z) (show (H \ W).card ≤ (H \ V).card+2 by omega) p.sub G
  have left (i) (ih : i ∈ W ∩ H) : 9 ≤ degIn G W i := by
    have := room i (mem_inter.mpr ⟨p.sub (mem_inter.mp ih).1,(mem_inter.mp ih).2⟩)
    have := d i ih
    omega
  have next := long53 min eq (fun e => zv (p.sub e)) (h:=5) (r:=4) (t:=0)
    (by omega) left (by omega) (by decide) (by decide) (by decide)
  obtain ⟨B,b,bill,_⟩ := reserve next (by decide)
  exact ⟨W,B,p,b,by omega⟩
end LKS.Spider
```

</details>

<details>
<summary>Keep54.lean</summary>

```lean
import Five54
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

omit [DecidableRel G.Adj] in
theorem Draw.insert54 (dr : Draw G H S x t B) (out : b ∉ S) :
    Draw G H (insert b S) x t (insert b B) := by
  induction dr with
  | wait h => exact .wait h
  | @last S x y e a =>
    have yb : y ≠ b := by rintro rfl;exact out a
    rw [←erase_insert_of_ne yb.symm]
    exact .last e (mem_insert_of_mem a)
  | @next S B x y l e a _ ih =>
    have yb : y ≠ b := by rintro rfl;exact out a
    refine .next e (mem_insert_of_mem a) ?_
    rw [erase_insert_of_ne yb.symm]
    exact ih (fun h => out (mem_erase.mp h).2)

theorem Draw.loss54 (dr : Draw G H S x t B) (u : Fin n) :
    degIn G S u ≤ degIn G B u+t := by
  induction dr with
  | wait => omega
  | @last S x y e a =>
    have h := degStep G u y (S.erase y)
    rwa [insert_erase a] at h
  | @next S B x y l e a _ ih =>
    have h := degStep G u y (S.erase y)
    rw [insert_erase a] at h
    omega

/-- The first high may have degree nine. The other highs have ten
neighbors even without it, ruling out a two-high obstruction. -/
theorem keep54 (min : IsMinimal T G) (eq : H=high G k)
    (miss : x ∉ S) (used : (H \ S).card ≤ 4)
    (bh : b ∈ S ∩ H) (db : 9 ≤ degIn G S b)
    (room : ∀ i ∈ S.erase b ∩ H, 10 ≤ degIn G (S.erase b) i) :
    Can G H (S.erase b) b 4 := by
  by_contra no
  obtain ⟨bs,bH⟩ := mem_inter.mp bh
  obtain ⟨C,c,bc,pc⟩ := component G H bs
  have deg (i) (ih : i ∈ S ∩ H) : 9 ≤ degIn G S i := by
    by_cases ib : i=b
    · rwa [ib]
    have l := room i (mem_inter.mpr ⟨mem_erase.mpr ⟨ib,(mem_inter.mp ih).1⟩,(mem_inter.mp ih).2⟩)
    exact (show 9 ≤ 10 by decide).trans (l.trans
      (card_le_card (inter_subset_inter (Subset.refl _) (erase_subset _ _))))
  have loc := inside47 c deg
  have both : b ∈ C ∩ H := mem_inter.mpr ⟨bc,bH⟩
  have hi : (C ∩ H).Nonempty := ⟨b,both⟩
  have bound := surplus min eq c miss used ⟨b,bc⟩
  have rate := four53 pc c.1 loc bc hi no
  have floor := floor53 hi loc
  have len := card_sdiff_add_card_inter C H
  have := card_erase_add_one both
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((C ∩ H).erase b).card by omega)
  obtain ⟨ub,uw⟩ := mem_erase.mp hu
  obtain ⟨uc,uh⟩ := mem_inter.mp uw
  have singleton : (C ∩ H).erase b = {u} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hu)
    rw [card_singleton]
    omega
  have sub : G.neighborFinset u ∩ S.erase b ⊆ C \ H := by
    intro v hv
    obtain ⟨vu,vs⟩ := mem_inter.mp hv
    obtain ⟨vb,vs'⟩ := mem_erase.mp vs
    have uv := (G.mem_neighborFinset _ _).mp vu
    have vc := c.2 u uc v vs' ⟨uv,.inl uh⟩
    refine mem_sdiff.mpr ⟨vc,fun vh => uv.ne.symm ?_⟩
    have w : v ∈ (C ∩ H).erase b := mem_erase.mpr ⟨vb,mem_inter.mpr ⟨vc,vh⟩⟩
    rwa [singleton,mem_singleton] at w
  have := (room u (mem_inter.mpr ⟨mem_erase.mpr ⟨ub,c.1 uc⟩,uh⟩)).trans (card_le_card sub)
  omega
end LKS.Spider
```

</details>

<details>
<summary>Reserve54.lean</summary>

```lean
import Keep54
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

/-- Protect b while constructing the short arm. -/
theorem protect54 (min : IsMinimal T G) (eq : H=high G k)
    (miss : x ∉ S) (out : z ∉ S) (used : (H \ S).card ≤ 2)
    (many : 2 ≤ degIn G (S ∩ H) z) (zb : G.Adj z b) (bh : b ∈ S ∩ H)
    (db : 12 ≤ degIn G S b) (room : ∀ i ∈ S.erase b ∩ H, 12 ≤ degIn G (S.erase b) i) :
    ∃ W B, Draw G H S z 3 W ∧ Draw G H W z 5 B ∧ (H \ B).card ≤ 8 := by
  obtain ⟨bs,bH⟩ := mem_inter.mp bh
  let R := S.erase b
  have price : (H \ R).card ≤ (H \ S).card+1 := charge49 H S b
  have step := update (x:=z) price (erase_subset b S) G
  have cap : (H \ R).card ≤ 3 := by omega
  have free : z ∉ R := fun h => out (mem_erase.mp h).2
  have go := rooted min eq free cap room (r:=1) (by omega) (by decide) (t:=1) (by decide)
    (.inl ⟨by decide,by decide⟩)
  obtain ⟨P,p,h,d⟩ := reserve go (by decide)
  have br : b ∉ R := notMem_erase _ _
  have bp : b ∉ P := fun h => br (p.sub h)
  let W := insert b P
  have bw : b ∈ W := mem_insert_self _ _
  have first : Draw G H S z 3 W := by
    have q := p.insert54 br
    rwa [show insert b R=S from insert_erase bs] at q
  have left : (H \ W).card ≤ 4 := by
    have e : H \ P = insert b (H \ W) := by
      ext i
      by_cases ib : i=b
      · subst i;simp [bH,bp]
      simp [W,ib]
    rw [e,card_insert_of_notMem (show b ∉ H \ W by simp [bw])] at h
    omega
  have rest (i) (ih : i ∈ W.erase b ∩ H) : 10 ≤ degIn G (W.erase b) i := by
    rw [show W.erase b=P from erase_insert bp] at ih ⊢
    have r : 12 ≤ degIn G R i := room i (mem_inter.mpr ⟨p.sub (mem_inter.mp ih).1,(mem_inter.mp ih).2⟩)
    have := d i ih
    omega
  have e := first.loss54 b
  have cont := keep54 min eq (fun h => miss (first.sub h)) left
    (mem_inter.mpr ⟨bw,bH⟩) (by omega) rest
  have full : Can G H W z 5 := .step zb bw cont
  obtain ⟨B,q,cost,_⟩ := reserve full (by decide)
  exact ⟨W,B,first,q,by omega⟩
end LKS.Spider
```

</details>

<details>
<summary>Bridge54.lean</summary>

```lean
import Reserve54
import High54
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

theorem highBridge54 (min : IsMinimal T G) (eq : H=high G k) (ord : k=14)
    (xh : x ∈ H) (xy : G.Adj x y) (yz : G.Adj y z) (xz : x ≠ z)
    (zh : z ∈ H) (d : 9 ≤ degIn G H x) (q : y ∈ H → 10 ≤ degIn G H x) :
    let S := ((univ.erase x).erase y).erase z
    ∃ W B, Draw G H S z 3 W ∧ Draw G H W z 5 B ∧ Run G H x B [2,2] := by
  intro S
  let V := (univ.erase x).erase y
  have vv : x ∉ V := by simp [V]
  have out : x ∉ S := by simp [S]
  have zV : z ∈ V := mem_erase.mpr ⟨yz.ne.symm,mem_erase.mpr ⟨xz.symm,mem_univ _⟩⟩
  have h : (H \ univ.erase x).card = 1 := by
    rw [show H \ univ.erase x = {x} by ext; simp; grind,card_singleton]
  have fee : (H \ V).card ≤ 2 := (charge49 H _ _).trans (by omega)
  have high (v) (vh : v ∈ H) : 14 ≤ G.degree v := by
    rw [←ord];exact (mem_filter.mp (eq ▸ vh : v ∈ Minimal.high G k)).2
  have first (v) (vh : v ∈ V ∩ H) : 12 ≤ degIn G V v := by
    have e := degStep G v x (univ.erase x)
    rw [insert_erase (mem_univ _),degIn_univ] at e
    have f := degStep G v y V
    rw [show insert y V = univ.erase x from insert_erase (mem_erase.mpr ⟨xy.ne.symm,mem_univ _⟩)] at f
    have := high v (mem_inter.mp vh).2
    omega
  obtain ⟨W,B,p,b,cost⟩ := high54 min eq vv fee first (mem_inter.mpr ⟨zV,zh⟩)
  refine ⟨W,B,p,b,pairs53 xh ?_ (fun h => out (p.sub (b.sub h)))⟩
  by_cases sy : y ∈ H
  · have := q sy;omega
  have small : (H \ V).card = 1 := by unfold V;rw [sub49 sy,h]
  omega

theorem lowBridge54 (min : IsMinimal T G) (eq : H=high G k) (ord : k=14)
    (xh : x ∈ H)
    (zl : z ∉ H) (sep : ¬ G.Adj x z) (d : 13 ≤ degIn G H x)
    (rich : 3 ≤ degIn G H z) (star : ∀ u ∈ H, G.Adj y u → u=x)
    (isolated : ∀ u ∈ H, G.Adj x u → ∀ v ∈ H, G.Adj u v → v=x) :
    let S := ((univ.erase x).erase y).erase z
    ∃ W B, Draw G H S z 3 W ∧ Draw G H W z 5 B ∧ Run G H x B [2,2] := by
  intro S
  let V := (univ.erase x).erase y
  have out : x ∉ S := by simp [S]
  have h : (H \ univ.erase x).card = 1 := by
    rw [show H \ univ.erase x = {x} by ext; simp; grind,card_singleton]
  have fee : (H \ V).card ≤ 2 := (charge49 H _ _).trans (by omega)
  have high (v) (vh : v ∈ H) : 14 ≤ G.degree v := by
    rw [←ord];exact (mem_filter.mp (eq ▸ vh : v ∈ Minimal.high G k)).2
  have many : 2 ≤ degIn G (S ∩ H) z := by
    have sub : G.neighborFinset z ∩ H ⊆ insert y (G.neighborFinset z ∩ (S ∩ H)) := by
      intro i hi
      obtain ⟨iz,ih⟩ := mem_inter.mp hi
      have zi := (G.mem_neighborFinset _ _).mp iz
      exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
        mem_inter.mpr ⟨iz,mem_inter.mpr ⟨mem_erase.mpr ⟨zi.ne.symm,mem_erase.mpr ⟨ne,
          mem_erase.mpr ⟨fun e => sep (e ▸ zi.symm),mem_univ _⟩⟩⟩,ih⟩⟩)
    have := (card_le_card sub).trans (card_insert_le _ _)
    unfold degIn at *;omega
  obtain ⟨b,hb⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) many)
  obtain ⟨zb,bw⟩ := mem_inter.mp hb
  obtain ⟨bs,bH⟩ := mem_inter.mp bw
  have used : (H \ S).card ≤ 2 := by
    change (H \ V.erase z).card ≤ 2
    rw [sub49 zl];exact fee
  have bx : b ≠ x := fun e => out (e ▸ bs)
  have free (u) (uw : u ∈ S ∩ H) : 12 ≤ degIn G (S.erase b) u := by
    have uh := (mem_inter.mp uw).2
    have un : u ≠ x := fun e => out (e ▸ (mem_inter.mp uw).1)
    have skip : y ∉ G.neighborFinset u := fun h => un (star u uh ((G.mem_neighborFinset _ _).mp h).symm)
    let j := if G.Adj u b then b else x
    have sub : G.neighborFinset u ⊆ insert j (insert z (G.neighborFinset u ∩ S.erase b)) := by
      intro i hi
      have ui := (G.mem_neighborFinset _ _).mp hi
      by_cases iz : i=z
      · exact mem_insert_of_mem (mem_insert.mpr (.inl iz))
      by_cases ib : i=b
      · subst i;exact mem_insert.mpr (.inl (by simp [j,ui]))
      by_cases ix : i=x
      · subst i
        have nb : ¬ G.Adj u b := fun e => bx (isolated u uh ui.symm b bH e)
        exact mem_insert.mpr (.inl (by simp [j,nb]))
      exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hi,mem_erase.mpr
        ⟨ib,mem_erase.mpr ⟨iz,mem_erase.mpr ⟨fun e => skip (e ▸ hi),
          mem_erase.mpr ⟨ix,mem_univ _⟩⟩⟩⟩⟩))
    have cap := (card_le_card sub).trans (card_insert_le _ _)
    rw [G.card_neighborFinset_eq_degree] at cap
    have := card_insert_le z (G.neighborFinset u ∩ S.erase b)
    have := high u uh
    unfold degIn
    omega
  have db : 12 ≤ degIn G S b := (free b bw).trans
    (card_le_card (inter_subset_inter (Subset.refl _) (erase_subset _ _)))
  have room (u) (uw : u ∈ S.erase b ∩ H) : 12 ≤ degIn G (S.erase b) u :=
    free u (mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp uw).1).2,(mem_inter.mp uw).2⟩)
  obtain ⟨W,B,p,q,cost⟩ := protect54 min eq out (notMem_erase _ _) used many
    ((G.mem_neighborFinset _ _).mp zb) bw db room
  exact ⟨W,B,p,q,pairs53 xh (by omega) (fun h => out (p.sub (q.sub h)))⟩
end LKS.Spider
```

</details>

<details>
<summary>Final54.lean</summary>

```lean
import Bridge54
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable [DecidableRel T.Adj] {A U V D : Finset (Fin (k+1))} {r j s : Fin (k+1)}

/-- The common-root profile with a two-edge bridge, two pairs
at one endpoint and arms of lengths three and five at the other. -/
theorem p270_54 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (seven : A.card=7)
    (rj : T.Adj r j) (js : T.Adj j s) (rs : r ≠ s)
    (left : Pile T r D [2,2]) (short : Arm T s U 3) (long : Arm T s V 5)
    (off : Disjoint (insert s (insert j {r})) (U ∪ (V ∪ D)))
    (a : Disjoint U (V ∪ D)) (b : Disjoint V D)
    (all : univ ⊆ insert s (insert j {r}) ∪ (U ∪ (V ∪ D))) : Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨_,_,ord,_⟩ := residual47 hn ht part two bal med many fail
  obtain ⟨m,J,dec,_,h⟩ := exists_minimal (T:=T) (G:=G) ⟨hn,med,fail⟩
  apply h.1.2.2
  rcases contact53 h rfl ht part two bal seven many with
    ⟨x,xh,y,z,zh,xy,yz,xz,q,p⟩ | ⟨x,xh,y,yh,z,zl,xy,yz,sep,q,p,star⟩
  · obtain ⟨W,B,c,d,e⟩ := highBridge54 h rfl (by omega) xh xy yz xz zh q p
    exact join53 ht rfl rj js rs left short long off a b all xy yz xz c d e
  have xz : x ≠ z := fun e => mem_compl.mp zl (e ▸ xh)
  have isolated (u) (uh : u ∈ high J k) (xu : J.Adj x u)
      (v) (vh : v ∈ high J k) (uv : J.Adj u v) : v=x := by
    by_contra ne
    obtain ⟨W,B,c,d,e⟩ := highBridge54 h rfl (by omega) xh xu uv (Ne.symm ne) vh
      (by omega) (fun _ => by omega)
    exact h.1.2.2 (join53 ht rfl rj js rs left short long off a b all xu uv (Ne.symm ne) c d e)
  obtain ⟨W,B,c,d,e⟩ := lowBridge54 h rfl (by omega) xh (mem_compl.mp zl) sep q p star isolated
  exact join53 ht rfl rj js rs left short long off a b all xy yz xz c d e
end LKS.Spider
```

</details>

<details>
<summary>Audit54.lean</summary>

```lean
import Final54
#print axioms LKS.Spider.five54
#print axioms LKS.Spider.high54
#print axioms LKS.Spider.Draw.insert54
#print axioms LKS.Spider.Draw.loss54
#print axioms LKS.Spider.keep54
#print axioms LKS.Spider.protect54
#print axioms LKS.Spider.highBridge54
#print axioms LKS.Spider.lowBridge54
#print axioms LKS.Spider.p270_54
```

</details>

## Local audit

```text
'LKS.Spider.five54' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.high54' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.Draw.insert54' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.Draw.loss54' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.keep54' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.protect54' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.highBridge54' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.lowBridge54' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.p270_54' depends on axioms: [propext, Classical.choice, Quot.sound]
```
