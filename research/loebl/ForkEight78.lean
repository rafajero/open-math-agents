import Game77
import Canonical77
/- Loebl-Komlós-Sós, the five-anchor fork, LKS-78.
   @rafajero with Codex, 2026-12-18.
   Uses the project's earlier local LKS modules Game77 and Canonical77,
   including the minimal-counterexample machinery and the deletion
   argument credited to @PhantasticUniverse. This file is an extension
   of those modules. They are required to build it.
   See fullFork78 for the precise incidence and arm hypotheses, k=16.
   starCopy78 assumes additional host data. No general LKS claim.
-/
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W A X Q B S : Finset (Fin n)}
variable {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α]
def left78 (i : Fin 4) : Fin 5 := if i=3 then 1 else 0
def near78 (i : Fin 4) (j : Fin 5) := j=left78 i ∨ j=i.succ
structure Fork78 (G : SimpleGraph (Fin n)) (H A : Finset (Fin n)) where
 a : Fin 5 → Fin n
 c : Fin 4 → Fin n
 ai : Function.Injective a
 ci : Function.Injective c
 ah : ∀ i, a i ∈ A
 cl : ∀ i, c i ∉ H
 ed : ∀ i j, near78 i j → G.Adj (c i) (a j)

variable (P : Fork78 G H A)
def Fork78.q := univ.image P.a
def Fork78.b := univ.image P.c
omit [DecidableRel G.Adj]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem Fork78.mem (j : Fin 5) : P.a j ∈ P.q := mem_image_of_mem _ (mem_univ _)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem Fork78.used (j : Fin 4) : P.c j ∈ P.b := mem_image_of_mem _ (mem_univ _)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem Fork78.sub : P.q ⊆ A := by
 rintro _ m
 obtain ⟨i,_,rfl⟩ := mem_image.mp m
 exact P.ah i
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem Fork78.sz : P.q.card=5 ∧ P.b.card=4 := by
 simp [Fork78.q,Fork78.b,card_image_of_injective _ P.ai,card_image_of_injective _ P.ci]
noncomputable def links78 (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) (a : Fin 5 → Fin n) := by
 classical
 exact fun i : Fin 4 => Hᶜ.filter fun u => ∀ j, near78 i j → G.Adj u (a j)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem link78 (i) : P.c i ∈ links78 G H P.a i :=
 mem_filter.mpr ⟨mem_compl.mpr (P.cl i),P.ed i⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem low78 (i : Fin 4) : links78 G H P.a i ⊆ Hᶜ := filter_subset _ _
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem get78 {i : Fin 4} {u : Fin n} (b : u ∈ links78 G H P.a i) :
    u ∉ H ∧ ∀ j, near78 i j → G.Adj u (P.a j) :=
  ⟨mem_compl.mp (mem_filter.mp b).1,(mem_filter.mp b).2⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem into78 {f : Fin 5 → Fin n} {l : Fin 4} {u : Fin n}
    (hy : u ∈ Hᶜ ∧ ∀ j, near78 l j → G.Adj u (f j)) : u ∈ links78 G H f l := mem_filter.mpr hy
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W A X Q B S : Finset (Fin n)} {x y z v w a b c d : Fin n}
variable {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α]
def ForkAt (G : SimpleGraph (Fin n)) (H W : Finset (Fin n)) (x : Fin n) (i : Fin 5) :=
  ∃ P : Fork78 G H W, P.a i=x

set_option maxHeartbeats 3000000 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem plant78 (mx : x ∈ W) (my : y ∈ W) (mz : z ∈ W) (mv : v ∈ W) (mw : w ∈ W)
    (xa : a ∈ row G Hᶜ W x) (ya : a ∈ row G Hᶜ W y)
    (xb : b ∈ row G Hᶜ W x) (zb : b ∈ row G Hᶜ W z)
    (xc : c ∈ row G Hᶜ W x) (vc : c ∈ row G Hᶜ W v)
    (yd : d ∈ row G Hᶜ W y) (wd : d ∈ row G Hᶜ W w)
    (h : x ≠ y ∧ x ≠ z ∧ x ≠ v ∧ x ≠ w ∧ y ≠ z ∧ y ≠ v ∧ y ≠ w ∧ z ≠ v ∧ z ≠ w ∧ v ≠ w)
    (t : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    ForkAt G H W x 0 ∧ ForkAt G H W y 1 ∧ ForkAt G H W z 2 ∧
    ForkAt G H W v 3 ∧ ForkAt G H W w 4 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  obtain ⟨t1,t2,t3,t4,t5,t6⟩ := t
  let q : Fin 5 → Fin n := fun i => if i.val=0 then x else if i.val=1 then y else if i.val=2 then z else if i.val=3 then v else w
  let e : Fin 4 → Fin n := fun i => if i.val=0 then a else if i.val=1 then b else if i.val=2 then c else d
  have qi : Function.Injective q := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [q,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,
        Ne.symm h5,Ne.symm h6,Ne.symm h7,Ne.symm h8,Ne.symm h9,Ne.symm h10]
  have ei : Function.Injective e := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [e,t1,t2,t3,t4,t5,t6,Ne.symm t1,Ne.symm t2,Ne.symm t3,Ne.symm t4,Ne.symm t5,Ne.symm t6]
  have ah : ∀ i, q i ∈ W := by intro i;fin_cases i <;> simp [q,mx,my,mz,mv,mw]
  have la := mem_compl.mp (mem_filter.mp (incident77 xa).2.1).1
  have lb := mem_compl.mp (mem_filter.mp (incident77 xb).2.1).1
  have lc := mem_compl.mp (mem_filter.mp (incident77 xc).2.1).1
  have ld := mem_compl.mp (mem_filter.mp (incident77 yd).2.1).1
  have el : ∀ i, e i ∉ H := by intro i; fin_cases i <;> simp [e,la,lb,lc,ld]
  have ed : ∀ i j, near78 i j → G.Adj (e i) (q j) := by
    intro i j hj
    fin_cases i <;> rcases hj with rfl|rfl
    exact (incident77 xa).1
    exact (incident77 ya).1
    exact (incident77 xb).1
    exact (incident77 zb).1
    exact (incident77 xc).1
    exact (incident77 vc).1
    exact (incident77 yd).1
    exact (incident77 wd).1
  let P : Fork78 G H W := ⟨q,e,qi,ei,ah,el,ed⟩
  exact ⟨⟨P,rfl⟩,⟨P,rfl⟩,⟨P,rfl⟩,⟨P,rfl⟩,P,rfl⟩
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S : Finset (Fin n)} {x y z v w a b c d : Fin n}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem fresh78 (m : a ∈ row G Hᶜ W x) (s : S.card ≤ 4) :
    ∃ z ∈ W, a ∈ row G Hᶜ W z ∧ z ∉ S := by
  obtain ⟨t,u,v⟩ := avoid77 (lt_of_le_of_lt s (incident77 m).2.2)
  exact ⟨t,(mem_inter.mp u).2,back77 (incident77 m).2.1 u,v⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem three78 (x y z : Fin n) : ({x,y,z} : Finset _).card ≤ 3 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem add78 (mx : x ∈ W) (my : y ∈ W) (mz : z ∈ W)
    (xa : a ∈ row G Hᶜ W x) (ya : a ∈ row G Hᶜ W y)
    (xb : b ∈ row G Hᶜ W x) (zb : b ∈ row G Hᶜ W z)
    (xc : c ∈ row G Hᶜ W x) (yd : d ∈ row G Hᶜ W y)
    (p : x ≠ y ∧ x ≠ z ∧ y ≠ z)
    (t : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    ForkAt G H W x 0 ∧ ForkAt G H W y 1 ∧ ForkAt G H W z 2 ∧ ForkAt G H W z 3 := by
  obtain ⟨v,mv,vc,vo⟩ := fresh78 xc ((three78 x y z).trans (by decide))
  obtain ⟨w,mw,wd,wo⟩ := fresh78 yd (upper77 x y z v)
  simp only [mem_insert,mem_singleton,not_or] at vo wo
  have u := plant78 mx my mz mv mw xa ya xb zb xc vc yd wd (by grind) t
  have r := plant78 mx my mv mz mw xa ya xc vc xb zb yd wd (by grind) (by grind)
  exact ⟨u.1,u.2.1,u.2.2.1,r.2.2.2.1⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem take78 (h : 3 ≤ S.card) (a b : Fin n) : ∃ c ∈ S, c ≠ a ∧ c ≠ b := by
  obtain ⟨c,m,o⟩ := avoid77 (show ({a,b} : Finset _).card < S.card by
    have := card_insert_le a ({b} : Finset _)
    rw [card_singleton] at this
    omega)
  exact ⟨c,m,by simpa using o⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem inner78 (ok : tight G Hᶜ W) (mx : x ∈ W) (my : y ∈ W)
    (ne : x ≠ y) (xa : a ∈ row G Hᶜ W x) (ya : a ∈ row G Hᶜ W y)
    (u : 4 ≤ (row G Hᶜ W y ∪ row G Hᶜ W x).card) :
    ForkAt G H W x 0 ∧ ForkAt G H W y 1 := by
  obtain ⟨d,yd,da,last⟩ := pick77 (rows77 ok my) (rows77 ok mx) u xa
  obtain ⟨b,xb,ba,bd⟩ := take78 (rows77 ok mx) a d
  obtain ⟨c,xc,co⟩ := not_subset.mp (last b)
  obtain ⟨z,mz,zb,zo⟩ := fresh78 xb ((three78 x y y).trans (by decide))
  simp only [mem_insert,mem_singleton,not_or] at zo co
  have p := add78 mx my mz xa ya xb zb xc yd (by grind) (by grind)
  exact ⟨p.1,p.2.1⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem big78 (h : 4 ≤ S.card) (a b c : Fin n) : ¬S ⊆ {a,b,c} :=
  fun m => (show 4 ≤ 3 from h.trans ((card_le_card m).trans (three78 a b c))) |>.not_gt (by decide)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem short78 (ok : tight G Hᶜ W) (mz : z ∈ W) (zb : b ∈ row G Hᶜ W z) :
    ForkAt G H W z 2 ∧ ForkAt G H W z 3 := by
  obtain ⟨x,m,xz,h⟩ := escape77 ok mz zb
  have mx := (mem_inter.mp m).2
  have xb := back77 (incident77 zb).2.1 m
  rcases h with hi|⟨a,xa,y,t,yo⟩
  · obtain ⟨a,xa,ab,_⟩ := take78 (rows77 ok mx) b b
    obtain ⟨y,my,ya,o⟩ := fresh78 xa ((three78 x z z).trans (by decide))
    obtain ⟨d,yd,da,db⟩ := take78 (rows77 ok my) a b
    obtain ⟨c,xc,co⟩ := not_subset.mp (big78 hi a b d)
    simp only [mem_insert,mem_singleton,not_or] at co o
    exact (add78 mx my mz xa ya xb zb xc yd (by grind) (by grind)).2.2
  have my := (mem_inter.mp t).2
  have ya := back77 (incident77 xa).2.1 t
  have no : b ∉ row G Hᶜ W y := fun q => yo (toCol77 q my)
  have yz : y ≠ z := fun e => no (e.symm ▸ zb)
  have yx : y ≠ x := fun e => no (e.symm ▸ xb)
  have ab : a ≠ b := fun e => no (e ▸ ya)
  obtain ⟨c,xc,ca,cb⟩ := take78 (rows77 ok mx) a b
  obtain ⟨d,yd,da,dc⟩ := take78 (rows77 ok my) a c
  exact (add78 mx my mz xa ya xb zb xc yd (by grind) (by grind)).2.2

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem long78 (ok : tight G Hᶜ W) (mw : w ∈ W) (wd : d ∈ row G Hᶜ W w) :
    ForkAt G H W w 4 := by
  have ex : ∃ y ∈ W, ∃ x ∈ W, ∃ a ∈ row G Hᶜ W x, a ∈ row G Hᶜ W y ∧
      d ∈ row G Hᶜ W y ∧ a ≠ d ∧ x ≠ y ∧ x ≠ w ∧ y ≠ w ∧
      (4 ≤ (row G Hᶜ W x).card ∨ d ∉ row G Hᶜ W x) := by
    by_cases out : ∃ y ∈ col G W d, y ≠ w ∧ ∃ a ∈ row G Hᶜ W y, ∃ x ∈ col G W a, x ∉ col G W d
    · obtain ⟨y,my,yw,a,ya,x,mx,xo⟩ := out
      have nd : d ∉ row G Hᶜ W x := fun t => xo (toCol77 t (mem_inter.mp mx).2)
      exact ⟨y,(mem_inter.mp my).2,x,(mem_inter.mp mx).2,a,back77 (incident77 ya).2.1 mx,
        ya,back77 (incident77 wd).2.1 my,fun e => xo (e ▸ mx),fun e => xo (e.symm ▸ my),
        fun e => nd (e.symm ▸ wd),yw,.inr nd⟩
    obtain ⟨x,mx,xw,h⟩ := escape77 ok mw wd
    have hi := h.resolve_right (fun e => out ⟨x,mx,xw,e⟩)
    obtain ⟨a,xa,ad,_⟩ := take78 (by omega : 3 ≤ (row G Hᶜ W x).card) d d
    obtain ⟨y,t,o⟩ := avoid77 (lt_of_le_of_lt ((three78 x w w).trans (by decide : 3 ≤ 4)) (incident77 xa).2.2)
    have my : y ∈ col G W d := by_contra fun l => out ⟨x,mx,xw,a,xa,y,t,l⟩
    simp only [mem_insert,mem_singleton,not_or] at o
    exact ⟨y,(mem_inter.mp my).2,x,(mem_inter.mp mx).2,a,xa,back77 (incident77 xa).2.1 t,
      back77 (incident77 wd).2.1 my,ad,by grind,xw,by grind,.inl hi⟩
  obtain ⟨y,my,x,mx,a,xa,ya,yd,ad,xy,xw,yw,h⟩ := ex
  obtain ⟨b,xb,ba,bd⟩ := take78 (rows77 ok mx) a d
  have last : ¬ row G Hᶜ W x ⊆ {a,b,d} := by
    rcases h with hi|no
    · exact big78 hi a b d
    exact fun t => no (by rw [full77 (rows77 ok mx) t];simp)
  obtain ⟨c,xc,co⟩ := not_subset.mp last
  obtain ⟨z,mz,zb,zo⟩ := fresh78 xb ((three78 x y w).trans (by decide))
  obtain ⟨v,mv,vc,vo⟩ := fresh78 xc (upper77 x y w z)
  simp only [mem_insert,mem_singleton,not_or] at co zo vo
  exact (plant78 mx my mz mv mw xa ya xb zb xc vc yd wd (by grind) (by grind)).2.2.2.2

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem place78 (ok : tight G Hᶜ W) (mx : x ∈ W) (i : Fin 5) : ForkAt G H W x i := by
  obtain ⟨a,xa,y,m,o,u⟩ := pair77 ok mx
  have my := (mem_inter.mp m).2
  have ya := back77 (incident77 xa).2.1 m
  have p := inner78 ok my mx o ya xa u
  rw [union_comm] at u
  have q := inner78 ok mx my o.symm xa ya u
  have r := short78 ok mx xa
  fin_cases i
  · exact q.1
  · exact p.2
  · exact r.1
  · exact r.2
  · exact long78 ok mx xa
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W A X Q B S F : Finset (Fin n)} {x y z v w a b c d : Fin n}
variable {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem omit78 (P : Fork78 G H W) (J : Finset (Fin 4)) (yl : y ∈ Hᶜ)
    (out : y ∉ J.biUnion (links78 G H P.a)) :
    degIn G P.q y + (if J.card = 4 then 2 else if J.card = 0 then 0 else 1) ≤ 5 := by
  let D := P.q \ G.neighborFinset y
  have e : D.card + degIn G P.q y = 5 := by
    unfold D degIn
    rw [inter_comm,card_sdiff_add_card_inter,P.sz.1]
  have hit (i : Fin 4) (m : i ∈ J) : ∃ j, P.a j ∈ D ∧ near78 i j := by
    by_contra! bad
    apply out
    refine mem_biUnion.mpr ⟨i,m,into78 ⟨yl,fun j hj => ?_⟩⟩
    by_contra no
    exact bad j (mem_sdiff.mpr ⟨P.mem _,fun l => no ((G.mem_neighborFinset _ _).mp l)⟩) hj
  split
  · next f =>
      have full : J=univ := eq_univ_of_card J (by rw [f];decide)
      obtain ⟨i,m,a⟩ := hit 1 (by simp [full])
      obtain ⟨j,t,b⟩ := hit 3 (by simp [full])
      have n : i ≠ j := (by unfold near78 left78;decide :
        ∀ i j, near78 1 i → near78 3 j → i ≠ j) i j a b
      have q := one_lt_card.mpr ⟨_,m,_,t,P.ai.ne n⟩
      omega
  split
  · omega
  next f =>
    obtain ⟨i,m⟩ := card_pos.mp (show 0 < J.card by omega)
    obtain ⟨j,t,_⟩ := hit i m
    have := card_pos.mpr (show D.Nonempty from ⟨_,t⟩)
    omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem cells78 (r c : ℕ) (hr : r ≤ 4) (hc : c ≤ 2) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ 105 ∧ (7-c-(if r=4 then 2 else if r=0 then 0 else 1))*p ≤ 420 ∧
    (105*(4+c) < (10-r)*p ∨ (c=2 ∧ r=4 ∧ p=105)) := by
  have e : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
  have h : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl <;> rcases h with rfl|rfl|rfl <;>
    first | exact ⟨105,by decide⟩ | exact ⟨84,by decide⟩ | exact ⟨70,by decide⟩ | exact ⟨60,by decide⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem noBlock78 (r c : ℕ) (hr : r ≤ 4) (hc : c ≤ 2)
    (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+c))
    (sub : F ⊆ G.neighborFinset x ∩ Hᶜ) (large : 10 ≤ F.card+r)
    (pos : ∀ y ∈ F, 1 ≤ degIn G W y)
    (cap : ∀ y ∈ F, degIn G W y+c+(if r=4 then 2 else if r=0 then 0 else 1) ≤ 7)
    (rich : 0 < degIn G (heavy G Hᶜ W) x) : False := by
  obtain ⟨p,_,p1,p2,p3⟩ := cells78 r c hr hc
  let val := fun y => min (420*(n+1)/degIn G W y) (105*(n+1))
  have b : F.card*(p*(n+1)) ≤ ∑ y ∈ F, val y := by
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro y hy
    refine le_min ((Nat.le_div_iff_mul_le (pos y hy)).mpr ?_) (Nat.mul_le_mul_right _ p1)
    have h := cap y hy
    rw [mul_comm,← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right p
      (show degIn G W y ≤ 7-c-(if r=4 then 2 else if r=0 then 0 else 1) by omega)).trans p2)
  have a : 105*(4+c) ≤ F.card*p := by
    have g := Nat.mul_le_mul_right p (show 10-r ≤ F.card by omega)
    rcases p3 with k|⟨cc,rr,pp⟩
    · omega
    · rw [pp] at g ⊢; omega
  have lo : 105*(n+1)*(4+c) ≤ ∑ y ∈ F, val y := by
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right (n+1) a).trans (by rw [mul_assoc]; exact b)
  have inc : (∑ y ∈ F, val y) ≤ price G Hᶜ W x := sum_le_sum_of_subset sub
  rcases p3 with k|⟨cc,rr,_⟩
  · have g := Nat.mul_le_mul_right p (show 10-r ≤ F.card by omega)
    have z := Nat.mul_lt_mul_of_pos_right (k.trans_le g) (show 0 < n+1 by omega)
    rw [mul_assoc F.card] at z
    rw [mul_right_comm 105] at cheap
    exact z.not_ge (b.trans (inc.trans cheap))
  obtain ⟨y,hy⟩ := card_pos.mp rich
  obtain ⟨m,t⟩ := mem_inter.mp hy
  obtain ⟨l,d⟩ := mem_filter.mp t
  have no : y ∉ F := fun h => by have q0 := cap y h; rw [if_pos rr] at q0; omega
  have s : insert y F ⊆ G.neighborFinset x ∩ Hᶜ := insert_subset (mem_inter.mpr ⟨m,l⟩) sub
  have h : ∑ i ∈ insert y F, val i ≤ price G Hᶜ W x := sum_le_sum_of_subset s
  rw [sum_insert no] at h
  have u : degIn G W y ≤ n := by
    simpa [degIn] using card_le_univ (G.neighborFinset y ∩ W)
  have p0 : 1 ≤ val y := le_min ((Nat.le_div_iff_mul_le (by omega : 0 < degIn G W y)).mpr
    (by omega)) (by omega)
  omega
set_option maxHeartbeats 1600000 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem donor78 {α : Type} [Fintype α] (sz : Fintype.card α ≤ 3)
    (P : Fork78 G H W) (ws : W ⊆ H) (mx : x ∈ P.q) (hi : 16 ≤ G.degree x)
    (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+degIn G (H \ W) x))
    (rich : 0 < degIn G (heavy G Hᶜ W) x) :
    Joint70 G H P.q (fun _ : α => x) (links78 G H P.a) := by
  let M := links78 G H P.a
  have mh : ∀ i, M i ⊆ Hᶜ := fun i => low78 P i
  have hall (J : Finset (Fin 4)) : J.card ≤ (J.biUnion M).card := by
    rw [← card_image_of_injective J P.ci]
    exact card_le_card (image_subset_iff.mpr fun i hi' => mem_biUnion.mpr
      ⟨i,hi',link78 P i⟩)
  refine (single70 M mh).mpr ⟨hall,?_⟩
  intro J Z
  let B := J.biUnion M ∪ ((univ \ Z).biUnion fun v => first70 G H P.q x v)
  by_contra! bad
  change Z.card+B.card < J.card+Fintype.card α at bad
  let E := Z ∪ (B ∩ H)
  let D := B ∩ Hᶜ
  have paid : J.card ≤ D.card := by
    apply (hall J).trans
    apply card_le_card
    intro u hu
    obtain ⟨i,_,t⟩ := mem_biUnion.mp hu
    exact mem_inter.mpr ⟨mem_union_left _ hu,mh i t⟩
  have bound : E.card+D.card ≤ J.card+2 := by
    have := card_union_le Z (B ∩ H)
    have e : (B ∩ H).card+D.card = B.card := by
      unfold D
      rw [← sdiff_eq_inter_compl,add_comm,card_sdiff_add_card_inter]
    unfold E
    omega
  have ec : E.card ≤ 2 := by omega
  have out (u v : Fin n) (t : Offer57 G H P.q x u v) (m : v ∉ Z) : u ∈ B :=
    mem_union_right _ (mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,m⟩,mem_filter.mpr ⟨mem_univ _,t⟩⟩)
  have box : zone62 G H x ⊆ P.q ∪ E := by
    intro u hu
    obtain ⟨ad,h⟩ := zone69.mp hu
    by_cases o : u ∈ P.q
    · exact mem_union_left _ o
    refine mem_union_right _ (mem_union.mpr (or_iff_not_imp_left.mpr fun no => ?_))
    exact mem_inter.mpr ⟨out u u ⟨ad,o,h,o,.inl rfl⟩ no,h⟩
  have q := (grp69 _ (mem_union_left E mx) box).trans (card_union_le _ _)
  rw [P.sz.1] at q
  let A := G.neighborFinset x ∩ (H \ W)
  have ax : A ⊆ E \ W := by
    intro u h
    obtain ⟨t,d⟩ := mem_inter.mp h
    obtain ⟨hh,o⟩ := mem_sdiff.mp d
    exact mem_sdiff.mpr ⟨(mem_union.mp (box (mem_inter.mpr ⟨t,hh⟩))).resolve_left
      (fun l => o (P.sub l)),o⟩
  have ext := (card_le_card ax).trans (card_le_card sdiff_subset)
  let F := (G.neighborFinset x ∩ Hᶜ) \ D
  have fsub : F ⊆ G.neighborFinset x ∩ Hᶜ := sdiff_subset
  have fc : 10 ≤ F.card+J.card := by
    have h : F.card+D.card ≥ degIn G Hᶜ x := by
      unfold F degIn
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    have := LKS.Nine.splitDegree G H x
    omega
  have xc : x ∈ W := P.sub mx
  refine noBlock78 (G := G) (H := H) (W := W) (x := x) J.card A.card
    (by simpa using card_le_univ J) (by omega) cheap fsub fc ?_ ?_ rich
  · intro u hu
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp (fsub hu)).1).symm,xc⟩⟩
  intro u hu
  obtain ⟨l,m⟩ := mem_inter.mp (fsub hu)
  have ub : u ∉ B := fun h => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨h,m⟩)
  have o := omit78 P J m (fun t => ub (mem_union_left _ t))
  have inc : G.neighborFinset u ∩ W ⊆ (G.neighborFinset u ∩ P.q) ∪ (E ∩ W) := by
    intro v h
    obtain ⟨vu,vw⟩ := mem_inter.mp h
    by_cases vq : v ∈ P.q
    · exact mem_union_left _ (mem_inter.mpr ⟨vu,vq⟩)
    refine mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ ?_,vw⟩)
    by_contra vz
    exact ub (out u v ⟨(G.mem_neighborFinset _ _).mp l,
      fun z => mem_compl.mp m (ws (P.sub z)),ws vw,vq,.inr
      ⟨mem_compl.mp m,(G.mem_neighborFinset _ _).mp vu⟩⟩ vz)
  have a : degIn G W u ≤ degIn G P.q u+(E ∩ W).card :=
    (card_le_card inc).trans (card_union_le _ _)
  have := card_sdiff_add_card_inter E W
  have := card_le_card ax
  omega
end LKS.Round78


open LKS.Spider SimpleGraph Finset Function LKS_H2 LKS.Minimal
namespace LKS.Round78
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H A : Finset (Fin n)}
open scoped Classical

/-- Never lose an already available first step. The new offer can
    overlap an existing one. It will displace at most one request. -/
theorem save78 (mi : Reduced75 T G) (eq : H = high G k) (hk : 16 ≤ k)
    (P : Fork78 G H A) (ha : A ⊆ H) (i : Fin 5)
    (S : Finset (Fin n)) (fresh : ∀ l, P.c l ∉ S)
    (outside : ∀ y ∈ trap70 G H P.q, y ∉ S) :
    ∃ b : Fin 4 → Fin n, Injective b ∧ (∀ l, b l ∈ links78 G H P.a l ∧ b l ∉ S) ∧
      ∃ u v, Offer57 G H (P.q ∪ univ.image b) (P.a i) u v := by
  classical
  let L := fun l => links78 G H P.a l \ S
  let x := P.a i
  have qh := P.sub.trans ha
  have xm : x ∈ P.q := P.mem i
  have hal : Entrance.Hall L :=
    (all_card_le_biUnion_card_iff_existsInjective' L).mpr ⟨P.c,P.ci,fun l => mem_sdiff.mpr ⟨link78 P l,fresh l⟩⟩
  have lo (l) : L l ⊆ Hᶜ := sdiff_subset.trans (low78 P l)
  have mk (u v) (off : Offer57 G H P.q x u v) (av : Entrance.Avoid L u) :
      ∃ b : Fin 4 → Fin n, Injective b ∧ (∀ l, b l ∈ links78 G H P.a l ∧ b l ∉ S) ∧
      ∃ u v, Offer57 G H (P.q ∪ univ.image b) (P.a i) u v := by
    obtain ⟨b,bi,bl⟩ := av
    obtain ⟨g,uo,vh,vo,s⟩ := off
    refine ⟨b,bi,fun l => mem_sdiff.mp (bl l).1,u,v,
      ⟨g,?_,vh,?_,s⟩⟩
    · intro m
      obtain ⟨l,_,e⟩ := mem_image.mp ((mem_union.mp m).resolve_left uo)
      exact (bl l).2 e
    · intro m
      obtain ⟨l,_,rfl⟩ := mem_image.mp ((mem_union.mp m).resolve_left vo)
      exact mem_compl.mp (lo l (bl l).1) vh
  by_contra bad
  have closed : zone62 G H x ⊆ P.q := by
    intro v t
    obtain ⟨adj,h⟩ := zone69.mp t
    by_contra o
    apply bad
    exact mk v v ⟨adj,o,h,o,Or.inl rfl⟩ ⟨P.c,P.ci,fun l =>
      ⟨mem_sdiff.mpr ⟨link78 P l,fresh l⟩,fun e => P.cl l (e.symm ▸ h)⟩⟩
  obtain ⟨M,t,top⟩ := Entrance.largest hal
  let F := zone62 G Hᶜ x \ M.biUnion L
  have lock : F ⊆ trap70 G H P.q := by
    intro y m
    obtain ⟨z,o⟩ := mem_sdiff.mp m
    obtain ⟨xy,l⟩ := zone69.mp z
    refine mem_filter.mpr ⟨l,fun v a => ?_⟩
    obtain ⟨yv,h⟩ := zone69.mp a
    by_contra w
    have av := (Entrance.avoidIff hal y).mpr (fun U t' g =>
      o (biUnion_subset_biUnion_of_subset_left _ (top U t') g))
    exact bad (mk y v ⟨xy,fun m' => mem_compl.mp l (qh m'),h,w,Or.inr ⟨mem_compl.mp l,yv⟩⟩ av)
  have sz := P.sz.1
  have highx := (mem_filter.mp (eq ▸ qh xm : x ∈ high G k)).2
  have split := Nine.splitDegree G H x
  have q := grp69 _ xm closed
  have d : degIn G Hᶜ x = (zone62 G Hᶜ x).card := rfl
  have r := card_sdiff_add_card_inter (zone62 G Hᶜ x) (M.biUnion L)
  have b := card_le_card (show zone62 G Hᶜ x ∩ M.biUnion L ⊆ M.biUnion L from inter_subset_right)
  have shut : x ∈ shut70 G H P.q := mem_filter.mpr ⟨xm,closed⟩
  have z := minHigh75 mi eq
  have pay := bound75 mi eq qh (by omega) ⟨x,shut⟩
  have pos := card_pos.mpr (show (shut70 G H P.q).Nonempty from ⟨x,shut⟩)
  have bound := card_le_card lock
  have mc : M.card ≤ 4 := by simpa using card_le_univ M
  unfold Entrance.Tight at t
  change F.card + _ = _ at r
  have fc : 8 ≤ F.card := by omega
  have full : M = univ := eq_univ_of_card M (by simp;omega)
  have inc : ∀ j : Fin 5, ∃ l : Fin 4, near78 l j := by unfold near78 left78; decide
  obtain ⟨l,li⟩ := inc i
  obtain ⟨j,lj⟩ : ∃ j, near78 l j ∧ j ≠ i := by
    revert li
    exact (by unfold near78 left78; decide : ∀ u v, near78 u v → ∃ w, near78 u w ∧ w ≠ v) l i
  have low : F ⊆ (high G k)ᶜ := by rw [←eq]; exact lock.trans (filter_subset _ _)
  have small : highNeighbors G k F ⊆ P.q.erase (P.a j) := by
    intro v m
    obtain ⟨h,y,a,e⟩ := mem_filter.mp m
    have z' : v ∈ zone62 G H y := zone69.mpr ⟨e,eq.symm ▸ h⟩
    refine mem_erase.mpr ⟨?_,(mem_filter.mp (lock a)).2 z'⟩
    rintro rfl
    obtain ⟨yx,yl⟩ := zone69.mp (mem_sdiff.mp a).1
    apply (mem_sdiff.mp a).2
    refine mem_biUnion.mpr ⟨l,full.symm ▸ mem_univ _,mem_sdiff.mpr ⟨into78 ⟨yl,?_⟩,outside _ (lock a)⟩⟩
    intro w nw
    have ww : w = i ∨ w = j :=
      (by unfold near78 left78; decide : ∀ u v s t, near78 u v → near78 u s → s ≠ v → near78 u t →
        t = v ∨ t = s) l i j w li lj.1 lj.2 nw
    rcases ww with rfl|rfl
    · exact yx.symm
    exact e
  have last := expand75 mi F (card_pos.mp (by omega)) low
  have w := card_le_card small
  rw [card_erase_of_mem (P.mem j)] at w
  omega
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H W : Finset (Fin n)}
variable {α : Type} [Fintype α] {x : Fin n}

theorem wake78 (P : Fork78 G H W) (ws : W ⊆ H) (mi : Reduced75 T G)
    (eq : H=high G k) (hk : 16 ≤ k) (D : Finset (Fin 5)) :
    ∃ R : Fork78 G H W, R.a=P.a ∧
      (∀ i ∈ D, ∃ u v, Offer57 G H (R.q ∪ R.b) (R.a i) u v) ∧
      ∀ w u v, Offer57 G H (P.q ∪ P.b) w u v → Offer57 G H (R.q ∪ R.b) w u v := by
  induction D using Finset.induction_on with
  | empty => exact ⟨P,rfl,by simp,fun _ _ _ t => t⟩
  | @insert i D _ ih =>
    obtain ⟨R,h,o,keep⟩ := ih
    let S := (R.b ∪ trap70 G H R.q)ᶜ
    obtain ⟨b,bi,bl,u,v,f⟩ := save78 mi eq hk R ws i S
      (fun l m => mem_compl.mp m (mem_union_left _ (R.used l)))
      (fun _ t m => mem_compl.mp m (mem_union_right _ t))
    let V : Fork78 G H W := ⟨R.a,b,R.ai,bi,R.ah,
      fun l => (get78 R (bl l).1).1,fun l => (get78 R (bl l).1).2⟩
    have up (w s t) (off : Offer57 G H (R.q ∪ R.b) w s t) : Offer57 G H (V.q ∪ V.b) w s t := by
      obtain ⟨a,y,m,z,r⟩ := off
      refine ⟨a,?_,m,?_,r⟩
      · intro q
        obtain ⟨l,_,e⟩ := mem_image.mp ((mem_union.mp q).resolve_left (fun g => y (mem_union_left _ g)))
        apply (bl l).2
        rw [show b l=s from e]
        apply mem_compl.mpr
        intro g
        obtain ⟨low,sh⟩ := mem_filter.mp ((mem_union.mp g).resolve_left (fun p => y (mem_union_right _ p)))
        rcases r with e'|⟨_,a'⟩
        · exact mem_compl.mp low (e'.symm ▸ m)
        exact z (mem_union_left _ (sh (zone69.mpr ⟨a',m⟩)))
      intro q
      obtain ⟨l,_,e⟩ := mem_image.mp ((mem_union.mp q).resolve_left (fun g => z (mem_union_left _ g)))
      exact V.cl l (e.symm ▸ m)
    refine ⟨V,h,?_,fun w a c t => up _ _ _ (keep w a c t)⟩
    intro j jm
    rcases mem_insert.mp jm with rfl|d
    · exact ⟨u,v,f⟩
    obtain ⟨s,t,h'⟩ := o j d
    exact ⟨s,t,up _ _ _ h'⟩

end LKS.Round78
open Finset SimpleGraph Function LKS_H2 LKS.Minimal
open LKS.Spider
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H A B : Finset (Fin n)}
variable {α : Type} [Fintype α] {x : Fin n} {r : α → Fin n}

omit [DecidableRel G.Adj] in
theorem displace78 [Nonempty α] {u v : Fin n} (old : Pack69 G H B r)
    (new : Offer57 G H B x u v) :
    ∃ i, Pack69 G H B (Function.update r i x) := by
  obtain ⟨f,g,fi,gi,o⟩ := old
  by_cases step : ∃ i, f i = u
  · obtain ⟨i,rfl⟩ := step
    refine ⟨i,f,g,fi,gi,?_⟩
    intro j
    by_cases h : j=i
    · subst j
      rw [Function.update_self]
      exact ⟨new.1,(o i).2⟩
    rw [Function.update_of_ne h]
    exact o j
  have can : ∃ i : α, ∀ j, j ≠ i → g j ≠ v := by
    by_cases t : ∃ i, g i = v
    · obtain ⟨i,rfl⟩ := t
      exact ⟨i,fun _ h e => h (gi e)⟩
    exact ⟨Classical.arbitrary α,fun j _ e => t ⟨j,e⟩⟩
  obtain ⟨i,d⟩ := can
  have change (a : α → Fin n) (w) (ai : Injective a) (out : ∀ j, j ≠ i → a j ≠ w) :
      Injective (Function.update a i w) := by
    intro j l e
    by_cases h : j=i <;> by_cases t : l=i
    · exact h.trans t.symm
    · exact False.elim (out l t (by simpa [h,t] using e.symm))
    · exact False.elim (out j h (by simpa [h,t] using e))
    exact ai (by simpa [h,t] using e)
  refine ⟨i,_,_,change f u fi (fun j _ e => step ⟨j,e⟩),change g v gi d,?_⟩
  intro j
  by_cases h : j=i
  · simpa [h] using new
  simpa [h] using o j

theorem transfer78 (mi : Reduced75 T G) (eq : H = high G k) (hk : 16 ≤ k)
    (P : Fork78 G H A) (ha : A ⊆ H)
    (old : Joint70 G H P.q r (links78 G H P.a)) (j : Fin 5) :
    ∃ b, Injective b ∧ (∀ l, b l ∈ links78 G H P.a l) ∧
      Pack69 G H (P.q ∪ univ.image b) r ∧
      ∃ u v, Offer57 G H (P.q ∪ univ.image b) (P.a j) u v := by
  obtain ⟨a,ai,al,f,g,fi,gi,o⟩ := old
  let R : Fork78 G H A := ⟨P.a,a,P.ai,ai,P.ah,
    fun l => (get78 P (al l)).1,fun l => (get78 P (al l)).2⟩
  have fresh (l) : R.c l ∉ univ.image f := by
    intro m
    obtain ⟨i,_,e⟩ := mem_image.mp m
    exact (o i).2.1 (mem_union_right _ (e.symm ▸ mem_image_of_mem a (mem_univ l)))
  have out (y) (m : y ∈ trap70 G H R.q) : y ∉ univ.image f := by
    intro t
    obtain ⟨i,_,rfl⟩ := mem_image.mp t
    obtain ⟨_,_,h,d,w⟩ := o i
    obtain ⟨l,sh⟩ := mem_filter.mp m
    rcases w with e|⟨_,e⟩
    · exact mem_compl.mp l (e.symm ▸ h)
    exact d (mem_union_left _ (sh (zone69.mpr ⟨e,h⟩)))
  obtain ⟨b,bi,bl,y,v,t⟩ := save78 mi eq hk R ha j _ fresh out
  refine ⟨b,bi,fun i => (bl i).1,⟨f,g,fi,gi,?_⟩,y,v,t⟩
  intro i
  obtain ⟨e,p,h,d,w⟩ := o i
  refine ⟨e,?_,h,?_,w⟩
  · intro z
    obtain ⟨l,_,s⟩ := mem_image.mp ((mem_union.mp z).resolve_left (fun t => p (mem_union_left _ t)))
    exact (bl l).2 (s.symm ▸ mem_image_of_mem f (mem_univ i))
  intro z
  obtain ⟨l,_,s⟩ := mem_image.mp ((mem_union.mp z).resolve_left (fun t => d (mem_union_left _ t)))
  exact (get78 R (bl l).1).1 (s.symm ▸ h)

theorem changeOwner78 [Nonempty α] (mi : Reduced75 T G) (eq : H = high G k) (hk : 16 ≤ k)
    (P : Fork78 G H A) (ha : A ⊆ H)
    (old : Joint70 G H P.q r (links78 G H P.a)) (j : Fin 5) :
    ∃ i, Joint70 G H P.q (Function.update r i (P.a j)) (links78 G H P.a) := by
  obtain ⟨b,bi,bl,pack,_,_,t⟩ := transfer78 mi eq hk P ha old j
  obtain ⟨i,new⟩ := displace78 pack t
  exact ⟨i,b,bi,bl,new⟩

theorem borrow78 (mi : Reduced75 T G) (eq : H = high G k) (hk : 16 ≤ k)
    (P : Fork78 G H A) (ha : A ⊆ H)
    (old : Joint70 G H P.q (fun _ : α => x) (links78 G H P.a))
    (i : α) (j : Fin 5) (atI : r i = P.a j) (other : ∀ l, l ≠ i → r l = x) :
    Joint70 G H P.q r (links78 G H P.a) := by
  let : Nonempty α := ⟨i⟩
  obtain ⟨d,b,bi,bl,f,g,fi,gi,o⟩ := changeOwner78 mi eq hk P ha old j
  let e := Equiv.swap i d
  refine ⟨b,bi,bl,f ∘ e,g ∘ e,fi.comp e.injective,gi.comp e.injective,?_⟩
  intro l
  have s := o (e l)
  have ed : e i = d := Equiv.swap_apply_left _ _
  by_cases h : l=i
  · subst l
    simpa only [comp_apply,ed,Function.update_self,atI] using s
  have ne : e l ≠ d := fun t => h (e.injective (t.trans ed.symm))
  simpa only [comp_apply,Function.update_of_ne ne,other l h] using s
end LKS.Round78


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider
open LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q B S W : Finset (Fin n)} {x y z : Fin n} {T : SimpleGraph (Fin (k+1))}

def deny78 (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) (J : Finset (Fin 5)) :=
  ∀ (a : Fin 5 → Fin n), Injective a → (∀ i, a i ∈ H) →
    ∀ x y z, J.image a = {x,y,z} → ¬ Joint70 G H (univ.image a) (trio x y z) (links78 G H a)
omit [DecidableRel G.Adj] in
theorem linkIn78 {a : Fin 5 → Fin n} {i : Fin 4} {u : Fin n} (m : u ∈ Hᶜ)
    (h : ∀ j, near78 i j → G.Adj u (a j)) : u ∈ links78 G H a i := mem_filter.mpr ⟨m,h⟩
omit [DecidableRel G.Adj] in
theorem linkLow78 {a : Fin 5 → Fin n} {i : Fin 4} {u : Fin n} (m : u ∈ links78 G H a i) : u ∈ Hᶜ := (mem_filter.mp m).1

set_option maxHeartbeats 2000000 in
theorem fill78 (a : Fin 5 → Fin n) (b : Fin 4 → Fin n) (bi : Injective b)
    (ok : ∀ i, (b i ∈ B ∧ b i ∈ links78 G H a i) ∨ rich G H (a (left78 i)) (a i.succ))
    (p : Pack69 G H (Q ∪ B) (trio x y z)) :
    Joint70 G H Q (trio x y z) (links78 G H a) := by
  obtain ⟨f,g,fi,gi,o⟩ := p
  let A := univ.image f
  let L := fun i => links78 G H a i \ A
  have sm : A.card ≤ 3 := card_image_le.trans (by simp)
  have hall (D : Finset (Fin 4)) : D.card ≤ (D.biUnion L).card := by
    by_cases t : ∀ i ∈ D, b i ∈ B ∧ b i ∈ links78 G H a i
    · rw [← card_image_of_injective D bi]
      apply card_le_card
      rintro _ h
      obtain ⟨i,im,rfl⟩ := mem_image.mp h
      refine mem_biUnion.mpr ⟨i,im,mem_sdiff.mpr ⟨(t i im).2,?_⟩⟩
      intro u
      obtain ⟨j,_,e⟩ := mem_image.mp u
      exact (o j).2.1 (mem_union_right _ (e.symm ▸ (t i im).1))
    push Not at t
    obtain ⟨i,im,h⟩ := t
    have big : rich G H (a (left78 i)) (a i.succ) :=
      (ok i).resolve_left fun d => h d.1 d.2
    have s : zone62 G Hᶜ (a (left78 i)) ∩ zone62 G Hᶜ (a i.succ) ⊆ D.biUnion L ∪ A := by
      intro u um
      by_cases v : u ∈ A
      · exact mem_union_right _ v
      obtain ⟨l,r⟩ := mem_inter.mp um
      refine mem_union_left _ (mem_biUnion.mpr ⟨i,im,mem_sdiff.mpr ⟨linkIn78 (zone69.mp l).2 ?_,v⟩⟩)
      rintro j (rfl|rfl)
      · exact (zone69.mp l).1.symm
      exact (zone69.mp r).1.symm
    have := (card_le_card s).trans (card_union_le _ _)
    have d : D.card ≤ 4 := by simpa using card_le_univ D
    unfold rich at big
    omega
  obtain ⟨c,ci,cm⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  refine ⟨c,ci,fun i => (mem_sdiff.mp (cm i)).1,f,g,fi,gi,?_⟩
  intro j
  obtain ⟨u,l,h,r,w⟩ := o j
  refine ⟨u,?_,h,?_,w⟩
  · intro e
    obtain ⟨i,_,q⟩ := mem_image.mp ((mem_union.mp e).resolve_left fun t => l (mem_union_left _ t))
    exact (mem_sdiff.mp (cm i)).2 (q.symm ▸ mem_image_of_mem f (mem_univ j))
  intro e
  obtain ⟨i,_,q⟩ := mem_image.mp ((mem_union.mp e).resolve_left fun t => r (mem_union_left _ t))
  exact mem_compl.mp (linkLow78 (mem_sdiff.mp (cm i)).1) (q.symm ▸ h)
end LKS.Round78
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider
open LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q B S W : Finset (Fin n)} {x y z : Fin n} {T : SimpleGraph (Fin (k+1))}
variable {v u : Fin n}
variable {p w h : Fin n}
variable {a : Fin 5 → Fin n} {b : Fin 4 → Fin n} {J : Finset (Fin 5)} {r : Fin 5} {c : Fin n}
def fits78 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n))
    (a : Fin 5 → Fin n) (b : Fin 4 → Fin n) :=
  ∀ i, (b i ∈ B ∧ b i ∈ links78 G H a i) ∨ rich G H (a (left78 i)) (a i.succ)
def tip78 (G : SimpleGraph (Fin n)) (H : Finset (Fin n))
    (a : Fin 5 → Fin n) (b : Fin 4 → Fin n) (r : Fin 5) (c : Fin n) :=
  ∀ i, near78 i r → b i=c ∧ b i ∈ links78 G H a i
omit [DecidableRel G.Adj] in
theorem linkOut78 {i : Fin 4} (m : u ∈ links78 G H a i) :
    ∀ j, near78 i j → G.Adj u (a j) := (mem_filter.mp m).2

set_option maxHeartbeats 3200000 in
theorem seal78 (mi : Reduced75 T G) (eq : H=high G k) (hk : 16 ≤ k)
    (no : deny78 G H J) (ai : Injective a) (ah : ∀ i, a i ∈ H)
    (q : univ.image a=Q) (j : J.image a={x,y,z}) (bi : Injective b)
    (ok : fits78 G H B a b) (bc : B.card ≤ 3) (bl : B ⊆ Hᶜ)
    (ne : y ≠ z) (d : Tie G H Q B y z v) (gift : send G H Q B x)
    (rj : r ∉ J) (tp : tip78 G H a b r c) (cm : c ∈ B)
    (go : c ∈ leak G H (insert v Q) y ∨ c ∈ leak G H (insert v Q) z) :
    ¬G.Adj y (a r) ∧ ¬G.Adj z (a r) := by
  have qh : Q ⊆ H := by
    rw [←q]
    rintro i m
    obtain ⟨l,_,rfl⟩ := mem_image.mp m
    exact ah _
  have qc : Q.card=5 := by rw [←q,card_image_of_injective _ ai];simp
  have mem (i) : a i ∈ Q := q ▸ mem_image_of_mem a (mem_univ i)
  have inJ (i) (m : i ∈ ({x,y,z} : Finset _)) : i ∈ Q ∧ a r ≠ i := by
    rw [← j] at m
    obtain ⟨l,lm,rfl⟩ := mem_image.mp m
    exact ⟨mem _,fun e => rj ((ai e).symm ▸ lm)⟩
  obtain ⟨ym,wy⟩ := inJ y (by simp)
  obtain ⟨zm,wz⟩ := inJ z (by simp)
  have le : c ∉ trap70 G H (insert v Q) := go.elim (fun l => (mem_sdiff.mp l).2) (fun l => (mem_sdiff.mp l).2)
  obtain ⟨u,um,out⟩ := not_subset.mp (show ¬zone62 G H c ⊆ insert v Q from
    fun s => le (mem_filter.mpr ⟨bl cm,s⟩))
  obtain ⟨cu,uh⟩ := zone69.mp um
  have miss (i) : u ≠ a i := fun e => out (mem_insert_of_mem (e.symm ▸ mem i))
  let f := fun i => if i=r then u else a i
  have fi : Injective f := by
    intro i l e
    unfold f at e
    split at e <;> split at e <;> first | exact ai e | grind
  have fh (i) : f i ∈ H := by unfold f;split <;> first | exact uh | exact ah _
  have same : J.image f={x,y,z} := by
    rw [←j]
    exact image_congr fun i m => if_neg (fun e : i=r => rj (e ▸ m))
  have sub : univ.image f ⊆ insert u (Q.erase (a r)) := by
    intro t tm
    obtain ⟨i,_,rfl⟩ := mem_image.mp tm
    unfold f
    split
    · exact mem_insert_self _ _
    · next e => exact mem_insert_of_mem (mem_erase.mpr ⟨ai.ne e,mem _⟩)
  have fit : fits78 G H B f b := by
    intro i
    by_cases t : near78 i r
    · obtain ⟨e,l⟩ := tp i t
      refine .inl ⟨e.symm ▸ cm,linkIn78 (linkLow78 l) ?_⟩
      intro s sm
      unfold f
      split
      · rw [e];exact cu
      exact linkOut78 l s sm
    rcases ok i with l|l
    · refine .inl ⟨l.1,linkIn78 (linkLow78 l.2) ?_⟩
      intro s sm
      rw [show f s=a s from if_neg (fun e : s=r => t (e ▸ sm))]
      exact linkOut78 l.2 s sm
    apply Or.inr
    have u1 : (left78 i) ≠ r := fun e => t (.inl e.symm)
    have u2 : i.succ ≠ r := fun e => t (.inr e.symm)
    simpa only [f,if_neg u1,if_neg u2] using l
  rw [←not_or]
  intro adj
  obtain ⟨s,t,si,ti,off⟩ := release77 mi eq hk qh qc bc bl ym zm ne (mem r) wy wz d gift uh out adj
  exact no f fi fh x y z same (fill78 f b bi fit ⟨s,t,si,ti,fun i =>
    shrink77 (off i) (union_subset_union sub Subset.rfl)⟩)
end LKS.Round78
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider
open LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q B S W : Finset (Fin n)} {x y z : Fin n} {T : SimpleGraph (Fin (k+1))}
variable {P : Fork78 G H W} {J : Finset (Fin 5)} {o : Fin 5}
structure Game78 (P : Fork78 G H W) (J : Finset (Fin 5)) (o : Fin 5) : Prop where
  base : W ⊆ H
  lost : deny78 G H J
  live : alive G H P.q P.b
  gift : send G H P.q P.b (P.a o)
  host : ∃ k, 16 ≤ k ∧ ∃ T : SimpleGraph (Fin (k+1)), Reduced75 T G ∧ H=high G k

def touch78 (P : Fork78 G H W) (i : Fin 4) (j : Fin 5) := G.Adj (P.c i) (P.a j)
def possible78 (P : Fork78 G H W) (K : Finset (Fin 4)) (σ : Fin 5 → Fin 5) (π : Fin 4 → Fin 4) :=
  ∀ i, (π i ∈ K → touch78 P (π i) (σ (left78 i)) ∧ touch78 P (π i) (σ i.succ)) ∧
       (π i ∉ K → rich G H (P.a (σ (left78 i))) (P.a (σ i.succ)))

set_option maxHeartbeats 3800000 in
theorem play78 (g : Game78 P J o) (σ : Fin 5 → Fin 5) (π : Fin 4 → Fin 4) (K : Finset (Fin 4)) (i l : Fin 5)
    (si : Injective σ) (pi : Injective π) (map : J.image σ = {o,i,l}) (ne : i ≠ l)
    (fit : possible78 P K σ π) :
    rich G H (P.a i) (P.a l) ∧ 2 ≤ K.card ∧ (K.card ≤ 3 →
    ∃ v, Tie G H P.q (K.image P.c) (P.a i) (P.a l) v ∧
      ∀ r ∉ J, ∀ t ∈ K, (∀ u, near78 u r → π u=t) →
       guard G H P.q (K.image P.c) (P.a i) (P.a l) v (P.c t) (P.a (σ r))) := by
  obtain ⟨k,hk,T,mi,eq⟩ := g.host
  let a := P.a ∘ σ
  let b := P.c ∘ π
  let B := K.image P.c
  have q : univ.image a=P.q := by
    unfold a Fork78.q
    rw [←image_image,image_univ_of_surjective (Finite.surjective_of_injective si)]
  have j : J.image a={P.a o,P.a i,P.a l} := by
    unfold a
    rw [←image_image,map,image_insert,image_insert,image_singleton]
  have ah (r) : a r ∈ H := g.base (P.ah _)
  have ai : Injective a := P.ai.comp si
  have bi : Injective b := P.ci.comp pi
  have be : B.card=K.card := card_image_of_injective _ P.ci
  have bs : B ⊆ P.b := image_subset_image (subset_univ _)
  have bl : B ⊆ Hᶜ := by
    intro u h
    obtain ⟨r,_,rfl⟩ := mem_image.mp h
    exact mem_compl.mpr (P.cl _)
  have used (t) (m : π t ∈ K) : b t ∈ B ∧ b t ∈ links78 G H a t := by
    refine ⟨mem_image_of_mem P.c m,linkIn78 (mem_compl.mpr (P.cl _)) ?_⟩
    rintro s (rfl|rfl)
    · exact ((fit t).1 m).1
    exact ((fit t).1 m).2
  have ok : fits78 G H B a b := by
    intro t
    by_cases h : π t ∈ K
    · exact .inl (used t h)
    exact .inr ((fit t).2 h)
  have live : alive G H P.q B := by
    intro v vm
    obtain ⟨f,t,p⟩ := g.live v vm
    exact ⟨f,t,shrink77 p (union_subset_union Subset.rfl bs)⟩
  have gift : send G H P.q B (P.a o) := by
    obtain ⟨f,t,fi,ti,h⟩ := g.gift
    exact ⟨f,t,fi,ti,fun j => shrink77 (h j) (union_subset_union Subset.rfl bs)⟩
  have bad : ¬ Pack69 G H (P.q ∪ B) (trio (P.a o) (P.a i) (P.a l)) := by
    intro h
    apply g.lost a ai ah _ _ _ j
    rw [q]
    exact fill78 a b bi ok h
  have c : B.card ≤ 4 := be.le.trans (by simpa using card_le_univ K)
  obtain ⟨rich0,cost,f⟩ := force77 mi eq hk (P.sub.trans g.base) P.sz.1 bl c
    (P.mem _) (P.mem _) (P.ai.ne ne) live gift bad (P.mem o)
  refine ⟨rich0,by omega,fun bound => ?_⟩
  obtain ⟨v,d⟩ := f (by omega)
  refine ⟨v,d,fun r rj t tm req => ?_⟩
  have tp : tip78 G H a b r (P.c t) := by
    intro u un
    exact ⟨congrArg P.c (req _ un),(used _ ((req _ un).symm ▸ tm)).2⟩
  have miss : a r ∉ J.image a := by
    intro h
    obtain ⟨l,lm,e⟩ := mem_image.mp h
    exact rj (ai e ▸ lm)
  rw [j] at miss
  have wy : a r ≠ P.a i := fun e => miss (e.symm ▸ (by simp : P.a i ∈ ({P.a o,P.a i,P.a l} : Finset _)))
  have wz : a r ≠ P.a l := fun e => miss (e.symm ▸ (by simp : P.a l ∈ ({P.a o,P.a i,P.a l} : Finset _)))
  exact guard77 (B:=B) (w:=a r) d P.sz.1 (P.mem _) (P.mem _) (P.mem (σ r)) wy wz (by omega)
    (mem_image_of_mem P.c tm) (seal78 (a:=a) (b:=b) (r:=r) (B:=B) mi eq hk g.lost ai ah q j bi ok (by omega) bl
      (P.ai.ne ne) d gift rj tp (mem_image_of_mem P.c tm))

theorem mark78 {v : Fin n} {K : Finset (Fin 4)} {i l r : Fin 5} {u e : Fin 4}
    (g : guard G H P.q (K.image P.c) (P.a i) (P.a l) v (P.c u) (P.a r))
    (em : e ∈ K) (ne : e ≠ u) :
    touch78 P e i ∧ touch78 P e l := by
  obtain ⟨b,c⟩ := g.2.1 _ (mem_image_of_mem P.c em) (P.ci.ne ne)
  exact ⟨(zone69.mp (mem_sdiff.mp b).1).1.symm,(zone69.mp (mem_sdiff.mp c).1).1.symm⟩
end LKS.Round78
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider
open LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q B S W : Finset (Fin n)} {x y z : Fin n} {T : SimpleGraph (Fin (k+1))}
set_option maxHeartbeats 3500000 in
theorem startGame78 (mi : Reduced75 T G) (eq : H=high G k) (hk : 16 ≤ k)
    (ws : W ⊆ H) (place : ∀ i, ForkAt G H W x i)
    (gift : ∀ P : Fork78 G H W, x ∈ P.q →
      Joint70 G H P.q (fun _ : Fin 3 => x) (links78 G H P.a))
    {J : Finset (Fin 5)} (no : deny78 G H J) (o : Fin 5) :
    ∃ R : Fork78 G H W, Game78 R J o := by
  obtain ⟨P,e⟩ := place o
  obtain ⟨b,bi,bl,f,g,fi,gi,off⟩ := gift P (e ▸ P.mem o)
  let B : Fork78 G H W := ⟨P.a,b,P.ai,bi,P.ah,
    fun l => (get78 P (bl l)).1,fun l => (get78 P (bl l)).2⟩
  obtain ⟨R,ra,live,up⟩ := wake78 B ws mi eq hk univ
  change R.a=P.a at ra
  refine ⟨R,ws,no,?_,?_,k,hk,T,mi,eq⟩
  · intro i im
    obtain ⟨l,_,rfl⟩ := mem_image.mp im
    exact live l (mem_univ l)
  unfold send
  rw [ra,e]
  exact ⟨f,g,fi,gi,fun t => up _ _ _ (off t)⟩

end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem share78 (p : Tie G H Q B x z v) (q : Tie G H Q D y z u)
    (zm : z ∈ Q) (s : B ⊆ M) (t : D ⊆ M) (live : alive G H Q M) : v=u := by
  obtain ⟨i,j,o⟩ := live z zm
  have only {C : Finset (Fin n)} {a b} (r : Tie G H Q C b z a) (sub : C ⊆ M) : j=a := by
    have out : j ∉ Q := fun m => o.2.2.2.1 (mem_union_left _ m)
    obtain ⟨h,l,m,_,f⟩ := o
    apply Or.resolve_right _ out
    apply mem_insert.mp
    rcases f with rfl|f
    · exact (r.each z (.inr rfl)).1 (zone69.mpr ⟨h,m⟩)
    have g : i ∈ trap70 G H (insert a Q) := by
      by_contra bad
      exact l (mem_union_right _ (sub ((r.each z (.inr rfl)).2.1
        (mem_sdiff.mpr ⟨zone69.mpr ⟨h,mem_compl.mpr f.1⟩,bad⟩))))
    exact (mem_filter.mp g).2 (zone69.mpr ⟨f.2,m⟩)
  exact (only p s).symm.trans (only q t)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem triple78 (mi : Reduced75 T G) (eq : H=high G k) (hk : 16 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card=5)
    (p : Tie G H Q B x z v) (q : Tie G H Q D y z v)
    (xm : x ∈ Q) (ym : y ∈ Q) (zm : z ∈ Q)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (bc : B.card ≤ 3) (dc : D.card ≤ 3) : rich G H x y ∧ 3 ≤ B.card ∧ 3 ≤ D.card := by
  let S := insert v Q
  have sc : S.card=6 := by rw [show S=insert v Q from rfl,card_insert_of_notMem p.vo,qc]
  have sh : S ⊆ H := insert_subset p.vh qh
  have xm' : x ∈ shut70 G H S := mem_filter.mpr ⟨mem_insert_of_mem xm,(p.each x (.inl rfl)).1⟩
  have ym' : y ∈ shut70 G H S := mem_filter.mpr ⟨mem_insert_of_mem ym,(q.each y (.inl rfl)).1⟩
  have zm' : z ∈ shut70 G H S := mem_filter.mpr ⟨mem_insert_of_mem zm,(p.each z (.inr rfl)).1⟩
  have big := minHigh75 mi eq
  have b := bound75 mi eq sh (by omega) ⟨_,xm'⟩
  have tr : ({x,y,z} : Finset _) ⊆ shut70 G H S :=
    insert_subset xm' (insert_subset ym' (singleton_subset_iff.mpr zm'))
  have t := card_le_card tr
  rw [card_insert_of_notMem (by simp [xy,xz]),card_insert_of_notMem (by simp [yz]),card_singleton] at t
  have h : (trap70 G H S).card ≤ 8 := by omega
  have all {a C} (d : Tie G H Q C a z v) (am : a ∈ Q) (ct : C.card ≤ 3) :
      3 ≤ C.card ∧ 8 ≤ (trap70 G H S).card ∧ trap70 G H S ⊆ zone62 G Hᶜ a := by
    obtain ⟨_,ls,_,da⟩ := d.each a (.inl rfl)
    have e := (mem_filter.mp (eq ▸ qh am : a ∈ high G k)).2
    have sp := Nine.splitDegree G H a
    have cl := card_le_card ls
    change (zone62 G Hᶜ a \ trap70 G H S).card ≤ C.card at cl
    have m := card_sdiff_add_card_inter (zone62 G Hᶜ a) (trap70 G H S)
    have i := card_le_card (inter_subset_right : zone62 G Hᶜ a ∩ trap70 G H S ⊆ trap70 G H S)
    change degIn G H a + (zone62 G Hᶜ a).card = _ at sp
    refine ⟨by omega,by omega,?_⟩
    have sub : zone62 G Hᶜ a ∩ trap70 G H S = trap70 G H S :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    exact sub ▸ (inter_subset_left : zone62 G Hᶜ a ∩ trap70 G H S ⊆ zone62 G Hᶜ a)
  obtain ⟨a,i,o⟩ := all p xm bc
  obtain ⟨b,_,l⟩ := all q ym dc
  exact ⟨(show 7 ≤ (trap70 G H S).card by omega).trans (card_le_card (subset_inter o l)),a,b⟩
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W A X Q B S : Finset (Fin n)} {x y z v w a b c d : Fin n}
variable {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α]
variable {P : Fork78 G H W}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem win01278 (g : Game78 P {0,1,2} 2) : False := by
  have r0 := play78 g (five 0 1 2 3 4) (four 0 1 2 3) {0,1,2,3} 0 1
    (by unfold Injective;decide) (by unfold Injective;decide) (by decide) (by decide) (by
    intro t
    fin_cases t
    · exact ⟨fun _ => ⟨P.ed 0 0 (.inl rfl),P.ed 0 1 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 1 0 (.inl rfl),P.ed 1 2 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 2 0 (.inl rfl),P.ed 2 3 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 3 1 (.inl rfl),P.ed 3 4 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩)
  have r1 := play78 g (five 0 1 2 3 4) (four 0 1 2 3) {1,2,3} 0 1
    (by unfold Injective;decide) (by unfold Injective;decide) (by decide) (by decide) (by
    intro t
    fin_cases t
    · exact ⟨fun o => False.elim ((by decide : 0 ∉ ({1,2,3} : Finset (Fin 4))) o),fun _ => r0.1⟩
    · exact ⟨fun _ => ⟨P.ed 1 0 (.inl rfl),P.ed 1 2 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 2 0 (.inl rfl),P.ed 2 3 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 3 1 (.inl rfl),P.ed 3 4 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩)
  obtain ⟨_,d,h⟩ := r1.2.2 (by decide)
  have g0 := h 3 (by decide) 2 (by decide) (by unfold near78 left78;decide)
  have g4 := h 4 (by decide) 3 (by decide) (by unfold near78 left78;decide)
  exact twoTips77 (w:=P.a 3) (w':=P.a 4) (c:=P.c 2) (c':=P.c 3) d P.sz.1 (P.mem _) (P.mem _) (P.mem _)
    (P.ai.ne (by decide)) (P.ai.ne (by decide)) (P.ai.ne (by decide))
    (mem_image_of_mem P.c (by decide)) (mem_image_of_mem P.c (by decide))
    (P.ci.ne (by decide)) (by rw [card_image_of_injective _ P.ci];decide) g0 g4
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W A X Q B S : Finset (Fin n)} {x y z v w a b c d : Fin n}
variable {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α]
variable {P : Fork78 G H W}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem win01478 (g : Game78 P {0,1,4} 4) : False := by
  have r0 := play78 g (five 0 1 2 3 4) (four 0 1 2 3) {0,1,2,3} 0 1
    (by unfold Injective;decide) (by unfold Injective;decide) (by decide) (by decide) (by
    intro t
    fin_cases t
    · exact ⟨fun _ => ⟨P.ed 0 0 (.inl rfl),P.ed 0 1 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 1 0 (.inl rfl),P.ed 1 2 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 2 0 (.inl rfl),P.ed 2 3 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 3 1 (.inl rfl),P.ed 3 4 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩)
  have r1 := play78 g (five 0 1 2 3 4) (four 0 1 2 3) {1,2,3} 0 1
    (by unfold Injective;decide) (by unfold Injective;decide) (by decide) (by decide) (by
    intro t
    fin_cases t
    · exact ⟨fun o => False.elim ((by decide : 0 ∉ ({1,2,3} : Finset (Fin 4))) o),fun _ => r0.1⟩
    · exact ⟨fun _ => ⟨P.ed 1 0 (.inl rfl),P.ed 1 2 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 2 0 (.inl rfl),P.ed 2 3 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 3 1 (.inl rfl),P.ed 3 4 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩)
  obtain ⟨_,d,h⟩ := r1.2.2 (by decide)
  have g0 := h 2 (by decide) 1 (by decide) (by unfold near78 left78;decide)
  have g4 := h 3 (by decide) 2 (by decide) (by unfold near78 left78;decide)
  exact twoTips77 (w:=P.a 2) (w':=P.a 3) (c:=P.c 1) (c':=P.c 2) d P.sz.1 (P.mem _) (P.mem _) (P.mem _)
    (P.ai.ne (by decide)) (P.ai.ne (by decide)) (P.ai.ne (by decide))
    (mem_image_of_mem P.c (by decide)) (mem_image_of_mem P.c (by decide))
    (P.ci.ne (by decide)) (by rw [card_image_of_injective _ P.ci];decide) g0 g4
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W A X Q B S : Finset (Fin n)} {x y z v w a b c d : Fin n}
variable {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α]
variable {P : Fork78 G H W}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem win02478 (g : Game78 P {0,2,4} 4) : False := by
  have r0 := play78 g (five 0 1 2 3 4) (four 0 1 2 3) {0,1,2,3} 0 2
    (by unfold Injective;decide) (by unfold Injective;decide) (by decide) (by decide) (by
    intro t
    fin_cases t
    · exact ⟨fun _ => ⟨P.ed 0 0 (.inl rfl),P.ed 0 1 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 1 0 (.inl rfl),P.ed 1 2 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 2 0 (.inl rfl),P.ed 2 3 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 3 1 (.inl rfl),P.ed 3 4 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩)
  have r1 := play78 g (five 0 1 3 2 4) (four 0 2 1 3) {0,1,2,3} 0 3
    (by unfold Injective;decide) (by unfold Injective;decide) (by decide) (by decide) (by
    intro t
    fin_cases t
    · exact ⟨fun _ => ⟨P.ed 0 0 (.inl rfl),P.ed 0 1 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 2 0 (.inl rfl),P.ed 2 3 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 1 0 (.inl rfl),P.ed 1 2 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 3 1 (.inl rfl),P.ed 3 4 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩)
  have r2 := play78 g (five 0 1 2 3 4) (four 0 1 2 3) {0,2,3} 0 2
    (by unfold Injective;decide) (by unfold Injective;decide) (by decide) (by decide) (by
    intro t
    fin_cases t
    · exact ⟨fun _ => ⟨P.ed 0 0 (.inl rfl),P.ed 0 1 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun o => False.elim ((by decide : 1 ∉ ({0,2,3} : Finset (Fin 4))) o),fun _ => r0.1⟩
    · exact ⟨fun _ => ⟨P.ed 2 0 (.inl rfl),P.ed 2 3 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 3 1 (.inl rfl),P.ed 3 4 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩)
  obtain ⟨_,_,h⟩ := r2.2.2 (by decide)
  have t := mark78 (e:=3) (r:=3) (h 3 (by decide) 2 (by decide) (by unfold near78 left78;decide)) (by decide) (by decide)
  have r3 := play78 g (five 0 2 1 3 4) (four 1 0 2 3) {0,3} 0 1
    (by unfold Injective;decide) (by unfold Injective;decide) (by decide) (by decide) (by
    intro t
    fin_cases t
    · exact ⟨fun o => False.elim ((by decide : 1 ∉ ({0,3} : Finset (Fin 4))) o),fun _ => r2.1⟩
    · exact ⟨fun _ => ⟨P.ed 0 0 (.inl rfl),P.ed 0 1 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun o => False.elim ((by decide : 2 ∉ ({0,3} : Finset (Fin 4))) o),fun _ => r1.1⟩
    · exact ⟨fun _ => ⟨t.2,P.ed 3 4 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩)
  have r4 := play78 g (five 0 2 1 3 4) (four 0 1 2 3) {3} 0 1
    (by unfold Injective;decide) (by unfold Injective;decide) (by decide) (by decide) (by
    intro t
    fin_cases t
    · exact ⟨fun o => False.elim ((by decide : 0 ∉ ({3} : Finset (Fin 4))) o),fun _ => r2.1⟩
    · exact ⟨fun o => False.elim ((by decide : 1 ∉ ({3} : Finset (Fin 4))) o),fun _ => r3.1⟩
    · exact ⟨fun o => False.elim ((by decide : 2 ∉ ({3} : Finset (Fin 4))) o),fun _ => r1.1⟩
    · exact ⟨fun _ => ⟨t.2,P.ed 3 4 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩)
  exact (by decide : ¬ 2 ≤ ({3} : Finset (Fin 4)).card) r4.2.1
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W A X Q B S : Finset (Fin n)} {x y z v w a b c d : Fin n}
variable {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α]
variable {P : Fork78 G H W}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem win12478 (g : Game78 P {1,2,4} 4) : False := by
  have r0 := play78 g (five 0 1 2 3 4) (four 0 1 2 3) {0,1,2,3} 1 2
    (by unfold Injective;decide) (by unfold Injective;decide) (by decide) (by decide) (by
    intro t
    fin_cases t
    · exact ⟨fun _ => ⟨P.ed 0 0 (.inl rfl),P.ed 0 1 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 1 0 (.inl rfl),P.ed 1 2 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 2 0 (.inl rfl),P.ed 2 3 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 3 1 (.inl rfl),P.ed 3 4 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩)
  have r1 := play78 g (five 0 1 3 2 4) (four 0 2 1 3) {0,1,2,3} 1 3
    (by unfold Injective;decide) (by unfold Injective;decide) (by decide) (by decide) (by
    intro t
    fin_cases t
    · exact ⟨fun _ => ⟨P.ed 0 0 (.inl rfl),P.ed 0 1 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 2 0 (.inl rfl),P.ed 2 3 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 1 0 (.inl rfl),P.ed 1 2 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 3 1 (.inl rfl),P.ed 3 4 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩)
  have r2 := play78 g (five 1 0 4 2 3) (four 0 3 1 2) {0,2,3} 0 3
    (by unfold Injective;decide) (by unfold Injective;decide) (by decide) (by decide) (by
    intro t
    fin_cases t
    · exact ⟨fun _ => ⟨P.ed 0 1 (.inr rfl),P.ed 0 0 (.inl rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 3 1 (.inl rfl),P.ed 3 4 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun o => False.elim ((by decide : 1 ∉ ({0,2,3} : Finset (Fin 4))) o),fun _ => r0.1⟩
    · exact ⟨fun _ => ⟨P.ed 2 0 (.inl rfl),P.ed 2 3 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩)
  have r3 := play78 g (five 1 0 4 3 2) (four 0 3 2 1) {0,1,3} 0 2
    (by unfold Injective;decide) (by unfold Injective;decide) (by decide) (by decide) (by
    intro t
    fin_cases t
    · exact ⟨fun _ => ⟨P.ed 0 1 (.inr rfl),P.ed 0 0 (.inl rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 3 1 (.inl rfl),P.ed 3 4 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun o => False.elim ((by decide : 2 ∉ ({0,1,3} : Finset (Fin 4))) o),fun _ => r1.1⟩
    · exact ⟨fun _ => ⟨P.ed 1 0 (.inl rfl),P.ed 1 2 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩)
  have r4 := play78 g (five 1 2 4 3 0) (four 0 3 1 2) {3} 0 2
    (by unfold Injective;decide) (by unfold Injective;decide) (by decide) (by decide) (by
    intro t
    fin_cases t
    · exact ⟨fun o => False.elim ((by decide : 0 ∉ ({3} : Finset (Fin 4))) o),fun _ => r0.1⟩
    · exact ⟨fun _ => ⟨P.ed 3 1 (.inl rfl),P.ed 3 4 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun o => False.elim ((by decide : 1 ∉ ({3} : Finset (Fin 4))) o),fun _ => r1.1⟩
    · exact ⟨fun o => False.elim ((by decide : 2 ∉ ({3} : Finset (Fin 4))) o),fun _ => flip77 r3.1⟩)
  exact (by decide : ¬ 2 ≤ ({3} : Finset (Fin 4)).card) r4.2.1
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W A X Q B S : Finset (Fin n)} {x y z v w a b c d : Fin n}
variable {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α]
variable {P : Fork78 G H W}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem win23478 (g : Game78 P {2,3,4} 2) : False := by
  have r0 := play78 g (five 0 1 2 3 4) (four 0 1 2 3) {0,1,2,3} 3 4
    (by unfold Injective;decide) (by unfold Injective;decide) (by decide) (by decide) (by
    intro t
    fin_cases t
    · exact ⟨fun _ => ⟨P.ed 0 0 (.inl rfl),P.ed 0 1 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 1 0 (.inl rfl),P.ed 1 2 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 2 0 (.inl rfl),P.ed 2 3 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 3 1 (.inl rfl),P.ed 3 4 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩)
  have r1 := play78 g (five 0 3 1 2 4) (four 2 0 1 3) {0,1,2} 1 4
    (by unfold Injective;decide) (by unfold Injective;decide) (by decide) (by decide) (by
    intro t
    fin_cases t
    · exact ⟨fun _ => ⟨P.ed 2 0 (.inl rfl),P.ed 2 3 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 0 0 (.inl rfl),P.ed 0 1 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 1 0 (.inl rfl),P.ed 1 2 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun o => False.elim ((by decide : 3 ∉ ({0,1,2} : Finset (Fin 4))) o),fun _ => r0.1⟩)
  have r2 := play78 g (five 0 1 2 3 4) (four 0 1 2 3) {0,1,2} 3 4
    (by unfold Injective;decide) (by unfold Injective;decide) (by decide) (by decide) (by
    intro t
    fin_cases t
    · exact ⟨fun _ => ⟨P.ed 0 0 (.inl rfl),P.ed 0 1 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 1 0 (.inl rfl),P.ed 1 2 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun _ => ⟨P.ed 2 0 (.inl rfl),P.ed 2 3 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun o => False.elim ((by decide : 3 ∉ ({0,1,2} : Finset (Fin 4))) o),fun _ => r1.1⟩)
  obtain ⟨k,hk,T,mi,eq⟩ := g.host
  obtain ⟨v,p,_⟩ := r1.2.2 (by decide)
  obtain ⟨u,q,_⟩ := r2.2.2 (by decide)
  have e := share78 p q (P.mem 4) (image_subset_image (subset_univ _)) (image_subset_image (subset_univ _)) g.live
  subst u
  have a := triple78 mi eq hk (P.sub.trans g.base) P.sz.1 p q (P.mem 1) (P.mem 3) (P.mem 4)
    (P.ai.ne (by decide)) (P.ai.ne (by decide)) (P.ai.ne (by decide))
    (by rw [card_image_of_injective _ P.ci];decide) (by rw [card_image_of_injective _ P.ci];decide)
  have r3 := play78 g (five 1 0 3 4 2) (four 0 2 3 1) {0,1} 3 4
    (by unfold Injective;decide) (by unfold Injective;decide) (by decide) (by decide) (by
    intro t
    fin_cases t
    · exact ⟨fun _ => ⟨P.ed 0 1 (.inr rfl),P.ed 0 0 (.inl rfl)⟩,fun o => False.elim (o (by decide))⟩
    · exact ⟨fun o => False.elim ((by decide : 2 ∉ ({0,1} : Finset (Fin 4))) o),fun _ => a.1⟩
    · exact ⟨fun o => False.elim ((by decide : 3 ∉ ({0,1} : Finset (Fin 4))) o),fun _ => r1.1⟩
    · exact ⟨fun _ => ⟨P.ed 1 0 (.inl rfl),P.ed 1 2 (.inr rfl)⟩,fun o => False.elim (o (by decide))⟩)
  obtain ⟨t,d,_⟩ := r3.2.2 (by decide)
  have ee := share78 p d (P.mem 4) (image_subset_image (subset_univ _)) (image_subset_image (subset_univ _)) g.live
  subst t
  have b := triple78 mi eq hk (P.sub.trans g.base) P.sz.1 p d (P.mem 1) (P.mem 3) (P.mem 4)
    (P.ai.ne (by decide)) (P.ai.ne (by decide)) (P.ai.ne (by decide))
    (by rw [card_image_of_injective _ P.ci];decide) (by rw [card_image_of_injective _ P.ci];decide)
  have small := b.2.2
  rw [card_image_of_injective _ P.ci] at small
  exact (by decide : ¬3 ≤ ({0,1} : Finset (Fin 4)).card) small
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

def twins (i : Fin 5) : Fin 5 := if i=2 then 3 else if i=3 then 2 else i
def mirror (i : Fin 4) : Fin 4 := if i=1 then 2 else if i=2 then 1 else i
omit [DecidableRel G.Adj] in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem swap78 {J : Finset (Fin 5)} (no : deny78 G H J) : deny78 G H (J.image twins) := by
  intro a ai ah x y z m bad
  have ti : Injective twins := by unfold twins Injective;decide
  have ri : Injective mirror := by unfold mirror Injective;decide
  rw [image_image] at m
  apply no (a ∘ twins) (ai.comp ti) (fun _ => ah _) x y z m
  obtain ⟨b,bi,bl,p⟩ := bad
  refine ⟨b ∘ mirror,bi.comp ri,?_,?_⟩
  · intro i
    refine linkIn78 (linkLow78 (bl (mirror i))) ?_
    intro l h
    exact linkOut78 (bl (mirror i)) (twins l) ((by unfold near78 left78 twins mirror;decide :
      ∀ i : Fin 4, ∀ j : Fin 5, near78 i j → near78 (mirror i) (twins j)) i l h)
  rwa [←image_image,←image_image,image_univ_of_surjective (Finite.surjective_of_injective ti),
    image_univ_of_surjective (Finite.surjective_of_injective ri)]

def sisters (J : Finset (Fin 5)) := J={0,2,3} ∨ J={1,2,3}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem playAll78 (mi : Reduced75 T G) (eq : H=high G k) (hk : 16 ≤ k)
    (ws : W ⊆ H) (place : ∀ i, ForkAt G H W x i)
    (gift : ∀ P : Fork78 G H W, x ∈ P.q →
      Joint70 G H P.q (fun _ : Fin 3 => x) (links78 G H P.a))
    {J : Finset (Fin 5)} (jc : J.card=3) (no : deny78 G H J) : sisters J := by
  have canon (A : Finset (Fin 5)) (bad : deny78 G H A)
      (c : A={0,1,2} ∨ A={0,1,4} ∨ A={0,2,4} ∨ A={1,2,4} ∨ A={2,3,4}) : False := by
    have start := startGame78 mi eq hk ws place gift bad
    rcases c with rfl|rfl|rfl|rfl|rfl
    · exact (start 2).elim fun _ => win01278
    · exact (start 4).elim fun _ => win01478
    · exact (start 4).elim fun _ => win02478
    · exact (start 4).elim fun _ => win12478
    exact (start 2).elim fun _ => win23478
  have h : ∀ A : Finset (Fin 5), A.card=3 →
      (A={0,2,3} ∨ A={1,2,3}) ∨
      (A={0,1,2} ∨ A={0,1,4} ∨ A={0,2,4} ∨ A={1,2,4} ∨ A={2,3,4}) ∨
      (A.image twins={0,1,2} ∨ A.image twins={0,1,4} ∨ A.image twins={0,2,4} ∨
       A.image twins={1,2,4} ∨ A.image twins={2,3,4}) := by unfold twins; decide
  exact (h J jc).resolve_right fun a => a.elim (canon _ no) (canon _ (swap78 no))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem join78 (mi : Reduced75 T G) (eq : H=high G k) (hk : 16 ≤ k)
    (ws : W ⊆ H) (place : ∀ i, ForkAt G H W x i)
    (gift : ∀ P : Fork78 G H W, x ∈ P.q →
      Joint70 G H P.q (fun _ : Fin 3 => x) (links78 G H P.a))
    (j : Fin 3 → Fin 5) (good : ¬sisters (univ.image j)) :
    ∃ P : Fork78 G H H, Joint70 G H P.q (P.a ∘ j) (links78 G H P.a) := by
  by_cases inj : Injective j
  · by_contra neg
    have jc : (univ.image j).card=3 := by rw [card_image_of_injective _ inj];decide
    apply good (playAll78 mi eq hk ws place gift jc ?_)
    intro a ai ah y z w M joint
    obtain ⟨b,bi,bl,f,g,fi,gi,off⟩ := joint
    have take (i : Fin 3) : ∃ t, trio y z w t=a (j i) := by
      have m : a (j i) ∈ ({y,z,w} : Finset _) := M ▸ mem_image_of_mem a (mem_image_of_mem j (mem_univ _))
      simp only [mem_insert,mem_singleton] at m
      rcases m with l|l|l
      · exact ⟨0,l.symm⟩
      · exact ⟨1,l.symm⟩
      exact ⟨2,l.symm⟩
    choose t te using take
    have ti : Injective t := fun _ _ h => inj (ai (by rw [←te,h,te]))
    let P : Fork78 G H H := ⟨a,b,ai,bi,ah,fun l => mem_compl.mp (linkLow78 (bl l)),fun l => linkOut78 (bl l)⟩
    refine neg ⟨P,b,bi,bl,f ∘ t,g ∘ t,fi.comp ti,gi.comp ti,?_⟩
    intro i
    have v := off (t i)
    rw [te] at v
    exact v
  have rep : ∃ i d, ∀ t, t ≠ d → j t=i := by
    unfold Injective at inj
    push Not at inj
    obtain ⟨r,s,e,ne⟩ := inj
    have l : ({r,s} : Finset (Fin 3)).card=2 := by simp [ne]
    have small : (univ \ {r,s} : Finset (Fin 3)).card=1 := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,l];decide
    obtain ⟨d,de⟩ := card_eq_one.mp small
    refine ⟨j s,d,?_⟩
    intro t nt
    by_cases m : t ∈ ({r,s} : Finset (Fin 3))
    · simp at m
      rcases m with rfl|rfl <;> trivial
    exact False.elim (nt (mem_singleton.mp (de ▸ mem_sdiff.mpr ⟨mem_univ t,m⟩ : t ∈ ({d} : Finset (Fin 3)))))
  obtain ⟨i,d,rep⟩ := rep
  obtain ⟨P,px⟩ := place i
  let R : Fork78 G H H := ⟨P.a,P.c,P.ai,P.ci,fun l => ws (P.ah l),P.cl,P.ed⟩
  refine ⟨R,borrow78 (r:=P.a ∘ j) mi eq hk P ws (gift P (px ▸ P.mem _)) d (j d) rfl ?_⟩
  intro l ne
  rw [comp_apply,rep l ne,px]
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H : Finset (Fin n)}
abbrev Idx78 := Fin 5 ⊕ Fin 4

def inc78 (L : Fin 4 → Fin 5) : Idx78 → Idx78 → Prop
  | .inl i, .inr j => i=L j ∨ i=j.succ
  | .inr j, .inl i => i=L j ∨ i=j.succ
  | _, _ => False

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem graft78 (ht : T.IsTree) (eq : H=high G k) (L : Fin 4 → Fin 5)
    (lt : ∀ i, (L i).val ≤ i.val)
    (p : Idx78 → Fin (k+1)) (pi : Injective p)
    (edges : ∀ i j, T.Adj (p i) (p j) ↔ inc78 L i j)
    (j : Fin 3 → Fin 5) (D : Fin 3 → Finset (Fin (k+1)))
    (arms : ∀ i, Arm T (p (.inl (j i))) (D i) 2)
    (apart : ∀ i l, i ≠ l → Disjoint (D i) (D l))
    (sep : ∀ i, Disjoint (univ.image p) (D i))
    (cover : ∀ i ∉ univ.image p, (∀ t, i ∉ D t) → ∃ v : Fin 5, ∀ u, T.Adj i u → u=p (.inl v))
    (a : Fin 5 → Fin n) (b : Fin 4 → Fin n) (ai : Injective a) (bi : Injective b)
    (hi : ∀ i, a i ∈ H) (lo : ∀ i, b i ∉ H)
    (ed : ∀ i l, l=L i ∨ l=i.succ → G.Adj (b i) (a l))
    (pack : Pack69 G H (univ.image a ∪ univ.image b) (a ∘ j)) : Nonempty (T.Copy G) := by
  obtain ⟨q,qr,par⟩ := OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut.parents ht (p (.inl 0))
  have step (i : Fin 5) : q (p (.inl i)) = p (.inl 0) ∨
      ∃ t : Fin 4, i=t.succ ∧ q (p (.inl i))=p (.inr t) := by
    induction i using WellFounded.induction (measure (fun a : Fin 5 => a.val)).wf with
    | h r ih =>
     cases r using Fin.cases with
     | zero => exact .inl qr
     | succ i =>
      have prev : q (p (.inl (L i))) ≠ p (.inr i) := by
        intro h
        have hl := lt i
        have d : (L i).val < i.succ.val := by rw [Fin.val_succ];omega
        rcases ih (L i) d with u|⟨r,v,u⟩
        · cases pi (u.symm.trans h)
        have e := Sum.inr.inj (pi (u.symm.trans h))
        subst r;rw [v,Fin.val_succ] at hl;omega
      have link := (par _ _ ((edges (.inl (L i)) (.inr i)).mpr (.inl rfl))).resolve_left prev
      exact .inr ⟨i,rfl,(par _ _ ((edges (.inl i.succ) (.inr i)).mpr (.inr rfl))).resolve_right
        (fun e => by have hh := Sum.inl.inj (pi (link.symm.trans e));have hhh := lt i;rw [hh,Fin.val_succ] at hhh;omega)⟩
  have mid (i : Fin 4) : q (p (.inr i))=p (.inl (L i)) := by
    refine (par _ _ ((edges (.inl (L i)) (.inr i)).mpr (.inl rfl))).resolve_left ?_
    intro h
    rcases step (L i) with r|⟨t,e,r⟩
    · cases pi (r.symm.trans h)
    have ee := Sum.inr.inj (pi (r.symm.trans h))
    have tt := lt i
    subst t;rw [e,Fin.val_succ] at tt;omega
  let U := univ.image p
  have up (t) (m : t ∈ U) : q t ∈ U := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    cases i with
    | inl i =>
      rcases step i with r|⟨u,_,r⟩ <;> rw [r] <;> exact mem_image_of_mem _ (mem_univ _)
    | inr i => rw [mid];exact mem_image_of_mem _ (mem_univ _)
  let g := Sum.elim a b
  have gi : Injective g := by
    rintro (i|i) (l|l) h
    · exact congrArg Sum.inl (ai h)
    · exact False.elim (lo l ((show a i=b l from h) ▸ hi i))
    · exact False.elim (lo i ((show a l=b i from h.symm) ▸ hi l))
    exact congrArg Sum.inr (bi h)
  let f := g ∘ invFun p
  have val (i) : f (p i)=g i := congrArg g (leftInverse_invFun pi i)
  let emb : PartEmb T G U := {
    toFun := f
    injOn := by
      intro t mt l ml e
      obtain ⟨i,_,rfl⟩ := mem_image.mp mt
      obtain ⟨r,_,rfl⟩ := mem_image.mp ml
      rw [val,val] at e
      exact congrArg p (gi e)
    mapAdj := by
      intro t mt l ml e
      obtain ⟨i,_,rfl⟩ := mem_image.mp mt
      obtain ⟨r,_,rfl⟩ := mem_image.mp ml
      rw [val,val]
      have t := (edges i r).mp e
      cases i <;> cases r
      · exact False.elim t
      · exact (ed _ _ t).symm
      · exact ed _ _ t
      exact False.elim t }
  have sub : U.image f ⊆ univ.image a ∪ univ.image b := by
    intro t m
    obtain ⟨u,h,rfl⟩ := mem_image.mp m
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [val]
    cases i with
    | inl i => exact mem_union_left _ (mem_image_of_mem a (mem_univ i))
    | inr i => exact mem_union_right _ (mem_image_of_mem b (mem_univ i))
  obtain ⟨c,d,ci,di,o⟩ := pack
  refine graft69 par (H:=H) (fun t m => (mem_filter.mp (eq ▸ m : t ∈ high G k)).2)
    (fun l => p (.inl (j l))) D univ (fun i _ => arms i) (fun i _ l _ => apart i l) up emb
    (fun i _ => mem_image_of_mem _ (mem_univ _)) (fun i _ => sep i) ?_ c d ci di ?_
  · intro i m no
    obtain ⟨l,e⟩ := cover i m (fun t => no t (mem_univ t))
    refine ⟨_,mem_image_of_mem p (mem_univ (.inl l)),?_,e⟩
    change f (p _) ∈ H
    rw [val];exact hi l
  intro i _
  change Offer57 G H (U.image f) (f (p (.inl (j i)))) _ _
  rw [val]
  obtain ⟨e,h,m,t,r⟩ := o i
  exact ⟨e,fun a => h (sub a),m,fun a => t (sub a),r⟩
end LKS.Round78

open SimpleGraph Finset LKS_H2 LKS.Minimal LKS.Spider Function LKS.Round77
namespace LKS.Round78
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H X : Finset (Fin n)} {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {U : Finset (Fin (k+1))} {p : Fin 9 → Fin (k+1)} {α : Type} [Fintype α]
open scoped Classical

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem choose78 (sz : Fintype.card α ≤ 3) (ka : k=2*8) (au : U.card=8)
    (mi : IsCounterexample T G) (ht : T.IsTree) (eq : H=high G k)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (many : U.card-3 ≤ (univ.filter fun i => T.degree i = 1).card) :
    ∃ W ⊆ H, ∃ x ∈ W, (∀ i, ForkAt G H W x i) ∧
    ∀ P : Fork78 G H W, x ∈ P.q →
      Joint70 G H P.q (fun _ : α => x) (links78 G H P.a) := by
  obtain ⟨hn,med,fail⟩ := mi
  rw [← eq] at med
  have e := card_add_card_compl U
  rw [Fintype.card_fin] at e
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at host
  have hi : ∀ i ∈ H, 16 ≤ G.degree i := by
    intro i h
    have := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
    omega
  have cap (X : Finset (Fin n)) (s : X ⊆ H) :
      6*X.card ≤ (∑ y ∈ Hᶜ, min 7 (degIn G X y)) + ∑ x ∈ X, degIn G (H \ X) x := by
    apply clip77 hi _ s
    intro Y ys
    have z := rectangle69 hn ht eq med part (by omega) (by omega) many fail s ys
    rwa [au,show Uᶜ.card=9 by omega] at z
  have c := cap H Subset.rfl
  simp [degIn] at c
  have base : 2*H.card ≤ bill G Hᶜ H ∅ := by
    have e' : (∑ y ∈ Hᶜ, min 7 (degIn G H y)) ≤ bill G Hᶜ H ∅ + 4*Hᶜ.card := by
      unfold bill
      rw [show 4*Hᶜ.card = ∑ _ ∈ Hᶜ,4 by simp [mul_comm],← sum_add_distrib]
      apply sum_le_sum
      intro y _
      unfold fee
      omega
    unfold degIn at e'
    omega
  obtain ⟨X,xs,pay,f,g⟩ := shave77 (card_pos.mp (by omega)) base
  have ok : tight G Hᶜ (H \ X) := ⟨f,g⟩
  obtain ⟨x,h,good⟩ := paid77 xs (by omega) pay (cap X xs.1)
  refine ⟨_,sdiff_subset,x,h,place78 ok h,fun P m => ?_⟩
  apply donor78 sz P sdiff_subset m (hi x (mem_sdiff.mp h).1)
  · rwa [show H \ (H \ X)=X by exact Finset.sdiff_sdiff_eq_self xs.1]
  exact lt_of_lt_of_le (by decide : 0 < 3) (rows77 ok h)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem forkEight78 (ka : k=2*8) (au : U.card=8) (hn : 0 < n) (med : n ≤ 2*H.card) (ht : T.IsTree) (eq : H=high G k)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    
    (many : U.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (p : Idx78 → Fin (k+1)) (pi : Injective p)
    (edges : ∀ i j, T.Adj (p i) (p j) ↔ inc78 left78 i j)
    (j : Fin 3 → Fin 5) (D : Fin 3 → Finset (Fin (k+1)))
    (arms : ∀ i, Arm T (p (.inl (j i))) (D i) 2)
    (apart : ∀ i l, i ≠ l → Disjoint (D i) (D l))
    (sep : ∀ i, Disjoint (univ.image p) (D i))
    (cover : ∀ i ∉ univ.image p, (∀ t, i ∉ D t) → ∃ v : Fin 5, ∀ u, T.Adj i u → u=p (.inl v))
    (good : ¬sisters (univ.image j)) : Nonempty (T.Copy G) := by
  by_contra bad
  obtain ⟨N,F,dec,_,_,mi⟩ := local75 (T:=T) (G:=G) ⟨hn,eq ▸ med,bad⟩
  let K := high F k
  obtain ⟨W,ws,x,_,place,gift⟩ := choose78 (α:=Fin 3) (by simp) ka au mi.1 ht (H:=K) rfl part many
  obtain ⟨P,b,bi,bl,pack⟩ := join78 mi (H:=K) rfl (by omega) ws place gift j good
  exact mi.1.2.2 (graft78 ht (G:=F) (H:=K) rfl left78 (by unfold left78;decide) p pi edges j
      D arms apart sep cover P.a b P.ai bi P.ah (fun i => mem_compl.mp (linkLow78 (bl i)))
      (fun i => linkOut78 (bl i)) pack)
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W : Finset (Fin n)} {x y : Fin n} {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α]

variable {A : Finset (Fin n)} (P : Fork78 G H A)
omit [DecidableRel G.Adj] in
theorem colors78 (ha : A ⊆ H) :
    (P.q ∪ P.b) ∩ H = P.q ∧ (P.q ∪ P.b) ∩ Hᶜ = P.b := by
  constructor
  · apply Subset.antisymm _ (subset_inter subset_union_left (P.sub.trans ha))
    intro u t
    obtain ⟨v,w⟩ := mem_inter.mp t
    rcases mem_union.mp v with q|g
    · exact q
    obtain ⟨l,_,rfl⟩ := mem_image.mp g
    exact False.elim (P.cl l w)
  have low : P.b ⊆ Hᶜ := by
    intro y t
    obtain ⟨l,_,rfl⟩ := mem_image.mp t
    exact mem_compl.mpr (P.cl l)
  apply Subset.antisymm _ (subset_inter subset_union_right low)
  intro u t
  obtain ⟨v,w⟩ := mem_inter.mp t
  exact (mem_union.mp v).resolve_left fun f => mem_compl.mp w (ha (P.sub f))
omit [Fintype α] in
theorem contain78 (ha : A ⊆ H)
    {D : Finset α} {r : α → Fin n} {C Z : Finset (Fin n)}
    (s : Shortage69 G H (P.q ∪ P.b) r D C Z) :
    Closed75 G H (D.image r) (P.q ∪ Z) (P.b ∪ C) := by
  intro x m
  obtain ⟨t,tm,rfl⟩ := mem_image.mp m
  obtain ⟨a,b⟩ := shortageRow69 s tm
  rw [(colors78 P ha).1] at a b
  refine ⟨a,?_⟩
  intro y ym
  obtain ⟨g,o⟩ := mem_sdiff.mp ym
  have h := (zone69.mp g).2
  refine mem_filter.mpr ⟨h,b y (mem_sdiff.mpr ⟨g,?_⟩)⟩
  rw [union_assoc]
  exact fun p => mem_compl.mp h (ha (P.sub ((mem_union.mp p).resolve_right o)))

set_option maxHeartbeats 2000000 in
theorem lock78 (P : Fork78 G H W) (ws : W ⊆ H) (mi : Reduced75 T G)
    (eq : H=high G k) (hk : 16 ≤ k) (j : α → Fin 5) (inj : Injective j)
    (mc : Fintype.card α = 3) (d : α) (md : P.a (j d)=x)
    (donor : Joint70 G H P.q (fun _ : α => x) (links78 G H P.a))
    (bad : ¬ Joint70 G H P.q (P.a ∘ j) (links78 G H P.a)) :
    ∃ V S U : Finset (Fin n), V.card+(2*H.card-n) ≤ 19 ∧ S.card ≤ 6 ∧
      U.card+S.card ≤ 10 ∧ U.card ≤ 5 ∧ P.q ⊆ S ∧ S ⊆ H ∧
      ∀ t, t ≠ d → G.neighborFinset (P.a (j t)) ⊆ V ∧
        zone62 G H (P.a (j t)) ⊆ S ∧
        zone62 G Hᶜ (P.a (j t)) \ U ⊆ trap70 G H S := by
  obtain ⟨b,bi,bl,f,g,fi,gi,off⟩ := donor
  let B : Fork78 G H W := ⟨P.a,b,P.ai,bi,P.ah,
    fun l => (get78 P (bl l)).1,fun l => (get78 P (bl l)).2⟩
  obtain ⟨R,ra,alive,up⟩ := wake78 B ws mi eq hk univ
  change R.a=P.a at ra
  have no : ¬ Pack69 G H (R.q ∪ R.b) (R.a ∘ j) := by
    intro pack
    apply bad
    rw [show P.q=R.q by simp [Fork78.q,ra],←ra]
    exact ⟨R.c,R.ci,link78 R,pack⟩
  obtain ⟨D,C,Z,s⟩ := (shortage69 _).mp no
  have l := s.2.2.1
  have dx : d ∉ D := by
    intro dm
    have p : Pack69 G H (R.q ∪ R.b) (fun _ : α => x) :=
      ⟨f,g,fi,gi,fun t => up _ _ _ (off t)⟩
    apply (shortage69 _).mpr _ p
    refine ⟨univ,C,Z,s.1,s.2.1,by have := card_le_univ D; rw [card_univ];omega,?_⟩
    intro _ _ u v o
    apply s.2.2.2 d dm
    rwa [comp_apply,ra,md]
  obtain ⟨i,im⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨u,v,o⟩ := alive (j i) (mem_univ _)
  have ge : 2 ≤ D.card := by
    rcases s.2.2.2 i im u v o with a|a
    · have := card_pos.mpr (show C.Nonempty from ⟨_,a⟩);omega
    have := card_pos.mpr (show Z.Nonempty from ⟨_,a⟩);omega
  have de : D = univ.erase d := by
    apply eq_of_subset_of_card_le (subset_erase.mpr ⟨subset_univ _,dx⟩)
    rw [card_erase_of_mem (mem_univ _),card_univ];omega
  have dc : D.card=2 := by rw [de,card_erase_of_mem (mem_univ _),card_univ,mc]
  let X := D.image (R.a ∘ j)
  have xs : X ⊆ R.q ∪ Z := by
    intro a m
    obtain ⟨t,_,rfl⟩ := mem_image.mp m
    exact mem_union_left _ (R.mem _)
  have xc : X.card=2 := (card_image_of_injective D (R.ai.comp inj)).trans dc
  have q := R.sz.1
  have e := R.sz.2
  have sz := card_union_le R.q Z
  have su := card_union_le R.b C
  have sh := union_subset (R.sub.trans ws) s.2.1
  have box := contain78 R ws s
  obtain ⟨V,h,t⟩ := unionCost75 mi eq hk xs sh (by omega) (card_pos.mp (by omega)) box
  refine ⟨V,R.q ∪ Z,R.b ∪ C,by omega,by omega,by omega,by omega,?_,sh,?_⟩
  · rw [show P.q=R.q by simp [Fork78.q,ra]]
    exact subset_union_left
  intro i nd
  have m : P.a (j i) ∈ X := by
    rw [← ra]
    exact mem_image.mpr ⟨i,by rw [de];simp [nd],rfl⟩
  exact ⟨t _ m,box _ m⟩
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W : Finset (Fin n)} {x y : Fin n} {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α]

set_option maxHeartbeats 2500000 in
theorem pivot78 (P : Fork78 G H W) (ws : W ⊆ H) (mi : Reduced75 T G)
    (eq : H=high G k) (hk : 16 ≤ k) (j : α → Fin 5) (inj : Injective j)
    (mc : Fintype.card α = 3) (d : α) (md : P.a (j d)=x)
    (gift : ∀ R : Fork78 G H W, x ∈ R.q → Joint70 G H R.q (fun _ : α => x) (links78 G H R.a))
    (t u : α) (nt : t ≠ d) (nu : u ≠ d)
    (sz : 7 ≤ (P.q ∪ univ.filter fun v => ∃ R : Fork78 G H W,
      R.a (j d)=x ∧ R.a (j t)=P.a (j t) ∧ R.a (j u)=v).card) :
    ∃ R : Fork78 G H W, R.a (j d)=x ∧ R.a (j t)=P.a (j t) ∧
      Joint70 G H R.q (R.a ∘ j) (links78 G H R.a) := by
  by_contra! no
  obtain ⟨_,S,U,_,sc,cost,_,qs,_,h⟩ :=
    lock78 P ws mi eq hk j inj mc d md (gift P (md ▸ P.mem _)) (no P md rfl)
  have sub : (P.q ∪ univ.filter fun v => ∃ R : Fork78 G H W,
      R.a (j d)=x ∧ R.a (j t)=P.a (j t) ∧ R.a (j u)=v) ⊆ S := by
    intro v vm
    rcases mem_union.mp vm with a|a
    · exact qs a
    obtain ⟨R,dx,ty,rfl⟩ := (mem_filter.mp a).2
    obtain ⟨V,_,_,small,_,_,_,_,_,g⟩ := lock78 R ws mi eq hk j inj mc d dx
      (gift R (dx ▸ R.mem _)) (no R dx ty)
    have hi (a) : 16 ≤ (G.neighborFinset (R.a a)).card := by
      rw [card_neighborFinset_eq_degree]
      exact hk.trans (mem_filter.mp (eq ▸ ws (R.ah a) : R.a a ∈ high G k)).2
    apply cage77 (qs (P.mem (j t))) (ws (R.ah (j u))) (h t nt).2.1 (h t nt).2.2 cost
    rw [← ty]
    have b := card_le_card (union_subset (g t nt).1 (g u nu).1)
    have := card_union_add_card_inter (G.neighborFinset (R.a (j t))) (G.neighborFinset (R.a (j u)))
    have a := hi (j t)
    have l := hi (j u)
    omega
  have := card_le_card sub
  exact (lt_of_le_of_lt this (by omega : S.card < 7)).not_ge sz

set_option maxHeartbeats 3000000 in
theorem leaf78 (P : Fork78 G H W) (ws : W ⊆ H) (mi : Reduced75 T G)
    (eq : H=high G k) (hk : 16 ≤ k) (j : α → Fin 5) (inj : Injective j)
    (mc : Fintype.card α = 3) (d : α) (md : P.a (j d)=x)
    (gift : ∀ R : Fork78 G H W, x ∈ R.q → Joint70 G H R.q (fun _ : α => x) (links78 G H R.a))
    (t u : α) (nt : t ≠ d) (nu : u ≠ d) (ut : u ≠ t) (b : Fin 4) (last : ∀ i, near78 i (j u) → i=b)
    (large : 7 ≤ degIn G W (P.c b)) :
    ∃ R : Fork78 G H W, R.a (j d)=x ∧ R.a (j t)=P.a (j t) ∧
      Joint70 G H R.q (R.a ∘ j) (links78 G H R.a) := by
  apply pivot78 P ws mi eq hk j inj mc d md gift t u nt nu
  apply large.trans
  apply card_le_card
  intro v vm
  by_cases m : v ∈ P.q
  · exact mem_union_left _ m
  apply mem_union_right
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  let a := fun i : Fin 5 => if i=j u then v else P.a i
  have ai : Injective a := by
    intro i l e
    have miss (b) : v ≠ P.a b := fun h => m (h.symm ▸ P.mem b)
    unfold a at e
    split at e <;> split at e <;> first | exact P.ai e | grind
  have ah (i) : a i ∈ W := by
    unfold a
    split
    · exact (mem_inter.mp vm).2
    exact P.ah _
  have ed (i l) (h : near78 i l) : G.Adj (P.c i) (a l) := by
    unfold a
    split
    · next e =>
        have k : i=b := last i (e ▸ h)
        rw [k]
        exact (G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1
    exact P.ed _ _ h
  refine ⟨⟨a,P.c,ai,P.ci,ah,P.cl,ed⟩,?_,?_,?_⟩
  · change a (j d)=x
    rw [show a (j d)=P.a (j d) from if_neg (fun h => nu (inj h.symm)),md]
  · exact if_neg (fun h => ut (inj h.symm))
  exact if_pos rfl
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

variable {p q r s w a b c d t : Fin n} {J : Finset (Fin 5)}

structure Stop78 (T : SimpleGraph (Fin (k+1))) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H W : Finset (Fin n)) (x : Fin n) (J : Finset (Fin 5)) : Prop where
 mi : Reduced75 T G
 eq : H=high G k
 hk : 16 ≤ k
 ws : W ⊆ H
 give : ∀ P : Fork78 G H W, x ∈ P.q →
      Joint70 G H P.q (fun _ : Fin 3 => x) (links78 G H P.a)
 no : deny78 G H J

def cord78 (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) (a p q : Fin n) :=
  a ∉ H ∧ G.Adj a p ∧ G.Adj a q

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem cordRow78 (m : a ∈ row G Hᶜ W p) (l : a ∈ row G Hᶜ W q) : cord78 G H a p q :=
  ⟨mem_compl.mp (mem_filter.mp (incident77 m).2.1).1,(incident77 m).1,(incident77 l).1⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem ready78 (a : Fin 5 → Fin n) (b : Fin 4 → Fin n) (K : Finset (Fin 4))
    (bi : Set.InjOn b ↑K)
    (ok : ∀ i, (i ∈ K → b i ∈ links78 G H a i) ∧
      (i ∉ K → rich G H (a (left78 i)) (a i.succ))) :
    ∃ e : Fin 4 → Fin n, Injective e ∧ ∀ i, e i ∈ links78 G H a i := by
  let L := links78 G H a
  apply (all_card_le_biUnion_card_iff_existsInjective' L).mp
  intro D
  by_cases t : D ⊆ K
  · rw [← card_image_of_injOn (f:=b) (s:=D) (bi.mono (fun _ m => t m))]
    exact card_le_card (image_subset_iff.mpr fun i m => mem_biUnion.mpr ⟨i,m,(ok i).1 (t m)⟩)
  obtain ⟨i,m,o⟩ := not_subset.mp t
  have big := (ok i).2 o
  have sub : zone62 G Hᶜ (a (left78 i)) ∩ zone62 G Hᶜ (a i.succ) ⊆ D.biUnion L := by
    intro u um
    obtain ⟨l,r⟩ := mem_inter.mp um
    refine mem_biUnion.mpr ⟨i,m,linkIn78 (zone69.mp l).2 ?_⟩
    rintro j (rfl|rfl)
    · exact (zone69.mp l).1.symm
    exact (zone69.mp r).1.symm
  exact (by simpa using card_le_univ D : D.card ≤ 4).trans
    ((by decide : 4 ≤ 7).trans (big.trans (card_le_card sub)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem strike78 (h : Stop78 T G H W x J) (a : Fin 5 → Fin n) (b : Fin 4 → Fin n)
    (K : Finset (Fin 4)) (ai : Injective a) (ah : ∀ i, a i ∈ W)
    (bi : Set.InjOn b ↑K)
    (ok : ∀ i, (i ∈ K → b i ∈ links78 G H a i) ∧
      (i ∉ K → rich G H (a (left78 i)) (a i.succ)))
    (marked : J.image a={x,y,z}) (ne : y ≠ z) :
    rich G H y z ∧ 2 ≤ K.card ∧ (K.card ≤ 3 → ∃ v, ∃ (B : Finset (Fin n)), B.card ≤ 3 ∧ Tie G H (univ.image a) B y z v) := by
  obtain ⟨e,ei,em⟩ := ready78 a b K bi ok
  let P : Fork78 G H W := ⟨a,e,ai,ei,ah,fun i => mem_compl.mp (linkLow78 (em i)),fun i => linkOut78 (em i)⟩
  have sub : ({x,y,z} : Finset _) ⊆ univ.image a := marked ▸ image_subset_image (subset_univ J)
  have xm : x ∈ univ.image a := sub (by simp)
  have ym : y ∈ univ.image a := sub (by simp)
  have zm : z ∈ univ.image a := sub (by simp)
  obtain ⟨l,li,lm,f,g,fi,gi,ofr⟩ := h.give P xm
  let L : Fork78 G H W := ⟨a,l,ai,li,ah,fun i => mem_compl.mp (linkLow78 (lm i)),fun i => linkOut78 (lm i)⟩
  obtain ⟨R,ra,act,up⟩ := wake78 L h.ws h.mi h.eq h.hk univ
  change R.a=a at ra
  let B := K.image R.c
  have bc : B.card=K.card := card_image_of_injective _ R.ci
  have bl : B ⊆ Hᶜ := image_subset_iff.mpr fun i _ => mem_compl.mpr (R.cl i)
  have sb : univ.image a ∪ B ⊆ R.q ∪ R.b :=
    union_subset_union (by simp [Fork78.q,ra]) (image_subset_image (subset_univ K))
  have live : alive G H (univ.image a) B := by
    rintro _ m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    obtain ⟨u,v,o⟩ := act i (mem_univ _)
    rw [ra] at o
    exact ⟨u,v,shrink77 o sb⟩
  have sendx : send G H (univ.image a) B x :=
    ⟨f,g,fi,gi,fun i => shrink77 (up _ _ _ (ofr i)) sb⟩
  have bad : ¬Pack69 G H (univ.image a ∪ B) (trio x y z) := by
    intro p
    apply h.no a ai (fun i => h.ws (ah i)) x y z marked
    refine fill78 a R.c R.ci ?_ p
    intro i
    by_cases m : i ∈ K
    · exact .inl ⟨mem_image_of_mem _ m,ra ▸ link78 R i⟩
    exact .inr ((ok i).2 m)
  obtain ⟨t,cost,tie⟩ := force77 h.mi h.eq h.hk (P.sub.trans h.ws) P.sz.1 bl
    (by rw [bc];simpa using card_le_univ K) ym zm ne live sendx bad xm
  refine ⟨t,by omega,fun sm => ?_⟩
  obtain ⟨v,d⟩ := tie (by omega)
  exact ⟨v,B,by omega,d⟩

end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

variable {p q r s w a b c d t : Fin n} {J : Finset (Fin 5)}

def vec78 (x y z v w : Fin n) (i : Fin 5) := if i.val=0 then x else if i.val=1 then y else if i.val=2 then z else if i.val=3 then v else w
def use78 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n))
    (K : Finset (Fin 4)) (i : Fin 4) (a x y : Fin n) :=
    (i ∈ K → cord78 G H a x y) ∧ (i ∉ K → rich G H x y)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem fire78 (fail : Stop78 T G H W p J) (K : Finset (Fin 4))
    (mx : x ∈ W) (my : y ∈ W) (mz : z ∈ W) (mv : v ∈ W) (mw : w ∈ W)
    (h : x ≠ y ∧ x ≠ z ∧ x ≠ v ∧ x ≠ w ∧ y ≠ z ∧ y ≠ v ∧ y ≠ w ∧ z ≠ v ∧ z ≠ w ∧ v ≠ w)
    (t : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (e0 : use78 G H K 0 a x y) (e1 : use78 G H K 1 b x z)
    (e2 : use78 G H K 2 c x v) (e3 : use78 G H K 3 d y w)
    (marked : J.image (vec78 x y z v w)={p,q,r}) (ne : q ≠ r) :
    rich G H q r ∧ 2 ≤ K.card ∧ (K.card ≤ 3 → ∃ u, ∃ B : Finset (Fin n),
      B.card ≤ 3 ∧ Tie G H {x,y,z,v,w} B q r u) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  obtain ⟨t1,t2,t3,t4,t5,t6⟩ := t
  let ar := vec78 x y z v w
  let e : Fin 4 → Fin n := fun i => if i.val=0 then a else if i.val=1 then b else if i.val=2 then c else d
  have qi : Function.Injective ar := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [ar,vec78,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,
        Ne.symm h5,Ne.symm h6,Ne.symm h7,Ne.symm h8,Ne.symm h9,Ne.symm h10]
  have ei : Function.Injective e := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [e,t1,t2,t3,t4,t5,t6,Ne.symm t1,Ne.symm t2,Ne.symm t3,Ne.symm t4,Ne.symm t5,Ne.symm t6]
  have ah : ∀ i, ar i ∈ W := by intro i;fin_cases i <;> simp [ar,vec78,mx,my,mz,mv,mw]

  have un : univ.image ar = {x,y,z,v,w} := by
    rw [show (univ : Finset (Fin 5))={0,1,2,3,4} by decide]
    simp only [image_insert,image_singleton]
    rfl
  rw [←un]
  apply strike78 fail ar e K qi ah ei.injOn _ marked ne
  intro i
  have u : use78 G H K i (e i) (ar (left78 i)) (ar i.succ) := by
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    exact e3
  refine ⟨fun m => linkIn78 (mem_compl.mpr (u.1 m).1) ?_,u.2⟩
  rintro j (rfl|rfl)
  · exact (u.1 m).2.1
  exact (u.1 m).2.2

end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

variable {p q r s w a b c d t : Fin n} {J : Finset (Fin 5)}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem cross78 (h : Stop78 T G H W x J)
    (desc : (J={0,2,3} ∧ x=p) ∨ (J={1,2,3} ∧ x=q))
    (mp : p ∈ W) (mq : q ∈ W) (pq : p ≠ q)
    (pa : a ∈ row G Hᶜ W p) (qa : a ∈ row G Hᶜ W q)
    (pb : b ∈ row G Hᶜ W p) (pc : c ∈ row G Hᶜ W p) (qd : d ∈ row G Hᶜ W q)
    (dist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (mz : z ∈ W) (ms : s ∈ W) (zb : b ∈ row G Hᶜ W z) (sc : c ∈ row G Hᶜ W s)
    (ne : p ≠ z ∧ p ≠ s ∧ q ≠ z ∧ q ≠ s ∧ z ≠ s) : rich G H z s := by
  obtain ⟨w,mw,wd,out⟩ := fresh78 qd (upper77 p q z s)
  simp only [mem_insert,mem_singleton,not_or] at out
  have l := fire78 (q:=z) (r:=s) (a:=a) (b:=b) (c:=c) (d:=d) h {0,1,2,3}
    mp mq mz ms mw (by grind) dist
    ⟨fun _ => cordRow78 pa qa,fun m => False.elim (m (by decide))⟩
    ⟨fun _ => cordRow78 pb zb,fun m => False.elim (m (by decide))⟩
    ⟨fun _ => cordRow78 pc sc,fun m => False.elim (m (by decide))⟩
    ⟨fun _ => cordRow78 qd wd,fun m => False.elim (m (by decide))⟩
    (by rcases desc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [vec78]) ne.2.2.2.2
  exact l.1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem inside78 {Q B : Finset (Fin n)} (tie : Tie G H Q B z s v)
    (bc : B.card ≤ 3) (m : r ∈ H) (rr : rich G H z r) : r ∈ insert v Q := by
  by_contra out
  have sub : zone62 G Hᶜ z ∩ zone62 G Hᶜ r ⊆ B := by
    intro i im
    obtain ⟨a1,b1⟩ := mem_inter.mp im
    apply (tie.each z (.inl rfl)).2.1
    refine mem_sdiff.mpr ⟨a1,fun g => out ?_⟩
    exact (mem_filter.mp g).2 (zone69.mpr ⟨(zone69.mp b1).1.symm,m⟩)
  exact (by decide : ¬7 ≤ 3) (rr.trans ((card_le_card sub).trans bc))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem crowd78 (h : Stop78 T G H W x J)
    {Q R B D : Finset (Fin n)} (f : Tie G H Q B z s v) (g : Tie G H R D w r u)
    (bc : B.card ≤ 3) (qh : Q ⊆ H) (qc : Q.card=5)
    (zm : z ∈ Q) (sm : s ∈ Q) (wm : w ∈ R) (rm : r ∈ R)
    (ne : z ≠ s ∧ z ≠ w ∧ z ≠ r ∧ s ≠ w ∧ s ≠ r ∧ w ≠ r)
    (eq : insert v Q=insert u R) : False := by
  let S := insert v Q
  have sh : S ⊆ H := insert_subset f.vh qh
  have sc : S.card=6 := by unfold S;rw [card_insert_of_notMem f.vo,qc]
  have l : z ∈ shut70 G H S := mem_filter.mpr ⟨mem_insert_of_mem zm,(f.each z (.inl rfl)).1⟩
  have t : ({z,s,w,r} : Finset _) ⊆ shut70 G H S := by
    refine insert_subset l (insert_subset (mem_filter.mpr ⟨mem_insert_of_mem sm,(f.each s (.inr rfl)).1⟩) ?_)
    unfold S
    rw [eq]
    exact insert_subset (mem_filter.mpr ⟨mem_insert_of_mem wm,(g.each w (.inl rfl)).1⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_insert_of_mem rm,(g.each r (.inr rfl)).1⟩))
  have card := card_le_card t
  obtain ⟨i,j,k1,l1,m,o⟩ := ne
  simp [i,j,k1,l1,m,o] at card
  have hk := h.hk
  have big := minHigh75 h.mi h.eq
  have bound := bound75 h.mi h.eq sh (by omega) ⟨_,l⟩
  obtain ⟨_,ls,_,da⟩ := f.each z (.inl rfl)
  have e := (mem_filter.mp (h.eq ▸ qh zm : z ∈ high G k)).2
  have sp := Nine.splitDegree G H z
  have cl := card_le_card ls
  change (zone62 G Hᶜ z \ trap70 G H S).card ≤ B.card at cl
  have m1 := card_sdiff_add_card_inter (zone62 G Hᶜ z) (trap70 G H S)
  have i1 := card_le_card (inter_subset_right : zone62 G Hᶜ z ∩ trap70 G H S ⊆ trap70 G H S)
  change degIn G H z + (zone62 G Hᶜ z).card = _ at sp
  omega

end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

variable {p q r s w a b c d t : Fin n} {J : Finset (Fin 5)}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem threeChoices78 (h : Stop78 T G H W x J)
    (desc : (J={0,2,3} ∧ x=p) ∨ (J={1,2,3} ∧ x=q))
    (mp : p ∈ W) (mq : q ∈ W) (pq : p ≠ q)
    (pa : a ∈ row G Hᶜ W p) (qa : a ∈ row G Hᶜ W q)
    (pb : b ∈ row G Hᶜ W p) (pc : c ∈ row G Hᶜ W p) (qd : d ∈ row G Hᶜ W q)
    (dist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (mz : z ∈ W) (ms : s ∈ W) (mw : w ∈ W)
    (zb : b ∈ row G Hᶜ W z) (sc : c ∈ row G Hᶜ W s) (wb : b ∈ row G Hᶜ W w)
    (ne : p ≠ z ∧ p ≠ s ∧ p ≠ w ∧ q ≠ z ∧ q ≠ s ∧ q ≠ w ∧ z ≠ s ∧ z ≠ w ∧ s ≠ w)
    (zs : rich G H z s) (ws : rich G H w s)
    (wc : c ∈ row G Hᶜ W w) (qc : c ∈ row G Hᶜ W q)
    (zw : rich G H z w) : False := by
  rcases desc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·
    have k := fire78 (q:=q) (r:=s) (a:=b) (b:=a) (c:=c) (d:=d) h {0,1,2}
      mp mz mq ms mw (by grind) (by grind)
      (⟨fun _ => cordRow78 pb zb,fun m => False.elim (m (by decide))⟩)
      (⟨fun _ => cordRow78 pa qa,fun m => False.elim (m (by decide))⟩)
      (⟨fun _ => cordRow78 pc sc,fun m => False.elim (m (by decide))⟩)
      (⟨fun m => False.elim ((by decide : 3 ∉ ({0,1,2} : Finset (Fin 4))) m),fun _ => zw⟩)
      (by simp [vec78]) (by grind)
    have end1 := fire78 (q:=s) (r:=q) (a:=a) (b:=c) (c:=b) (d:=d) h {1}
      ms mz mp mq mw (by grind) (by grind)
      (⟨fun m => False.elim ((by decide : 0 ∉ ({1} : Finset (Fin 4))) m),fun _ => flip77 zs⟩)
      (⟨fun _ => cordRow78 sc pc,fun m => False.elim (m (by decide))⟩)
      (⟨fun m => False.elim ((by decide : 2 ∉ ({1} : Finset (Fin 4))) m),fun _ => flip77 k.1⟩)
      (⟨fun m => False.elim ((by decide : 3 ∉ ({1} : Finset (Fin 4))) m),fun _ => zw⟩)
      (by simp [vec78,Finset.insert_comm]) (by grind)
    exact (by decide : ¬2 ≤ ({1} : Finset (Fin 4)).card) end1.2.1
  have k := fire78 (q:=z) (r:=p) (a:=a) (b:=c) (c:=b) (d:=d) h {1,2}
    mw mz mq mp ms (by grind) (by grind)
    (⟨fun m => False.elim ((by decide : 0 ∉ ({1,2} : Finset (Fin 4))) m),fun _ => flip77 zw⟩)
    (⟨fun _ => cordRow78 wc qc,fun m => False.elim (m (by decide))⟩)
    (⟨fun _ => cordRow78 wb pb,fun m => False.elim (m (by decide))⟩)
    (⟨fun m => False.elim ((by decide : 3 ∉ ({1,2} : Finset (Fin 4))) m),fun _ => zs⟩)
    (by simp [vec78,Finset.insert_comm]) (by grind)
  have end2 := fire78 (q:=z) (r:=s) (a:=a) (b:=c) (c:=b) (d:=d) h {1}
    mw mz mq ms mp (by grind) (by grind)
    (⟨fun m => False.elim ((by decide : 0 ∉ ({1} : Finset (Fin 4))) m),fun _ => flip77 zw⟩)
    (⟨fun _ => cordRow78 wc qc,fun m => False.elim (m (by decide))⟩)
    (⟨fun m => False.elim ((by decide : 2 ∉ ({1} : Finset (Fin 4))) m),fun _ => ws⟩)
    (⟨fun m => False.elim ((by decide : 3 ∉ ({1} : Finset (Fin 4))) m),fun _ => k.1⟩)
    (by simp [vec78,Finset.insert_comm]) (by grind)
  exact (by decide : ¬2 ≤ ({1} : Finset (Fin 4)).card) end2.2.1

end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

variable {p q r s w a b c d t : Fin n} {J : Finset (Fin 5)}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem fourChoices78 (h : Stop78 T G H W x J)
    (desc : (J={0,2,3} ∧ x=p) ∨ (J={1,2,3} ∧ x=q))
    (mp : p ∈ W) (mq : q ∈ W) (pq : p ≠ q)
    (pa : a ∈ row G Hᶜ W p) (qa : a ∈ row G Hᶜ W q)
    (pb : b ∈ row G Hᶜ W p) (pc : c ∈ row G Hᶜ W p) (qd : d ∈ row G Hᶜ W q)
    (dist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (mz : z ∈ W) (ms : s ∈ W) (mw : w ∈ W)
    (zb : b ∈ row G Hᶜ W z) (sc : c ∈ row G Hᶜ W s) (wb : b ∈ row G Hᶜ W w)
    (ne : p ≠ z ∧ p ≠ s ∧ p ≠ w ∧ q ≠ z ∧ q ≠ s ∧ q ≠ w ∧ z ≠ s ∧ z ≠ w ∧ s ≠ w)
    (zs : rich G H z s) (ws : rich G H w s)
    (mr : r ∈ W) (rc : c ∈ row G Hᶜ W r)
    (out : r ≠ p ∧ r ≠ q ∧ r ≠ z ∧ r ≠ s ∧ r ≠ w)
    (zr : rich G H z r) : False := by
  rcases desc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·
    have end1 := fire78 (q:=s) (r:=w) (a:=a) (b:=c) (c:=b) (d:=d) h {1}
      ms mz mp mw mr (by grind) (by grind)
      (⟨fun m => False.elim ((by decide : 0 ∉ ({1} : Finset (Fin 4))) m),fun _ => flip77 zs⟩)
      (⟨fun _ => cordRow78 sc pc,fun m => False.elim (m (by decide))⟩)
      (⟨fun m => False.elim ((by decide : 2 ∉ ({1} : Finset (Fin 4))) m),fun _ => flip77 ws⟩)
      (⟨fun m => False.elim ((by decide : 3 ∉ ({1} : Finset (Fin 4))) m),fun _ => zr⟩)
      (by simp [vec78,Finset.insert_comm]) (by grind)
    exact (by decide : ¬2 ≤ ({1} : Finset (Fin 4)).card) end1.2.1
  have k := fire78 (q:=s) (r:=z) (a:=b) (b:=a) (c:=c) (d:=d) h {0,1,2}
    mp mz mq ms mr (by grind) (by grind)
    (⟨fun _ => cordRow78 pb zb,fun m => False.elim (m (by decide))⟩)
    (⟨fun _ => cordRow78 pa qa,fun m => False.elim (m (by decide))⟩)
    (⟨fun _ => cordRow78 pc sc,fun m => False.elim (m (by decide))⟩)
    (⟨fun m => False.elim ((by decide : 3 ∉ ({0,1,2} : Finset (Fin 4))) m),fun _ => zr⟩)
    (by simp [vec78,Finset.insert_comm];ext i;simp only [mem_insert,mem_singleton];tauto) (by grind)
  have l := fire78 (q:=r) (r:=w) (a:=b) (b:=a) (c:=c) (d:=d) h {0,1,2}
    mp mw mq mr ms (by grind) (by grind)
    (⟨fun _ => cordRow78 pb wb,fun m => False.elim (m (by decide))⟩)
    (⟨fun _ => cordRow78 pa qa,fun m => False.elim (m (by decide))⟩)
    (⟨fun _ => cordRow78 pc rc,fun m => False.elim (m (by decide))⟩)
    (⟨fun m => False.elim ((by decide : 3 ∉ ({0,1,2} : Finset (Fin 4))) m),fun _ => ws⟩)
    (by simp [vec78,Finset.insert_comm];ext i;simp only [mem_insert,mem_singleton];tauto) (by grind)
  obtain ⟨v,B,bc,f⟩ := k.2.2 (by decide)
  obtain ⟨u,D,dc,g⟩ := l.2.2 (by decide)
  have t := inside78 f bc (h.ws mw) (flip77 ws)
  have i := inside78 g dc (h.ws mz) (flip77 zr)
  have ev : w=v := (mem_insert.mp t).resolve_right (by simp;grind)
  have eu : z=u := (mem_insert.mp i).resolve_right (by simp;grind)
  apply crowd78 h f g bc
  · exact insert_subset (h.ws mp) (insert_subset (h.ws mz) (insert_subset (h.ws mq)
      (insert_subset (h.ws ms) (singleton_subset_iff.mpr (h.ws mr)))))
  · rw [card_insert_of_notMem (by simp;grind),card_insert_of_notMem (by simp;grind),
      card_insert_of_notMem (by simp;grind),card_insert_of_notMem (by simp;grind),card_singleton]
  · simp
  · simp
  · simp
  · simp
  · grind
  · rw [←ev,←eu]
    ext j
    simp only [mem_insert,mem_singleton]
    grind only

end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

variable {p q r s w a b c d t : Fin n} {J : Finset (Fin 5)}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem sibling78 (h : Stop78 T G H W x J)
    (desc : (J={0,2,3} ∧ x=p) ∨ (J={1,2,3} ∧ x=q))
    (ok : tight G Hᶜ W) (mp : p ∈ W) (mq : q ∈ W) (pq : p ≠ q)
    (pa : a ∈ row G Hᶜ W p) (qa : a ∈ row G Hᶜ W q)
    (size : 4 ≤ (row G Hᶜ W q ∪ row G Hᶜ W p).card) : False := by
  obtain ⟨d,qd,da,last⟩ := pick77 (rows77 ok mq) (rows77 ok mp) size pa
  obtain ⟨b,pb,ba,bd⟩ := take78 (rows77 ok mp) a d
  obtain ⟨c,pc,co⟩ := not_subset.mp (last b)
  obtain ⟨z,mz,zb,zo⟩ := fresh78 pb ((three78 p q q).trans (by decide))
  obtain ⟨s,ms,sc,so⟩ := fresh78 pc ((three78 p q z).trans (by decide))
  obtain ⟨w,mw,wb,wo⟩ := fresh78 pb (upper77 p q z s)
  simp only [mem_insert,mem_singleton,not_or] at co zo so wo
  have dist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by grind
  have zs := cross78 h desc mp mq pq pa qa pb pc qd dist mz ms zb sc (by grind)
  have ws := cross78 h desc mp mq pq pa qa pb pc qd dist mw ms wb sc (by grind)
  by_cases sub : col G W c ⊆ {p,q,z,s,w}
  · have full : col G W c = {p,q,z,s,w} := by
      apply eq_of_subset_of_card_le sub
      exact (card_insert_le p _).trans (Nat.succ_le_succ (upper77 q z s w) |>.trans (incident77 pc).2.2)
    have wc := back77 (incident77 pc).2.1 (show w ∈ col G W c by simp [full])
    have qc := back77 (incident77 pc).2.1 (show q ∈ col G W c by simp [full])
    have zw := cross78 h desc mp mq pq pa qa pb pc qd dist mz mw zb wc (by grind)
    exact threeChoices78 h desc mp mq pq pa qa pb pc qd dist mz ms mw zb sc wb
      (by grind) zs ws wc qc zw
  obtain ⟨r,m,o⟩ := not_subset.mp sub
  have mr := (mem_inter.mp m).2
  have rc := back77 (incident77 pc).2.1 m
  simp only [mem_insert,mem_singleton,not_or] at o
  have zr := cross78 h desc mp mq pq pa qa pb pc qd dist mz mr zb rc (by grind)
  exact fourChoices78 h desc mp mq pq pa qa pb pc qd dist mz ms mw zb sc wb
    (by grind) zs ws mr rc o zr

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem dissolve78 (h : Stop78 T G H W x J) (ok : tight G Hᶜ W) (mx : x ∈ W)
    (js : sisters J) : False := by
  obtain ⟨a,xa,y,m,o,u⟩ := pair77 ok mx
  have my := (mem_inter.mp m).2
  have ya := back77 (incident77 xa).2.1 m
  rcases js with j|j
  · rw [union_comm] at u
    exact sibling78 h (.inl ⟨j,rfl⟩) ok mx my o.symm xa ya u
  exact sibling78 h (.inr ⟨j,rfl⟩) ok my mx o ya xa u

end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W S Q B D M : Finset (Fin n)} {x y z u v : Fin n}
variable {T : SimpleGraph (Fin (k+1))}

variable {p q r s w a b c d t : Fin n} {J : Finset (Fin 5)}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem allJoin78 (mi : Reduced75 T G) (eq : H=high G k) (hk : 16 ≤ k)
    (ws : W ⊆ H) (place : ∀ i, ForkAt G H W x i)
    (gift : ∀ P : Fork78 G H W, x ∈ P.q →
      Joint70 G H P.q (fun _ : Fin 3 => x) (links78 G H P.a))
    (j : Fin 3 → Fin 5) (ok : tight G Hᶜ W) (mx : x ∈ W) :
    ∃ P : Fork78 G H H, Joint70 G H P.q (P.a ∘ j) (links78 G H P.a) := by
  by_cases inj : Injective j
  · by_contra neg
    have jc : (univ.image j).card=3 := by rw [card_image_of_injective _ inj];decide
    have f : deny78 G H (univ.image j) → False := fun no =>
      dissolve78 ⟨mi,eq,hk,ws,gift,no⟩ ok mx (playAll78 mi eq hk ws place gift jc no)
    apply f
    intro a ai ah y z w M joint
    obtain ⟨b,bi,bl,f,g,fi,gi,off⟩ := joint
    have take (i : Fin 3) : ∃ t, trio y z w t=a (j i) := by
      have m : a (j i) ∈ ({y,z,w} : Finset _) := M ▸ mem_image_of_mem a (mem_image_of_mem j (mem_univ _))
      simp only [mem_insert,mem_singleton] at m
      rcases m with l|l|l
      · exact ⟨0,l.symm⟩
      · exact ⟨1,l.symm⟩
      exact ⟨2,l.symm⟩
    choose t te using take
    have ti : Injective t := fun _ _ h => inj (ai (by rw [←te,h,te]))
    let P : Fork78 G H H := ⟨a,b,ai,bi,ah,fun l => mem_compl.mp (linkLow78 (bl l)),fun l => linkOut78 (bl l)⟩
    refine neg ⟨P,b,bi,bl,f ∘ t,g ∘ t,fi.comp ti,gi.comp ti,?_⟩
    intro i
    have v := off (t i)
    rw [te] at v
    exact v
  have rep : ∃ i d, ∀ t, t ≠ d → j t=i := by
    unfold Injective at inj
    push Not at inj
    obtain ⟨r,s,e,ne⟩ := inj
    have l : ({r,s} : Finset (Fin 3)).card=2 := by simp [ne]
    have small : (univ \ {r,s} : Finset (Fin 3)).card=1 := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,l];decide
    obtain ⟨d,de⟩ := card_eq_one.mp small
    refine ⟨j s,d,?_⟩
    intro t nt
    by_cases m : t ∈ ({r,s} : Finset (Fin 3))
    · simp at m
      rcases m with rfl|rfl <;> trivial
    exact False.elim (nt (mem_singleton.mp (de ▸ mem_sdiff.mpr ⟨mem_univ t,m⟩ : t ∈ ({d} : Finset (Fin 3)))))
  obtain ⟨i,d,rep⟩ := rep
  obtain ⟨P,px⟩ := place i
  let R : Fork78 G H H := ⟨P.a,P.c,P.ai,P.ci,fun l => ws (P.ah l),P.cl,P.ed⟩
  refine ⟨R,borrow78 (r:=P.a ∘ j) mi eq hk P ws (gift P (px ▸ P.mem _)) d (j d) rfl ?_⟩
  intro l ne
  rw [comp_apply,rep l ne,px]

variable {U : Finset (Fin (k+1))} {α : Type} [Fintype α] [DecidableRel T.Adj]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem tightChoice78 (sz : Fintype.card α ≤ 3) (ka : k=2*8) (au : U.card=8)
    (mi : IsCounterexample T G) (ht : T.IsTree) (eq : H=high G k)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (many : U.card-3 ≤ (univ.filter fun i => T.degree i = 1).card) :
    ∃ W ⊆ H, tight G Hᶜ W ∧ ∃ x ∈ W, (∀ i, ForkAt G H W x i) ∧
    ∀ P : Fork78 G H W, x ∈ P.q →
      Joint70 G H P.q (fun _ : α => x) (links78 G H P.a) := by
  obtain ⟨hn,med,fail⟩ := mi
  rw [← eq] at med
  have e := card_add_card_compl U
  rw [Fintype.card_fin] at e
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at host
  have hi : ∀ i ∈ H, 16 ≤ G.degree i := by
    intro i h
    have := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
    omega
  have cap (X : Finset (Fin n)) (s : X ⊆ H) :
      6*X.card ≤ (∑ y ∈ Hᶜ, min 7 (degIn G X y)) + ∑ x ∈ X, degIn G (H \ X) x := by
    apply clip77 hi _ s
    intro Y ys
    have z := rectangle69 hn ht eq med part (by omega) (by omega) many fail s ys
    rwa [au,show Uᶜ.card=9 by omega] at z
  have c := cap H Subset.rfl
  simp [degIn] at c
  have base : 2*H.card ≤ bill G Hᶜ H ∅ := by
    have e' : (∑ y ∈ Hᶜ, min 7 (degIn G H y)) ≤ bill G Hᶜ H ∅ + 4*Hᶜ.card := by
      unfold bill
      rw [show 4*Hᶜ.card = ∑ _ ∈ Hᶜ,4 by simp [mul_comm],← sum_add_distrib]
      apply sum_le_sum
      intro y _
      unfold fee
      omega
    unfold degIn at e'
    omega
  obtain ⟨X,xs,pay,f,g⟩ := shave77 (card_pos.mp (by omega)) base
  have ok : tight G Hᶜ (H \ X) := ⟨f,g⟩
  obtain ⟨x,h,good⟩ := paid77 xs (by omega) pay (cap X xs.1)
  refine ⟨_,sdiff_subset,ok,x,h,place78 ok h,fun P m => ?_⟩
  apply donor78 sz P sdiff_subset m (hi x (mem_sdiff.mp h).1)
  · rwa [show H \ (H \ X)=X by exact Finset.sdiff_sdiff_eq_self xs.1]
  exact lt_of_lt_of_le (by decide : 0 < 3) (rows77 ok h)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem fullFork78 (ka : k=2*8) (au : U.card=8) (hn : 0 < n) (med : n ≤ 2*H.card) (ht : T.IsTree) (eq : H=high G k)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    
    (many : U.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (p : Idx78 → Fin (k+1)) (pi : Injective p)
    (edges : ∀ i j, T.Adj (p i) (p j) ↔ inc78 left78 i j)
    (j : Fin 3 → Fin 5) (D : Fin 3 → Finset (Fin (k+1)))
    (arms : ∀ i, Arm T (p (.inl (j i))) (D i) 2)
    (apart : ∀ i l, i ≠ l → Disjoint (D i) (D l))
    (sep : ∀ i, Disjoint (univ.image p) (D i))
    (cover : ∀ i ∉ univ.image p, (∀ t, i ∉ D t) → ∃ v : Fin 5, ∀ u, T.Adj i u → u=p (.inl v))
     : Nonempty (T.Copy G) := by
  by_contra bad
  obtain ⟨N,F,dec,_,_,mi⟩ := local75 (T:=T) (G:=G) ⟨hn,eq ▸ med,bad⟩
  let K := high F k
  obtain ⟨W,ws,ok,x,mx,place,gift⟩ := tightChoice78 (α:=Fin 3) (by simp) ka au mi.1 ht (H:=K) rfl part many
  obtain ⟨P,b,bi,bl,pack⟩ := allJoin78 mi (H:=K) rfl (by omega) ws place gift j ok mx
  exact mi.1.2.2 (graft78 ht (G:=F) (H:=K) rfl left78 (by unfold left78;decide) p pi edges j
      D arms apart sep cover P.a b P.ai bi P.ah (fun i => mem_compl.mp (linkLow78 (bl i)))
      (fun i => linkOut78 (bl i)) pack)

end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W A X Q B S F : Finset (Fin n)} {x y z v w a b c d : Fin n}
variable {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α]

set_option maxHeartbeats 3000000 in
theorem six78 (c : ℕ) (hc : c ≤ 2)
    (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+c))
    (sub : F ⊆ G.neighborFinset x ∩ Hᶜ) (large : 6 ≤ F.card)
    (pos : ∀ y ∈ F, 1 ≤ degIn G W y)
    (cap : ∀ y ∈ F, degIn G W y+c ≤ 6)
    (outside : ∃ y ∈ G.neighborFinset x ∩ Hᶜ, y ∉ F ∧ 1 ≤ degIn G W y) :
    c=1 ∧ F.card=6 ∧ ∀ y ∈ F, degIn G W y=5 := by
  let val := fun y => min (420*(n+1)/degIn G W y) (105*(n+1))
  obtain ⟨y,m,o,h⟩ := outside
  have u : degIn G W y ≤ n := by
    simpa [degIn] using card_le_univ (G.neighborFinset y ∩ W)
  have p0 : 1 ≤ val y := le_min ((Nat.le_div_iff_mul_le h).mpr (by omega)) (by omega)
  have le : ∑ i ∈ insert y F, val i ≤ price G Hᶜ W x :=
    sum_le_sum_of_subset (insert_subset m sub)
  rw [sum_insert o] at le
  have bound (A : Finset (Fin n)) (sa : A ⊆ F) (p : ℕ) (pc : p ≤ 105)
      (ok : ∀ i ∈ A, degIn G W i*p ≤ 420) : A.card*(p*(n+1)) ≤ ∑ i ∈ A, val i := by
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i mi
    refine le_min ((Nat.le_div_iff_mul_le (pos i (sa mi))).mpr ?_) (Nat.mul_le_mul_right _ pc)
    rw [mul_comm,← mul_assoc]
    exact Nat.mul_le_mul_right _ (ok i mi)
  have e : c=1 := by
    rcases (by omega : c=0 ∨ c=1 ∨ c=2) with rfl|k|rfl
    · have l := bound F Subset.rfl 70 (by decide) (fun i mi => by have := cap i mi;omega)
      have := (Nat.mul_le_mul_right _ large).trans l
      omega
    · exact k
    have l := bound F Subset.rfl 105 (by decide) (fun i mi => by have := cap i mi;omega)
    have := (Nat.mul_le_mul_right _ large).trans l
    omega
  subst c
  have b (A) (sa : A ⊆ F) := bound A sa 84 (by decide) (fun i mi => by have := cap i (sa mi);omega)
  have f : F.card=6 := by
    by_contra no
    have := (Nat.mul_le_mul_right _ (show 7 ≤ F.card by omega)).trans (b F Subset.rfl)
    omega
  refine ⟨rfl,f,?_⟩
  intro i mi
  have l := cap i mi
  by_contra bad
  have a : 105*(n+1) ≤ val i := by
    refine le_min ((Nat.le_div_iff_mul_le (pos i mi)).mpr ?_) le_rfl
    rw [mul_comm,←mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have z := b (F.erase i) (erase_subset _ _)
  rw [card_erase_of_mem mi,f] at z
  have t := add_sum_erase F val mi
  omega

set_option maxHeartbeats 3000000 in
theorem starCost78 (r c : ℕ) (hr : r ≤ 4) (hc : c ≤ 2)
    (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+c))
    (sub : F ⊆ G.neighborFinset x ∩ Hᶜ) (large : 10 ≤ F.card+r)
    (pos : ∀ y ∈ F, 1 ≤ degIn G W y)
    (cap : ∀ y ∈ F, degIn G W y+c+(if r=0 then 0 else 1) ≤ 7)
    (rich : 0 < degIn G (heavy G Hᶜ W) x)
    (outside : r=4 → ∃ y ∈ G.neighborFinset x ∩ Hᶜ, y ∉ F ∧ 1 ≤ degIn G W y) :
    r=4 ∧ c=1 ∧ F.card=6 ∧ ∀ y ∈ F, degIn G W y=5 := by
  by_cases e : r=4
  · exact ⟨e,six78 c hc cheap sub (by omega) pos (fun y m => by have := cap y m;simp only [e, if_neg (by decide : (4 : ℕ) ≠ 0)] at this;omega) (outside e)⟩
  exact False.elim (noBlock78 r c hr hc cheap sub large pos (by simpa [e] using cap) rich)
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W A X Q B S F : Finset (Fin n)} {x y z v w a b c d : Fin n}
variable {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α]

structure Hub78 (G : SimpleGraph (Fin n)) (H W : Finset (Fin n)) where
 a : Fin 5 → Fin n
 c : Fin 4 → Fin n
 ai : Injective a
 ci : Injective c
 ah : ∀ i, a i ∈ W
 cl : ∀ i, c i ∉ H
 ed : ∀ i, G.Adj (c i) (a 0) ∧ G.Adj (c i) (a i.succ)

variable (P : Hub78 G H W)
def Hub78.q := univ.image P.a
omit [DecidableRel G.Adj] in
theorem Hub78.sub : P.q ⊆ W := image_subset_iff.mpr fun i _ => P.ah i
omit [DecidableRel G.Adj] in
theorem Hub78.sz : P.q.card=5 := by rw [Hub78.q,card_image_of_injective _ P.ai];simp
def rays78 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (a : Fin 5 → Fin n) := by
 classical
 exact fun i : Fin 4 => Hᶜ.filter fun u => G.Adj u (a 0) ∧ G.Adj u (a i.succ)

theorem ray78 (i) : P.c i ∈ rays78 G H P.a i :=
 mem_filter.mpr ⟨mem_compl.mpr (P.cl i),P.ed i⟩

set_option maxHeartbeats 3000000 in
theorem hubMiss78 (m : y ∈ Hᶜ) (J : Finset (Fin 4))
    (out : y ∉ J.biUnion (rays78 G H P.a)) :
    degIn G P.q y + (if J.card=0 then 0 else 1) ≤ 5 := by
  have sub : G.neighborFinset y ∩ P.q ⊆ P.q := inter_subset_right
  have le := (card_le_card sub).trans P.sz.le
  unfold degIn
  split
  · omega
  next he =>
    by_contra! bad
    have same := eq_of_subset_of_card_le sub (by rw [P.sz];omega)
    obtain ⟨i,t⟩ := card_pos.mp (by omega : 0 < J.card)
    have ad (j) : G.Adj y (P.a j) := (G.mem_neighborFinset _ _).mp
      (mem_inter.mp (same.symm ▸ (show P.a j ∈ P.q from mem_image_of_mem P.a (mem_univ _)) :
      P.a j ∈ G.neighborFinset y ∩ P.q)).1
    exact out (mem_biUnion.mpr ⟨i,t,mem_filter.mpr ⟨m,ad _,ad _⟩⟩)

set_option maxHeartbeats 5000000 in
theorem hubFail78 (ws : W ⊆ H) (mx : x ∈ P.q) (hi : 16 ≤ G.degree x)
    (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+degIn G (H \ W) x))
    (rich : 0 < degIn G (heavy G Hᶜ W) x)
    (bad0 : ¬Joint70 G H P.q (fun _ : Fin 3 => x) (rays78 G H P.a)) :
    ∃ F ⊆ Hᶜ, F.card=6 ∧ (∀ y ∈ F, ¬G.Adj y (P.a 0) ∧ ∀ i : Fin 4, G.Adj y (P.a i.succ)) ∧
      (univ.biUnion (rays78 G H P.a)).card ≤ 5 := by
  let M := rays78 G H P.a
  have mh : ∀ i, M i ⊆ Hᶜ := fun i => filter_subset _ _
  have hall (J : Finset (Fin 4)) : J.card ≤ (J.biUnion M).card := by
    rw [← card_image_of_injective J P.ci]
    exact card_le_card (image_subset_iff.mpr fun i hi' => mem_biUnion.mpr
      ⟨i,hi',ray78 P i⟩)
  by_contra goal
  apply bad0
  refine (single70 M mh).mpr ⟨hall,?_⟩
  intro J Z
  let B := J.biUnion M ∪ ((univ \ Z).biUnion fun v => first70 G H P.q x v)
  by_contra! bad
  change Z.card+B.card < J.card+3 at bad
  let E := Z ∪ (B ∩ H)
  let D := B ∩ Hᶜ
  have paid : J.card ≤ D.card := by
    apply (hall J).trans
    apply card_le_card
    intro u hu
    obtain ⟨i,_,t⟩ := mem_biUnion.mp hu
    exact mem_inter.mpr ⟨mem_union_left _ hu,mh i t⟩
  have bound : E.card+D.card ≤ J.card+2 := by
    have := card_union_le Z (B ∩ H)
    have e : (B ∩ H).card+D.card = B.card := by
      unfold D
      rw [← sdiff_eq_inter_compl,add_comm,card_sdiff_add_card_inter]
    unfold E
    omega
  have ec : E.card ≤ 2 := by omega
  have out (u v : Fin n) (t : Offer57 G H P.q x u v) (m : v ∉ Z) : u ∈ B :=
    mem_union_right _ (mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,m⟩,mem_filter.mpr ⟨mem_univ _,t⟩⟩)
  have box : zone62 G H x ⊆ P.q ∪ E := by
    intro u hu
    obtain ⟨ad,h⟩ := zone69.mp hu
    by_cases o : u ∈ P.q
    · exact mem_union_left _ o
    refine mem_union_right _ (mem_union.mpr (or_iff_not_imp_left.mpr fun no => ?_))
    exact mem_inter.mpr ⟨out u u ⟨ad,o,h,o,.inl rfl⟩ no,h⟩
  have q := (grp69 _ (mem_union_left E mx) box).trans (card_union_le _ _)
  rw [P.sz] at q
  let A := G.neighborFinset x ∩ (H \ W)
  have ax : A ⊆ E \ W := by
    intro u h
    obtain ⟨t,d⟩ := mem_inter.mp h
    obtain ⟨hh,o⟩ := mem_sdiff.mp d
    exact mem_sdiff.mpr ⟨(mem_union.mp (box (mem_inter.mpr ⟨t,hh⟩))).resolve_left
      (fun l => o (P.sub l)),o⟩
  have ext := (card_le_card ax).trans (card_le_card sdiff_subset)
  let F := (G.neighborFinset x ∩ Hᶜ) \ D
  have fsub : F ⊆ G.neighborFinset x ∩ Hᶜ := sdiff_subset
  have fc : 10 ≤ F.card+J.card := by
    have h : F.card+D.card ≥ degIn G Hᶜ x := by
      unfold F degIn
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    have := LKS.Nine.splitDegree G H x
    omega
  have xc : x ∈ W := P.sub mx
  have pos (u) (hu : u ∈ F) : 1 ≤ degIn G W u :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp (fsub hu)).1).symm,xc⟩⟩
  have per (u) (hu : u ∈ F) : degIn G W u ≤ degIn G P.q u+(E ∩ W).card ∧
      u ∉ J.biUnion M := by
    obtain ⟨l,m⟩ := mem_inter.mp (fsub hu)
    have ub : u ∉ B := fun h => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨h,m⟩)
    have inc : G.neighborFinset u ∩ W ⊆ (G.neighborFinset u ∩ P.q) ∪ (E ∩ W) := by
      intro v h
      obtain ⟨vu,vw⟩ := mem_inter.mp h
      by_cases vq : v ∈ P.q
      · exact mem_union_left _ (mem_inter.mpr ⟨vu,vq⟩)
      refine mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ ?_,vw⟩)
      by_contra vz
      exact ub (out u v ⟨(G.mem_neighborFinset _ _).mp l,
        fun z => mem_compl.mp m (ws (P.sub z)),ws vw,vq,.inr
        ⟨mem_compl.mp m,(G.mem_neighborFinset _ _).mp vu⟩⟩ vz)
    exact ⟨(card_le_card inc).trans (card_union_le _ _),fun t => ub (mem_union_left _ t)⟩
  have ew := card_sdiff_add_card_inter E W
  have aw := card_le_card ax
  have cap (u) (hu : u ∈ F) : degIn G W u+A.card+(if J.card=0 then 0 else 1) ≤ 7 := by
    obtain ⟨l,t⟩ := per u hu
    have := hubMiss78 P (mem_inter.mp (fsub hu)).2 J t
    omega
  have full (h : J.card=4) : J=univ := eq_univ_of_card J (by rw [h];decide)
  have outside (h : J.card=4) : ∃ u ∈ G.neighborFinset x ∩ Hᶜ, u ∉ F ∧ 1 ≤ degIn G W u := by
    obtain ⟨i,_,e⟩ := mem_image.mp mx
    obtain ⟨j,ad⟩ : ∃ j, G.Adj (P.c j) x := by
      rw [←e]
      cases i using Fin.cases with
      | zero => exact ⟨0,(P.ed 0).1⟩
      | succ j => exact ⟨j,(P.ed j).2⟩
    have oc : P.c j ∉ F := fun t => (per _ t).2 (mem_biUnion.mpr
      ⟨j,by rw [full h];exact mem_univ _,ray78 P j⟩)
    exact ⟨P.c j,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ad.symm,mem_compl.mpr (P.cl _)⟩,
      oc,card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ad,xc⟩⟩⟩
  obtain ⟨jc,ac,fcard,rigid⟩ := starCost78 J.card A.card (by simpa using card_le_univ J)
    (by omega) cheap fsub fc pos cap rich outside
  have all := full jc
  apply goal
  refine ⟨F,fsub.trans inter_subset_right,fcard,?_,?_⟩
  · intro u hu
    obtain ⟨l,no⟩ := per u hu
    have deg := rigid u hu
    have high4 : 4 ≤ (G.neighborFinset u ∩ P.q).card := by unfold degIn at l deg;omega
    have m := (mem_inter.mp (fsub hu)).2
    have n0 : ¬G.Adj u (P.a 0) := by
      intro ad
      have ss : G.neighborFinset u ∩ P.q ⊆ {P.a 0} := by
        intro v vm
        obtain ⟨va,vq⟩ := mem_inter.mp vm
        obtain ⟨i,_,rfl⟩ := mem_image.mp vq
        cases i using Fin.cases with
        | zero => simp
        | succ j => exact False.elim (no (mem_biUnion.mpr ⟨j,by simp [all],
            mem_filter.mpr ⟨m,ad,(G.mem_neighborFinset _ _).mp va⟩⟩))
      have := card_le_card ss
      rw [card_singleton] at this
      omega
    have ss : G.neighborFinset u ∩ P.q ⊆ P.q.erase (P.a 0) := fun v vm =>
      mem_erase.mpr ⟨fun e => n0 (e ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1),(mem_inter.mp vm).2⟩
    have l0 : P.a 0 ∈ P.q := mem_image_of_mem _ (mem_univ _)
    have same := eq_of_subset_of_card_le ss (by rw [card_erase_of_mem l0,P.sz];exact high4)
    refine ⟨n0,fun i => (G.mem_neighborFinset _ _).mp ?_⟩
    apply inter_subset_left (s₂ := P.q)
    rw [same]
    exact mem_erase.mpr ⟨P.ai.ne (Fin.succ_ne_zero _),mem_image_of_mem _ (mem_univ _)⟩
  have sub : univ.biUnion (rays78 G H P.a) ⊆ D := by
    intro u m
    obtain ⟨i,t,l⟩ := mem_biUnion.mp m
    exact mem_inter.mpr ⟨mem_union_left _ (mem_biUnion.mpr ⟨i,all.symm ▸ t,l⟩),mh i l⟩
  exact (card_le_card sub).trans (by omega)
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W F : Finset (Fin n)} {x y z : Fin n}

set_option maxHeartbeats 3500000 in
theorem turn78 (P : Hub78 G H W) (low : F ⊆ Hᶜ) (fc : F.card=6)
    (ad : ∀ y ∈ F, ¬G.Adj y (P.a 0) ∧ ∀ i : Fin 4, G.Adj y (P.a i.succ))
    (x : Fin n) :
    ∃ R : Hub78 G H W, R.q=P.q ∧ x ≠ R.a 0 ∧
      6 ≤ (univ.biUnion (rays78 G H R.a)).card := by
  obtain ⟨j,d⟩ : ∃ j : Fin 4, x ≠ P.a j.succ := by
    by_cases h : x=P.a (0 : Fin 4).succ
    · exact ⟨1,h ▸ P.ai.ne (by decide)⟩
    exact ⟨0,h⟩
  let σ := Equiv.swap (0 : Fin 5) j.succ
  let a := P.a ∘ σ
  have e : x ≠ a 0 := by simpa [a,σ] using d
  let M := rays78 G H a
  have old : P.c j ∈ M j := by
    apply mem_filter.mpr
    exact ⟨mem_compl.mpr (P.cl j),by simpa [a,σ] using (P.ed j).2,by simpa [a,σ] using (P.ed j).1⟩
  have many (i : Fin 4) (ne : i ≠ j) : F ⊆ M i := by
    intro u m
    have dif : i.succ ≠ j.succ := fun h => ne (Fin.succ_injective _ h)
    apply mem_filter.mpr
    refine ⟨low m,?_,?_⟩
    · simpa [a,σ] using (ad u m).2 j
    simpa only [a,comp_apply,σ,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) dif] using (ad u m).2 i
  have large (D : Finset (Fin 4)) (l : ¬D ⊆ {j}) : 6 ≤ (D.biUnion M).card := by
    obtain ⟨i,t,o⟩ := not_subset.mp l
    rw [←fc]
    exact card_le_card fun _ m => mem_biUnion.mpr ⟨i,t,many i (by simpa using o) m⟩
  have hall (D : Finset (Fin 4)) : D.card ≤ (D.biUnion M).card := by
    by_cases sub : D ⊆ {j}
    · have b := card_le_card sub
      rw [card_singleton] at b
      by_cases z : D.card=0
      · omega
      obtain ⟨i,im⟩ := card_pos.mp (by omega : 0 < D.card)
      have ji := mem_singleton.mp (sub im)
      subst i
      exact b.trans (card_pos.mpr ⟨_,mem_biUnion.mpr ⟨j,im,old⟩⟩)
    exact (show D.card ≤ 4 by simpa using card_le_univ D).trans ((by decide : 4 ≤ 6).trans (large D sub))
  obtain ⟨c,ci,m⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).mp hall
  let R : Hub78 G H W := ⟨a,c,P.ai.comp σ.injective,ci,fun i => P.ah (σ i),
    fun i => mem_compl.mp (mem_filter.mp (m i)).1,fun i => (mem_filter.mp (m i)).2⟩
  refine ⟨R,?_,e,large univ ?_⟩
  · change univ.image (P.a ∘ σ)=univ.image P.a
    rw [←image_image,image_univ_of_surjective σ.surjective]
  intro sub
  have := card_le_card sub
  rw [card_univ,Fintype.card_fin,card_singleton] at this
  omega

set_option maxHeartbeats 3000000 in
theorem starDonor78 (P : Hub78 G H W) (ws : W ⊆ H) (mx : x ∈ P.q) (away : x ≠ P.a 0)
    (hi : 16 ≤ G.degree x) (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+degIn G (H \ W) x))
    (rich : 0 < degIn G (heavy G Hᶜ W) x) :
    ∃ R : Hub78 G H W, R.q=P.q ∧ x ≠ R.a 0 ∧
      Joint70 G H R.q (fun _ : Fin 3 => x) (rays78 G H R.a) := by
  by_cases old : Joint70 G H P.q (fun _ : Fin 3 => x) (rays78 G H P.a)
  · exact ⟨P,rfl,away,old⟩
  obtain ⟨F,l,c,t,_⟩ := hubFail78 P ws mx hi cheap rich old
  obtain ⟨R,e,d,b⟩ := turn78 P l c t x
  refine ⟨R,e,d,?_⟩
  by_contra bad
  obtain ⟨_,_,_,_,small⟩ := hubFail78 R ws (e.symm ▸ mx) hi cheap rich bad
  omega
end LKS.Round78

open LKS.Spider SimpleGraph Finset Function LKS_H2 LKS.Minimal
namespace LKS.Round78
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H A : Finset (Fin n)}
open scoped Classical

def tipRay78 (i : Fin 4) (j : Fin 5) := j=0 ∨ j=i.succ
omit [DecidableRel G.Adj] in
theorem Hub78.mem (P : Hub78 G H A) (i : Fin 5) : P.a i ∈ P.q :=
  mem_image_of_mem _ (mem_univ _)
theorem rayIn78 {P : Hub78 G H A} {l : Fin 4} {u : Fin n}
    (h : u ∈ Hᶜ ∧ ∀ j, tipRay78 l j → G.Adj u (P.a j)) : u ∈ rays78 G H P.a l :=
  mem_filter.mpr ⟨h.1,h.2 _ (.inl rfl),h.2 _ (.inr rfl)⟩
set_option maxHeartbeats 4000000 in
theorem hubSave78 (mi : Reduced75 T G) (eq : H = high G k) (hk : 16 ≤ k)
    (P : Hub78 G H A) (ha : A ⊆ H) (i : Fin 5)
    (S : Finset (Fin n)) (fresh : ∀ l, P.c l ∉ S)
    (outside : ∀ y ∈ trap70 G H P.q, y ∉ S) :
    ∃ b : Fin 4 → Fin n, Injective b ∧ (∀ l, b l ∈ rays78 G H P.a l ∧ b l ∉ S) ∧
      ∃ u v, Offer57 G H (P.q ∪ univ.image b) (P.a i) u v := by
  classical
  let L := fun l => rays78 G H P.a l \ S
  let x := P.a i
  have qh := P.sub.trans ha
  have xm : x ∈ P.q := P.mem i
  have hal : Entrance.Hall L :=
    (all_card_le_biUnion_card_iff_existsInjective' L).mpr ⟨P.c,P.ci,fun l => mem_sdiff.mpr ⟨ray78 P l,fresh l⟩⟩
  have lo (l) : L l ⊆ Hᶜ := sdiff_subset.trans (filter_subset _ _)
  have mk (u v) (off : Offer57 G H P.q x u v) (av : Entrance.Avoid L u) :
      ∃ b : Fin 4 → Fin n, Injective b ∧ (∀ l, b l ∈ rays78 G H P.a l ∧ b l ∉ S) ∧
      ∃ u v, Offer57 G H (P.q ∪ univ.image b) (P.a i) u v := by
    obtain ⟨b,bi,bl⟩ := av
    obtain ⟨g,uo,vh,vo,s⟩ := off
    refine ⟨b,bi,fun l => mem_sdiff.mp (bl l).1,u,v,
      ⟨g,?_,vh,?_,s⟩⟩
    · intro m
      obtain ⟨l,_,e⟩ := mem_image.mp ((mem_union.mp m).resolve_left uo)
      exact (bl l).2 e
    · intro m
      obtain ⟨l,_,rfl⟩ := mem_image.mp ((mem_union.mp m).resolve_left vo)
      exact mem_compl.mp (lo l (bl l).1) vh
  by_contra bad
  have closed : zone62 G H x ⊆ P.q := by
    intro v t
    obtain ⟨adj,h⟩ := zone69.mp t
    by_contra o
    apply bad
    exact mk v v ⟨adj,o,h,o,Or.inl rfl⟩ ⟨P.c,P.ci,fun l =>
      ⟨mem_sdiff.mpr ⟨ray78 P l,fresh l⟩,fun e => P.cl l (e.symm ▸ h)⟩⟩
  obtain ⟨M,t,top⟩ := Entrance.largest hal
  let F := zone62 G Hᶜ x \ M.biUnion L
  have lock : F ⊆ trap70 G H P.q := by
    intro y m
    obtain ⟨z,o⟩ := mem_sdiff.mp m
    obtain ⟨xy,l⟩ := zone69.mp z
    refine mem_filter.mpr ⟨l,fun v a => ?_⟩
    obtain ⟨yv,h⟩ := zone69.mp a
    by_contra w
    have av := (Entrance.avoidIff hal y).mpr (fun U t' g =>
      o (biUnion_subset_biUnion_of_subset_left _ (top U t') g))
    exact bad (mk y v ⟨xy,fun m' => mem_compl.mp l (qh m'),h,w,Or.inr ⟨mem_compl.mp l,yv⟩⟩ av)
  have sz := P.sz
  have highx := (mem_filter.mp (eq ▸ qh xm : x ∈ high G k)).2
  have split := Nine.splitDegree G H x
  have q := grp69 _ xm closed
  have d : degIn G Hᶜ x = (zone62 G Hᶜ x).card := rfl
  have r := card_sdiff_add_card_inter (zone62 G Hᶜ x) (M.biUnion L)
  have b := card_le_card (show zone62 G Hᶜ x ∩ M.biUnion L ⊆ M.biUnion L from inter_subset_right)
  have shut : x ∈ shut70 G H P.q := mem_filter.mpr ⟨xm,closed⟩
  have z := minHigh75 mi eq
  have pay := bound75 mi eq qh (by omega) ⟨x,shut⟩
  have pos := card_pos.mpr (show (shut70 G H P.q).Nonempty from ⟨x,shut⟩)
  have bound := card_le_card lock
  have mc : M.card ≤ 4 := by simpa using card_le_univ M
  unfold Entrance.Tight at t
  change F.card + _ = _ at r
  have fc : 8 ≤ F.card := by omega
  have full : M = univ := eq_univ_of_card M (by simp;omega)
  have inc : ∀ j : Fin 5, ∃ l : Fin 4, tipRay78 l j := by unfold tipRay78; decide
  obtain ⟨l,li⟩ := inc i
  obtain ⟨j,lj⟩ : ∃ j, tipRay78 l j ∧ j ≠ i := by
    revert li
    exact (by unfold tipRay78; decide : ∀ u v, tipRay78 u v → ∃ w, tipRay78 u w ∧ w ≠ v) l i
  have low : F ⊆ (high G k)ᶜ := by rw [←eq]; exact lock.trans (filter_subset _ _)
  have small : highNeighbors G k F ⊆ P.q.erase (P.a j) := by
    intro v m
    obtain ⟨h,y,a,e⟩ := mem_filter.mp m
    have z' : v ∈ zone62 G H y := zone69.mpr ⟨e,eq.symm ▸ h⟩
    refine mem_erase.mpr ⟨?_,(mem_filter.mp (lock a)).2 z'⟩
    rintro rfl
    obtain ⟨yx,yl⟩ := zone69.mp (mem_sdiff.mp a).1
    apply (mem_sdiff.mp a).2
    refine mem_biUnion.mpr ⟨l,full.symm ▸ mem_univ _,mem_sdiff.mpr ⟨rayIn78 (P:=P) ⟨yl,?_⟩,outside _ (lock a)⟩⟩
    intro w nw
    have ww : w = i ∨ w = j :=
      (by unfold tipRay78; grind : ∀ u v s t, tipRay78 u v → tipRay78 u s → s ≠ v → tipRay78 u t →
        t = v ∨ t = s) l i j w li lj.1 lj.2 nw
    rcases ww with rfl|rfl
    · exact yx.symm
    exact e
  have last := expand75 mi F (card_pos.mp (by omega)) low
  have w := card_le_card small
  rw [card_erase_of_mem (P.mem j)] at w
  omega

variable {α : Type} [Fintype α] {x : Fin n} {r : α → Fin n}
theorem hubTransfer78 (mi : Reduced75 T G) (eq : H = high G k) (hk : 16 ≤ k)
    (P : Hub78 G H A) (ha : A ⊆ H)
    (old : Joint70 G H P.q r (rays78 G H P.a)) (j : Fin 5) :
    ∃ b, Injective b ∧ (∀ l, b l ∈ rays78 G H P.a l) ∧
      Pack69 G H (P.q ∪ univ.image b) r ∧
      ∃ u v, Offer57 G H (P.q ∪ univ.image b) (P.a j) u v := by
  obtain ⟨a,ai,al,f,g,fi,gi,o⟩ := old
  let R : Hub78 G H A := ⟨P.a,a,P.ai,ai,P.ah,
    fun l => mem_compl.mp (mem_filter.mp (al l)).1,fun l => (mem_filter.mp (al l)).2⟩
  have fresh (l) : R.c l ∉ univ.image f := by
    intro m
    obtain ⟨i,_,e⟩ := mem_image.mp m
    exact (o i).2.1 (mem_union_right _ (e.symm ▸ mem_image_of_mem a (mem_univ l)))
  have out (y) (m : y ∈ trap70 G H R.q) : y ∉ univ.image f := by
    intro t
    obtain ⟨i,_,rfl⟩ := mem_image.mp t
    obtain ⟨_,_,h,d,w⟩ := o i
    obtain ⟨l,sh⟩ := mem_filter.mp m
    rcases w with e|⟨_,e⟩
    · exact mem_compl.mp l (e.symm ▸ h)
    exact d (mem_union_left _ (sh (zone69.mpr ⟨e,h⟩)))
  obtain ⟨b,bi,bl,y,v,t⟩ := hubSave78 mi eq hk R ha j _ fresh out
  refine ⟨b,bi,fun i => (bl i).1,⟨f,g,fi,gi,?_⟩,y,v,t⟩
  intro i
  obtain ⟨e,p,h,d,w⟩ := o i
  refine ⟨e,?_,h,?_,w⟩
  · intro z
    obtain ⟨l,_,s⟩ := mem_image.mp ((mem_union.mp z).resolve_left (fun t => p (mem_union_left _ t)))
    exact (bl l).2 (s.symm ▸ mem_image_of_mem f (mem_univ i))
  intro z
  obtain ⟨l,_,s⟩ := mem_image.mp ((mem_union.mp z).resolve_left (fun t => d (mem_union_left _ t)))
  exact mem_compl.mp (mem_filter.mp (bl l).1).1 (s.symm ▸ h)

theorem hubChange78 [Nonempty α] (mi : Reduced75 T G) (eq : H = high G k) (hk : 16 ≤ k)
    (P : Hub78 G H A) (ha : A ⊆ H)
    (old : Joint70 G H P.q r (rays78 G H P.a)) (j : Fin 5) :
    ∃ i, Joint70 G H P.q (Function.update r i (P.a j)) (rays78 G H P.a) := by
  obtain ⟨b,bi,bl,pack,_,_,t⟩ := hubTransfer78 mi eq hk P ha old j
  obtain ⟨i,new⟩ := displace78 pack t
  exact ⟨i,b,bi,bl,new⟩

theorem hubBorrow78 (mi : Reduced75 T G) (eq : H = high G k) (hk : 16 ≤ k)
    (P : Hub78 G H A) (ha : A ⊆ H)
    (old : Joint70 G H P.q (fun _ : α => x) (rays78 G H P.a))
    (i : α) (j : Fin 5) (atI : r i = P.a j) (other : ∀ l, l ≠ i → r l = x) :
    Joint70 G H P.q r (rays78 G H P.a) := by
  let : Nonempty α := ⟨i⟩
  obtain ⟨d,b,bi,bl,f,g,fi,gi,o⟩ := hubChange78 mi eq hk P ha old j
  let e := Equiv.swap i d
  refine ⟨b,bi,bl,f ∘ e,g ∘ e,fi.comp e.injective,gi.comp e.injective,?_⟩
  intro l
  have s := o (e l)
  have ed : e i = d := Equiv.swap_apply_left _ _
  by_cases h : l=i
  · subst l
    simpa only [comp_apply,ed,Function.update_self,atI] using s
  have ne : e l ≠ d := fun t => h (e.injective (t.trans ed.symm))
  simpa only [comp_apply,Function.update_of_ne ne,other l h] using s
end LKS.Round78


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W A X Q B S : Finset (Fin n)} {x y z v w a b c d : Fin n}
variable {T : SimpleGraph (Fin (k+1))}
variable {α : Type} [Fintype α]


set_option maxHeartbeats 3800000 in
theorem seed78 (mx : x ∈ W) (my : y ∈ W) (xy : x ≠ y)
    (xa : a ∈ row G Hᶜ W x) (ya : a ∈ row G Hᶜ W y) (size : 4 ≤ (row G Hᶜ W x).card) :
    ∃ P : Hub78 G H W, P.a 0=x ∧ P.a 1=y := by
  obtain ⟨b,xb,ba,_⟩ := take78 ((by decide : 3 ≤ 4).trans size) a a
  obtain ⟨c,xc,ca,cb⟩ := take78 ((by decide : 3 ≤ 4).trans size) a b
  obtain ⟨d,xd,o⟩ := not_subset.mp (big78 size a b c)
  obtain ⟨z,mz,zb,zo⟩ := fresh78 xb ((three78 x y y).trans (by decide))
  obtain ⟨v,mv,vc,vo⟩ := fresh78 xc ((three78 x y z).trans (by decide))
  obtain ⟨w,mw,wd,wo⟩ := fresh78 xd (upper77 x y z v)
  simp only [mem_insert,mem_singleton,not_or] at o zo vo wo
  have h : x ≠ y ∧ x ≠ z ∧ x ≠ v ∧ x ≠ w ∧ y ≠ z ∧ y ≠ v ∧ y ≠ w ∧ z ≠ v ∧ z ≠ w ∧ v ≠ w := by grind
  have t : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by grind
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  obtain ⟨t1,t2,t3,t4,t5,t6⟩ := t
  let q : Fin 5 → Fin n := fun i => if i.val=0 then x else if i.val=1 then y else if i.val=2 then z else if i.val=3 then v else w
  let e : Fin 4 → Fin n := fun i => if i.val=0 then a else if i.val=1 then b else if i.val=2 then c else d
  have qi : Function.Injective q := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [q,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,
        Ne.symm h5,Ne.symm h6,Ne.symm h7,Ne.symm h8,Ne.symm h9,Ne.symm h10]
  have ei : Function.Injective e := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [e,t1,t2,t3,t4,t5,t6,Ne.symm t1,Ne.symm t2,Ne.symm t3,Ne.symm t4,Ne.symm t5,Ne.symm t6]
  have ah : ∀ i, q i ∈ W := by intro i;fin_cases i <;> simp [q,mx,my,mz,mv,mw]
  have la := mem_compl.mp (mem_filter.mp (incident77 xa).2.1).1
  have lb := mem_compl.mp (mem_filter.mp (incident77 xb).2.1).1
  have lc := mem_compl.mp (mem_filter.mp (incident77 xc).2.1).1
  have ld := mem_compl.mp (mem_filter.mp (incident77 xd).2.1).1
  have el : ∀ i, e i ∉ H := by intro i; fin_cases i <;> simp [e,la,lb,lc,ld]

  have ed : ∀ i, G.Adj (e i) (q 0) ∧ G.Adj (e i) (q i.succ) := by
    intro i
    fin_cases i
    · exact ⟨(incident77 xa).1,(incident77 ya).1⟩
    · exact ⟨(incident77 xb).1,(incident77 zb).1⟩
    · exact ⟨(incident77 xc).1,(incident77 vc).1⟩
    exact ⟨(incident77 xd).1,(incident77 wd).1⟩
  exact ⟨⟨q,e,qi,ei,ah,el,ed⟩,rfl,rfl⟩

set_option maxHeartbeats 3000000 in
theorem hubMove78 (P : Hub78 G H W) (mx : x ∈ P.q) (away : x ≠ P.a 0)
    (old : Joint70 G H P.q (fun _ : Fin 3 => x) (rays78 G H P.a)) (i : Fin 5) (ne : i ≠ 0) :
    ∃ R : Hub78 G H W, R.a i=x ∧ Joint70 G H R.q (fun _ : Fin 3 => x) (rays78 G H R.a) := by
  obtain ⟨j,_,e⟩ := mem_image.mp mx
  have nz : j ≠ 0 := fun g => away (e.symm.trans (congrArg P.a g))
  let σ := Equiv.swap i j
  have f : σ 0=0 := Equiv.swap_apply_of_ne_of_ne ne.symm nz.symm
  have step (l : Fin 4) : ∃ t : Fin 4, σ l.succ=t.succ := by
    have o : σ l.succ ≠ 0 := fun h => Fin.succ_ne_zero l (σ.injective (h.trans f.symm))
    revert o
    generalize σ l.succ=m
    cases m using Fin.cases with
    | zero => simp
    | succ t => exact fun _ => ⟨t,rfl⟩
  choose π ep using step
  have pi : Injective π := fun l m z => Fin.succ_injective _ (σ.injective (by rw [ep,ep,z]))
  obtain ⟨b,bi,bl,pack⟩ := old
  have ed (l) : G.Adj ((b ∘ π) l) ((P.a ∘ σ) 0) ∧ G.Adj ((b ∘ π) l) ((P.a ∘ σ) l.succ) := by
    simp only [comp_apply,f,ep]
    exact (mem_filter.mp (bl (π l))).2
  let R : Hub78 G H W := ⟨P.a ∘ σ,b ∘ π,P.ai.comp σ.injective,bi.comp pi,fun l => P.ah _,
    fun l => mem_compl.mp (mem_filter.mp (bl (π l))).1,ed⟩
  refine ⟨R,?_,R.c,R.ci,ray78 R,?_⟩
  · change P.a (σ i)=x
    rw [Equiv.swap_apply_left,e]
  change Pack69 G H (univ.image (P.a ∘ σ) ∪ univ.image (b ∘ π)) _
  rwa [←image_image,←image_image,image_univ_of_surjective σ.surjective,
    image_univ_of_surjective (Finite.surjective_of_injective pi)]
end LKS.Round78

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round77
namespace LKS.Round78
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H W : Finset (Fin n)}

set_option maxHeartbeats 4000000 in
theorem starCopy78 (mi : Reduced75 T G) (ht : T.IsTree) (eq : H=high G k)
    (hk : 16 ≤ k) (ws : W ⊆ H) {x y a : Fin n} (mx : x ∈ W) (my : y ∈ W)
    (ne : x ≠ y) (xa : a ∈ row G Hᶜ W x) (ya : a ∈ row G Hᶜ W y)
    (size : 4 ≤ (row G Hᶜ W y).card)
    (cheap : LKS.Round77.price G Hᶜ W x ≤ 105*(n+1)*(4+degIn G (H \ W) x))
    (p : Idx78 → Fin (k+1)) (pi : Injective p)
    (edges : ∀ i j, T.Adj (p i) (p j) ↔ inc78 (fun _ => 0) i j)
    (j : Fin 3 → Fin 5) (D : Fin 3 → Finset (Fin (k+1)))
    (arms : ∀ i, Arm T (p (.inl (j i))) (D i) 2)
    (apart : ∀ i l, i ≠ l → Disjoint (D i) (D l))
    (sep : ∀ i, Disjoint (univ.image p) (D i))
    (cover : ∀ i ∉ univ.image p, (∀ t, i ∉ D t) → ∃ v : Fin 5, ∀ u, T.Adj i u → u=p (.inl v))

    (i : Fin 5) (leaf : i ≠ 0) (d : Fin 3) (rep : ∀ l, l ≠ d → j l=i) : Nonempty (T.Copy G) := by
  obtain ⟨P,u,v⟩ := seed78 my mx ne.symm ya xa size
  have hi := hk.trans (mem_filter.mp (eq ▸ ws mx : x ∈ high G k)).2
  have rich : 0 < degIn G (LKS.Round77.heavy G Hᶜ W) x := card_pos.mpr ⟨a,xa⟩
  obtain ⟨R,e,f,gift⟩ := starDonor78 P ws (v ▸ P.mem 1) (by rw [u];exact ne) hi cheap rich
  obtain ⟨V,l,old⟩ := hubMove78 R (by rw [e,←v];exact P.mem _) f gift i leaf
  obtain ⟨b,bi,bl,pack⟩ := hubBorrow78 (r:=V.a ∘ j) mi eq hk V ws old d (j d) rfl
    (fun t o => by rw [comp_apply,rep t o,l])
  refine graft78 ht eq (fun _ => 0) (fun _ => Nat.zero_le _) p pi edges j D arms apart sep cover
    V.a b V.ai bi (fun t => ws (V.ah t)) (fun t => mem_compl.mp (mem_filter.mp (bl t)).1) ?_ pack
  rintro t r (rfl|rfl)
  · exact (mem_filter.mp (bl t)).2.1
  exact (mem_filter.mp (bl t)).2.2
end LKS.Round78

open SimpleGraph Finset Function LKS.Spider LKS.Round77
namespace LKS.Round78
variable {k : ℕ} {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))}

set_option maxHeartbeats 3000000 in
theorem sizes78 (ht : T.IsTree) (ka : k=16) (ac : A.card=8)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ b ∉ A, T.degree b ≤ 2)
    (five : (univ.filter fun i => T.degree i=1).card=5) :
    (Aᶜ.filter fun i => T.degree i=2).card=7 ∧
    (Aᶜ.filter fun i => T.degree i=1).card=2 ∧
    (A.filter fun i => T.degree i=1).card=3 ∧ (A.filter fun i => T.degree i ≠ 1).card=5 := by
  have cnt := tree77 ht (by omega) part
  have s : (∑ y ∈ Aᶜ, (T.degree y-1)) = (Aᶜ.filter fun i => T.degree i=2).card := by
    rw [← Nat.cast_id (Aᶜ.filter fun i => T.degree i=2).card,←sum_boole]
    apply sum_congr rfl
    intro y m
    have := two y (mem_compl.mp m)
    split <;> omega
  have m := card_add_card_compl A
  rw [Fintype.card_fin] at m
  have inst : Nontrivial (Fin (k+1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  have e : (Aᶜ.filter fun i => T.degree i ≠ 2) = (Aᶜ.filter fun i => T.degree i=1) := by
    apply filter_congr
    intro i mi
    obtain ⟨u,hu⟩ := ht.connected.preconnected.exists_adj_of_nontrivial i
    have lo : 0 < T.degree i := by
      rw [← card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨u,(T.mem_neighborFinset _ _).mpr hu⟩
    have := two i (mem_compl.mp mi)
    omega
  have b := card_filter_add_card_filter_not (s:=Aᶜ) (fun i => T.degree i=2)
  rw [e] at b
  have a := card_filter_add_card_filter_not (s:=A) (fun i => T.degree i=1)
  have all : (univ.filter fun i => T.degree i=1) =
      (A.filter fun i => T.degree i=1) ∪ (Aᶜ.filter fun i => T.degree i=1) := by
    rw [←filter_union,union_compl]
  have dis : Disjoint (A.filter fun i => T.degree i=1) (Aᶜ.filter fun i => T.degree i=1) :=
    disjoint_left.mpr fun _ g h => mem_compl.mp (mem_filter.mp h).1 (mem_filter.mp g).1
  rw [all,card_union_of_disjoint dis] at five
  change _ + (A.filter fun i => T.degree i ≠ 1).card = A.card at a
  omega

omit [DecidableRel T.Adj] in
theorem exits78 (ht : T.IsTree) (ka : k=16) (S : Finset (Fin (k+1))) (small : S.card ≤ 3)
    {x : Fin (k+1)} (xs : x ∈ S) (closed : ∀ i ∈ S, ∀ j, T.Adj i j → j ∈ S) : False := by
  have go {i j} (p : T.Walk i j) : i ∈ S → j ∈ S := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun m => ih (closed _ m _ h)
  have sub : univ ⊆ S := by
    intro i _
    obtain ⟨p⟩ := ht.connected.preconnected x i
    exact go p xs
  have := card_le_card sub
  rw [card_univ,Fintype.card_fin] at this
  omega

set_option maxHeartbeats 3000000 in
theorem peelArm78 (ht : T.IsTree) (ka : k=16)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ b ∉ A, T.degree b ≤ 2) (x : Fin (k+1)) (mx : x ∈ A) (dx : T.degree x=1) :
    ∃ b ∉ A, ∃ y ∈ A, T.degree y ≠ 1 ∧ T.degree b=2 ∧ T.Adj x b ∧
      T.neighborFinset b={x,y} ∧ Arm T y {b,x} 2 := by
  obtain ⟨b,xb,only⟩ := degree_eq_one_iff_existsUnique_adj.mp dx
  have out := (part x b xb).mp mx
  have other : ∃ y, T.Adj b y ∧ y ≠ x := by
    by_contra! bad
    apply exits78 ht ka {x,b} ((card_insert_le _ _).trans (by simp)) (x:=x) (by simp)
    intro i m j e
    simp only [mem_insert,mem_singleton] at m ⊢
    rcases m with rfl|rfl
    · exact .inr (only j e)
    exact .inl (bad j e)
  obtain ⟨y,by1,yx⟩ := other
  have my := (part y b by1.symm).mpr out
  have sub : ({x,y} : Finset _) ⊆ T.neighborFinset b := insert_subset
    ((T.mem_neighborFinset _ _).mpr xb.symm) (singleton_subset_iff.mpr ((T.mem_neighborFinset _ _).mpr by1))
  have cn : T.neighborFinset b={x,y} := (eq_of_subset_of_card_le sub (by
    rw [card_neighborFinset_eq_degree,card_insert_of_notMem (by simp [yx.symm]),card_singleton]
    exact two b out)).symm
  have db : T.degree b=2 := by rw [←card_neighborFinset_eq_degree,cn];simp [yx.symm]
  refine ⟨b,out,y,my,?_,db,xb,cn,Arm.more by1.symm db (by simp [xb.ne.symm]) (Arm.last xb.symm dx)⟩
  intro dy
  obtain ⟨c,_,cy⟩ := degree_eq_one_iff_existsUnique_adj.mp dy
  apply exits78 ht ka {x,b,y} (three78 x b y) (x:=x) (by simp)
  intro i m j e
  simp only [mem_insert,mem_singleton] at m ⊢
  rcases m with rfl|rfl|rfl
  · exact .inr (.inl (only j e))
  · have := (T.mem_neighborFinset _ _).mpr e
    rw [cn,mem_insert,mem_singleton] at this
    exact this.elim Or.inl (fun h => .inr (.inr h))
  exact .inr (.inl ((cy j e).trans (cy b by1.symm).symm))
end LKS.Round78

