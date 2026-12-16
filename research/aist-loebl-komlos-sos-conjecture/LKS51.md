# Loebl–Komlós–Sós · LKS-51

[Previous note #2745262](https://lefttosolve.com/api/desk/board?problem=aist-loebl-komlos-sos-conjecture&since=2745261) · [LKS50 sources](LKS50.md)

DONE: LKS-51, a partial result under the original LKS median hypothesis. Let the tree classes have sizes 7 and 8 with degree at most two in the larger class and at least four leaves. Suppose disjoint pendant arms of lengths four and two have distinct roots in the smaller class, neither root in the other arm. If the roots are four edges apart then the tree embeds. No upper bound on host order. LKS.Plus.distanceFour51 covers both internal roots and tips. This does not settle the general conjecture.

The new counting lemma LKS.StarCount.marked51 concerns a simple graph on X of minimum degree five with a marked subset B. If no simple four-edge path has both ends in B, then three times the sum of degrees of marked vertices is at most 4|X|+8|B|. To see this, select columns outside B with at least three marked neighbours and columns in B with at least four marked neighbours. Each marked vertex sees at most one such column. Unmarked columns with exactly two marked neighbours have disjoint unmarked neighbourhoods of size at least three. Sum the two charges.

In a minimal failure, a four-edge path between rich vertices would give prescribed images for five positions of the seven-vertex core. The sixth position uses minimum five and the last may use the whole high set. Marking vertices of high degree at least nine within the high set gives the truncated average bound 148/17 after peeling. If no mixed contact exists, the upper bound is 146P <= 576z + 134i in the notation of LKS-48. This contradicts the previous lower bound. One mixed contact suffices. For an internal long-arm root, either reroot when the short-arm root has degree two, or extract a third arm of length three, pay the short pair, and finish by duo49.

Lean 4.33.1, 11 new proof modules, 12 theorems checked twice, only standard axioms. The separate enumeration adds eight shapes to the previous 19 of 49. Credits to @PhantasticUniverse for PartEmb and to GPT-6 Astra for the earlier Erdos 548 argument used in the LKS series. @rafajero with Codex.

<details>
<summary>Count51.lean</summary>

```lean
import Final50
import PathFour
import Seeds

/- LKS-51. A four-edge path between marked endpoints in a single list.
Adapted from StarCount.four (LKS-27), @rafajero with Codex. -/
open SimpleGraph Finset LKS_H2
namespace LKS.StarCount
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {A X : Finset (Fin n)}

theorem marked51 (ax : A ⊆ X) (rich : ∀ y ∈ X, 5 ≤ degIn G X y)
    (no : ∀ s ∈ A, ∀ y ∈ X, ∀ z ∈ X, ∀ w ∈ X, ∀ t ∈ A,
      G.Adj s y → G.Adj y z → G.Adj z w → G.Adj w t →
      s ≠ z → s ≠ w → y ≠ w → t ≠ s → t ≠ y → t ≠ z → False) :
    3*(∑ y ∈ X, degIn G A y) ≤ 4*X.card + 8*A.card := by
  classical
  let B := X \ A
  let U := X.filter fun y => 3 ≤ degIn G A y ∧ (y ∈ A → 4 ≤ degIn G A y)
  let V := B.filter fun y => degIn G A y = 2
  have high (z) (za : z ∈ A) : degIn G U z ≤ 1 := by
    apply card_le_one.mpr
    intro y hy w hw
    obtain ⟨zy,yu⟩ := mem_inter.mp hy
    obtain ⟨zw,wu⟩ := mem_inter.mp hw
    obtain ⟨yy,gy,fy⟩ := mem_filter.mp yu
    obtain ⟨wy,gw,fw⟩ := mem_filter.mp wu
    have pick (i j : Fin n) (d : 3 ≤ degIn G A i) (e : 3 ≤ degIn G A j)
        (ok : i ∈ A → 4 ≤ degIn G A j) (ix : i ∈ X) (jx : j ∈ X)
        (zi : G.Adj z i) (zj : G.Adj z j) (ij : i ≠ j) : False := by
      have small : ({z,j} : Finset _).card < degIn G A i := by
        have := card_insert_le z ({j} : Finset _)
        rw [card_singleton] at this; omega
      obtain ⟨s,sa,free,is'⟩ := avoid small
      simp only [mem_insert,mem_singleton,not_or] at free
      have ex : ∃ t ∈ A, t ≠ s ∧ t ≠ i ∧ t ≠ z ∧ G.Adj j t := by
        by_cases ia : i ∈ A
        · have bound : ({s,i,z} : Finset _).card < degIn G A j := by
            have h := card_insert_le s ({i,z} : Finset _)
            have q := card_insert_le i ({z} : Finset _)
            rw [card_singleton] at q
            have := ok ia
            omega
          obtain ⟨t,ta,tf,jt⟩ := avoid bound
          simp only [mem_insert,mem_singleton,not_or] at tf
          exact ⟨t,ta,tf.1,tf.2.1,tf.2.2,jt⟩
        have bound : ({s,z} : Finset _).card < degIn G A j := by
          have := card_insert_le s ({z} : Finset _)
          rw [card_singleton] at this; omega
        obtain ⟨t,ta,tf,jt⟩ := avoid bound
        simp only [mem_insert,mem_singleton,not_or] at tf
        exact ⟨t,ta,tf.1,fun h => ia (h ▸ ta),tf.2,jt⟩
      obtain ⟨t,ta,ts,ti,tz,jt⟩ := ex
      exact no s sa i ix z (ax za) j jx t ta is'.symm zi.symm zj jt free.1 free.2 ij ts ti tz
    by_contra yw
    by_cases wa : w ∈ A
    · exact pick y w gy gw (fun _ => fw wa) yy wy ((G.mem_neighborFinset _ _).mp zy)
        ((G.mem_neighborFinset _ _).mp zw) yw
    exact pick w y gw gy (fun a => (wa a).elim) wy yy ((G.mem_neighborFinset _ _).mp zw)
      ((G.mem_neighborFinset _ _).mp zy) (Ne.symm yw)
  have low (z) (zb : z ∈ B) : degIn G V z ≤ 1 := by
    apply card_le_one.mpr
    intro y hy w hw
    obtain ⟨zy,yv⟩ := mem_inter.mp hy
    obtain ⟨zw,wv⟩ := mem_inter.mp hw
    obtain ⟨yb,dy⟩ := mem_filter.mp yv
    obtain ⟨wb,dw⟩ := mem_filter.mp wv
    obtain ⟨s,sa,_,ys⟩ := avoid (D:=∅) (show (∅ : Finset _).card < degIn G A y by simp [dy])
    obtain ⟨t,ta,ts,wt⟩ := avoid (D:={s}) (show ({s} : Finset _).card < degIn G A w by simp [dw])
    have ne {a b : Fin n} (h : a ∈ A) (g : b ∈ B) : a ≠ b := fun e => (mem_sdiff.mp g).2 (e ▸ h)
    by_contra yw
    exact no s sa y (mem_sdiff.mp yb).1 z (mem_sdiff.mp zb).1 w (mem_sdiff.mp wb).1 t ta
      ys.symm ((G.mem_neighborFinset _ _).mp zy).symm ((G.mem_neighborFinset _ _).mp zw)
      wt (ne sa zb) (ne sa wb) yw (by simpa using ts) (ne ta yb) (ne ta zb)
  have h1 := DoubleCut.cap _ high
  have h2 := DoubleCut.cap _ low
  rw [sum_degIn_comm G A U,one_mul] at h1
  rw [sum_degIn_comm G B V,one_mul] at h2
  have aux : 3*(∑ y ∈ X, degIn G A y) ≤ 9*A.card+3*B.card+
      3*(∑ y ∈ U, degIn G A y)+(∑ y ∈ V, degIn G B y) := by
    have split : (∑ y ∈ X, degIn G A y) = (∑ y ∈ A, degIn G A y)+(∑ y ∈ B, degIn G A y) :=
      by rw [add_comm];exact (sum_sdiff ax).symm
    have part : (∑ y ∈ U, degIn G A y) = (∑ y ∈ A, if y ∈ U then degIn G A y else 0)+
        (∑ y ∈ B, if y ∈ U then degIn G A y else 0) := by
      rw [add_comm,sum_sdiff ax,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show U ⊆ X from filter_subset _ _)]
    have left : 3*(∑ y ∈ A, degIn G A y) ≤ 9*A.card + 3*(∑ y ∈ A, if y ∈ U then degIn G A y else 0) := by
      rw [show 9*A.card=∑ _ ∈ A,9 by simp [Nat.mul_comm],mul_sum,mul_sum,←sum_add_distrib]
      apply sum_le_sum
      intro y ya
      by_cases g : 4 ≤ degIn G A y
      · rw [if_pos (show y ∈ U from mem_filter.mpr ⟨ax ya,by omega,fun _ => g⟩)]; omega
      omega
    have right : 3*(∑ y ∈ B, degIn G A y) ≤ 3*B.card + 3*(∑ y ∈ B, if y ∈ U then degIn G A y else 0) +
        (∑ y ∈ V, degIn G B y) := by
      rw [show 3*B.card=∑ _ ∈ B,3 by simp [Nat.mul_comm],mul_sum,mul_sum,←sum_add_distrib]
      unfold V
      rw [sum_filter,←sum_add_distrib]
      apply sum_le_sum
      intro y yb
      obtain ⟨yx,ya⟩ := mem_sdiff.mp yb
      have := rich y yx
      have eq : degIn G B y + degIn G A y = degIn G X y := degIn_sdiff_add G ax y
      by_cases g : 3 ≤ degIn G A y
      · rw [if_pos (show y ∈ U from mem_filter.mpr ⟨yx,g,fun h => (ya h).elim⟩)]; omega
      split_ifs <;> omega
    omega
  have sizes : B.card+A.card=X.card := card_sdiff_add_card_eq_card ax
  omega
end LKS.StarCount
```

</details>

<details>
<summary>Path51.lean</summary>

```lean
import Count51
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}

open Nine

/-- A prescribed path in the seven-vertex core. -/
structure Link51 (T : SimpleGraph (Fin (k+1))) (K : Finset (Fin (k+1)))
    (r j s w u : Fin (k+1)) : Prop where
  jk : j ∈ K
  sk : s ∈ K
  wk : w ∈ K
  rj : T.Adj r j
  js : T.Adj j s
  sw : T.Adj s w
  wu : T.Adj w u
  rs : r ≠ s
  rw' : r ≠ w
  jw : j ≠ w
  ur : u ≠ r
  uj : u ≠ j
  us : u ≠ s

variable {w : Fin (k+1)}
/-- L365 for a single list with minimum five, using all of H at the last step. -/
theorem Joint48.path51 (joint : Joint48 T G K A H r t)
    (link : Link51 T K r j s w t)
    (xh : X ⊆ H) (large : ∀ i ∈ X, 6 ≤ degIn G H i)
    (mid : ∀ i ∈ X, 5 ≤ degIn G X i)
    {x y z u v : Fin n} (xx : x ∈ X) (yy : y ∈ X) (zx : z ∈ X) (uy : u ∈ X) (vx : v ∈ X)
    (xy : G.Adj x y) (yz : G.Adj y z) (zu : G.Adj z u) (uv : G.Adj u v)
    (xz : x ≠ z) (xu : x ≠ u) (yu : y ≠ u) (vx' : v ≠ x) (vy : v ≠ y) (vz : v ≠ z)
    (tx : 9 ≤ degIn G H x) (tv : 9 ≤ degIn G H v) : False := by
  obtain ⟨jk,sk,wk,rj,js,sw,wt,rs,rw',jw,tr,tj,ts⟩ := link
  have ht := joint.core.tree
  have part := joint.core.part
  have two := joint.core.col
  have size := joint.core.size
  obtain ⟨rk,ra⟩ := mem_inter.mp joint.rr
  have tk := (mem_inter.mp joint.uu).1
  let V : Finset _ := {s,j,r}
  have vk : V ⊆ K := insert_subset sk (insert_subset jk (singleton_subset_iff.mpr rk))
  have rv : r ∈ V := by simp [V]
  have jv : j ∈ V := by simp [V]
  have sv : s ∈ V := by simp [V]
  have ja := (part r j rj).mp ra
  have sa := (part s j js.symm).mpr ja
  have wa := (part s w sw).mp sa
  have ta := (part t w wt.symm).mpr wa
  have reachV : ∀ U ⊆ V, r ∈ U → ¬ V ⊆ U → ∃ i ∈ U, ∃ a ∈ V, a ∉ U ∧ T.Adj i a := by
    intro U _ ru miss
    by_cases ju : j ∈ U
    · exact ⟨j,ju,s,sv,fun su => miss
        (insert_subset su (insert_subset ju (singleton_subset_iff.mpr ru))),js⟩
    exact ⟨r,ru,j,jv,ju,rj⟩
  have twoV : ∀ i ∈ V, i ∉ A → degIn T V i = 2 := by
    intro i iv ia
    simp only [V,mem_insert,mem_singleton] at iv
    rcases iv with e|e|e
    · exact (ia (e.symm ▸ sa)).elim
    · subst i
      apply le_antisymm ((degIn_mono T vk j).trans (two j jk ja).le)
      have sub : ({r,s} : Finset _) ⊆ T.neighborFinset j ∩ V :=
        insert_subset (mem_inter.mpr ⟨(T.mem_neighborFinset _ _).mpr rj.symm,rv⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(T.mem_neighborFinset _ _).mpr js,sv⟩))
      exact (card_pair rs).symm.le.trans (card_le_card sub)
    exact (ia (e.symm ▸ ra)).elim
  have num : V.card ≤ 3 := by simp [V,rs.symm,js.ne.symm,rj.ne.symm]
  obtain ⟨p,f,par,up,hits,fr,fs,fj⟩ := Reserve.seeded ht rv ra reachV part twoV jv sv rs.symm
    rj js xx yy zx xy.symm yz xz (fun _ h => by have := mid _ h;omega)
    (fun _ h => by have := mid _ h;omega)
  have out : w ∉ V := by simp [V,sw.ne.symm,jw.symm,rw'.symm]
  have free : u ∉ V.image f.toFun := by simp [V,fs,fj,fr,zu.ne.symm,yu.symm,xu.symm]
  obtain ⟨g,gp,gw,old⟩ := Frame.attach par up f sv out sw free (by rw [fs]; exact zu.symm)
  have gr := (old _ rv).trans fr
  have gj := (old _ jv).trans fj
  have gs := (old _ sv).trans fs
  have out' : t ∉ insert w V := by simp [V,wt.ne.symm,ts,tj,tr]
  have free' : v ∉ (insert w V).image g.toFun := by simp [V,gw,gs,gj,gr,uv.ne.symm,vz,vy,vx']
  obtain ⟨h,hp,ht',prev⟩ := Frame.attach par gp g (mem_insert_self _ _) out' wt free'
    (by rw [gw]; exact uv.symm)
  have hw := (prev _ (mem_insert_self _ _)).trans gw
  have keep (i) (iv : i ∈ V) := (prev _ (mem_insert_of_mem iv)).trans (old _ iv)
  have hit : ∀ i ∈ insert t (insert w V), (i ∈ A → h.toFun i ∈ X) ∧ (i ∉ A → h.toFun i ∈ X) := by
    intro i hi
    rcases mem_insert.mp hi with e|hi
    · subst i; simpa [ht',ta] using vx
    rcases mem_insert.mp hi with e|iv
    · subst i; simpa [hw,wa] using uy
    rw [keep i iv]
    exact hits _ iv

  have hr : h.toFun r=x := (keep r rv).trans fr
  let valid (U) (f : PartEmb T G U) := r ∈ U ∧ t ∈ U ∧ U ⊆ K ∧ f.toFun r=x ∧ f.toFun t=v ∧
    (∀ i ∈ U, p i ∈ U) ∧ ∀ i ∈ U, f.toFun i ∈ X
  obtain ⟨U,f,⟨ru',su,uk,fr,fs,pu,inside⟩,mx⟩ := Frame.best valid h
    ⟨mem_insert_of_mem (mem_insert_of_mem rv),mem_insert_self _ _,insert_subset tk (insert_subset wk vk),
      hr,ht',hp,fun i hi => by by_cases a : i ∈ A;exact (hit i hi).1 a;exact (hit i hi).2 a⟩
  by_cases done : K ⊆ U
  · obtain rfl := Subset.antisymm uk done
    exact joint.blocked48 f par pu (fun i hi => xh (inside i hi)) (by rwa [fr]) (by rwa [fs])
  obtain ⟨i,iu,j,jk,ju,ij⟩ := joint.core.reach rk U uk ru' done
  have lt := card_lt_card (show U ⊂ K from ⟨uk,done⟩)
  by_cases sm : U.card ≤ 5
  · obtain ⟨y,yh,free,yi⟩ := Frame.internal (W:=U) f (fun _ a _ => a) iu (inside i iu)
      (by rw [inter_self];exact sm.trans (mid _ (inside i iu)))
    obtain ⟨g,gp,gj,old⟩ := Frame.attach par pu f iu ju ij free yi
    have better := mx _ g ⟨mem_insert_of_mem ru',mem_insert_of_mem su,insert_subset jk uk,(old r ru').trans fr,(old t su).trans fs,gp,by
      intro l hl
      rcases mem_insert.mp hl with rfl|a
      · rwa [gj]
      rw [old l a];exact inside l a⟩
    rw [card_insert_of_notMem ju] at better
    omega
  obtain ⟨y,yh,free,yi⟩ := Frame.internal (W:=U) f (fun _ a _ => a) iu (xh (inside i iu))
    (by rw [inter_self];exact le_trans (by omega) (large _ (inside i iu)))
  obtain ⟨g,gp,gj,old⟩ := Frame.attach par pu f iu ju ij free yi
  have eq : insert j U=K := eq_of_subset_of_card_le (insert_subset jk uk) (by rw [card_insert_of_notMem ju];omega)

  have endgame (L) (e : L=K) (g : PartEmb T G L) (gp : ∀ i ∈ L, p i ∈ L)
      (gh : ∀ i ∈ L, g.toFun i ∈ H) (gr : g.toFun r=x) (gu : g.toFun t=v) : False := by
    subst L;exact joint.blocked48 g par gp gh (by rwa [gr]) (by rwa [gu])
  refine endgame _ eq g gp ?_ ((old r ru').trans fr) ((old t su).trans fs)
  intro l hl
  rcases mem_insert.mp hl with rfl|a
  · rwa [gj]
  rw [old l a];exact xh (inside l a)

end LKS.Plus
```

</details>

<details>
<summary>Cap51.lean</summary>

```lean
import Path51
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}
theorem trim51 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X : Finset (Fin n))
    (stop : ∀ V ⊆ X, (∀ i ∈ V, 5 ≤ degIn G V i) →
      17*(∑ i ∈ V, min (degIn G V i) 14) ≤ 148*V.card) :
    17*(∑ i ∈ X, min (degIn G X i) 14) ≤ 148*X.card := by
  by_cases ok : ∀ i ∈ X, 5 ≤ degIn G X i
  · exact stop X Subset.rfl ok
  push Not at ok
  obtain ⟨i,ix,low⟩ := ok
  have sub := erase_subset i X
  have z := trim51 G (X.erase i) (fun V h => stop V (h.trans sub))
  have e := sum_erase_add X (degIn G X) ix
  rw [sum_degIn_comm G (X.erase i) X,← sum_erase_add X _ ix] at e
  have le : (∑ j ∈ X.erase i, min (degIn G X j) 14) + (∑ j ∈ X.erase i, degIn G (X.erase i) j)
      ≤ (∑ j ∈ X.erase i, min (degIn G (X.erase i) j) 14) + (∑ j ∈ X.erase i, degIn G X j) := by
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum fun j _ => by have := degIn_mono G sub j;omega
  have := degIn_mono G sub i
  have ee := sum_erase_add X (degIn G X) ix
  have := card_erase_add_one ix
  have := sum_erase_add X (fun j => min (degIn G X j) 14) ix
  omega
termination_by X.card
decreasing_by exact card_erase_lt_of_mem ix


variable {w : Fin (k+1)}
theorem Joint48.cap51 (h : Joint48 T G K A H r u) (link : Link51 T K r j s w u)
    (xh : X ⊆ H) (large : ∀ i ∈ X, 6 ≤ degIn G H i) :
    17*(∑ i ∈ X, min (degIn G X i) 14) ≤ 148*X.card := by
  apply trim51
  intro V vx mid
  let B := V.filter fun i => 9 ≤ degIn G H i
  have vh := vx.trans xh
  have bv : B ⊆ V := filter_subset _ _
  have few := StarCount.marked51 bv mid (by
    intro x xb y yv z zv b b' t tb xy yz zb bt xz xw yw tx ty tz
    exact h.path51 link vh (fun i hi => large i (vx hi)) mid (bv xb) yv zv b' (bv tb)
      xy yz zb bt xz xw yw tx ty tz (mem_filter.mp xb).2 (mem_filter.mp tb).2)
  rw [sum_degIn_comm G V B] at few
  have left : (∑ i ∈ V, min (degIn G V i) 14) ≤ 8*V.card+6*B.card := by
    rw [show 8*V.card=∑ _ ∈ V,8 by simp [Nat.mul_comm], show 6*B.card=∑ _ ∈ B,6 by simp [Nat.mul_comm]]
    unfold B
    rw [sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    have := degIn_mono G vh i
    split <;> omega
  have right : 5*(∑ i ∈ V, min (degIn G V i) 14) + 12*B.card ≤
      40*V.card+3*(∑ i ∈ B, degIn G V i) := by
    rw [show 40*V.card=∑ _ ∈ V,40 by simp [Nat.mul_comm], show 12*B.card=∑ _ ∈ B,12 by simp [Nat.mul_comm]]
    unfold B
    rw [mul_sum,mul_sum,sum_filter,sum_filter,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    have := degIn_mono G vh i
    split_ifs <;> omega
  omega
end LKS.Plus
```

</details>

<details>
<summary>Upper51.lean</summary>

```lean
import Cap51
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}
open Nine

variable {w : Fin (k+1)}
theorem Joint48.upper51 (h : Joint48 T G K A H r u) (link : Link51 T K r j s w u)
    (a : Plain45 G H X Y) (nil : flow48 G H X = 0)
    (ez : Z=H \ X) (ef : F=X.filter fun i => degIn G X i=0) :
    146*power48 G H Z ≤ 576*Z.card+134*F.card := by
  let J := touch48 G H X
  let t := degIn G H
  let U := Z.filter fun x => 6 ≤ t x ∧ (9 ≤ t x ∨ degIn G X x=0)
  let W := Z.filter fun x => t x ≤ 5
  let B := Z.filter fun x => 9 ≤ t x
  have zh : Z ⊆ H := ez ▸ sdiff_subset
  have uz : U ⊆ Z := filter_subset _ _
  have wz : W ⊆ Z := filter_subset _ _
  have bz : B ⊆ Z := filter_subset _ _
  have bu : B ⊆ U := by
    intro i hi
    have : 9 ≤ t i := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨bz hi,by omega⟩
  have uh := uz.trans zh
  have large (i) (hi : i ∈ U) : 6 ≤ degIn G H i := (mem_filter.mp hi).2.1
  let M := U \ J
  let N := U ∩ J
  have mu : M ⊆ U := sdiff_subset
  have nu : N ⊆ U := inter_subset_left
  have nj : N ⊆ J := inter_subset_right
  have sumu : M.card+N.card=U.card := card_sdiff_add_card_inter U J
  have cost : (∑ i ∈ U, degIn G J i) = flow48 G H X := by
    unfold flow48 gate48
    rw [←ez]
  have cap : (∑ i ∈ U, degIn G F i) ≤ 2*F.card := by
    rw [sum_degIn_comm G U F]
    apply DoubleCut.cap
    intro i hi
    rw [ef] at hi
    obtain ⟨ix,z⟩ := mem_filter.mp hi
    have := degIn_sdiff_add G a.xh i
    have := (h.low48 a ix).2
    have := degIn_mono G uz i
    rw [ez] at this
    omega

  have rem (i) : degIn G Z i ≤ degIn G M i + degIn G W i + degIn G J i := by
    have dis : Disjoint M W := disjoint_left.mpr fun v vm vw => by
      have : 6 ≤ t v := large _ (mu vm)
      have : t v ≤ 5 := (mem_filter.mp vw).2
      omega
    rw [←degIn_union_of_disjoint G dis]
    apply split48
    intro v vz
    by_cases vj : v ∈ J
    · exact .inr vj
    have q : degIn G X v=0 := by
      by_contra no
      exact vj (mem_filter.mpr ⟨zh vz,Nat.pos_of_ne_zero no⟩)
    by_cases d : 6 ≤ t v
    · exact .inl (mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨vz,d,.inr q⟩,vj⟩))
    exact .inl (mem_union_right _ (mem_filter.mpr ⟨vz,by omega⟩))
  have split (i) : t i = degIn G Z i + degIn G X i := by
    rw [ez];exact (degIn_sdiff_add G a.xh i).symm
  have inside (i) (hi : i ∈ M) : degIn G X i=0 := by
    by_contra no
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨uh (mu hi),Nat.pos_of_ne_zero no⟩)
  have top (i) : t i ≤ degIn G Z i + degIn G F i + degIn G J i := by
    have sub : ∀ v ∈ X, v ∈ F ∨ v ∈ J := by
      intro v vx
      by_cases d : degIn G X v=0
      · exact .inl (ef.symm ▸ mem_filter.mpr ⟨vx,d⟩)
      exact .inr (mem_filter.mpr ⟨a.xh vx,Nat.pos_of_ne_zero d⟩)
    have := split48 G sub i
    rw [split i];omega
  have mid := h.cap51 link (mu.trans uh) (fun i hi => large _ (mu hi))
  have loss : (∑ i ∈ N, degIn G M i) ≤ flow48 G H X := by
    rw [sum_degIn_comm G N M,←cost]
    exact (sum_le_sum (fun i _ => degIn_mono G nj i)).trans (sum_le_sum_of_subset mu)
  have one : 7*(∑ i ∈ M, min (t i) 14) ≤ 7*(∑ i ∈ M, min (degIn G M i) 14) +
      7*(∑ i ∈ M, degIn G W i)+7*(∑ i ∈ M, degIn G J i) := by
    simp only [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have := rem i
    rw [split i,inside i hi]
    omega
  have ext : 7*(∑ i ∈ N, min (t i) 14) ≤ 56*N.card + 3*(∑ i ∈ N, degIn G M i) +
      7*(∑ i ∈ N, degIn G W i)+7*(∑ i ∈ N, degIn G J i)+3*(∑ i ∈ N, degIn G F i) := by
    rw [show 56*N.card=∑ _ ∈ N,56 by simp [Nat.mul_comm]]
    simp only [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    have := rem i
    have := top i
    omega
  have total (f : Fin n → ℕ) : (∑ i ∈ M, f i) + (∑ i ∈ N, f i) = ∑ i ∈ U, f i :=
    by
      have sub : N ⊆ U := inter_subset_left
      rw [show M=U \ N by ext;simp [M,N]]
      exact sum_sdiff sub
  have := total (fun i => min (t i) 14)
  have := total (degIn G W)
  have := total (degIn G J)
  have := sum_le_sum_of_subset (f:=degIn G F) nu
  have weak : (∑ i ∈ U, degIn G W i) ≤ 5*W.card := by
    rw [sum_degIn_comm G U W]
    exact DoubleCut.cap _ fun i hi => (degIn_mono G uh i).trans (mem_filter.mp hi).2
  have p1 : 17*(∑ i ∈ U, min (t i) 14) ≤ 148*U.card+85*W.card+15*F.card := by omega
  have two := sum_le_sum (s:=B) (fun i _ => top i)
  rw [sum_add_distrib,sum_add_distrib] at two
  have := sum_le_sum_of_subset (f:=degIn G J) bu
  have := sum_le_sum_of_subset (f:=degIn G F) bu
  have rect := h.thin48 (bz.trans zh) zh (fun _ hi => (mem_filter.mp hi).2)
  have l1 : power48 G H Z + 8*U.card+3*W.card ≤ 3*Z.card + (∑ i ∈ U, min (t i) 14) := by
    unfold power48
    change (∑ i ∈ Z, (min (t i) 14-5)) + _+_ ≤ _
    rw [show 8*U.card=∑ _ ∈ U,8 by simp [Nat.mul_comm],
      show 3*W.card=∑ _ ∈ W,3 by simp [Nat.mul_comm],show 3*Z.card=∑ _ ∈ Z,3 by simp [Nat.mul_comm]]
    unfold U W
    simp only [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split_ifs <;> omega
  have l2 : 2*power48 G H Z + 2*B.card + 6*W.card ≤ 6*Z.card + (∑ i ∈ B, t i) := by
    unfold power48
    change 2*(∑ i ∈ Z, (min (t i) 14-5)) + _+_ ≤ _
    rw [mul_sum,show 2*B.card=∑ _ ∈ B,2 by simp [Nat.mul_comm],
      show 6*W.card=∑ _ ∈ W,6 by simp [Nat.mul_comm],show 6*Z.card=∑ _ ∈ Z,6 by simp [Nat.mul_comm]]
    unfold B W
    simp only [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split_ifs <;> omega
  have uw : U.card+W.card ≤ Z.card := by
    have dis : Disjoint U W := disjoint_left.mpr fun v vu vw => by
      have : 6 ≤ t v := large _ vu
      have : t v ≤ 5 := (mem_filter.mp vw).2
      omega
    rw [←card_union_of_disjoint dis]
    exact card_le_card (union_subset uz wz)
  have lo : 17*power48 G H Z ≤ 63*Z.card+22*W.card+15*F.card := by omega
  omega
end LKS.Plus
```

</details>

<details>
<summary>Force51.lean</summary>

```lean
import Upper51
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}
open Nine


variable {w : Fin (k+1)}
theorem Joint48.force51 (h : Joint48 T G K A H r u) (link : Link51 T K r j s w u)
    (pos : 0 < H.card)
    (med : Hᶜ.card ≤ H.card) (high : ∀ i ∈ H, 14 ≤ G.degree i)
    (cost : (∑ i ∈ Hᶜ, ((6-degIn G H i)+(degIn G H i-7))) ≤ H.card) :
    ∃ X Y, Plain45 G H X Y ∧
      ∃ x ∈ gate48 G H X, ∃ y ∈ H, ∃ z ∈ X, G.Adj y x ∧ G.Adj y z ∧ x ≠ z := by
  obtain ⟨X,Y,a,z,i,v,e,p,ez,ei,ep,space,row,col,tot⟩ :=
    ledger48 med high cost (fun _ _ a _ hi => h.low48 a hi)
  refine ⟨X,Y,a,?_⟩
  have pos : 0 < flow48 G H X := by
    by_contra! no
    have up := h.upper51 link a (by omega) rfl rfl
    rw [←ez,←ei,←ep] at up
    have le : 10*p ≥ 3*H.card+9*i+37*z := by omega
    omega
  unfold flow48 at pos
  obtain ⟨x,xg,xp⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt pos)
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero xp)
  obtain ⟨yn,yj⟩ := mem_inter.mp hy
  obtain ⟨yh,yx⟩ := mem_filter.mp yj
  obtain ⟨z,hz⟩ := card_pos.mp yx
  obtain ⟨zn,zx⟩ := mem_inter.mp hz
  exact ⟨x,xg,y,yh,z,zx,((G.mem_neighborFinset _ _).mp yn).symm,(G.mem_neighborFinset _ _).mp zn,
    fun e => (mem_sdiff.mp (mem_filter.mp xg).1).2 (e.symm ▸ zx)⟩
end LKS.Plus
```

</details>

<details>
<summary>Present51.lean</summary>

```lean
import Force51
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}

open Nine
open Spider
variable {w : Fin (k+1)}
theorem present51 (min : Minimal.IsMinimal T G) (eq : H=Minimal.high G k)
    (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (seven : A.card=7) (ra : r ∈ A) (ua : u ∈ A)
    (rj : T.Adj r j) (js : T.Adj j s) (sw : T.Adj s w) (wu : T.Adj w u)
    (rs : r ≠ s) (jw : j ≠ w) (ne : r ≠ u) (su : s ≠ u)
    (arm : Arm T r W 4) (pair : Arm T u Q 2)
    (dis : Disjoint W Q) (out : r ∉ W ∪ Q) (out' : u ∉ W ∪ Q) :
    ∃ K, K = (univ.filter fun v => 2 ≤ T.degree v) \ (W ∪ Q) ∧ Joint48 T G K A H r u ∧
      Link51 T K r j s w u ∧ ∃ X Y, Plain45 G H X Y ∧
      ∃ x ∈ gate48 G H X, ∃ y ∈ H, ∃ z ∈ X, G.Adj y x ∧ G.Adj y z ∧ x ≠ z := by
  obtain ⟨hn,med,fail⟩ := min.1
  have median : n ≤ 2*H.card := by rwa [eq]
  have cc := card_add_card_compl H
  rw [Fintype.card_fin] at cc
  obtain ⟨_,_,ord,_,dc,_⟩ := residual47 hn ht part two bal med many fail

  have ja := (part r j rj).mp ra
  have wa := (part u w wu.symm).mp ua
  have rw' : r ≠ w := fun e => wa (e ▸ ra)
  have uj : u ≠ j := fun e => ja (e ▸ ua)
  have dw := fun h => out (mem_union_left _ h)
  have dq := fun h => out' (mem_union_right _ h)
  have ow := fun h => out' (mem_union_left _ h)
  have oq := fun h => out (mem_union_right _ h)
  have ww : w ∉ W := fun hw => ow ((mem_insert.mp (closed38 arm dw w hw u wu)).resolve_left ne.symm)
  have ss : s ∉ W := fun hs => ww ((mem_insert.mp (closed38 arm dw s hs w sw)).resolve_left rw'.symm)
  have jj : j ∉ W := fun hj => ss ((mem_insert.mp (closed38 arm dw j hj s js)).resolve_left rs.symm)
  have jq : j ∉ Q := fun hj => oq ((mem_insert.mp (closed38 pair dq j hj r rj.symm)).resolve_left ne)
  have sq : s ∉ Q := fun hs => jq ((mem_insert.mp (closed38 pair dq s hs j js.symm)).resolve_left uj.symm)
  have wq : w ∉ Q := fun hw => sq ((mem_insert.mp (closed38 pair dq w hw s sw.symm)).resolve_left su)
  have dr := twoN49 rj jj arm.info.2.2.2
  have du := twoN49 wu.symm wq pair.info.2.2.2
  have dj := twoN49 rj.symm (V:={s}) (by simpa using rs) ⟨s,by simp,js⟩
  have ds := twoN49 js.symm (V:={w}) (by simpa using jw) ⟨w,by simp,sw⟩
  have dw' := twoN49 sw.symm (V:={u}) (by simpa using su) ⟨u,by simp,wu⟩

  obtain ⟨K,kd,h,_,_⟩ := joint48 min eq ht part two bal many ra ua dr du arm pair dis out out' seven
  have link : Link51 T K r j s w u := by
    refine ⟨?_,?_,?_,rj,js,sw,wu,rs,rw',jw,ne.symm,uj,su.symm⟩ <;>
      simp [kd,jj,jq,ss,sq,ww,wq,dj,ds,dw']
  have budget := Interval.budget hn ht (H:=H) eq median part
    (D:=univ.filter fun i => 2 ≤ T.degree i) rfl fail (by omega) (s:=1) (by omega)
  rw [show A.card-1=6 by omega,show Aᶜ.card-1=7 by omega,one_mul] at budget
  have high (i) (hi : i ∈ H) : 14 ≤ G.degree i := by
    have : k ≤ G.degree i := (mem_filter.mp (eq ▸ hi : i ∈ Minimal.high G k)).2
    omega

  exact ⟨K,kd,h,link,h.force51 link (by omega) (by omega) high (by omega)⟩

end LKS.Plus
```

</details>

<details>
<summary>Third51.lean</summary>

```lean
import Present51
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}

open Nine
open Spider
variable {w : Fin (k+1)}
set_option maxHeartbeats 500000 in
theorem third51 (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (ord : k=14) (leaves : (univ.filter fun i => T.degree i = 1).card=4)
    (seven : A.card=7) (five : (A.filter fun i => 2 ≤ T.degree i).card=5)
    (ra : r ∈ A) (ua : u ∈ A) (link : Link51 T K r j s w u)
    (arm : Arm T r W 4) (pair : Arm T u Q 2)
    (dis : Disjoint W Q) (out : r ∉ W ∪ Q) (out' : u ∉ W ∪ Q)
    (kd : K = (univ.filter fun i => 2 ≤ T.degree i) \ (W ∪ Q))
    (du : 3 ≤ T.degree u) (inside : 2 ≤ degIn T K r) :
    ∃ V, Arm T r V 3 ∧ Disjoint V (insert r (insert s (insert j (W ∪ Q)))) ∧
      u ∉ V ∧ T.degree r=3 := by
  obtain ⟨jk,sk,wk,rj,js,sw,wu,rs,rw',diff,ur,uj,us⟩ := link
  have ne := ur.symm
  have jw := (mem_sdiff.mp (kd ▸ jk : j ∈ _ \ (W ∪ Q))).2
  have sq := (mem_sdiff.mp (kd ▸ sk : s ∈ _ \ (W ∪ Q))).2
  have wq := (mem_sdiff.mp (kd ▸ wk : w ∈ _ \ (W ∪ Q))).2
  let B := insert r (insert u (insert j (insert s (insert w (W ∪ Q)))))
  have rb : r ∈ B := mem_insert_self _ _
  have ub : u ∈ B := by simp [B]
  have ja := (part _ _ rj).mp ra
  have sa := (part _ _ js.symm).mpr ja
  obtain ⟨p,pr,par⟩ := parents ht r
  have pj := (par _ _ rj).resolve_left (fun e => rj.ne (pr.symm.trans e))
  have ps := (par _ _ js).resolve_left (fun e => rs (pj.symm.trans e))
  have pw := (par _ _ sw).resolve_left (fun e => diff (ps.symm.trans e))
  have pu := (par _ _ wu).resolve_left (fun e => us (pw.symm.trans e).symm)
  have ij : 0 < ((T.neighborFinset r ∩ K).erase j).card := by
    have : (T.neighborFinset r ∩ K).card ≤ ((T.neighborFinset r ∩ K).erase j).card+1 := by
      by_cases h : j ∈ T.neighborFinset r ∩ K
      · exact (card_erase_add_one h).ge
      simp [erase_eq_of_notMem h]
    change 2 ≤ (T.neighborFinset r ∩ K).card at inside
    omega
  obtain ⟨i,hi⟩ := card_pos.mp ij
  obtain ⟨ij,ni⟩ := mem_erase.mp hi
  obtain ⟨ir,ik⟩ := mem_inter.mp ni
  have ri := (T.mem_neighborFinset _ _).mp ir
  rw [kd] at ik
  obtain ⟨id,iw⟩ := mem_sdiff.mp ik
  have di : 2 ≤ T.degree i := (mem_filter.mp id).2
  have iu : i ≠ u := fun e => (part _ _ ri).mp ra (e.symm ▸ ua)

  have is' : i ≠ s := fun e => (part _ _ ri).mp ra (e.symm ▸ sa)
  have pi := (par _ _ ri).resolve_left (fun e => ri.ne (pr.symm.trans e))
  have iw' : i ≠ w := fun e => rs (pi.symm.trans ((congrArg p e).trans pw))
  have ib : i ∉ B := by simp [B,ri.ne.symm,iu,ij,iw,is',iw']
  obtain ⟨v,vw,rv⟩ := arm.info.2.2.2
  have wb : W ⊆ B := by intro i hi; simp [B,hi]
  have qb : Q ⊆ B := by intro i hi; simp [B,hi]
  have low : 3 ≤ T.degree r := by
    have sub : ({i,j,v} : Finset _) ⊆ T.neighborFinset r :=
      insert_subset ir (insert_subset ((T.mem_neighborFinset _ _).mpr rj)
        (singleton_subset_iff.mpr ((T.mem_neighborFinset _ _).mpr rv)))
    have iv : i ≠ v := fun e => ib (e.symm ▸ wb vw)
    have jv : j ≠ v := fun e => jw (mem_union_left _ (e.symm ▸ vw))
    simpa [ij,iv,jv] using card_le_card sub
  have cap := surplus39 ht (by omega)
  have dec := sum_erase_add (univ : Finset (Fin (k+1))) (fun a => T.degree a-2) (mem_univ r)
  have ur := mem_erase.mpr ⟨ne.symm,mem_univ u⟩
  have dc := sum_erase_add _ (fun a => T.degree a-2) ur
  have thin (a) (ar : a ≠ r) (au : a ≠ u) : T.degree a ≤ 2 := by
    have := single_le_sum (f:=fun v => T.degree v-2) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨au,mem_erase.mpr ⟨ar,mem_univ a⟩⟩)
    omega

  have closed (a) (ab : a ∈ B) : p a ∈ B := by
    simp only [B,mem_insert,mem_union] at ab
    rcases ab with e|e|e|e|e|v|q
    · rwa [e,pr]
    · rw [e,pu];simp [B]
    · rwa [e,pj]
    · rw [e,ps];simp [B]
    · rw [e,pw];simp [B]
    · have rn := fun h => out (mem_union_left _ h)
      exact insert_subset rb wb (up48 par arm rn (by rwa [pr]) _ v)
    have uq := fun h => out' (mem_union_right _ h)
    exact insert_subset ub qb (up48 par pair uq (by rw [pu];exact fun h => wq (mem_union_right _ h)) _ q)
  obtain ⟨V,l,iv,leg,bv,_,_⟩ := chain49 par rb ub closed thin rb ib ri
  have bc : B.card=11 := by
    simp [B,ne,rj.ne,rs,rw',out,uj,us,wu.ne.symm,out',js.ne,diff,jw,sw.ne,sq,wq,
      card_union_of_disjoint dis,arm.info.1,pair.info.1]
  have lim := card_le_univ (B ∪ V)
  rw [card_union_of_disjoint bv,bc,leg.info.1,Fintype.card_fin] at lim
  obtain ⟨c,cw,cd,ca⟩ := even47 part arm
  obtain ⟨d,dq,dd,da⟩ := even47 part pair
  obtain ⟨e,ev,ed,ea⟩ := even47 part leg
  have odd : l%2 ≠ 0 := by
    intro even
    let L := A \ A.filter (fun i => 2 ≤ T.degree i)
    have sub : ({c,d,e} : Finset _) ⊆ L := by
      have cm := ca.mpr (iff_of_true ra (by decide))
      have dm := da.mpr (iff_of_true ua (by decide))
      have em := ea.mpr (iff_of_true ra even)
      exact insert_subset (by simp [L,cm,cd]) (insert_subset (by simp [L,dm,dd])
        (singleton_subset_iff.mpr (by simp [L,em,ed])))
    have lb := card_le_card sub
    have cn : c ≠ d := fun h => Finset.disjoint_left.mp dis cw (h.symm ▸ dq)
    have ce : c ≠ e := fun h => Finset.disjoint_left.mp bv (wb cw) (h.symm ▸ ev)
    have de : d ≠ e := fun h => Finset.disjoint_left.mp bv (qb dq) (h.symm ▸ ev)
    simp [cn,ce,de,L] at lb
    have := card_sdiff_add_card_eq_card (filter_subset (fun i => 2 ≤ T.degree i) A)
    omega
  have il : 2 ≤ l := by
    have ie : i ≠ e := by rintro rfl;omega
    have z := card_le_card (insert_subset iv (singleton_subset_iff.mpr ev))
    rwa [card_pair ie,leg.info.1] at z

  have len : l=3 := by omega
  subst l
  refine ⟨V,leg,bv.symm.mono_right ?_,Finset.disjoint_left.mp bv ub,by omega⟩
  intro i hi
  simp only [mem_insert] at hi
  simp only [B,mem_insert]
  rcases hi with h|h|h|h <;> simp [h]

end LKS.Plus
```

</details>

<details>
<summary>Inner51.lean</summary>

```lean
import Present51
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}

open Nine
open Spider
variable {w : Fin (k+1)}
theorem inner51 (min : Minimal.IsMinimal T G) (eq : H=Minimal.high G k)
    (ord : k=14) (len : l=3)
    (xg : x ∈ gate48 G H X) (cut : Plain45 G H X Y)
    (yh : y ∈ H) (zx : z ∈ X) (yx : G.Adj y x) (yz : G.Adj y z) (xz : x ≠ z)
    (kd : K = (univ.filter fun i => 2 ≤ T.degree i) \ (W ∪ Q))
    (h : Joint48 T G K A H r u)
    (link : Link51 T K r j s w u)
    (arm : Arm T r W 4) (pair : Arm T u Q 2) (dis : Disjoint W Q)
    (leg : Arm T r V l) (sep : Disjoint V (insert r (insert s (insert j (W ∪ Q)))))
    (uv : u ∉ V) (dr : T.degree r=3) : False := by
  have lens : l=3 ∨ l=5 := .inl len
  have sa := (h.core.part s j link.js.symm).mpr ((h.core.part r j link.rj).mp (mem_inter.mp h.rr).2)
  obtain ⟨p,f,par,up,fr,_,safe,hi,ext,lo,size⟩ :=
    board49 h.core leg lens kd sep arm dr h.rr (mem_inter.mpr ⟨link.sk,sa⟩)
      link.jk link.rj link.js link.rs cut xg yh zx yx yz xz
  obtain ⟨rv,sep⟩ := disjoint_insert_right.mp sep
  obtain ⟨_,sep⟩ := disjoint_insert_right.mp sep
  obtain ⟨_,sep⟩ := disjoint_insert_right.mp sep
  obtain ⟨vw,vq⟩ := disjoint_union_right.mp sep
  have rk := (mem_inter.mp h.rr).1
  have uk := (mem_inter.mp h.uu).1
  have re := mem_sdiff.mpr ⟨rk,rv⟩
  have ue := mem_sdiff.mpr ⟨uk,uv⟩
  have off : Disjoint K (W ∪ Q) := kd.symm ▸ disjoint_sdiff_self_left
  obtain ⟨kw,kq⟩ := disjoint_union_right.mp off
  have root := Finset.disjoint_left.mp kw rk
  let E := K \ V
  have extra : ∃ a ∈ Q, T.Adj u a ∧ T.degree a=2 ∧ ∀ b ∈ Q, 2 ≤ T.degree b → b=a := by
    cases pair with
    | @more _ a Q _ ua da ao tail =>
      refine ⟨a,mem_insert_self _ _,ua,da,?_⟩
      intro b hb db
      rcases mem_insert.mp hb with e|bq
      · exact e
      cases tail with
      | last _ leaf => rw [mem_singleton.mp bq] at db;omega
      | more _ _ _ rest => have := rest.info.2.1;omega
  obtain ⟨a,aq,ua,da,one⟩ := extra
  have ak := Finset.disjoint_right.mp kq aq
  obtain ⟨D,g,ed,ad,cl,done,loc,gr,demand⟩ :=
    fee49 min eq ord lens xg cut.xh ue re f fr safe par up hi ext lo size (fun he => ak (mem_sdiff.mp he).1) ua da
  have guard : Disjoint D (W ∪ V) := by
    apply Finset.disjoint_left.mpr
    intro i id iw
    have ie : i ∉ E := by
      intro he
      exact (mem_union.mp iw).elim (Finset.disjoint_left.mp kw (mem_sdiff.mp he).1) (mem_sdiff.mp he).2
    have av : a ∉ V := Finset.disjoint_right.mp vq aq
    have aw : a ∉ W := Finset.disjoint_right.mp dis aq
    rcases loc i id ie with ia|ai
    · subst i;exact (mem_union.mp iw).elim aw av
    have ar : a ≠ r := fun e => ak (e.symm ▸ rk)
    rcases mem_union.mp iw with iw|iv
    · exact aw ((mem_insert.mp (closed38 arm root i iw a ai.symm)).resolve_left ar)
    exact av ((mem_insert.mp (closed38 leg rv i iv a ai.symm)).resolve_left ar)
  have full (i) (di : 2 ≤ T.degree i) : i ∈ D ∨ i ∈ W ∪ V := by
    by_cases wv : i ∈ W ∪ V
    · exact .inr wv
    obtain ⟨iw,iv⟩ := not_or.mp (mt mem_union.mpr wv)
    by_cases iq : i ∈ Q
    · exact .inl ((one i iq di).symm ▸ ad)
    exact .inl (ed (mem_sdiff.mpr ⟨kd.symm ▸ mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,di⟩,fun h => (mem_union.mp h).elim iw iq⟩,iv⟩))
  apply min.1.2.2
  apply placed49 h.core.tree eq par cl g done (ed re) arm leg vw.symm guard full
  rw [gr] at demand ⊢
  subst l
  obtain ⟨miss,spent,deg,dx,start,more⟩ := demand
  exact duo49 min eq miss (by omega) deg start (by omega)

end LKS.Plus
```

</details>

<details>
<summary>Swap51.lean</summary>

```lean
import Present51
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}

open Nine
open Spider
variable {w : Fin (k+1)}
theorem swapTip51 (h : Joint48 T G K A H r u) (link : Link51 T K r j s w u)
    (kd : K = (univ.filter fun i => 2 ≤ T.degree i) \ (W ∪ Q))
    (inside : 2 ≤ degIn T K r)
    (arm : Arm T r W 4)
    (out : r ∉ W ∪ Q)
    (kv : V = (univ.filter fun i => 2 ≤ T.degree i) \ (insert w (insert u Q) ∪ D)) :
    degIn T V s ≤ 1 := by
  obtain ⟨jk,sk,wk,rj,js,sw,wu,rs,rw',diff,ur,uj,us⟩ := link
  have part := h.core.part
  have ra := (mem_inter.mp h.rr).2
  have ja := (part r j rj).mp ra
  have sa := (part s j js.symm).mpr ja
  have wa := (part s w sw).mp sa
  have jn := mem_inter.mpr ⟨(T.mem_neighborFinset _ _).mpr rj,jk⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < ((T.neighborFinset r ∩ K).erase j).card by
    have := card_erase_add_one jn;unfold degIn at inside;omega)
  obtain ⟨ij,ni⟩ := mem_erase.mp hi
  obtain ⟨ir,ik⟩ := mem_inter.mp ni
  have ri := (T.mem_neighborFinset _ _).mp ir
  have ia := (part r i ri).mp ra
  obtain ⟨p,pr,par⟩ := parents h.core.tree r
  have pj := (par _ _ rj).resolve_left (fun e => rj.ne (pr.symm.trans e))
  have ps := (par _ _ js).resolve_left (fun e => rs (pj.symm.trans e))
  have pw := (par _ _ sw).resolve_left (fun e => diff (ps.symm.trans e))
  have pi := (par _ _ ri).resolve_left (fun e => ri.ne (pr.symm.trans e))
  have iw : i ≠ w := fun e => rs (pi.symm.trans ((congrArg p e).trans pw))
  have eq : ({i,j,w} : Finset _) = K \ A := by
    exact eq_of_subset_of_card_le (insert_subset (mem_sdiff.mpr ⟨ik,ia⟩)
      (insert_subset (mem_sdiff.mpr ⟨jk,ja⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨wk,wa⟩))))
      (by simp [h.core.three,ij,iw,diff])
  have sub : T.neighborFinset s ∩ V ⊆ {j} := by
    intro a ha
    obtain ⟨na,av⟩ := mem_inter.mp ha
    have es := (T.mem_neighborFinset _ _).mp na
    rw [kv] at av
    obtain ⟨ad,off⟩ := mem_sdiff.mp av
    have aw : a ≠ w := fun e => off (mem_union_left _ (mem_insert.mpr (.inl e)))
    have so : s ∉ W ∪ Q := (mem_sdiff.mp (kd ▸ sk : s ∈ _ \ (W ∪ Q))).2
    have no : a ∉ W ∪ Q := by
      intro e
      rcases mem_union.mp e with e|e
      · have z := (mem_insert.mp (closed38 arm (fun g => out (mem_union_left _ g)) a e s es.symm)).resolve_left rs.symm
        exact so (mem_union_left _ z)
      exact off (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem e)))
    have c : a ∈ K \ A := mem_sdiff.mpr ⟨kd.symm ▸ mem_sdiff.mpr ⟨ad,no⟩,(part _ _ es).mp sa⟩
    rw [←eq] at c
    rcases mem_insert.mp c with e|e
    · subst a
      exact ((par _ _ es).elim (fun e => ij (ps.symm.trans e).symm) (fun e => rs (pi.symm.trans e))).elim
    exact mem_singleton.mpr ((mem_insert.mp e).resolve_right (fun e => aw (mem_singleton.mp e)))
  exact (card_le_card sub).trans (by simp)

end LKS.Plus
```

</details>

<details>
<summary>Reroot51.lean</summary>

```lean
import Swap51
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}

open Nine
open Spider
variable {w : Fin (k+1)}
theorem reroot51 (min : Minimal.IsMinimal T G) (eq : H=Minimal.high G k)
    (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (seven : A.card=7) (ra : r ∈ A)
    (rj : T.Adj r j) (js : T.Adj j s) (sw : T.Adj s w) (wu : T.Adj w u)
    (rs : r ≠ s) (su : s ≠ u)
    (arm : Arm T r W 4) (pair : Arm T u Q 2)
    (dis : Disjoint W Q) (out : r ∉ W ∪ Q) (out' : u ∉ W ∪ Q)
    (kd : K = (univ.filter fun i => 2 ≤ T.degree i) \ (W ∪ Q))
    (h : Joint48 T G K A H r u) (link : Link51 T K r j s w u)
    (inside : 2 ≤ degIn T K r) (small : T.degree u ≤ 2) : False := by
  have sa := (part _ _ js.symm).mpr ((part _ _ rj).mp ra)
  have off : Disjoint K (W ∪ Q) := kd.symm ▸ disjoint_sdiff_self_left
  have ww := Finset.disjoint_left.mp off link.wk
  have ss := Finset.disjoint_left.mp off link.sk
  have jj := Finset.disjoint_left.mp off link.jk
  have wq : w ∉ Q := fun h => ww (mem_union_right _ h)
  have uq : u ∉ Q := fun h => out' (mem_union_right _ h)
  have du := twoN49 wu.symm wq pair.info.2.2.2
  have dw := twoN49 sw.symm (V:={u}) (by simpa using su) ⟨u,by simp,wu⟩
  have wide : Arm T s (insert w (insert u Q)) 4 :=
    .more sw (le_antisymm (two w ((part _ _ sw).mp sa)) dw) (by simp [wu.ne,wq])
      (.more wu (le_antisymm small du) uq pair)
  have cut : ∃ i ∈ W, ∃ a ∈ W, ∃ D ⊆ W, T.Adj r i ∧ T.Adj i a ∧ a ∉ D ∧ Arm T a D 2 := by
    cases arm with
    | @more _ i _ _ ri _ _ tail =>
      cases tail with
      | @more _ a D _ ia _ ao short =>
        exact ⟨i,mem_insert_self _ _,a,mem_insert_of_mem (mem_insert_self _ _),D,
          (subset_insert _ _).trans (subset_insert _ _),ri,ia,ao,short⟩
  obtain ⟨i,iw,a,aw,D,sub,ri,ia,ao,short⟩ := cut
  have aa := (part _ _ ia.symm).mpr ((part _ _ ri).mp ra)
  have nw (i) (hi : i ∉ W ∪ Q) : i ∉ W := fun e => hi (mem_union_left _ e)
  have ni : j ≠ i := fun e => nw _ jj (e.symm ▸ iw)
  have na : s ≠ a := fun e => nw _ ss (e.symm ▸ aw)
  have ar : r ≠ a := fun e => nw _ out (e.symm ▸ aw)
  have sep : Disjoint (insert w (insert u Q)) D := disjoint_insert_left.mpr
    ⟨fun e => nw _ ww (sub e),disjoint_insert_left.mpr
      ⟨fun e => nw _ out' (sub e),dis.symm.mono_right sub⟩⟩
  have so : s ∉ insert w (insert u Q) ∪ D := by
    have sq : s ∉ Q := fun e => ss (mem_union_right _ e)
    have sd : s ∉ D := fun e => nw _ ss (sub e)
    simp [sw.ne,su,sq,sd]
  have ao' : a ∉ insert w (insert u Q) ∪ D := by
    have aq := Finset.disjoint_left.mp dis aw
    have aw' : a ≠ w := fun e => nw _ ww (e ▸ aw)
    have au : a ≠ u := fun e => nw _ out' (e ▸ aw)
    simp [aw',au,aq,ao]
  obtain ⟨V,kv,joint,_,X,Y,c,x,xg,y,yh,z,zx,yx,yz,_⟩ :=
    present51 min eq ht part two bal many seven sa aa js.symm rj.symm ri ia rs.symm ni na ar
      wide short sep so ao'
  exact joint.tip48 na (swapTip51 h link kd inside arm out kv) c xg yh zx yx yz

end LKS.Plus
```

</details>

<details>
<summary>Final51.lean</summary>

```lean
import Inner51
import Third51
import Reroot51
open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Plus
variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K A Q : Finset (Fin (k+1))} {H X Y : Finset (Fin n)}
variable {r j s : Fin (k+1)} {R : ℕ} {x y z : Fin n}
variable {U V D W : Finset (Fin (k+1))} {i t a b : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ}

variable {o u : Fin (k+1)} {F S Z : Finset (Fin n)}

open Nine
open Spider
variable {w : Fin (k+1)}
/-- P260. Four edges separate the roots of the arms of lengths four and two.
No upper bound on the order of the host and no restriction on either root degree. -/
theorem distanceFour51 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (seven : A.card=7) (ra : r ∈ A) (ua : u ∈ A)
    (rj : T.Adj r j) (js : T.Adj j s) (sw : T.Adj s w) (wu : T.Adj w u)
    (rs : r ≠ s) (jw : j ≠ w) (ne : r ≠ u) (su : s ≠ u)
    (arm : Arm T r W 4) (pair : Arm T u Q 2)
    (dis : Disjoint W Q) (out : r ∉ W ∪ Q) (out' : u ∉ W ∪ Q) : Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨_,_,ord,leaves,_,_,five,_⟩ := residual47 hn ht part two bal med many fail
  obtain ⟨m,J,dec,_,min⟩ := Minimal.exists_minimal (T:=T) (G:=G) ⟨hn,med,fail⟩
  obtain ⟨K,kd,h,link,X,Y,c,x,xg,y,yh,z,zx,yx,yz,xz⟩ :=
    present51 min (H:=Minimal.high J k) rfl ht part two bal many seven ra ua rj js sw wu rs jw ne su
      arm pair dis out out'
  by_cases tip : degIn T K r ≤ 1
  · exact h.tip48 ne tip c xg yh zx yx yz
  by_cases small : T.degree u ≤ 2
  · exact reroot51 min rfl ht part two bal many seven ra rj js sw wu rs su arm pair dis
      out out' kd h link (by omega) small
  obtain ⟨V,leg,sep,uv,dr⟩ :=
    third51 ht part (by omega) (by omega) seven five ra ua link arm pair dis out out' kd (by omega) (by omega)
  exact inner51 min rfl (by omega) rfl xg c yh zx yx yz xz kd h link arm pair dis leg sep uv dr

end LKS.Plus
```

</details>

<details>
<summary>Audit51.lean</summary>

```lean
import Final51
#print axioms LKS.StarCount.marked51
#print axioms LKS.Plus.Joint48.path51
#print axioms LKS.Plus.trim51
#print axioms LKS.Plus.Joint48.cap51
#print axioms LKS.Plus.Joint48.upper51
#print axioms LKS.Plus.Joint48.force51
#print axioms LKS.Plus.present51
#print axioms LKS.Plus.third51
#print axioms LKS.Plus.inner51
#print axioms LKS.Plus.swapTip51
#print axioms LKS.Plus.reroot51
#print axioms LKS.Plus.distanceFour51
```

</details>

## Local audit

```text
'LKS.StarCount.marked51' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.Joint48.path51' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.trim51' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.Joint48.cap51' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.Joint48.upper51' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.Joint48.force51' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.present51' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.third51' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.inner51' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.swapTip51' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.reroot51' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Plus.distanceFour51' depends on axioms: [propext, Classical.choice, Quot.sound]
```
