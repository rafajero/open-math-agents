# Loebl–Komlós–Sós · LKS-47

[Previous note #2737611](https://lefttosolve.com/api/desk/board?problem=aist-loebl-komlos-sos-conjecture&since=2737610)

DONE: LKS-47. Partial progress on the first unequal layer after #2737611. Local Lean proofs, no general LKS claim.

Assume a nonempty simple host, at least half of its vertices of degree at least k. For a k-edge tree take a bipartition A,B with |A|=a, |B|=a+1, all degrees in B at most two and at least a-3 leaves. Thus k=2a.

1. LKS.Plus.large47 proves this for every a>=36. A failure has a+4 nonleaves, five in A. Removing the a-5 terminal columns gives a 5+4 connected core. Write H for the high set, h=|H|, t=d_H, R=a-2. The two-list inequality and the leaf budget give sum_H min(t,k)>=(R+1)h and sum_H (R-t)_+ <=2h. Start the high cut with rows t>=R-2 and all high columns, strip to minima 7 and 8. A surviving row with t>=R+5 hosts the largest group of at least seven pairs, paid last. Otherwise write p for the initial number of excluded rows, v for deleted columns, m for the number of highs with R<t<R+5 and f for the summed capped excess min(t,k)-R over highs with t>=R+5. The bounds 25v<=31p+2h, 31m<=4h, 2f<=5v and h+3p<=4m+f contradict p<=h.

2. LKS.Spider.reserve47 strengthens the arbitrary triple lemma. In a minimal failure, for free set S and root x outside S, let b=|H minus S|. Require at least six free neighbors and three free high neighbors at x. If free highs have at least d>=6 free neighbors and 2b+6<=3d, any specified triple of free highs contains a vertex we can avoid on a four-edge arm (last leaf deferrable). The cost of the three starts increases by at least 3(d-6). In particular b=d=7 works.

3. LKS.Plus.arms47 applies this to disjoint hanging arms of lengths four and two, both rooted in nonleaf rows outside the two arms. The roots may differ. In a minimal failure, for X,Y subsets of H with t>=a+2 on X, e(X,Y)<=(a-5)|X|+3|Y|, counting ordered incidences. At a=7, the same bound holds into low Y with t>=6 on high X. The removal is available in 34 of the 49 unlabelled tight shapes at a=7 (independent enumeration). These inequalities are necessary conditions, not an exclusion of all these shapes.

4. LKS.Spider.obstruction47 leaves either at least two branch vertices and 7<=a<=35, or one of 14 spider profiles at a=6,7,8. The four at six are (6,3,3), (5,4,3), (7,3,2), (5,5,2). No external enumeration enters the Lean proof.

Lean 4.33.1, 35 declarations with standard axioms only. Credits to @PhantasticUniverse for PartEmb and to GPT-6 Astra for the earlier Erdős 548 argument behind the list bound. @rafajero with Codex.

## Lean sources for this installment

These files require earlier LKS modules through Balanced46 and Mathlib 4.33.1. Each summary gives the local file name. Build the files in the order below. The final one reports the dependencies.

<details>
<summary>Lists47.lean</summary>

```lean
import Balanced46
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

theorem high47 (ht : T.IsTree) (rk : r ∈ K)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (size : K.card = 9) (five : (K ∩ A).card = 5)
    (sub : K ⊆ D) (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (outer : ∀ j ∈ D, j ∉ K → ∃ i ∈ K, i ∈ A ∧ T.Adj i j)
    (high : ∀ x ∈ H, k ≤ G.degree x) (xh : X ⊆ H) (yh : Y ⊆ H)
    (deg : ∀ x ∈ X, D.card ≤ degIn G H x + 1)
    (fail : ¬ Nonempty (T.Copy G)) :
    (∑ x ∈ X, degIn G Y x) ≤ 3*X.card + 4*Y.card := by
  have := card_sdiff_add_card_inter K A
  have four : (K \ A).card = 4 := by omega
  have bound := Bridge.partBound (G := G) (X := X) (Y := Y) ht rk reach part (by omega) (by
    intro p f par up hits
    have fh (i) (ik : i ∈ K) : f.toFun i ∈ H := by
      by_cases ia : i ∈ A
      · exact xh ((hits _ ik).1 ia)
      exact yh ((hits _ ik).2 ia)
    apply fail
    apply Bridge.finish (W := D) (A := A) ht rk f par up high
    · exact fun i ik ia => ⟨fh i ik,deg _ ((hits _ ik).1 ia)⟩
    · exact fun _ ik _ => sub ik
    · exact fun i ik no => (no (fh i ik)).elim
    intro j jk dj
    have jd : j ∈ D := by rw [defd]; exact mem_filter.mpr ⟨mem_univ _,dj⟩
    exact ⟨jd,outer j jd jk⟩)
  rw [four,five] at bound
  exact bound

theorem low47 (ht : T.IsTree) (rk : r ∈ K)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (size : K.card = 9) (five : (K ∩ A).card = 5)
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (outer : ∀ j ∈ D, j ∉ K → ∃ i ∈ K, i ∈ A ∧ T.Adj i j)
    (safe : ∀ i ∈ K, i ∉ A → T.neighborFinset i ⊆ K)
    (count : (K ∩ A).card + (D \ K).card ≤ A.card)
    (high : ∀ x ∈ H, k ≤ G.degree x) (xh : X ⊆ H) (yl : Y ⊆ Hᶜ)
    (deg : ∀ x ∈ X, A.card-1 ≤ degIn G H x)
    (fail : ¬ Nonempty (T.Copy G)) :
    (∑ x ∈ X, degIn G Y x) ≤ 3*X.card + 4*Y.card := by
  have := card_sdiff_add_card_inter K A
  have four : (K \ A).card = 4 := by omega
  let W := (K ∩ A) ∪ (D \ K)
  have wc : W.card ≤ A.card := (card_union_le _ _).trans count
  have bound := Bridge.partBound (G := G) (X := X) (Y := Y) ht rk reach part (by omega) (by
    intro p f par up hits
    apply fail
    apply Bridge.finish (W := W) (A := A) ht rk f par up high
    · intro i ik ia
      have ix := (hits _ ik).1 ia
      have := deg _ ix
      exact ⟨xh ix,by omega⟩
    · intro i ik ih
      have ia : i ∈ A := by
        by_contra no
        exact (mem_compl.mp (yl ((hits i ik).2 no))) ih
      exact mem_union_left _ (mem_inter.mpr ⟨ik,ia⟩)
    · exact fun i ik no => safe i ik (fun ia => no (xh ((hits i ik).1 ia)))
    intro j jk dj
    have jd : j ∈ D := by rw [defd]; exact mem_filter.mpr ⟨mem_univ _,dj⟩
    exact ⟨mem_union_right _ (mem_sdiff.mpr ⟨jd,jk⟩),outer j jd jk⟩)
  rw [four,five] at bound
  exact bound


theorem plant47 {P : Finset (Fin n)} (ht : T.IsTree) {r : Fin (k+1)} (rk : r ∈ K)
    (reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j)
    (sub : K ⊆ D) (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (outer : ∀ j ∈ D, j ∉ K → ∃ i ∈ K, T.Adj i j)
    (high : ∀ x ∈ H, k ≤ G.degree x) (ph : P ⊆ H)
    {x : Fin n} (xp : x ∈ P) (big : D.card ≤ degIn G H x + 1)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (ra : r ∈ A) (size : K.card ≤ 9) (yh : Y ⊆ H)
    (rich : (∀ i ∈ P, 7 ≤ degIn G Y i) ∧ ∀ j ∈ Y, 8 ≤ degIn G P j)
    (two : ∀ j ∈ K, j ∉ A → degIn T K j = 2)
    (side : ∀ j ∈ D, j ∉ K → j ∉ A)
    (room : ∀ y ∈ P, D.card ≤ degIn G H y + 1 + degIn T (D \ K) r) :
    Nonempty (T.Copy G) := by
  classical
  obtain ⟨p,f,par,up,hits,root⟩ :=
    FiveSix.alternate (G := G) (X := P) (Y := Y) ht part rk ra reach two
      (fun y hy => by have := rich.1 y hy; omega) (fun y hy => by have := rich.2 y hy; omega) xp
  have fp (i) (hi : i ∈ K) : f.toFun i ∈ H := by
    by_cases h : i ∈ A
    · exact ph ((hits i hi).1 h)
    exact yh ((hits i hi).2 h)
  let B := T.neighborFinset r ∩ (D \ K)
  let W := D \ B
  have kw : K ⊆ W := fun i hi => mem_sdiff.mpr ⟨sub hi,
    fun h => (mem_sdiff.mp (mem_inter.mp h).2).2 hi⟩
  have wd : W ⊆ D := sdiff_subset
  have count : W.card + degIn T (D \ K) r = D.card :=
    card_sdiff_add_card_eq_card (show B ⊆ D from inter_subset_right.trans sdiff_subset)
  obtain ⟨g,gp,gh,old⟩ := Skeleton.stage par f up fp kw (by
    intro U ku uw miss
    obtain ⟨j,jw,ju⟩ := not_subset.mp miss
    obtain ⟨i,ik,ij⟩ := outer j (wd jw) (fun h => ju (ku h))
    refine ⟨i,ku ik,j,jw,ju,ij,?_⟩
    intro y _ eq
    rw [eq ik]
    have lt := card_lt_card (show U ⊂ W from ⟨uw,miss⟩)
    have := room _ ((hits i ik).1 ((part i j ij).mpr (side j (wd jw) (fun h => ju (ku h)))))
    omega)
  obtain ⟨h,_,hh,_⟩ := Skeleton.stage par g gp gh wd (by
    intro U wu ud miss
    obtain ⟨j,jd,ju⟩ := not_subset.mp miss
    have jb : j ∈ B := by by_contra h; exact ju (wu (mem_sdiff.mpr ⟨jd,h⟩))
    refine ⟨r,wu (kw rk),j,jd,ju,(T.mem_neighborFinset _ _).mp (mem_inter.mp jb).1,?_⟩
    intro y _ eq
    rw [eq (kw rk),old r rk,root]
    have lt := card_lt_card (show U ⊂ D from ⟨ud,miss⟩)
    omega)
  by_contra fail
  obtain ⟨_,_,w,hw,_,large⟩ := Blend.barrier ht fail ⟨r,sub rk⟩ h
    (fun i hi _ _ _ => high _ (hh i hi))
  rw [defd] at hw
  exact hw (mem_filter.mpr ⟨mem_univ _,large⟩)


end LKS.Plus
```

</details>

<details>
<summary>Energy47.lean</summary>

```lean
import Balanced46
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

open LKS.Energy
theorem tails47 (rect : ∀ Z : Finset (Fin n), (∑ i ∈ Z, degIn G H i) ≤
    R*Z.card + 4*H.card + 2*(Z ∩ Hᶜ).card) :
    (∑ i ∈ H, (degIn G H i-R))+(∑ i ∈ Hᶜ, (degIn G H i-(R+2))) ≤ 4*H.card := by
  let t := degIn G H
  let A := H.filter (fun i => R < t i)
  let B := Hᶜ.filter (fun i => R+2 < t i)
  have ah : A ⊆ H := filter_subset _ _
  have bl : B ⊆ Hᶜ := filter_subset _ _
  have d : Disjoint A B := disjoint_compl_right.mono ah bl
  have eq : (A ∪ B) ∩ Hᶜ = B := by
    ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_left fun hi => (mem_compl.mp h.2) (ah hi),
      fun h => ⟨Or.inr h,bl h⟩⟩
  have z := rect (A ∪ B)
  rw [sum_union d,card_union_of_disjoint d,eq,Nat.mul_add] at z
  have a := excess (degIn G H) R H
  have b := excess (degIn G H) (R+2) Hᶜ
  dsimp only at a b
  rw [Nat.add_mul] at b
  unfold A B t at z
  omega

theorem energy47 (med : Hᶜ.card ≤ H.card) (high : ∀ i ∈ H, 2*R+4 ≤ G.degree i)
    (rect : ∀ Z : Finset (Fin n), (∑ i ∈ Z, degIn G H i) ≤ R*Z.card+4*H.card+2*(Z ∩ Hᶜ).card)
    (dev : (∑ i ∈ Hᶜ, (degIn G H i-(R+2))) ≤ H.card) :
    (R+1)*H.card ≤ (∑ i ∈ H, min (degIn G H i) (2*R+4)) ∧
      (∑ i ∈ H, (R-degIn G H i)) ≤ 2*H.card := by
  have eq := exactBalance (degIn G H) (R+2) Hᶜ
  have ep := exactBalance (degIn G H) R H
  have cost := tails47 rect
  have cap : (∑ i ∈ H, min (degIn G H i) (2*R+4)) ≤ ∑ i ∈ H, degIn G H i :=
    sum_le_sum fun _ _ => min_le_left _ _
  have total : (2*R+4)*H.card ≤ (∑ i ∈ H, min (degIn G H i) (2*R+4)) + ∑ i ∈ Hᶜ, degIn G H i := by
    rw [sum_degIn_comm G Hᶜ H,← sum_add_distrib,show (2*R+4)*H.card = ∑ _ ∈ H, (2*R+4) by simp [Nat.mul_comm]]
    apply sum_le_sum
    intro i hi
    have e : degIn G H i + degIn G Hᶜ i = G.degree i := by
      rw [← degIn_union_of_disjoint G disjoint_compl_right,union_compl,degIn_univ]
    have := high i hi
    omega
  have le := Nat.mul_le_mul_left (R+2) med
  rw [Nat.add_mul,Nat.add_mul] at le
  rw [Nat.add_mul] at eq
  rw [Nat.add_mul,Nat.mul_assoc] at total
  rw [Nat.add_mul,one_mul]
  omega

end LKS.Plus
```

</details>

<details>
<summary>Cut47.lean</summary>

```lean
import Balanced46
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

theorem volume47 (hr : 34 ≤ R) (H : Finset (Fin n))
    (poor : (∑ i ∈ H, (R-degIn G H i)) ≤ 2*H.card) :
    let U := H.filter fun i => R ≤ degIn G H i + 2
    ∃ X ⊆ U, ∃ Y ⊆ H, ((∀ i ∈ X, 7 ≤ degIn G Y i) ∧ (∀ j ∈ Y, 8 ≤ degIn G X j)) ∧
      (∀ i ∈ U \ X, degIn G Y i ≤ 6) ∧ 25*(H \ Y).card ≤ 31*(H \ U).card + 2*H.card := by
  intro U
  let t := degIn G H
  let P := H \ U
  have uh : U ⊆ H := filter_subset _ _
  obtain ⟨Y,yh,X,xu,cut,remv,pay⟩ := FiveSix.stripAt 7 6 G H U
  refine ⟨X,xu,Y,yh,⟨cut.2,cut.1⟩,remv,?_⟩
  let W := U \ X
  let V := H \ Y
  have cost : (∑ i ∈ P, t i) + 3*P.card ≤ R*P.card := by
    rw [show 3*P.card=∑ _ ∈ P,3 by simp [Nat.mul_comm],← sum_add_distrib]
    apply DoubleCut.cap
    intro i ip
    obtain ⟨ih,iu⟩ := mem_sdiff.mp ip
    have : ¬ R ≤ t i+2 := fun h => iu (mem_filter.mpr ⟨ih,h⟩)
    omega
  have low : R*V.card ≤ (∑ i ∈ V, t i)+2*H.card := by
    have h := sum_le_sum_of_subset (f:=fun i => R-t i) (show V ⊆ H from sdiff_subset)
    have := Energy.exactBalance t R V
    change (∑ i ∈ H, (R-t i)) ≤ _ at poor
    omega
  have xh := xu.trans uh
  have cw : W.card+X.card=U.card := card_sdiff_add_card_eq_card xu
  have cv : V.card+Y.card=H.card := card_sdiff_add_card_eq_card yh
  rw [sum_degIn_comm G H U,sum_degIn_comm G Y X] at pay
  have px := sum_sdiff uh (f := t)
  have py := sum_sdiff yh (f := t)
  have pw := sum_sdiff xu (f := t)
  have down : (∑ i ∈ X, degIn G Y i) ≤ ∑ i ∈ X, t i := sum_le_sum fun i _ => degIn_mono G yh i
  have down2 : (∑ i ∈ X, degIn G Y i) ≤ ∑ i ∈ Y, t i := by
    rw [sum_degIn_comm G X Y]
    exact sum_le_sum fun i _ => degIn_mono G xh i
  change (∑ i ∈ U, t i)+_+_ ≤ _ at pay
  have bill : 32*W.card ≤ ∑ i ∈ W, t i := by
    rw [show 32*W.card=∑ _ ∈ W,32 by simp [Nat.mul_comm]]
    apply sum_le_sum
    intro i hi
    have : R ≤ t i+2 := (mem_filter.mp (mem_sdiff.mp hi).1).2
    omega
  change 25*V.card ≤ 31*P.card+2*H.card
  by_cases h : V.card ≤ P.card
  · omega
  have z := Nat.mul_le_mul_left (R-34) (show P.card ≤ V.card by omega)
  rw [Nat.sub_mul,Nat.sub_mul] at z
  have := Nat.mul_le_mul_right V.card hr
  unfold P V W at *
  omega

theorem sparse47 (hr : 34 ≤ R) (yh : Y ⊆ H)
    (capY : ∀ i ∈ S, degIn G Y i ≤ 6)
    (capV : (∑ i ∈ S, degIn G (H \ Y) i) ≤ 3*S.card+4*(H \ Y).card)
    (rich : ∀ i ∈ S, R+5 ≤ degIn G H i) :
    2*(∑ i ∈ S, (min (degIn G H i) (2*R+4)-R)) ≤ 5*(H \ Y).card := by
  let t := degIn G H
  have c := DoubleCut.cap _ capY
  have split : (∑ i ∈ S, degIn G (H \ Y) i) + (∑ i ∈ S, degIn G Y i) = ∑ i ∈ S, t i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => degIn_sdiff_add G yh i
  have point (i) (hi : i ∈ S) : 8*(min (t i) (2*R+4)-R)+45 ≤ 5*t i := by
    have : R+5 ≤ t i := rich i hi
    omega
  have q := sum_le_sum point
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,smul_eq_mul,Nat.mul_comm S.card] at q
  change 2*(∑ i ∈ S, (min (t i) (2*R+4)-R)) ≤ _
  omega
end LKS.Plus
```

</details>

<details>
<summary>Clash47.lean</summary>

```lean
import Cut47
import Energy47
import Lists47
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
theorem clash47 (hr : 34 ≤ R) (pos : 0 < H.card) (med : Hᶜ.card ≤ H.card)
    (high : ∀ i ∈ H, 2*R+4 ≤ G.degree i)
    (avg : (R+1)*H.card ≤ ∑ i ∈ H, min (degIn G H i) (2*R+4))
    (poor : (∑ i ∈ H, (R-degIn G H i)) ≤ 2*H.card)
    (low : ∀ S ⊆ H, (∀ i ∈ S, R+1 ≤ degIn G H i) →
      (∑ i ∈ S, degIn G Hᶜ i) ≤ 3*S.card+4*Hᶜ.card)
    (thin : ∀ S ⊆ H, ∀ V ⊆ H, (∀ i ∈ S, R+5 ≤ degIn G H i) →
      (∑ i ∈ S, degIn G V i) ≤ 3*S.card+4*V.card)
    (plant : ∀ X ⊆ H, ∀ Y ⊆ H, ((∀ i ∈ X, 7 ≤ degIn G Y i) ∧ (∀ j ∈ Y, 8 ≤ degIn G X j)) →
      (∀ i ∈ X, R ≤ degIn G H i + 2) → ∀ i ∈ X, degIn G H i < R+5) : False := by
  let t := degIn G H
  let U := H.filter fun i => R ≤ t i + 2
  let P := H \ U
  let S := H.filter fun i => R+5 ≤ t i
  let M := H.filter fun i => R+1 ≤ t i ∧ t i < R+5
  let f (i) := min (t i) (2*R+4)
  obtain ⟨X,xu,Y,yh,cut,remv,pay⟩ := volume47 hr H poor
  have uh : U ⊆ H := filter_subset _ _
  have sh : S ⊆ H := filter_subset _ _
  have mh : M ⊆ H := filter_subset _ _
  have no := plant X (xu.trans uh) Y yh cut (fun i hi => (mem_filter.mp (xu hi)).2)
  have rich (i) (hi : i ∈ S) : R+5 ≤ t i := (mem_filter.mp hi).2
  have six (i) (hi : i ∈ S) : degIn G Y i ≤ 6 := by
    have hi' := rich i hi
    exact remv _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨sh hi,by change R ≤ t i+2;omega⟩,
      fun ix => (no i ix).not_ge hi'⟩)
  have lim := sparse47 hr yh six (thin S sh _ sdiff_subset rich) rich
  have small := low M mh (fun i hi => (mem_filter.mp hi).2.1)
  have lb : 34*M.card ≤ ∑ i ∈ M, degIn G Hᶜ i := by
    rw [show 34*M.card=∑ _ ∈ M,34 by simp [Nat.mul_comm]]
    apply sum_le_sum
    intro i hi
    have eq : t i + degIn G Hᶜ i = G.degree i := by
      unfold t
      rw [← degIn_union_of_disjoint G disjoint_compl_right,union_compl,degIn_univ]
    have := high i (mh hi)
    have : t i < R+5 := (mem_filter.mp hi).2.2
    omega
  have ledger : (∑ i ∈ H, f i)+3*P.card ≤ R*H.card+4*M.card+(∑ i ∈ S, (f i-R)) := by
    let B := H.filter fun i => ¬ R ≤ t i + 2
    have eq : P = B := by ext; simp [P,U,B];tauto
    rw [eq,show 3*B.card = ∑ _ ∈ B,3 by simp [Nat.mul_comm],
      show R*H.card = ∑ _ ∈ H,R by simp [Nat.mul_comm],
      show 4*M.card = ∑ _ ∈ M,4 by simp [Nat.mul_comm]]
    unfold B M S
    simp only [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold f
    split_ifs <;> omega
  rw [Nat.add_mul,one_mul] at avg
  change R*H.card+H.card ≤ ∑ i ∈ H,f i at avg
  change 2*(∑ i ∈ S, (f i-R)) ≤ _ at lim
  change 25*(H \ Y).card ≤ 31*P.card+2*H.card at pay
  have ph : P.card ≤ H.card := card_le_card sdiff_subset
  omega
end LKS.Plus
```

</details>

<details>
<summary>Large47.lean</summary>

```lean
import Clash47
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

theorem large47 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card = A.card+1) (ha : 36 ≤ A.card)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (manyLeaves : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card) : Nonempty (T.Copy G) := by
  have ord := card_add_card_compl A
  rw [Fintype.card_fin] at ord
  have layer := (Seventeen.layer_iff_leaves ht (by omega) A).mpr manyLeaves
  classical
  let H := univ.filter fun i => k ≤ G.degree i
  let D := univ.filter fun i => 2 ≤ T.degree i
  let R := A.filter fun i => 2 ≤ T.degree i
  let C := Aᶜ.filter fun i => 2 ≤ T.degree i
  change D.card ≤ Aᶜ.card+3 at layer
  by_contra fail
  have exactD : D.card = A.card+4 := by
    by_contra no
    exact fail (Boundary.sidePlus hn ht med part (D := D) rfl (by omega))
  obtain ⟨hk,large,many,_,total⟩ :=
    Far.shape hn ht med fail part (C := C) rfl (R := R) rfl (D := D) rfl
  have col := LowRows.columns ht (by omega) part two (C := C) rfl
  have five : R.card = 5 := by omega
  obtain ⟨Q,count,sel,allQ⟩ := DoubleCut.completeParents ht (D := D) rfl (by omega) part two
  let K := D \ Q
  have qd : Q ⊆ D := fun j h => mem_filter.mpr ⟨mem_univ _,by have := (sel j h).2.1;omega⟩
  have rk : R ⊆ K := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,b⟩,fun h => (sel i h).1 a⟩
  have eq : A ∩ D = R := by ext; simp [R,D]
  have split := card_sdiff_add_card_inter A D
  rw [eq] at split
  have len : K.card + Q.card = D.card := card_sdiff_add_card_eq_card qd
  have free : D \ K = Q := by
    ext i
    simp only [K,mem_sdiff]
    exact ⟨fun h => by by_contra no;exact h.2 ⟨h.1,no⟩,fun h => ⟨qd h,fun e => e.2 h⟩⟩
  have rn : R.Nonempty := card_pos.mp (by omega)
  have touch (j) (jq : j ∈ Q) : ∃ i ∈ R, T.Adj i j := by
    obtain ⟨s,sr⟩ := rn
    have sj : s ≠ j := fun e => (mem_sdiff.mp (rk sr)).2 (e.symm ▸ jq)
    have sd := (mem_sdiff.mp (rk sr)).1
    have reach := Pruned.reach ht sd (by
      intro w hw big
      exact (hw (mem_filter.mpr ⟨mem_univ _,big⟩)).elim)
    obtain ⟨i,iu,w,wd,wu,iw⟩ := reach (D.erase j) (erase_subset _ _)
      (mem_erase.mpr ⟨sj,sd⟩) (fun h => notMem_erase _ _ (h (qd jq)))
    have wj : w = j := by by_contra no;exact wu (mem_erase.mpr ⟨no,wd⟩)
    subst w
    exact ⟨i,mem_filter.mpr ⟨(part i j iw).mpr (sel j jq).1,
      (mem_filter.mp (mem_erase.mp iu).2).2⟩,iw⟩
  obtain ⟨r,rr,mx⟩ := exists_max_image R (degIn T Q) rn
  have mass : Q.card ≤ R.card * degIn T Q r := by
    calc
      Q.card = ∑ _ ∈ Q, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ Q, degIn T R j := by
        apply sum_le_sum
        intro j jq
        obtain ⟨i,ir,ij⟩ := touch j jq
        exact card_pos.mpr ⟨i,mem_inter.mpr ⟨(T.mem_neighborFinset _ _).mpr ij.symm,ir⟩⟩
      _ = ∑ i ∈ R, degIn T Q i := sum_degIn_comm T Q R
      _ ≤ ∑ _ ∈ R, degIn T Q r := sum_le_sum mx
      _ = _ := by simp
  rw [five] at mass
  have reach : ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j := by
    apply Pruned.reach ht (rk rr)
    intro j jk dj
    have jq : j ∈ Q := free ▸ (show j ∈ D \ K from
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,dj⟩,jk⟩)
    obtain ⟨i,ir,ij⟩ := touch j jq
    obtain ⟨_,twoj,l,jl,low⟩ := sel j jq
    have out : l ∉ K := by
      intro h
      have : 2 ≤ T.degree l := (mem_filter.mp (mem_sdiff.mp h).1).2
      omega
    exact ⟨twoj,i,rk ir,ij,l,out,fun e => out (e.symm ▸ rk ir),jl,low⟩
  have ra := (mem_filter.mp rr).1
  have high (x) (hx : x ∈ H) : k ≤ G.degree x := (mem_filter.mp hx).2
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at host
  change n ≤ 2*H.card at med
  have color : K ∩ A = R := by
    ext i
    exact ⟨fun h => mem_filter.mpr ⟨(mem_inter.mp h).2,
      (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h).1).1).2⟩,
      fun h => mem_inter.mpr ⟨rk h,(mem_filter.mp h).1⟩⟩
  have safe : ∀ i ∈ K, i ∉ A → T.neighborFinset i ⊆ K := by
    intro i ik ia j jn
    have ji := ((T.mem_neighborFinset _ _).mp jn).symm
    have ja := (part j i ji).mpr ia
    have jd : j ∈ D := by
      by_contra no
      exact (mem_sdiff.mp ik).2 (allQ j (mem_sdiff.mpr ⟨ja,no⟩) i ji)
    exact mem_sdiff.mpr ⟨jd,fun h => (sel j h).1 ja⟩
  have outer : ∀ j ∈ D, j ∉ K → ∃ i ∈ K, i ∈ A ∧ T.Adj i j := by
    intro j jd jk
    have jq : j ∈ D \ K := mem_sdiff.mpr ⟨jd,jk⟩
    rw [free] at jq
    obtain ⟨i,ir,ij⟩ := touch j jq
    exact ⟨i,rk ir,(mem_filter.mp ir).1,ij⟩
  have size : K.card = 9 := by omega
  have fiveK : (K ∩ A).card = 5 := by rw [color]; exact five
  have used : (K ∩ A).card + (D \ K).card ≤ A.card := by rw [free]; omega
  have twoK := FiveSix.columnDegree (K := K) (D := D) sdiff_subset rfl two safe
  let b := A.card-2
  have ord' : k=2*b+4 := by unfold b;omega
  have ha' : 34 ≤ b := by unfold b;omega
  have cb : C.card-1=b := by unfold b;omega
  have fee : Aᶜ.card-1=b+2 := by unfold b;omega
  have leaf : (Aᶜ \ D).card = 2 := by
    have e : Aᶜ ∩ D = C := by ext; simp [C,D]
    have c := card_sdiff_add_card_inter Aᶜ D
    rw [e] at c
    omega
  have rect (Z : Finset (Fin n)) :
      (∑ i ∈ Z, degIn G H i) ≤ b*Z.card+4*H.card+2*(Z ∩ Hᶜ).card := by
    have e := Interval.rectangle hn ht (H := H) rfl med part
      (D := D) rfl (R := R) rfl (C := C) rfl fail Z H
    rw [cb,five,leaf,show H ∩ Hᶜ = ∅ by simp,card_empty,mul_zero,add_zero] at e
    exact e
  have pay := Interval.budget hn ht (H := H) rfl med part (D := D) rfl fail
    (by omega) (s := 1) (by omega)
  rw [fee,one_mul,sum_add_distrib] at pay
  have deg : ∀ i ∈ H, 2*b+4 ≤ G.degree i := by rw [← ord'];exact high
  obtain ⟨avg,deficit⟩ := energy47 (by omega) deg rect (by omega)
  apply clash47 ha' (by omega) (by omega) deg avg deficit
  · intro S sh q
    apply low47 ht (rk rr) reach part size fiveK (D:=D) rfl outer safe used high sh Subset.rfl _ fail
    intro i hi
    have := q i hi
    omega
  · intro S sh V vh q
    apply high47 ht (rk rr) reach part size fiveK (D:=D) sdiff_subset rfl outer high sh vh _ fail
    intro i hi
    have := q i hi
    omega
  intro X xh Y yh cut good x xx
  by_contra! gt
  apply fail
  apply plant47 ht (rk rr) reach (D:=D) sdiff_subset rfl
    (fun j jd jk => by obtain ⟨i,ik,_,ij⟩ := outer j jd jk; exact ⟨i,ik,ij⟩)
    high xh xx (by omega) part ra (by omega) yh cut twoK
  · intro j jd jk
    obtain ⟨i,_,ia,ij⟩ := outer j jd jk
    exact (part i j ij).mp ia
  intro y yy
  rw [free]
  have := good y yy
  omega

end LKS.Plus
```

</details>

<details>
<summary>Extra47.lean</summary>

```lean
import Large47
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W : Finset (Fin n)} {x y z : Fin n} {t d : ℕ}
variable {Z I L R U V D P : Finset (Fin n)} {a b c i v u w : Fin n}

theorem inside47 (sh : Shut G H S C)
    (deg : ∀ u ∈ S ∩ H, d ≤ degIn G S u) : ∀ u ∈ C ∩ H, d ≤ degIn G C u := by
  intro u hu
  obtain ⟨uc,uh⟩ := mem_inter.mp hu
  apply (deg u (mem_inter.mpr ⟨sh.1 uc,uh⟩)).trans
  apply card_le_card
  intro v hv
  obtain ⟨uv,vs⟩ := mem_inter.mp hv
  exact mem_inter.mpr ⟨uv,sh.2 u uc v vs ⟨(G.mem_neighborFinset _ _).mp uv,.inl uh⟩⟩

/-- Isolated triples with no repeated low neighbour cost at least 3d-6 lows. -/
theorem triple47 (sh : Shut G H S C)
    (deg : ∀ u ∈ S ∩ H, d ≤ degIn G S u) (size : (C ∩ H).card=3)
    (one : ∀ y ∈ C \ H, degIn G (C ∩ H) y ≤ 1) : 3*d ≤ 6+ (C \ H).card := by
  have upper (i) (hi : i ∈ C ∩ H) : degIn G (C ∩ H) i ≤ 2 := by
    have a : G.neighborFinset i ∩ (C ∩ H) ⊆ (C ∩ H).erase i := by
      intro j hj
      obtain ⟨jn,jc⟩ := mem_inter.mp hj
      exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp jn).ne.symm,jc⟩
    have b := card_erase_add_one hi
    exact (card_le_card a).trans (by omega)
  have val : d*(C ∩ H).card ≤ ∑ i ∈ C ∩ H,degIn G C i := by
    rw [show d*(C ∩ H).card = ∑ _ ∈ C ∩ H,d by simp [Nat.mul_comm]]
    exact sum_le_sum (inside47 sh deg)
  rw [sum_degIn_comm] at val
  have e := sum_sdiff (show C ∩ H ⊆ C from inter_subset_left) (f:=degIn G (C ∩ H))
  rw [show C \ (C ∩ H) = C \ H by ext; simp] at e
  have a := sum_le_sum one
  have b := sum_le_sum upper
  simp only [sum_const,smul_eq_mul,mul_one] at a b
  rw [size,Nat.mul_comm] at val
  omega

theorem extra47 (min : IsMinimal T G) (eq : H = high G k) (miss : x ∉ S)
    (big : 6 ≤ d) (used : 2*(H \ S).card + 6 ≤ 3*d) (deg : ∀ i ∈ S ∩ H, d ≤ degIn G S i)
    (dx : 6 ≤ degIn G S x) (defJ : J = G.neighborFinset x ∩ (S ∩ H))
    (size : J.card = 3)
    (hh : ∀ i ∈ J, ∀ v ∈ S ∩ H, G.Adj i v → v ∈ J)
    (low : ∀ i ∈ J, ∀ y ∈ S \ H, G.Adj i y → ¬ G.Adj x y ∧ ∀ v ∈ S ∩ H, G.Adj y v → v = i)
    (dead : ∀ y ∈ S \ H, G.Adj x y → ¬ Can G H (S.erase y) y 3) : False := by
  classical
  let C := J ∪ (S \ H).filter (fun y => ∃ i ∈ J, G.Adj i y)
  have js : J ⊆ S ∩ H := by rw [defJ]; exact inter_subset_right
  have jc : J ⊆ C := subset_union_left
  have ch : C ∩ H = J := by
    ext v
    refine ⟨fun h => ?_,fun h => mem_inter.mpr ⟨jc h,(mem_inter.mp (js h)).2⟩⟩
    obtain ⟨vc,vh⟩ := mem_inter.mp h
    exact (mem_union.mp vc).resolve_right fun hy =>
      (mem_sdiff.mp (mem_filter.mp hy).1).2 vh
  have sh : Shut G H S C := by
    refine ⟨union_subset (js.trans inter_subset_left) ((filter_subset _ _).trans sdiff_subset),?_⟩
    intro u hu v vs link
    rcases mem_union.mp hu with uj|left
    · by_cases vh : v ∈ H
      · exact jc (hh _ uj _ (mem_inter.mpr ⟨vs,vh⟩) link.1)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨vs,vh⟩,u,uj,link.1⟩)
    obtain ⟨ul,i,ij,iu⟩ := mem_filter.mp left
    have vh := link.2.resolve_left (mem_sdiff.mp ul).2
    exact jc (((low i ij u ul iu).2 v (mem_inter.mpr ⟨vs,vh⟩) link.1).symm ▸ ij)
  have need := triple47 sh deg (by rwa [ch]) (by
    rw [ch]
    intro y hy
    obtain ⟨yc,yl⟩ := mem_sdiff.mp hy
    have ly : y ∈ S \ H := mem_sdiff.mpr ⟨sh.1 yc,yl⟩
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨iy,ij⟩ := mem_inter.mp hi
    obtain ⟨jy,jj⟩ := mem_inter.mp hj
    exact ((low i ij y ly ((G.mem_neighborFinset _ _).mp iy).symm).2 j (js jj)
      ((G.mem_neighborFinset _ _).mp jy)).symm)
  let B := G.neighborFinset x ∩ (S \ H)
  have sub : B ⊆ S \ C := by
    intro y hy
    obtain ⟨yn,yl⟩ := mem_inter.mp hy
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp yl).1,fun yc => ?_⟩
    rcases mem_union.mp yc with yj|a
    · exact (mem_sdiff.mp yl).2 (mem_inter.mp (js yj)).2
    obtain ⟨i,ij,iy⟩ := (mem_filter.mp a).2
    exact (low i ij y yl iy).1 ((G.mem_neighborFinset _ _).mp yn)
  have bl : B ⊆ Hᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp (mem_inter.mp h).2).2
  have lb : 3 ≤ B.card := by
    have e := degIn_sdiff_add G (show S ∩ H ⊆ S from inter_subset_left) x
    rw [show S \ (S ∩ H) = S \ H by ext; simp] at e
    rw [defJ] at size
    change degIn G (S ∩ H) x=3 at size
    change 3 ≤ degIn G (S \ H) x
    omega
  obtain ⟨W,w,dis,cost⟩ := outside42 sh (fun i hi => big.trans (deg i hi)) sub bl lb (fun y hy => dead y
    (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1))
  have full : Shut G H S (C ∪ W) := by
    refine ⟨union_subset sh.1 w.1,?_⟩
    intro a ha v hv e
    exact mem_union.mpr ((mem_union.mp ha).imp (fun h => sh.2 a h v hv e) (fun h => w.2 a h v hv e))
  have pos : J.Nonempty := card_pos.mp (by omega)
  have lim := surplus min eq full miss (le_refl (H \ S).card) (pos.mono (jc.trans subset_union_left))
  have count := card_sdiff_add_card_inter (C ∪ W) H
  rw [card_union_of_disjoint dis] at count
  have bound : ((C ∪ W) ∩ H).card ≤ (C ∩ H).card + (W ∩ H).card := by
    rw [union_inter_distrib_right];exact card_union_le _ _
  have := card_sdiff_add_card_inter C H
  have := card_sdiff_add_card_inter W H
  have : (C ∩ H).card=3 := by rwa [ch]
  omega
end LKS.Spider
```

</details>

<details>
<summary>Cost47.lean</summary>

```lean
import Large47
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W : Finset (Fin n)} {x y z : Fin n} {t d : ℕ}
variable {Z I L R U V D P : Finset (Fin n)} {a b c i v u w : Fin n}

theorem lowsCount47 (rs : R ⊆ S ∩ H)
    (deg : ∀ i ∈ S ∩ H, d ≤ degIn G S i)
    (solo : ∀ i ∈ R, ∀ y ∈ S \ H, G.Adj i y → ∀ w ∈ S ∩ H, G.Adj y w → w = i) :
    d*R.card ≤ (∑ i ∈ R, degIn G (S ∩ H) i) + (lows46 G H S R).card := by
  have each (i) (ir : i ∈ R) : d ≤ degIn G (S ∩ H) i + degIn G (S \ H) i := by
    have e := degIn_sdiff_add G (show S ∩ H ⊆ S from inter_subset_left) i
    rw [show S \ (S ∩ H) = S \ H by ext;simp] at e
    have := deg _ (rs ir)
    omega
  have le := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,sum_degIn_comm G R (S \ H)] at le
  have low : (∑ y ∈ S \ H, degIn G R y) ≤ (lows46 G H S R).card := by
    unfold lows46
    rw [card_filter]
    apply sum_le_sum
    intro y yl
    split
    · rename_i h
      obtain ⟨i,ir,iy⟩ := h
      have sub : G.neighborFinset y ∩ R ⊆ {i} := fun w hw => mem_singleton.mpr
        (solo i ir y yl iy w (rs (mem_inter.mp hw).2)
          ((G.mem_neighborFinset _ _).mp (mem_inter.mp hw).1))
      exact (card_le_card sub).trans (by simp)
    · rename_i h
      have nil : G.neighborFinset y ∩ R = ∅ := eq_empty_of_forall_notMem fun i hi =>
        h ⟨i,(mem_inter.mp hi).2,((G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1).symm⟩
      simp [degIn,nil]
  omega

namespace Lock46
variable (q : Lock46 G H S J Z x)
include q

theorem baseCost47 (big : 6 ≤ d) (many : 3 ≤ J.card) (side : B = side46 G J Z) (twig : I = twig46 G H S J B)
    (deg : ∀ i ∈ S ∩ H, d ≤ degIn G S i) :
    4*(J ∪ I).card + 3*(d-6) + (J \ Z).card ≤ (lows46 G H S (J ∪ I)).card := by
  have dis : Disjoint J I := disjoint_left.mpr fun v vj vi => by
    rw [twig] at vi
    exact (mem_sdiff.mp (mem_filter.mp vi).1).2 (mem_union_left _ vj)
  have sub : I ⊆ S ∩ H := fun v vi => (q.hook46 side twig vi).1
  have lim := lowsCount47 (union_subset q.js sub) deg (by
    intro i hi
    rcases mem_union.mp hi with ij|it
    · exact fun _ yl iy _ ws yw => q.private46 ij yl iy ws yw
    exact (q.hook46 side twig it).2.2)
  have one : (∑ i ∈ I, degIn G (S ∩ H) i) ≤ I.card := by
    refine le_trans (b:=∑ _ ∈ I,(1:ℕ)) (sum_le_sum ?_) (by simp)
    intro i hi
    obtain ⟨_,_,e⟩ := (q.hook46 side twig hi).2.1
    unfold degIn;rw [e,card_singleton]
  have cross : (∑ i ∈ J, degIn G I i) ≤ I.card := by
    rw [sum_degIn_comm]
    exact le_trans (sum_le_sum (fun i _ => card_le_card (inter_subset_inter (Subset.refl
      (G.neighborFinset i)) q.js))) one
  have p (i) (ij : i ∈ J) :
      degIn G (S ∩ H) i + (if i ∉ Z then 1 else 0) ≤ 2 + degIn G I i := by
    have := q.startCap46 side twig ij
    by_cases h : i ∈ Z <;> simp [h] at * <;> omega
  have both := sum_le_sum p
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at both
  rw [show J.filter (fun i => i ∉ Z) = J \ Z by ext;simp] at both
  rw [card_union_of_disjoint dis,sum_union dis] at lim
  rw [card_union_of_disjoint dis]
  have inc := Nat.mul_le_mul_left (d-6) (show 3 ≤ J.card+I.card by omega)
  rw [Nat.mul_comm _ 3,Nat.sub_mul] at inc
  have := Nat.mul_le_mul_right (J.card+I.card) big
  omega

theorem allCost47 (big : 6 ≤ d) (many : 3 ≤ J.card) (side : B = side46 G J Z) (twig : I = twig46 G H S J B)
    (defW : W = (J ∪ I) ∪ B) (deg : ∀ i ∈ S ∩ H, d ≤ degIn G S i) :
    4*(J ∪ I).card + 3*(d-6) + (J \ Z).card + (if B.Nonempty then 4 else 0) ≤
      (lows46 G H S W).card := by
  classical
  have low := q.baseCost47 big many side twig deg
  have sub : lows46 G H S (J ∪ I) ⊆ lows46 G H S W := by
    intro y hy
    obtain ⟨yl,i,ir,iy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨yl,i,defW.symm ▸ mem_union_left _ ir,iy⟩
  split
  · rename_i bn
    obtain ⟨v,vb⟩ := bn
    have aux := vb
    rw [side] at aux
    obtain ⟨vout,a,az,av⟩ := mem_filter.mp aux
    have vs := q.zs (mem_sdiff.mp vout).1
    have cap := (q.cap46 (mem_inter.mp az).1 av vs).1
    have e := degIn_sdiff_add G (show S ∩ H ⊆ S from inter_subset_left) v
    rw [show S \ (S ∩ H) = S \ H by ext;simp] at e
    have := deg v vs
    have extra : G.neighborFinset v ∩ (S \ H) ⊆
        lows46 G H S W \ lows46 G H S (J ∪ I) := by
      intro y hy
      obtain ⟨yn,yl⟩ := mem_inter.mp hy
      have vy := (G.mem_neighborFinset _ _).mp yn
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨yl,v,defW.symm ▸ mem_union_right _ vb,vy⟩,?_⟩
      intro h
      obtain ⟨_,i,ii,iy⟩ := mem_filter.mp h
      rcases mem_union.mp ii with ij|it
      · exact (mem_sdiff.mp vout).2 ((q.private46 ij yl iy vs vy.symm).symm ▸ ij)
      have eq := (q.hook46 side twig it).2.2 y yl iy v vs vy.symm
      rw [twig] at it
      exact (mem_sdiff.mp (mem_filter.mp it).1).2 (mem_union_right _ (eq ▸ vb))
    have h := card_le_card extra
    have := card_sdiff_add_card_eq_card sub
    unfold degIn at *
    omega
  simpa using low.trans (card_le_card sub)
theorem upper47 (min : IsMinimal T G) (eq : H=high G k) (miss : x ∉ S)
    (pos : J.Nonempty)
    (side : B = side46 G J Z) (twig : I = twig46 G H S J B)
    (defW : W = (J ∪ I) ∪ B) :
    (lows46 G H S W).card < (J ∪ I).card + B.card + 2*((H \ S).card+(Z \ W).card) := by
  obtain ⟨ws,sh⟩ := q.shut46 side twig defW
  have cut : H \ (S \ (Z \ W)) ⊆ (H \ S) ∪ (Z \ W) := by
    intro v hv
    obtain ⟨vh,n⟩ := mem_sdiff.mp hv
    by_cases h : v ∈ Z \ W
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨vh,fun vs => n (mem_sdiff.mpr ⟨vs,h⟩)⟩)
  have paid : (H \ (S \ (Z \ W))).card ≤ (H \ S).card+(Z \ W).card :=
    (card_le_card cut).trans ((card_union_le ..).trans (le_refl _))
  have jw : J ⊆ W := by rw [defW];exact subset_union_left.trans subset_union_left
  have lim := surplus min eq sh (fun h => miss (mem_sdiff.mp h).1) paid
    (pos.mono (jw.trans subset_union_left))
  have hi : (W ∪ lows46 G H S W) ∩ H ⊆ W := by
    intro v hv
    obtain ⟨vw,vh⟩ := mem_inter.mp hv
    exact (mem_union.mp vw).resolve_right (fun vl => (mem_sdiff.mp (mem_filter.mp vl).1).2 vh)
  have lo : lows46 G H S W ⊆ (W ∪ lows46 G H S W) \ H := fun v vl =>
    mem_sdiff.mpr ⟨mem_union_right _ vl,(mem_sdiff.mp (mem_filter.mp vl).1).2⟩
  have ub : W.card ≤ (J ∪ I).card + B.card := by rw [defW]; exact card_union_le ..
  exact (card_le_card lo).trans_lt (lim.trans_le (Nat.add_le_add_right ((card_le_card hi).trans ub) _))
end Lock46
end LKS.Spider
```

</details>

<details>
<summary>Reserve47.lean</summary>

```lean
import Cost47
import Extra47
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W : Finset (Fin n)} {x y z : Fin n} {t d : ℕ}
variable {Z I L R U V D P : Finset (Fin n)} {a b c i v u w : Fin n}

namespace Lock46
variable (q : Lock46 G H S J Z x)
include q

theorem impossible47 (min : IsMinimal T G) (eq : H=high G k) (miss : x ∉ S)
    (big : 6 ≤ d) (used : 2*(H \ S).card + 6 ≤ 3*d) (deg : ∀ i ∈ S ∩ H, d ≤ degIn G S i)
    (defJ : J = G.neighborFinset x ∩ (S ∩ H)) (start : 3 ≤ J.card)
    (other : (J \ Z).Nonempty) (path : Can G H S x 4) : False := by
  let B := side46 G J Z
  let I := twig46 G H S J B
  let W := (J ∪ I) ∪ B
  have lo := q.allCost47 big start (B:=B) (I:=I) (W:=W) rfl rfl rfl deg
  have hi := q.upper47 min eq miss (card_pos.mp (by omega)) (B:=B) (I:=I) (W:=W) rfl rfl rfl
  obtain ⟨one,empty,ext⟩ := q.ends46 (B:=B) (I:=I) (W:=W) rfl rfl defJ path
  have len := q.len
  have ne := card_pos.mpr other
  have j := card_le_card (show J ⊆ J ∪ I from subset_union_left)
  have sum := card_sdiff_add_card_inter J Z
  have b : B.card + (J ∩ Z).card ≤ Z.card := by
    rw [inter_comm]
    exact (Nat.add_le_add_right (card_le_card (show B ⊆ Z \ J from filter_subset _ _)) _).trans
      (card_sdiff_add_card_inter Z J).le
  by_cases sub : Z ⊆ W
  · rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty] at hi
    split at lo
    · omega
    · rename_i no
      have := empty no
      rw [inter_eq_right.mpr this] at sum b
      omega
  obtain ⟨_,_,_⟩ := ext sub
  have bn : B.Nonempty := by
    by_contra no
    exact sub ((empty no).trans (subset_union_left.trans subset_union_left))
  rw [if_pos bn] at lo
  omega
end Lock46

/-- P248. Reserve a high from any prescribed triple, even when
none of them is a neighbour of the root. -/
theorem reserve47 (min : IsMinimal T G) (eq : H=high G k) (miss : x ∉ S)
    (big : 6 ≤ d) (used : 2*(H \ S).card + 6 ≤ 3*d) (deg : ∀ i ∈ S ∩ H, d ≤ degIn G S i)
    (dx : 6 ≤ degIn G S x) (start : 3 ≤ degIn G (S ∩ H) x)
    (zs : Z ⊆ S ∩ H) (num : 3 ≤ Z.card) :
    ∃ v ∈ Z, Can G H (S.erase v) x 4 := by
  obtain ⟨V,vz,size⟩ := exists_subset_card_eq num
  let J := G.neighborFinset x ∩ (S ∩ H)
  change 3 ≤ J.card at start
  by_contra! no
  have q : Lock46 G H S J V x := ⟨inter_subset_right,
    fun i hi => (G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1,
    vz.trans zs,size,fun i hi => no i (vz hi)⟩
  have path : Can G H S x 4 := rooted min eq miss (le_refl (H \ S).card) deg start
    (by decide) (t:=2) (by decide) (.inr ⟨rfl,by omega,by omega⟩)
  by_cases other : (J \ V).Nonempty
  · exact q.impossible47 min eq miss big used deg rfl start other path
  have sub : J ⊆ V := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp other)
  obtain ⟨len,_,hh,low,dead⟩ := paths42 rfl start path (fun i ij => q.no i (sub ij))
  exact extra47 min eq miss big used deg dx rfl len hh low dead
end LKS.Spider
```

</details>

<details>
<summary>Last47.lean</summary>

```lean
import Reserve47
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

theorem last47 (min : Minimal.IsMinimal T G) (eq : H=Minimal.high G k) {m d : ℕ} (big : 6 ≤ d) (used : 2*m + 6 ≤ 3*d)
    (ht : T.IsTree) (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    (up : ∀ i ∈ V, p i ∈ V) (f : PartEmb T G V) (safe : Flexible.Settled H f)
    (size : V.card+d ≤ k) (hi : (V.image f.toFun ∩ H).card ≤ m) (rv : r ∈ V) (uv : u ∈ V)
    (rh : f.toFun r ∈ H)
    (tx : m+2 ≤ degIn G H (f.toFun r)) (tu : m+2 ≤ degIn G H (f.toFun u))
    (arm : Spider.Arm T r W 4) (pair : T.Adj u j) (off : j ∉ W)
    (dis : Disjoint V (insert j W))
    (full : ∀ i, 2 ≤ T.degree i → i ∈ V ∨ i ∈ insert j W) : Nonempty (T.Copy G) := by
  obtain ⟨jv,dvw⟩ := disjoint_insert_right.mp dis
  have uh := (safe u uv).resolve_right (fun h => jv (h ((T.mem_neighborFinset _ _).mpr pair)))
  let F := V.image f.toFun
  have cap : F.card ≤ V.card := card_image_le
  have usedF : (H \ Fᶜ).card ≤ m := by
    rwa [show H \ Fᶜ = F ∩ H by ext;simp [and_comm]]
  have freeDeg (x) (xh : x ∈ H) : d ≤ degIn G Fᶜ x := by
    have := (mem_filter.mp (eq ▸ xh : x ∈ Minimal.high G k)).2
    have := Nine.unused38 G F x
    omega
  have rx : f.toFun r ∈ F := mem_image_of_mem _ rv
  have ux : f.toFun u ∈ F := mem_image_of_mem _ uv
  have root : 3 ≤ degIn G (Fᶜ ∩ H) (f.toFun r) := by
    have := Nine.room46 G rx rh
    change (F ∩ H).card ≤ m at hi
    omega
  have cand : 3 ≤ degIn G (Fᶜ ∩ H) (f.toFun u) := by
    have := Nine.room46 G ux uh
    change (F ∩ H).card ≤ m at hi
    omega
  obtain ⟨v,hit,can⟩ := Spider.reserve47 min eq (fun h => mem_compl.mp h rx) big (by omega)
    (fun _ h => freeDeg _ (mem_inter.mp h).2) (big.trans (freeDeg _ rh)) root inter_subset_right cand
  obtain ⟨adj,vs⟩ := mem_inter.mp hit
  obtain ⟨vf,vh⟩ := mem_inter.mp vs
  have free : Spider.Free (V.image f.toFun)ᶜ f :=
    fun _ h a => mem_compl.mp a (mem_image_of_mem _ h)
  obtain ⟨g,fr,cl,gj,fix⟩ := Spider.move par up f free uv jv pair ((G.mem_neighborFinset _ _).mp adj) vf
  obtain ⟨B,draw,_⟩ := Spider.spend can
  obtain ⟨U,h,_,sub,loc,_,agree,done⟩ := Spider.place par cl g fr (mem_insert_of_mem rv)
    arm (disjoint_insert_left.mpr ⟨off,dvw⟩) draw (fix r rv)
  have vu : V ⊆ U := (subset_insert _ _).trans sub
  have ju := sub (mem_insert_self _ _)
  have rw' : r ∉ W := Finset.disjoint_left.mp dvw rv
  have boundary (i) (iu : i ∈ U) (w) (wu : w ∉ U) (iw : T.Adj i w) :
      k ≤ G.degree (h.toFun i) := by
    suffices high : h.toFun i ∈ H from
      (mem_filter.mp (eq ▸ high : h.toFun i ∈ Minimal.high G k)).2
    rcases mem_union.mp (loc iu) with old|new
    · rw [agree _ old]
      rcases mem_insert.mp old with rfl|iv
      · rwa [gj]
      rw [fix _ iv]
      exact (safe _ iv).resolve_right (fun a => wu (vu (a ((T.mem_neighborFinset _ _).mpr iw))))
    have ww : w ∈ W := (mem_insert.mp (Nine.closed38 arm rw' i new w iw)).resolve_left
      (fun e => wu (e.symm ▸ vu rv))
    obtain ⟨z,_,zh,only⟩ := done w ww wu
    rwa [only i iw.symm]
  by_contra fail
  obtain ⟨_,_,w,wu,_,dw⟩ := Blend.barrier ht fail ⟨j,ju⟩ h boundary
  have ww : w ∈ W := (mem_insert.mp ((full _ dw).resolve_left (fun a => wu (vu a)))).resolve_left
    (fun e => wu (e.symm ▸ ju))
  obtain ⟨z,_,_,only⟩ := done w ww wu
  have small : (T.neighborFinset w).card ≤ 1 := card_le_one.mpr fun a ha b hb =>
    (only a ((T.mem_neighborFinset _ _).mp ha)).trans (only b ((T.mem_neighborFinset _ _).mp hb)).symm
  rw [card_neighborFinset_eq_degree] at small
  omega


end LKS.Plus
```

</details>

<details>
<summary>Strip47.lean</summary>

```lean
import Last47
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
/-- A four-edge arm and one unpaid pair. The pair's owner may be anywhere
in the connected remainder. Only columns sent outside H must be settled. -/
theorem strip47 (min : Minimal.IsMinimal T G) (eq : H=Minimal.high G k)
    (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (rv : r ∈ V) (uv : u ∈ V) (ra : r ∈ A) (ua : u ∈ A)
    (reach : ∀ U ⊆ V, r ∈ U → ¬ V ⊆ U → ∃ i ∈ U, ∃ j ∈ V, j ∉ U ∧ T.Adj i j)
    (big : 6 ≤ V.card) (ord : 2*V.card ≤ k)
    (arm : Spider.Arm T r W 4) (pair : T.Adj u j) (off : j ∉ W)
    (dis : Disjoint V (insert j W))
    (full : ∀ i, 2 ≤ T.degree i → i ∈ V ∨ i ∈ insert j W)
    (xh : X ⊆ H)
    (safe : Y ⊆ H ∨ ∀ i ∈ V, i ∉ A → T.neighborFinset i ⊆ V)
    {m : ℕ} (cap : V.card ≤ m ∨ (Y ⊆ Hᶜ ∧ (V ∩ A).card ≤ m))
    (rich : ∀ x ∈ X, m+2 ≤ degIn G H x) :
    (∑ x ∈ X, degIn G Y x) ≤ ((V \ A).card-1)*X.card+((V ∩ A).card-1)*Y.card := by
  apply Bridge.partBound ht rv reach part (by omega)
  intro p f par up hits
  have safe' : Flexible.Settled H f := by
    intro i iv
    by_cases ia : i ∈ A
    · exact .inl (xh ((hits i iv).1 ia))
    rcases safe with h|h
    · exact .inl (h ((hits i iv).2 ia))
    exact .inr (h i iv ia)
  let w := (V.image f.toFun ∩ H).card
  have wv : w ≤ V.card := (card_le_card inter_subset_left).trans card_image_le
  have wm : w ≤ m := by
    rcases cap with e|⟨low,e⟩
    · exact wv.trans e
    refine le_trans (Nine.occ f ?_) e
    intro i iv ih
    exact mem_inter.mpr ⟨iv,by by_contra ia;exact mem_compl.mp (low ((hits i iv).2 ia)) ih⟩
  apply min.1.2.2
  exact last47 min eq big (m:=w) (by omega) ht par up f safe' (by omega) le_rfl rv uv
    (xh ((hits _ rv).1 ra)) (by have := rich _ ((hits _ rv).1 ra);omega)
    (by have := rich _ ((hits _ uv).1 ua);omega) arm pair off dis full

end LKS.Plus
```

</details>

<details>
<summary>Shape47.lean</summary>

```lean
import Strip47
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S C B J W : Finset (Fin n)} {x y z : Fin n} {t d : ℕ}
variable {A U V D E : Finset (Fin (k+1))} {r i j : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ} {ls : List ℕ}

theorem shape47 (ht : T.IsTree) (branch : 3 ≤ T.degree r)
    (sm : ∀ j, j ≠ r → T.degree j ≤ 2) (ra : r ∈ A)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A)) (bal : Aᶜ.card=A.card+1) :
    ∃ ls, Pile T r ({r} : Finset _)ᶜ ls ∧ ls.sum=k ∧
      ls.length = (univ.filter fun j => T.degree j = 1).card ∧ odds ls = 2 ∧
      (∀ i ∈ ls, 0 < i) ∧ ls.Pairwise (· ≥ ·) := by
  obtain ⟨p,pr,par⟩ := OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut.parents ht r
  obtain ⟨w,a⟩ := partition ht sm par (mem_singleton_self _) (by simp [pr]) (by simp)
  let le := fun x y : ℕ => decide (x ≥ y)
  have b := Pile.reorder (List.mergeSort_perm w le).symm a
  obtain ⟨s,l,o,pos⟩ := b.info ra part
  have h := card_add_card_compl A
  rw [Fintype.card_fin] at h
  have c : ({r} : Finset _)ᶜ ∩ A = A.erase r := by ext; simp
  rw [c] at o
  have := card_erase_add_one ra
  rw [card_compl,card_singleton,Fintype.card_fin] at s
  have f : (({r} : Finset _)ᶜ.filter fun j => T.degree j = 1) =
      (univ.filter fun j => T.degree j = 1) := by
    ext j
    by_cases eq : j=r
    · subst j; simp [show T.degree r ≠ 1 by omega]
    simp [eq]
  rw [f] at l
  exact ⟨_,b,by omega,l.symm,by omega,pos,by
    simpa [le] using List.pairwise_mergeSort (le := le)
      (by simp [le];intros;omega) (by simp [le];intros;omega) w⟩

omit [DecidableRel T.Adj] in
theorem initial47 (min : IsMinimal T G) (eq : H=high G k) (xh : x ∈ H)
    (limit : degIn G Hᶜ x ≤ 4)
    {a : ℕ} (order : k=2*a) 
    (ok : test (2*a-1) 1 (2*a-4) ls = true) :
    Run G H x ({x} : Finset _)ᶜ ls := by
  let S := ({x} : Finset _)ᶜ
  have xs : x ∉ S := by simp [S]
  have h : H \ S = {x} := by simp [S,inter_singleton_of_mem xh]
  have d (u) (hu : u ∈ S ∩ H) : 2*a-1 ≤ degIn G S u := by
    have p : k ≤ G.degree u := (mem_filter.mp (eq ▸ (mem_inter.mp hu).2 : u ∈ high G k)).2
    have q := degStep G u x S
    rw [show insert x S = univ by ext v; simp [S],degIn_univ] at q;omega
  have base : degIn G (S ∩ H) x + degIn G Hᶜ x = G.degree x := by
    rw [← Nine.splitDegree G H x]
    congr 1
    unfold degIn
    congr 1
    ext w
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_compl.mpr fun wx =>
      ((G.mem_neighborFinset _ _).mp h.1).ne.symm (mem_singleton.mp wx),h.2⟩⟩
  have hd : k ≤ G.degree x := (mem_filter.mp (eq ▸ xh : x ∈ high G k)).2
  have first : (H \ S).card ≤ 1 := by simp [h]
  exact schedule min eq xh xs first d (by omega : 2*a-4 ≤ degIn G (S ∩ H) x) ok
end LKS.Spider
```

</details>

<details>
<summary>Front47.lean</summary>

```lean
import Shape47
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S C B J W : Finset (Fin n)} {x y z : Fin n} {t d : ℕ}
variable {A U V D E : Finset (Fin (k+1))} {r i j : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ} {ls : List ℕ}

def fee47 (i : ℕ) := i + i%2 - 2

theorem front47 {q c e b a : ℕ} (ha : 9 ≤ a) (hq : 3 ≤ q)
    (sum : e+fee47 q ≤ 8) (num : b*fee47 q ≤ e) (pay : c ≤ b+e) :
    0 < 2*a-4-c ∧ Pass (2*a-1-c) (1+c) (2*a-4-c) (q-2) := by
  unfold fee47 at *
  have : q ≤ 10 := by omega
  unfold Pass
  have cases : q=3 ∨ q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp at num sum
    have cap : c ≤ 9 := by omega
    have mul := Nat.mul_le_mul (show 7 ≤ 2*a-1-c+1-2 by omega)
      (show 5 ≤ 2*a-4-c by omega)
    simp at *
    omega
  · simp at num sum
    have cap : c ≤ 9 := by omega
    have mul := Nat.mul_le_mul (show 6 ≤ 2*a-1-c+0-2 by omega)
      (show 5 ≤ 2*a-4-c by omega)
    simp at *
    omega
  · simp at num sum
    have cap : c ≤ 5 := by omega
    have mul := Nat.mul_le_mul (show 7 ≤ 2*a-1-c+1-6 by omega)
      (show 9 ≤ 2*a-4-c by omega)
    simp at *
    omega
  · simp at num sum
    have cap : c ≤ 5 := by omega
    have mul := Nat.mul_le_mul (show 5 ≤ 2*a-1-c+1-8 by omega)
      (show 9 ≤ 2*a-4-c by omega)
    simp at *
    omega
  · simp at num sum
    have cap : c ≤ 2 := by omega
    have mul := Nat.mul_le_mul (show 6 ≤ 2*a-1-c+1-10 by omega)
      (show 12 ≤ 2*a-4-c by omega)
    simp at *
    omega
  · simp at num sum
    have cap : c ≤ 2 := by omega
    have mul := Nat.mul_le_mul (show 4 ≤ 2*a-1-c+1-12 by omega)
      (show 12 ≤ 2*a-4-c by omega)
    simp at *
    omega
  · simp at num sum
    have cap : c ≤ 0 := by omega
    have mul := Nat.mul_le_mul (show 4 ≤ 2*a-1-c+1-14 by omega)
      (show 14 ≤ 2*a-4-c by omega)
    simp at *
    omega
  · simp at num sum
    have cap : c ≤ 0 := by omega
    have mul := Nat.mul_le_mul (show 2 ≤ 2*a-1-c+1-16 by omega)
      (show 14 ≤ 2*a-4-c by omega)
    simp at *
    omega
end LKS.Spider
```

</details>

<details>
<summary>Schedule47.lean</summary>

```lean
import Front47
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S C B J W : Finset (Fin n)} {x y z : Fin n} {t d : ℕ}
variable {A U V D E : Finset (Fin (k+1))} {r i j : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ} {ls : List ℕ}

theorem total47 (pos : ∀ i ∈ ls, 0 < i) : 2*ls.length ≤ ls.sum + odds ls := by
  induction ls with
  | nil => simp
  | cons a v ih =>
    have q := ih (fun i h => pos i (by simp [h]))
    have := pos a (by simp)
    simp only [odds,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem plan47 {a c b e : ℕ} (ha : 9 ≤ a)
    (pos : ∀ i ∈ ls, 0 < i) (ord : ls.Pairwise (· ≥ ·))
    (budget : e+ls.sum+odds ls = 2*ls.length+8)
    (length : c+ls.sum ≤ a+3+ls.length)
    (prev : ∀ i ∈ ls, b*fee47 i ≤ e) (spent : c ≤ b+e) :
    test (2*a-1-c) (1+c) (2*a-4-c) ls = true := by
  induction ls generalizing c b e with
  | nil => rfl
  | cons q v ih =>
    obtain ⟨top,sorted⟩ := List.pairwise_cons.mp ord
    have pos' (i) (h : i ∈ v) := pos i (by simp [h])
    have low := total47 pos'
    have hq := pos q (by simp)
    have hi := prev q (by simp)
    have budget' : e+fee47 q+v.sum+odds v=2*v.length+8 := by
      simp only [List.length_cons,List.sum_cons,odds,List.map_cons,fee47] at *
      omega
    have small : e+fee47 q ≤ 8 := by omega
    have p (i) (h : i ∈ v) : (b+1)*fee47 i ≤ e+fee47 q := by
      rw [Nat.add_mul,one_mul]
      refine Nat.add_le_add (prev i (by simp [h])) ?_
      have := top _ h
      unfold fee47;omega
    simp only [List.sum_cons,List.length_cons] at length
    have length' : c+(q-1)+v.sum ≤ a+3+v.length := by omega
    have sp : c+(q-1) ≤ b+1+(e+fee47 q) := by unfold fee47;omega
    have tail := ih pos' sorted budget' length' p sp
    rw [test,Bool.and_eq_true,Nat.sub_sub (2*a-1) c (q-1),Nat.sub_sub (2*a-4) c (q-1),Nat.add_assoc 1 c (q-1)]
    refine ⟨?_,tail⟩
    split
    · rfl
    split
    · simp only [decide_eq_true_eq]
      have : v.length ≤ v.sum := by
        clear * - pos'
        induction v with
        | nil => simp
        | cons u v h =>
          have := h (fun i hi => pos' i (by simp [hi]))
          have := pos' u (by simp)
          simp;omega
      omega
    have q3 : 3 ≤ q := by omega
    rw [decide_eq_true_eq]
    exact ⟨q3,front47 ha q3 small hi spent⟩
end LKS.Spider
```

</details>

<details>
<summary>Spider47.lean</summary>

```lean
import Schedule47
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S C B J W : Finset (Fin n)} {x y z : Fin n} {t d : ℕ}
variable {A U V D E : Finset (Fin (k+1))} {r i j : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ} {ls : List ℕ}

theorem residual47 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (fail : ¬ Nonempty (T.Copy G)) :
    6 ≤ A.card ∧ A.card < 36 ∧ k=2*A.card ∧
      (univ.filter fun i => T.degree i = 1).card = A.card-3 ∧
      (univ.filter fun i => 2 ≤ T.degree i).card = A.card+4 ∧
      (Aᶜ.filter fun i => T.degree i = 1).card = 2 ∧
      (A.filter fun i => 2 ≤ T.degree i).card = 5 ∧
      ∃ r ∈ A, 3 ≤ T.degree r := by
  have ord := card_add_card_compl A
  rw [Fintype.card_fin] at ord
  by_cases z : A.card=0
  · exact (fail (Boundary.leavesPlus hn ht med part (by omega))).elim
  obtain ⟨_,⟨r,hr⟩,_⟩ := Bridge.necessary hn (by omega) G med T ht fail
  have e := Nine.surplus39 ht (by omega)
  have t := single_le_sum (f := fun i => T.degree i - 2)
    (fun _ _ => Nat.zero_le _) (mem_univ r)
  have p := mt (Boundary.leavesPlus hn ht med part) fail
  have upper := mt (fun a => Plus.large47 hn ht part two bal a med many) fail
  let C := Aᶜ.filter fun j => 2 ≤ T.degree j
  let R := A.filter fun j => 2 ≤ T.degree j
  let D := univ.filter fun j => 2 ≤ T.degree j
  have layer := (Seventeen.layer_iff_leaves ht (by omega) A).mpr many
  change D.card ≤ Aᶜ.card+3 at layer
  have dc : D.card=A.card+4 := by
    by_contra no
    exact fail (Boundary.sidePlus hn ht med part (D:=D) rfl (by omega))
  obtain ⟨_,_,_,_,tot⟩ := Far.shape hn ht med fail part (C:=C) rfl (R:=R) rfl (D:=D) rfl
  have col := LowRows.columns ht (by omega) part two (C:=C) rfl
  have nz : Nontrivial (Fin (k+1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  have ce : Aᶜ.filter (fun i => T.degree i = 1) = Aᶜ \ C := by
    ext i
    have : 1 ≤ T.degree i := ht.connected.preconnected.degree_pos_of_nontrivial _
    simp only [C,mem_sdiff,mem_filter]
    by_cases h : i ∈ Aᶜ <;> simp [h]
    omega
  rw [ce]
  have l := card_sdiff_add_card_eq_card (show C ⊆ Aᶜ from filter_subset _ _)
  change _ ∧ _ ∧ _ ∧ _ ∧ D.card = _ ∧ _ ∧ R.card = _ ∧ _
  exact ⟨by omega,by omega,by omega,by omega,dc,by omega,by omega,r,
    by by_contra no;have := two r no;omega,hr⟩

theorem spider47 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (ha : 9 ≤ A.card) (branch : 3 ≤ T.degree r) (sm : ∀ i, i ≠ r → T.degree i ≤ 2)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card) :
    Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨_,_,ord,num,dc,_⟩ := residual47 hn ht part two bal med many fail
  have ra : r ∈ A := by by_contra no;have := two r no;omega
  obtain ⟨v,pile,s,len,odd,pos,sorted⟩ := shape47 ht branch sm ra part bal
  have ok := plan47 (c:=0) (b:=0) (e:=0) ha pos sorted (by omega) (by omega) (by simp) (by decide)
  obtain ⟨m,J,dec,_,h⟩ := exists_minimal (T:=T) (G:=G) ⟨hn,med,fail⟩
  obtain ⟨hn',med',bad⟩ := h.1
  have no : ¬ ∀ x ∈ high J k, 5 ≤ degIn J (high J k)ᶜ x := by
    intro good
    apply bad
    apply LowRows.width hn' ht part two (by omega) (H:=high J k) rfl med' (s:=1) (by omega)
    intro x hx
    have := good x hx
    omega
  push Not at no
  obtain ⟨x,xh,lim⟩ := no
  exact bad (finish ht rfl pile (initial47 h rfl xh (by omega) ord ok))
end LKS.Spider
```

</details>

<details>
<summary>Remove47.lean</summary>

```lean
import Spider47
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
theorem remove47 (g : Pruned.ConnectedOn T D)
    (rd : r ∈ D) (rw' : r ∉ W) (arm : Spider.Arm T r W l) :
    Pruned.ConnectedOn T (D \ W) := by
  refine ⟨⟨r,mem_sdiff.mpr ⟨rd,rw'⟩⟩,?_⟩
  intro U sub ne miss
  let Z := U ∪ (D ∩ W).filter (fun _ => r ∈ U)
  have uz : U ⊆ Z := subset_union_left
  have zd : Z ⊆ D := union_subset (sub.trans sdiff_subset) ((filter_subset _ _).trans inter_subset_left)
  have proper : ¬ D ⊆ Z := by
    intro h
    apply miss
    intro i hi
    obtain ⟨id,iw⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (h id)).resolve_right (fun a => iw (mem_inter.mp (mem_filter.mp a).1).2)
  obtain ⟨i,iz,j,jd,jz,ij⟩ := g.2 Z zd (ne.mono uz) proper
  have closed := Nine.closed38 arm rw'
  have iu : i ∈ U := by
    rcases mem_union.mp iz with h|h
    · exact h
    obtain ⟨id,ru⟩ := mem_filter.mp h
    apply False.elim
    apply jz
    rcases mem_insert.mp (closed i (mem_inter.mp id).2 j ij) with rfl|jw
    · exact uz ru
    exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨jd,jw⟩,ru⟩)
  have jw : j ∉ W := by
    intro hj
    have e := (mem_insert.mp (closed _ hj _ ij.symm)).resolve_right (mem_sdiff.mp (sub iu)).2
    exact jz (mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨jd,hj⟩,e ▸ iu⟩))
  exact ⟨i,iu,j,mem_sdiff.mpr ⟨jd,jw⟩,fun h => jz (uz h),ij⟩

theorem even47 (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (arm : Spider.Arm T r W l) :
    ∃ z ∈ W, T.degree z = 1 ∧ (z ∈ A ↔ (r ∈ A ↔ l%2=0)) := by
  induction arm with
  | @last i j e dj =>
    refine ⟨j,by simp,dj,?_⟩
    have := part i j e
    simp only [Nat.reduceMod,one_ne_zero]
    tauto
  | @more i j W l e _ _ _ ih =>
    obtain ⟨z,zw,dz,p⟩ := ih
    refine ⟨z,mem_insert_of_mem zw,dz,?_⟩
    have := part i j e
    by_cases h : l%2=0
    · have k : ¬ (l+1)%2=0 := by omega
      tauto
    have k : (l+1)%2=0 := by omega
    tauto

theorem trim47 (ht : T.IsTree) (hk : 1 ≤ k)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (defD : D = univ.filter (fun i => 2 ≤ T.degree i))
    (ra : r ∈ A) (arm : Spider.Arm T r W l) (even : l%2=0) :
    (W ∩ D).card + 1 = l ∧ 2*((W ∩ D) ∩ A).card + 2 = l := by
  let L := W.filter fun i => T.degree i = 1
  obtain ⟨z,zw,dz,eq⟩ := even47 part arm
  have za := eq.mpr (iff_of_true ra even)
  have cl : L.card=1 := arm.info.2.2.1
  have le : L={z} := (card_eq_one.mp cl).elim fun w hw => by
    have az : z ∈ L := mem_filter.mpr ⟨zw,dz⟩
    rw [hw] at az
    rwa [mem_singleton.mp az]
  have nz : Nontrivial (Fin (k+1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  have wd : W \ D = {z} := by
    rw [← le]
    ext i
    have : 1 ≤ T.degree i := ht.connected.preconnected.degree_pos_of_nontrivial _
    simp only [defD,L,mem_filter,mem_sdiff,mem_univ,true_and]
    by_cases h : i ∈ W <;> simp [h]
    omega
  have wa : (W ∩ A) \ D = {z} := by
    rw [show (W ∩ A) \ D = (W \ D) ∩ A by ext;simp;tauto,wd, inter_eq_left.mpr (singleton_subset_iff.mpr za)]
  have one := card_sdiff_add_card_inter W D
  have two := card_sdiff_add_card_inter (W ∩ A) D
  rw [wd,card_singleton,arm.info.1] at one
  rw [wa,card_singleton,inter_right_comm] at two
  have p := arm.parity part
  simp only [if_pos ra,even] at p
  omega
end LKS.Plus
```

</details>

<details>
<summary>Arms47.lean</summary>

```lean
import Remove47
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
theorem arms47 (min : Minimal.IsMinimal T G) (eq : H=Minimal.high G k)
    (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (ra : r ∈ A) (ua : u ∈ A) (dr : 2 ≤ T.degree r) (du : 2 ≤ T.degree u)
    (arm : Spider.Arm T r W 4) (pair : Spider.Arm T u Q 2)
    (dis : Disjoint W Q) (out : r ∉ W ∪ Q) (out' : u ∉ W ∪ Q) :
    (∀ X ⊆ H, ∀ Y ⊆ H, (∀ x ∈ X, A.card+2 ≤ degIn G H x) →
       (∑ x ∈ X, degIn G Y x) ≤ (A.card-5)*X.card+3*Y.card) ∧
    (A.card=7 → ∀ X ⊆ H, ∀ Y ⊆ Hᶜ, (∀ x ∈ X, 6 ≤ degIn G H x) →
       (∑ x ∈ X, degIn G Y x) ≤ 2*X.card+3*Y.card) := by
  obtain ⟨hn,med,fail⟩ := min.1
  obtain ⟨lo,_,ord,_,dc,_,ac,_⟩ := Spider.residual47 hn ht part two bal med many fail
  let D := univ.filter fun i => 2 ≤ T.degree i
  let B := W ∪ Q
  let V := D \ B
  change D.card = A.card+4 at dc
  have ad : (D ∩ A).card=5 := by rw [show D ∩ A=A.filter (fun i => 2 ≤ T.degree i) by ext;simp [D,and_comm]];exact ac
  have rd : r ∈ D := mem_filter.mpr ⟨mem_univ _,dr⟩
  have ud : u ∈ D := mem_filter.mpr ⟨mem_univ _,du⟩
  have rv : r ∈ V := mem_sdiff.mpr ⟨rd,out⟩
  have uv : u ∈ V := mem_sdiff.mpr ⟨ud,out'⟩
  have dw : r ∉ W := fun a => out (mem_union_left _ a)
  have uq : u ∉ Q := fun a => out' (mem_union_right _ a)
  have conn : Pruned.ConnectedOn T D := by
    refine ⟨⟨r,rd⟩,?_⟩
    intro U sub ne
    obtain ⟨v,vu⟩ := ne
    exact Pruned.reach ht (sub vu) (fun i h d => (h (mem_filter.mpr ⟨mem_univ _,d⟩)).elim) U sub vu
  have vc : Pruned.ConnectedOn T V := by
    rw [show V=(D \ W) \ Q by ext;simp [V,B];tauto]
    exact remove47 (remove47 conn rd dw arm)
      (mem_sdiff.mpr ⟨ud,fun a => out' (mem_union_left _ a)⟩) uq pair
  obtain ⟨w,wa⟩ := trim47 ht (by omega) part (D:=D) rfl ra arm (by decide)
  obtain ⟨q,qa⟩ := trim47 ht (by omega) part (D:=D) rfl ua pair (by decide)
  have vd := card_sdiff_add_card_inter D B
  rw [inter_comm D B,show B=W ∪ Q from rfl,union_inter_distrib_right,
    card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left)] at vd
  have size : V.card=A.card := by unfold V B;omega
  have va := card_sdiff_add_card_inter (D ∩ A) B
  rw [show (D ∩ A) \ B=V ∩ A by ext;simp [V];tauto,inter_comm (D ∩ A) B,
    show B=W ∪ Q from rfl,← inter_assoc,union_inter_distrib_right,union_inter_distrib_right,
    card_union_of_disjoint ((dis.mono inter_subset_left inter_subset_left).mono inter_subset_left inter_subset_left)] at va
  have four : (V ∩ A).card=4 := by omega
  have cols : (V \ A).card-1=A.card-5 := by have := card_sdiff_add_card_inter V A;omega
  have jexists : ∃ j ∈ Q, T.Adj u j ∧ ∀ i ∈ Q, 2 ≤ T.degree i → i=j := by
    have fw : ∃ j ∈ Q, T.Adj u j ∧ j ∈ D := by
      cases pair with
      | @more _ v S _ e dv vo tail => exact ⟨v,mem_insert_self _ _,e,mem_filter.mpr ⟨mem_univ _,dv.ge⟩⟩
    obtain ⟨j,jq,uj,jd⟩ := fw
    have l : (Q ∩ D).card ≤ 1 := by omega
    exact ⟨j,jq,uj,fun i iq di => card_le_one.mp l _ (mem_inter.mpr ⟨iq,mem_filter.mpr ⟨mem_univ _,di⟩⟩)
      _ (mem_inter.mpr ⟨jq,jd⟩)⟩
  obtain ⟨j,jq,uj,only⟩ := jexists
  have off : j ∉ W := fun h => disjoint_left.mp dis h jq
  have sep : Disjoint V (insert j W) :=
    disjoint_left.mpr fun i iv h => (mem_sdiff.mp iv).2 ((mem_insert.mp h).elim
      (fun e => mem_union_right _ (e.symm ▸ jq)) (fun iw => mem_union_left _ iw))
  have full (i) (di : 2 ≤ T.degree i) : i ∈ V ∨ i ∈ insert j W := by
    by_cases iw : i ∈ W
    · exact .inr (mem_insert_of_mem iw)
    by_cases iq : i ∈ Q
    · exact .inr (by rw [only i iq di];simp)
    exact .inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,di⟩,fun h => (mem_union.mp h).elim iw iq⟩)
  have reach := fun U sub (ru : r ∈ U) => vc.2 U sub ⟨r,ru⟩
  have base (X Y : Finset (Fin n)) (m : ℕ) := strip47 (X:=X) (Y:=Y) (m:=m) min eq ht part rv uv ra ua reach (by omega) (by omega) arm uj off sep full
  constructor
  · intro X xh Y yh rich
    have h := base X Y A.card xh (.inl yh) (.inl size.le) rich
    rwa [cols,four] at h
  intro seven X xh Y yh rich
  have safe (i) (iv : i ∈ V) (ia : i ∉ A) : T.neighborFinset i ⊆ V := by
    intro v vn
    have vi := ((T.mem_neighborFinset _ _).mp vn).symm
    have vA := (part v i vi).mpr ia
    have vb : v ∉ B := by
      intro h
      have ib : i ∉ B := (mem_sdiff.mp iv).2
      rcases mem_union.mp h with vw|vq
      · have ir := (mem_insert.mp (Nine.closed38 arm dw v vw i vi)).resolve_right
          (fun iw => ib (mem_union_left _ iw))
        exact ia (ir.symm ▸ ra)
      have iu := (mem_insert.mp (Nine.closed38 pair uq v vq i vi)).resolve_right
        (fun iq => ib (mem_union_right _ iq))
      exact ia (iu.symm ▸ ua)
    have ww := arm.parity part
    have qq := pair.parity part
    simp only [if_pos ra,if_pos ua] at ww qq
    have ad' := card_sdiff_add_card_inter A B
    rw [inter_comm A B,show B = W ∪ Q from rfl,union_inter_distrib_right,
      card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left)] at ad'
    change (A \ B).card + ((W ∩ A).card+(Q ∩ A).card) = A.card at ad'
    have same := eq_of_subset_of_card_le (show V ∩ A ⊆ A \ B from fun _ h =>
      mem_sdiff.mpr ⟨(mem_inter.mp h).2,(mem_sdiff.mp (mem_inter.mp h).1).2⟩) (by omega)
    exact (mem_inter.mp (same.symm ▸ (mem_sdiff.mpr ⟨vA,vb⟩ : v ∈ A \ B) : v ∈ V ∩ A)).1
  have h := base X Y 4 xh (.inr safe) (.inr ⟨yh,four.le⟩) rich
  rwa [cols,seven,four] at h
end LKS.Plus
```

</details>

<details>
<summary>Small47.lean</summary>

```lean
import Arms47
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S C B J W : Finset (Fin n)} {x y z : Fin n} {t d : ℕ}
variable {A U V D E : Finset (Fin (k+1))} {r i j : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ} {ls : List ℕ}

omit [DecidableRel T.Adj] in
theorem lowStart47 (min : IsMinimal T G) (eq : H=high G k) (xh : x ∈ H)
    (limit : degIn G Hᶜ x ≤ 4)
    (order : k=14)
    (ok : test 11 2 9 ls = true) (dry : test 13 1 13 (3::ls) = true) :
    Run G H x ({x} : Finset _)ᶜ (3::ls) := by
  let S := ({x} : Finset _)ᶜ
  have xs : x ∉ S := by simp [S]
  have h : H \ S = {x} := by simp [S,inter_singleton_of_mem xh]
  have d (u) (hu : u ∈ S ∩ H) : 13 ≤ degIn G S u := by
    have p : k ≤ G.degree u := (mem_filter.mp (eq ▸ (mem_inter.mp hu).2 : u ∈ high G k)).2
    have q := degStep G u x S
    rw [show insert x S = univ by ext v; simp [S],degIn_univ] at q;omega
  have base : degIn G (S ∩ H) x + degIn G Hᶜ x = G.degree x := by
    rw [← Nine.splitDegree G H x]
    congr 1
    unfold degIn
    congr 1
    ext w
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_compl.mpr fun wx =>
      ((G.mem_neighborFinset _ _).mp h.1).ne.symm (mem_singleton.mp wx),h.2⟩⟩
  have hd : k ≤ G.degree x := (mem_filter.mp (eq ▸ xh : x ∈ high G k)).2
  have first : (H \ S).card ≤ 1 := by simp [h]
  by_cases few : degIn G Hᶜ x ≤ 1
  · exact schedule min eq xh xs first d (by omega : 13 ≤ degIn G (S ∩ H) x) dry
  have somePair : ∃ y ∈ S, y ∉ H ∧ G.Adj x y ∧ ∃ z ∈ S.erase y, z ∈ H ∧ G.Adj y z := by
    by_contra! no
    have sub : G.neighborFinset x ∩ Hᶜ ⊆ privateLows G k {x} := by
      intro y hy
      obtain ⟨xy,yl⟩ := mem_inter.mp hy
      have e := (G.mem_neighborFinset _ _).mp xy
      refine mem_filter.mpr ⟨by rwa [← eq],?_⟩
      intro z zh yz
      rw [← eq] at zh
      obtain ⟨zH,zx⟩ := mem_sdiff.mp zh
      exact no y (mem_compl.mpr fun h => e.ne.symm (mem_singleton.mp h)) (mem_compl.mp yl) e z
        (mem_erase.mpr ⟨yz.ne.symm,mem_compl.mpr zx⟩) zH yz
    have := (card_le_card sub).trans_lt (private_lt min _ (singleton_nonempty _))
    rw [card_singleton] at this
    unfold degIn at few;omega
  obtain ⟨y,ys,yl,xy,z,zs,zh,yz⟩ := somePair
  let B := (S.erase y).erase z
  have b : Draw G H S x 3 B := .next xy ys (.next yz zs (.wait zh))
  have m : (H \ B).card ≤ (H \ S).card+1 := by
    have sub : H \ B ⊆ insert z (H \ S) := by
      intro u hu
      obtain ⟨uh,out⟩ := mem_sdiff.mp hu
      exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
        mem_sdiff.mpr ⟨uh,fun e => out (mem_erase.mpr ⟨ne,mem_erase.mpr
          ⟨fun eq => yl (eq ▸ uh),e⟩⟩)⟩)
    exact (card_le_card sub).trans (card_insert_le _ _)
  have d' (u) (hu : u ∈ B ∩ H) : 11 ≤ degIn G B u := by
    have := d u (inter_subset_inter b.sub Subset.rfl hu)
    have g := degStep G u y (S.erase y)
    have f := degStep G u z B
    rw [insert_erase ys] at g
    unfold B at f ⊢
    rw [insert_erase zs] at f
    omega
  have q := update (x := x) m b.sub G
  exact .cons b (schedule min eq xh (fun xb => xs (b.sub xb)) (by omega : (H \ B).card ≤ 2)
    d' (by omega : 9 ≤ degIn G (B ∩ H) x) ok)


def left47 (a : ℕ) (v : List ℕ) : Prop :=
  (a=6 ∧ v ∈ [[6,3,3],[5,4,3],[7,3,2],[5,5,2]]) ∨
  (a=7 ∧ v ∈ [[6,6,1,1],[8,4,1,1],[10,2,1,1],[8,3,2,1],[5,4,4,1],
                [6,5,2,1],[9,2,2,1],[5,5,2,2]]) ∨
  (a=8 ∧ v ∈ [[6,6,2,1,1],[10,2,2,1,1]])

def easy47 (a : ℕ) (v : List ℕ) : Prop :=
  (a=6 ∧ (v=[10,1,1] ∨ v=[8,3,1] ∨ v=[6,5,1] ∨ v=[7,4,1] ∨ v=[9,2,1])) ∨
  (a=7 ∧ (v=[6,4,3,1] ∨ v=[4,4,3,3] ∨ v=[6,3,3,2] ∨ v=[5,4,3,2])) ∨
  (a=8 ∧ v=[4,4,4,3,1])

instance (a : ℕ) (v : List ℕ) : Decidable (left47 a v) := by unfold left47; infer_instance
instance (a : ℕ) (v : List ℕ) : Decidable (easy47 a v) := by unfold easy47; infer_instance

def check47 (a : ℕ) (v : List ℕ) :=
  decide (odds v ≠ 2) || test (2*a-1) 1 (2*a-4) v || decide (easy47 a v ∨ left47 a v)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem table47 (a : ℕ) (lo : 6 ≤ a) (hi : a ≤ 8) :
    (profiles (a-3) (2*a) (2*a)).all (check47 a) = true := by
  have : a=6 ∨ a=7 ∨ a=8 := by omega
  rcases this with rfl|rfl|rfl <;> decide +kernel
end LKS.Spider
```

</details>

<details>
<summary>Final47.lean</summary>

```lean
import Small47
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S C B J W : Finset (Fin n)} {x y z : Fin n} {t d : ℕ}
variable {A U V D E : Finset (Fin (k+1))} {r i j : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ} {ls : List ℕ}

theorem exclude47 (ht : T.IsTree) (min : IsMinimal T G) {a : ℕ}
    (hk : k=2*a) (xh : x ∈ high G k) (limit : degIn G (high G k)ᶜ x ≤ 4)
    (pile : Pile T r ({r} : Finset _)ᶜ ls) (easy : easy47 a ls) : False := by
  obtain ⟨hn,med,fail⟩ := min.1
  apply fail
  rcases easy with ⟨h,e|e|e|e|e⟩|⟨h,e|e|e|e⟩|⟨h,e⟩ <;> subst ls
  · exact pairCase ht hn med (by omega) pile
  · exact pairCase ht hn med (by omega) pile
  · exact pairCase ht hn med (by omega) pile
  · exact pairCase ht hn med (by omega) pile
  · exact pairCase ht hn med (by omega) pile
  · have perm : List.Perm [6,4,3,1] [3,6,4,1] :=
      (List.Perm.cons 6 (List.Perm.swap 3 4 [1])).trans (List.Perm.swap 3 6 [4,1])
    exact finish ht rfl (Pile.reorder perm pile) (lowStart47 min rfl xh limit (by omega) (by decide) (by decide))
  · have perm : List.Perm [4,4,3,3] [3,4,3,4] :=
      ((List.Perm.cons 4 (List.Perm.swap 3 4 [3])).trans
        (List.Perm.swap 3 4 [4,3])).trans (List.Perm.cons 3 (List.Perm.cons 4 (List.Perm.swap 3 4 [])))
    exact finish ht rfl (Pile.reorder perm pile) (lowStart47 min rfl xh limit (by omega) (by decide) (by decide))
  · have perm : List.Perm [6,3,3,2] [3,6,3,2] := List.Perm.swap 3 6 [3,2]
    exact finish ht rfl (Pile.reorder perm pile) (lowStart47 min rfl xh limit (by omega) (by decide) (by decide))
  · have perm : List.Perm [5,4,3,2] [5,3,4,2] := List.Perm.cons 5 (List.Perm.swap 3 4 [2])
    exact finish ht rfl (Pile.reorder perm pile)
      (initial47 min rfl xh limit (a:=7) (by omega) (by decide))
  have perm : List.Perm [4,4,4,3,1] [4,4,3,4,1] :=
    List.Perm.cons 4 (List.Perm.cons 4 (List.Perm.swap 3 4 [1]))
  exact finish ht rfl (Pile.reorder perm pile)
    (initial47 min rfl xh limit (a:=8) (by omega) (by decide))

theorem obstruction47 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (fail : ¬ Nonempty (T.Copy G)) :
    (7 ≤ A.card ∧ A.card < 36 ∧ ∃ r ∈ A, ∃ i ∈ A, r ≠ i ∧ 3 ≤ T.degree r ∧ 3 ≤ T.degree i) ∨
    ∃ r ∈ A, ∃ v, Pile T r ({r} : Finset _)ᶜ v ∧ left47 A.card v := by
  obtain ⟨lo,upper,hk,num,dc,_,_,r,ra,dr⟩ := residual47 hn ht part two bal med many fail
  by_cases sm : ∀ i, i ≠ r → T.degree i ≤ 2
  · right
    have b := mt (fun a => spider47 hn ht part two bal a dr sm med many) fail
    obtain ⟨v,pile,s,len,odd,pos,sorted⟩ := shape47 ht dr sm ra part bal
    refine ⟨r,ra,v,pile,?_⟩
    obtain ⟨m,J,dec,_,h⟩ := exists_minimal (T:=T) (G:=G) ⟨hn,med,fail⟩
    obtain ⟨hn',med',bad⟩ := h.1
    have no : ¬ ∀ x ∈ high J k, 5 ≤ degIn J (high J k)ᶜ x := by
      intro good
      apply bad
      apply LowRows.width hn' ht part two (by omega) (H:=high J k) rfl med' (s:=1) (by omega)
      intro x hx
      have := good x hx
      omega
    push Not at no
    obtain ⟨x,xh,lim⟩ := no
    have mem := inProfiles pos sorted (t:=v.sum) (fun i hi => List.single_le_sum (fun _ _ => Nat.zero_le _) _ hi)
    rw [len.trans num,s.trans hk] at mem
    have test' := List.all_eq_true.mp (table47 A.card lo (by omega)) v mem
    have choice : test (2*A.card-1) 1 (2*A.card-4) v = true ∨ easy47 A.card v ∨ left47 A.card v := by
      simpa [check47,odd] using test'
    rcases choice with ok|easy|left
    · exact (bad (finish ht rfl pile (initial47 h rfl xh (by omega) hk ok))).elim
    · exact (exclude47 ht h hk xh (by omega) pile easy).elim
    exact left
  push Not at sm
  obtain ⟨i,ne,di⟩ := sm
  have cap := Nine.surplus39 ht (by omega)
  have z := sum_erase_add (univ : Finset (Fin (k+1))) (fun j => T.degree j-2) (mem_univ r)
  have w := single_le_sum (f:=fun j => T.degree j-2) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨ne,mem_univ i⟩)
  exact .inl ⟨by omega,upper,r,ra,i,by by_contra no;have := two i no;omega,ne.symm,dr,di⟩
end LKS.Spider
```

</details>

<details>
<summary>Audit47.lean</summary>

```lean
import Final47
#print axioms LKS.Plus.high47
#print axioms LKS.Plus.low47
#print axioms LKS.Plus.plant47
#print axioms LKS.Plus.tails47
#print axioms LKS.Plus.energy47
#print axioms LKS.Plus.volume47
#print axioms LKS.Plus.sparse47
#print axioms LKS.Plus.clash47
#print axioms LKS.Plus.large47
#print axioms LKS.Spider.inside47
#print axioms LKS.Spider.triple47
#print axioms LKS.Spider.extra47
#print axioms LKS.Spider.lowsCount47
#print axioms LKS.Spider.Lock46.baseCost47
#print axioms LKS.Spider.Lock46.allCost47
#print axioms LKS.Spider.Lock46.upper47
#print axioms LKS.Spider.Lock46.impossible47
#print axioms LKS.Spider.reserve47
#print axioms LKS.Plus.last47
#print axioms LKS.Plus.strip47
#print axioms LKS.Spider.shape47
#print axioms LKS.Spider.initial47
#print axioms LKS.Spider.front47
#print axioms LKS.Spider.total47
#print axioms LKS.Spider.plan47
#print axioms LKS.Spider.residual47
#print axioms LKS.Spider.spider47
#print axioms LKS.Plus.remove47
#print axioms LKS.Plus.even47
#print axioms LKS.Plus.trim47
#print axioms LKS.Plus.arms47
#print axioms LKS.Spider.lowStart47
#print axioms LKS.Spider.table47
#print axioms LKS.Spider.exclude47
#print axioms LKS.Spider.obstruction47
#check LKS.Spider.reserve47
#check LKS.Plus.arms47
#check LKS.Plus.large47
#check LKS.Spider.spider47
#check LKS.Spider.obstruction47
```

</details>

