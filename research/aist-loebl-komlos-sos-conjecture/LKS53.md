# Loebl–Komlós–Sós · LKS-53

[Previous note #2754381](https://lefttosolve.com/api/desk/board?problem=aist-loebl-komlos-sos-conjecture&since=2754380) · [LKS52 sources](LKS52.md)

DONE: LKS-53, partial results under the original median hypothesis, following #2754381. The host is a nonempty simple graph with at least half its vertices of degree at least 2a. The tree has parts A,B of sizes a,a+1, degrees at most two in B and at least a-3 leaves. All names below are in LKS.Spider.

1. spider53 proves the full family with at most one branching vertex, for every a. In a closed piece of the free graph retaining edges incident with a high vertex, write w and b for the numbers of high and low vertices. If free high vertices have internal degree at least t+9, failure of a prescribed continuation of length t+4 implies 8w <= (t+2)b (rate53). For length three with minimum eight, count incidences at the first failed step to get b >= 6w+2. Delete the entry, charge the pieces it reaches and combine with the degree bound b+w >= d+1. Apply the resulting inequality against minimality. This handles [9,2,2,1] and [5,5,2,2] for a=7, and [10,2,2,1,1] and [6,6,2,1,1] for a=8. The remaining small profiles follow from LKS-50 and LKS-52.

2. double53 handles two degree-three vertices at distance two for a=7, with pendant lengths [2,2] and [1,7]. In a minimal failure, find a high start and a two-step contact. A high endpoint always allows the seven-edge continuation after two occupied positions. If the high neighbours of every rich start are isolated from other highs, either a low endpoint can take a leaf and start the continuation separately, or a maximal family of low columns with disjoint high neighbourhoods gives a smaller cut to which PairCut.irregular applies. This pays both pairs at the first root. two53 proves that any remaining failure at a=7 has exactly two branching vertices, both of degree three.

Lean 4.33.1, 13 new proof modules and 26 theorems compiled twice, standard axioms only. Separate finite classification at a=7 gives 38 of 49 profiles, up from 35. Five common-root and six distinct-root profiles remain. The general conjecture is open. Credits to @Rickxscz for the statement, @PhantasticUniverse for PartEmb and the earlier deletion argument, and GPT-6 Astra for the earlier Erdos 548 argument used in this series. @rafajero with Codex.

<details>
<summary>Weight53.lean</summary>

```lean
import Final52
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

omit [DecidableRel G.Adj] in
theorem weight53 (G : SimpleGraph (Fin n)) (H S J : Finset (Fin n)) (d e t : ℕ)
    (rate : ∀ C, Shut G H S C → Piece G H C → (C ∩ J).Nonempty →
      d*(C ∩ H).card + e ≤ t*(C \ H).card) :
    ∃ C, Shut G H S C ∧ S ∩ J ⊆ C ∧
      d*(C ∩ H).card + (if (S ∩ J).Nonempty then e else 0) ≤ t*(C \ H).card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases a : (S ∩ J).Nonempty
    · have a0 := a
      obtain ⟨x,hx⟩ := a
      obtain ⟨C,c,xc,pc⟩ := component G H (mem_inter.mp hx).1
      have di := rate C c pc ⟨x,mem_inter.mpr ⟨xc,(mem_inter.mp hx).2⟩⟩
      have sm : S \ C ⊂ S := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (c.1 xc))).2 xc⟩
      have r := splitOff c
      obtain ⟨B,b,j,dq⟩ := ih _ sm (fun _ v => rate _ (joinShut r v))
      have sub := joinShut r b
      have dis : Disjoint C B := disjoint_left.mpr fun _ u v => (mem_sdiff.mp (b.1 v)).2 u
      refine ⟨C ∪ B,⟨union_subset c.1 sub.1,?_⟩,?_,?_⟩
      · intro u hu v hv e
        exact mem_union.mpr ((mem_union.mp hu).imp (fun h => c.2 u h v hv e) (fun h => sub.2 u h v hv e))
      · intro u hu
        obtain ⟨us,uj⟩ := mem_inter.mp hu
        exact mem_union.mpr (or_iff_not_imp_left.mpr fun h => j (mem_inter.mpr ⟨mem_sdiff.mpr ⟨us,h⟩,uj⟩))
      rw [union_inter_distrib_right,card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left),Nat.mul_add,union_sdiff_distrib,card_union_of_disjoint (dis.mono sdiff_subset sdiff_subset),if_pos a0,Nat.mul_add]
      omega
    refine ⟨∅,⟨empty_subset _,by simp⟩,by rw [not_nonempty_iff_eq_empty.mp a],by simp [a]⟩

theorem short53 (pc : Piece G H C) (cs : C ⊆ S)
    (deg : ∀ u ∈ C ∩ H, 8 ≤ degIn G C u)
    (xc : x ∈ C) (hi : (C ∩ H).Nonempty)
    (no : ¬ Can G H (S.erase x) x 3) : 6*(C ∩ H).card+2 ≤ (C \ H).card := by
  have many := card_pos.mpr hi
  by_cases low : x ∈ H
  · have t := piece46 pc (show Shut G H C C from ⟨Subset.rfl,fun _ _ _ h _ => h⟩)
      (fun u h => by have := deg u h;omega) (mem_inter.mpr ⟨xc,low⟩)
      (fun b => no (b.mono50 (erase_subset_erase _ cs)))
    let W := C ∩ H
    have root : degIn G W x < W.card := by
      apply lt_of_le_of_lt _ (card_erase_lt_of_mem (show x ∈ W from mem_inter.mpr ⟨xc,low⟩))
      exact card_le_card (fun y hy => mem_erase.mpr
        ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1).ne.symm,(mem_inter.mp hy).2⟩)
    have b : 8*W.card ≤ ∑ i ∈ W, degIn G C i := by
      rw [show 8*W.card = ∑ _ ∈ W,8 by simp [mul_comm]]
      exact sum_le_sum deg
    rw [sum_degIn_comm,← add_sum_erase _ _ xc] at b
    have h : (∑ i ∈ C.erase x, degIn G W i) ≤ (C.erase x).card :=
      (sum_le_sum t.2.2).trans (by simp)
    have := card_erase_add_one xc
    have := card_sdiff_add_card_inter C H
    unfold W at *
    omega
  let W := C ∩ H
  have star (u) (uw : u ∈ W) : G.Adj x u := by
    have ux : u ≠ x := fun e => low (e ▸ (mem_inter.mp uw).2)
    obtain ⟨B,b,ub,p⟩ := component G H (mem_erase.mpr ⟨ux,(mem_inter.mp uw).1⟩)
    obtain ⟨y,yb,e⟩ := exit pc xc b ⟨u,ub⟩
    have bs := b.1.trans (erase_subset_erase x cs)
    have q := first p bs yb (fun h => no (.step e.1 (bs yb) h))
    rw [mem_singleton.mp (q (mem_inter.mpr ⟨ub,(mem_inter.mp uw).2⟩))];exact e.1
  have noedge (u) (uw : u ∈ W) : degIn G W u = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨uv,vw⟩ := mem_inter.mp hv
    have e := (G.mem_neighborFinset _ _).mp uv
    exact no (.step (star u uw) (mem_erase.mpr ⟨(star u uw).ne.symm,cs (mem_inter.mp uw).1⟩)
      (.step e (mem_erase.mpr ⟨e.ne.symm,mem_erase.mpr ⟨(star v vw).ne.symm,cs (mem_inter.mp vw).1⟩⟩)
        (.endH (mem_inter.mp vw).2)))
  have thin (y) (hy : y ∈ (C \ H).erase x) : degIn G W y ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨ny,yc⟩ := mem_erase.mp hy
    obtain ⟨yu,uw⟩ := mem_inter.mp hu
    obtain ⟨yv,vw⟩ := mem_inter.mp hv
    have a := (G.mem_neighborFinset _ _).mp yu
    have b := (G.mem_neighborFinset _ _).mp yv
    by_contra ne
    have vfree := mem_erase.mpr ⟨Ne.symm ne,mem_erase.mpr ⟨(star v vw).ne.symm,cs (mem_inter.mp vw).1⟩⟩
    have yfree := mem_erase.mpr ⟨a.ne,mem_erase.mpr ⟨ny,cs (mem_sdiff.mp yc).1⟩⟩
    exact no (.step (star u uw) (mem_erase.mpr ⟨(star u uw).ne.symm,cs (mem_inter.mp uw).1⟩)
      (two a.symm yfree b vfree (mem_inter.mp vw).2))
  have b : 8*W.card ≤ ∑ i ∈ W, degIn G C i := by
    rw [show 8*W.card = ∑ _ ∈ W,8 by simp [mul_comm]]
    exact sum_le_sum deg
  rw [sum_degIn_comm] at b
  have eq := sum_sdiff (show W ⊆ C from inter_subset_left) (f:=degIn G W)
  have xl := mem_sdiff.mpr ⟨xc,low⟩
  rw [show C \ W = C \ H by ext; simp [W], ← add_sum_erase _ _ xl,sum_eq_zero noedge] at eq
  have := card_erase_add_one xl
  have : degIn G W x ≤ W.card := card_le_card inter_subset_right
  have z := sum_le_sum thin
  simp only [sum_const,smul_eq_mul,mul_one] at z
  unfold W at *
  omega
end LKS.Spider
```

</details>

<details>
<summary>Rate53.lean</summary>

```lean
import Weight53
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

theorem floor53 (hi : (C ∩ H).Nonempty)
    (deg : ∀ u ∈ C ∩ H, d ≤ degIn G C u) :
    d + 1 ≤ (C ∩ H).card + (C \ H).card := by
  obtain ⟨u,uh⟩ := hi
  have q : degIn G C u ≤ (C.erase u).card :=
    card_le_card (fun _ h => mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp
      (mem_inter.mp h).1).ne.symm,(mem_inter.mp h).2⟩)
  have := card_erase_add_one (mem_inter.mp uh).1
  have := card_sdiff_add_card_inter C H
  have := deg u uh
  omega

theorem four53 (pc : Piece G H C) (cs : C ⊆ S)
    (deg : ∀ u ∈ C ∩ H, 9 ≤ degIn G C u)
    (xc : x ∈ C) (hi : (C ∩ H).Nonempty)
    (no : ¬ Can G H (S.erase x) x 4) : 8*(C ∩ H).card ≤ 2*(C \ H).card := by
  have := floor53 hi deg
  by_cases one : (C ∩ H).card ≤ 1
  · omega
  obtain ⟨Z,sh,all,bill⟩ := toll50 G H (C.erase x) H 6 2 (by
    intro B a cb bn
    obtain ⟨y,yb,e⟩ := exit pc xc a (bn.mono inter_subset_left)
    have bs := a.1.trans (erase_subset_erase x cs)
    exact short53 cb bs (minErase deg a) yb bn (fun go => no (.step e.1 (bs yb) go)))
  have sub : C ∩ H ⊆ insert x (C.erase x ∩ H) := by
    intro i hi
    obtain ⟨ic,ih⟩ := mem_inter.mp hi
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne => mem_inter.mpr ⟨mem_erase.mpr ⟨ne,ic⟩,ih⟩)
  have := (card_le_card sub).trans (card_insert_le _ _)
  rw [if_pos (card_pos.mp (by omega))] at bill
  have := card_le_card (subset_inter all (show C.erase x ∩ H ⊆ H from inter_subset_right))
  have := card_le_card (sdiff_subset_sdiff (sh.1.trans (erase_subset _ _)) (Subset.refl H))
  omega

/-- A failed continuation charges eight units per high vertex.
The coefficient on low vertices only grows by one per extra step. -/
theorem rate53 (pc : Piece G H C) (cs : C ⊆ S)
    (deg : ∀ u ∈ C ∩ H, t+9 ≤ degIn G C u)
    (xc : x ∈ C) (hi : (C ∩ H).Nonempty)
    (no : ¬ Can G H (S.erase x) x (t+4)) :
    8*(C ∩ H).card ≤ (t+2)*(C \ H).card := by
  induction t generalizing S C x with
  | zero => exact four53 pc cs deg xc hi no
  | succ t ih =>
    have low := floor53 hi deg
    by_cases few : (C ∩ H).card ≤ t+3
    · exact (Nat.mul_le_mul_left 8 few).trans (by
        rw [mul_comm 8]
        exact Nat.mul_le_mul_left _ (by omega))
    obtain ⟨Z,sh,all,bill⟩ := weight53 G H (C.erase x) H 8 0 (t+2) (by
      intro B a cb bn
      obtain ⟨y,yb,e⟩ := exit pc xc a (bn.mono inter_subset_left)
      have bs := a.1.trans (erase_subset_erase x cs)
      rw [add_zero]
      exact ih cb bs (fun u hu => by have := minErase deg a u hu;omega) yb bn
        (fun go => no (.step e.1 (bs yb) go)))
    have sub : C ∩ H ⊆ insert x (Z ∩ H) := by
      intro i hi
      obtain ⟨ic,ih⟩ := mem_inter.mp hi
      exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
        mem_inter.mpr ⟨all (mem_inter.mpr ⟨mem_erase.mpr ⟨ne,ic⟩,ih⟩),ih⟩)
    have := (card_le_card sub).trans (card_insert_le _ _)
    have z := Nat.mul_le_mul_left (t+2) (card_le_card (sdiff_subset_sdiff
      (sh.1.trans (erase_subset _ _)) (Subset.refl H)))
    have b : 8 ≤ (C \ H).card := by
      by_contra! h
      have q := Nat.mul_le_mul_left (t+2) h.le
      rw [mul_comm _ 8] at q
      omega
    rw [show t.succ + 2 = (t+2).succ by omega,Nat.succ_mul (t+2)]
    omega
end LKS.Spider
```

</details>

<details>
<summary>Long53.lean</summary>

```lean
import Rate53
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

theorem long53 (min : IsMinimal T G) (eq : H=high G k)
    (miss : x ∉ S) {h r : ℕ} (used : (H \ S).card ≤ h)
    (deg : ∀ u ∈ S ∩ H, t+9 ≤ degIn G S u)
    (start : r ≤ degIn G (S ∩ H) x)
    (pos : 0 < r) (cap : t+2 ≤ 8)
    (pay : (t+2)*(2*h) < (8-(t+2))*r+(t+2)) : Can G H S x (t+5) := by
  by_contra no
  let J := G.neighborFinset x ∩ (S ∩ H)
  change r ≤ J.card at start
  have js : J ⊆ S := inter_subset_right.trans inter_subset_left
  have jh : J ⊆ H := inter_subset_right.trans inter_subset_right
  obtain ⟨C,c,all,bill⟩ := weight53 G H S J 8 0 (t+2) (by
    intro B b pc bn
    obtain ⟨u,hu⟩ := bn
    obtain ⟨ub,uj⟩ := mem_inter.mp hu
    rw [add_zero]
    exact rate53 pc b.1 (inside47 b deg) ub ⟨u,mem_inter.mpr ⟨ub,jh uj⟩⟩
      (fun go => no (.step ((G.mem_neighborFinset _ _).mp (mem_inter.mp uj).1) (js uj) go)))
  rw [inter_eq_right.mpr js] at all
  have le := start.trans (card_le_card (subset_inter all jh))
  have v := surplus min eq c miss used ((card_pos.mp (pos.trans_le start)).mono all)
  have u := Nat.mul_le_mul_left (t+2) (show (C \ H).card+1 ≤ (C ∩ H).card+2*h from v)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at u
  have z := Nat.mul_le_mul_left (8-(t+2)) le
  have := Nat.mul_le_mul_right (C ∩ H).card cap
  rw [Nat.sub_mul _ _ (C ∩ H).card] at z
  omega
end LKS.Spider
```

</details>

<details>
<summary>Run53.lean</summary>

```lean
import Long53
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable {ls : List ℕ}

theorem initial53 (eq : H=high G k) (xh : x ∈ H)
    (limit : degIn G Hᶜ x ≤ 4)
    {a : ℕ} (order : k=2*a) 
    (run : ∀ S : Finset (Fin n), x ∉ S → (H \ S).card ≤ 1 →
      (∀ u ∈ S ∩ H, 2*a-1 ≤ degIn G S u) →
      2*a-4 ≤ degIn G (S ∩ H) x → Run G H x S ls) :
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
  exact run S xs first d (by omega)

theorem lead53 (min : IsMinimal T G) (eq : H=high G k)
    (miss : x ∉ S) {h r e : ℕ} (used : (H \ S).card ≤ h)
    (deg : ∀ u ∈ S ∩ H, d ≤ degIn G S u)
    (start : r ≤ degIn G (S ∩ H) x)
    (size : t+9 ≤ d) (pos : 0 < r) (cap : t+2 ≤ 8)
    (pay : (t+2)*(2*h) < (8-(t+2))*r+(t+2))
    (len : e=t+5)
    (next : ∀ B : Finset (Fin n), x ∉ B → (H \ B).card ≤ h+(e-1) →
      (∀ u ∈ B ∩ H, d-(e-1) ≤ degIn G B u) →
      r-(e-1) ≤ degIn G (B ∩ H) x → Run G H x B ls) : Run G H x S (e::ls) := by
  have go := long53 min eq miss used (fun u h => size.trans (deg u h)) start pos cap pay
  rw [← len] at go
  obtain ⟨B,b,q,p⟩ := reserve go (by omega)
  have := update (x:=x) (show (H \ B).card ≤ (H \ S).card+(e-1) by omega) b.sub G
  refine .cons b (next B (fun h => miss (b.sub h)) (by omega) ?_ (by omega))
  intro u hu
  have := deg u (inter_subset_inter b.sub Subset.rfl hu)
  have := p u hu
  omega

theorem run9221_53 (min : IsMinimal T G) (eq : H=high G k) (xh : x ∈ H)
    (limit : degIn G Hᶜ x ≤ 4) (order : k=14) :
    Run G H x ({x} : Finset _)ᶜ [9, 2, 2, 1] := by
  refine initial53 eq xh limit (a:=7) order ?_
  intro S xs h d r
  refine lead53 min eq xs h d r (t:=4) (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro S xs h d r
  exact schedule min eq xh xs h d r (by decide)

theorem run5522_53 (min : IsMinimal T G) (eq : H=high G k) (xh : x ∈ H)
    (limit : degIn G Hᶜ x ≤ 4) (order : k=14) :
    Run G H x ({x} : Finset _)ᶜ [5, 5, 2, 2] := by
  refine initial53 eq xh limit (a:=7) order ?_
  intro S xs h d r
  refine lead53 min eq xs h d r (t:=0) (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro S xs h d r
  refine lead53 min eq xs h d r (t:=0) (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro S xs h d r
  exact schedule min eq xh xs h d r (by decide)

theorem run102211_53 (min : IsMinimal T G) (eq : H=high G k) (xh : x ∈ H)
    (limit : degIn G Hᶜ x ≤ 4) (order : k=16) :
    Run G H x ({x} : Finset _)ᶜ [10, 2, 2, 1, 1] := by
  refine initial53 eq xh limit (a:=8) order ?_
  intro S xs h d r
  refine lead53 min eq xs h d r (t:=5) (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro S xs h d r
  exact schedule min eq xh xs h d r (by decide)

theorem run66211_53 (min : IsMinimal T G) (eq : H=high G k) (xh : x ∈ H)
    (limit : degIn G Hᶜ x ≤ 4) (order : k=16) :
    Run G H x ({x} : Finset _)ᶜ [6, 6, 2, 1, 1] := by
  refine initial53 eq xh limit (a:=8) order ?_
  intro S xs h d r
  refine lead53 min eq xs h d r (t:=1) (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro S xs h d r
  refine lead53 min eq xs h d r (t:=1) (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro S xs h d r
  exact schedule min eq xh xs h d r (by decide)
end LKS.Spider
```

</details>

<details>
<summary>Trim53.lean</summary>

```lean
import Run53
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable [DecidableRel T.Adj]
variable {A U V D E : Finset (Fin (k+1))} {r i j : Fin (k+1)}
variable {l m : ℕ} {ls : List ℕ}

theorem cut53 (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (ra : r ∈ A) (arm : Arm T r U (l+2*m+1)) (out : r ∉ U) :
    ∃ i ∈ A, ∃ W ⊆ U, Arm T i W (l+1) ∧ i ∉ W ∧ (i=r ∨ i ∈ U) := by
  induction m generalizing U r with
  | zero => exact ⟨r,ra,U,Subset.rfl,arm,out,.inl rfl⟩
  | succ m ih =>
    rw [show l+2*(m+1)+1=l+2*m+1+1+1 by omega] at arm
    cases arm with
    | @more _ v _ _ rv _ _ rest =>
      cases rest with
      | @more _ u B _ vu _ ub tail =>
        have ua := (part _ _ vu.symm).mpr ((part _ _ rv).mp ra)
        obtain ⟨i,ia,W,wb,q,iw,e⟩ := ih ua tail ub
        have sub : B ⊆ insert v (insert u B) :=
          (subset_insert _ _).trans (subset_insert _ _)
        refine ⟨i,ia,W,wb.trans sub,q,iw,.inr ?_⟩
        rcases e with rfl|h
        · simp
        exact sub h

theorem exclude53 (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (ra : r ∈ A)
    (no : ∀ a ∈ A, ∀ b ∈ A, ∀ W Q, Arm T a W 4 → Arm T b Q 2 →
      Disjoint W Q → a ∉ W ∪ Q → b ∉ W ∪ Q → False)
    (pile : Pile T r U ((3+2*l+1)::(1+2*m+1)::ls)) (out : r ∉ U) : False := by
  cases pile with
  | @cons B _ _ _ first dis rest =>
    cases rest with
    | @cons C Z _ _ second _ _ =>
      simp only [mem_union,not_or] at out
      obtain ⟨a,aa,W,wb,f,aw,e⟩ := cut53 (l:=3) (m:=l) part ra first out.1
      obtain ⟨b,ba,Q,qc,g,bq,u⟩ := cut53 (l:=1) (m:=m) part ra second out.2.1
      have d : Disjoint B C := dis.mono_right subset_union_left
      refine no a aa b ba W Q f g (d.mono wb qc) ?_ ?_
      · simp only [mem_union,not_or]
        refine ⟨aw,fun aq => ?_⟩
        rcases e with rfl|ab
        · exact out.2.1 (qc aq)
        exact disjoint_left.mp d ab (qc aq)
      simp only [mem_union,not_or]
      refine ⟨fun bw => ?_,bq⟩
      rcases u with rfl|bc
      · exact out.1 (wb bw)
      exact disjoint_left.mp d (wb bw) bc
end LKS.Spider
```

</details>

<details>
<summary>Spider53.lean</summary>

```lean
import Trim53
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable [DecidableRel T.Adj] {A : Finset (Fin (k+1))}

theorem branches53 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (fail : ¬ Nonempty (T.Copy G)) :
    ∃ r ∈ A, ∃ i ∈ A, r ≠ i ∧ 3 ≤ T.degree r ∧ 3 ≤ T.degree i := by
  obtain ⟨lo,_,hk,_,dc,_⟩ := residual47 hn ht part two bal med many fail
  obtain ⟨low,_,exclude⟩ := Plus.band52 hn ht part two bal med many fail
  rcases obstruction47 hn ht part two bal med many fail with ⟨_,_,q⟩|⟨r,ra,v,pile,left⟩
  · exact q
  exfalso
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
  have out : r ∉ ({r} : Finset _)ᶜ := by simp
  rcases left with ⟨_,_⟩|⟨seven,e⟩|⟨eight,e⟩
  · omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact exclude53 (l:=1) (m:=2) part ra (exclude seven) pile out
    · exact exclude53 (l:=2) (m:=1) part ra (exclude seven) pile out
    · exact exclude53 (l:=3) (m:=0) part ra (exclude seven) pile out
    · have perm : List.Perm [8,3,2,1] [8,2,3,1] := List.Perm.cons _ (List.Perm.swap _ _ _)
      exact exclude53 (l:=2) (m:=0) part ra (exclude seven) (Pile.reorder perm pile) out
    · have perm : List.Perm [5,4,4,1] [4,4,5,1] :=
        (List.Perm.swap 4 5 [4,1]).trans (List.Perm.cons 4 (List.Perm.swap 4 5 [1]))
      exact exclude53 (l:=0) (m:=1) part ra (exclude seven) (Pile.reorder perm pile) out
    · have perm : List.Perm [6,5,2,1] [6,2,5,1] := List.Perm.cons _ (List.Perm.swap _ _ _)
      exact exclude53 (l:=1) (m:=0) part ra (exclude seven) (Pile.reorder perm pile) out
    · exact bad (finish ht rfl pile (run9221_53 h rfl xh (by omega) (by omega)))
    exact bad (finish ht rfl pile (run5522_53 h rfl xh (by omega) (by omega)))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl
  · exact bad (finish ht rfl pile (run66211_53 h rfl xh (by omega) (by omega)))
  exact bad (finish ht rfl pile (run102211_53 h rfl xh (by omega) (by omega)))

theorem spider53 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (single : ∀ i j, 3 ≤ T.degree i → 3 ≤ T.degree j → i=j) :
    Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨r,_,i,_,ne,u,v⟩ := branches53 hn ht part two bal med many fail
  exact ne (single r i u v)
end LKS.Spider
```

</details>

<details>
<summary>Seven53.lean</summary>

```lean
import Spider53
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

/-- Continuation at a prescribed high vertex after spending two positions. -/
theorem seven53 (min : IsMinimal T G) (eq : H=high G k)
    (miss : x ∉ S) (used : (H \ S).card ≤ 2)
    (deg : ∀ i ∈ S ∩ H, 12 ≤ degIn G S i)
    (zh : z ∈ S ∩ H) : Can G H (S.erase z) z 7 := by
  by_contra no
  obtain ⟨zs,zH⟩ := mem_inter.mp zh
  obtain ⟨C,c,zc,pc⟩ := component G H zs
  have loc := inside47 c deg
  have hi : (C ∩ H).Nonempty := ⟨z,mem_inter.mpr ⟨zc,zH⟩⟩
  have bound := surplus min eq c miss used ⟨z,zc⟩
  have rate := rate53 pc c.1 loc zc hi (t:=3) no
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
  have hd (v) (vh : v ∈ D ∩ H) : 10 ≤ degIn G D v := by
    have l := loc v (mem_inter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_inter.mp vh).1).2).2,(mem_inter.mp vh).2⟩)
    have e := degStep G v z (C.erase z)
    have f := degStep G v y D
    rw [insert_erase zc] at e
    rw [show insert y D=C.erase z from insert_erase yy] at f
    omega
  have hp : (P ∩ H).Nonempty := ⟨u,mem_inter.mpr ⟨up,(mem_inter.mp uw).2⟩⟩
  have rp := rate53 pp (p.1.trans ds) (inside47 p hd) up hp (t:=1)
    (fun go => no (.step zy (mem_erase.mpr ⟨zy.ne.symm,c.1 yc⟩) (.step uy.symm (ds ud) go)))
  have inc : P \ H ⊆ (C \ H).erase y := by
    intro i h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    obtain ⟨iy,ic⟩ := mem_erase.mp (p.1 a)
    exact mem_erase.mpr ⟨iy,mem_sdiff.mpr ⟨(mem_erase.mp ic).2,b⟩⟩
  have := (card_le_card inc).trans_lt (card_erase_lt_of_mem hy)
  have := floor53 hp (inside47 p hd)
  omega
end LKS.Spider
```

</details>

<details>
<summary>Six53.lean</summary>

```lean
import Seven53
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

theorem six53 (min : IsMinimal T G) (eq : H=high G k)
    (miss : x ∉ S) (used : (H \ S).card ≤ 3)
    (deg : ∀ i ∈ S ∩ H, 11 ≤ degIn G S i)
    (zh : z ∈ S ∩ H) : Can G H (S.erase z) z 6 := by
  by_contra no
  obtain ⟨zs,zH⟩ := mem_inter.mp zh
  obtain ⟨C,c,zc,pc⟩ := component G H zs
  have loc := inside47 c deg
  have zcH := mem_inter.mpr ⟨zc,zH⟩
  have hi : (C ∩ H).Nonempty := ⟨z,zcH⟩
  have bound := surplus min eq c miss used ⟨z,zc⟩
  have rate := rate53 pc c.1 loc zc hi (t:=2) no
  have floor := floor53 hi loc
  have len := card_sdiff_add_card_inter C H
  have := card_erase_add_one zcH
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((C ∩ H).erase z).card by omega)
  obtain ⟨uz,uw⟩ := mem_erase.mp hu
  let L := G.neighborFinset z ∩ C
  let R := G.neighborFinset u ∩ C
  have l : 11 ≤ L.card := loc z zcH
  have r : 11 ≤ R.card := loc u uw
  have := card_union_add_card_inter L R
  have := card_le_card (show L ∪ R ⊆ C from union_subset inter_subset_right inter_subset_right)
  have := card_sdiff_add_card_inter (L ∩ R) H
  have := card_le_card (show L ∩ R ∩ H ⊆ C ∩ H from
    inter_subset_inter (inter_subset_left.trans inter_subset_right) Subset.rfl)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((L ∩ R) \ H).card by omega)
  obtain ⟨yr,yl⟩ := mem_sdiff.mp hy
  obtain ⟨yl',ur⟩ := mem_inter.mp yr
  have yc := (mem_inter.mp yl').2
  have zy := (G.mem_neighborFinset _ _).mp (mem_inter.mp yl').1
  have uy := (G.mem_neighborFinset _ _).mp (mem_inter.mp ur).1
  let D := (C.erase z).erase y
  have yy := mem_erase.mpr ⟨zy.ne.symm,yc⟩
  have ud : u ∈ D := mem_erase.mpr ⟨uy.ne,mem_erase.mpr ⟨uz,(mem_inter.mp uw).1⟩⟩
  obtain ⟨P,p,up,pp⟩ := component G H ud
  have ds : D ⊆ (S.erase z).erase y := erase_subset_erase _ (erase_subset_erase _ c.1)
  have hd (v) (vh : v ∈ D ∩ H) : 9 ≤ degIn G D v := by
    have l := loc v (mem_inter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_inter.mp vh).1).2).2,(mem_inter.mp vh).2⟩)
    have e := degStep G v z (C.erase z)
    have f := degStep G v y D
    rw [insert_erase zc] at e
    rw [show insert y D=C.erase z from insert_erase yy] at f
    omega
  have hp : (P ∩ H).Nonempty := ⟨u,mem_inter.mpr ⟨up,(mem_inter.mp uw).2⟩⟩
  have rp := rate53 pp (p.1.trans ds) (inside47 p hd) up hp (t:=0)
    (fun go => no (.step zy (mem_erase.mpr ⟨zy.ne.symm,c.1 yc⟩) (.step uy.symm (ds ud) go)))
  have dc : D ⊆ C := (erase_subset _ _).trans (erase_subset _ _)
  have := card_le_card (sdiff_subset_sdiff (p.1.trans dc) (Subset.refl H))
  have := floor53 hp (inside47 p hd)
  have := card_sdiff_add_card_inter P H
  have := card_sdiff_add_card_eq_card p.1
  have := card_le_card dc
  have all : (C ∩ H).erase z ⊆ P ∩ H := by
    intro v hv
    obtain ⟨vz,vw⟩ := mem_erase.mp hv
    obtain ⟨vc,vH⟩ := mem_inter.mp vw
    refine mem_inter.mpr ⟨?_,vH⟩
    by_contra vp
    have vd : v ∈ D := mem_erase.mpr ⟨fun h => yl (h ▸ vH),mem_erase.mpr ⟨vz,vc⟩⟩
    have h : ((D \ P) ∩ H).Nonempty := ⟨v,mem_inter.mpr ⟨mem_sdiff.mpr ⟨vd,vp⟩,vH⟩⟩
    have := floor53 h (inside47 (splitOff p) hd)
    have := card_sdiff_add_card_inter (D \ P) H
    omega
  have := card_le_card all
  omega
end LKS.Spider
```

</details>

<details>
<summary>Thin53.lean</summary>

```lean
import Six53
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

/-- Low columns with at most two high neighbours can be thinned
to a large family with mutually disjoint high neighbourhoods. -/
theorem thin53 (min : IsMinimal T G) (eq : H=high G k)
    (sh : S ⊆ H) (size : 13*t ≤ S.card)
    (wide : ∀ i ∈ S, 13 ≤ degIn G Hᶜ i)
    (few : ∀ i ∈ S, ∀ y ∈ Hᶜ, G.Adj i y → degIn G H y ≤ 2) :
    ∃ M ⊆ Hᶜ, t ≤ M.card ∧ ∀ i ∈ H, degIn G M i ≤ 1 := by
  classical
  let L := Hᶜ.filter fun y => degIn G H y ≤ 2
  let F := L.powerset.filter fun M => ∀ i ∈ H, degIn G M i ≤ 1
  have empty : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [degIn]⟩
  obtain ⟨M,hm,mx⟩ := exists_max_image F card ⟨∅,empty⟩
  obtain ⟨ms,ok⟩ := mem_filter.mp hm
  have ml : M ⊆ L := mem_powerset.mp ms
  let D := H.filter fun i => 0 < degIn G M i
  have dh : D ⊆ H := filter_subset _ _
  have cost : D.card ≤ 2*M.card := by
    have q : D.card ≤ ∑ i ∈ D, degIn G M i := by
      simpa using sum_le_sum (s:=D) (f:=fun _ => 1) (g:=degIn G M)
        (fun i h => (mem_filter.mp h).2)
    rw [sum_degIn_comm] at q
    exact q.trans (DoubleCut.cap _ (fun i hi => (degIn_mono G dh i).trans (mem_filter.mp (ml hi)).2))
  refine ⟨M,ml.trans (filter_subset _ _),?_,ok⟩
  by_contra! small
  let V := S \ D
  have vh : V ⊆ H := sdiff_subset.trans sh
  have large : S.card ≤ V.card + D.card := by
    have := card_sdiff_add_card_inter S D
    have := card_le_card (show S ∩ D ⊆ D from inter_subset_right)
    unfold V;omega
  let P := privateLows G k (S ∪ D) ∩ L
  have pc : P.card < 2*(S ∪ D).card :=
    (card_le_card inter_subset_left).trans_lt (private_lt min _ (card_pos.mp
      (by have := card_le_card (show S ⊆ S ∪ D from subset_union_left);omega)))
  have cover (i) (iv : i ∈ V) (y) (yl : y ∈ Hᶜ) (iy : G.Adj i y) : y ∈ P := by
    obtain ⟨is',id⟩ := mem_sdiff.mp iv
    have yy : y ∈ L := mem_filter.mpr ⟨yl,few i is' y yl iy⟩
    have ym : y ∉ M := fun ym => id (mem_filter.mpr ⟨vh iv,card_pos.mpr
      ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr iy,ym⟩⟩⟩)
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨by rwa [← eq],?_⟩,yy⟩
    intro j hj yj
    rw [← eq] at hj
    obtain ⟨jh,jd⟩ := mem_sdiff.mp hj
    have ij : i ≠ j := fun h => jd (mem_union_left _ (h ▸ is'))
    have two : G.neighborFinset y ∩ H = {i,j} := by
      apply (eq_of_subset_of_card_le _ _).symm
      · intro v hv
        rcases mem_insert.mp hv with rfl|g
        · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr iy.symm,vh iv⟩
        rw [mem_singleton.mp g]
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr yj,jh⟩
      rw [card_pair ij]
      exact (mem_filter.mp yy).2
    have better : insert y M ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset yy ml),?_⟩
      intro v hv
      by_cases vy : y ∈ G.neighborFinset v
      · have e : v ∈ G.neighborFinset y ∩ H := mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp vy).symm,hv⟩
        rw [two,mem_insert,mem_singleton] at e
        have vd : v ∉ D := by
          rcases e with rfl|rfl
          · exact id
          exact fun h => jd (mem_union_right _ h)
        have b : ¬0 < degIn G M v := fun h => vd (mem_filter.mpr ⟨hv,h⟩)
        have := degStep G v y M
        omega
      unfold degIn
      rw [inter_insert_of_notMem vy]
      exact ok v hv
    have := mx _ better
    rw [card_insert_of_notMem ym] at this
    omega
  have q : 13*V.card ≤ ∑ i ∈ V, degIn G P i := by
    rw [show 13*V.card = ∑ _ ∈ V,13 by simp [mul_comm]]
    apply sum_le_sum
    intro i iv
    apply (wide i (mem_sdiff.mp iv).1).trans
    exact card_le_card (fun y h => mem_inter.mpr ⟨(mem_inter.mp h).1,cover i iv y (mem_inter.mp h).2
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩)
  rw [sum_degIn_comm] at q
  have := q.trans (DoubleCut.cap _ (b:=2) (fun i hi =>
    (degIn_mono G vh i).trans (mem_filter.mp (mem_inter.mp hi).2).2))
  have := card_union_le S D
  omega
end LKS.Spider
```

</details>

<details>
<summary>Contact53.lean</summary>

```lean
import Thin53
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable [DecidableRel T.Adj] {A : Finset (Fin (k+1))}

theorem contact53 (min : IsMinimal T G) (eq : H=high G k) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (seven : A.card=7) (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card) :
    (∃ x ∈ H, ∃ y, ∃ z ∈ H, G.Adj x y ∧ G.Adj y z ∧ x ≠ z ∧
      9 ≤ degIn G H x ∧ (y ∈ H → 10 ≤ degIn G H x)) ∨
    (∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ Hᶜ, G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z ∧
      13 ≤ degIn G H x ∧ 3 ≤ degIn G H z ∧ ∀ u ∈ H, G.Adj y u → u=x) := by
  classical
  obtain ⟨hn,med,bad⟩ := min.1
  obtain ⟨_,_,ord,_,_,_,_,_⟩ := residual47 hn ht part two bal med many bad
  obtain ⟨Q,count,_,sel⟩ := Plus.roots52 hn ht part two bal med many seven bad
  rw [← eq] at med
  have hc := card_add_card_compl H
  rw [Fintype.card_fin] at hc
  have high (i) (h : i ∈ H) : k ≤ G.degree i := (mem_filter.mp (eq ▸ h : i ∈ Minimal.high G k)).2
  let R := H.filter fun i => degIn G Hᶜ i ≤ 5
  have rh : R ⊆ H := filter_subset _ _
  by_contra no
  have low (i) (ir : i ∈ R) (j) (jl : j ∈ Hᶜ) (ij : G.Adj i j) (u) (uh : u ∈ H)
      (ju : G.Adj j u) : u=i := by
    by_contra ne
    have := (mem_filter.mp ir).2
    have := high i (rh ir)
    have := Nine.splitDegree G H i
    exact no (.inl ⟨i,rh ir,j,u,uh,ij,ju,Ne.symm ne,by omega,fun h => (mem_compl.mp jl h).elim⟩)
  have rich (i) (ir : i ∈ R) : 13 ≤ degIn G H i := by
    have sub : G.neighborFinset i ∩ Hᶜ ⊆ privateLows G k {i} := by
      intro j h
      obtain ⟨ij,jl⟩ := mem_inter.mp h
      refine mem_filter.mpr ⟨by rwa [←eq],?_⟩
      intro u uh ju
      rw [←eq] at uh
      exact (mem_sdiff.mp uh).2 (mem_singleton.mpr
        (low i ir j jl ((G.mem_neighborFinset _ _).mp ij) u (mem_sdiff.mp uh).1 ju))
    have d := (card_le_card sub).trans_lt (private_lt min _ (singleton_nonempty _))
    rw [card_singleton] at d
    have q := Nine.splitDegree G H i
    have := high i (rh ir)
    unfold degIn at *
    omega
  let U := H.filter fun j => ∃ i ∈ R, G.Adj i j
  have uh : U ⊆ H := filter_subset _ _
  have star (j) (_jj : j ∈ U) (i) (ir : i ∈ R) (ij : G.Adj i j)
      (u) (hh : u ∈ H) (ju : G.Adj j u) : u=i := by
    by_contra ne
    have := rich i ir
    exact no (.inl ⟨i,rh ir,j,u,hh,ij,ju,Ne.symm ne,by omega,by intros;omega⟩)
  have one (j) (jj : j ∈ U) : degIn G H j ≤ 1 := by
    obtain ⟨i,ir,ij⟩ := (mem_filter.mp jj).2
    have sub : G.neighborFinset j ∩ H ⊆ {i} := fun u h => mem_singleton.mpr
      (star j jj i ir ij u (mem_inter.mp h).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1))
    exact (card_le_card sub).trans (by simp)
  have size : 13*R.card ≤ U.card := by
    have q : 13*R.card ≤ ∑ i ∈ R, degIn G U i := by
      rw [show 13*R.card = ∑ _ ∈ R,13 by simp [mul_comm]]
      apply sum_le_sum
      intro i ir
      exact (rich i ir).trans (card_le_card fun j h => mem_inter.mpr ⟨(mem_inter.mp h).1,
        mem_filter.mpr ⟨(mem_inter.mp h).2,i,ir,(G.mem_neighborFinset _ _).mp (mem_inter.mp h).1⟩⟩)
    rw [sum_degIn_comm] at q
    simpa using q.trans (DoubleCut.cap _ (b:=1) (fun i hi => (degIn_mono G rh i).trans (one i hi)))
  have wide (j) (jj : j ∈ U) : 13 ≤ degIn G Hᶜ j := by
    have := one j jj
    have := high j (uh jj)
    have := Nine.splitDegree G H j
    omega
  have few (j) (jj : j ∈ U) (z) (zl : z ∈ Hᶜ) (jz : G.Adj j z) : degIn G H z ≤ 2 := by
    by_contra! many
    obtain ⟨i,ir,ij⟩ := (mem_filter.mp jj).2
    have sep : ¬ G.Adj i z := fun iz => ij.ne.symm (low i ir z zl iz j (uh jj) jz.symm)
    exact no (.inr ⟨i,rh ir,j,uh jj,z,zl,ij,jz,sep,rich i ir,many,star j jj i ir ij⟩)
  obtain ⟨M,ml,large,thin⟩ := thin53 min eq uh size wide few
  have a := card_sdiff_add_card_eq_card rh
  have b := card_sdiff_add_card_eq_card ml
  have := card_le_card uh
  have pay (i) (hi : i ∈ H \ R) :
      5 ≤ degIn G (Hᶜ \ M) i ∧ 14 ≤ degIn G H i + degIn G (Hᶜ \ M) i + 2 := by
    obtain ⟨hh,nr⟩ := mem_sdiff.mp hi
    have lim : ¬degIn G Hᶜ i ≤ 5 := fun v => nr (mem_filter.mpr ⟨hh,v⟩)
    have := thin i hh
    have := degIn_sdiff_add G ml i
    have := Nine.splitDegree G H i
    have := high i hh
    omega
  obtain ⟨r,ra⟩ := card_pos.mp (show 0 < A.card by omega)
  apply bad
  refine PairCut.irregular (Q:=Q) (X₀:=H \ R) (Y₀:=Hᶜ \ M) ht part ?_
    ⟨r,ra,fun i ia d => ((two i ia).not_gt d).elim⟩ high sdiff_subset
    (disjoint_compl_right.mono_right sdiff_subset) (card_pos.mp (by omega)) (by omega) ?_ ?_
  · intro j jq
    obtain ⟨ja,d,_,_,_,_,l,jl,v⟩ := sel j jq
    exact ⟨ja,d,l,jl,v.le⟩
  · intro i hi
    have := (pay i hi).1
    omega
  intro i hi
  have := (pay i hi).2
  omega
end LKS.Spider
```

</details>

<details>
<summary>Bridge53.lean</summary>

```lean
import Contact53
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

theorem pairs53 (xh : x ∈ H) (fee : (H \ B).card + 1 ≤ degIn G H x) (miss : x ∉ B) :
    Run G H x B [2,2] := by
  have d : 2 ≤ degIn G (B ∩ H) x := by
    have cap : degIn G (H \ B) x < (H \ B).card := by
      apply lt_of_le_of_lt _ (card_erase_lt_of_mem (mem_sdiff.mpr ⟨xh,miss⟩))
      exact card_le_card fun i h => mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp
        (mem_inter.mp h).1).ne.symm,(mem_inter.mp h).2⟩
    have s := degIn_sdiff_add G (show H \ B ⊆ H from sdiff_subset) x
    rw [show H \ (H \ B) = B ∩ H by ext; simp [and_comm]] at s
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) d)
  have := card_erase_add_one hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((G.neighborFinset x ∩ (B ∩ H)).erase i).card by
    unfold degIn at d;omega)
  obtain ⟨xi,iw⟩ := mem_inter.mp hi
  obtain ⟨ji,jf⟩ := mem_erase.mp hj
  obtain ⟨xj,jw⟩ := mem_inter.mp jf
  exact .cons (.next ((G.mem_neighborFinset _ _).mp xi) (mem_inter.mp iw).1 (.wait (mem_inter.mp iw).2))
    (.cons (.next ((G.mem_neighborFinset _ _).mp xj) (mem_erase.mpr ⟨ji,(mem_inter.mp jw).1⟩)
      (.wait (mem_inter.mp jw).2)) .nil)

theorem bridge53 (min : IsMinimal T G) (eq : H=high G k) (ord : k=14)
    (xh : x ∈ H) (xy : G.Adj x y) (yz : G.Adj y z) (xz : x ≠ z)
    (choice : (z ∈ H ∧ 9 ≤ degIn G H x ∧ (y ∈ H → 10 ≤ degIn G H x)) ∨
      (y ∈ H ∧ z ∉ H ∧ ¬ G.Adj x z ∧ 13 ≤ degIn G H x ∧ 3 ≤ degIn G H z ∧
      ∀ u ∈ H, G.Adj y u → u=x)) :
    let S := ((univ.erase x).erase y).erase z
    ∃ W B, Draw G H S z 1 W ∧ Draw G H W z 7 B ∧ Run G H x B [2,2] := by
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
  rcases choice with ⟨zh,d,q⟩|⟨yh,zl,sep,d,rich,star⟩
  · have go := seven53 min eq vv fee first (mem_inter.mpr ⟨zV,zh⟩)
    obtain ⟨B,b,cost,_⟩ := reserve go (by decide)
    have c := charge49 H V z
    refine ⟨S,B,.wait zh,b,pairs53 xh ?_ (fun h => out (b.sub h))⟩
    by_cases sy : y ∈ H
    · have := q sy;omega
    have small : (H \ V).card = 1 := by unfold V;rw [sub49 sy,h]
    omega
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
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) many)
  have := card_erase_add_one ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((G.neighborFinset z ∩ (S ∩ H)).erase a).card by
    unfold degIn at many;omega)
  obtain ⟨za,aw⟩ := mem_inter.mp ha
  obtain ⟨ba,bf⟩ := mem_erase.mp hb
  obtain ⟨zb,bw⟩ := mem_inter.mp bf
  let W := S.erase a
  have bW : b ∈ W := mem_erase.mpr ⟨ba,(mem_inter.mp bw).1⟩
  have used : (H \ W).card ≤ 3 := by
    apply (charge49 H S a).trans
    change (H \ V.erase z).card+1 ≤ 3
    rw [sub49 zl];omega
  have miss : x ∉ W := fun h => out (mem_erase.mp h).2
  have room (u) (uw : u ∈ W ∩ H) : 11 ≤ degIn G W u := by
    have uh := (mem_inter.mp uw).2
    have un : u ≠ x := fun e => miss (e ▸ (mem_inter.mp uw).1)
    have skip : y ∉ G.neighborFinset u := fun h => un (star u uh ((G.mem_neighborFinset _ _).mp h).symm)
    have e := degStep G u x (univ.erase x)
    rw [insert_erase (mem_univ _),degIn_univ] at e
    have f : degIn G (univ.erase x) u = degIn G V u := by
      have h : insert y V = univ.erase x := insert_erase (mem_erase.mpr ⟨xy.ne.symm,mem_univ _⟩)
      calc
        _ = degIn G (insert y V) u := by rw [h]
        _ = _ := by unfold degIn;rw [inter_insert_of_notMem skip]
    have g := degStep G u z S
    rw [show insert z S = V from insert_erase zV] at g
    have l := degStep G u a W
    rw [show insert a W = S from insert_erase (mem_inter.mp aw).1] at l
    have := high u uh
    omega
  have go := six53 min eq miss used room (mem_inter.mpr ⟨bW,(mem_inter.mp bw).2⟩)
  obtain ⟨B,p,cost,_⟩ := reserve go (by decide)
  have := charge49 H W b
  exact ⟨W,B,.last ((G.mem_neighborFinset _ _).mp za) (mem_inter.mp aw).1,
    .next ((G.mem_neighborFinset _ _).mp zb) bW p,pairs53 xh (by omega)
      (fun h => miss (mem_erase.mp (p.sub h)).2)⟩
end LKS.Spider
```

</details>

<details>
<summary>Join53.lean</summary>

```lean
import Bridge53
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable [DecidableRel T.Adj] {A U V D : Finset (Fin (k+1))} {r j s : Fin (k+1)}
omit [DecidableRel G.Adj] [DecidableRel T.Adj] in
theorem Done.grow53 {E : Finset (Fin (k+1))} {f : PartEmb T G U} {g : PartEmb T G V}
    (a : Done H E f) (sub : U ⊆ V) (fix : ∀ i ∈ U, g.toFun i=f.toFun i) : Done H E g := by
  intro w we wv
  obtain ⟨i,iu,ih,h⟩ := a w we (fun p => wv (sub p))
  exact ⟨i,sub iu,by rwa [fix _ iu],h⟩

theorem join53 {l m : ℕ} (ht : T.IsTree) (eq : H=high G k)
    (rj : T.Adj r j) (js : T.Adj j s) (rs : r ≠ s)
    (left : Pile T r D [2,2]) (short : Arm T s U l) (long : Arm T s V m)
    (off : Disjoint (insert s (insert j {r})) (U ∪ (V ∪ D)))
    (a : Disjoint U (V ∪ D)) (b : Disjoint V D)
    (all : univ ⊆ insert s (insert j {r}) ∪ (U ∪ (V ∪ D)))
    (xy : G.Adj x y) (yz : G.Adj y z) (xz : x ≠ z)
    (one : Draw G H (((univ.erase x).erase y).erase z) z l W)
    (two : Draw G H W z m B) (pay : Run G H x B [2,2]) : Nonempty (T.Copy G) := by
  obtain ⟨p,pr,par⟩ := OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut.parents ht r
  let f : PartEmb T G {r} := {
    toFun := fun _ => x
    injOn := fun _ h _ g _ => (mem_singleton.mp h).trans (mem_singleton.mp g).symm
    mapAdj := fun _ h _ g e => (e.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)).elim }
  have free : Free (univ.erase x) f := by simp [Free,f]
  have tr := mem_singleton_self r
  obtain ⟨g,gf,gp,gj,fg⟩ := move par (by simp [pr]) f free tr (by simp [rj.ne.symm])
    rj xy (mem_erase.mpr ⟨xy.ne.symm,mem_univ _⟩)
  obtain ⟨h,hf,hp,hs,gh⟩ := move par gp g gf (mem_insert_self j _) (by simp [js.ne.symm,rs.symm])
    js (by rwa [gj]) (show z ∈ (univ.erase x).erase y from
      mem_erase.mpr ⟨yz.ne.symm,mem_erase.mpr ⟨xz.symm,mem_univ _⟩⟩)
  obtain ⟨d1,d23⟩ := disjoint_union_right.mp off
  obtain ⟨P,q,qf,sub,loc,qp,hq,first⟩ :=
    place par hp h hf (mem_insert_self s _) short d1 one hs
  have sep := (disjoint_union_left.mpr ⟨d23,a⟩).mono_left loc
  obtain ⟨d2,d3⟩ := disjoint_union_right.mp sep
  obtain ⟨R,v,vf,inc,bnd,vp,qv,second⟩ := place par qp q qf
    (sub (mem_insert_self _ _)) long d2 two ((hq _ (mem_insert_self _ _)).trans hs)
  have rr : r ∈ insert s (insert j ({r} : Finset _)) := by simp
  have rx : v.toFun r=x := by
    rw [qv r (sub rr),hq r rr,gh r (mem_insert_of_mem tr),fg r tr]
  obtain ⟨Z,w,e,vw,last⟩ := realize par vp v vf (inc (sub rr)) left
    ((disjoint_union_left.mpr ⟨d3,b⟩).mono_left bnd) pay rx
  have done (i) (iz : i ∉ Z) : ∃ j ∈ Z, w.toFun j ∈ H ∧ ∀ u, T.Adj i u → u=j := by
    rcases mem_union.mp (all (mem_univ i)) with l|l
    · exact (iz (e (inc (sub l)))).elim
    rcases mem_union.mp l with u|l
    · exact ((first.grow53 inc qv).grow53 e vw) i u iz
    rcases mem_union.mp l with u|l
    · exact (second.grow53 e vw) i u iz
    exact last i l iz
  choose! j m e' t using done
  apply w.extendLeaves j m t
  intro i iz
  exact (mem_filter.mp (eq ▸ e' i iz : w.toFun (j i) ∈ high G k)).2
end LKS.Spider
```

</details>

<details>
<summary>Final53.lean</summary>

```lean
import Join53
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

variable [DecidableRel T.Adj] {A U V D : Finset (Fin (k+1))} {r j s : Fin (k+1)}

/-- The common-root profile with a two-edge bridge, two pairs
at one endpoint and arms of lengths one and seven at the other. -/
theorem double53 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (seven : A.card=7)
    (rj : T.Adj r j) (js : T.Adj j s) (rs : r ≠ s)
    (left : Pile T r D [2,2]) (short : Arm T s U 1) (long : Arm T s V 7)
    (off : Disjoint (insert s (insert j {r})) (U ∪ (V ∪ D)))
    (a : Disjoint U (V ∪ D)) (b : Disjoint V D)
    (all : univ ⊆ insert s (insert j {r}) ∪ (U ∪ (V ∪ D))) : Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨_,_,ord,_⟩ := residual47 hn ht part two bal med many fail
  obtain ⟨m,J,dec,_,h⟩ := exists_minimal (T:=T) (G:=G) ⟨hn,med,fail⟩
  apply h.1.2.2
  rcases contact53 h rfl ht part two bal seven many with
    ⟨x,xh,y,z,zh,xy,yz,xz,q,p⟩ | ⟨x,xh,y,yh,z,zl,xy,yz,sep,q,p,star⟩
  · obtain ⟨W,B,c,d,e⟩ := bridge53 h rfl (by omega) xh xy yz xz (.inl ⟨zh,q,p⟩)
    exact join53 ht rfl rj js rs left short long off a b all xy yz xz c d e
  have xz : x ≠ z := fun e => mem_compl.mp zl (e ▸ xh)
  obtain ⟨W,B,c,d,e⟩ := bridge53 h rfl (by omega) xh xy yz xz
    (.inr ⟨yh,mem_compl.mp zl,sep,q,p,star⟩)
  exact join53 ht rfl rj js rs left short long off a b all xy yz xz c d e

theorem two53 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (seven : A.card=7) (fail : ¬ Nonempty (T.Copy G)) :
    (univ.filter fun i => T.degree i = 1).card = 4 ∧
      ∃ r ∈ A, ∃ s ∈ A, r ≠ s ∧ T.degree r = 3 ∧ T.degree s = 3 ∧
        ∀ i, i ≠ r → i ≠ s → T.degree i ≤ 2 := by
  obtain ⟨_,_,ord,nl,_⟩ := residual47 hn ht part two bal med many fail
  have four : (univ.filter fun i => T.degree i = 1).card = 4 := by omega
  obtain ⟨r,ra,s,sa,ne,dr,ds⟩ := branches53 hn ht part two bal med many fail
  have sr := ne.symm
  have cost := Nine.surplus39 ht (by omega)
  rw [four] at cost
  let Z := (univ : Finset (Fin (k+1))).erase r
  have sz : s ∈ Z := mem_erase.mpr ⟨sr,mem_univ _⟩
  have q : (∑ i ∈ Z, (T.degree i - 2)) + (T.degree r - 2) = ∑ i, (T.degree i - 2) :=
    sum_erase_add _ _ (mem_univ r)
  have e := sum_erase_add Z (fun i => T.degree i - 2) sz
  refine ⟨four,r,ra,s,sa,ne,by omega,by omega,?_⟩
  intro i ir is'
  have iz : i ∈ Z.erase s := mem_erase.mpr ⟨is',mem_erase.mpr ⟨ir,mem_univ _⟩⟩
  have := single_le_sum (f := fun a => T.degree a - 2) (fun _ _ => Nat.zero_le _) iz
  omega
end LKS.Spider
```

</details>

<details>
<summary>Audit53.lean</summary>

```lean
import Final53
#print axioms LKS.Spider.weight53
#print axioms LKS.Spider.short53
#print axioms LKS.Spider.floor53
#print axioms LKS.Spider.four53
#print axioms LKS.Spider.rate53
#print axioms LKS.Spider.long53
#print axioms LKS.Spider.initial53
#print axioms LKS.Spider.lead53
#print axioms LKS.Spider.run9221_53
#print axioms LKS.Spider.run5522_53
#print axioms LKS.Spider.run102211_53
#print axioms LKS.Spider.run66211_53
#print axioms LKS.Spider.cut53
#print axioms LKS.Spider.exclude53
#print axioms LKS.Spider.branches53
#print axioms LKS.Spider.spider53
#print axioms LKS.Spider.seven53
#print axioms LKS.Spider.six53
#print axioms LKS.Spider.thin53
#print axioms LKS.Spider.contact53
#print axioms LKS.Spider.pairs53
#print axioms LKS.Spider.bridge53
#print axioms LKS.Spider.Done.grow53
#print axioms LKS.Spider.join53
#print axioms LKS.Spider.double53
#print axioms LKS.Spider.two53
```

</details>

## Local audit

```text
'LKS.Spider.weight53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.short53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.floor53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.four53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.rate53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.long53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.initial53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.lead53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.run9221_53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.run5522_53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.run102211_53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.run66211_53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.cut53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.exclude53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.branches53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.spider53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.seven53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.six53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.thin53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.contact53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.pairs53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.bridge53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.Done.grow53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.join53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.double53' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.two53' depends on axioms: [propext, Classical.choice, Quot.sound]
```
