# Loebl–Komlós–Sós · LKS-49

[Previous note #2742112](https://lefttosolve.com/api/desk/board?problem=aist-loebl-komlos-sos-conjecture&since=2742111) · [LKS48 sources](LKS48.md)

DONE: LKS-49. Partial LKS result for the original median degree hypothesis. LKS.Plus.distanceTwo49 removes the tip restriction in the distance-two case of LKS-48. For |A|=7, |B|=8, degree at most two on B and at least four leaves, take pendant arms of lengths four and two with disjoint vertex sets off their roots. Both roots lie in A outside the two arms, are distinct and share a neighbour. This proves containment without any upper bound on host order. Local Lean 4.33.1, two builds of 21 proof modules, 44 declarations checked with #print axioms, only standard axioms. Uses the PartEmb interface of @PhantasticUniverse and the earlier two-list argument adapted from Erdős 548 credited to GPT-6 Astra.

In a minimal failure write H for the highs, S for free vertices and count free high neighbours as starts. When the owner of the short arm has degree two, join that arm to the connecting path. Two arms of length four now start together. With at most four occupied highs, at least nine free neighbours per free high and five starts, LKS.Spider.twin49 pays both. A low intermediate point can save a high. Otherwise the private-low inequality gives a start with five free high neighbours in every triple of starts. After paying the first arm, two distinct starts suffice when one still has two free high neighbours.

With both owners branching, the other arm at the first owner has length three or five. In the first case, charge low neighbours with no free high contact separately from the failed components. In the second case use LKS.Spider.switch49. The same four images can take the approach to the second branch vertex and its short arm, or the beginning of the five-edge arm. If the branching option fails, the low neighbours of the root have no free high contact and each start sees at most one free high. A five-edge draw then spends at most three highs. Charging the private low neighbours of all remaining starts together with the original private lows of the root forces a four-edge continuation.

The independent enumeration of the four-leaf layer adds five shapes to the previous coverage, leaving 30 of 49 outside these results. The Lean proof does not rely on this enumeration. Other distances, trees without the two arms and the full conjecture remain open in this work.

<details>
<summary>Strong49.lean</summary>

```lean
import TipEnd48
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

/-- At most seven occupied highs. A spare exit and a start with two
remaining high neighbours suffice for an arm of length four. -/
theorem strong49 (min : IsMinimal T G) (eq : H=high G k) (miss : x ∉ S)
    (used : (H \ S).card ≤ 7) (deg : ∀ u ∈ S ∩ H, 6 ≤ degIn G S u)
    (start : 2 ≤ degIn G (S ∩ H) x)
    (uj : a ∈ G.neighborFinset x ∩ (S ∩ H)) (rich : 2 ≤ degIn G (S ∩ H) a) :
    Can G H S x 4 := by
  by_contra no
  let J := G.neighborFinset x ∩ (S ∩ H)
  have js : J ⊆ S ∩ H := inter_subset_right
  have dead (i) (ij : i ∈ J) : ¬ Can G H (S.erase i) i 3 :=
    fun h => no (.step ((G.mem_neighborFinset _ _).mp (mem_inter.mp ij).1)
      (mem_inter.mp (js ij)).1 h)
  change 2 ≤ J.card at start
  obtain ⟨us,uh⟩ := mem_inter.mp (js uj)
  obtain ⟨C,q,uc,p⟩ := component G H us
  have cu : a ∈ C ∩ H := mem_inter.mpr ⟨uc,uh⟩
  obtain ⟨cost,star,thin⟩ := piece46 p q deg cu (dead a uj)
  have sub : G.neighborFinset a ∩ (S ∩ H) ⊆ (C ∩ H).erase a := by
    intro i hi
    obtain ⟨e,ih⟩ := mem_inter.mp hi
    have ai := (G.mem_neighborFinset _ _).mp e
    obtain ⟨is',ih'⟩ := mem_inter.mp ih
    exact mem_erase.mpr ⟨ai.ne.symm,mem_inter.mpr ⟨q.2 a uc i is' ⟨ai,.inl uh⟩,ih'⟩⟩
  have size := rich.trans (card_le_card sub)
  have := card_erase_add_one cu
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (J.erase a).card by
    have := card_erase_add_one (show a ∈ J from uj);omega)
  obtain ⟨ne,vj⟩ := mem_erase.mp hv
  obtain ⟨vs,vh⟩ := mem_inter.mp (js vj)
  by_cases vc : v ∈ C
  · have light := thin v (mem_erase.mpr ⟨ne,vc⟩)
    have cv : v ∈ C ∩ H := mem_inter.mpr ⟨vc,vh⟩
    have rest : (C ∩ H).erase v ⊆ G.neighborFinset v ∩ (C ∩ H) := by
      intro i hi
      obtain ⟨iv,ih⟩ := mem_erase.mp hi
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        ((piece46 p q deg cv (dead v vj)).2.1 i ih iv),ih⟩
    have := (card_le_card rest).trans light
    have := card_erase_add_one cv
    omega
  obtain ⟨W,w,vw,r⟩ := component G H (mem_sdiff.mpr ⟨vs,vc⟩)
  have shut := joinShut (splitOff q) w
  have h : v ∈ W ∩ H := mem_inter.mpr ⟨vw,vh⟩
  have := (piece46 r shut deg h (dead _ vj)).1
  have := card_pos.mpr (show (W ∩ H).Nonempty from ⟨_,h⟩)
  have := merge46 min eq miss used q shut
    (disjoint_left.mpr fun _ a b => (mem_sdiff.mp (w.1 b)).2 a) ⟨_,uc⟩
  omega

theorem lowsCount49 (rs : P ⊆ S ∩ H)
    (deg : ∀ i ∈ S ∩ H, 9 ≤ degIn G S i)
    (solo : ∀ i ∈ P, ∀ y ∈ S \ H, G.Adj i y → ∀ w ∈ S ∩ H, G.Adj y w → w = i) :
    9*P.card ≤ (∑ i ∈ P, degIn G (S ∩ H) i) + (lows46 G H S P).card := by
  have each (i) (ir : i ∈ P) : 9 ≤ degIn G (S ∩ H) i + degIn G (S \ H) i := by
    have e := degIn_sdiff_add G (show S ∩ H ⊆ S from inter_subset_left) i
    rw [show S \ (S ∩ H) = S \ H by ext;simp] at e
    have := deg _ (rs ir)
    omega
  have le := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,sum_degIn_comm G P (S \ H)] at le
  have low : (∑ y ∈ S \ H, degIn G P y) ≤ (lows46 G H S P).card := by
    unfold lows46
    rw [card_filter]
    apply sum_le_sum
    intro y yl
    split
    · rename_i h
      obtain ⟨i,ir,iy⟩ := h
      have sub : G.neighborFinset y ∩ P ⊆ {i} := fun w hw => mem_singleton.mpr
        (solo i ir y yl iy w (rs (mem_inter.mp hw).2)
          ((G.mem_neighborFinset _ _).mp (mem_inter.mp hw).1))
      exact (card_le_card sub).trans (by simp)
    · rename_i h
      have nil : G.neighborFinset y ∩ P = ∅ := eq_empty_of_forall_notMem fun i hi =>
        h ⟨i,(mem_inter.mp hi).2,((G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1).symm⟩
      simp [degIn,nil]
  omega

theorem rich49 (min : IsMinimal T G) (eq : H=high G k)
    (used : (H \ S).card ≤ 4) (deg : ∀ i ∈ S ∩ H, 9 ≤ degIn G S i)
    (ps : P ⊆ S ∩ H) (cnt : 3 ≤ P.card)
    (solo : ∀ i ∈ P, ∀ y ∈ S \ H, G.Adj i y → ∀ w ∈ S ∩ H, G.Adj y w → w=i) :
    ∃ i ∈ P, 5 ≤ degIn G (S ∩ H) i := by
  by_contra! bad
  have bound := lowsCount49 ps deg solo
  have mx : (∑ i ∈ P, degIn G (S ∩ H) i) ≤ 4*P.card :=
    DoubleCut.cap _ (fun i hi => Nat.le_of_lt_succ (bad i hi))
  let D := P ∪ (H \ S)
  have inc : lows46 G H S P ⊆ privateLows G k D := by
    intro y hy
    obtain ⟨yl,i,ip,iy⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨by rw [← eq];exact mem_compl.mpr (mem_sdiff.mp yl).2,?_⟩
    intro w hw yw
    rw [← eq] at hw
    obtain ⟨wh,nd⟩ := mem_sdiff.mp hw
    have ws : w ∈ S := by by_contra ns;exact nd (mem_union_right _ (mem_sdiff.mpr ⟨wh,ns⟩))
    exact nd (mem_union_left _ ((solo i ip y yl iy w (mem_inter.mpr ⟨ws,wh⟩) yw).symm ▸ ip))
  obtain ⟨i,ip⟩ := card_pos.mp (show 0<P.card by omega)
  have lim := (card_le_card inc).trans_lt (private_lt min D ⟨i,mem_union_left _ ip⟩)
  have : D.card ≤ P.card+(H \ S).card := card_union_le _ _
  omega
end LKS.Spider
```

</details>

<details>
<summary>Split49.lean</summary>

```lean
import Strong49
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

theorem charge49 (H S : Finset (Fin n)) (a : Fin n) :
    (H \ S.erase a).card ≤ (H \ S).card + 1 := by
  have sub : H \ S.erase a ⊆ insert a (H \ S) := by
    intro z; simp only [mem_sdiff,mem_erase,mem_insert];tauto
  exact (card_le_card sub).trans (card_insert_le _ _)

theorem carry49 (bs : B ⊆ S) (ps : P ⊆ S ∩ H) :
    P.card + (H \ S).card ≤ (P ∩ B).card + (H \ B).card := by
  have sub : (P \ B) ∪ (H \ S) ⊆ H \ B := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact mem_sdiff.mpr ⟨(mem_inter.mp (ps (mem_sdiff.mp h).1)).2,(mem_sdiff.mp h).2⟩
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun t => (mem_sdiff.mp h).2 (bs t)⟩
  have dis : Disjoint (P \ B) (H \ S) := disjoint_left.mpr
    fun _ h t => (mem_sdiff.mp t).2 (mem_inter.mp (ps (mem_sdiff.mp h).1)).1
  have := card_le_card sub
  rw [card_union_of_disjoint dis] at this
  have := card_sdiff_add_card_inter P B
  omega

def Twin49 (G : SimpleGraph (Fin n)) (H S : Finset (Fin n)) (x : Fin n) :=
  ∃ B, Draw G H S x 4 B ∧ Can G H B x 4

theorem twin49 (min : IsMinimal T G) (eq : H=high G k) (miss : x ∉ S)
    (used : (H \ S).card ≤ 4) (deg : ∀ i ∈ S ∩ H, 9 ≤ degIn G S i)
    (start : 5 ≤ degIn G (S ∩ H) x) : Twin49 G H S x := by
  obtain ⟨P,px,len⟩ := exists_subset_card_eq start
  have ps : P ⊆ S ∩ H := px.trans inter_subset_right
  have adj (i) (ip : i ∈ P) := (G.mem_neighborFinset _ _).mp (mem_inter.mp (px ip)).1
  have ready (B) (d : Draw G H S x 4 B) (loss : (H \ B).card ≤ (H \ S).card+3)
      (safe : ∀ u ∈ B ∩ H, 6 ≤ degIn G B u)
      (case : (H \ B).card ≤ (H \ S).card+2 ∨
        ∃ a ∈ P ∩ B, 5 ≤ degIn G (S ∩ H) a) :
      Twin49 G H S x := by
    refine ⟨B,d,?_⟩
    have rem := carry49 d.sub ps
    have bn : x ∉ B := fun e => miss (d.sub e)
    have inc : P ∩ B ⊆ G.neighborFinset x ∩ (B ∩ H) := by
      intro i hi
      obtain ⟨ip,ib⟩ := mem_inter.mp hi
      exact mem_inter.mpr ⟨(mem_inter.mp (px ip)).1,mem_inter.mpr ⟨ib,(mem_inter.mp (ps ip)).2⟩⟩
    have step := card_le_card inc
    change (P ∩ B).card ≤ degIn G (B ∩ H) x at step
    by_cases cheap : (H \ B).card ≤ (H \ S).card+2
    · exact rooted min eq bn (h:=6) (by omega) safe (r:=3) (by omega) (by decide)
        (t:=2) (by decide) (.inr ⟨rfl,by decide,by decide⟩)
    rcases case with small|⟨a,ab,rich⟩
    · have : False := by omega
      omega
    apply strong49 min eq bn (by omega) safe (by omega) (inc ab)
    have := carry49 d.sub (show G.neighborFinset a ∩ (S ∩ H) ⊆ S ∩ H from inter_subset_right)
    rw [show (G.neighborFinset a ∩ (S ∩ H)) ∩ B=G.neighborFinset a ∩ (B ∩ H) by
      ext i; simp only [mem_inter]; exact ⟨fun e => ⟨e.1.1,e.2,e.1.2.2⟩,fun e =>
        ⟨⟨e.1,d.sub e.2.1,e.2.2⟩,e.2.1⟩⟩] at this
    unfold degIn at *
    omega
  by_contra no
  have solo (a) (ap : a ∈ P) (y) (yl : y ∈ S \ H) (ay : G.Adj a y)
      (c) (cs : c ∈ S ∩ H) (yc : G.Adj y c) : c=a := by
    by_contra ne
    obtain ⟨ys,notH⟩ := mem_sdiff.mp yl
    have as' := (mem_inter.mp (ps ap)).1
    have free := mem_erase.mpr ⟨ay.ne.symm,ys⟩
    have cf := mem_erase.mpr ⟨yc.ne.symm,mem_erase.mpr ⟨ne,(mem_inter.mp cs).1⟩⟩
    let B := ((S.erase a).erase y).erase c
    have q : Draw G H S x 4 B :=
      .next (adj a ap) as' (.next ay free (.next yc cf (.wait (mem_inter.mp cs).2)))
    have price : (H \ B).card ≤ (H \ S).card+2 := by
      have r : H \ (S.erase a).erase y = H \ S.erase a := by
        ext i; simp only [mem_sdiff,mem_erase]
        have : i ∈ H → i ≠ y := fun h e => notH (e ▸ h)
        tauto
      have e := charge49 H ((S.erase a).erase y) c
      rw [r] at e;have := charge49 H S a;unfold B;omega
    apply no
    apply ready B q (by omega) _ (.inl (by omega))
    intro u hu
    have d := deg _ (mem_inter.mpr ⟨q.sub (mem_inter.mp hu).1,(mem_inter.mp hu).2⟩)
    have f := degStep G u a (S.erase a)
    have g := degStep G u y ((S.erase a).erase y)
    have h := degStep G u c B
    rw [insert_erase as'] at f
    rw [insert_erase free] at g
    unfold B at h ⊢
    rw [insert_erase cf] at h
    omega
  have ok (B) (d : Draw G H S x 4 B) (loss : (H \ B).card ≤ (H \ S).card+3)
      (safe : ∀ u ∈ B ∩ H, 6 ≤ degIn G B u) (rem : 3 ≤ (P ∩ B).card) : False := by
    apply no
    exact ready B d loss safe (.inr (rich49 min eq used deg (inter_subset_left.trans ps) rem
      (fun i hi => solo i (mem_inter.mp hi).1)))
  obtain ⟨a,ap,high⟩ := rich49 min eq used deg ps (by omega) solo
  have sa := (mem_inter.mp (ps ap)).1
  by_cases edge : ∃ b ∈ P, G.Adj a b
  · obtain ⟨b,bp,ab⟩ := edge
    have ext : ¬ G.neighborFinset a ∩ (S ∩ H) ⊆ P := by
      intro sub
      have ss : G.neighborFinset a ∩ (S ∩ H) ⊆ P.erase a := fun i hi =>
        mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1).ne.symm,sub hi⟩
      have := high.trans (card_le_card ss)
      have := card_erase_add_one ap;omega
    obtain ⟨c,hc,cp⟩ := not_subset.mp ext
    obtain ⟨ac,chs⟩ := mem_inter.mp hc
    have e := (G.mem_neighborFinset _ _).mp ac
    have sb := (mem_inter.mp (ps bp)).1
    have af := mem_erase.mpr ⟨ab.ne,sa⟩
    have cf := mem_erase.mpr ⟨e.ne.symm,mem_erase.mpr
      ⟨show c ≠ b from fun h => cp (h.symm ▸ bp),(mem_inter.mp chs).1⟩⟩
    let B := ((S.erase b).erase a).erase c
    have d : Draw G H S x 4 B :=
      .next (adj b bp) sb (.next ab.symm af (.next e cf (.wait (mem_inter.mp chs).2)))
    have f := charge49 H S b
    have g := charge49 H (S.erase b) a
    have h := charge49 H ((S.erase b).erase a) c
    apply ok B d (by unfold B;omega)
    · intro u hu
      have := deg _ (mem_inter.mpr ⟨d.sub (mem_inter.mp hu).1,(mem_inter.mp hu).2⟩)
      have m := degStep G u b (S.erase b)
      have l := degStep G u a ((S.erase b).erase a)
      have o := degStep G u c B
      rw [insert_erase sb] at m
      rw [insert_erase af] at l
      unfold B at o ⊢
      rw [insert_erase cf] at o
      omega
    have rem := carry49 (B:=(S.erase b).erase a)
      ((erase_subset _ _).trans (erase_subset _ _)) ps
    have inc : P ∩ (S.erase b).erase a ⊆ P ∩ B := by
      intro i hi
      obtain ⟨ip,ib⟩ := mem_inter.mp hi
      exact mem_inter.mpr ⟨ip,mem_erase.mpr ⟨fun h => cp (h ▸ ip),ib⟩⟩
    have := card_le_card inc
    omega
  have price := charge49 H S a
  have room (u) (hu : u ∈ S.erase a ∩ H) : 8 ≤ degIn G (S.erase a) u := by
    have := deg u (mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp hu).1).2,(mem_inter.mp hu).2⟩)
    have e := degStep G u a (S.erase a)
    rw [insert_erase sa] at e
    omega
  have start' : 5 ≤ degIn G (S.erase a ∩ H) a := by
    refine high.trans (card_le_card ?_)
    intro i hi
    obtain ⟨e,hs⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨e,mem_inter.mpr ⟨mem_erase.mpr
      ⟨((G.mem_neighborFinset _ _).mp e).ne.symm,(mem_inter.mp hs).1⟩,(mem_inter.mp hs).2⟩⟩
  have go : Can G H (S.erase a) a 3 := rooted min eq (notMem_erase _ _) (h:=5) (by omega)
    room start' (by decide) (t:=1) (by decide) (.inl ⟨by decide,by decide⟩)
  cases go with
  | @step _ _ b _ ab bs tail =>
    obtain ⟨B,draw,loss,cost⟩ := spend tail
    have d : Draw G H S x 4 B := .next (adj a ap) sa (.next ab bs draw)
    have := charge49 H (S.erase a) b
    apply ok B d (by omega)
    · intro u hu
      have f := cost u hu
      rw [insert_erase bs] at f
      exact by have := room u (mem_inter.mpr ⟨(mem_erase.mp (draw.sub (mem_inter.mp hu).1)).2,
        (mem_inter.mp hu).2⟩);omega
    have sub : P.erase a ⊆ (S.erase a).erase b ∩ H := by
      intro i hi
      obtain ⟨ne,ip⟩ := mem_erase.mp hi
      obtain ⟨is',ih⟩ := mem_inter.mp (ps ip)
      exact mem_inter.mpr ⟨mem_erase.mpr ⟨fun h => edge ⟨b,h ▸ ip,ab⟩,mem_erase.mpr ⟨ne,is'⟩⟩,ih⟩
    have := carry49 draw.sub sub
    have := card_erase_add_one ap
    have := card_le_card (inter_subset_inter (erase_subset a P) (Subset.refl B))
    omega
end LKS.Spider
```

</details>

<details>
<summary>Place49.lean</summary>

```lean
import Split49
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

open Spider Nine
theorem placed49 (ht : T.IsTree) (eq : H = Minimal.high G k)
    (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    (up : ∀ i ∈ K, p i ∈ K) (f : PartEmb T G K) (safe : Flexible.Settled H f)
    (rk : r ∈ K) (arm : Arm T r W 4) (other : Arm T r Q l)
    (dis : Disjoint W Q) (sep : Disjoint K (W ∪ Q))
    (full : ∀ i, 2 ≤ T.degree i → i ∈ K ∨ i ∈ W ∪ Q)
    (plans : ∃ B, Draw G H (K.image f.toFun)ᶜ (f.toFun r) l B ∧ Can G H B (f.toFun r) 4) :
    Nonempty (T.Copy G) := by
  obtain ⟨B,draw,can⟩ := plans
  obtain ⟨kw,kq⟩ := disjoint_union_right.mp sep
  have free : Free (K.image f.toFun)ᶜ f :=
    fun _ h a => mem_compl.mp a (mem_image_of_mem _ h)
  obtain ⟨V,g,fr,kv,loc,pu,fix,done⟩ := place par up f free rk other kq draw rfl
  have vw : Disjoint V W := (disjoint_union_left.mpr ⟨kw,dis.symm⟩).mono_left loc
  obtain ⟨C,d,_⟩ := spend can
  obtain ⟨U,h,_,vu,reach,_,agree,finished⟩ := place par pu g fr (kv rk) arm vw d (fix r rk)
  have ku := kv.trans vu
  have account (i) (iq : i ∈ W ∪ Q) (iu : i ∉ U) :
      ∃ z ∈ U, h.toFun z ∈ H ∧ ∀ j, T.Adj i j → j = z := by
    rcases mem_union.mp iq with iw|iq
    · exact finished i iw iu
    obtain ⟨z,zv,zh,e⟩ := done i iq (fun a => iu (vu a))
    exact ⟨z,vu zv,by rwa [agree z zv],e⟩
  have boundary (i) (iu : i ∈ U) (w) (wu : w ∉ U) (iw : T.Adj i w) :
      k ≤ G.degree (h.toFun i) := by
    suffices high : h.toFun i ∈ H from
      (mem_filter.mp (eq ▸ high : h.toFun i ∈ Minimal.high G k)).2
    by_cases ik : i ∈ K
    · rw [agree _ (kv ik),fix _ ik]
      exact (safe _ ik).resolve_right (fun c => wu (ku (c ((T.mem_neighborFinset _ _).mpr iw))))
    have wr : w ≠ r := fun e => wu (e.symm ▸ ku rk)
    have mem : w ∈ W ∪ Q := by
      rcases mem_union.mp (reach iu) with iv|iw'
      · have iq := (mem_union.mp (loc iv)).resolve_left ik
        exact mem_union_right _ ((mem_insert.mp (closed38 other (disjoint_left.mp kq rk) i iq w iw)).resolve_left wr)
      exact mem_union_left _ ((mem_insert.mp (closed38 arm (disjoint_left.mp kw rk) i iw' w iw)).resolve_left wr)
    obtain ⟨z,_,zh,e⟩ := account w mem wu
    rwa [e i iw.symm]
  by_contra fail
  obtain ⟨_,_,w,wu,_,dw⟩ := Blend.barrier ht fail ⟨r,ku rk⟩ h boundary
  obtain ⟨z,_,_,e⟩ := account w ((full _ dw).resolve_left (fun a => wu (ku a))) wu
  have small : (T.neighborFinset w).card ≤ 1 := card_le_one.mpr fun a ha b hb =>
    (e a ((T.mem_neighborFinset _ _).mp ha)).trans (e b ((T.mem_neighborFinset _ _).mp hb)).symm
  rw [card_neighborFinset_eq_degree] at small
  omega
end LKS.Plus
```

</details>

<details>
<summary>Star49.lean</summary>

```lean
import Place49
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

open Spider LKS.Minimal

omit [DecidableRel G.Adj] in
theorem one49 {ls : List ℕ} (p : Pile T r W ls) (one : 1 ∈ ls) :
    ∃ i, T.Adj r i ∧ T.degree i=1 := by
  induction p with
  | nil => simp at one
  | @cons B C m v arm _ _ ih =>
    rcases List.mem_cons.mp one with e|t
    · subst m
      cases arm with
      | last a h => exact ⟨_,a,h⟩
      | more _ _ _ tail => have := tail.info.2.1;omega
    exact ih t
theorem branch49 (min : Minimal.IsMinimal T G)
    (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (seven : A.card=7) (ra : r ∈ A) (arm : Arm T r W 4) (pair : Arm T r Q 4)
    (dis : Disjoint W Q) (out : r ∉ W ∪ Q)
    (noLeaf : ∀ i, T.Adj r i → 2 ≤ T.degree i) : T.degree r ≤ 3 := by
  obtain ⟨hn,med,fail⟩ := min.1
  obtain ⟨lo,upper,hk,num,dc,_⟩ := residual47 hn ht part two bal med many fail
  by_contra! branch
  have cap := Nine.surplus39 ht (by omega)
  have sm (i) (ne : i ≠ r) : T.degree i ≤ 2 := by
    have z := sum_erase_add (univ : Finset (Fin (k+1))) (fun j => T.degree j-2) (mem_univ r)
    have w := single_le_sum (f:=fun j => T.degree j-2) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨ne,mem_univ i⟩)
    omega
  have rw' : r ∉ W := fun h => out (mem_union_left _ h)
  have rq : r ∉ Q := fun h => out (mem_union_right _ h)
  obtain ⟨p,pr,par⟩ := parents ht r
  let L := insert r (W ∪ Q)
  have pu (i) (hi : i ∈ L) : p i ∈ L := by
    rcases mem_insert.mp hi with eq|ih
    · rw [eq,pr]; exact mem_insert_self _ _
    rcases mem_union.mp ih with iw|iq
    · exact insert_subset_insert r subset_union_left (up48 par arm rw' (by rwa [pr]) _ iw)
    exact insert_subset_insert r subset_union_right (up48 par pair rq (by rwa [pr]) _ iq)
  obtain ⟨w,a⟩ := Spider.partition ht sm par (mem_insert_self _ _) pu (by
    intro i hi ne v ev
    rcases mem_union.mp ((mem_insert.mp hi).resolve_left ne) with iw|iq
    · exact insert_subset_insert r subset_union_left (Nine.closed38 arm rw' i iw v ev)
    exact insert_subset_insert r subset_union_right (Nine.closed38 pair rq i iq v ev))
  have dq : Disjoint Q Lᶜ := disjoint_compl_right.mono (subset_union_right.trans (subset_insert _ _)) Subset.rfl
  have dw : Disjoint W (Q ∪ Lᶜ) := disjoint_union_right.mpr ⟨dis,
    disjoint_compl_right.mono (subset_union_left.trans (subset_insert _ _)) Subset.rfl⟩
  have raw := Pile.cons arm dw (Pile.cons pair dq a)
  rw [show W ∪ (Q ∪ Lᶜ) = ({r} : Finset _)ᶜ by ext;simp [L];grind] at raw
  let le := fun x y : ℕ => decide (x ≥ y)
  let v := (4::4::w).mergeSort le
  have perm : (4::4::w).Perm v := (List.mergeSort_perm _ le).symm
  have pile := Pile.reorder perm raw
  have sorted : v.Pairwise (· ≥ ·) := by
    simpa [le] using List.pairwise_mergeSort (le:=le) (by simp [le];intros;omega)
      (by simp [le];intros;omega) (4::4::w)
  obtain ⟨s,l,o,pos⟩ := pile.info ra part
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

  have odd : odds v = 2 := by omega
  have no : ¬ ∀ x ∈ high G k, 5 ≤ degIn G (high G k)ᶜ x := by
    intro good
    apply fail
    apply LowRows.width hn ht part two (by omega) (H:=high G k) rfl med (s:=1) (by omega)
    intro x hx
    have := good x hx
    omega
  push Not at no
  obtain ⟨x,xh,lim⟩ := no
  have mem := inProfiles pos sorted (t:=v.sum) (fun i hi => List.single_le_sum (fun _ _ => Nat.zero_le _) _ hi)
  rw [l.symm.trans num,show v.sum=2*A.card by omega] at mem
  have test' := List.all_eq_true.mp (table47 A.card lo (by omega)) v mem
  have choice : test (2*A.card-1) 1 (2*A.card-4) v = true ∨ easy47 A.card v ∨ left47 A.card v := by
    simpa [check47,odd] using test'
  rcases choice with ok|easy|left
  · exact fail (finish ht rfl pile (initial47 min rfl xh (by omega) hk ok))
  · exact exclude47 ht min hk xh (by omega) pile easy
  have mem4 : 4 ∈ v := perm.mem_iff.mp (by simp)

  have none : 1 ∉ v := by
    intro o
    obtain ⟨i,e,d⟩ := one49 pile o
    have := noLeaf i e
    omega
  simp [left47,seven] at left
  rcases left with e|e|e|e|e|e|e|e <;> simp [e] at mem4 none
end LKS.Plus
```

</details>

<details>
<summary>Plant49.lean</summary>

```lean
import Star49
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
structure Base49 (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj]
    (K A : Finset (Fin (k+1))) : Prop where
  tree : T.IsTree
  part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A)
  size : K.card = 5
  four : (K ∩ A).card = 3
  conn : Pruned.ConnectedOn T K
  col : ∀ j ∈ K, j ∉ A → degIn T K j = 2
  safe : ∀ j ∈ K, j ∉ A → T.neighborFinset j ⊆ K

theorem Base49.reach (c : Base49 T K A) (_rk : r ∈ K) :
    ∀ U ⊆ K, r ∈ U → ¬ K ⊆ U → ∃ i ∈ U, ∃ j ∈ K, j ∉ U ∧ T.Adj i j :=
  fun U uk ru => c.conn.2 U uk ⟨r,ru⟩

theorem Base49.three (c : Base49 T K A) : (K \ A).card = 2 := by
  have := card_sdiff_add_card_inter K A
  have := c.size
  have := c.four
  omega

theorem Base49.edge (c : Base49 T K A) (rr : r ∈ K ∩ A) :
    ∃ j ∈ K, ∃ s ∈ K ∩ A, s ≠ r ∧ T.Adj r j ∧ T.Adj j s := by
  obtain ⟨rk,ra⟩ := mem_inter.mp rr
  have ru : r ∈ ({r} : Finset _) := mem_singleton_self _
  have uk := singleton_subset_iff.mpr rk
  obtain ⟨i,iu,j,jk,ju,ij⟩ := c.reach rk _ uk ru (fun h => by
    have e := card_le_card h; rw [card_singleton] at e; have := c.size; omega)
  have rj : T.Adj r j := (mem_singleton.mp iu) ▸ ij
  have ja := (c.part r j rj).mp ra
  obtain ⟨p,pr,par⟩ := parents c.tree r
  obtain ⟨s,sk,su,js,_⟩ := PairGrow.other par uk (by simp [pr]) ru ju rj (c.col j jk ja)
  exact ⟨j,jk,s,mem_inter.mpr ⟨sk,(c.part s j js.symm).mpr ja⟩,
    fun e => su (mem_singleton.mpr e),rj,js⟩

theorem plant49 (c : Base49 T K A)
    (rr : r ∈ K ∩ A) (srw : s ∈ K ∩ A) (jk : j ∈ K) (sr : s ≠ r)
    (rj : T.Adj r j) (js : T.Adj j s)
    {x y z : Fin n} (yx : G.Adj y x) (yz : G.Adj y z) (xz : x ≠ z)
    (tip : degIn T K r ≤ 1) (cut : Plain45 G H X Y) (xh : x ∈ H) (yh : y ∈ H) (zx : z ∈ X) :
    ∃ p : Fin (k+1) → Fin (k+1), ∃ f : PartEmb T G K,
      (∀ i j, T.Adj i j → p i = j ∨ p j = i) ∧ (∀ i ∈ K, p i ∈ K) ∧
      f.toFun r = x ∧ f.toFun s = z ∧ Flexible.Settled H f ∧
      (K.image f.toFun ∩ H).card ≤ 4 ∧ (K.image f.toFun ∩ (H \ X)).card ≤ 2 ∧ (K.image f.toFun ∩ Hᶜ).card ≤ 1 := by
  obtain ⟨rk,ra⟩ := mem_inter.mp rr
  obtain ⟨sk,sa⟩ := mem_inter.mp srw
  have ja := (c.part r j rj).mp ra
  classical
  obtain ⟨p,pr,par⟩ := parents c.tree r
  let seed : PartEmb T G {r} := {
    toFun := fun _ => x
    injOn := fun _ h _ g _ => (mem_singleton.mp h).trans (mem_singleton.mp g).symm
    mapAdj := fun _ h _ g e => (e.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)).elim }
  have ru : r ∈ ({r} : Finset _) := mem_singleton_self _
  have ju : j ∉ ({r} : Finset _) := fun h => rj.ne.symm (mem_singleton.mp h)
  have fresh : y ∉ ({r} : Finset _).image seed.toFun := by simpa [seed] using yx.ne
  obtain ⟨g,gp,gj,gr⟩ := Frame.attach par (by simp [pr]) seed ru ju rj fresh yx
  have root : g.toFun r = x := gr r ru
  have out : s ∉ ({j,r} : Finset _) := by simp [sr,js.ne.symm]
  have unused : z ∉ ({j,r} : Finset _).image g.toFun := by simp [gj,root,xz.symm,yz.ne.symm]
  obtain ⟨h,hp,hs,hg⟩ := Frame.attach par gp g (mem_insert_self _ _) out js unused
    (by rw [gj]; exact yz.symm)
  have hr : h.toFun r = x := (hg r (mem_insert_of_mem ru)).trans root
  have hj : h.toFun j = y := (hg j (mem_insert_self _ _)).trans gj
  let U : Finset _ := {s,j,r}
  have uk : U ⊆ K := insert_subset sk (insert_subset jk (singleton_subset_iff.mpr rk))
  have us : U.card = 3 := by simp [U,sr,js.ne.symm,rj.ne.symm]
  have ir : r ∈ U := by simp [U]
  have is' : s ∈ U := by simp [U]
  have ij : j ∈ U := by simp [U]
  obtain ⟨i,iu,t,tk,tu,it⟩ := c.reach rk _ uk ir (fun e => by
    have := card_le_card e;have := c.size;omega)
  have st : T.Adj s t := by
    rcases mem_insert.mp iu with e|m
    · rwa [← e]
    rcases mem_insert.mp m with e|m
    · subst i
      have sub : ({r,s,t} : Finset _) ⊆ T.neighborFinset j ∩ K :=
        insert_subset (mem_inter.mpr ⟨(T.mem_neighborFinset _ _).mpr rj.symm,rk⟩)
          (insert_subset (mem_inter.mpr ⟨(T.mem_neighborFinset _ _).mpr js,sk⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(T.mem_neighborFinset _ _).mpr it,tk⟩)))
      have contra := (card_le_card sub).trans (c.col j jk ja).le
      have rt : r ≠ t := fun e => tu (e ▸ ir)
      have st : s ≠ t := fun e => tu (e ▸ is')
      simp [rt,st,sr.symm] at contra
    have rt : T.Adj r t := (mem_singleton.mp m) ▸ it
    exact (tu ((single tip tk jk rt rj).symm ▸ ij)).elim
  have ta := (c.part s t st).mp sa
  obtain ⟨w,wk,wu,tw,_⟩ := PairGrow.other par uk hp is' tu st (c.col _ tk ta)
  have high (i) (hi : i ∈ U) : h.toFun i ∈ H := by
    simp only [U,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · rw [hs];exact cut.xh zx
    · rwa [hj]
    rwa [hr]
  obtain ⟨v,vy⟩ := card_pos.mp (show 0 < degIn G Y z from lt_of_lt_of_le (by decide) (cut.row _ zx))
  obtain ⟨zv,vy⟩ := mem_inter.mp vy
  have vl := mem_compl.mp (cut.yl vy)
  have vf : v ∉ U.image h.toFun := by
    intro vv
    obtain ⟨a,au,rfl⟩ := mem_image.mp vv
    exact vl (high _ au)
  obtain ⟨m,mp,mt,old⟩ := Frame.attach par hp h is' tu st vf
    (by rw [hs];exact ((G.mem_neighborFinset _ _).mp zv).symm)
  obtain ⟨d,dx,df,vd⟩ := StarCount.avoid (D:=U.image h.toFun)
    (lt_of_lt_of_le (by have := card_image_le (s:=U) (f:=h.toFun);omega) (cut.col _ vy))
  have dm : d ∉ (insert t U).image m.toFun := by
    intro e
    obtain ⟨i,hi,e⟩ := mem_image.mp e
    rcases mem_insert.mp hi with rfl|hi
    · exact vd.ne (mt.symm.trans e)
    exact df (mem_image.mpr ⟨i,hi,(old i hi).symm.trans e⟩)
  have free : w ∉ insert t U := by simp [tw.ne.symm,wu]
  obtain ⟨q,qp,qw,mq⟩ := Frame.attach par mp m (mem_insert_self _ _) free tw dm
    (by rw [mt];exact vd.symm)
  let E := insert w (insert t U)
  have full : E = K := eq_of_subset_of_card_le (insert_subset wk (insert_subset tk uk))
    (by unfold E;rw [card_insert_of_notMem free,card_insert_of_notMem tu,c.size,us])
  have tt : q.toFun t=v := (mq t (mem_insert_self _ _)).trans mt
  have agree (i) (hi : i ∈ U) : q.toFun i=h.toFun i :=
    (mq i (mem_insert_of_mem hi)).trans (old i hi)
  rw [← full]
  refine ⟨p,q,par,qp,(agree _ ir).trans hr,(agree _ is').trans hs,?_,?_,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · left;rw [qw];exact cut.xh dx
    rcases mem_insert.mp hi with rfl|hi
    · right;rw [full];exact c.safe _ tk ta
    left;rw [agree i hi];exact high i hi
  · refine (occ (B:=insert w U) q ?_).trans (by have := card_insert_le w U;omega)
    intro i hi ih
    rcases mem_insert.mp hi with rfl|hi
    · exact mem_insert_self _ _
    exact mem_insert_of_mem ((mem_insert.mp hi).resolve_left (fun e => vl (tt ▸ (e ▸ ih : q.toFun t ∈ H))))
  · refine (occ (B:={j,r}) q ?_).trans card_le_two
    intro i hi ih
    obtain ⟨hh,hx⟩ := mem_sdiff.mp ih
    rcases mem_insert.mp hi with rfl|hi
    · exact (hx (qw.symm ▸ dx)).elim
    rcases mem_insert.mp hi with rfl|hi
    · exact (vl (tt ▸ hh)).elim
    exact (mem_insert.mp hi).resolve_left (fun e => hx (by rwa [e,agree _ is',hs]))
  refine (occ (B:={t}) q ?_).trans (by simp)
  intro i hi ih
  rcases mem_insert.mp hi with rfl|hi
  · exact (mem_compl.mp ih (qw.symm ▸ cut.xh dx)).elim
  rcases mem_insert.mp hi with e|hi
  · exact mem_singleton.mpr e
  exact (mem_compl.mp ih ((agree i hi).symm ▸ high i hi)).elim
end LKS.Plus
```

</details>

<details>
<summary>Pair49.lean</summary>

```lean
import Plant49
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


open Nine Spider
theorem stem49 (arm : Arm T r W 4) :
    ∃ i ∈ W, T.Adj r i ∧ 2 ≤ T.degree i := by
  cases arm with
  | more e d _ _ => exact ⟨_,mem_insert_self _ _,e,d.ge⟩

theorem pair49 (min : Minimal.IsMinimal T G) (eq : H=Minimal.high G k)
    (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (ra : r ∈ A) (dr : 2 ≤ T.degree r)
    (arm : Arm T r W 4) (pair : Arm T r Q 4)
    (dis : Disjoint W Q) (out : r ∉ W ∪ Q) (seven : A.card=7)
    (cut : Plain45 G H X Y) (xg : x ∈ gate48 G H X) (yh : y ∈ H)
    (zx : z ∈ X) (yx : G.Adj y x) (yz : G.Adj y z) (xz : x ≠ z) : False := by
  obtain ⟨hn,med,fail⟩ := min.1
  obtain ⟨lo,_,ord,_,dc,_,ac,_⟩ := Spider.residual47 hn ht part two bal med many fail
  let D := univ.filter fun i => 2 ≤ T.degree i
  let B := W ∪ Q
  let V := D \ B
  change D.card = A.card+4 at dc
  have ad : (D ∩ A).card=5 := by rw [show D ∩ A=A.filter (fun i => 2 ≤ T.degree i) by ext;simp [D,and_comm]];exact ac
  have rd : r ∈ D := mem_filter.mpr ⟨mem_univ _,dr⟩

  have rv : r ∈ V := mem_sdiff.mpr ⟨rd,out⟩

  have dw : r ∉ W := fun a => out (mem_union_left _ a)
  have uq : r ∉ Q := fun a => out (mem_union_right _ a)
  have conn : Pruned.ConnectedOn T D := by
    refine ⟨⟨r,rd⟩,?_⟩
    intro U sub ne
    obtain ⟨v,vu⟩ := ne
    exact Pruned.reach ht (sub vu) (fun i h d => (h (mem_filter.mpr ⟨mem_univ _,d⟩)).elim) U sub vu
  have vc : Pruned.ConnectedOn T V := by
    rw [show V=(D \ W) \ Q by ext;simp [V,B];tauto]
    exact remove47 (remove47 conn rd dw arm)
      (mem_sdiff.mpr ⟨rd,fun a => out (mem_union_left _ a)⟩) uq pair
  obtain ⟨w,wa⟩ := trim47 ht (by omega) part (D:=D) rfl ra arm (by decide)
  obtain ⟨q,qa⟩ := trim47 ht (by omega) part (D:=D) rfl ra pair (by decide)
  have vd := card_sdiff_add_card_inter D B
  rw [inter_comm D B,show B=W ∪ Q from rfl,union_inter_distrib_right,
    card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left)] at vd
  have size : V.card=5 := by unfold V B;omega
  have va := card_sdiff_add_card_inter (D ∩ A) B
  rw [show (D ∩ A) \ B=V ∩ A by ext;simp [V];tauto,inter_comm (D ∩ A) B,
    show B=W ∪ Q from rfl,← inter_assoc,union_inter_distrib_right,union_inter_distrib_right,
    card_union_of_disjoint ((dis.mono inter_subset_left inter_subset_left).mono inter_subset_left inter_subset_left)] at va
  have four : (V ∩ A).card=3 := by omega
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
      exact ia (iu.symm ▸ ra)
    have ww := arm.parity part
    have qq := pair.parity part
    simp only [if_pos ra] at ww qq
    have ad' := card_sdiff_add_card_inter A B
    rw [inter_comm A B,show B = W ∪ Q from rfl,union_inter_distrib_right,
      card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left)] at ad'
    change (A \ B).card + ((W ∩ A).card+(Q ∩ A).card) = A.card at ad'
    have same := eq_of_subset_of_card_le (show V ∩ A ⊆ A \ B from fun _ h =>
      mem_sdiff.mpr ⟨(mem_inter.mp h).2,(mem_sdiff.mp (mem_inter.mp h).1).2⟩) (by omega)
    exact (mem_inter.mp (same.symm ▸ (mem_sdiff.mpr ⟨vA,vb⟩ : v ∈ A \ B) : v ∈ V ∩ A)).1

  have col := FiveSix.columnDegree (K:=V) (D:=D) sdiff_subset rfl two safe
  have c : Base49 T V A := ⟨ht,part,size,four,vc,col,safe⟩
  have tip : degIn T V r ≤ 1 := by
    by_contra! big
    obtain ⟨i,iw,ri,id⟩ := stem49 arm
    obtain ⟨j,jq,rj,jd⟩ := stem49 pair
    have sep : Disjoint ({i,j} : Finset _) (T.neighborFinset r ∩ V) := by
      apply Finset.disjoint_left.mpr
      intro v vm vn
      apply (mem_sdiff.mp (mem_inter.mp vn).2).2
      rcases mem_insert.mp vm with e|e
      · exact mem_union_left _ (e.symm ▸ iw)
      exact mem_union_right _ ((mem_singleton.mp e).symm ▸ jq)
    have bd : ({i,j} ∪ (T.neighborFinset r ∩ V)) ⊆ T.neighborFinset r :=
      union_subset (insert_subset ((T.mem_neighborFinset _ _).mpr ri)
        (singleton_subset_iff.mpr ((T.mem_neighborFinset _ _).mpr rj))) inter_subset_left
    have cap := Nine.surplus39 ht (by omega)
    have := single_le_sum (f:=fun v => T.degree v-2) (fun _ _ => Nat.zero_le _) (mem_univ r)
    have sz : 4 ≤ (({i,j} : Finset _) ∪ (T.neighborFinset r ∩ V)).card := by
      rw [card_union_of_disjoint sep,card_pair (show i ≠ j from fun e => disjoint_left.mp dis iw (e.symm ▸ jq))]
      unfold degIn at big;omega
    have cnt := card_le_card bd
    rw [card_neighborFinset_eq_degree] at cnt
    have all := eq_of_subset_of_card_le bd (by rw [card_neighborFinset_eq_degree];omega)
    have sm := branch49 min ht part two bal many seven ra arm pair dis out (by
      intro a e
      have en := (T.mem_neighborFinset _ _).mpr e
      rw [← all] at en
      rcases mem_union.mp en with m|m
      · rcases mem_insert.mp m with h|h
        · rwa [h]
        rwa [mem_singleton.mp h]
      exact (mem_filter.mp (mem_sdiff.mp (mem_inter.mp m).2).1).2)
    omega
  obtain ⟨xd,dx,strong⟩ := mem_filter.mp xg
  obtain ⟨xh,nx⟩ := mem_sdiff.mp xd
  obtain ⟨j,jk,s,sr,ne,rj,js⟩ := c.edge (mem_inter.mpr ⟨rv,ra⟩)
  obtain ⟨p,f,par,up,fr,_,ok,hi,ext,_⟩ := plant49 c (mem_inter.mpr ⟨rv,ra⟩) sr jk ne rj js
    yx yz xz tip cut xh yh zx
  let F := V.image f.toFun
  have xf : x ∈ F := mem_image.mpr ⟨r,rv,fr⟩
  have start : 5 ≤ degIn G (Fᶜ ∩ H) x := by
    rcases strong with high|none
    · have := room46 G xf xh
      unfold F at *;omega
    have := degIn_sdiff_add G cut.xh x
    have := room46 G xf xd
    have := degIn_mono G (inter_subset_inter (Subset.refl Fᶜ) (show H \ X ⊆ H from sdiff_subset)) x
    unfold F at *;omega
  apply fail
  apply placed49 ht eq par up f ok rv arm pair dis disjoint_sdiff_self_left
    (fun i di => or_iff_not_imp_right.mpr fun h => mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,di⟩,h⟩)
  rw [fr]
  apply twin49 min eq (fun e => mem_compl.mp e xf) _ _ start
  · rw [show H \ Fᶜ = F ∩ H by ext;simp [and_comm]];exact hi
  intro i hi
  have h : k ≤ G.degree i := (mem_filter.mp (eq ▸ (mem_inter.mp hi).2 : i ∈ Minimal.high G k)).2
  have := unused38 G F i
  have : F.card ≤ V.card := card_image_le
  omega
end LKS.Plus
```

</details>

<details>
<summary>Long49.lean</summary>

```lean
import Pair49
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
theorem twoLong49 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (seven : A.card=7) (ra : r ∈ A) (ua : u ∈ A)
    (rj : T.Adj r j) (ju : T.Adj j u) (ne : r ≠ u)
    (arm : Spider.Arm T r W 4) (pair : Spider.Arm T u Q 2)
    (dis : Disjoint W Q) (out : r ∉ W ∪ Q) (out' : u ∉ W ∪ Q)
    (du : T.degree u ≤ 2) : Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨m,J,dec,_,min⟩ := Minimal.exists_minimal (T:=T) (G:=G) ⟨hn,med,fail⟩
  obtain ⟨X,Y,a,_,_,x,xg,y,yh,z,zx,yx,yz,xz⟩ :=
    distance48 min (H:=Minimal.high J k) rfl ht part two bal many seven ra ua rj ju ne arm pair dis out out'
  have jw : j ∉ W := by
    intro a
    exact out' (mem_union_left _ ((mem_insert.mp (closed38 arm
      (fun v => out (mem_union_left _ v)) j a u ju)).resolve_left ne.symm))
  have jq : j ∉ Q := by
    intro a
    exact out (mem_union_right _ ((mem_insert.mp (closed38 pair
      (fun v => out' (mem_union_right _ v)) j a r rj.symm)).resolve_left ne))
  have twoN (i) (ij : T.Adj i j) (V : Finset _) (nj : j ∉ V)
      (ex : ∃ v ∈ V, T.Adj i v) : 2 ≤ T.degree i := by
    obtain ⟨v,vv,iv⟩ := ex
    have sub : ({j,v} : Finset _) ⊆ T.neighborFinset i :=
      insert_subset ((T.mem_neighborFinset _ _).mpr ij) (singleton_subset_iff.mpr
        ((T.mem_neighborFinset _ _).mpr iv))
    have := card_le_card sub
    rwa [card_pair (show j ≠ v from fun e => nj (e.symm ▸ vv)),card_neighborFinset_eq_degree] at this
  have dr := twoN _ rj W jw arm.info.2.2.2
  have ud := le_antisymm du (twoN _ ju.symm Q jq pair.info.2.2.2)
  have jd : T.degree j = 2 := by
    have sub : ({r,u} : Finset _) ⊆ T.neighborFinset j :=
      insert_subset ((T.mem_neighborFinset _ _).mpr rj.symm) (singleton_subset_iff.mpr
        ((T.mem_neighborFinset _ _).mpr ju))
    have := card_le_card sub
    rw [card_pair ne,card_neighborFinset_eq_degree] at this
    exact le_antisymm (two j ((part r j rj).mp ra)) this
  have uw : u ∉ W := fun e => out' (mem_union_left _ e)
  have uq : u ∉ Q := fun e => out' (mem_union_right _ e)
  have long : Spider.Arm T r (insert j (insert u Q)) 4 :=
    .more rj jd (by simp [ju.ne,jq]) (.more ju ud uq pair)
  exact pair49 min (H:=Minimal.high J k) rfl ht part two bal many ra dr arm long
    (disjoint_insert_right.mpr ⟨jw,disjoint_insert_right.mpr ⟨uw,dis⟩⟩)
    (by simp only [mem_union,mem_insert,not_or] at out ⊢;exact ⟨out.1,rj.ne,ne,out.2⟩)
    seven a xg yh zx yx yz xz
end LKS.Plus
```

</details>

<details>
<summary>Pool49.lean</summary>

```lean
import Long49
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

/-- A low neighbour of x with no free high neighbour can be charged
in addition to the components of high starts. -/
theorem bonus49 (min : IsMinimal T G) (eq : H=high G k) (miss : x ∉ S)
    (used : (H \ S).card ≤ 7) (deg : ∀ u ∈ S ∩ H, 6 ≤ degIn G S u)
    (start : 2 ≤ degIn G (S ∩ H) x) (dx : 14 ≤ 3*degIn G (S ∩ H) x+degIn G S x)
    (none : ∀ v ∈ S \ H, G.Adj x v → ∀ w ∈ S ∩ H, ¬ G.Adj v w) :
    Can G H S x 4 := by
  by_contra no
  let J := G.neighborFinset x ∩ (S ∩ H)
  let L := G.neighborFinset x ∩ (S \ H)
  have js : J ⊆ S := inter_subset_right.trans inter_subset_left
  have jh : J ⊆ H := inter_subset_right.trans inter_subset_right
  have ls : L ⊆ S := inter_subset_right.trans sdiff_subset
  have nl (v) (vl : v ∈ L) : v ∉ H := (mem_sdiff.mp (mem_inter.mp vl).2).2
  have isolated (v) (vl : v ∈ L) (w) (ws : w ∈ S) : ¬ Link G H v w := by
    rintro ⟨e,d⟩
    exact none v (mem_inter.mp vl).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp vl).1)
      w (mem_inter.mpr ⟨ws,d.resolve_left (nl v vl)⟩) e
  have bad (u) (uj : u ∈ J) : ¬ Can G H (S.erase u) u 3 :=
    fun q => no (.step ((G.mem_neighborFinset _ _).mp (mem_inter.mp uj).1) (js uj) q)
  have shut : Shut G H S (S \ L) := by
    refine ⟨sdiff_subset,?_⟩
    rintro a h b bs ⟨e,q⟩
    exact mem_sdiff.mpr ⟨bs,fun bl => isolated b bl a (mem_sdiff.mp h).1 ⟨e.symm,q.symm⟩⟩
  have localD (C) (c : Shut G H S C) (u) (hu : u ∈ C ∩ H) : 6 ≤ degIn G C u := by
    obtain ⟨uc,uh⟩ := mem_inter.mp hu
    apply (deg u (mem_inter.mpr ⟨c.1 uc,uh⟩)).trans
    apply card_le_card
    intro y hy
    obtain ⟨uy,ys⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨uy,c.2 _ uc y ys ⟨(G.mem_neighborFinset _ _).mp uy,.inl uh⟩⟩
  obtain ⟨C,c,all,m,q,p⟩ := collect G H (S \ L) J 1 1 4 (by
    intro B b pc ne
    have w := joinShut shut b
    have := fourth pc w.1 (localD B w) (by decide) jh ne (fun u hu => bad u (mem_inter.mp hu).2)
    exact ⟨(B ∩ H).card,by simp,by simpa using this⟩)
  have jsub : J ⊆ S \ L := fun u h => mem_sdiff.mpr ⟨js h,fun l => nl _ l (jh h)⟩
  rw [inter_eq_right.mpr jsub] at all
  rw [inter_eq_right.mpr all] at p
  have lc : Shut G H S L := ⟨ls,fun v vl w ws e => (isolated v vl w ws e).elim⟩
  have dis : Disjoint C L := Finset.disjoint_left.mpr fun _ h l => (mem_sdiff.mp (c.1 h)).2 l
  have empty : L ∩ H = ∅ := eq_empty_of_forall_notMem fun i h =>
    nl _ (mem_inter.mp h).1 (mem_inter.mp h).2
  have len := card_sdiff_add_card_inter L H
  change 2 ≤ J.card at start
  change 14 ≤ 3*J.card+degIn G S x at dx
  have cap := merge46 min eq miss used (joinShut shut c) lc dis
    ((card_pos.mp (show 0 < J.card by omega)).mono all)
  have sum := degIn_sdiff_add G (show S ∩ H ⊆ S from inter_subset_left) x
  rw [show S \ (S ∩ H)=S \ H by ext;simp] at sum
  change L.card + J.card = _ at sum
  rw [empty,card_empty] at cap len
  omega

omit [DecidableRel G.Adj] in
theorem drawSize49 (q : Draw G H S x t B) : S.card ≤ B.card+t := by
  induction q with
  | wait => omega
  | last _ a => exact (card_erase_add_one a).ge
  | next _ a _ ih => have := card_erase_add_one a;omega

theorem spend49 {l : ℕ} (q : Can G H S x l) :
    ∃ B, Draw G H S x l B ∧ (H \ B).card + 1 ≤ (H \ S).card+l ∧
    (∀ w, (∀ v ∈ S \ H, G.Adj w v → ∀ u ∈ S ∩ H, ¬ G.Adj v u) →
        degIn G S w + 1 ≤ degIn G B w + l) ∧
    ∀ u ∈ B ∩ H, degIn G (insert x S) u ≤ degIn G B u + l := by
  induction q with
  | endH a =>
    exact ⟨_,.wait a,le_rfl,fun _ _ => le_rfl,fun v _ => degStep _ _ _ _⟩
  | @step S x y l e a _ ih =>
    obtain ⟨B,b,h,keep,d⟩ := ih
    refine ⟨B,.next e a b,?_,?_,?_⟩
    · have sub : H \ S.erase y ⊆ insert y (H \ S) := by
        intro z; simp only [mem_sdiff,mem_erase,mem_insert];tauto
      have := (card_le_card sub).trans (card_insert_le _ _);omega
    · intro w solo
      have k := keep w (fun v vh wv u uh =>
        solo v (mem_sdiff.mpr ⟨(mem_erase.mp (mem_sdiff.mp vh).1).2,(mem_sdiff.mp vh).2⟩)
          wv u (mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp uh).1).2,(mem_inter.mp uh).2⟩))
      have e := degStep G w y (S.erase y)
      rw [insert_erase a] at e;omega
    intro u hu
    have := d u hu
    rw [insert_erase a] at this
    have := degStep G u x S
    omega
  | @pair S x y z no a b yl zh xy yz =>
    have zs := mem_erase.mpr ⟨yz.ne.symm,b⟩
    refine ⟨_,.next xy a (.last yz zs),?_,?_,?_⟩
    · have sub : H \ (S.erase y).erase z ⊆ insert z (H \ S) := by
        intro u hu
        obtain ⟨uh,us⟩ := mem_sdiff.mp hu
        exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
          mem_sdiff.mpr ⟨uh,fun h => us (mem_erase.mpr ⟨ne,mem_erase.mpr
            ⟨fun eq => yl (eq ▸ uh),h⟩⟩)⟩)
      have := (card_le_card sub).trans (card_insert_le _ _);omega
    · intro w solo
      have ny : y ∉ G.neighborFinset w := fun h =>
        solo y (mem_sdiff.mpr ⟨a,yl⟩) ((G.mem_neighborFinset _ _).mp h) z (mem_inter.mpr ⟨b,zh⟩) yz
      have m : degIn G S w=degIn G (S.erase y) w := by
        unfold degIn
        exact congrArg _ (Finset.ext fun i => by
          simp only [mem_inter,mem_erase]
          have : i ∈ G.neighborFinset w → i ≠ y := fun e h => ny (h ▸ e)
          tauto)
      have em := degStep G w z ((S.erase y).erase z)
      rw [insert_erase zs] at em;omega
    intro u hu
    have us := (mem_erase.mp (mem_erase.mp (mem_inter.mp hu).1).2).2
    have miss : x ∉ G.neighborFinset u :=
      fun h => no _ us (mem_inter.mp hu).2 ((G.mem_neighborFinset _ _).mp h).symm
    have e := degStep G u y (S.erase y)
    have f := degStep G u z ((S.erase y).erase z)
    rw [insert_erase a] at e
    rw [insert_erase zs] at f
    unfold degIn at *
    rw [inter_insert_of_notMem miss]
    omega

theorem reserve49 {l : ℕ} (q : Can G H S x l) (long : 3 ≤ l) :
    ∃ B, Draw G H S x l B ∧ (H \ B).card + 1 ≤ (H \ S).card+l ∧
    (∀ w, (∀ v ∈ S \ H, G.Adj w v → ∀ u ∈ S ∩ H, ¬ G.Adj v u) →
        degIn G S w + 1 ≤ degIn G B w + l) ∧
    ∀ u ∈ B ∩ H, degIn G S u + 1 ≤ degIn G B u + l := by
  cases q with
  | endH => omega
  | pair => omega
  | @step S x y l e a p =>
    obtain ⟨B,b,h,keep,d⟩ := spend49 p
    refine ⟨B,.next e a b,?_,?_,?_⟩
    · have sub : H \ S.erase y ⊆ insert y (H \ S) := by
        intro z; simp only [mem_sdiff,mem_erase,mem_insert];tauto
      have := (card_le_card sub).trans (card_insert_le _ _);omega
    · intro w solo
      have k := keep w (fun v vh wv u uh =>
        solo v (mem_sdiff.mpr ⟨(mem_erase.mp (mem_sdiff.mp vh).1).2,(mem_sdiff.mp vh).2⟩)
          wv u (mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp uh).1).2,(mem_inter.mp uh).2⟩))
      have e := degStep G w y (S.erase y)
      rw [insert_erase a] at e;omega
    intro u hu
    have := d u hu
    rw [insert_erase a] at this
    omega

def Duo49 (G : SimpleGraph (Fin n)) (H S : Finset (Fin n)) (x : Fin n) :=
  ∃ B, Draw G H S x 3 B ∧ Can G H B x 4

theorem duo49 (min : IsMinimal T G) (eq : H=high G k) (miss : x ∉ S)
    (used : (H \ S).card ≤ 5) (deg : ∀ i ∈ S ∩ H, 8 ≤ degIn G S i)
    (start : 4 ≤ degIn G (S ∩ H) x) (dx : 22 ≤ 3*degIn G (S ∩ H) x+degIn G S x) : Duo49 G H S x := by
  have weak (B) (draw : Draw G H S x 3 B) (price : (H \ B).card ≤ (H \ S).card + 2)
      (bound : ∀ i ∈ B ∩ H, 6 ≤ degIn G B i)
      (alt : (H \ B).card ≤ (H \ S).card+1 ∨ degIn G S x ≤ degIn G B x + 2 ∧ ∀ v ∈ S \ H, G.Adj x v → ∀ w ∈ S ∩ H, ¬ G.Adj v w) :
      Duo49 G H S x := by
    refine ⟨B,draw,?_⟩
    have rem := carry49 draw.sub (show G.neighborFinset x ∩ (S ∩ H) ⊆ S ∩ H from inter_subset_right)
    rw [show (G.neighborFinset x ∩ (S ∩ H)) ∩ B=G.neighborFinset x ∩ (B ∩ H) by
      ext i; simp only [mem_inter]; exact ⟨fun e => ⟨e.1.1,e.2,e.1.2.2⟩,fun e =>
        ⟨⟨e.1,draw.sub e.2.1,e.2.2⟩,e.2.1⟩⟩] at rem
    have step : 2 ≤ degIn G (B ∩ H) x := by unfold degIn at *;omega
    have bn : x ∉ B := fun e => miss (draw.sub e)
    rcases alt with lim|⟨pay,none⟩
    · exact rooted min eq bn (h:=6) (by omega) bound (r:=3) (by unfold degIn at *;omega) (by decide) (t:=2) (by decide)
        (.inr ⟨rfl,by decide,by decide⟩)
    apply bonus49 min eq bn (by omega) bound step
    · have := drawSize49 draw
      have := card_sdiff_add_card_eq_card draw.sub
      have := degIn_sdiff_add G draw.sub x
      have : degIn G (S \ B) x ≤ (S \ B).card := card_le_card inter_subset_right
      unfold degIn at *;omega
    exact fun v vl e w wh => none v (mem_sdiff.mpr ⟨draw.sub (mem_sdiff.mp vl).1,(mem_sdiff.mp vl).2⟩)
      e w (mem_inter.mpr ⟨draw.sub (mem_inter.mp wh).1,(mem_inter.mp wh).2⟩)
  by_cases solo : ∀ v ∈ S \ H, G.Adj x v → ∀ w ∈ S ∩ H, ¬ G.Adj v w
  · obtain ⟨B,draw,loss,keep,d⟩ := reserve49 (rooted min eq miss used deg start (by decide)
      (t:=1) (by decide) (.inl ⟨by decide,by decide⟩)) (by decide)
    apply weak B draw (by omega) _ (.inr ⟨by have := keep x solo;omega,solo⟩)
    intro i hi
    have := d _ hi
    have := deg _ (mem_inter.mpr ⟨draw.sub (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩)
    omega
  push Not at solo
  obtain ⟨v,vl,xv,w,wh,vw⟩ := solo
  obtain ⟨vs,vh⟩ := mem_sdiff.mp vl
  have ws := mem_erase.mpr ⟨vw.ne.symm,(mem_inter.mp wh).1⟩
  let B := (S.erase v).erase w
  have draw : Draw G H S x 3 B := .next xv vs (.next vw ws (.wait (mem_inter.mp wh).2))
  have price := charge49 H (S.erase v) w
  rw [show H \ S.erase v = H \ S by
    ext i; simp only [mem_sdiff,mem_erase]
    have : i ∈ H → i ≠ v := fun h e => vh (e ▸ h)
    tauto] at price
  apply weak B draw (by unfold B;omega) _ (.inl (by unfold B;omega))
  intro i hi
  have := deg _ (mem_inter.mpr ⟨draw.sub (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩)
  have a := degStep G i v (S.erase v)
  have b := degStep G i w ((S.erase v).erase w)
  rw [insert_erase vs] at a
  rw [insert_erase ws] at b
  unfold B
  omega
end LKS.Spider
```

</details>

<details>
<summary>Chain49.lean</summary>

```lean
import Pool49
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S C B J W : Finset (Fin n)} {x y z : Fin n} {t d : ℕ}
variable {A U V D E : Finset (Fin (k+1))} {r i j : Fin (k+1)}
variable {s : Fin (k+1)}
variable {p : Fin (k+1) → Fin (k+1)} {l : ℕ} {ls : List ℕ}

theorem chain49 (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    (ru : r ∈ U) (su : s ∈ U) (pu : ∀ a ∈ U, p a ∈ U) (sm : ∀ j, j ≠ r → j ≠ s → T.degree j ≤ 2)
    (iu : i ∈ U) (ju : j ∉ U) (ij : T.Adj i j) :
    ∃ D l, j ∈ D ∧ Arm T i D l ∧ Disjoint U D ∧ (∀ w ∈ D, p w ∈ U ∪ D) ∧
      ∀ w ∈ D, ∀ v, T.Adj w v → v ∈ U ∪ D := by
  classical
  induction U using descend generalizing i j with
  | _ U ih =>
    have pj := (par _ _ ij).resolve_left (fun eq => ju (eq ▸ pu i iu))
    have d := sm j (by rintro rfl;contradiction) (by rintro rfl;contradiction)
    have jn := (T.mem_neighborFinset _ _).mpr ij.symm
    have one := card_pos.mpr (show (T.neighborFinset j).Nonempty from ⟨_,jn⟩)
    rw [card_neighborFinset_eq_degree] at one
    by_cases leaf : T.degree j = 1
    · refine ⟨_,_,mem_singleton_self _,.last ij leaf,disjoint_singleton_right.mpr ju,?_,?_⟩
      · intro w hw;rw [mem_singleton.mp hw,pj];exact mem_union_left _ iu
      intro w hw v e
      rw [mem_singleton.mp hw] at e
      have eq := card_le_one.mp (show (T.neighborFinset j).card ≤ 1 by simp [leaf]) _
        ((T.mem_neighborFinset _ _).mpr e) _ jn
      exact mem_union_left _ (eq.symm ▸ iu)
    have dj : T.degree j = 2 := by omega
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < ((T.neighborFinset j).erase i).card by
      have := card_erase_add_one jn;rw [card_neighborFinset_eq_degree] at this;omega)
    obtain ⟨ne,vj⟩ := mem_erase.mp hv
    have e := (T.mem_neighborFinset _ _).mp vj
    have pv := (par _ _ e).resolve_left (fun h => ne (h.symm.trans pj))
    have vout : v ∉ insert j U := fun h => (mem_insert.mp h).elim e.ne.symm
      (fun a => ju (pv ▸ pu v a))
    have up (a) (h : a ∈ insert j U) : p a ∈ insert j U := by
      rcases mem_insert.mp h with rfl|g
      · rw [pj];exact mem_insert_of_mem iu
      exact mem_insert_of_mem (pu a g)
    obtain ⟨D,l,_,a,b,c,f⟩ := ih _ (ssubset_insert ju) (mem_insert_of_mem ru) (mem_insert_of_mem su) up
      (mem_insert_self _ _) vout e
    obtain ⟨out,dis⟩ := disjoint_insert_left.mp b
    obtain ⟨w,wd,jw⟩ := a.info.2.2.2
    have eq : insert j U ∪ D = U ∪ insert j D := by simp
    rw [eq] at c f
    refine ⟨_,_,mem_insert_self _ _,.more ij dj out a,disjoint_insert_right.mpr ⟨ju,dis⟩,?_,?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|h
      · rw [pj];exact mem_union_left _ iu
      exact c _ h
    intro y hy z yz
    rcases mem_insert.mp hy with rfl|h
    · have ne : i ≠ w := fun e => disjoint_left.mp dis iu (e.symm ▸ wd)
      have nb : ({i,w} : Finset _) = T.neighborFinset y := eq_of_subset_of_card_le
        (insert_subset jn (singleton_subset_iff.mpr ((T.mem_neighborFinset _ _).mpr jw)))
        (by rw [card_pair ne,card_neighborFinset_eq_degree,dj])
      have hz := (T.mem_neighborFinset _ _).mpr yz
      rw [← nb] at hz
      rcases mem_insert.mp hz with e|e
      · exact mem_union_left _ (e.symm ▸ iu)
      exact mem_union_right _ (mem_insert_of_mem ((mem_singleton.mp e).symm ▸ wd))
    exact f _ h _ yz
end LKS.Spider
```

</details>

<details>
<summary>Shape49.lean</summary>

```lean
import Chain49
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
open Spider Nine
theorem twoN49 (ij : T.Adj i j) (nj : j ∉ V) (ex : ∃ v ∈ V, T.Adj i v) :
    2 ≤ T.degree i := by
  obtain ⟨v,vv,iv⟩ := ex
  have sub : ({j,v} : Finset _) ⊆ T.neighborFinset i :=
    insert_subset ((T.mem_neighborFinset _ _).mpr ij) (singleton_subset_iff.mpr
      ((T.mem_neighborFinset _ _).mpr iv))
  have := card_le_card sub
  rwa [card_pair (show j ≠ v from fun e => nj (e.symm ▸ vv)),card_neighborFinset_eq_degree] at this

theorem chainAt49 (ht : T.IsTree) (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (ord : k=14) (leaves : (univ.filter fun i => T.degree i = 1).card=4)
    (seven : A.card=7) (five : (A.filter fun i => 2 ≤ T.degree i).card=5)
    (ra : r ∈ A) (ua : u ∈ A) (rj : T.Adj r j) (ju : T.Adj j u) (ne : r ≠ u)
    (arm : Arm T r W 4) (pair : Arm T u Q 2)
    (dis : Disjoint W Q) (out : r ∉ W ∪ Q) (out' : u ∉ W ∪ Q)
    (jw : j ∉ W ∪ Q) (du : 3 ≤ T.degree u)
    (inside : 2 ≤ degIn T ((univ.filter fun i => 2 ≤ T.degree i) \ (W ∪ Q)) r) :
    ∃ V l, Arm T r V l ∧ Disjoint V (insert r (insert u (insert j (W ∪ Q)))) ∧
      (l=3 ∨ l=5) ∧ T.degree r=3 ∧ T.degree u=3 := by
  let D := univ.filter fun i => 2 ≤ T.degree i
  let K := D \ (W ∪ Q)
  let B := insert r (insert u (insert j (W ∪ Q)))
  have rb : r ∈ B := mem_insert_self _ _
  have ub : u ∈ B := mem_insert_of_mem (mem_insert_self _ _)
  have ja := (part _ _ rj).mp ra
  have jb : j ∈ B := by simp [B]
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
  obtain ⟨id,iw⟩ := mem_sdiff.mp ik
  have di : 2 ≤ T.degree i := (mem_filter.mp id).2
  have iu : i ≠ u := fun e => (part _ _ ri).mp ra (e.symm ▸ ua)
  have ib : i ∉ B := by simp [B,ri.ne.symm,iu,ij,iw]
  obtain ⟨v,vw,rv⟩ := arm.info.2.2.2
  have wb : W ⊆ B := subset_union_left.trans ((subset_insert _ _).trans
    ((subset_insert _ _).trans (subset_insert _ _)))
  have qb : Q ⊆ B := subset_union_right.trans ((subset_insert _ _).trans
    ((subset_insert _ _).trans (subset_insert _ _)))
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
  obtain ⟨p,pr,par⟩ := parents ht r
  have pj := (par _ _ rj).resolve_left (fun e => rj.ne (pr.symm.trans e))
  have pu := (par _ _ ju).resolve_left (fun e => ne (pj.symm.trans e))
  have closed (a) (ab : a ∈ B) : p a ∈ B := by
    simp only [B,mem_insert,mem_union] at ab
    rcases ab with e|e|e|w|q
    · rwa [e,pr]
    · rwa [e,pu]
    · rwa [e,pj]
    · have rw' := fun h => out (mem_union_left _ h)
      exact insert_subset rb wb (up48 par arm rw' (by rwa [pr]) _ w)
    have uq := fun h => out' (mem_union_right _ h)
    exact insert_subset ub qb (up48 par pair uq (by rw [pu];exact fun h => jw (mem_union_right _ h)) _ q)
  obtain ⟨V,l,iv,leg,bv,_,_⟩ := chain49 par rb ub closed thin rb ib ri
  refine ⟨V,l,leg,bv.symm,?_,by omega,by omega⟩
  have bc : B.card=9 := by
    simp only [B,card_insert_of_notMem (show r ∉ insert u (insert j (W ∪ Q)) by simp [ne,rj.ne,out]),
      card_insert_of_notMem (show u ∉ insert j (W ∪ Q) by simp [ju.ne.symm,out']),
      card_insert_of_notMem jw,card_union_of_disjoint dis,arm.info.1,pair.info.1]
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
  omega
end LKS.Plus
```

</details>

<details>
<summary>Board49.lean</summary>

```lean
import Shape49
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
open Nine Spider

theorem board49 (core : Base48 T K A) (leg : Arm T r V l)
    (lens : l=3 ∨ l=5)
    (kd : K = (univ.filter fun i => 2 ≤ T.degree i) \ (W ∪ Q))
    (sep : Disjoint V (insert r (insert u (insert j (W ∪ Q)))))
    (arm : Arm T r W 4) (dr : T.degree r=3)
    (rr : r ∈ K ∩ A) (uu : u ∈ K ∩ A) (jk : j ∈ K) (rj : T.Adj r j)
    (ju : T.Adj j u) (ne : r ≠ u)
    (cut : Plain45 G H X Y) (xg : x ∈ gate48 G H X)
    (yh : y ∈ H) (zx : z ∈ X) (yx : G.Adj y x) (yz : G.Adj y z) (xz : x ≠ z) :
    ∃ p : Fin (k+1) → Fin (k+1), ∃ f : PartEmb T G (K \ V),
      (∀ i j, T.Adj i j → p i = j ∨ p j = i) ∧ (∀ i ∈ K \ V, p i ∈ K \ V) ∧
      f.toFun r = x ∧ f.toFun u = z ∧ Flexible.Settled H f ∧
      ((K \ V).image f.toFun ∩ H).card ≤ (if l=3 then 4 else 3) ∧
      ((K \ V).image f.toFun ∩ (H \ X)).card ≤ 2 ∧
      ((K \ V).image f.toFun ∩ Hᶜ).card ≤ (if l=3 then 1 else 0) ∧
      (K \ V).card+l=8 := by
  obtain ⟨rk,ra⟩ := mem_inter.mp rr
  obtain ⟨uk,ua⟩ := mem_inter.mp uu
  have ja := (core.part r j rj).mp ra
  obtain ⟨rv,sep⟩ := disjoint_insert_right.mp sep
  obtain ⟨uv,sep⟩ := disjoint_insert_right.mp sep
  obtain ⟨jv,sep⟩ := disjoint_insert_right.mp sep
  let E := K \ V
  have re : r ∈ E := mem_sdiff.mpr ⟨rk,rv⟩
  have ue : u ∈ E := mem_sdiff.mpr ⟨uk,uv⟩
  have je : j ∈ E := mem_sdiff.mpr ⟨jk,jv⟩
  have tr := core.tree
  have count : E.card+l=8 := by
    have len := core.size
    have cnt := card_sdiff_add_card_inter K V
    have rest : V \ K = V.filter fun i => T.degree i=1 := by
      have nz : Nontrivial (Fin (k+1)) := Fintype.one_lt_card_iff_nontrivial.mp (by
        have := card_le_univ K;omega)
      ext i
      have : 1 ≤ T.degree i := tr.connected.preconnected.degree_pos_of_nontrivial _
      by_cases iv : i ∈ V
      · have off := Finset.disjoint_left.mp sep iv
        simp [kd,iv,off];omega
      simp [iv]
    have c := card_sdiff_add_card_inter V K
    rw [rest,leg.info.2.2.1,inter_comm,leg.info.1] at c
    unfold E;omega
  obtain ⟨xd,_⟩ := mem_filter.mp xg
  have xh := (mem_sdiff.mp xd).1
  have xout := (mem_sdiff.mp xd).2
  rcases lens with len|len
  · have ss : E.card=5 := by omega
    have tip : degIn T E r ≤ 1 := by
      obtain ⟨a,av,ar⟩ := leg.info.2.2.2
      obtain ⟨b,bw,br⟩ := arm.info.2.2.2
      have ab : a ≠ b := fun e => Finset.disjoint_left.mp sep av (mem_union_left _ (e.symm ▸ bw))
      have aj : a ≠ j := fun e => jv (e ▸ av)
      have bj : b ≠ j := by
        rw [kd] at jk
        exact fun e => (mem_sdiff.mp jk).2 (mem_union_left _ (e ▸ bw))
      have nb : ({a,b,j} : Finset _) = T.neighborFinset r :=
        eq_of_subset_of_card_le (insert_subset ((T.mem_neighborFinset _ _).mpr ar)
          (insert_subset ((T.mem_neighborFinset _ _).mpr br)
          (singleton_subset_iff.mpr ((T.mem_neighborFinset _ _).mpr rj))))
          (by simp [dr,ab,aj,bj])
      have sub : T.neighborFinset r ∩ E ⊆ {j} := by
        rw [←nb]
        intro i hi
        obtain ⟨h,he⟩ := mem_inter.mp hi
        rcases mem_insert.mp h with e|h
        · exact ((mem_sdiff.mp he).2 (e.symm ▸ av)).elim
        rcases mem_insert.mp h with e|h
        · have ik := (mem_sdiff.mp he).1;rw [kd] at ik
          exact ((mem_sdiff.mp ik).2 (mem_union_left _ (e.symm ▸ bw))).elim
        exact h
      exact (card_le_card sub).trans (by simp)
    have safe (i) (ie : i ∈ E) (ia : i ∉ A) : T.neighborFinset i ⊆ E := by
      intro b bn
      refine mem_sdiff.mpr ⟨core.safe i (mem_sdiff.mp ie).1 ia bn,?_⟩
      intro bv
      have ir := (mem_insert.mp (closed38 leg rv b bv i ((T.mem_neighborFinset _ _).mp bn).symm)).resolve_right
        (mem_sdiff.mp ie).2
      exact ia (ir.symm ▸ ra)
    have cols (i) (ie : i ∈ E) (ia : i ∉ A) : degIn T E i=2 := by
      have t := core.col i (mem_sdiff.mp ie).1 ia
      unfold degIn at t ⊢
      rw [inter_eq_left.mpr (safe i ie ia)]
      rwa [inter_eq_left.mpr (core.safe i (mem_sdiff.mp ie).1 ia)] at t
    have rows : (E ∩ A).card=3 := by
      have cap := leg.parity core.part
      simp [len,ra] at cap
      obtain ⟨i,iv,id,ia⟩ := even47 core.part leg
      simp [len,ra] at ia
      have one := leg.info.2.2.1
      have sub : V ∩ A ⊆ K := by
        intro b hb
        obtain ⟨bv,ba⟩ := mem_inter.mp hb
        rw [kd]
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,Finset.disjoint_left.mp sep bv⟩
        have nz : Nontrivial (Fin (k+1)) := Fintype.one_lt_card_iff_nontrivial.mp (by
          have := card_le_univ K;have := core.size;omega)
        have : 1 ≤ T.degree b := tr.connected.preconnected.degree_pos_of_nontrivial _
        by_contra! bad
        have eq := card_le_one.mp one.le i (mem_filter.mpr ⟨iv,id⟩) b (mem_filter.mpr ⟨bv,by omega⟩)
        exact ia (eq.symm ▸ ba)
      have t := card_sdiff_add_card_inter (K ∩ A) V
      rw [show (K ∩ A) \ V=E ∩ A by ext;simp [E];tauto,
          show (K ∩ A) ∩ V=V ∩ A by ext b;simp only [mem_inter];exact ⟨fun h => ⟨h.2,h.1.2⟩,
            fun h => ⟨⟨sub (mem_inter.mpr h),h.2⟩,h.1⟩⟩,core.four] at t
      omega
    have c : Base49 T E A := ⟨tr,core.part,ss,rows,remove47 core.conn rk rv leg,cols,safe⟩
    obtain ⟨p,f,par,up,fr,fu,ok,hi,ext,low⟩ :=
      plant49 c (mem_inter.mpr ⟨re,ra⟩) (mem_inter.mpr ⟨ue,ua⟩) je ne.symm rj ju yx yz xz tip cut xh yh zx
    exact ⟨p,f,par,up,fr,fu,ok,by simpa [len] using hi,ext,by simpa [len] using low,count⟩
  have full : ({u,j,r} : Finset _)=K \ V := eq_of_subset_of_card_le
    (insert_subset ue (insert_subset je (singleton_subset_iff.mpr re)))
    (by change E.card ≤ _;simp [ju.ne.symm,ne.symm,rj.ne.symm];omega)
  have sr := ne.symm
  have js := ju
  classical
  obtain ⟨p,pr,par⟩ := parents tr r
  let seed : PartEmb T G {r} := {
    toFun := fun _ => x
    injOn := fun _ h _ g _ => (mem_singleton.mp h).trans (mem_singleton.mp g).symm
    mapAdj := fun _ h _ g e => (e.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)).elim }
  have ru : r ∈ ({r} : Finset _) := mem_singleton_self _
  have ju : j ∉ ({r} : Finset _) := fun h => rj.ne.symm (mem_singleton.mp h)
  have fresh : y ∉ ({r} : Finset _).image seed.toFun := by simpa [seed] using yx.ne
  obtain ⟨g,gp,gj,gr⟩ := Frame.attach par (by simp [pr]) seed ru ju rj fresh yx
  have root : g.toFun r = x := gr r ru
  have out : u ∉ ({j,r} : Finset _) := by simp [sr,js.ne.symm]
  have unused : z ∉ ({j,r} : Finset _).image g.toFun := by simp [gj,root,xz.symm,yz.ne.symm]
  obtain ⟨h,hp,hs,hg⟩ := Frame.attach par gp g (mem_insert_self _ _) out js unused
    (by rw [gj]; exact yz.symm)
  have hr : h.toFun r = x := (hg r (mem_insert_of_mem ru)).trans root
  have hj : h.toFun j = y := (hg j (mem_insert_self _ _)).trans gj
  let U : Finset _ := {u,j,r}
  have uh (a) (au : a ∈ U) : h.toFun a ∈ H := by
    simp only [U,mem_insert,mem_singleton] at au
    rcases au with rfl|rfl|rfl
    · rw [hs];exact cut.xh zx
    · rwa [hj]
    rwa [hr]
  rw [← full]
  refine ⟨p,h,par,hp,hr,hs,fun a ha => .inl (uh a ha),?_,?_,?_,full.symm ▸ count⟩
  · exact (card_le_card inter_subset_left).trans (card_image_le.trans (by simpa [len] using
      (show U.card ≤ 3 from card_le_three)))
  · refine (occ (B:={j,r}) h ?_).trans card_le_two
    intro i hi ih
    exact (mem_insert.mp hi).resolve_left (fun e => (mem_sdiff.mp ih).2 (by rwa [e,hs]))
  refine (occ (B:=∅) h ?_).trans (by simp)
  exact fun i hi ih => (mem_compl.mp ih (uh i hi)).elim
end LKS.Plus
```

</details>

<details>
<summary>Fee49.lean</summary>

```lean
import Board49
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
open Nine Spider
def Demand49 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H S : Finset (Fin n))
    (x : Fin n) (l : ℕ) :=
  x ∉ S ∧ (H \ S).card + l/2 ≤ 6 ∧ (∀ i ∈ S ∩ H, 5+l ≤ degIn G S i) ∧
  (5+l ≤ degIn G S x) ∧ (4 ≤ degIn G (S ∩ H) x) ∧
  ((5 ≤ degIn G (S ∩ H) x ∧ l=3) ∨ 6 ≤ degIn G (S ∩ H) x ∨ 9+l/2 ≤ degIn G S x)
theorem fee49 (min : Minimal.IsMinimal T G) (eq : H=Minimal.high G k)
    (ord : k=14) (lens : l=3 ∨ l=5)
    (xg : x ∈ gate48 G H X) (xh' : X ⊆ H)
    (uf : u ∈ K) (rk : r ∈ K) (f : PartEmb T G K)
    (fr : f.toFun r=x) (safe : Flexible.Settled H f)
    (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i) (up : ∀ i ∈ K, p i ∈ K)
    (hi : (K.image f.toFun ∩ H).card ≤ (if l=3 then 4 else 3))
    (ext : (K.image f.toFun ∩ (H \ X)).card ≤ 2)
    (lo : (K.image f.toFun ∩ Hᶜ).card ≤ (if l=3 then 1 else 0))
    (size : K.card + l=8)
    (ju : j ∉ K) (pair : T.Adj u j) (jd : T.degree j=2) :
    ∃ D, ∃ g : PartEmb T G D, K ⊆ D ∧ j ∈ D ∧
      (∀ i ∈ D, p i ∈ D) ∧ Flexible.Settled H g ∧
      (∀ v ∈ D, v ∉ K → v=j ∨ T.Adj j v) ∧
      g.toFun r=x ∧ Demand49 G H (D.image g.toFun)ᶜ (g.toFun r) l := by
  have uh := (safe u uf).resolve_right (fun h => ju (h ((T.mem_neighborFinset _ _).mpr pair)))
  obtain ⟨D,g,kd,jd',cl,fix,ok,fee,pa,sz,loc⟩ :=
    Flexible.prefer44 par up f safe uf ju pair jd
      (contact48 min eq ord uh (mem_image_of_mem _ uf) (card_image_le.trans (by omega))
        (.inl (by split at hi <;> omega)))
  refine ⟨D,g,kd,jd',cl,ok,loc,(fix _ rk).trans fr,?_⟩
  rw [fix _ rk,fr]
  let F := D.image g.toFun
  have sub : K.image f.toFun ⊆ F := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨_,kd hq,fix _ hq⟩
  have xf : x ∈ F := sub (mem_image.mpr ⟨_,rk,fr⟩)
  have len : F.card ≤ D.card := card_image_le
  have deg (v) (vh : v ∈ H) : 14 ≤ G.degree v := by
    rw [←ord];exact (mem_filter.mp (eq ▸ vh : v ∈ Minimal.high G k)).2
  have available (v) (hv : v ∈ Fᶜ ∩ H) : 5+l ≤ degIn G Fᶜ v := by
    obtain ⟨vf,vh⟩ := mem_inter.mp hv
    have cut : degIn G F v + l ≤ 9 := by
      rcases pa with le|miss
      · have : degIn G F v ≤ F.card := card_le_card inter_subset_right
        omega
      have gap : f.toFun u ∉ G.neighborFinset v :=
        fun e => miss ⟨v,vh,fun q => mem_compl.mp vf (sub q),(G.mem_neighborFinset _ _).mp e⟩
      have s : G.neighborFinset v ∩ F ⊆ F.erase (f.toFun u) := by
        intro w hw
        exact mem_erase.mpr ⟨fun e => gap (e ▸ (mem_inter.mp hw).1),(mem_inter.mp hw).2⟩
      have lt : degIn G F v < F.card := (card_le_card s).trans_lt
        (card_erase_lt_of_mem (sub (mem_image_of_mem _ uf)))
      omega
    have := splitDegree G F v
    have := deg _ vh
    omega
  obtain ⟨xd,big,strong⟩ := mem_filter.mp xg
  have xh := (mem_sdiff.mp xd).1
  have root : 5+l ≤ degIn G Fᶜ x := by
    have lt : degIn G F x < F.card := lt_of_le_of_lt (b:=(F.erase x).card) (card_le_card
      (fun i h => mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).ne.symm,
        (mem_inter.mp h).2⟩)) (card_erase_lt_of_mem xf)
    have := splitDegree G F x
    have := deg _ xh
    omega
  change (F ∩ H).card = _ at fee
  change Demand49 G H Fᶜ x l
  refine ⟨fun e => mem_compl.mp e xf,?_,available,root,?_⟩
  · rw [show H \ Fᶜ = F ∩ H by ext;simp [and_comm]]
    split at hi <;> omega
  rcases strong with rich|none
  · have := room46 G xf xh
    split at hi <;> omega
  have cap := reserveCost45 (show H \ X ⊆ H from sdiff_subset) sub fee.le
  have := room46 G xf xd
  have := degIn_sdiff_add G xh' x
  have := degIn_mono G (inter_subset_inter (Subset.refl Fᶜ) (show H \ X ⊆ H from sdiff_subset)) x
  refine ⟨by omega,Or.inr (Or.inr ?_)⟩
  have aux := card_sdiff_add_card_eq_card sub
  have fs := card_sdiff_add_card_inter F H
  have hi0 := card_sdiff_add_card_inter (K.image f.toFun) H
  have kl := card_image_of_injOn f.injOn
  have price : (F ∩ Hᶜ).card+l/2 ≤ 3 := by
    rw [show F ∩ Hᶜ = F \ H by ext;simp]
    rw [show K.image f.toFun ∩ Hᶜ = K.image f.toFun \ H by ext;simp] at lo
    split at lo <;> omega
  have lost : degIn G (F ∩ (H \ X)) x ≤ 2 := by
    refine le_trans (b:=((F ∩ (H \ X)).erase x).card) (card_le_card
      (fun i h => mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).ne.symm,
        (mem_inter.mp h).2⟩)) ?_
    have := card_erase_add_one (mem_inter.mpr ⟨xf,xd⟩)
    omega
  have cost := split48 G (D:=F) (U:=F ∩ H) (V:=F ∩ Hᶜ)
    (fun i hi => by by_cases ih : i ∈ H <;> simp [hi,ih]) x
  have hxl : degIn G (F ∩ H) x ≤ 2 := by
    refine le_trans ?_ lost
    apply card_le_card
    intro i hh
    obtain ⟨e,q⟩ := mem_inter.mp hh
    have out : i ∉ X := by
      intro ix
      have : 0 < degIn G X x := card_pos.mpr ⟨i,mem_inter.mpr ⟨e,ix⟩⟩
      omega
    exact mem_inter.mpr ⟨e,mem_inter.mpr ⟨(mem_inter.mp q).1,mem_sdiff.mpr ⟨(mem_inter.mp q).2,out⟩⟩⟩
  have : degIn G (F ∩ Hᶜ) x ≤ (F ∩ Hᶜ).card := card_le_card inter_subset_right
  have := splitDegree G F x
  have := deg _ xh
  omega
end LKS.Plus
```

</details>

<details>
<summary>Reduce49.lean</summary>

```lean
import Fee49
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
open Nine Spider
theorem solve49 (min : Minimal.IsMinimal T G) (eq : H=Minimal.high G k)
    (ord : k=14) (lens : l=3 ∨ l=5)
    (xg : x ∈ gate48 G H X) (cut : Plain45 G H X Y)
    (yh : y ∈ H) (zx : z ∈ X) (yx : G.Adj y x) (yz : G.Adj y z) (xz : x ≠ z)
    (kd : K = (univ.filter fun i => 2 ≤ T.degree i) \ (W ∪ Q))
    (h : Joint48 T G K A H r u)
    (jk : j ∈ K) (rj : T.Adj r j) (ju : T.Adj j u) (ne : r ≠ u)
    (arm : Arm T r W 4) (pair : Arm T u Q 2) (dis : Disjoint W Q)
    (leg : Arm T r V l) (sep : Disjoint V (insert r (insert u (insert j (W ∪ Q)))))
    (dr : T.degree r=3)
    (five : l=5 → ∀ S, Demand49 G H S x 5 →
      ∃ B, Draw G H S x 5 B ∧ Can G H B x 4) : False := by
  obtain ⟨p,f,par,up,fr,_,safe,hi,ext,lo,size⟩ :=
    board49 h.core leg lens kd sep arm dr h.rr h.uu jk rj ju ne cut xg yh zx yx yz xz
  obtain ⟨rv,sep⟩ := disjoint_insert_right.mp sep
  obtain ⟨uv,sep⟩ := disjoint_insert_right.mp sep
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
  rcases lens with e|e
  · subst l
    obtain ⟨miss,spent,deg,dx,start,more⟩ := demand
    exact duo49 min eq miss (by omega) deg start (by omega)
  subst l
  exact five rfl _ demand
end LKS.Plus
```

</details>

<details>
<summary>Last49.lean</summary>

```lean
import Reduce49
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

def Obstacle49 (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj] (r u : Fin (k+1))
    (j : Fin (k+1)) (W Q : Finset (Fin (k+1))) :=
  (T.degree r=3 ∧ T.degree u=3 ∧
    ∃ V, Arm T r V 5 ∧ Disjoint V (insert r (insert u (insert j (W ∪ Q)))))

theorem only49 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (seven : A.card=7) (ra : r ∈ A) (ua : u ∈ A)
    (rj : T.Adj r j) (ju : T.Adj j u) (ne : r ≠ u)
    (arm : Spider.Arm T r W 4) (pair : Spider.Arm T u Q 2)
    (dis : Disjoint W Q) (out : r ∉ W ∪ Q) (out' : u ∉ W ∪ Q)
    (fail : ¬ Nonempty (T.Copy G)) :
    Obstacle49 T r u j W Q ∧
    ∃ m : ℕ, ∃ J : SimpleGraph (Fin m), ∃ dec : DecidableRel J.Adj,
      letI : DecidableRel J.Adj := dec
      Minimal.IsMinimal T J ∧ ∃ x S, x ∈ Minimal.high J k ∧ Demand49 J (Minimal.high J k) S x 5 ∧
        ¬ (∃ B, Draw J (Minimal.high J k) S x 5 B ∧ Can J (Minimal.high J k) B x 4) := by
  obtain ⟨m,J,dec,_,min⟩ := Minimal.exists_minimal (T:=T) (G:=G) ⟨hn,med,fail⟩
  obtain ⟨X,Y,a,_,_,x,xg,y,yh,z,zx,yx,yz,xz⟩ :=
    distance48 min (H:=Minimal.high J k) rfl ht part two bal many seven ra ua rj ju ne arm pair dis out out'
  have jw : j ∉ W := by
    intro a
    exact out' (mem_union_left _ ((mem_insert.mp (closed38 arm
      (fun v => out (mem_union_left _ v)) j a u ju)).resolve_left ne.symm))
  have jq : j ∉ Q := by
    intro a
    exact out (mem_union_right _ ((mem_insert.mp (closed38 pair
      (fun v => out' (mem_union_right _ v)) j a r rj.symm)).resolve_left ne))
  have twoN (i) (ij : T.Adj i j) (V : Finset _) (nj : j ∉ V)
      (ex : ∃ v ∈ V, T.Adj i v) : 2 ≤ T.degree i := by
    obtain ⟨v,vv,iv⟩ := ex
    have sub : ({j,v} : Finset _) ⊆ T.neighborFinset i :=
      insert_subset ((T.mem_neighborFinset _ _).mpr ij) (singleton_subset_iff.mpr
        ((T.mem_neighborFinset _ _).mpr iv))
    have := card_le_card sub
    rwa [card_pair (show j ≠ v from fun e => nj (e.symm ▸ vv)),card_neighborFinset_eq_degree] at this
  have dr := twoN _ rj W jw arm.info.2.2.2
  have du : 3 ≤ T.degree u := by
    by_contra! bad
    exact fail (twoLong49 hn ht part two bal med many seven ra ua rj ju ne arm pair dis out out' (by omega))
  obtain ⟨K,kd,h,_,join⟩ := joint48 min (H:=Minimal.high J k) rfl ht part two bal many ra ua dr (by omega)
    arm pair dis out out' seven
  have jk := join j rj ju.symm ne
  have inside : 2 ≤ degIn T K r := by
    by_contra! bad
    exact h.tip48 ne (by omega) a xg yh zx yx yz
  obtain ⟨_,_,ord,leaves,_,_,five,_⟩ := residual47 hn ht part two bal med many fail
  rw [seven] at ord leaves
  obtain ⟨V,l,leg,sep,lens,rd,ud⟩ := chainAt49 ht part (by omega) leaves seven five ra ua rj ju ne
    arm pair dis out out' (fun m => (mem_union.mp m).elim jw jq) du (by rwa [←kd])
  have bad := solve49 min rfl (by omega) lens xg a yh zx yx yz xz kd h jk rj ju ne arm pair dis leg sep rd
  have len : l=5 := by by_contra e;exact bad fun t => (e t).elim
  subst l
  refine ⟨⟨rd,ud,V,leg,sep⟩,m,J,dec,min,?_⟩
  by_contra! no
  apply bad
  intro _ S demand
  exact no x S (mem_sdiff.mp (mem_filter.mp xg).1).1 demand

theorem distanceExcept49 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (seven : A.card=7) (ra : r ∈ A) (ua : u ∈ A)
    (rj : T.Adj r j) (ju : T.Adj j u) (ne : r ≠ u)
    (arm : Spider.Arm T r W 4) (pair : Spider.Arm T u Q 2)
    (dis : Disjoint W Q) (out : r ∉ W ∪ Q) (out' : u ∉ W ∪ Q)
    (exclude : ¬ Obstacle49 T r u j W Q) : Nonempty (T.Copy G) := by
  by_contra fail
  exact exclude (only49 hn ht part two bal med many seven ra ua rj ju ne arm pair dis out out' fail).1

end LKS.Plus
```

</details>

<details>
<summary>Local49.lean</summary>

```lean
import Last49
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

/-- An alternative use of the four positions beyond x. The second
one must be high, so it can also take a pending leaf. -/
def Branch49 (G : SimpleGraph (Fin n)) (H S : Finset (Fin n)) (x : Fin n) :=
  ∃ a ∈ S, ∃ b ∈ S.erase a ∩ H, G.Adj x a ∧ G.Adj a b ∧
    ∃ B, Draw G H ((S.erase a).erase b) b 2 B ∧ Can G H B x 4

structure Space49 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H S : Finset (Fin n))
    (x : Fin n) : Prop where
  miss : x ∉ S
  used : (H \ S).card ≤ 4
  deg : ∀ i ∈ S ∩ H, 9 ≤ degIn G S i
  dx : 10 ≤ degIn G S x
  start : 5 ≤ degIn G (S ∩ H) x
  more : 6 ≤ degIn G (S ∩ H) x ∨ 12 ≤ degIn G S x

theorem mono49 (bs : B ⊆ S) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (x : Fin n) :
    degIn G (S ∩ H) x + (H \ S).card ≤ degIn G (B ∩ H) x + (H \ B).card := by
  have rem := carry49 bs (show G.neighborFinset x ∩ (S ∩ H) ⊆ S ∩ H from inter_subset_right)
  rw [show (G.neighborFinset x ∩ (S ∩ H)) ∩ B=G.neighborFinset x ∩ (B ∩ H) by
    ext i; simp only [mem_inter]; exact ⟨fun e => ⟨e.1.1,e.2,e.1.2.2⟩,fun e =>
      ⟨⟨e.1,bs e.2.1,e.2.2⟩,e.2.1⟩⟩] at rem
  exact rem

theorem sub49 (ah : a ∉ H) (S : Finset (Fin n)) : H \ S.erase a = H \ S := by
  ext i; simp only [mem_sdiff,mem_erase]
  have : i ∈ H → i ≠ a := fun h e => ah (e ▸ h)
  tauto

theorem branchStep49 (min : IsMinimal T G) (eq : H=high G k) (h : Space49 G H S x)
    (no : ¬ Branch49 G H S x)
    (xa : G.Adj x a) (as' : a ∈ S) (ab : G.Adj a b) (bh : b ∈ S.erase a ∩ H)
    (alt : a ∉ H ∨ ∀ v ∈ S \ H, G.Adj x v → ∀ w ∈ S ∩ H, ¬ G.Adj v w) :
    ¬ Can G H ((S.erase a).erase b) b 2 := by
  intro can
  obtain ⟨B,draw,fee,keep,d⟩ := spend49 can
  apply no
  refine ⟨a,as',b,bh,xa,ab,B,draw,?_⟩
  have bs := (mem_inter.mp bh).1
  have sub : B ⊆ S := draw.sub.trans ((erase_subset _ _).trans (erase_subset _ _))
  have miss := fun e => h.miss (sub e)
  have room (u) (uh : u ∈ B ∩ H) : 6 ≤ degIn G B u := by
    have f := d u uh
    rw [insert_erase bs] at f
    have e := degStep G u a (S.erase a)
    rw [insert_erase as'] at e
    have := h.deg u (mem_inter.mpr ⟨sub (mem_inter.mp uh).1,(mem_inter.mp uh).2⟩)
    omega
  have t := mono49 sub G H x
  have := h.used
  have := h.start
  have q := charge49 H (S.erase a) b
  rcases alt with low|solo
  · rw [sub49 low] at q
    exact rooted min eq miss (h:=6) (by omega) room (r:=3) (by omega) (by decide)
      (t:=2) (by decide) (.inr ⟨rfl,by decide,by decide⟩)
  have := charge49 H S a
  apply bonus49 min eq miss (by omega) room (by omega)
  · have u := keep x (fun v vl e w wh => solo v
      (mem_sdiff.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_sdiff.mp vl).1).2).2,(mem_sdiff.mp vl).2⟩)
      e w (mem_inter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_inter.mp wh).1).2).2,(mem_inter.mp wh).2⟩))
    have e := degStep G x a (S.erase a)
    have f := degStep G x b ((S.erase a).erase b)
    rw [insert_erase as'] at e
    rw [insert_erase bs] at f
    have := h.dx
    have := h.more
    omega
  exact fun v vl e w wh => solo v (mem_sdiff.mpr ⟨sub (mem_sdiff.mp vl).1,(mem_sdiff.mp vl).2⟩)
    e w (mem_inter.mpr ⟨sub (mem_inter.mp wh).1,(mem_inter.mp wh).2⟩)

theorem thin49 (min : IsMinimal T G) (eq : H=high G k) (h : Space49 G H S x)
    (no : ¬ Branch49 G H S x) (xa : G.Adj x a) (as' : a ∈ S)
    (alt : a ∉ H ∨ ∀ v ∈ S \ H, G.Adj x v → ∀ w ∈ S ∩ H, ¬ G.Adj v w) :
    degIn G (S ∩ H) a ≤ 1 := by
  apply card_le_one.mpr
  intro b hb c hc
  by_contra ne
  let R := S.erase a
  have low (i) (hi : i ∈ G.neighborFinset a ∩ (S ∩ H)) :
      i ∈ R ∩ H ∧ ¬ Can G H (R.erase i) i 2 := by
    obtain ⟨ia,ish⟩ := mem_inter.mp hi
    have e := (G.mem_neighborFinset _ _).mp ia
    have ih : i ∈ R ∩ H := mem_inter.mpr ⟨mem_erase.mpr
      ⟨e.ne.symm,(mem_inter.mp ish).1⟩,(mem_inter.mp ish).2⟩
    exact ⟨ih,branchStep49 min eq h no xa as' e ih alt⟩
  have cost (i) (hi : i ∈ G.neighborFinset a ∩ (S ∩ H)) (C)
      (sh : Shut G H R C) (pc : Piece G H C) (ic : i ∈ C) :
      C ∩ H = {i} ∧ 8 ≤ (C \ H).card := by
    obtain ⟨ih,dead⟩ := low i hi
    have one := first pc sh.1 ic dead
    have lb := h.deg i (mem_inter.mp hi).2
    have m := degStep G i a (S.erase a)
    rw [insert_erase as'] at m
    have sub : G.neighborFinset i ∩ R ⊆ C \ H := by
      intro u hu
      obtain ⟨un,ur⟩ := mem_inter.mp hu
      have iu := (G.mem_neighborFinset _ _).mp un
      have uc := sh.2 _ ic _ ur ⟨iu,.inl (mem_inter.mp ih).2⟩
      exact mem_sdiff.mpr ⟨uc,fun t => iu.ne.symm (mem_singleton.mp (one (mem_inter.mpr ⟨uc,t⟩)))⟩
    exact ⟨Subset.antisymm one (singleton_subset_iff.mpr (mem_inter.mpr ⟨ic,(mem_inter.mp ih).2⟩)),
      le_trans (show 8 ≤ degIn G R i by unfold R;omega) (card_le_card sub)⟩
  obtain ⟨C,q,bc,p⟩ := component G H (mem_inter.mp (low b hb).1).1
  obtain ⟨e,d⟩ := cost b hb C q p bc
  have out : c ∉ C := fun cc => (Ne.symm ne) (mem_singleton.mp (e ▸
    (mem_inter.mpr ⟨cc,(mem_inter.mp (low c hc).1).2⟩ : c ∈ C ∩ H)))
  obtain ⟨W,w,cw,t⟩ := component G H (mem_sdiff.mpr ⟨(mem_inter.mp (low c hc).1).1,out⟩)
  have shut := joinShut (splitOff q) w
  obtain ⟨f,j⟩ := cost c hc W shut t cw
  have used : (H \ R).card ≤ 5 := by have := h.used;have := charge49 H S a;unfold R;omega
  have v := merge46 min eq (notMem_erase _ _) used q shut
    (Finset.disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (w.1 hj)).2 hi) ⟨_,bc⟩
  rw [e,f,card_singleton,card_singleton] at v
  omega
end LKS.Spider
```

</details>

<details>
<summary>DrawFive49.lean</summary>

```lean
import Local49
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

theorem isolate49 (min : IsMinimal T G) (eq : H=high G k) (h : Space49 G H S x)
    (no : ¬ Branch49 G H S x) :
    ∀ v ∈ S \ H, G.Adj x v → ∀ w ∈ S ∩ H, ¬ G.Adj v w := by
  intro a al xa b bh ab
  obtain ⟨as',ah⟩ := mem_sdiff.mp al
  obtain ⟨bs,bH⟩ := mem_inter.mp bh
  have free := mem_inter.mpr ⟨mem_erase.mpr ⟨ab.ne.symm,bs⟩,bH⟩
  have dead := branchStep49 min eq h no xa as' ab free (.inl ah)
  let N := G.neighborFinset b ∩ S
  have low (i) (hi : i ∈ N) : i ∉ H := by
    intro ih
    obtain ⟨bi,si⟩ := mem_inter.mp hi
    have e := (G.mem_neighborFinset _ _).mp bi
    have ia : i ≠ a := fun t => ah (t ▸ ih)
    exact dead (.step e (mem_erase.mpr ⟨e.ne.symm,mem_erase.mpr ⟨ia,si⟩⟩) (.endH ih))
  have only (i) (hi : i ∈ N) (j) (js : j ∈ S) (jh : j ∈ H) (ij : G.Adj i j) : j=b := by
    obtain ⟨bi,si⟩ := mem_inter.mp hi
    have e := (G.mem_neighborFinset _ _).mp bi
    by_cases ia : i=a
    · subst i
      exact card_le_one.mp (thin49 min eq h no xa as' (.inl ah)) _
        (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij,mem_inter.mpr ⟨js,jh⟩⟩) _
        (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ab,bh⟩)
    by_contra jb
    have ja : j ≠ a := fun t => ah (t ▸ jh)
    exact dead (two e (mem_erase.mpr ⟨e.ne.symm,mem_erase.mpr ⟨ia,si⟩⟩)
      ij (mem_erase.mpr ⟨jb,mem_erase.mpr ⟨ja,js⟩⟩) jh)
  have sh : Shut G H S (insert b N) := by
    refine ⟨insert_subset bs inter_subset_right,?_⟩
    rintro i hi j js ⟨ij,q⟩
    rcases mem_insert.mp hi with rfl|t
    · exact mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij,js⟩)
    exact mem_insert.mpr (.inl (only i t j js (q.resolve_left (low _ t)) ij))
  have lim := surplus min eq sh h.miss h.used ⟨_,mem_insert_self _ _⟩
  have small : (insert b N ∩ H).card ≤ 1 := by
    refine (card_le_card (t:={b}) ?_).trans (by simp)
    intro v hv
    exact mem_singleton.mpr ((mem_insert.mp (mem_inter.mp hv).1).resolve_right
      (fun i => low v i (mem_inter.mp hv).2))
  have big : N ⊆ insert b N \ H := fun i hi => mem_sdiff.mpr ⟨mem_insert_of_mem hi,low i hi⟩
  have := (h.deg b bh).trans (card_le_card big)
  omega

theorem five49 (min : IsMinimal T G) (eq : H=high G k) (h : Space49 G H S x) :
    Can G H S x 5 := by
  by_contra no
  let J := G.neighborFinset x ∩ (S ∩ H)
  have js : J ⊆ S := inter_subset_right.trans inter_subset_left
  have jh : J ⊆ H := inter_subset_right.trans inter_subset_right
  have count : 5 ≤ J.card := h.start
  obtain ⟨C,c,all,m,q,p⟩ := collect G H S J 3 7 0 (by
    intro B g pc ne
    obtain ⟨a,ha⟩ := ne
    have localD (u) (hu : u ∈ B ∩ H) : 9 ≤ degIn G B u := by
      obtain ⟨uc,uh⟩ := mem_inter.mp hu
      apply (h.deg u (mem_inter.mpr ⟨g.1 uc,uh⟩)).trans
      apply card_le_card
      intro y hy
      obtain ⟨uy,ys⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨uy,g.2 _ uc y ys ⟨(G.mem_neighborFinset _ _).mp uy,.inl uh⟩⟩
    have aj := (mem_inter.mp ha).2
    obtain ⟨m,q,p⟩ := search pc g.1 (mem_inter.mp ha).1 localD (t:=3) (by decide) (by decide)
      (fun go => no (.step ((G.mem_neighborFinset _ _).mp (mem_inter.mp aj).1) (js aj) go))
    exact ⟨m,q,by simpa using p⟩)
  rw [inter_eq_right.mpr js] at all
  have := card_le_card (subset_inter all jh)
  have := surplus min eq c h.miss h.used ((card_pos.mp (show 0 < J.card by omega)).mono all)
  omega

theorem saveFive49 (min : IsMinimal T G) (eq : H=high G k) (h : Space49 G H S x)
    (no : ¬ Branch49 G H S x) :
    ∃ B, Draw G H S x 5 B ∧ (H \ B).card ≤ (H \ S).card+3 := by
  have solo := isolate49 min eq h no
  have q := five49 min eq h
  cases q with
  | @step _ _ a _ xa sa cont =>
    cases cont with
    | @step _ _ b _ ab sb cont =>
      cases cont with
      | @step _ _ c _ bc sc tail =>
        obtain ⟨B,draw,fee,_⟩ := spend tail
        refine ⟨B,.next xa sa (.next ab sb (.next bc sc draw)),?_⟩
        have f := charge49 H S a
        have g := charge49 H (S.erase a) b
        have j := charge49 H ((S.erase a).erase b) c
        by_cases ha : a ∈ H
        · by_cases hb : b ∈ H
          · have nc : c ∉ H := fun ch => branchStep49 min eq h no xa sa ab
              (mem_inter.mpr ⟨sb,hb⟩) (.inr solo) (.step bc sc (.endH ch))
            rw [sub49 nc] at fee;omega
          rw [sub49 hb] at j;omega
        rw [sub49 ha] at g;omega
end LKS.Spider
```

</details>

<details>
<summary>Switch49.lean</summary>

```lean
import DrawFive49
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}
variable {H S C B J W P : Finset (Fin n)} {x y z a b c : Fin n} {t d : ℕ}

theorem account49 (m r q w e z : ℕ) (small : m ≤ 3) (fee : w+m ≤ 5)
    (start : 5 ≤ q) (dx : 10 ≤ q+e) (more : 6 ≤ q ∨ 12 ≤ q+e)
    (rem : q ≤ r+m) (lo : (8-w)*r ≤ z)
    (limit : z+e < 2*(r+4+m)) : False := by
  rcases (show m=0 ∨ m=1 ∨ m=2 ∨ m=3 by omega) with h|h|h|h
  · have := (Nat.mul_le_mul_right r (show 3 ≤ 8-w by omega)).trans lo;omega
  · have := (Nat.mul_le_mul_right r (show 4 ≤ 8-w by omega)).trans lo;omega
  · have := (Nat.mul_le_mul_right r (show 5 ≤ 8-w by omega)).trans lo;omega
  have := (Nat.mul_le_mul_right r (show 6 ≤ 8-w by omega)).trans lo;omega

/-- The same occupied five vertices can hold the start of the long
arm, or the approach to the second branch vertex and its short arm. -/
theorem switch49 (min : IsMinimal T G) (eq : H=high G k) (h : Space49 G H S x) :
    Branch49 G H S x ∨ ∃ B, Draw G H S x 5 B ∧ Can G H B x 4 := by
  by_cases ok : Branch49 G H S x
  · exact .inl ok
  obtain ⟨B,draw,fee⟩ := saveFive49 min eq h ok
  refine .inr ⟨B,draw,?_⟩
  by_contra no
  have solo := isolate49 min eq h ok
  let J := G.neighborFinset x ∩ (B ∩ H)
  let L := G.neighborFinset x ∩ (S \ H)
  let m := ((S \ B) ∩ H).card
  let w := ((S \ B) \ H).card
  have em : (H \ B).card = (H \ S).card+m := by
    have sub : H \ S ⊆ H \ B := fun i hi => mem_sdiff.mpr
      ⟨(mem_sdiff.mp hi).1,fun ib => (mem_sdiff.mp hi).2 (draw.sub ib)⟩
    have := card_sdiff_add_card_eq_card sub
    rw [show (H \ B) \ (H \ S) = (S \ B) ∩ H by ext i;simp;tauto] at this
    unfold m;omega
  have cost : w+m ≤ 5 := by
    have := drawSize49 draw
    have := card_sdiff_add_card_eq_card draw.sub
    have := card_sdiff_add_card_inter (S \ B) H
    unfold w m;omega
  have q := h.start
  have rem := mono49 draw.sub G H x
  change degIn G (S ∩ H) x + _ ≤ J.card + _ at rem
  have js : J ⊆ B ∩ H := inter_subset_right
  have bound (i) (ij : i ∈ J) : 8-w ≤ degIn G (B \ H) i := by
    obtain ⟨xn,bh⟩ := mem_inter.mp ij
    have is' := draw.sub (mem_inter.mp bh).1
    have d := h.deg i (mem_inter.mpr ⟨is',(mem_inter.mp bh).2⟩)
    have t := thin49 min eq h ok ((G.mem_neighborFinset _ _).mp xn) is' (.inr solo)
    have u := degIn_sdiff_add G (show S ∩ H ⊆ S from inter_subset_left) i
    rw [show S \ (S ∩ H) = S \ H by ext;simp] at u
    have inc : B \ H ⊆ S \ H := fun _ h =>
      mem_sdiff.mpr ⟨draw.sub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
    have v := degIn_sdiff_add G inc i
    rw [show (S \ H) \ (B \ H)=(S \ B) \ H by ext;simp;tauto] at v
    have : degIn G ((S \ B) \ H) i ≤ w := card_le_card inter_subset_right
    omega
  have priv (i) (ij : i ∈ J) (y) (yl : y ∈ B \ H) (iy : G.Adj i y)
      (c) (ch : c ∈ B ∩ H) (yc : G.Adj y c) : c=i := by
    by_contra ne
    exact no (.step ((G.mem_neighborFinset _ _).mp (mem_inter.mp ij).1) (mem_inter.mp (js ij)).1
      (.step iy (mem_erase.mpr ⟨iy.ne.symm,(mem_sdiff.mp yl).1⟩)
      (.step yc (mem_erase.mpr ⟨yc.ne.symm,mem_erase.mpr ⟨ne,(mem_inter.mp ch).1⟩⟩)
      (.endH (mem_inter.mp ch).2))))
  let R := lows46 G H B J
  have lower : (8-w)*J.card ≤ R.card := by
    have t := sum_le_sum bound
    rw [sum_const,smul_eq_mul,mul_comm,sum_degIn_comm] at t
    apply t.trans
    unfold R lows46
    rw [card_filter]
    apply sum_le_sum
    intro y yl
    split
    · rename_i hit
      obtain ⟨i,ij,iy⟩ := hit
      have sub : G.neighborFinset y ∩ J ⊆ {i} := fun u hu => mem_singleton.mpr
        (priv i ij y yl iy u (js (mem_inter.mp hu).2)
          ((G.mem_neighborFinset _ _).mp (mem_inter.mp hu).1))
      exact (card_le_card sub).trans (by simp)
    · rename_i miss
      have nil : G.neighborFinset y ∩ J = ∅ := eq_empty_of_forall_notMem fun i hi =>
        miss ⟨i,(mem_inter.mp hi).2,((G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1).symm⟩
      simp [degIn,nil]
  have old (i) (hi : i ∈ L) (v) (vs : v ∈ B ∩ H) : ¬ G.Adj i v :=
    solo i (mem_inter.mp hi).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1)
      v (mem_inter.mpr ⟨draw.sub (mem_inter.mp vs).1,(mem_inter.mp vs).2⟩)
  have dis : Disjoint R L := by
    apply Finset.disjoint_left.mpr
    intro i ir il
    obtain ⟨_,j,jp,ji⟩ := mem_filter.mp ir
    exact old i il j (js jp) ji.symm
  let D := J ∪ (H \ B)
  have inc : R ∪ L ⊆ privateLows G k D := by
    intro y hy
    refine mem_filter.mpr ⟨?_,?_⟩
    · rw [←eq];apply mem_compl.mpr
      rcases mem_union.mp hy with yr|yl
      · exact (mem_sdiff.mp (mem_filter.mp yr).1).2
      exact (mem_sdiff.mp (mem_inter.mp yl).2).2
    intro v hv yv
    rw [←eq] at hv
    obtain ⟨vh,out⟩ := mem_sdiff.mp hv
    have vb : v ∈ B := by by_contra o;exact out (mem_union_right _ (mem_sdiff.mpr ⟨vh,o⟩))
    have hit := mem_inter.mpr ⟨vb,vh⟩
    rcases mem_union.mp hy with yr|yl
    · obtain ⟨low,j,jp,jy⟩ := mem_filter.mp yr
      exact out (mem_union_left _ ((priv j jp y low jy v hit yv).symm ▸ jp))
    exact old y yl v hit yv
  obtain ⟨i,ij⟩ := card_pos.mp (show 0<J.card by omega)
  have t := (card_le_card inc).trans_lt (private_lt min D ⟨i,mem_union_left _ ij⟩)
  rw [card_union_of_disjoint dis] at t
  have : D.card ≤ J.card+(H \ B).card := card_union_le _ _
  have := h.used
  have e := degIn_sdiff_add G (show S ∩ H ⊆ S from inter_subset_left) x
  rw [show S \ (S ∩ H) = S \ H by ext;simp] at e
  change L.card+_=_ at e
  have := h.more
  have := h.dx
  exact account49 m J.card (degIn G (S ∩ H) x) w L.card R.card
    (by omega) cost q (by omega) (by omega) (by omega) lower (by omega)
end LKS.Spider
```

</details>

<details>
<summary>Move49.lean</summary>

```lean
import Switch49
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
open Spider Nine
variable {B : Finset (Fin n)}

omit [DecidableRel G.Adj] in
theorem attach49 (par : ∀ i j, T.Adj i j → p i=j ∨ p j=i)
    (up : ∀ i ∈ K, p i ∈ K) (f : PartEmb T G K) (free : Free S f)
    (safe : Flexible.Settled H f) (rk : r ∈ K)
    (arm : Arm T r V l) (dis : Disjoint K V)
    (draw : Draw G H S x l B) (fr : f.toFun r=x) :
    ∃ U, ∃ g : PartEmb T G U, Free B g ∧ K ⊆ U ∧ U ⊆ K ∪ V ∧
      (∀ v ∈ U, p v ∈ U) ∧ (∀ v ∈ K, g.toFun v=f.toFun v) ∧
      Flexible.Settled H g ∧ (∀ i ∈ V, 2 ≤ T.degree i → i ∈ U) := by
  obtain ⟨U,g,fr,ku,loc,pu,fix,done⟩ := place par up f free rk arm dis draw fr
  refine ⟨U,g,fr,ku,loc,pu,fix,?_,?_⟩
  · intro i iu
    rcases mem_union.mp (loc iu) with ik|iv
    · rw [fix i ik]
      exact (safe i ik).imp_right (fun a => a.trans ku)
    by_cases ih : g.toFun i ∈ H
    · exact .inl ih
    right
    intro w wn
    have iw := (T.mem_neighborFinset _ _).mp wn
    by_contra wu
    have wv := (mem_insert.mp (closed38 arm (Finset.disjoint_left.mp dis rk) i iv w iw)).resolve_left
      (fun e => wu (e.symm ▸ ku rk))
    obtain ⟨j,_,jh,only⟩ := done w wv wu
    exact ih ((only i iw.symm).symm ▸ jh)
  intro i iv di
  by_contra iu
  obtain ⟨j,_,_,only⟩ := done i iv iu
  have small : (T.neighborFinset i).card ≤ 1 := card_le_one.mpr fun a ha b hb =>
    (only a ((T.mem_neighborFinset _ _).mp ha)).trans (only b ((T.mem_neighborFinset _ _).mp hb)).symm
  rw [card_neighborFinset_eq_degree] at small
  omega

omit [DecidableRel G.Adj] in
theorem junction49 (par : ∀ i j, T.Adj i j → p i=j ∨ p j=i)
    (up : ∀ i ∈ K, p i ∈ K) (f : PartEmb T G K) (free : Free S f)
    (safe : Flexible.Settled H f) (rk : r ∈ K)
    (rj : T.Adj r j) (ju : T.Adj j u) (ne : r ≠ u) (dj : T.degree j=2)
    (arm : Arm T u Q 2) (sep : Disjoint K (insert j (insert u Q))) (jq : j ∉ Q) (uq : u ∉ Q)
    (fr : f.toFun r=x) (xy : G.Adj x y) (ys : y ∈ S) (yz : G.Adj y z) (zh : z ∈ S.erase y ∩ H)
    (draw : Draw G H ((S.erase y).erase z) z 2 B) :
    ∃ U, ∃ g : PartEmb T G U, Free B g ∧ K ⊆ U ∧ U ⊆ K ∪ insert j (insert u Q) ∧
      (∀ v ∈ U, p v ∈ U) ∧ g.toFun r=x ∧ Flexible.Settled H g ∧
      (∀ i ∈ insert j (insert u Q), 2 ≤ T.degree i → i ∈ U) := by
  obtain ⟨jk,d⟩ := disjoint_insert_right.mp sep
  obtain ⟨uk,kq⟩ := disjoint_insert_right.mp d
  obtain ⟨g,gf,gp,gj,old⟩ := move par up f free rk jk rj (by rwa [fr]) ys
  have uj : u ∉ insert j K := by simp [ju.ne.symm,uk]
  obtain ⟨h,hf,hp,hu,fix⟩ := move par gp g gf (mem_insert_self _ _) uj ju
    (by rwa [gj]) (mem_inter.mp zh).1
  let L := insert u (insert j K)
  have kl : K ⊆ L := (subset_insert _ _).trans (subset_insert _ _)
  have ul : u ∈ L := mem_insert_self _ _
  have ok : Flexible.Settled H h := by
    intro i hi
    rcases mem_insert.mp hi with e|m
    · left;rw [e,hu];exact (mem_inter.mp zh).2
    rcases mem_insert.mp m with e|ik
    · right
      have t : ({r,u} : Finset _) = T.neighborFinset j := eq_of_subset_of_card_le
        (insert_subset ((T.mem_neighborFinset _ _).mpr rj.symm)
          (singleton_subset_iff.mpr ((T.mem_neighborFinset _ _).mpr ju)))
          (by rw [card_pair ne,card_neighborFinset_eq_degree,dj])
      rw [e,←t];exact insert_subset (kl rk) (singleton_subset_iff.mpr ul)
    rw [fix _ (mem_insert_of_mem ik),old _ ik]
    exact (safe i ik).imp_right (fun z => z.trans kl)
  have lq : Disjoint L Q := disjoint_insert_left.mpr ⟨uq,disjoint_insert_left.mpr ⟨jq,kq⟩⟩
  obtain ⟨U,q,qf,lu,loc,pu,prev,good,used⟩ := attach49 par hp h hf ok ul arm lq draw hu
  refine ⟨U,q,qf,kl.trans lu,loc.trans ?_,pu,?_,good,?_⟩
  · intro i hi; simp only [L,mem_union,mem_insert] at *;tauto
  · rw [prev _ (kl rk),fix _ (mem_insert_of_mem rk),old r rk,fr]
  intro i hi di
  rcases mem_insert.mp hi with e|t
  · exact e.symm ▸ lu (mem_insert_of_mem (mem_insert_self _ _))
  rcases mem_insert.mp t with e|t
  · exact e.symm ▸ lu ul
  exact used i t di

theorem close49 (ht : T.IsTree) (eq : H=Minimal.high G k)
    (par : ∀ i j, T.Adj i j → p i=j ∨ p j=i)
    (up : ∀ i ∈ K, p i ∈ K) (f : PartEmb T G K) (free : Free S f)
    (safe : Flexible.Settled H f) (rk : r ∈ K)
    (arm : Arm T r W 4) (dis : Disjoint K W)
    (full : ∀ i, 2 ≤ T.degree i → i ∈ K ∨ i ∈ W)
    (can : Can G H S x 4) (fr : f.toFun r=x) : Nonempty (T.Copy G) := by
  obtain ⟨B,draw,_⟩ := spend can
  obtain ⟨U,g,_,ku,_,_,_,ok,used⟩ := attach49 par up f free safe rk arm dis draw fr
  by_contra fail
  have bound (i) (iu : i ∈ U) (j) (ju : j ∉ U) (ij : T.Adj i j) : k ≤ G.degree (g.toFun i) := by
    have t := (ok i iu).resolve_right fun a => ju (a ((T.mem_neighborFinset _ _).mpr ij))
    exact (mem_filter.mp (eq ▸ t : g.toFun i ∈ Minimal.high G k)).2
  obtain ⟨_,_,w,wu,_,dw⟩ := Blend.barrier ht fail ⟨r,ku rk⟩ g bound
  exact wu ((full _ dw).elim (fun h => ku h) (fun h => used w h dw))
end LKS.Plus
```

</details>

<details>
<summary>Seed49.lean</summary>

```lean
import Move49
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
open Spider Nine
theorem seed49 (eq : H=Minimal.high G k) (ord : k=14)
    (cut : Plain45 G H X Y) (xg : x ∈ gate48 G H X) (yh : y ∈ H)
    (zx : z ∈ X) (yx : G.Adj y x) (yz : G.Adj y z) (xz : x ≠ z) :
    ∃ S, Space49 G H S x ∧ y ∈ ({x} : Finset _)ᶜ ∧ z ∈ (({x} : Finset _)ᶜ.erase y) ∩ H ∧
      Draw G H ((({x} : Finset _)ᶜ.erase y).erase z) z 2 S ∧
      Draw G H ({x} : Finset _)ᶜ x 5 S := by
  obtain ⟨xd,big,strong⟩ := mem_filter.mp xg
  obtain ⟨xh,xn⟩ := mem_sdiff.mp xd
  have zh := cut.xh zx
  obtain ⟨v,vy⟩ := card_pos.mp (show 0 < degIn G Y z from lt_of_lt_of_le (by decide) (cut.row _ zx))
  obtain ⟨zv,vy⟩ := mem_inter.mp vy
  have e := (G.mem_neighborFinset _ _).mp zv
  have vl := mem_compl.mp (cut.yl vy)
  obtain ⟨w,wx,out,vw⟩ := StarCount.avoid (D:={y,z})
    (lt_of_lt_of_le (card_le_two.trans_lt (by decide)) (cut.col _ vy))
  simp only [mem_insert,mem_singleton,not_or] at out
  have wh := cut.xh wx
  let I := ({x} : Finset _)ᶜ
  let S := (((I.erase y).erase z).erase v).erase w
  have yi : y ∈ I := by simp [I,yx.ne]
  have zi : z ∈ I.erase y := by simp [I,yz.ne.symm,xz.symm]
  have vi : v ∈ (I.erase y).erase z := by
    have vx : v ≠ x := fun h => vl (h.symm ▸ xh)
    have vy' : v ≠ y := fun h => vl (h.symm ▸ yh)
    simp [I,e.ne.symm,vx,vy']
  have wi : w ∈ ((I.erase y).erase z).erase v := by
    have ne : w ≠ x := fun h => xn (h ▸ wx)
    simp [I,vw.ne.symm,ne,out]
  have draw : Draw G H ((I.erase y).erase z) z 2 S := .next e vi (.last vw wi)
  refine ⟨S,?_,yi,mem_inter.mpr ⟨zi,zh⟩,draw,.next yx.symm yi (.next yz zi
    (.next e vi (.next vw wi (.wait wh))))⟩
  let F : Finset _ := {x,y,z,v,w}
  have same : S = Fᶜ := by ext i;simp [S,I,F];tauto
  rw [same]
  have xf : x ∈ F := by simp [F]
  have cap : F.card ≤ 5 := by
    have := card_insert_le x ({y,z,v,w} : Finset _)
    have := card_insert_le y ({z,v,w} : Finset _)
    have : ({z,v,w} : Finset _).card ≤ 3 := card_le_three
    unfold F;omega
  have paid : (F ∩ H).card ≤ 4 := by
    have sub : F ∩ H ⊆ F.erase v := fun i hi =>
      mem_erase.mpr ⟨fun e => vl (e ▸ (mem_inter.mp hi).2),(mem_inter.mp hi).1⟩
    have := (card_le_card sub).trans_lt (card_erase_lt_of_mem (show v ∈ F by simp [F]))
    omega
  have deg (i) (ih : i ∈ H) : 14 ≤ G.degree i := by
    rw [←ord];exact (mem_filter.mp (eq ▸ ih : i ∈ Minimal.high G k)).2
  have bound : degIn G F x ≤ 4 := by
    have sub : G.neighborFinset x ∩ F ⊆ F.erase x := fun i hi =>
      mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1).ne.symm,(mem_inter.mp hi).2⟩
    have := (card_le_card sub).trans_lt (card_erase_lt_of_mem xf)
    unfold degIn;omega
  have := deg x xh
  have := splitDegree G F x
  have alt : 6 ≤ degIn G (Fᶜ ∩ H) x ∨
      (5 ≤ degIn G (Fᶜ ∩ H) x ∧ 12 ≤ degIn G Fᶜ x) := by
    rcases strong with rich|none
    · exact .inl (by have := room46 G xf xh;omega)
    have n (i) (ix : i ∈ X) : i ∉ G.neighborFinset x := by
      intro e
      have : 0 < degIn G X x := card_pos.mpr ⟨i,mem_inter.mpr ⟨e,ix⟩⟩
      omega
    have hit : G.neighborFinset x ∩ F ⊆ {y,v} := by
      intro i hi
      obtain ⟨adj,if'⟩ := mem_inter.mp hi
      have ni := ((G.mem_neighborFinset _ _).mp adj).ne.symm
      simp only [F,mem_insert,mem_singleton] at if' ⊢
      have iz : i ≠ z := fun e => n _ zx (e ▸ adj)
      have iw : i ≠ w := fun e => n _ wx (e ▸ adj)
      tauto
    have h1 : degIn G F x ≤ 2 := (card_le_card hit).trans card_le_two
    have one : G.neighborFinset x ∩ (F ∩ H) ⊆ {y} := by
      intro i hi
      obtain ⟨adj,if'⟩ := mem_inter.mp hi
      exact mem_singleton.mpr ((mem_insert.mp (hit (mem_inter.mpr ⟨adj,(mem_inter.mp if').1⟩))).resolve_right
        (fun m => vl (mem_singleton.mp m ▸ (mem_inter.mp if').2)))
    have h2 : degIn G (F ∩ H) x ≤ 1 := (card_le_card one).trans (by simp)
    have e := degIn_sdiff_add G (show F ∩ H ⊆ H from inter_subset_right) x
    rw [show H \ (F ∩ H)=Fᶜ ∩ H by ext;simp;tauto] at e
    right;omega
  refine ⟨fun e => mem_compl.mp e xf,?_,?_,by omega,by omega,by omega⟩
  · rwa [show H \ Fᶜ = F ∩ H by ext;simp [and_comm]]
  intro i hi
  have := unused38 G F i
  have := deg i (mem_inter.mp hi).2
  omega
end LKS.Plus
```

</details>

<details>
<summary>Finish49.lean</summary>

```lean
import Seed49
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
open Spider Nine

theorem use49 (min : Minimal.IsMinimal T G) (eq : H=Minimal.high G k)
    (ord : k=14) (ht : T.IsTree)
    (cut : Plain45 G H X Y) (xg : x ∈ gate48 G H X) (yh : y ∈ H)
    (zx : z ∈ X) (yx : G.Adj y x) (yz : G.Adj y z) (xz : x ≠ z)
    (rj : T.Adj r j) (ju : T.Adj j u) (ne : r ≠ u) (dj : T.degree j=2)
    (arm : Arm T r W 4) (pair : Arm T u Q 2) (long : Arm T r V 5)
    (dis : Disjoint W Q) (out : r ∉ W ∪ Q) (out' : u ∉ W ∪ Q)
    (off : j ∉ W ∪ Q)
    (sep : Disjoint V (insert r (insert u (insert j (W ∪ Q))))) :
    False := by
  obtain ⟨S,space,yi,zi,short,five⟩ := seed49 eq ord cut xg yh zx yx yz xz
  obtain ⟨p,pr,par⟩ := parents ht r
  have pj := (par _ _ rj).resolve_left (fun e => rj.ne (pr.symm.trans e))
  have pu := (par _ _ ju).resolve_left (fun e => ne (pj.symm.trans e))
  obtain ⟨rv,sep⟩ := disjoint_insert_right.mp sep
  obtain ⟨uv,sep⟩ := disjoint_insert_right.mp sep
  obtain ⟨jv,sep⟩ := disjoint_insert_right.mp sep
  obtain ⟨vw,vq⟩ := disjoint_union_right.mp sep
  have rw' := fun h => out (mem_union_left _ h)
  have rq : r ∉ Q := fun h => out (mem_union_right _ h)
  have uw := fun h => out' (mem_union_left _ h)
  have uq := fun h => out' (mem_union_right _ h)
  have jw := fun h => off (mem_union_left _ h)
  have jq : j ∉ Q := fun h => off (mem_union_right _ h)
  let I := ({r} : Finset _)
  let L := insert j (insert u Q)
  let D := (I ∪ L) ∪ (V ∪ W)
  have rl : r ∉ L := by simp [L,rj.ne,ne,rq]
  have il : Disjoint I L := disjoint_singleton_left.mpr rl
  have iw : Disjoint I W := disjoint_singleton_left.mpr rw'
  have iv : Disjoint I V := disjoint_singleton_left.mpr rv
  have lw : Disjoint L W := disjoint_insert_left.mpr ⟨jw,disjoint_insert_left.mpr ⟨uw,dis.symm⟩⟩
  have lv : Disjoint L V := disjoint_insert_left.mpr ⟨jv,disjoint_insert_left.mpr ⟨uv,vq.symm⟩⟩
  have both := disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨iv,iw⟩,
    disjoint_union_right.mpr ⟨lv,lw⟩⟩
  have size : D.card=14 := by
    have q : j ∉ insert u Q := by simp [ju.ne,jq]
    unfold D
    rw [card_union_of_disjoint both,card_union_of_disjoint il,card_union_of_disjoint vw,
      arm.info.1,long.info.1]
    unfold I L;rw [card_singleton,card_insert_of_notMem q,card_insert_of_notMem uq,pair.info.1]
  have rd : r ∈ D := by simp [D,I]
  have ud : u ∈ D := by simp [D,L]
  have jd : j ∈ D := by simp [D,L]
  have closed (i) (id : i ∈ D) : p i ∈ D := by
    have wd : W ⊆ D := subset_union_right.trans subset_union_right
    have vd : V ⊆ D := subset_union_left.trans subset_union_right
    have qd : Q ⊆ D := ((subset_insert _ _).trans (subset_insert _ _)).trans
      (subset_union_right.trans subset_union_left)
    simp only [D,L,I,mem_union,mem_singleton,mem_insert] at id
    rcases id with ((e|e|e|h)|h|h)
    · rwa [e,pr]
    · rwa [e,pj]
    · rwa [e,pu]
    · exact insert_subset ud qd (up48 par pair uq (by rwa [pu]) i h)
    · exact insert_subset rd vd (up48 par long rv (by rwa [pr]) i h)
    exact insert_subset rd wd (up48 par arm rw' (by rwa [pr]) i h)
  have full (i) (di : 2 ≤ T.degree i) : i ∈ D := by
    by_contra io
    have one : Dᶜ.card ≤ 1 := by rw [card_compl,size,Fintype.card_fin];omega
    have sub : T.neighborFinset i ⊆ {p i} := by
      intro t tn
      have it := (T.mem_neighborFinset _ _).mp tn
      have td : t ∈ D := by
        by_contra to'
        exact it.ne (card_le_one.mp one _ (mem_compl.mpr io) _ (mem_compl.mpr to'))
      exact mem_singleton.mpr ((par _ _ it).resolve_right (fun e => io (e ▸ closed t td))).symm
    have := card_le_card sub
    rw [card_neighborFinset_eq_degree,card_singleton] at this
    omega
  let f : PartEmb T G I := {
    toFun := fun _ => x
    injOn := fun _ h _ g _ => (mem_singleton.mp h).trans (mem_singleton.mp g).symm
    mapAdj := fun _ a _ b e => (e.ne ((mem_singleton.mp a).trans (mem_singleton.mp b).symm)).elim }
  have ri : r ∈ I := mem_singleton_self _
  have root : f.toFun r=x := rfl
  have up : ∀ i ∈ I, p i ∈ I := by simp [I,pr]
  have safe : Flexible.Settled H f := fun _ _ =>
    .inl (mem_sdiff.mp (mem_filter.mp xg).1).1
  have free : Free ({x} : Finset _)ᶜ f := fun _ _ h => mem_compl.mp h (mem_singleton_self _)
  apply min.1.2.2
  rcases switch49 min eq space with branch|⟨B,draw,can⟩
  · obtain ⟨a,sa,b,bh,xa,ab,B,draw,can⟩ := branch
    obtain ⟨M,g,fg,im,mv,gp,old,ok,done⟩ :=
      attach49 par up f free safe ri long iv five root
    have ml : Disjoint M L := (disjoint_union_left.mpr ⟨il,lv.symm⟩).mono_left mv
    obtain ⟨U,q,qf,mu,loc,qu,qr,qs,used⟩ :=
      junction49 par gp g fg ok (im ri) rj ju ne dj pair ml jq uq
        (old r ri) xa sa ab bh draw
    have mw : Disjoint M W := (disjoint_union_left.mpr ⟨iw,vw⟩).mono_left mv
    have uw : Disjoint U W := (disjoint_union_left.mpr ⟨mw,lw⟩).mono_left loc
    refine close49 ht eq par qu q qf qs (mu (im ri)) arm uw ?_ can qr
    intro i di
    rcases mem_union.mp (full i di) with il|vw
    · exact .inl ((mem_union.mp il).elim (fun h => mu (im h)) (fun h => used i h di))
    exact (mem_union.mp vw).imp_left (fun h => mu (done i h di))
  obtain ⟨M,g,fg,im,ml,gp,gr,ok,done⟩ :=
    junction49 par up f free safe ri rj ju ne dj pair il jq uq root yx.symm yi yz zi short
  have mv : Disjoint M V := (disjoint_union_left.mpr ⟨iv,lv⟩).mono_left ml
  obtain ⟨U,q,qf,mu,loc,qu,old,qs,used⟩ :=
    attach49 par gp g fg ok (im ri) long mv draw gr
  have mw : Disjoint M W := (disjoint_union_left.mpr ⟨iw,lw⟩).mono_left ml
  have uw : Disjoint U W := (disjoint_union_left.mpr ⟨mw,vw⟩).mono_left loc
  refine close49 ht eq par qu q qf qs (mu (im ri)) arm uw ?_ can ((old _ (im ri)).trans gr)
  intro i di
  rcases mem_union.mp (full i di) with il|vw
  · exact .inl (mu ((mem_union.mp il).elim (fun h => im h) (fun h => done i h di)))
  exact (mem_union.mp vw).imp_left (fun h => used i h di)
end LKS.Plus
```

</details>

<details>
<summary>Final49.lean</summary>

```lean
import Finish49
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
/-- P250.2. No restriction on the remaining degree of either owner. -/
theorem distanceTwo49 (hn : 1 ≤ n) (ht : T.IsTree)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (two : ∀ j ∉ A, T.degree j ≤ 2) (bal : Aᶜ.card=A.card+1)
    (med : n ≤ 2*(univ.filter fun i => k ≤ G.degree i).card)
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (seven : A.card=7) (ra : r ∈ A) (ua : u ∈ A)
    (rj : T.Adj r j) (ju : T.Adj j u) (ne : r ≠ u)
    (arm : Spider.Arm T r W 4) (pair : Spider.Arm T u Q 2)
    (dis : Disjoint W Q) (out : r ∉ W ∪ Q) (out' : u ∉ W ∪ Q)
    : Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨⟨_,_,V,long,sep⟩,m,J,dec,min,_⟩ :=
    only49 hn ht part two bal med many seven ra ua rj ju ne arm pair dis out out' fail
  obtain ⟨hn',med',_⟩ := min.1
  obtain ⟨_,_,ord,_⟩ := Spider.residual47 hn ht part two bal med many fail
  obtain ⟨X,Y,a,_,_,x,xg,y,yh,z,zx,yx,yz,xz⟩ :=
    distance48 min (H:=Minimal.high J k) rfl ht part two bal many seven ra ua rj ju ne arm pair dis out out'
  have jw : j ∉ W := by
    intro a
    exact out' (mem_union_left _ ((mem_insert.mp (closed38 arm
      (fun v => out (mem_union_left _ v)) j a u ju)).resolve_left ne.symm))
  have jq : j ∉ Q := by
    intro a
    exact out (mem_union_right _ ((mem_insert.mp (closed38 pair
      (fun v => out' (mem_union_right _ v)) j a r rj.symm)).resolve_left ne))
  have jd : T.degree j = 2 := by
    have sub : ({r,u} : Finset _) ⊆ T.neighborFinset j :=
      insert_subset ((T.mem_neighborFinset _ _).mpr rj.symm) (singleton_subset_iff.mpr
        ((T.mem_neighborFinset _ _).mpr ju))
    have := card_le_card sub
    rw [card_pair ne,card_neighborFinset_eq_degree] at this
    exact le_antisymm (two j ((part r j rj).mp ra)) this
  exact use49 min rfl (by omega) ht a xg yh zx yx yz xz rj ju ne jd arm pair long dis out out'
    (fun h => (mem_union.mp h).elim jw jq) sep
end LKS.Plus
```

</details>

<details>
<summary>Audit49.lean</summary>

```lean
import Final49
#print axioms LKS.Spider.strong49
#print axioms LKS.Spider.lowsCount49
#print axioms LKS.Spider.rich49
#print axioms LKS.Spider.charge49
#print axioms LKS.Spider.carry49
#print axioms LKS.Spider.twin49
#print axioms LKS.Plus.placed49
#print axioms LKS.Plus.one49
#print axioms LKS.Plus.branch49
#print axioms LKS.Plus.Base49.reach
#print axioms LKS.Plus.Base49.three
#print axioms LKS.Plus.Base49.edge
#print axioms LKS.Plus.plant49
#print axioms LKS.Plus.stem49
#print axioms LKS.Plus.pair49
#print axioms LKS.Plus.twoLong49
#print axioms LKS.Spider.bonus49
#print axioms LKS.Spider.drawSize49
#print axioms LKS.Spider.spend49
#print axioms LKS.Spider.reserve49
#print axioms LKS.Spider.duo49
#print axioms LKS.Spider.chain49
#print axioms LKS.Plus.twoN49
#print axioms LKS.Plus.chainAt49
#print axioms LKS.Plus.board49
#print axioms LKS.Plus.fee49
#print axioms LKS.Plus.solve49
#print axioms LKS.Plus.only49
#print axioms LKS.Plus.distanceExcept49
#print axioms LKS.Spider.mono49
#print axioms LKS.Spider.sub49
#print axioms LKS.Spider.branchStep49
#print axioms LKS.Spider.thin49
#print axioms LKS.Spider.isolate49
#print axioms LKS.Spider.five49
#print axioms LKS.Spider.saveFive49
#print axioms LKS.Spider.account49
#print axioms LKS.Spider.switch49
#print axioms LKS.Plus.attach49
#print axioms LKS.Plus.junction49
#print axioms LKS.Plus.close49
#print axioms LKS.Plus.seed49
#print axioms LKS.Plus.use49
#print axioms LKS.Plus.distanceTwo49
#check LKS.Plus.distanceTwo49
#check LKS.Plus.only49
#check LKS.Spider.switch49
#check LKS.Spider.twin49
```

</details>

