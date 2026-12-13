import Sumner_R24325
import SinkPairs
import HostCount

/-!
# Sumner R24326. Excluding two large branches at any source centroid.

The main lemmas are excludeConcentrated, sourceResidual and spread_suffices.
Here n = N+1, v leads to the larger branch of size M, u to the second of size K,
and s counts every vertex in all remaining branches. No four-ninths hypothesis.
The concluding reduction still requires a proof in the range K ≤ 2s.

Based on the centroid-descent manuscript of @neeldhara, especially §§7–9.
Its modules SinkPairs, Cut, Neighbour, HostCount and Endgame are from
neeldhara/open-math-agents d6e5c793951b654737fdea22a83bf0af7453a832.
SumnerSinkBoth adapts SinkPairs. The local Endgame omits an unused Ring import.
The accompanying standalone test uses the same interface as R24325.

Two simplifications matter here. First, softQuota pays max(Q,s) for the
complement. The extra s is then ruled out at the mixed root using mixedCap.
This avoids a four-ninths assumption in the pair exclusion. Second, abundant
counts positive leaves of the entire complementary branch. After at most s
losses at least M-s+1 such leaves remain on the second branch. Plant the
whole pruned branch on good sites, then saveLeaves restores the leaves.
-/

/-! ## Tree partitions and two-group placement -/

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

noncomputable def ins (D : W → W → Prop) (o u : W) := (kids (flip D) u).erase o
noncomputable def rest (D : W → W → Prop) (o v u : W) := ((kids D o).erase v).erase u

variable (h : Bad T B D R H N)
include h

theorem branch_split (a : D o u) :
    B o u = insert u (side D B u ∪ group B u (ins D o u)) := by
  have dis := apart h u
  have sp := splitBranch h.rev (o:=u) (u:=o) a
  rw [sp.1] at dis
  have all := whole h u
  rw [sp.1] at all
  rw [opposite h.tree h.cut (h.ori.edge a).symm]
  ext z
  have t : z ∈ insert u (side D B u ∪ (B u o ∪ group B u (ins D o u))) := by
    unfold ins; rw [all];exact mem_univ _
  rw [mem_sdiff,and_iff_right (mem_univ _),mem_insert,mem_union]
  constructor
  · intro no
    simp only [mem_insert,mem_union] at t
    tauto
  · intro i j
    rcases i with rfl|i|i
    · exact (h.cut (h.ori.edge a).symm).outside j
    · exact disjoint_left.mp dis i (mem_union_left _ j)
    exact disjoint_left.mp sp.2 j i

theorem source_split (src : ∀ z, ¬D z o) (a : D o v) :
    B v o = insert o (group B o ((kids D o).erase v)) := by
  have sp := splitBranch h a
  have zero : side (flip D) B o = ∅ := by
    have z : kids (flip D) o = ∅ := eq_empty_iff_forall_notMem.mpr
      fun y hy => src y ((kid (D:=flip D)).mp hy)
    rw [side,z,group_zero]
  have all := whole h o
  rw [zero,union_empty,sp.1] at all
  rw [opposite h.tree h.cut (h.ori.edge a)]
  ext z
  have t := mem_univ z (α:=W)
  rw [←all,mem_insert,mem_union] at t
  rw [mem_sdiff,and_iff_right (mem_univ _),mem_insert]
  constructor
  · tauto
  · rintro (rfl|i) j
    · exact (h.cut (h.ori.edge a)).outside j
    exact disjoint_left.mp sp.2 j i

omit h [Fintype W] in
theorem monoG {a b : Finset W} (le : a ⊆ b) : group B o a ⊆ group B o b := by
  intro z hz
  obtain ⟨x,i,j⟩ := mem_group.mp hz
  exact mem_group.mpr ⟨x,le i,j⟩

theorem subOut (a : D o u) : side D B u ⊆ B o u :=
  (branch_split h a).symm ▸ (show side D B u ⊆ insert u (side D B u ∪ group B u (ins D o u))
    from subset_union_left.trans (subset_insert _ _))

theorem split_rest (a : D o u) (ne : u ≠ v) :
    group B o ((kids D o).erase v) = B o u ∪ group B o (rest D o v u) ∧
    Disjoint (B o u) (group B o (rest D o v u)) := by
  have m := mem_erase.mpr ⟨ne,kid.mpr a⟩
  constructor
  · rw [rest,←group_insert,insert_erase m]
  exact (splitBranch h a).2.mono_right (monoG (erase_subset_erase u (erase_subset _ _)))

theorem dims (a : D o u) :
    (B o u).card = (side D B u).card+(group B u (ins D o u)).card+1 := by
  have l := sizes h u
  have t := sizeBranch h.rev (o:=u) (u:=o) a
  have b := opposite_card h.tree h.cut (h.ori.edge a)
  rw [h.order] at b
  unfold ins;omega

theorem one_drop (src : ∀ z, ¬D z o) (a : D o v) (b : D o u) (ne : u ≠ v) :
    N = (B o v).card+(B o u).card+(group B o (rest D o v u)).card := by
  have g := opposite_card h.tree h.cut (h.ori.edge a)
  rw [h.order,source_split h src a,card_insert_of_notMem (fun z => out h o
    (monoG (erase_subset _ _) z)),(split_rest h b ne).1,card_union_of_disjoint (split_rest h b ne).2] at g
  omega
theorem put [DecidableRel R] (sub : E ⊆ kids D o) (direct : CopyOn D R C f)
    (sep : Disjoint C (group B o E)) {g : W → V} (other : CopyOn D R (group B o E) g)
    (free : Disjoint (C.image f) ((group B o E).image g))
    (ok : E.image g ⊆ wins R U (f o)) :
    ∃ l, CopyOn D R (C ∪ group B o E) l ∧ (∀ z ∈ C, l z=f z) ∧
      ∀ z ∈ group B o E, l z=g z := by
  apply direct.glue other sep free
  intro z hz x hx
  have c := fun (d : T.Adj x z) => group_cross h.cut (fun y m => adj h y (sub m))
    hx (disjoint_left.mp sep hz) d
  constructor
  · intro d
    obtain ⟨m,rfl⟩ := c (h.ori.edge d).symm
    exact (mem_filter.mp (ok (mem_image_of_mem g m))).2
  · intro d
    obtain ⟨m,rfl⟩ := c (h.ori.edge d)
    exact h.ori.no (kid.mp (sub m)) d |>.elim

theorem plantGroup [DecidableRel R] (inc : E ⊆ kids D o)
    (_co : o ∈ C) (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (dis : Disjoint C (group B o E)) (tour : Tournament R U)
    (qi : Quota (N+1) D R (group B o E) E p)
    (big : N+1+C.card+(group B o E).card ≤ U.card+2)
    (marks : (group B o E).card+p ≤ (wins R U (f o) \ C.image f).card) :
    ∃ l, CopyOn D R (C ∪ group B o E) l ∧ (C ∪ group B o E).image l ⊆ U ∧ ∀ z ∈ C, l z=f z := by
  have le := le_card_sdiff (C.image f) U
  rw [cf.size] at le
  obtain ⟨g,cg,gu,gr⟩ := qi (U \ C.image f) _ (tour.restrict sdiff_subset)
    (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)) (by omega) marks
  obtain ⟨l,cl,lf,lg⟩ := put h inc cf dis cg
    (Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp (gu j)).2 i) (gr.trans sdiff_subset)
  refine ⟨l,cl,?_,lf⟩
  rw [image_union,image_congr lf,image_congr lg]
  exact union_subset fu (gu.trans sdiff_subset)

theorem sourceQ [DecidableRel R] (src : ∀ z, ¬D z o) (a : D o v) (tour : Tournament R U)
    (big : N+1+(B v o).card ≤ U.card+2)
    (qi : Quota (N+1) D R (group B o ((kids D o).erase v)) ((kids D o).erase v) q)
    {x : V} (xu : x ∈ U) (xa : x ∈ A)
    (many : (B v o).card+q ≤ (wins R U x).card+1) : Roots D R (B v o) {o} U A := by
  have one : CopyOn D R {o} (fun _ => x) := by
    constructor
    · simp
    · intro i j r t d
      simp only [mem_singleton] at r t
      subst i;subst j;exact (h.ori.irr o d).elim
  have away : o ∉ group B o ((kids D o).erase v) := fun z => out h o (monoG (erase_subset _ _) z)
  rw [source_split h src a,card_insert_of_notMem away] at big many
  obtain ⟨l,cl,lu,eq⟩ := plantGroup h (erase_subset v _) (mem_singleton_self o) one
    (by simpa using xu) (by simpa using away) tour qi (by rw [card_singleton];omega) (by
      rw [image_singleton,sdiff_singleton_eq_erase,erase_eq_of_notMem
        (show x ∉ wins R U x from fun z => tour.irrefl xu (mem_filter.mp z).2)]
      omega)
  rw [singleton_union,←source_split h src a] at cl lu
  refine ⟨l,cl,lu,?_⟩
  rw [image_singleton,eq o (mem_singleton_self _)]
  exact singleton_subset_iff.mpr xa
end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

theorem addFree (inc : E ⊆ kids D o) (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (dis : Disjoint C (group B o E)) (tour : Tournament R U)
    {L : Finset V} (lu : L ⊆ wins R U (f o)) (ld : Disjoint L (C.image f))
    (lt : (group B o E).card < N+1) (wide : 2*(group B o E).card ≤ L.card)
    (marks : A ⊆ L) (lo : p ≤ (group B o E).card) (en : (group B o E).card+p ≤ A.card) :
    ∃ g, CopyOn D R (C ∪ group B o E) g ∧ (C ∪ group B o E).image g ⊆ U ∧
      (∀ z ∈ C, g z=f z) ∧ (group B o E).image g ⊆ L ∧
      p ≤ ((group B o E).image g ∩ A).card := by
  have l := lu.trans (filter_subset _ _)
  obtain ⟨b,cb,bl,cnt⟩ := h.ih.force lt (tour.restrict l) wide marks lo en
  obtain ⟨g,cg,gf,gb⟩ := put h inc cf dis cb (ld.symm.mono_right bl)
    ((image_mono _ (group_roots h.cut (fun x m => adj h x (inc m)))).trans (bl.trans lu))
  refine ⟨g,cg,?_,gf,?_,?_⟩
  · rw [image_union,image_congr gf,image_congr gb];exact union_subset fu (bl.trans l)
  · rw [image_congr gb];exact bl
  rw [image_congr gb];exact cnt

theorem plug (_a : D o u) (tour : Tournament R U)
    (co : o ∈ C) (cu : u ∈ C) (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (di : Disjoint C (group B u (ins D o u)))
    (qi : Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e)
    (space : N+1+C.card+(group B u (ins D o u)).card ≤ U.card+2)
    (pred : (group B u (ins D o u)).card+e ≤ (free (flip R) U (f u) (C.image f)).card)
    (mark : f o ∈ A) :
    ∃ g, CopyOn D R (C ∪ group B u (ins D o u)) g ∧
      (C ∪ group B u (ins D o u)).image g ⊆ U ∧ g o ∈ A ∧ ∀ z ∈ C, g z=f z := by
  obtain ⟨g,cg,gu,gf⟩ := plantGroup h.rev (erase_subset o _) cu cf.reverse fu di
    tour.reverse qi.reverse space pred
  exact ⟨g,cg.reverse,gu,(gf o co).symm ▸ mark,gf⟩

theorem fork (a : D o u) (tour : Tournament R U)
    (co : o ∈ C) (cu : u ∈ C) (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (only : ∀ z ∈ C, z ∈ B o u → z=u)
    (qi : Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e)
    (space : N+C.card+(B o u).card ≤ U.card+2)
    (pred : (group B u (ins D o u)).card+e ≤ (free (flip R) U (f u) (C.image f)).card)
    (succ : 2*(side D B u).card ≤ (free R U (f u) (C.image f)).card)
    (mark : f o ∈ A) :
    ∃ g, CopyOn D R (B o u ∪ C) g ∧ (B o u ∪ C).image g ⊆ U ∧
      g o ∈ A ∧ ∀ z ∈ C, g z=f z := by
  let L := free R U (f u) (C.image f)
  have sub : L ⊆ wins R U (f u) := sdiff_subset
  have ds : Disjoint L (C.image f) := Finset.disjoint_left.mpr fun _ t => (mem_sdiff.mp t).2
  let I := group B u (ins D o u)
  let F := side D B u
  have di : Disjoint C I := by
    apply Finset.disjoint_left.mpr
    intro z hz m
    have e' := only z hz (by rw [branch_split h a];exact mem_insert_of_mem (mem_union_right _ m))
    have t : I ⊆ side (flip D) B u := monoG (erase_subset _ _)
    exact out h.rev u (e' ▸ t m)
  have df : Disjoint C F := Finset.disjoint_left.mpr fun z hz m =>
    out h u (show u ∈ F by rw [←only z hz (subOut h a m)];exact m)
  have fi : Disjoint F I := (apart h u).mono_right (monoG (erase_subset _ _))
  have sz := sizes h u
  have lt : F.card < N+1 := by unfold F;omega
  obtain ⟨l,cl,lu,lf,ll,_⟩ := addFree h (E:=kids D u) (Subset.refl _) cf fu df tour
    sub ds lt succ (Subset.refl L) (Nat.zero_le _) (by
      change F.card+0 ≤ L.card; change 2*F.card ≤ L.card at succ;omega)
  have li : free (flip R) U (f u) (C.image f) ⊆ free (flip R) U (l u) ((C ∪ F).image l) := by
    rw [lf u cu,image_union,image_congr lf]
    intro z hz
    obtain ⟨zv,ne⟩ := mem_sdiff.mp hz
    refine mem_sdiff.mpr ⟨zv,fun t => ?_⟩
    have j := sub (ll ((mem_union.mp t).resolve_left ne))
    have zu := (mem_filter.mp j).1
    have neq : f u ≠ z := by rintro rfl;exact tour.irrefl zu (mem_filter.mp j).2
    exact (tour.arc (fu (mem_image_of_mem _ cu)) zu neq).mp (mem_filter.mp j).2 (mem_filter.mp zv).2
  have size := dims h a
  obtain ⟨g,cg,gu,ga,gl⟩ := plug h a tour (mem_union_left F co) (mem_union_left F cu) cl lu
    (Finset.disjoint_union_left.mpr ⟨di,fi⟩) qi (by
      rw [card_union_of_disjoint df];unfold F;omega) (pred.trans (card_le_card li)) (by rw [lf o co];exact mark)
  have eq : C ∪ F ∪ I = B o u ∪ C := by
    rw [branch_split h a]
    ext z
    simp only [F,I,mem_union,mem_insert]
    by_cases k : z=u
    · subst z; simp [cu]
    tauto
  change CopyOn D R (C ∪ F ∪ I) g at cg
  change (C ∪ F ∪ I).image g ⊆ U at gu
  rw [eq] at cg gu
  exact ⟨g,cg,gu,ga,fun z hz => (gl z (mem_union_left _ hz)).trans (lf z hz)⟩
end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R]
omit [DecidableEq W] [Fintype W] in
theorem spare {L : Finset V} {y : V} (t : Tournament R U) (yu : y ∈ U) (yl : y ∈ L) :
    (wins (flip R) U y).card + (L ∩ wins R U y).card + 1 ≤
      (free (flip R) U y L).card + L.card := by
  let M := wins (flip R) U y
  have sub : insert y (L ∩ wins R U y) ⊆ L \ M := by
    intro z hz
    rcases mem_insert.mp hz with rfl|m
    · exact mem_sdiff.mpr ⟨yl,fun a => t.irrefl yu (mem_filter.mp a).2⟩
    obtain ⟨zl,w⟩ := mem_inter.mp m
    obtain ⟨zu,d⟩ := mem_filter.mp w
    have ne : y ≠ z := by rintro rfl;exact t.irrefl yu d
    exact mem_sdiff.mpr ⟨zl,fun a => (t.arc yu zu ne).mp d (mem_filter.mp a).2⟩
  have le := card_le_card sub
  rw [card_insert_of_notMem (show y ∉ L ∩ wins R U y from fun h => t.irrefl yu (mem_filter.mp (mem_inter.mp h).2).2)] at le
  have l := card_sdiff_add_card_inter L M
  have r := card_sdiff_add_card_inter M L
  rw [inter_comm] at l
  change M.card+_+_ ≤ (M \ L).card+_
  omega

variable (h : Bad T B D R H N)
include h
set_option maxHeartbeats 1200000 in
theorem fan (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (t : Tournament R U) (big : N+1+(B v o).card ≤ U.card+2)
    (qi : Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e)
    (rs : E = group B o (rest D o v u)) (fi : F = side D B u)
    {x : V} (xa : x ∈ A) (xu : x ∈ U)
    (gsub : C ⊆ F) (cg : CopyOn D R (insert u C) f)
    (gx : (insert u C).image f ⊆ wins R U x)
    (deg : 2*E.card+C.card+1 ≤ (wins R U x).card)
    {δ : ℕ} (ds : δ ≤ E.card)
    (share : δ=0 ∨ E.card+δ+C.card ≤ (wins R U x ∩ wins R U (f u)).card)
    (en : ((C=F) ∧ (group B u (ins D o u)).card+e+E.card+C.card+1 ≤
         (wins (flip R) U (f u)).card) ∨
      (2*F.card+E.card ≤ (wins R U (f u)).card ∧
       (group B u (ins D o u)).card+e+E.card+1 ≤ (wins (flip R) U (f u)).card+δ)) :
    Roots D R (B v o) {o} U A := by
  have c := h.cut (h.ori.edge a)
  have se : rest D o v u ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have eo : o ∉ E := by rw [rs];exact fun m => out h o (monoG se m)
  have ex : Disjoint (B o u) E := by rw [rs];exact (split_rest h a ne).2
  have fs : F ⊆ B o u := by rw [fi];exact subOut h a
  have sc := insert_subset c.inside (gsub.trans fs)
  have nc : u ∉ C := fun m => out h u (fi ▸ gsub m)
  have eq : B v o = insert o (B o u ∪ E) := by rw [source_split h src av,(split_rest h a ne).1,rs]
  have sz := congrArg card eq
  rw [card_insert_of_notMem (fun m => (mem_union.mp m).elim c.outside eo),card_union_of_disjoint ex] at sz
  have sm := one_drop h src av a ne
  rw [←rs] at sm
  let Y := insert u C
  let L := wins R U x \ Y.image f
  have xx : x ∉ wins R U x := fun m => t.irrefl xu (mem_filter.mp m).2
  have one : CopyOn D R {o} (fun _ => x) := by
    constructor
    · simp
    · intro i j r l d
      simp only [mem_singleton] at r l
      subst i;subst j;exact (h.ori.irr o d).elim
  obtain ⟨b,cb,bx,bg⟩ := one.glue cg
    (by rw [disjoint_singleton_left];exact fun m => c.outside (sc m))
    (by rw [image_singleton,disjoint_singleton_left];exact fun m => xx (gx m)) (by
      intro i hi j hj
      rw [mem_singleton] at hi
      subst i
      exact ⟨fun _ => (mem_filter.mp (gx (mem_image_of_mem _ hj))).2,fun d => (src j d).elim⟩)
  have ox := bx o (mem_singleton_self _)
  have y := mem_insert_self u C
  have yu := (mem_filter.mp (gx (mem_image_of_mem _ y))).1
  have co : o ∈ {o} ∪ Y := mem_union_left _ (mem_singleton_self _)
  have cu : u ∈ {o} ∪ Y := mem_union_right _ y
  have im : ({o} ∪ Y).image b = insert x (Y.image f) := by
    unfold Y;rw [image_union,image_congr bx,image_congr bg,image_singleton,singleton_union]
  have bu : ({o} ∪ Y).image b ⊆ U := by rw [im];exact insert_subset xu (gx.trans (filter_subset _ _))
  have dl : Disjoint L (({o} ∪ Y).image b) := by
    rw [im]
    exact Finset.disjoint_left.mpr fun z hz i => (mem_insert.mp i).elim
      (fun e => xx (e ▸ (mem_sdiff.mp hz).1)) (mem_sdiff.mp hz).2
  have lc := le_card_sdiff (Y.image f) (wins R U x)
  have fy : (Y.image f).card = C.card+1 := cg.size.trans (card_insert_of_notMem nc)
  rw [fy] at lc
  let G := if δ=0 then L else L ∩ wins R U (f u)
  have gl : G ⊆ L := by unfold G;split;exact Subset.rfl;exact inter_subset_left
  have count : E.card+δ ≤ G.card := by
    unfold G
    split
    · next z => unfold L;omega
    · next z =>
        have r := share.resolve_left z
        have l := le_card_sdiff (C.image f) (wins R U x ∩ wins R U (f u))
        rw [(cg.restrict (subset_insert _ _)).size] at l
        have sub : (wins R U x ∩ wins R U (f u)) \ C.image f ⊆ L ∩ wins R U (f u) := by
          intro z hz
          obtain ⟨m,no⟩ := mem_sdiff.mp hz
          obtain ⟨i,j⟩ := mem_inter.mp m
          refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨i,?_⟩,j⟩
          unfold Y;rw [image_insert]
          intro r
          rcases mem_insert.mp r with rfl|q
          · exact t.irrefl yu (mem_filter.mp j).2
          exact no q
        exact le_trans (by omega) (l.trans (card_le_card sub))
  have sep : Disjoint ({o} ∪ Y) E := Finset.disjoint_union_left.mpr
    ⟨disjoint_singleton_left.mpr eo,ex.mono_left sc⟩
  have sub : L ⊆ wins R U (b o) := by rw [ox];exact sdiff_subset
  rw [rs] at count sep ds
  have lt : (group B o (rest D o v u)).card < N+1 := by rw [←rs];omega
  obtain ⟨g,cg',gu,gb,_,hit⟩ := addFree h se cb bu sep t sub dl lt
    (by rw [←rs];unfold L;omega) gl ds count
  rw [←rs] at cg' gu hit
  have go : g o=x := (gb o co).trans ox
  have gy : g u=f u := (gb u cu).trans (bg u y)
  let R0 := {o} ∪ Y ∪ E
  have ro : o ∈ R0 := mem_union_left _ co
  have ru : u ∈ R0 := mem_union_left _ cu
  have size : R0.card = C.card+2+E.card := by
    unfold R0
    rw [rs,card_union_of_disjoint sep,←rs,singleton_union,
      card_insert_of_notMem (fun m => c.outside (sc m))]
    rw [card_insert_of_notMem nc]
  have dims' := dims h a
  rw [←fi] at dims'
  rcases en with ⟨full,pred⟩|⟨en,pred⟩
  · have di : Disjoint R0 (group B u (ins D o u)) := by
      have bs := branch_split h a
      rw [←fi,←full] at bs
      have dx := (apart h u).mono_right (monoG (erase_subset o (kids (flip D) u)))
      rw [←fi,←full] at dx
      apply Finset.disjoint_left.mpr
      intro z hz m
      have zx : z ∈ B o u := by rw [bs];exact mem_insert_of_mem (mem_union_right _ m)
      rcases mem_union.mp hz with r|r
      · rcases mem_union.mp r with i|i
        · rw [mem_singleton] at i;exact c.outside (i ▸ zx)
        rcases mem_insert.mp i with eq|i
        · have no := out h.rev u
          apply no;have mm : z ∈ side (flip D) B u := monoG (erase_subset _ _) m;rw [eq] at mm;exact mm
        exact disjoint_left.mp dx i m
      exact disjoint_left.mp ex zx r
    have sp := spare (y:=g u) t (gy.symm ▸ yu) (mem_image_of_mem g ru)
    rw [gy,(show (R0.image g).card=R0.card from cg'.size),size] at sp
    obtain ⟨l,cl,lu,lx,_⟩ := plug h a t ro ru cg' gu di qi (by rw [size,full];omega)
      (by rw [gy];omega) (by rw [go];exact xa)
    have same : R0 ∪ group B u (ins D o u) = B v o := by
      rw [eq,branch_split h a,←fi,←full]
      unfold R0 Y
      ext; simp only [mem_union,mem_singleton,mem_insert];tauto
    rw [same] at cl lu
    exact ⟨l,cl,lu,by simpa using lx⟩
  let Z := insert o (insert u E)
  have zo : o ∈ Z := mem_insert_self _ _
  have zu : u ∈ Z := mem_insert_of_mem (mem_insert_self _ _)
  have ze : E ⊆ Z := (subset_insert _ _).trans (subset_insert _ _)
  have zsub : Z ⊆ R0 := insert_subset ro (insert_subset ru subset_union_right)
  have cz := cg'.restrict zsub
  have oz := (h.ori.edge a).ne
  have zc : Z.card = E.card+2 := by
    unfold Z
    rw [card_insert_of_notMem (by simp [oz,eo]),card_insert_of_notMem (disjoint_left.mp ex c.inside)]
  have used : δ ≤ (Z.image g ∩ wins R U (g u)).card := by
    rw [gy]
    by_cases z : δ=0
    · omega
    unfold G at hit
    rw [if_neg z] at hit
    exact hit.trans (card_le_card (inter_subset_inter (image_mono _ ze) inter_subset_right))
  have sp := spare (y:=g u) t (gy.symm ▸ yu) (mem_image_of_mem g zu)
  rw [gy,cz.size,zc] at sp
  rw [gy] at used
  have suc : 2*F.card ≤ (free R U (g u) (Z.image g)).card := by
    have l := le_card_sdiff (E.image g) (wins R U (g u))
    rw [(cz.restrict ze).size] at l
    have sub' : wins R U (g u) \ E.image g ⊆ free R U (g u) (Z.image g) := by
      intro z hz
      obtain ⟨m,no⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨m,?_⟩
      unfold Z;rw [image_insert,image_insert]
      intro r
      rcases mem_insert.mp r with eq|r
      · rw [eq] at m
        exact (t.arc (gu (mem_image_of_mem _ ro)) (gu (mem_image_of_mem _ ru))
          (fun j => oz (cz.inj zo zu j))).mp (cz.arcs zo zu a) (mem_filter.mp m).2
      rcases mem_insert.mp r with eq|r
      · rw [eq] at m;exact t.irrefl (gu (mem_image_of_mem _ ru)) (mem_filter.mp m).2
      exact no r
    apply le_trans _ (l.trans (card_le_card sub'))
    rw [gy];omega
  have only (z) (hz : z ∈ Z) (m : z ∈ B o u) : z=u := by
    rcases mem_insert.mp hz with rfl|i
    · exact (c.outside m).elim
    exact (mem_insert.mp i).resolve_right (disjoint_left.mp ex m)
  obtain ⟨l,cl,lu,lx,_⟩ := fork h a t zo zu cz ((image_mono _ zsub).trans gu) only qi
    (by rw [zc];omega) (by rw [gy];omega) (by rw [←fi];exact suc) (by rw [go];exact xa)
  have same : B o u ∪ Z = B v o := by
    rw [eq];unfold Z;ext z;simp only [mem_insert,mem_union]
    have j : z=u → z ∈ B o u := fun k => k.symm ▸ c.inside
    tauto
  rw [same] at cl lu
  exact ⟨l,cl,lu,by simpa using lx⟩
end SumnerCut.Mixed

/-! ## Charging the two nested reaches -/

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}
variable {u w : W} {p q : ℕ}
theorem twoCharge (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (a : D top u) (us : u ∈ S) (wu : D w u)
    (ws : w ∈ S) (wo : top ≠ w)
    (eqp : p = reachQuota D (S ∩ B top u) u) (eqq : q = reachQuota D (S ∩ B u w) w)
    (pp : 0 < p) (pq : 0 < q)
    {P : Finset W} (ep : P = down D B S u) :
    p + q ≤ P.card + 2*(neg D S top).card + 2 := by
  classical
  let C := S
  have cs : C ⊆ S := Subset.rfl
  have uo : u ∈ reach D S top := reach_step (reach_root base) us a
  let X := S ∩ B top u
  let Y := S ∩ B u w
  let K := (outLeaves D (reach D Y w)).erase w
  have c := cut (ori.edge a)
  have d := cut (ori.edge wu).symm
  have ux : u ∈ X := mem_inter.mpr ⟨us,c.inside⟩
  have wy : w ∈ Y := mem_inter.mpr ⟨ws,d.inside⟩
  have nx : top ∉ X := fun h => c.outside (mem_inter.mp h).2
  have xc : X ⊆ C := inter_subset_left
  have yx : Y ⊆ X := by
    intro t ht
    refine mem_inter.mpr ⟨(mem_inter.mp ht).1,?_⟩
    by_contra out
    have dis := separate tree cut (ori.edge a).symm (ori.edge wu).symm wo
    rw [opposite tree cut (ori.edge a)] at dis
    exact disjoint_left.mp dis (mem_sdiff.mpr ⟨mem_univ _,out⟩) (mem_inter.mp ht).2
  have wx := yx wy
  have wi : w ∈ reach (flip D) X u := reach_step (reach_root ux) wx wu
  have no : w ∉ reach D X u := by
    intro wo
    have e := mem_inter.mpr ⟨wo,wi⟩
    rw [reaches_meet tree cut ori ux,mem_singleton] at e
    exact (ori.edge wu).ne e
  have gate : Gate (flip D) X u u w := ⟨reach_root ux,wx,no,wu⟩
  have inter : X ∩ B u w = Y := by
    exact Subset.antisymm (fun t ht => mem_inter.mpr
      ⟨(mem_inter.mp (mem_inter.mp ht).1).1,(mem_inter.mp ht).2⟩)
      (fun t ht => mem_inter.mpr ⟨yx ht,(mem_inter.mp ht).2⟩)
  have meet (t) (ti : t ∈ reach (flip D) X u) (to' : t ∈ reach D Y w) : t=w := by
    have m := (gate.enter tree ori.reverse cut ux ti (mem_inter.mp (reach_subset to')).2).2
    rw [inter] at m
    have e := mem_inter.mpr ⟨to',m⟩
    rw [reaches_meet tree cut ori wy,mem_singleton] at e
    exact e
  have km : K ⊆ missed D X u := by
    intro b hb
    obtain ⟨ne,l⟩ := mem_erase.mp hb
    have o : b ∈ reach D Y w := outLeaves_subset l
    have by' := reach_subset o
    exact miss_iff.mpr ⟨yx by',fun bo => disjoint_left.mp (gate.avoid ori.reverse cut) bo
      (mem_inter.mp by').2,fun bi => ne (meet b bi o)⟩
  have avoid : ∀ z ∈ reach (flip D) X u, z ≠ w → ∀ b ∈ K, D z b → False := by
    intro z zi ne b bk zb
    have bi := (miss_iff.mp (km bk)).2.2
    have av := reach_away cut ori.reverse zb zi bi
    have bo : b ∈ reach D Y w := outLeaves_subset (mem_erase.mp bk).2
    exact ne (meet z zi (cross_reach ori cut zb (disjoint_left.mp av wi) bo))
  have ax := count_inward tree ori cut ux xc (Or.inl nx) (by
    intro z hz ne b bc adj
    refine mem_inter.mpr ⟨cs bc,?_⟩
    by_contra nb
    exact ne (c.cross (mem_inter.mp hz).2 nb adj).1) km avoid
  have ay := count_inward tree ori cut wy (yx.trans xc) (Or.inl (fun h => nx (yx h))) (t:=w) (by
    intro z hz ne b bc adj
    refine mem_inter.mpr ⟨cs bc,?_⟩
    by_contra nb
    exact ne (d.cross (mem_inter.mp hz).2 nb adj).1)
    (empty_subset _) (by simp)
  rw [card_empty,if_pos rfl] at ay
  rw [if_neg (ori.edge wu).ne] at ax
  obtain ⟨px,nu,child,cross,_⟩ := down_info tree ori cut a ep
  have ox : reach D X u ⊆ insert u P := by
    intro z hz
    apply reach_induction (P := fun t => t ∈ insert u P) (mem_insert_self _ _) _ hz
    intro i j _ hj ij m
    have js := (mem_inter.mp (reach_subset hj)).1
    rcases mem_insert.mp m with eq|ip
    · subst i;exact mem_insert_of_mem (child j js ij)
    by_cases jp : j ∈ P
    · exact mem_insert_of_mem jp
    exact mem_insert.mpr (Or.inl (cross i ip j js jp (ori.edge ij)).1)
  have ol := (card_le_card (show outLeaves D (reach D X u) ⊆ insert u P from
    outLeaves_subset.trans ox)).trans (card_insert_le _ _)
  have kl : (outLeaves D (reach D Y w)).card ≤ K.card+1 := by
    unfold K
    by_cases l : w ∈ outLeaves D (reach D Y w)
    · rw [card_erase_add_one l]
    rw [erase_eq_of_notMem l]
    omega
  have xle := (span_bound tree ori cut ux).trans (card_le_card (span_sub.trans (xc.trans cs)))
  have yle := (span_bound tree ori cut wy).trans (card_le_card (span_sub.trans (yx.trans (xc.trans cs))))
  have jj := card_le_card (show negativeLeaves D S top ⊆ neg D S top from filter_subset _ _)
  change (negativeLeaves D C top).card ≤ (neg D S top).card at jj
  change p = reachQuota D X u at eqp
  change q = reachQuota D Y w at eqq
  unfold reachQuota at eqp eqq xle yle
  omega
end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h
theorem listOrder (a : D o u) (ne : u ≠ v) (half : 2*(B o u).card ≤ N+1)
    (sm : (group B o (rest D o v u)).card ≤ (B o u).card) :
    ∃ q, Quota (N+1) D R (group B o ((kids D o).erase v)) ((kids D o).erase v) q ∧
      q ≤ reachQuota D (B o u) u ∧
      q ≤ max (reachQuota D (B o u) u - (group B o (rest D o v u)).card)
        ((group B o (rest D o v u)).card-2) := by
  have one : ∀ x ∈ ({u} : Finset W), T.Adj o x := by simpa using h.ori.edge a
  have sub : rest D o v u ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have more := fun x m => adj h x (sub m)
  have sep : Disjoint ({u} : Finset W) (rest D o v u) := by simp [rest]
  have link := group_unlinked h.tree h.cut one h.ori more sep
  rw [group_single] at link
  have ds := (split_rest h a ne).2
  have base := (h.cut (h.ori.edge a)).inside
  have l := marked_root_quota h.tree h.ori h.ih base half
  have r := tailQ h sub
  have q1 := l.append r (singleton_subset_iff.mpr base) (group_roots h.cut more) ds link
  have q2 := r.append l (group_roots h.cut more) (singleton_subset_iff.mpr base) ds.symm
    (fun _ _ i j => (link j i).symm)
  rw [union_comm,union_comm _ ({u} : Finset W)] at q2
  have m := mem_erase.mpr ⟨ne,kid.mpr a⟩
  rw [singleton_union,←group_insert,rest,insert_erase m] at q1 q2
  by_cases le : (group B o (rest D o v u)).card-2 ≤ reachQuota D (B o u) u
  · exact ⟨_,q1, max_le (Nat.sub_le _ _) le,le_rfl⟩
  refine ⟨_,q2,?_,?_⟩ <;> unfold rest at * <;> omega

end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
theorem leafTotal (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (a : T.Adj u w) (sx : B u w ⊆ S) (no : o ∉ B u w) :
    reachQuota D (B u w) w ≤ (neg D S o).card+(negativeLeaves (flip D) S o).card := by
  let X := B u w
  let M := missed D X w
  let I := reach (flip D) X w
  let K := M.filter (fun b => ∃ z ∈ I, z ≠ w ∧ D z b)
  have km : K ⊆ M := filter_subset _ _
  have d := cut a
  have wx : w ∈ X := d.inside
  have closed : ∀ z ∈ X, z ≠ w → ∀ b ∈ S, T.Adj z b → b ∈ X := by
    intro z hz ne b _ e
    by_contra n
    exact ne (d.cross hz n e).1
  have l := count_inward tree ori cut wx sx (Or.inl no) closed
    (show M \ K ⊆ missed D X w from sdiff_subset) (t:=w) (by
      intro z zi ne b hb e
      exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,z,zi,ne,e⟩))
  have r := count_inward tree ori.reverse cut wx sx (Or.inl no) closed
    (show K ⊆ missed (flip D) X w by rw [missed_reverse];exact km) (t:=w) (by
      intro x xo _ b hb bx
      obtain ⟨bm,z,zi,nz,zb⟩ := mem_filter.mp hb
      have av := reach_away cut ori.reverse zb zi (miss_iff.mp bm).2.2
      have c := cut (ori.edge zb)
      have out : x ∉ B z b := by
        apply reach_induction (D:=D) (S:=X) (top:=w) (P:=fun y => y ∉ B z b)
          (disjoint_left.mp av (reach_root wx)) _ xo
        intro i j _ hj ij ih m
        exact (miss_iff.mp bm).2.1 (by
          by_cases e : j=b
          · exact e ▸ hj
          exact (e (c.cross m ih (ori.edge ij).symm).1).elim)
      have e := (c.cross c.inside out (ori.edge bx)).2
      have k := mem_inter.mpr ⟨show z ∈ reach D X w from e ▸ xo,zi⟩
      rw [reaches_meet tree cut ori wx,mem_singleton] at k
      exact nz k)
  rw [if_pos rfl,card_sdiff_of_subset km] at l
  rw [if_pos rfl,missed_reverse] at r
  have ll := card_le_card (show negativeLeaves D S o ⊆ neg D S o from filter_subset _ _)
  change (outLeaves D (reach D X w)).card + K.card ≤ (negativeLeaves (flip D) S o).card+M.card+1 at r
  change (outLeaves (flip D) I).card + (M.card-K.card) ≤ (negativeLeaves D S o).card+M.card+1 at l
  change (outLeaves D (reach D X w)).card + (outLeaves (flip D) I).card-M.card-2 ≤ _
  omega

variable (h : Bad T B D R H N)
include h
theorem sinkLeaves (a : D o u) (sink : ∀ z, ¬D u z)
    (sx : B o u ⊆ S) :
    reachQuota D (B o u) u ≤ (neg D S o).card := by
  have c := h.cut (h.ori.edge a)
  have i := count_inward h.tree h.ori h.cut c.inside sx (Or.inl c.outside)
    (by
      intro z hz ne b _ e
      by_contra no
      exact ne (c.cross hz no e).1) (empty_subset _) (t:=u) (by simp)
  rw [if_pos rfl,card_empty] at i
  have l := card_le_card (show outLeaves D (reach D (B o u) u) ⊆ ({u} : Finset W) from
    outLeaves_subset.trans (sink_single (fun z _ => sink z)))
  rw [card_singleton] at l
  have j := card_le_card (show negativeLeaves D S o ⊆ neg D S o from filter_subset _ _)
  unfold reachQuota
  omega

theorem innerLeaves (a : D o u) (sx : B o u ⊆ S)
    (os : o ∈ S) (half : 2*(B o u).card ≤ N+1) :
    ∃ e, Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e ∧
      (∀ w ∈ ins D o u, reachQuota D (B u w) w ≤ e) ∧
      e ≤ (group B u (ins D o u)).card-2 ∧
      e ≤ (neg D S o).card+(negativeLeaves (flip D) S o).card ∧
      ∀ {p}, p=reachQuota D (B o u) u → 0<p → 0<e →
        p+e ≤ (side D B u).card+2*(neg D S o).card+2 := by
  let l (x : W) := reachQuota D (B u x) x
  let I := ins D o u
  let e := I.sup l
  have le : ∀ x ∈ I, l x ≤ e := fun _ m => le_sup m
  have d : ∀ w ∈ I, D w u := fun _ m => (kid (D:=flip D)).mp (mem_erase.mp m).2
  have sm := fun x m => child_smaller h.tree h.cut (h.ori.edge a)
    (h.ori.edge (d x m)).symm (mem_erase.mp m).1
  have b := fun x m => (h.cut (h.ori.edge (d x m)).symm).inside
  refine ⟨e,?_,le,?_,?_,?_⟩
  · obtain ⟨v,_⟩ := card_pos.mp (show 0 < H.card by rw [h.host];exact Nat.mul_pos (by decide) h.positive)
    let _ : Nonempty V := ⟨v⟩
    apply group_quota h.tree h.cut (fun x m => (h.ori.edge (d x m)).symm) h.ori
    intro w m U A t sub big many
    have sl := card_lt_card (sm w m)
    have en : (B u w).card+l w ≤ A.card := le_trans (Nat.add_le_add_left (le w m) _) many
    exact marked_root_quota h.tree h.ori h.ih (b w m) (by omega) _ _ t sub big en
  · apply Finset.sup_le
    intro w m
    have c := card_le_card (subset_branch (B:=B) (o:=u) m)
    exact (quota_bound h.tree h.ori h.cut (b w m)).trans
      ((Nat.sub_le _ _).trans (Nat.sub_le_sub_right c 2))
  · apply Finset.sup_le
    intro x m
    exact leafTotal h.tree h.ori h.cut (h.ori.edge (d x m)).symm ((sm x m).1.trans sx)
      (fun j => (h.cut (h.ori.edge a)).outside ((sm x m).1 j))
  intro p ep pp pe
  subst p
  have ne : I.Nonempty := by
    by_contra! no
    simp [e,no] at pe
  obtain ⟨w,m,eq⟩ := exists_mem_eq_sup I ne l
  have x := (sm w m).1.trans sx
  have j : down D B S u ⊆ side D B u :=
    inter_subset_right.trans (monoG (fun _ hz => kid.mpr (mem_filter.mp hz).2))
  have t := twoCharge h.tree h.ori h.cut os a (sx (h.cut (h.ori.edge a)).inside)
    (d w m) (x (b w m)) (mem_erase.mp m).1.symm
    (by rw [inter_eq_right.mpr sx]) (by rw [inter_eq_right.mpr x];exact eq) pp pe rfl
  have bound := card_le_card j
  omega
end SumnerCut.Mixed

/-! ## Direct restoration, replacement and forced marks -/

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h

theorem region (a : D o u) (os : o ∈ S) (us : u ∈ S)
    {z : W} (g : Gate (flip D) S o z w) :
    ∀ t ∈ B z w, (t ∈ B o u ↔ z ∈ B o u) := by
  have av : Disjoint (reach D S o) (B z w) := g.avoid h.ori.reverse h.cut
  have oo := disjoint_left.mp av (reach_root os)
  have uu := disjoint_left.mp av (reach_step (reach_root os) us a)
  have c := h.cut (h.ori.edge a)
  have d := h.cut (h.ori.edge g.edge).symm
  apply propagate h.tree (P:=fun t => t ∈ B z w → (t ∈ B o u ↔ z ∈ B o u))
    (a:=o) (fun m => (oo m).elim)
  intro i j ih ij m
  have same : j ∈ B o u ↔ i ∈ B o u := by
    constructor
    · intro x
      by_contra no
      exact uu ((c.cross x no ij.symm).1 ▸ m)
    intro x
    by_contra no
    exact oo ((c.cross x no ij).2 ▸ m)
  apply same.trans
  by_cases l : i ∈ B z w
  · exact ih l
  rw [(d.cross m l ij.symm).2]

theorem direct [DecidableRel R] (src : ∀ y, ¬D y o) (a : D o u)
    (os : o ∈ S) (sx : B o u ⊆ S) (sc : S.card=(B o u).card+s+1)
    (half : 2*(B o u).card ≤ N+1) (small : S.card < N+1)
    (t : Tournament R U) (big : N+1+S.card ≤ U.card+2)
    (le : ∀ w ∈ ins D o u, reachQuota D (B u w) w ≤ e)
    (cf : CopyOn D R (reach D S o) f) (fu : (reach D S o).image f ⊆ U)
    (deg : ∀ z ∈ reach D S o, S.card+s ≤ (wins (flip R) U (f z)).card+1 ∧
      S.card+(B o u).card ≤ (wins (flip R) U (f z)).card+1+reachQuota D (B o u) u)
    (ud : S.card+e ≤ (wins (flip R) U (f u)).card+1)
    (mark : f o ∈ A) : Roots D R S {o} U A := by
  have c := h.cut (h.ori.edge a)
  have us := sx c.inside
  have g : Gate D S o o u := ⟨reach_root os,us,fun m =>
    (h.ori.edge a).ne (mem_singleton.mp (sink_single (D:=flip D) (S:=S)
      (top:=o) (fun z _ => src z) m)).symm,a⟩
  obtain ⟨l,cl,lu,eq⟩ := restore h.ori h.cut h.ih small t big cf fu reach_subset
    (fun _ i _ j => reach_step i j) (by
      intro z hz w hw no d
      have gate : Gate (flip D) S o z w := ⟨hz,hw,no,d⟩
      have av : Disjoint (reach D S o) (B z w) := gate.avoid h.ori.reverse h.cut
      have b := h.cut (h.ori.edge d).symm
      have base := mem_inter.mpr ⟨hw,b.inside⟩
      have r := region h a os us gate
      have d1 := deg z hz
      refine ⟨av,?_⟩
      by_cases zx : z ∈ B o u
      · have sub : S ∩ B z w ⊆ B o u := fun x m => (r x (mem_inter.mp m).2).mpr zx
        have le' := card_le_card sub
        have q0 := marked_root_quota h.tree h.ori h.ih base (by omega)
        refine ⟨_,q0,?_⟩
        by_cases eq : z=u
        · subst z
          have wo : w ≠ o := by rintro rfl;exact no (reach_root os)
          have j := le w (mem_erase.mpr ⟨wo,(kid (D:=flip D)).mpr d⟩)
          rw [inter_eq_right.mpr ((child_smaller h.tree h.cut (h.ori.edge a)
            (h.ori.edge d).symm wo).1.trans sx)]
          omega
        have ds : Disjoint (spanR D (S ∩ B o u) u) (B z w) :=
          Finset.disjoint_left.mpr fun _ i j => eq (g.nested gate h.tree h.ori h.cut os i j zx).2
        rw [inter_eq_right.mpr sx] at ds
        have bound := card_le_card (union_subset (show spanR D (B o u) u ⊆ B o u from span_sub) sub)
        rw [card_union_of_disjoint (ds.mono_right inter_subset_right)] at bound
        have j := span_bound h.tree h.ori h.cut c.inside
        have l := (span_bound h.tree h.ori h.cut base).trans (card_le_card span_sub)
        omega
      have ds : Disjoint (insert o (B o u)) (S ∩ B z w) := by
        apply Finset.disjoint_left.mpr
        intro x i j
        rcases mem_insert.mp i with rfl|m
        · exact disjoint_left.mp av (reach_root os) (mem_inter.mp j).2
        exact zx ((r x (mem_inter.mp j).2).mp m)
      have bnd := card_le_card (union_subset (insert_subset os sx)
        (show S ∩ B z w ⊆ S from inter_subset_left))
      rw [card_union_of_disjoint ds,card_insert_of_notMem c.outside] at bnd
      exact ⟨_,h.ih.elementary (by omega) (singleton_subset_iff.mpr base),by omega⟩)
  exact ⟨l,cl,lu,by rw [image_singleton,eq o (reach_root os)];exact singleton_subset_iff.mpr mark⟩
end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h
theorem extendRegion [DecidableRel R] (a : D o u)
    (os : o ∈ S) (sx : B o u ⊆ S) (sc : S.card=(B o u).card+s+1)
    (small : S.card < N+1) (t : Tournament R U) (big : N+1+S.card ≤ U.card+2)
    (ec : C = B o u ∪ reach D S o)
    (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (deg : ∀ z ∈ reach D S o, z ∉ B o u → S.card+s ≤ (wins (flip R) U (f z)).card+1)
    (mark : f o ∈ A) : Roots D R S {o} U A := by
  subst C
  have c := h.cut (h.ori.edge a)
  have us := sx c.inside
  have oroot : o ∈ reach D S o := reach_root os
  have step : ∀ z ∈ B o u ∪ reach D S o, ∀ w ∈ S, w ∉ B o u ∪ reach D S o →
      T.Adj z w → z ∉ B o u ∧ z ∈ reach D S o ∧ w ∉ reach D S o := by
    intro z hz w _ no d
    simp only [mem_union,not_or] at no
    have l : z ∉ B o u := fun j => no.2 ((c.cross j no.1 d).2.symm ▸ oroot)
    exact ⟨l,(mem_union.mp hz).resolve_left l,no.2⟩
  obtain ⟨l,cl,lu,eq⟩ := restore h.ori h.cut h.ih small t big cf fu (union_subset sx reach_subset)
    (by
      intro z i w j d
      by_contra no
      obtain ⟨_,k,b⟩ := step z i w j no (h.ori.edge d)
      exact b (reach_step k j d)) (by
      intro z hz w hw no d
      obtain ⟨nz,zo,nw⟩ := step z hz w hw no (h.ori.edge d).symm
      have gate : Gate (flip D) S o z w := ⟨zo,hw,nw,d⟩
      have r := region h a os us gate
      have ds : Disjoint (B o u ∪ reach D S o) (B z w) :=
        disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun x i j => nz ((r x j).mp i),
          gate.avoid h.ori.reverse h.cut⟩
      have bound := card_le_card (union_subset (union_subset sx (show reach D S o ⊆ S from reach_subset))
        (show S ∩ B z w ⊆ S from inter_subset_left))
      rw [card_union_of_disjoint (ds.mono_right inter_subset_right)] at bound
      have lo := card_le_card (show B o u ⊆ B o u ∪ reach D S o from subset_union_left)
      have d1 := deg z zo nz
      exact ⟨ds,_,h.ih.elementary (by omega)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw,(h.cut (h.ori.edge d).symm).inside⟩)),by omega⟩)
  refine ⟨l,cl,lu,?_⟩
  rw [image_singleton,eq o (mem_union_right _ oroot)]
  exact singleton_subset_iff.mpr mark

set_option maxHeartbeats 400000 in
theorem swapRegion [DecidableRel R] (a : D o u)
    (os : o ∈ S) (sx : B o u ⊆ S) (sc : S.card=(B o u).card+s+1)
    (small : S.card < N+1) (t : Tournament R U) (big : N+1+S.card ≤ U.card+2)
    (qi : Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e)
    (cf : CopyOn D R (reach D S o) f) (fu : (reach D S o).image f ⊆ U)
    (deg : ∀ z ∈ reach D S o, S.card+s ≤ (wins (flip R) U (f z)).card+1)
    (pred : (group B u (ins D o u)).card+e+s+1 ≤ (wins (flip R) U (f u)).card)
    (succ : 2*(side D B u).card+s ≤ (wins R U (f u)).card)
    (mark : f o ∈ A) : Roots D R S {o} U A := by
  let Z := insert u (reach D S o \ B o u)
  have c := h.cut (h.ori.edge a)
  have zo : o ∈ Z := mem_insert_of_mem (mem_sdiff.mpr ⟨reach_root os,c.outside⟩)
  have zu : u ∈ Z := mem_insert_self _ _
  have only (z) (m : z ∈ Z) (j : z ∈ B o u) : z=u :=
    (mem_insert.mp m).resolve_right fun k => (mem_sdiff.mp k).2 j
  have inc : Z ⊆ reach D S o := insert_subset (reach_step (reach_root os) (sx c.inside) a) sdiff_subset
  have eq : B o u ∪ Z = B o u ∪ reach D S o := by
    ext x
    simp only [Z,mem_union,mem_insert,mem_sdiff]
    by_cases e : x=u
    · subst x;simp [c.inside]
    tauto
  have zc : Z.card ≤ s+2 := by
    have l := card_le_card (sdiff_subset_sdiff (show reach D S o ⊆ S from reach_subset) (Subset.refl (B o u)))
    rw [card_sdiff_of_subset sx] at l
    exact (card_insert_le _ _).trans (by omega)
  have cz := cf.restrict inc
  have uz := (image_mono f inc).trans fu
  have sp := spare t (uz (mem_image_of_mem _ zu)) (mem_image_of_mem f zu)
  rw [cz.size] at sp
  have pr := spare t.reverse (uz (mem_image_of_mem _ zu)) (mem_image_of_mem f zu)
  rw [cz.size] at pr
  have pos := card_pos.mpr (show (Z.image f ∩ wins (flip R) U (f u)).Nonempty from
    ⟨f o,mem_inter.mpr ⟨mem_image_of_mem _ zo,mem_filter.mpr ⟨uz (mem_image_of_mem _ zo),cz.arcs zo zu a⟩⟩⟩)
  change (wins R U (f u)).card + (Z.image f ∩ wins (flip R) U (f u)).card + 1 ≤
    (free R U (f u) (Z.image f)).card + Z.card at pr
  obtain ⟨g,cg,gu,ma,gf⟩ := fork h a t zo zu cz uz only qi (by omega) (by omega) (by omega) mark
  apply extendRegion h a os sx sc small t big eq cg gu _ ma
  intro z hz nz
  rw [gf z (mem_insert_of_mem (mem_sdiff.mpr ⟨hz,nz⟩))]
  exact deg z hz
end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h

theorem plantSource [DecidableRel R] (src : ∀ z, ¬D z o)
    (os : o ∈ S) (a : D o u) (us : u ∈ S) (t : Tournament R A)
    (many : S.card+reachQuota D S o ≤ A.card) :
    ∃ f, CopyOn D R (reach D S o) f ∧ (reach D S o).image f ⊆ A ∧
      A.card-2 ≤ 2*(wins R A (f u)).card := by
  have pos := card_pos.mpr (show S.Nonempty from ⟨_,os⟩)
  have r := reach_step (reach_root os) us a
  have i : reach (flip D) S o ⊆ reach D S o :=
    (sink_single (D:=flip D) (fun z _ => src z)).trans (singleton_subset_iff.mpr (reach_root os))
  have cd : (missed D S o).card = S.card-(reach D S o).card := by
    unfold missed
    have eq := card_sdiff_of_subset (union_subset (show reach D S o ⊆ S from reach_subset) (show reach (flip D) S o ⊆ S from reach_subset))
    conv_rhs at eq => rw [union_eq_left.mpr i]
    convert eq using 1
    congr!
  have l := terminal_pos h.ori.reverse h.tree h.cut os
  have ss := card_le_card (show reach D S o ⊆ S from reach_subset)
  have d : ∀ ⦃x y⦄, D x y → T.Adj x y ∧ ¬D y x := fun _ _ b => ⟨h.ori.edge b,h.ori.no b⟩
  unfold reachQuota at many
  obtain ⟨g,cg,gu,fw⟩ := Outward.plant h.tree d (reach_outward os) t u r
    (card_pos.mp (by omega)) (by omega)
  exact ⟨g,cg,gu,fw a⟩

variable [DecidableRel R]
theorem simpleFan (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (t : Tournament R U) (big : N+1+(B v o).card ≤ U.card+2)
    (qi : Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e)
    (rs : s = (group B o (rest D o v u)).card)
    {x y : V} (xa : x ∈ A) (xu : x ∈ U) (yx : y ∈ wins R U x)
    (deg : 2*s+1 ≤ (wins R U x).card) {δ : ℕ} (ds : δ ≤ s)
    (share : δ=0 ∨ s+δ ≤ (wins R U x ∩ wins R U y).card)
    (out : 2*(side D B u).card+s ≤ (wins R U y).card)
    (pred : (group B u (ins D o u)).card+e+s+1 ≤ (wins (flip R) U y).card+δ) :
    Roots D R (B v o) {o} U A := by
  subst s
  have cg : CopyOn D R (insert u ∅) (fun _ => y) := by
    constructor
    · simp
    · intro i j r l d
      simp only [mem_insert, notMem_empty, or_false] at r l
      subst i;subst j;exact (h.ori.irr u d).elim
  exact fan h src av a ne t big qi rfl rfl xa xu (empty_subset _) cg
    (by simpa using yx) (by simpa using deg) ds (by simpa using share) (Or.inr ⟨out,pred⟩)

end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

omit [DecidableEq W] [Fintype W] [DecidableEq V] in
theorem winsArc [DecidableRel R] (t : Tournament R U) (sub : A ⊆ U) :
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      (y ∈ wins R U x ∧ x ∉ wins R U y) ∨ (x ∈ wins R U y ∧ y ∉ wins R U x) := by
  intro x i y j n
  have a := t.arc (sub i) (sub j) n
  simp only [wins,mem_filter,sub i,sub j,true_and,a]
  tauto

end SumnerCut.Mixed

/-! ## Leaf restoration in both directions -/

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
theorem fillNeg [DecidableRel R] (ori : Arcs T D)
    (tour : Tournament R U) (sub : A ⊆ U) (big : S.card ≤ U.card)
    (deg : ∀ z ∈ A, S.card ≤ (wins (flip R) U z).card+1)
    (cs : C ⊆ S) (ec : E ⊆ C) (removed : S \ C ⊆ neg D S o)
    (parents : ∀ x ∈ S \ C, ∀ y ∈ S, D x y → y ∈ E)
    (start' : Roots D R C E U A) : Roots D R S E U A := by
  obtain ⟨g,cg,gu,ga⟩ := start'
  let ok := fun F : Finset W => C ⊆ F ∧ ∃ f, CopyOn D R F f ∧ F.image f ⊆ U ∧ E.image f ⊆ A
  have start : ok C := ⟨Subset.rfl,g,cg,gu,ga⟩
  obtain ⟨F,hF,maxF⟩ := exists_max_image ((S.powerset).filter ok) card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr cs,start⟩⟩
  obtain ⟨fs,cf,f,hf,fu,fa⟩ := mem_filter.mp hF
  rw [mem_powerset] at fs
  by_cases eq : F=S
  · subst F
    exact ⟨f,hf,fu,fa⟩
  obtain ⟨x,xs,xf⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have sz := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have nx := removed (mem_sdiff.mpr ⟨xs,fun m => xf (cf m)⟩)
  obtain ⟨_,_,src,uniq⟩ := mem_filter.mp nx
  have choice : ∃ v ∈ U, v ∉ F.image f ∧ ∀ y ∈ F, D x y → R v (f y) := by
    by_cases e : ∃ y ∈ F, D x y
    · obtain ⟨y,yf,xy⟩ := e
      have yc := parents x (mem_sdiff.mpr ⟨xs,fun m => xf (cf m)⟩) y (fs yf) xy
      have hy := fa (mem_image_of_mem f yc)
      have h := deg _ hy
      have size := (hf.restrict (erase_subset y F)).size
      rw [card_erase_of_mem yf] at size
      have fp := card_pos.mpr (show F.Nonempty from ⟨y,yf⟩)
      obtain ⟨v,hv,ne⟩ := exists_mem_notMem_of_card_lt_card
        (show ((F.erase y).image f).card < (wins (flip R) U (f y)).card by omega)
      refine ⟨v,(mem_filter.mp hv).1,?_,fun w hw xw => uniq y (fs yf) w (fs hw) xy xw ▸ (mem_filter.mp hv).2⟩
      intro m
      obtain ⟨w,hw,rfl⟩ := mem_image.mp m
      by_cases a : w=y
      · subst w;exact tour.irrefl (sub hy) (mem_filter.mp hv).2
      exact ne (mem_image_of_mem _ (mem_erase.mpr ⟨a,hw⟩))
    · obtain ⟨v,hv,ne⟩ := exists_mem_notMem_of_card_lt_card (show (F.image f).card < U.card by rw [hf.size];omega)
      exact ⟨v,hv,ne,fun y a b => (e ⟨y,a,b⟩).elim⟩
  obtain ⟨v,hv,ne,arc⟩ := choice
  have one : CopyOn D R {x} (fun _ => v) := by
    constructor
    · simp
    · intro i j a b d
      simp only [mem_singleton] at a b
      subst i;subst j;exact (ori.irr x d).elim
  obtain ⟨l,cl,lf,lv⟩ := hf.glue one (by simpa using xf) (by simpa using ne) (by
    intro z hz w hw
    rw [mem_singleton] at hw
    subst w
    exact ⟨fun h => (src ⟨z,fs hz,h⟩).elim,arc z hz⟩)
  have good : ok (F ∪ {x}) := by
    refine ⟨cf.trans subset_union_left,l,cl,?_,?_⟩
    · rw [image_union,image_congr lf,image_congr lv,image_singleton]
      exact union_subset fu (singleton_subset_iff.mpr hv)
    · rwa [image_congr (fun z hz => lf z (cf (ec hz)))]
  have h := maxF _ (mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset fs (singleton_subset_iff.mpr xs)),good⟩)
  rw [card_union_of_disjoint (by simpa using xf),card_singleton] at h
  omega
variable (h : Bad T B D R H N)
include h
theorem separateLeaves (av : D o v) {x y : W} (i : x ∈ neg D (B v o) o)
    (j : y ∈ negativeLeaves (flip D) (B v o) o) (d : D x y) : False := by
  have c := h.cut (h.ori.edge av).symm
  obtain ⟨xs,xn,na,uniq⟩ := mem_filter.mp i
  obtain ⟨ys,yn,nb,uniq'⟩ := mem_filter.mp (mem_filter.mp j).1
  have p : ∀ z, z ≠ x ∧ z ≠ y := by
    apply propagate h.tree (a:=o) (P:=fun z => z ≠ x ∧ z ≠ y) ⟨xn.symm,yn.symm⟩
    intro a b prev e
    constructor
    · rintro rfl
      have m : a ∈ B v o := by by_contra no;exact xn (c.cross xs no e.symm).1
      exact prev.2 (uniq _ m _ ys ((h.ori.dir e.symm).mpr (fun l => na ⟨_,m,l⟩)) d)
    rintro rfl
    have m : a ∈ B v o := by by_contra no;exact yn (c.cross ys no e.symm).1
    exact prev.1 (uniq' _ m _ xs ((h.ori.reverse.dir e.symm).mpr (fun l => nb ⟨_,m,l⟩)) d)
  exact (p x).1 rfl

theorem bothLeaves [DecidableRel R] (av : D o v) (pos : 0 < A.card) (t : Tournament R U) (sub : A ⊆ U)
    (small : (B v o).card < N+1) (big : (B v o).card ≤ U.card)
    (en : 2*(B v o).card ≤ A.card+2*((neg D (B v o) o).card+
      (negativeLeaves (flip D) (B v o) o).card)+2)
    (deg : ∀ z ∈ A, (B v o).card ≤ (wins R U z).card+(neg D (B v o) o).card+1 ∧
        (B v o).card ≤ (wins (flip R) U z).card+1) :
    Roots D R (B v o) {o} U A := by
  let S := B v o
  let J := neg D S o
  let P := negativeLeaves (flip D) S o
  let C := S \ J
  let E := C \ P
  have js : J ⊆ S := filter_subset _ _
  have ps : P ⊆ C := by
    intro x hx
    obtain ⟨m,y,i,d⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp m).1,fun l => (mem_filter.mp l).2.2.1 ⟨y,i,d⟩⟩
  have oc : o ∈ C := mem_sdiff.mpr ⟨(h.cut (h.ori.edge av).symm).inside,
    fun m => (mem_filter.mp m).2.1 rfl⟩
  have oe : o ∈ E := mem_sdiff.mpr ⟨oc,fun m => (mem_filter.mp (mem_filter.mp m).1).2.1 rfl⟩
  have c : C.card = S.card-J.card := card_sdiff_of_subset js
  have r : E.card = C.card-P.card := card_sdiff_of_subset ps
  have j := card_le_card js
  have p := card_le_card ps
  change S.card < _ at small
  change S.card ≤ _ at big
  change 2*S.card ≤ A.card+2*(J.card+P.card)+2 at en
  obtain ⟨g,cg,ga⟩ := h.ih E A (by omega) (t.restrict sub) (by omega) (fun _ => card_pos.mp pos)
  have first : Roots (flip D) (flip R) C E U A := by
    apply fillNeg (o:=o) h.ori.reverse t.reverse sub (by omega) _ sdiff_subset (Subset.refl _) _ _
      ⟨g,cg.reverse,ga.trans sub,ga⟩
    · intro z hz
      have a : S.card ≤ (wins R U z).card+J.card+1 := (deg z hz).1
      change C.card ≤ (wins R U z).card+1
      omega
    · intro x m
      obtain ⟨xc,ne⟩ := mem_sdiff.mp m
      have xp : x ∈ P := by by_contra no;exact ne (mem_sdiff.mpr ⟨xc,no⟩)
      obtain ⟨_,n,src,l⟩ := mem_filter.mp (mem_filter.mp xp).1
      exact mem_filter.mpr ⟨xc,n,fun ⟨y,i,d⟩ => src ⟨y,(mem_sdiff.mp i).1,d⟩,
        fun a i b j => l a (mem_sdiff.mp i).1 b (mem_sdiff.mp j).1⟩
    intro x m y i d
    exact mem_sdiff.mpr ⟨i,fun l => (mem_filter.mp (mem_filter.mp l).1).2.2.1
      ⟨x,(mem_sdiff.mp (mem_sdiff.mp m).1).1,d⟩⟩
  obtain ⟨l,cl,lu,la⟩ := first
  have rj : S \ C ⊆ J := fun _ m => by
    by_contra x
    exact (mem_sdiff.mp m).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,x⟩)
  have par : ∀ x ∈ S \ C, ∀ y ∈ S, D x y → y ∈ E := by
    intro x m y i d
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨i,fun j => (mem_filter.mp j).2.2.1 ⟨x,(mem_sdiff.mp m).1,d⟩⟩,
      fun j => separateLeaves h av (rj m) j d⟩
  obtain ⟨b,cb,bu,ba⟩ := fillNeg h.ori t sub big (fun z m => (deg z m).2)
    (show C ⊆ S from sdiff_subset) (show E ⊆ C from sdiff_subset) rj par ⟨l,cl.reverse,lu,la⟩
  exact ⟨b,cb,bu,(image_mono _ (singleton_subset_iff.mpr oe)).trans ba⟩
end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
omit [DecidableEq V] in
theorem sinkSide (sink : ∀ z, ¬D u z) : side D B u = ∅ := by
  have l : kids D u = ∅ := eq_empty_iff_forall_notMem.mpr fun z j => sink z (kid.mp j)
  rw [side,l,group_zero]

variable (h : Bad T B D R H N)
include h
theorem sinkRest [DecidableRel R] (a : D o u) (sink : ∀ z, ¬D u z)
    (os : o ∈ S) (sx : B o u ⊆ S) (sc : S.card=(B o u).card+s+1)
    (small : S.card < N+1) (t : Tournament R U) (big : N+1+S.card ≤ U.card+2)
    (qi : Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e)
    {L : Finset V} (lu : L ⊆ U) (la : L ⊆ A)
    (many : 2*s+2 ≤ L.card) (pred : ∀ y ∈ L, S.card+e ≤ (wins (flip R) U y).card+1) :
    Roots D R S {o} U A := by
  let Z := insert u (S \ B o u)
  have c := h.cut (h.ori.edge a)
  have zo : o ∈ Z := mem_insert_of_mem (mem_sdiff.mpr ⟨os,c.outside⟩)
  have zu : u ∈ Z := mem_insert_self _ _
  have only (z) (m : z ∈ Z) (j : z ∈ B o u) : z=u :=
    (mem_insert.mp m).resolve_right fun k => (mem_sdiff.mp k).2 j
  have eq : B o u ∪ Z = S := by
    ext x
    simp only [Z,mem_union,mem_insert,mem_sdiff]
    by_cases i : x ∈ B o u
    · simp [i,sx i]
    have ne : x ≠ u := by rintro rfl;exact i c.inside
    simp [i,ne]
  have zc : Z.card ≤ s+2 := by
    have l := card_sdiff_of_subset sx
    have p := card_pos.mpr (show (B o u).Nonempty from ⟨_,c.inside⟩)
    exact (card_insert_le _ _).trans (by omega)
  have p := card_pos.mpr (show (B o u).Nonempty from ⟨_,c.inside⟩)
  obtain ⟨g,cg,gl⟩ := h.ih Z L (by omega) (t.restrict lu) (by omega) (fun _ => card_pos.mp (by omega))
  have sp := spare t (lu (gl (mem_image_of_mem _ zu))) (mem_image_of_mem g zu)
  rw [cg.size] at sp
  have d := pred _ (gl (mem_image_of_mem _ zu))
  have si := dims h a
  rw [sinkSide sink,card_empty] at si
  obtain ⟨l,cl,ll,m,_⟩ := fork h a t zo zu cg (gl.trans lu) only qi
    (by omega) (by omega) (by rw [sinkSide sink,card_empty];omega) (la (gl (mem_image_of_mem _ zo)))
  rw [eq] at cl ll
  exact ⟨l,cl,ll,by simpa using m⟩

omit [DecidableEq W] in
theorem largeScore [DecidableRel R] : ∃ x ∈ H, N ≤ (wins R H x).card := by
  by_contra! low
  have sum := SumnerSinkPairs.internal H (wins R H) (winsArc h.tour Subset.rfl)
    (fun x hx m => h.tour.irrefl hx (mem_filter.mp m).2)
  have l : (∑ x ∈ H, ((wins R H x ∩ H).card:ℤ)) ≤ ∑ _ ∈ H, ((N:ℤ)-1) := by
    apply sum_le_sum
    intro x hx
    have le := card_le_card (show wins R H x ∩ H ⊆ wins R H x from inter_subset_left)
    have := low x hx
    omega
  rw [sum_const,nsmul_eq_mul] at l
  have c : (H.card:ℤ) = 2*(N:ℤ) := by have := h.host;omega
  have p : 0 < (N:ℤ) := by have := h.positive;omega
  rw [c] at sum l
  nlinarith
end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h
theorem allOut [DecidableRel R] (src : ∀ z, ¬D z o)
    (qo : Quota (N+1) D R (side D B o) (kids D o) q) :
    ∀ x ∈ H, (wins R H x).card < N+q := by
  intro x hx
  have z : side (flip D) B o = ∅ := sinkSide (D:=flip D) (fun z => src z)
  have l := sizes h o
  rw [z,card_empty] at l
  have qi := (tailQ h.rev (o:=o) (E:=kids (flip D) o) Subset.rfl).reverse
  have e := gap h hx qi qo (by change (side (flip D) B o).card+((side (flip D) B o).card-2) ≤ _;rw [z,card_empty];omega)
  omega

theorem lastQuota (a : D o u) (first : Quota (N+1) D R (B o u) {u} p)
    (mx : ∀ w ∈ (kids D o).erase u, (B o w).card ≤ (B o u).card+2) :
    Quota (N+1) D R (side D B o) (kids D o) p := by
  have one : ∀ x ∈ ({u} : Finset W), T.Adj o x := by simpa using h.ori.edge a
  have more := fun x (m : x ∈ (kids D o).erase u) => adj h x (mem_erase.mp m).2
  have sep : Disjoint ((kids D o).erase u) ({u} : Finset W) := by simp
  have ds := group_disjoint h.tree h.cut more one sep
  have link := group_unlinked h.tree h.cut more h.ori one sep
  rw [group_single] at ds link
  have q1 := (basic h (erase_subset _ _) mx).append first (group_roots h.cut more)
    (singleton_subset_iff.mpr (h.cut (h.ori.edge a)).inside) ds link
  rw [union_comm,union_comm _ ({u} : Finset W),singleton_union,←group_insert,
      insert_erase (kid.mpr a),Nat.sub_self,max_eq_right (Nat.zero_le _)] at q1
  exact q1

theorem quotaPos (src : ∀ z, ¬D z o) (a : D o u)
    (half : 2*(B o u).card ≤ N+1)
    (mx : ∀ w ∈ (kids D o).erase u, (B o w).card ≤ (B o u).card+2) :
    0 < reachQuota D (B o u) u := by
  classical
  have l := lastQuota h a (marked_root_quota h.tree h.ori h.ih (h.cut (h.ori.edge a)).inside half) mx
  obtain ⟨x,i,d⟩ := largeScore h
  have := allOut h src l x i
  omega

theorem mixedOfZero (a : D o u) (half : 2*(B o u).card ≤ N+1)
    (q : Quota (N+1) D R (B u o) {o} 0) : ∃ y, D u y := by
  classical
  by_contra! sink
  have l := opposite_card h.tree h.cut (h.ori.edge a)
  rw [h.order] at l
  have mx (w) (m : w ∈ (kids (flip D) u).erase o) : (B u w).card ≤ (B u o).card+2 := by
    have c := card_lt_card (child_smaller h.tree h.cut (h.ori.edge a)
      (adj h.rev _ (mem_erase.mp m).2) (mem_erase.mp m).1)
    omega
  obtain ⟨x,i,d⟩ := largeScore h.rev
  have := allOut h.rev (o:=u) (fun z => sink z)
    (lastQuota h.rev (o:=u) (u:=o) a q.reverse mx) _ i
  omega
end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}
theorem mixedCap [DecidableRel R] (h : Bad T B D R U N)
    (e : D o u) (half : 2*(B o u).card ≤ N+1) (mixed : ∃ y, D u y)
    (cap : ∀ x ∈ U, (wins R U x).card+A+2 ≤ N+(B o u).card)
    (comp : Quota (N+1) D R (B u o) {o} A) (small : A ≤ (B u o).card-2)
    : False := by
  obtain ⟨y,d⟩ := mixed
  have pos := card_pos.mpr (show (side D B u).Nonempty from
    ⟨y,group_roots h.cut (adj h) (kid.mpr d)⟩)
  have b := opposite_card h.tree h.cut (h.ori.edge e)
  rw [h.order] at b
  have ord := sizes h u
  let K := (kids (flip D) u).erase o
  let s := (group B u K).card
  have split : (side (flip D) B u).card = (B u o).card+s := sizeBranch h.rev e
  have bound (x) (m : x ∈ kids D u) : 2*(B u x).card ≤ N+1 := by
    have ne : x ≠ o := by rintro rfl;exact h.ori.no e (kid.mp m)
    have lt := card_lt_card (child_smaller h.tree h.cut (h.ori.edge e) (adj h x m) ne)
    omega
  have maxi : ∀ x, T.Adj u x → (B u x).card ≤ (B u o).card := by
    intro x hx
    by_cases ne : x=o
    · rw [ne]
    have lt := card_lt_card (child_smaller h.tree h.cut (h.ori.edge e) hx ne)
    omega
  let a := max (A-s) (s-2)
  have qi : Quota (N+1) D R (side (flip D) B u) (kids (flip D) u) a :=
    (appendQ h.rev (o:=u) (u:=o) e comp.reverse (tailQ h.rev (erase_subset _ _))).reverse
  have qo : Quota (N+1) D R (side D B u) (kids D u) ((side D B u).card-2) :=
    tailQ h (Subset.refl _)
  have ai : a < (side (flip D) B u).card := by unfold a;omega
  have jump' := twoLists h qi qo ai (by omega) maxi
  have aa : a+s=A ∧ 2*s+3 ≤ A := by unfold a at *;omega
  obtain ⟨x,m,dx⟩ := largeScore h
  have deg := h.tour.degrees m
  rw [h.host] at deg
  have c := cap x m
  have l := gap h m qi qo (by omega)
  omega
end SumnerCut.Mixed

/-! ## Sink alternatives with weaker charges, adapted from SinkPairs -/

namespace SumnerSinkBoth
open Finset SumnerSinkPairs
variable {β : Type*} [DecidableEq β]
private theorem low_empty (R : Finset β) (F : β → Finset β)
    (orient : DirectedOn R F) (free : ∀ x ∈ R, x ∉ F x)
    (s D : ℤ) (many : 3*s+1 < (R.card:ℤ)) (large : 2*s < D)
    (avoid : ∀ x ∈ R, ∀ y ∈ R, y ∈ F x →
      2*s < ((F x).card:ℤ) → D ≤ ((F y).card:ℤ))
    (few : ((R.filter (fun x => ((F x).card:ℤ) ≤ 2*s)).card:ℤ) ≤ 2*s+1) :
    ∀ x ∈ R, 2*s < ((F x).card:ℤ) := by
  let L := R.filter (fun x => ((F x).card:ℤ) ≤ 2*s)
  change (L.card:ℤ) ≤ 2*s+1 at few
  have sub : L ⊆ R := filter_subset _ _
  have row (x : β) (hx : x ∈ L) :
      ((F x ∩ L).card:ℤ) ≤ 2*s-R.card+L.card := by
    have hlt := (mem_filter.mp hx).2
    have covers : R \ L ⊆ F x \ L := by
      intro y hy
      obtain ⟨yr, yl⟩ := mem_sdiff.mp hy
      have ne : x ≠ y := by intro e; exact yl (e ▸ hx)
      have high : 2*s < ((F y).card:ℤ) := by
        by_contra! h
        exact yl (mem_filter.mpr ⟨yr,h⟩)
      refine mem_sdiff.mpr ⟨?_, yl⟩
      rcases orient x (sub hx) y yr ne with edge | edge
      · exact edge.1
      have := avoid y yr x (sub hx) edge.1 high
      omega
    have le := card_le_card covers
    rw [card_sdiff_of_subset sub] at le
    have count := card_sdiff_add_card_inter (F x) L
    omega
  have tot := sum_le_sum row
  rw [sum_const,nsmul_eq_mul] at tot
  have inL := internal L F
    (fun x hx y hy n => orient x (sub hx) y (sub hy) n) (fun x hx => free x (sub hx))
  intro x hx
  by_contra! low
  have n : 0 < (L.card:ℤ) := by
    have p : 0 < L.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,low⟩⟩
    omega
  have delta : 0 < 2*(R.card:ℤ)-4*s-L.card-1 := by omega
  nlinarith only [inL,tot,mul_pos n delta]

theorem sink_cut
    (R U : Finset β) (F : β → Finset β)
    (m k s d N h P q A J L Q : ℤ)
    (klo : 3 ≤ k) (nn : 0 ≤ s)
    (mgt : 2*s < m) (kgt : 2*s < k)
    (branch : (k ≤ m ∧ m ≤ k+s+1 ∧ Q = s+1 ∧ 0 < P) ∨ (m ≤ k ∧ k ≤ m+s+1 ∧ Q = 0))
    (hd : d = m+s) (hN : N = m+k+s) (hh : h = 2*d+k)
    (cardR : (R.card:ℤ) ≥ d+1+Q) (cardU : (U.card:ℤ) = h)
    (basic : P ≤ m-2) (last : q ≤ P) (first : q ≤ max 0 (max (P-s) (s-2)))
    (child : A ≤ m-3) (charge : P ≤ J) (joint : 0 < A → 0 < P → P+A ≤ 2*J+2)
    (nleaves : J ≤ L) (leaves : A ≤ L)
    (sub : ∀ x ∈ R, F x ⊆ U)
    (orient : DirectedOn R F) (free : ∀ x ∈ R, x ∉ F x) :
    (∃ x ∈ R, d+q ≤ ((F x).card:ℤ)) ∨
    (A ≤ k-q ∧ ∀ x ∈ R, d+A ≤ h-1-(F x).card) ∨
    (∃ x ∈ R, ∃ y ∈ R, y ∈ F x ∧ 2*s+1 ≤ ((F x).card:ℤ) ∧
      d+A ≤ h-1-(F y).card) ∨
    (∃ W ⊆ R, 2*s+2 ≤ (W.card:ℤ) ∧ ∀ y ∈ W, d+A ≤ h-1-(F y).card) ∨
    (∃ W ⊆ R, 2*(d-L) ≤ (W.card:ℤ) ∧ 0 < W.card ∧ ∀ y ∈ W,
      d-J ≤ ((F y).card:ℤ) ∧ d ≤ h-1-(F y).card) ∨
    (∃ x ∈ R, ∃ y ∈ R, y ∈ F x ∧ x ∉ F y ∧ ∃ δ : ℤ,
      1 ≤ δ ∧ δ ≤ s ∧ 2*s+1 ≤ ((F x).card:ℤ) ∧
      s+δ ≤ ((F x ∩ F y).card:ℤ) ∧ m-1+A ≤ h-2-(F y).card-(s-δ)) := by
  have cap : m ≤ k+s+1 := by omega
  have rev : k ≤ m+s+1 := by omega
  have nq : 0 ≤ Q := by omega
  have budget := SinkCut.quota m k s P q kgt klo cap basic first
  by_cases direct : ∃ x ∈ R, d+q ≤ ((F x).card:ℤ)
  · exact Or.inl direct
  right
  have low (x : β) (hx : x ∈ R) : d+k-q ≤ h-1-(F x).card := by
    have : ((F x).card:ℤ) < d+q :=
      lt_of_not_ge (fun ge => direct ⟨x,hx,ge⟩)
    omega
  by_cases enough : A ≤ k-q
  · exact Or.inl ⟨enough,fun x hx => by have := low x hx; omega⟩
  right
  by_cases adj : ∃ x ∈ R, ∃ y ∈ R, y ∈ F x ∧ 2*s+1 ≤ ((F x).card:ℤ) ∧
      d+A ≤ h-1-(F y).card
  · exact Or.inl adj
  right
  have avoid (x : β) (hx : x ∈ R) (y : β) (hy : y ∈ R)
      (edge : y ∈ F x) (score : 2*s < ((F x).card:ℤ)) :
      N-A ≤ ((F y).card:ℤ) := by
    by_contra! bad
    exact adj ⟨x,hx,y,hy,edge,by omega,by omega⟩
  let B := R.filter (fun x => ((F x).card:ℤ) ≤ 2*s)
  by_cases many : 2*s+2 ≤ (B.card:ℤ)
  · left
    refine ⟨B, filter_subset _ _, many, fun y hy => ?_⟩
    have := (mem_filter.mp hy).2
    omega
  right
  have score := low_empty R F orient free s (N-A) (by omega) (by omega)
    avoid (show (B.card:ℤ) ≤ 2*s+1 by omega)
  let G := R.filter (fun x => N-A ≤ ((F x).card:ℤ))
  have gsub : G ⊆ R := filter_subset _ _
  have ones : (R \ G).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xr,xg⟩ := mem_sdiff.mp hx
    obtain ⟨yr,yg⟩ := mem_sdiff.mp hy
    by_contra ne
    rcases orient x xr y yr ne with edge | edge
    · exact yg (mem_filter.mpr ⟨yr,avoid x xr y yr edge.1 (score x xr)⟩)
    · exact xg (mem_filter.mpr ⟨xr,avoid y yr x xr edge.1 (score y yr)⟩)
  rw [card_sdiff_of_subset gsub] at ones
  have gc : d+Q ≤ (G.card:ℤ) := by omega
  have positive : 0 < P := by omega
  have chg := joint (by omega) positive
  have chg' : k+1 ≤ J+L := by omega
  by_cases small : 2*(d-L) ≤ d+Q
  · left
    refine ⟨G, gsub, by omega, by omega, fun y hy => ?_⟩
    have := (mem_filter.mp hy).2
    have := low y (gsub hy)
    omega
  right
  let δ := A+q-k
  have pos : 0 < δ := by dsimp [δ]; omega
  have fmt : δ ≤ s ∧ 4*(s+δ) < 4*(N-A)-h-4 := by
    dsimp [δ]
    omega
  have bounds : h < 4*((G.card:ℤ)-1) ∧ 2 ≤ (G.card:ℤ) := by omega
  have avg : (U.card:ℤ)*G.card < 4*(N-A-(s+δ))*((G.card:ℤ)-1) := by
    have p := mul_le_mul_of_nonneg_right
      (show h+4 ≤ 4*(N-A-(s+δ)) by omega) (show 0 ≤ (G.card:ℤ)-1 by omega)
    rw [cardU]
    nlinarith only [p,bounds.1]
  obtain ⟨x,hx,y,hy,ne,common⟩ := SumnerNeighbour.overlap G U F
    (fun z hz => sub z (gsub hz)) (by omega) (N-A) (s+δ)
    (fun z hz => (mem_filter.mp hz).2) avg
  have xr := gsub hx
  have yr := gsub hy
  have finish (a : β) (ha : a ∈ R) : m-1+A ≤ h-2-(F a).card-(s-δ) := by
    have := low a ha
    dsimp [δ]
    omega
  rcases orient x xr y yr ne with edge | edge
  · exact ⟨x,xr,y,yr,edge.1,edge.2,δ,by omega,fmt.1,by have := score x xr; omega,
      by omega, finish y yr⟩
  · rw [inter_comm] at common
    exact ⟨y,yr,x,xr,edge.1,edge.2,δ,by omega,fmt.1,by have := score y yr; omega,
      by omega, finish x xr⟩

end SumnerSinkBoth
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
set_option maxHeartbeats 1700000 in
theorem sinkQuotaBoth (h : Bad T B D R H N)
    (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (sink : ∀ z, ¬D u z)
    (lo2 : 3 ≤ (B o u).card)
    (lo : 3 ≤ (B o v).card)
    (minor : 2*(group B o (rest D o v u)).card < (B o v).card)
    (minor' : 2*(group B o (rest D o v u)).card < (B o u).card)
    (half : 2*(B o u).card ≤ N+1) (half' : 2*(B o v).card ≤ N+1)
    (choice : ((B o v).card ≤ (B o u).card ∧ p=(group B o (rest D o v u)).card+1) ∨
      ((B o u).card ≤ (B o v).card ∧ p=0)) :
    Quota (N+1) D R (B v o) {o} p := by
  classical
  intro U' A' t' sub' big' many'
  let s := (group B o (rest D o v u)).card
  let m := (B o u).card
  let k := (B o v).card
  change 3 ≤ k at lo
  change 3 ≤ m at lo2
  change (k ≤ m ∧ p=s+1) ∨ (m ≤ k ∧ p=0) at choice
  change 2*s < m at minor'
  change 2*k ≤ _ at half'
  change 2*s < k at minor
  change 2*m ≤ _ at half
  have n : N=k+m+s := one_drop h src av a ne
  have sc : (B v o).card = m+s+1 := by
    have l := opposite_card h.tree h.cut (h.ori.edge av)
    rw [h.order] at l
    change k + _ = _ at l
    omega
  have small : (B v o).card < N+1 := by omega
  have sx : B o u ⊆ B v o := by
    rw [source_split h src av,(split_rest h a ne).1];exact subset_union_left.trans (subset_insert _ _)
  have os := (h.cut (h.ori.edge av).symm).inside
  obtain ⟨q,qo,ql,qf⟩ := listOrder h a ne half (by change s ≤ m;omega)
  obtain ⟨e,qi,_,cap,le,charge⟩ := innerLeaves h a sx os half
  let P := reachQuota D (B o u) u
  have bound : P ≤ m-2 := (quota_bound h.tree h.ori h.cut
    (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  have pos : k ≤ m → 0 < P := by
    intro major
    apply quotaPos h src a half
    intro w j
    by_cases c : w=v
    · subst w;change k ≤ m+2;omega
    have l := mem_erase.mp j
    have r : w ∈ rest D o v u := mem_erase.mpr ⟨l.1,mem_erase.mpr ⟨c,l.2⟩⟩
    have b : (B o w).card ≤ s := card_le_card (subset_branch r)
    change _ ≤ m+2;omega
  change q ≤ P at ql
  change q ≤ max (P-s) (s-2) at qf
  have side0 : side D B u = ∅ := sinkSide sink
  have z := dims h a
  rw [side0,card_empty] at z charge
  let i := (group B u (ins D o u)).card
  change m=0+i+1 at z
  change e ≤ i-2 at cap
  let J := (neg D (B v o) o).card
  let L := J+(negativeLeaves (flip D) (B v o) o).card
  have pl : P ≤ J := sinkLeaves h a sink sx
  change e ≤ L at le
  obtain ⟨A,aa,cs⟩ := exists_subset_card_eq many'
  obtain ⟨U,sub,uu,hh⟩ := exists_subsuperset_card_eq (aa.trans sub') (n:=2*(m+s)+k)
    (by omega) (by omega)
  have t := t'.restrict uu
  have big : N+1+(B v o).card ≤ U.card+2 := by omega
  suffices sol : Roots D R (B v o) {o} U A by
    obtain ⟨g,cg,gu,ga⟩ := sol
    exact ⟨g,cg,gu.trans uu,ga.trans aa⟩
  have alt := SumnerSinkBoth.sink_cut A U (wins R U) m k s (↑m+↑s) N U.card P q e J L p
    (by omega) (by omega) (by omega) (by omega) (by
      rcases choice with ⟨h,_⟩|h
      · have := pos h;omega
      omega) rfl (by omega) (by omega)
    (by omega) rfl (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro he hp; have l := charge (p:=P) rfl (by omega) (by omega);change P+e ≤ 0+2*J+2 at l;omega)
    (by unfold L;omega) (by omega) (fun _ _ => filter_subset _ _)
    (winsArc t sub) (fun _ j l => t.irrefl (sub j) (mem_filter.mp l).2)
  rcases alt with ⟨x,xa,dx⟩|⟨_,pred⟩|⟨x,xa,y,ya,xy,dx,dy⟩|⟨G,gs,len,pred⟩|
    ⟨G,gs,len,positive,degs⟩|⟨x,xa,y,ya,xy,_,δ,dl,du,dx,common,pred⟩
  · exact sourceQ h src av t big qo (sub xa) xa (by omega)
  · apply sinkRest h a sink os sx (s:=s) sc small t big qi sub Subset.rfl (by omega)
    intro y ya
    have := pred y ya
    have d := t.degrees (sub ya)
    omega
  · have d := t.degrees (sub ya)
    have cg : CopyOn D R (insert u ∅) (fun _ => y) := by
      constructor
      · simp
      · intro i j r l d
        simp only [mem_insert,notMem_empty,or_false] at r l
        subst i;subst j;exact (h.ori.irr u d).elim
    exact fan h src av a ne t big qi rfl rfl xa (sub xa) (empty_subset _) cg (by simpa using xy)
      (by rw [card_empty];change 2*s+0+1 ≤ _;omega) (Nat.zero_le _) (Or.inl rfl)
      (Or.inl ⟨side0.symm,by rw [card_empty];change i+e+s+0+1 ≤ (wins (flip R) U y).card;omega⟩)
  · apply sinkRest h a sink os sx (s:=s) sc small t big qi (gs.trans sub) gs (by omega)
    intro y ya
    have := pred y ya
    have d := t.degrees (sub (gs ya))
    omega
  · obtain ⟨g,cg,gu,gg⟩ := bothLeaves h av positive t (gs.trans sub) small (by omega)
      (by change 2*(B v o).card ≤ G.card+2*L+2;omega) (by
        intro y ya
        have l := degs y ya
        have d := t.degrees (sub (gs ya))
        change (B v o).card ≤ _+J+1 ∧ _
        omega)
    exact ⟨g,cg,gu,gg.trans gs⟩
  have d := t.degrees (sub ya)
  have ly := card_le_card (show wins R U x ∩ wins R U y ⊆ wins R U y from inter_subset_right)
  exact simpleFan h src av a ne t big qi (s:=s) rfl xa (sub xa) xy (by omega)
    (δ:=δ.toNat) (by omega) (Or.inr (by omega)) (by rw [side0,card_empty];omega)
    (by change i+e+s+1 ≤ _;omega)
end SumnerCut.Mixed

/-! ## The relaxed quota removes the four-ninths requirement -/

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
set_option maxHeartbeats 1900000 in
theorem softQuota (h : Bad T B D R H N)
    (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (lo : 3 ≤ (B o u).card) (major : (B o u).card ≤ (B o v).card)
    (minor : 2*(group B o (rest D o v u)).card < (B o u).card) :
    Quota (N+1) D R (B v o) {o} (max (reachQuota D (B v o) o) (group B o (rest D o v u)).card) := by
  classical
  intro U A t sub big many
  let s := (group B o (rest D o v u)).card
  let m := (B o u).card
  let k := (B o v).card
  change 3 ≤ m at lo
  change m ≤ k at major
  change 2*s < m at minor
  change (B v o).card+max (reachQuota D (B v o) o) s ≤ A.card at many
  have n : N=k+m+s := one_drop h src av a ne
  have sc : (B v o).card = m+s+1 := by
    have l := opposite_card h.tree h.cut (h.ori.edge av)
    rw [h.order] at l
    change k + _ = _ at l
    omega
  have half : 2*(B o u).card ≤ N+1 := by change 2*m ≤ _;omega
  have small : (B v o).card < N+1 := by omega
  have sx : B o u ⊆ B v o := by
    rw [source_split h src av,(split_rest h a ne).1];exact subset_union_left.trans (subset_insert _ _)
  have os := (h.cut (h.ori.edge av).symm).inside
  have us := sx (h.cut (h.ori.edge a)).inside
  have uo := reach_step (reach_root os) us a
  obtain ⟨q,qo,ql,qf⟩ := listOrder h a ne half (by change s ≤ m;omega)
  obtain ⟨e,qi,le,cap,_,charge⟩ := innerLeaves h a sx os half
  let P := reachQuota D (B o u) u
  have bound : P ≤ m-2 := (quota_bound h.tree h.ori h.cut
    (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  change q ≤ P at ql
  change q ≤ max (P-s) (s-2) at qf
  by_cases high : ∃ x ∈ A, m+s+q ≤ (wins R U x).card
  · obtain ⟨x,xa,d⟩ := high
    exact sourceQ h src av t big qo (sub xa) xa (by omega)
  push Not at high
  obtain ⟨g,cg,ga,_⟩ := plantSource h src os a us (t.restrict sub) (by omega)
  have ua := ga (mem_image_of_mem _ uo)
  have oa := ga (mem_image_of_mem _ (reach_root os))
  have over (x) (i : x ∈ A) : (B v o).card+s ≤ (wins (flip R) U x).card+1 ∧
      (B v o).card+(B o u).card ≤ (wins (flip R) U x).card+1+reachQuota D (B o u) u := by
    have d := high x i
    have deg := t.degrees (sub i)
    change _ ∧ (B v o).card+m ≤ _+P
    omega
  have deg := fun z hz => over (g z) (ga (mem_image_of_mem _ hz))
  have direct' := direct (A:=A) h src a os sx (s:=s) sc half small t big le cg (ga.trans sub) deg
  have d := t.degrees (sub ua)
  by_cases ok : (B v o).card+e ≤ (wins (flip R) U (g u)).card+1
  · exact direct' ok oa
  let M := U.card-2*(m+s)
  have lb : k ≤ M := by unfold M;omega
  have ex : M < q+e := by
    have z := high (g u) ua
    unfold M;omega
  let i := (group B u (ins D o u)).card
  let b := (side D B u).card
  have sz : m=b+i+1 := dims h a
  change e ≤ i-2 at cap
  have ch : P+e ≤ b+2*(neg D (B v o) o).card+2 := charge (p:=P) rfl (by omega) (by omega)
  have hh : U.card = 2*(m+s)+M := by unfold M;omega
  have score := high (g u) ua
  by_cases plenty : i+e+s+1 ≤ (wins (flip R) U (g u)).card
  · exact swapRegion h a os sx (s:=s) sc small t big qi cg (ga.trans sub) (fun z j => (deg z j).1)
      plenty (by change 2*b+s ≤ _;omega) oa
  have count : m ≤ 2*(neg D (B v o) o).card+1 := by omega
  exact placeNeg h.ori t sub os (fun x j => by have := (over x j).1;omega)
    h.ih small (by omega) (by omega) (by omega)
end SumnerCut.Mixed

/-! ## Count leaves and finish the list after saving predecessor sites -/

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h
theorem abundant (src : ∀ z, ¬D z o) (a : D o u) (os : o ∈ S)
    (sx : B o u ⊆ S) (sc : S.card=(B o u).card+s+1)
    (mix : ∃ y, D u y) (pos : 0 < reachQuota D S o) :
    reachQuota D S o + 1 ≤ (negativeLeaves (flip D) (B o u) u).card+s ∧
    reachQuota D S o + 1 ≤ (side D B u).card+s := by
  have c := h.cut (h.ori.edge a)
  have us := sx c.inside
  have i := sink_single (D:=flip D) (S:=S) (top:=o) (fun z _ => src z)
  have g : Gate D S o o u := ⟨reach_root os,us,
    fun z => (h.ori.edge a).ne (mem_singleton.mp (i z)).symm,a⟩
  have k := card_le_card ((outLeaves_subset (D:=flip D)).trans i)
  rw [card_singleton] at k
  have notLeaf : o ∉ outLeaves D (reach D S o) := fun hz =>
    (outLeaves_reach (reach_root os)).mp hz ⟨u,us,a⟩
  have j := chargeExact h.tree h.ori.reverse h.cut os notLeaf
  rw [missed_reverse] at j
  have sub : insert o (B o u) ⊆ S := insert_subset os sx
  have count := card_sdiff_of_subset sub
  rw [card_insert_of_notMem c.outside] at count
  obtain ⟨y,d⟩ := mix
  have yu := (h.cut (h.ori.edge d)).inside
  have ys := sx (subOut h a (subset_branch (kid.mpr d) yu))
  have l : negativeLeaves (flip D) S o ⊆
      negativeLeaves (flip D) (B o u) u ∪ (S \ insert o (B o u)) := by
    intro z m
    obtain ⟨j',b,bm,db⟩ := mem_filter.mp m
    obtain ⟨zs,zo,no,un⟩ := mem_filter.mp j'
    by_cases zx : z ∈ B o u
    · have ne : z ≠ u := by rintro rfl;exact no ⟨y,ys,d⟩
      have bx : b ∈ B o u := by by_contra out;exact ne (c.cross zx out (h.ori.edge db).symm).1
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨zx,ne,
        fun ⟨b,i,e⟩ => no ⟨b,sx i,e⟩,fun i m k n => un i (sx m) k (sx n)⟩,b,bx,db⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨zs,fun z => (mem_insert.mp z).elim zo zx⟩)
  have bound := (card_le_card l).trans (card_union_le _ _)
  have sl : outLeaves D (reach D S o) ⊆ side D B u ∪ (S \ insert o (B o u)) := by
    intro z m
    have zo : z ≠ o := by rintro rfl;exact notLeaf m
    have zh := outLeaves_subset m
    by_cases zx : z ∈ B o u
    · have r := (g.enter h.tree h.ori h.cut os zh zx).2
      have nu : z ≠ u := by rintro rfl;exact (outLeaves_reach zh).mp m ⟨y,ys,d⟩
      have within : z ∈ insert u (down D B S u) := by
        obtain ⟨_,_,child,cross,_⟩ := down_info h.tree h.ori h.cut a (S:=S) rfl
        apply reach_induction (P := fun v => v ∈ insert u (down D B S u)) (mem_insert_self _ _) _ r
        intro i w _ jw ij ih
        have ws := (mem_inter.mp (reach_subset jw)).1
        rcases mem_insert.mp ih with eq|ip
        · subst i;exact mem_insert_of_mem (child w ws ij)
        by_cases wp : w ∈ down D B S u
        · exact mem_insert_of_mem wp
        exact mem_insert.mpr (Or.inl (cross i ip w ws wp (h.ori.edge ij)).1)
      have ds : down D B S u ⊆ side D B u :=
        inter_subset_right.trans (monoG (fun _ hz => kid.mpr (mem_filter.mp hz).2))
      exact mem_union_left _ (ds ((mem_insert.mp within).resolve_left nu))
    exact mem_union_right _ (mem_sdiff.mpr ⟨reach_subset zh,fun i => (mem_insert.mp i).elim zo zx⟩)
  have cap := (card_le_card sl).trans (card_union_le _ _)
  change (outLeaves D (reach D S o)).card ≤ (negativeLeaves (flip D) S o).card+(missed D S o).card at j
  unfold reachQuota at *
  omega

variable [DecidableRel R]
theorem escape (src : ∀ z, ¬D z o) (a : D o u) (av : D o v) (ne : u ≠ v)
    (sm : 2*(group B o (rest D o v u)).card < (B o u).card)
    (major : (B o u).card ≤ (B o v).card)
    (half : 2*(B o v).card ≤ N+1)
    {x : V} (xh : x ∈ H) (cf : CopyOn D R (B o u) f)
    (fu : (B o u).image f ⊆ H.erase x) (root : R x (f u))
    (pay : N+(B o v).card ≤ (wins R H x).card+(group B o (rest D o v u)).card+
      ((B o u).image f ∩ wins (flip R) H x).card+2)
    (base : N ≤ (wins R H x).card) : False := by
  have eq : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
  obtain ⟨p,qi,_,le⟩ := listOrder h av ne.symm half (by rw [eq];omega)
  rw [eq] at le
  have b := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge av)).inside).trans (Nat.sub_le _ _)
  have one : CopyOn D R {o} (fun _ => x) := by
    constructor
    · simp
    · intro i j r l d
      simp only [mem_singleton] at r l
      subst i;subst j;exact (h.ori.irr o d).elim
  have c := h.cut (h.ori.edge a)
  obtain ⟨g,cg,gx,gf⟩ := one.glue cf (by simpa using c.outside)
    (by rw [image_singleton,disjoint_singleton_left];exact fun m => (mem_erase.mp (fu m)).1 rfl) (by
      intro i hi j hj
      rw [mem_singleton] at hi
      subst i
      exact ⟨fun d => by rw [(c.cross hj c.outside (h.ori.edge d).symm).1];exact root,
        fun d => (src _ d).elim⟩)
  let Z := ({o} : Finset W) ∪ B o u
  let E := (kids D o).erase u
  have oz : o ∈ Z := mem_union_left _ (mem_singleton_self _)
  have gu : Z.image g ⊆ H := by
    unfold Z;rw [image_union,image_congr gx,image_congr gf,image_singleton]
    exact union_subset (singleton_subset_iff.mpr xh) (fu.trans (erase_subset _ _))
  have ds : Disjoint Z (group B o E) := disjoint_union_left.mpr
    ⟨disjoint_singleton_left.mpr fun m => out h o (monoG (erase_subset _ _) m),(splitBranch h a).2⟩
  have all : Z ∪ group B o E = univ := by
    unfold Z E;rw [union_assoc,←(splitBranch h a).1,singleton_union]
    have t := whole h o
    rw [sinkSide (D:=flip D) (fun z => src z),union_empty] at t
    exact t
  have ord := congrArg card all
  rw [card_union_of_disjoint ds,card_univ,h.order] at ord
  have zc : Z.card = (B o u).card+1 := by unfold Z;rw [singleton_union,card_insert_of_notMem c.outside]
  have bound : (group B o E).card+p ≤ (wins R H (g o) \ Z.image g).card := by
    rw [gx o (mem_singleton_self _)]
    let L := (B o u).image f
    have dis : Disjoint (wins R H x) (wins (flip R) H x) := by
      apply Finset.disjoint_left.mpr
      intro y hy j
      have ne : x ≠ y := by rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hy).2
      exact (h.tour.arc xh (mem_filter.mp hy).1 ne).mp (mem_filter.mp hy).2 (mem_filter.mp j).2
    have co := card_le_card (show (L ∩ wins R H x) ∪ (L ∩ wins (flip R) H x) ⊆ L from
      union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right)] at co
    have id : L.card = (B o u).card := cf.size
    change _ ≤ _+_+(L ∩ wins (flip R) H x).card+2 at pay
    have w := card_sdiff_add_card_inter (wins R H x) L
    rw [inter_comm] at w
    unfold Z;rw [image_union,image_congr gx,image_congr gf,image_singleton,singleton_union]
    have tr : wins R H x \ L ⊆ wins R H x \ insert x L := by
      intro y m
      obtain ⟨i,j⟩ := mem_sdiff.mp m
      exact mem_sdiff.mpr ⟨i,fun e => (mem_insert.mp e).elim
        (fun eq => h.tour.irrefl xh (eq ▸ (mem_filter.mp i).2)) j⟩
    exact le_trans (by omega) (card_le_card tr)
  obtain ⟨l,cl,lu,_⟩ := plantGroup (E:=E) h (erase_subset _ _) oz cg gu ds h.tour qi
    (by have := h.host;omega) bound
  rw [all] at cl lu
  exact h.miss ⟨l,cl,lu⟩
end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
omit [Fintype W] in
set_option maxHeartbeats 600000 in
theorem saveLeaves [DecidableRel R] (ori : Arcs T D)
    {J : Finset W} {L : Finset V}
    (t : Tournament R U) (sub : A ⊆ U) (lu : L ⊆ U)
    (tr : Trim (flip D) S J) (arc : ∀ z ∈ J, ∃ y ∈ S, D y z)
    (deg : ∀ z ∈ A, S.card ≤ (wins R U z).card+1 ∧ e ≤ (wins R L z).card)
    (start' : Fits D R (S \ J) A) (en : e ≤ J.card) :
    ∃ f, CopyOn D R S f ∧ S.image f ⊆ U ∧ (S \ J).image f ⊆ A ∧
      e ≤ (S.image f ∩ L).card := by
  let C := S \ J
  obtain ⟨g,cg,ga⟩ := start'
  let ok := fun F : Finset W => C ⊆ F ∧ ∃ f, CopyOn D R F f ∧ F.image f ⊆ U ∧
    C.image f ⊆ A ∧ min e (F.card-C.card) ≤ (F.image f ∩ L).card
  have start : ok C := ⟨Subset.rfl,g,cg,ga.trans sub,ga,by simp⟩
  obtain ⟨F,hF,maxF⟩ := exists_max_image ((S.powerset).filter ok) card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,start⟩⟩
  obtain ⟨fs,cf,f,hf,fu,fa,count⟩ := mem_filter.mp hF
  rw [mem_powerset] at fs
  by_cases eq : F=S
  · subst F
    have size : C.card = S.card-J.card := card_sdiff_of_subset tr.1
    have le := card_le_card tr.1
    exact ⟨f,hf,fu,fa,by omega⟩
  obtain ⟨z,zs,zf⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have sz := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have m : z ∈ J := by by_contra no;exact zf (cf (mem_sdiff.mpr ⟨zs,no⟩))
  obtain ⟨no,uniq,par⟩ := tr.2 z m
  obtain ⟨y,_,yz⟩ := arc z m
  have yc := par y yz
  have yf := cf yc
  have hy := fa (mem_image_of_mem _ yc)
  obtain ⟨d1,d2⟩ := deg _ hy
  obtain ⟨v,hv,ne,rv,vl⟩ : ∃ v ∈ U, v ∉ F.image f ∧ R (f y) v ∧
      ((F.image f ∩ L).card < e → v ∈ L) := by
    by_cases low : (F.image f ∩ L).card < e
    · obtain ⟨v,i,n⟩ := exists_mem_notMem_of_card_lt_card (low.trans_le d2)
      obtain ⟨j,d⟩ := mem_filter.mp i
      exact ⟨v,lu j,fun k => n (mem_inter.mpr ⟨k,j⟩),d,fun _ => j⟩
    have size := (hf.restrict (erase_subset y F)).size
    rw [card_erase_of_mem yf] at size
    have fp := card_pos.mpr (show F.Nonempty from ⟨y,yf⟩)
    obtain ⟨v,hv,n⟩ := exists_mem_notMem_of_card_lt_card
      (show ((F.erase y).image f).card < (wins R U (f y)).card by omega)
    refine ⟨v,(mem_filter.mp hv).1,?_,(mem_filter.mp hv).2,fun h => (low h).elim⟩
    intro j
    obtain ⟨w,hw,rfl⟩ := mem_image.mp j
    by_cases a : w=y
    · subst w;exact t.irrefl (sub hy) (mem_filter.mp hv).2
    exact n (mem_image_of_mem _ (mem_erase.mpr ⟨a,hw⟩))
  have one : CopyOn D R {z} (fun _ => v) := by
    constructor
    · simp
    · intro i j a b d
      simp only [mem_singleton] at a b
      subst i;subst j;exact (ori.irr z d).elim
  obtain ⟨l,cl,lf,lv⟩ := hf.glue one (by simpa using zf) (by simpa using ne) (by
    intro x hx w hw
    rw [mem_singleton] at hw
    subst w
    exact ⟨fun d => by rw [uniq x y d yz];exact rv,fun h => (no ⟨x,h⟩).elim⟩)
  have ext : (F ∪ {z}).image l = insert v (F.image f) := by
    rw [image_union,image_congr lf,image_congr lv,image_singleton,union_comm,singleton_union]
  have inc : F.image f ∩ L ⊆ insert v (F.image f) ∩ L :=
    inter_subset_inter (subset_insert _ _) Subset.rfl
  have good : ok (F ∪ {z}) := by
    refine ⟨cf.trans subset_union_left,l,cl,?_,?_,?_⟩
    · rw [ext];exact insert_subset hv fu
    · rwa [image_congr (fun z hz => lf z (cf hz))]
    rw [ext,card_union_of_disjoint (by simpa using zf),card_singleton]
    by_cases k : (F.image f ∩ L).card < e
    · have le := card_le_card (insert_subset (mem_inter.mpr ⟨mem_insert_self _ _,vl k⟩) inc)
      rw [card_insert_of_notMem (fun i => ne (mem_inter.mp i).1)] at le
      omega
    exact le_trans (by omega) (card_le_card inc)
  have h := maxF _ (mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset fs (singleton_subset_iff.mpr zs)),good⟩)
  rw [card_union_of_disjoint (by simpa using zf),card_singleton] at h
  omega
end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

theorem directPay (a : D o u) (t : Tournament R U)
    {y : V} (yu : y ∈ U) (lu : A ⊆ U)
    (wide : 2*(side D B u).card ≤ (wins R U y).card)
    (back : 2*(group B u (ins D o u)).card ≤ (wins (flip R) U y).card)
    (cost : e ≤ (side D B u).card)
    (many : (side D B u).card+e ≤ (wins R A y).card) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ U ∧ f u=y ∧
        e ≤ ((B o u).image f ∩ A).card := by
  let F := side D B u
  let I := group B u (ins D o u)
  have one : CopyOn D R {u} (fun _ => y) := by
    constructor
    · simp
    · intro i j r l d
      simp only [mem_singleton] at r l
      subst i;subst j;exact (h.ori.irr u d).elim
  have ds : Disjoint ({u} : Finset W) F := disjoint_singleton_left.mpr (out h u)
  have di : Disjoint ({u} : Finset W) I := disjoint_singleton_left.mpr
    fun j => out h.rev u (monoG (erase_subset _ _) j)
  have fi : Disjoint F I := (apart h u).mono_right (monoG (erase_subset _ _))
  have sz := sizes h u
  have lt : F.card < N+1 := by unfold F;omega
  have ii : I.card ≤ (side (flip D) B u).card := card_le_card (monoG (erase_subset _ _))
  have dy : Disjoint (wins R U y) (({u} : Finset W).image (fun _ => y)) := by
    rw [image_singleton,disjoint_singleton_right];exact fun m => t.irrefl yu (mem_filter.mp m).2
  have sub : wins R A y ⊆ wins R U y := fun _ j => mem_filter.mpr
    ⟨lu (mem_filter.mp j).1,(mem_filter.mp j).2⟩
  obtain ⟨l,cl,ll,ly,fl,paid⟩ := addFree h (E:=kids D u) Subset.rfl one
    (by simpa using yu) ds t (Subset.refl (wins R U y)) dy lt wide sub cost many
  have ly' := ly u (mem_singleton_self _)
  let L := wins (flip R) U y
  have dis : Disjoint L (({u} ∪ F).image l) := by
    rw [image_union,image_singleton,disjoint_union_right,disjoint_singleton_right,ly']
    refine ⟨fun m => t.irrefl yu (mem_filter.mp m).2,Finset.disjoint_left.mpr ?_⟩
    intro z m j
    have r := (mem_filter.mp (fl j)).2
    have ne : y ≠ z := by rintro rfl;exact t.irrefl yu r
    exact (t.arc yu (mem_filter.mp m).1 ne).mp r (mem_filter.mp m).2
  have ul : L ⊆ wins (flip R) U (l u) := by rw [ly']
  change 2*I.card ≤ L.card at back
  obtain ⟨g,cg,gu,eq,_,_⟩ := addFree h.rev (E:=ins D o u) (erase_subset _ _) cl.reverse ll
    (disjoint_union_left.mpr ⟨di,fi⟩) t.reverse ul dis
    (show I.card < N+1 by omega) back (Subset.refl _) (Nat.zero_le _) (by change I.card+0 ≤ L.card;omega)
  have same : ({u} : Finset W) ∪ F ∪ I = B o u := by
    rw [branch_split h a,union_assoc,singleton_union]
  change CopyOn (flip D) (flip R) (({u} : Finset W) ∪ F ∪ I) g at cg
  change (({u} : Finset W) ∪ F ∪ I).image g ⊆ U at gu
  rw [same] at cg gu
  have fx : F.image l ⊆ (B o u).image g := by
    rw [←same,←image_congr (show ∀ z ∈ F, g z=l z from fun _ j => eq _ (mem_union_right _ j))]
    exact image_mono g (subset_union_right.trans subset_union_left)
  exact ⟨g,cg.reverse,gu,(eq _ (mem_union_left _ (mem_singleton_self _))).trans ly',
    paid.trans (card_le_card (inter_subset_inter fx (filter_subset _ _)))⟩

theorem goodPay (a : D o u) (small : (B o u).card < N+1)
    {x : V} (xh : x ∈ H)
    (cost : e ≤ (negativeLeaves (flip D) (B o u) u).card)
    (many : 2*((B o u).card-(negativeLeaves (flip D) (B o u) u).card) ≤
      (good R H x (B o u).card e).card) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ H.erase x ∧ R x (f u) ∧
      e ≤ ((B o u).image f ∩ wins (flip R) H x).card := by
  let J := negativeLeaves (flip D) (B o u) u
  let C := B o u \ J
  let G := good R H x (B o u).card e
  have gx : G ⊆ wins R H x := filter_subset _ _
  have wu : wins R H x ⊆ H.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_,(mem_filter.mp hy).1⟩
    rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hy).2
  have lu : wins (flip R) H x ⊆ H.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_,(mem_filter.mp hy).1⟩
    rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hy).2
  have tr : Trim (flip D) (B o u) J := by
    have sub : J ⊆ B o u := (filter_subset _ _).trans (filter_subset _ _)
    have c := h.cut (h.ori.edge a)
    refine ⟨sub,?_⟩
    intro z hz
    obtain ⟨zs,ne,no,uniq⟩ := mem_filter.mp (mem_filter.mp hz).1
    have near (y) (e : T.Adj z y) : y ∈ B o u := by
      by_contra out
      exact ne (c.cross zs out e).1
    refine ⟨fun ⟨x,d⟩ => no ⟨x,near _ (h.ori.reverse.edge d).symm,d⟩,
      fun x y dx dy => uniq x (near _ (h.ori.reverse.edge dx)) y (near _ (h.ori.reverse.edge dy)) dx dy,?_⟩
    intro y d
    exact mem_sdiff.mpr ⟨near _ (h.ori.reverse.edge d),fun m =>
      (mem_filter.mp (mem_filter.mp m).1).2.2.1 ⟨z,zs,d⟩⟩
  have cc : C.card = (B o u).card-J.card := card_sdiff_of_subset tr.1
  have fit := h.ih.twice (show C.card < N+1 by omega) (h.tour.restrict (gx.trans (filter_subset _ _)))
    (by rw [cc];exact many)
  have deg : ∀ z ∈ G, (B o u).card ≤ (wins R (H.erase x) z).card+1 ∧
      e ≤ (wins R (wins (flip R) H x) z).card := by
    intro z hz
    obtain ⟨zx,l,d⟩ := mem_filter.mp hz
    have p := (mem_erase.mp (wu zx)).1
    have eq : wins R H z = wins R (H.erase x) z := by
      ext b
      simp only [wins,mem_filter,mem_erase]
      exact ⟨fun ⟨i,j⟩ => ⟨⟨by rintro rfl;exact (h.tour.arc xh (mem_filter.mp zx).1 p.symm).mp (mem_filter.mp zx).2 j,i⟩,j⟩,fun ⟨⟨_,i⟩,j⟩ => ⟨i,j⟩⟩
    rw [←eq];omega
  obtain ⟨f,cf,fu,fa,pay⟩ := saveLeaves h.ori (h.tour.restrict (erase_subset x H)) (gx.trans wu)
    lu tr (fun _ i => (mem_filter.mp i).2) deg fit cost
  have uc : u ∈ C := mem_sdiff.mpr ⟨(h.cut (h.ori.edge a)).inside,
    fun j => (mem_filter.mp (mem_filter.mp j).1).2.1 rfl⟩
  exact ⟨f,cf,fu,(mem_filter.mp (gx (fa (mem_image_of_mem _ uc)))).2,pay⟩
end SumnerCut.Mixed

/-! ## Numerical contradiction on the actual tournament -/

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

theorem sourceScore (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (major : (B o u).card ≤ (B o v).card) (half : 2*(B o v).card ≤ N+1)
    {x : V} (xh : x ∈ H) (sc : N ≤ (wins R H x).card) :
    (wins R H x).card+2 < N+max ((B o u).card-(group B o (rest D o v u)).card)
      (group B o (rest D o v u)).card := by
  let s := (group B o (rest D o v u)).card
  have sz : N=(B o v).card+(B o u).card+s := one_drop h src av a ne
  have E := tailQ h (o:=o) (E:=rest D o v u) ((erase_subset _ _).trans (erase_subset _ _))
  have one : ∀ w ∈ ({u} : Finset W), T.Adj o w := by simpa using h.ori.edge a
  have sub : rest D o v u ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have more := fun w m => adj h w (sub m)
  have sep : Disjoint ({u} : Finset W) (rest D o v u) := by simp [rest]
  have link := group_unlinked h.tree h.cut one h.ori more sep
  rw [group_single] at link
  have ds := (split_rest h a ne).2
  have base := (h.cut (h.ori.edge a)).inside
  have l := h.ih.elementary (S:=B o u) (by omega) (singleton_subset_iff.mpr base)
  have q1 := l.append E (singleton_subset_iff.mpr base) (group_roots h.cut more) ds link
  have m := mem_erase.mpr ⟨ne,kid.mpr a⟩
  rw [singleton_union,←group_insert,rest,insert_erase m] at q1
  have b := (h.cut (h.ori.edge av)).inside
  have j := appendQ h av (h.ih.elementary (by omega) (singleton_subset_iff.mpr b)) q1
  have d := allOut h src j x xh
  have ec := congrArg card (split_rest h a ne).1
  rw [card_union_of_disjoint ds] at ec
  unfold s rest at *
  omega

end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
set_option maxHeartbeats 900000 in
theorem bothLarge [DecidableRel R] (h : Bad T B D R H N)
    (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (lo : 3 ≤ (B o u).card) (major : (B o u).card ≤ (B o v).card)
    (half : 2*(B o v).card ≤ N+1)
    (minor : 2*(group B o (rest D o v u)).card < (B o u).card) :
    (∃ y, D v y) ∧ (∃ y, D u y) ∧
    Quota (N+1) D R (B v o) {o} (reachQuota D (B v o) o) ∧
    (B o v).card ≤ reachQuota D (B v o) o ∧
    (low (flip R) H N).card + reachQuota D (B v o) o + 6 ≤ 2*(B v o).card := by
  let s := (group B o (rest D o v u)).card
  have sz : N=(B o v).card+(B o u).card+s := one_drop h src av a ne
  have l := opposite_card h.tree h.cut (h.ori.edge av)
  have r := opposite_card h.tree h.cut (h.ori.edge a)
  rw [h.order] at l r
  have half' : 2*(B o u).card ≤ N+1 := by omega
  change 2*s < (B o u).card at minor
  have score := fun x j b => sourceScore h src av a ne major half (x:=x) j b
  have mix : ∃ y, D u y := by
    by_contra! sink
    have comp := sinkQuotaBoth h src av a ne sink lo (by omega)
      (by change 2*s < _;omega) minor half' half (p:=0) (Or.inr ⟨major,rfl⟩)
    have m := mixedOfZero h av half comp
    have e := (neighbour h av half m comp (Nat.zero_le _) (Nat.zero_le _)).1
    omega
  have vm : ∃ y, D v y := by
    by_contra! sink
    have comm : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
    have c := sinkQuotaBoth h src a av ne.symm sink (by omega) lo
      (by rw [comm];exact minor) (by rw [comm]; change 2*s < _;omega)
      half half' (p:=s+1) (Or.inl ⟨major,by rw [comm]⟩)
    apply mixedCap h a half' mix _ c (by omega)
    intro x hx
    by_cases b : N ≤ (wins R H x).card
    · have d := score x hx b
      change _+2 < N+max (_-s) s at d
      omega
    omega
  have comp := softQuota h src av a ne lo major minor
  change Quota _ _ _ _ _ (max (reachQuota D (B v o) o) s) at comp
  by_cases ok : s ≤ reachQuota D (B v o) o
  · rw [max_eq_left ok] at comp
    exact ⟨vm,mix,comp,sourceNeighbour h src av half vm comp⟩
  rw [max_eq_right (le_of_not_ge ok)] at comp
  exfalso
  apply mixedCap h av half vm _ comp (by omega)
  intro x hx
  by_cases b : N ≤ (wins R H x).card
  · have d := score x hx b
    change _+2 < N+max (_-s) s at d
    omega
  omega

variable [DecidableRel R] (h : Bad T B D R H N)
include h
set_option maxHeartbeats 2000000 in
theorem excludeConcentrated (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (lo : 3 ≤ (B o u).card) (major : (B o u).card ≤ (B o v).card)
    (half : 2*(B o v).card ≤ N+1)
    (minor : 2*(group B o (rest D o v u)).card < (B o u).card)
    : False := by
  obtain ⟨_,mix,_,qlo,qhi⟩ := bothLarge h src av a ne lo major half minor
  let s := (group B o (rest D o v u)).card
  let b := (B o u).card
  let M := (B o v).card
  let Q := reachQuota D (B v o) o
  let J := (negativeLeaves (flip D) (B o u) u).card
  let F := (side D B u).card
  let I := (group B u (ins D o u)).card
  have n : N=M+b+s := one_drop h src av a ne
  have dim : b=F+I+1 := dims h a
  change 3 ≤ b at lo
  change b ≤ M at major
  change 2*M ≤ _ at half
  change 2*s < b at minor
  change M ≤ Q at qlo
  have co : (B v o).card=b+s+1 := by
    have l := opposite_card h.tree h.cut (h.ori.edge av)
    rw [h.order] at l
    change M + _ = _ at l
    omega
  have sx : B o u ⊆ B v o := by
    rw [source_split h src av,(split_rest h a ne).1];exact subset_union_left.trans (subset_insert _ _)
  have j : Q+1 ≤ J+s ∧ Q+1 ≤ F+s :=
    abundant h src a (h.cut (h.ori.edge av).symm).inside sx (s:=s) co mix (by change 0 < Q;omega)
  obtain ⟨z,zh,dz⟩ := largeScore h
  obtain ⟨x,xh,mx⟩ := exists_max_image H (fun l => (wins R H l).card) ⟨z,zh⟩
  have sc := dz.trans (mx z zh)
  let r := (wins R H x).card-N
  have dx : (wins R H x).card = N+r := by unfold r;omega
  have upper : (wins R H x).card+2 < N+max (b-s) s := sourceScore h src av a ne major half xh sc
  let p := M-s-2
  let t := p-r
  have pp : p+s+2=M := by unfold p;omega
  have tt : t+r=p := by unfold t;omega
  have sh := h.host
  have du : ∀ y ∈ H, (wins R H y).card ≤ N+r := fun y i => (mx y i).trans dx.le
  have direct : ∀ y ∈ wins R H x, 2*(b:ℤ) ≤ ((wins R H y).card:ℤ) →
      ((wins R (wins (flip R) H x) y).card:ℤ) < (b:ℤ)+t := by
    intro y hy wide
    by_contra! enough
    obtain ⟨yh,xy⟩ := mem_filter.mp hy
    have deg := h.tour.degrees yh
    have d := du y yh
    have ne' : y ≠ x := by rintro rfl;exact h.tour.irrefl xh xy
    have sub : wins (flip R) H x ⊆ H.erase x := by
      intro z hz
      refine mem_erase.mpr ⟨?_,(mem_filter.mp hz).1⟩
      rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hz).2
    have inc (D : V → V → Prop) [DecidableRel D] :
        (wins D H y).card ≤ (wins D (H.erase x) y).card+1 := by
      have l : (wins D H y).erase x ⊆ wins D (H.erase x) y := by
        intro z hz
        obtain ⟨n,j⟩ := mem_erase.mp hz
        obtain ⟨i,r⟩ := mem_filter.mp j
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨n,i⟩,r⟩
      have k := card_le_card l
      rw [card_erase_eq_ite] at k
      split at k <;> omega
    have f := inc R
    have g := inc (flip R)
    obtain ⟨l,cl,lu,ly,pay⟩ := directPay h a (h.tour.restrict (erase_subset x H))
      (mem_erase.mpr ⟨ne',yh⟩) sub (by change 2*F ≤ _;omega) (by change 2*I ≤ _;omega)
      (e:=t) (by change t ≤ F;omega) (by change F+t ≤ _;omega)
    exact escape h src a av ne minor major half xh cl lu (by rw [ly];exact xy)
      (by change N+M ≤ _+s+_+2;omega) sc
  let G := good R H x b t
  have num : (G.card:ℤ) ≤ 2*((b:ℤ)-((M:ℤ)-s))-3 := by
    by_contra! many
    obtain ⟨l,cl,lu,ly,pay⟩ := goodPay h a (by change b < _;omega) xh (e:=t)
      (by change t ≤ J;omega) (by change 2*(b-J) ≤ G.card;omega)
    exact escape h src a av ne minor major half xh cl lu ly (by change N+M ≤ _+s+_+2;omega) sc
  have eq : high R H N = low (flip R) H N := by
    ext y
    change y ∈ H.filter (fun y => (N:ℤ) ≤ ((wins R H y).card:ℤ)) ↔
      y ∈ H.filter (fun y => N ≤ (wins R H y).card)
    simp
  change (low (flip R) H N).card+Q+6 ≤ 2*(B v o).card at qhi
  rw [←eq] at qhi
  have count := h.tour.counts xh (N:=N) (u:=r) (b:=b) (by omega) (by omega) (by omega)
    (by intro y i;have := du y i;omega) (le_refl _) (le_refl _) (by omega) direct num
  have tc : (t:ℤ)=(p:ℤ)-r := by omega
  rw [tc] at count
  exact SumnerEnd.last N b ((N:ℤ)-2*b) ((M:ℤ)-s) p r (high R H N).card _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) count.1 (by simpa only [mul_sub] using count.2)
end SumnerCut.Mixed

/-! ## Automatic selection and remaining case -/

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h

theorem another (src : ∀ z, ¬D z o) (cent : Centroid T B o) (av : D o v)
    {x : V} (xh : x ∈ H) (sc : (wins R H x).card=N+p) :
    ∃ u ∈ (kids D o).erase v, p < reachQuota D (B o u) u := by
  by_contra! many
  let E := (kids D o).erase v
  have q : Quota (N+1) D R (group B o E) E p := by
    let _ : Nonempty V := ⟨x⟩
    apply group_quota h.tree h.cut (fun z m => adj h z (mem_erase.mp m).2) h.ori
    intro z j U A t sub big marks
    have e := adj h z (mem_erase.mp j).2
    have half := cent e
    rw [h.order] at half
    have l := many z j
    exact marked_root_quota h.tree h.ori h.ih (h.cut e).inside half U A t sub big (by omega)
  have size := sizes h o
  rw [sinkSide (D:=flip D) (fun z => src z),card_empty,(sizeBranch h av)] at size
  have half := cent (h.ori.edge av)
  rw [h.order] at half
  have qv := h.ih.elementary (S:=B o v) (by have := h.positive;omega)
    (singleton_subset_iff.mpr (h.cut (h.ori.edge av)).inside)
  have d := allOut h src (appendQ h av qv q) x xh
  omega

theorem sourceResidual (src : ∀ z, ¬D z o) (cent : Centroid T B o) :
    ∃ v u, D o v ∧ D o u ∧ u ≠ v ∧
      (∀ y ∈ kids D o, (B o y).card ≤ (B o v).card) ∧
      (∀ y ∈ (kids D o).erase v, (B o y).card ≤ (B o u).card) ∧
      3 ≤ (B o u).card ∧
      (B o u).card ≤ 2*(group B o (rest D o v u)).card ∧
      (∀ x ∈ H, (wins R H x).card+3 ≤ N+(B o u).card) := by
  have size := sizes h o
  rw [sinkSide (D:=flip D) (fun z => src z),card_empty] at size
  obtain ⟨v,av,mv⟩ := largest (D:=D) (B:=B) (o:=o) (by have := h.positive;omega)
  obtain ⟨x,xh,dx⟩ := largeScore h
  obtain ⟨w,wm,_⟩ := another h src cent av xh (p:=(wins R H x).card-N) (by omega)
  obtain ⟨u,um,mu⟩ := exists_max_image ((kids D o).erase v) (fun w => (B o w).card) ⟨w,wm⟩
  obtain ⟨ne,j⟩ := mem_erase.mp um
  have a := kid.mp j
  have cap (y) (yh : y ∈ H) (d : N ≤ (wins R H y).card) :
      (wins R H y).card+3 ≤ N+(B o u).card := by
    obtain ⟨z,zm,p⟩ := another h src cent av yh (p:=(wins R H y).card-N) (by omega)
    have mx := mu z zm
    have b := quota_bound h.tree h.ori h.cut (h.cut (adj h z (mem_erase.mp zm).2)).inside
    omega
  have lo : 3 ≤ (B o u).card := by have := cap x xh dx;omega
  refine ⟨v,u,av,a,ne,mv,mu,lo,?_,?_⟩
  · by_contra! minor
    have half := cent (h.ori.edge av)
    rw [h.order] at half
    exact excludeConcentrated h src av a ne lo (mv u j) half minor
  intro y yh
  by_cases d : N ≤ (wins R H y).card
  · exact cap y yh d
  omega

omit h [DecidableRel R] [Fintype W] [DecidableEq W] [DecidableEq V] in
theorem spread_suffices
    (spread : ∀ {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
      (T : SimpleGraph W) (B : W → W → Finset W) (D R) (N : ℕ),
      Bad T B D R (univ : Finset V) N → ∀ o, Centroid T B o → (∀ x, ¬D x o) →
      ∀ v u, D o v → D o u → u ≠ v →
      (∀ y ∈ kids D o, (B o y).card ≤ (B o v).card) →
      (∀ y ∈ (kids D o).erase v, (B o y).card ≤ (B o u).card) →
      3 ≤ (B o u).card → 3*(B o u).card ≤ 2*(N-(B o v).card) → False) :
    SumnerUniversalTournamentConjecture.Target := by
  classical
  apply source_suffices
  intro W V _ _ _ _ T B D R N h o cent src
  obtain ⟨v,u,av,a,ne,mv,mu,lo,bound,_⟩ := sourceResidual h src cent
  have n := one_drop h src av a ne
  exact spread T B D R N h o cent src v u av a ne mv mu lo (by omega)
end SumnerCut.Mixed

#print axioms SumnerCut.Mixed.branch_split
#print axioms SumnerCut.Mixed.source_split
#print axioms SumnerCut.Mixed.monoG
#print axioms SumnerCut.Mixed.subOut
#print axioms SumnerCut.Mixed.split_rest
#print axioms SumnerCut.Mixed.dims
#print axioms SumnerCut.Mixed.one_drop
#print axioms SumnerCut.Mixed.put
#print axioms SumnerCut.Mixed.plantGroup
#print axioms SumnerCut.Mixed.sourceQ
#print axioms SumnerCut.Mixed.addFree
#print axioms SumnerCut.Mixed.plug
#print axioms SumnerCut.Mixed.fork
#print axioms SumnerCut.Mixed.spare
#print axioms SumnerCut.Mixed.fan
#print axioms SumnerCut.twoCharge
#print axioms SumnerCut.Mixed.listOrder
#print axioms SumnerCut.Mixed.leafTotal
#print axioms SumnerCut.Mixed.sinkLeaves
#print axioms SumnerCut.Mixed.innerLeaves
#print axioms SumnerCut.Mixed.region
#print axioms SumnerCut.Mixed.direct
#print axioms SumnerCut.Mixed.extendRegion
#print axioms SumnerCut.Mixed.swapRegion
#print axioms SumnerCut.Mixed.plantSource
#print axioms SumnerCut.Mixed.simpleFan
#print axioms SumnerCut.Mixed.winsArc
#print axioms SumnerCut.Mixed.fillNeg
#print axioms SumnerCut.Mixed.separateLeaves
#print axioms SumnerCut.Mixed.bothLeaves
#print axioms SumnerCut.Mixed.sinkSide
#print axioms SumnerCut.Mixed.sinkRest
#print axioms SumnerCut.Mixed.largeScore
#print axioms SumnerCut.Mixed.allOut
#print axioms SumnerCut.Mixed.lastQuota
#print axioms SumnerCut.Mixed.quotaPos
#print axioms SumnerCut.Mixed.mixedOfZero
#print axioms SumnerCut.Mixed.mixedCap
#print axioms SumnerSinkBoth.sink_cut
#print axioms SumnerCut.Mixed.sinkQuotaBoth
#print axioms SumnerCut.Mixed.softQuota
#print axioms SumnerCut.Mixed.abundant
#print axioms SumnerCut.Mixed.escape
#print axioms SumnerCut.Mixed.saveLeaves
#print axioms SumnerCut.Mixed.directPay
#print axioms SumnerCut.Mixed.goodPay
#print axioms SumnerCut.Mixed.sourceScore
#print axioms SumnerCut.Mixed.bothLarge
#print axioms SumnerCut.Mixed.excludeConcentrated
#print axioms SumnerCut.Mixed.another
#print axioms SumnerCut.Mixed.sourceResidual
#print axioms SumnerCut.Mixed.spread_suffices
#check SumnerCut.Mixed.excludeConcentrated
#check SumnerCut.Mixed.sourceResidual
#check SumnerCut.Mixed.spread_suffices
