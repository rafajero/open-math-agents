import Reach
import Group
/- Sumner R24324, P01.1, partial formalization of section 4.
Use with the unmodified dependencies of @neeldhara at
https://github.com/neeldhara/open-math-agents/tree/d6e5c793951b654737fdea22a83bf0af7453a832/research/sumner/centroid-descent/lean
See quota_range, quota_of_missed, quota_of_neg and reduce_quota.
Finish (and its reverse) remain hypotheses. No proof of Sumner is claimed. -/
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}

theorem reaches_meet (tree : T.IsTree) (cut : Branches T B) (ori : Arcs T D)
    (base : top ∈ S) :
    reach D S top ∩ reach (flip D) S top = {top} := by
  ext x
  rw [mem_inter, mem_singleton]
  refine ⟨fun ⟨ho,hi⟩ => ?_,by rintro rfl; exact ⟨reach_root base,reach_root base⟩⟩
  by_contra ne
  obtain ⟨z,hz,zx⟩ := (reach_outward base).incoming x ho ne
  have dir : ∀ ⦃u v⦄, D u v → T.Adj u v ∧ ¬D v u := fun _ _ a => ⟨ori.edge a,ori.no a⟩
  have root := Outward.root_side tree dir (reach_outward base) cut hz zx
  have away : ∀ y ∈ reach (flip D) S top, y ∈ B x z := by
    intro y hy
    apply reach_induction (P:=fun t => t ∈ B x z) root _ hy
    intro a b _ _ ba ha
    by_contra hb
    obtain ⟨rfl,rfl⟩ := (cut (ori.edge zx).symm).cross ha hb (ori.edge ba).symm
    exact ori.no zx ba
  exact (cut (ori.edge zx).symm).outside (away x hi)

omit [Fintype W] in
theorem reach_away (cut : Branches T B) (ori : Arcs T D) {x y : W}
    (xy : D x y) (hy : y ∈ reach D S top) (hx : x ∉ reach D S top) :
    Disjoint (reach D S top) (B y x) := by
  have c := cut (ori.edge xy).symm
  have ht : top ∉ B y x := by
    intro hit
    apply c.outside
    apply reach_induction (P:=fun z => z ∈ B y x) hit _ hy
    intro i j hi _ ij ii
    by_contra jj
    exact hx ((c.cross ii jj (ori.edge ij)).1 ▸ hi)
  refine disjoint_left.mpr fun z hz => ?_
  apply reach_induction (P:=fun t => t ∉ B y x) ht _ hz
  intro i j _ hj ij ii jj
  exact hx ((c.cross jj ii (ori.edge ij).symm).1 ▸ hj)

/-- Once a connected part C is planted, every remaining piece attaching
to C by an incoming arc can use the unused predecessors of that site. -/
theorem restore [DecidableRel R] (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (small : S.card < n)
    (tour : Tournament R U) (big : n + S.card ≤ U.card + 2)
    {g : W → V} (cg : CopyOn D R C g) (inside : C.image g ⊆ U)
    (sub : C ⊆ S) (closed : ∀ y ∈ C, ∀ x ∈ S, D y x → x ∈ C)
    (attach : ∀ y ∈ C, ∀ x ∈ S, x ∉ C → D x y →
       Disjoint C (B y x) ∧ ∃ p, Quota n D R (S ∩ B y x) {x} p ∧
          S.card + p ≤ (wins (flip R) U (g y)).card + 1) :
    ∃ f, CopyOn D R S f ∧ S.image f ⊆ U ∧ ∀ y ∈ C, f y = g y := by
  classical
  let ok := fun F : Finset W => C ⊆ F ∧ F ⊆ S ∧
    (∀ z ∈ F, ∀ w ∈ S, w ∉ F → T.Adj z w → z ∈ C) ∧
    ∃ f, CopyOn D R F f ∧ F.image f ⊆ U ∧ ∀ y ∈ C, f y = g y
  have start : ok C := ⟨Subset.rfl,sub,fun _ h _ _ _ _ => h,g,cg,inside,fun _ _ => rfl⟩
  obtain ⟨F,hF,maxF⟩ := exists_max_image ((S.powerset).filter ok) card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr sub,start⟩⟩
  obtain ⟨cf,fs,bound,f,hf,fu,eq⟩ := (mem_filter.mp hF).2
  have addPiece {E : Finset W} (he : ok E) {k0 : W → V} (copy : CopyOn D R E k0)
      (inu : E.image k0 ⊆ U) (fix : ∀ y ∈ C, k0 y = g y) (P : Finset W) (ps : P ⊆ S) (dis : Disjoint E P)
      (wall : ∀ z ∈ P, ∀ w ∈ S, w ∉ P → T.Adj z w → w ∈ E)
      (l : W → V) (cl : CopyOn D R P l) (lu : P.image l ⊆ U \ E.image k0)
      (across : ∀ z ∈ E, ∀ w ∈ P, (D z w → R (k0 z) (l w)) ∧
        (D w z → R (l w) (k0 z))) : (E ∪ P).card ≤ F.card := by
    obtain ⟨ec,es,bd,_⟩ := he
    obtain ⟨k,hk,kf,kl⟩ := copy.glue cl dis
      (disjoint_left.mpr fun _ a b => (mem_sdiff.mp (lu b)).2 a) across
    have next : ok (E ∪ P) := by
      refine ⟨ec.trans subset_union_left,union_subset es ps,?_,k,hk,?_,
        fun y hy => (kf y (ec hy)).trans (fix y hy)⟩
      · intro z hz w hw nw zw
        rcases mem_union.mp hz with hz|hz
        · exact bd z hz w hw (fun h => nw (mem_union_left _ h)) zw
        · exact (nw (mem_union_left _ (wall z hz w hw (fun h => nw (mem_union_right _ h)) zw))).elim
      · rw [image_union,image_congr kf,image_congr kl]
        exact union_subset inu (lu.trans sdiff_subset)
    exact maxF _ (mem_filter.mpr ⟨mem_powerset.mpr next.2.1,next⟩)
  have free := le_card_sdiff (F.image f) U
  rw [hf.size] at free
  by_cases link : ∃ y ∈ F, ∃ x ∈ S, x ∉ F ∧ T.Adj y x
  · obtain ⟨y,yf,x,xs,xf,yx⟩ := link
    have yc := bound y yf x xs xf yx
    have xy := (ori.dir yx.symm).mpr (fun a => xf (cf (closed y yc x xs a)))
    obtain ⟨away,p,quota,deg⟩ := attach y yc x xs (fun h => xf (cf h)) xy
    let P := S ∩ B y x
    have xp : x ∈ P := mem_inter.mpr ⟨xs,(cut yx).inside⟩
    have ps : P ⊆ S := inter_subset_left
    let E := F \ P
    have ok' : ok E := by
        refine ⟨fun v h => mem_sdiff.mpr ⟨cf h,fun m => disjoint_left.mp away h (mem_inter.mp m).2⟩,
          sdiff_subset.trans fs,?_,f,hf.restrict sdiff_subset,(image_mono f sdiff_subset).trans fu,eq⟩
        intro z hz w hw nw zw
        obtain ⟨zf,zp⟩ := mem_sdiff.mp hz
        apply bound z zf w hw _ zw
        intro wf
        have wp : w ∈ P := by by_contra e;exact nw (mem_sdiff.mpr ⟨wf,e⟩)
        have we := ((cut yx).cross (mem_inter.mp wp).2
          (fun h => zp (mem_inter.mpr ⟨fs zf,h⟩)) zw.symm).1
        exact xf (we ▸ wf)
    have dis : Disjoint E P := disjoint_left.mpr fun _ i j => (mem_sdiff.mp i).2 j
    have es : E ⊆ S := ok'.2.1
    have he := hf.restrict (show E ⊆ F from sdiff_subset)
    have eu := (image_mono f (show E ⊆ F from sdiff_subset)).trans fu
    have ye := ok'.1 yc
    have space := le_card_sdiff (E.image f) U
    rw [he.size] at space
    have total := (card_union_of_disjoint dis).symm.le.trans (card_le_card (union_subset es ps))
    rw [←eq y yc] at deg
    let L := wins (flip R) U (f y)
    have reserve := le_card_sdiff ((E.erase y).image f) L
    rw [(he.restrict (erase_subset y E)).size,card_erase_of_mem ye] at reserve
    have pos := card_pos.mpr (show E.Nonempty from ⟨y,ye⟩)
    have incl : L \ (E.erase y).image f ⊆ U \ E.image f := by
      intro v hv
      obtain ⟨vl,ne⟩ := mem_sdiff.mp hv
      refine mem_sdiff.mpr ⟨(mem_filter.mp vl).1,?_⟩
      rintro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      by_cases e : z = y
      · subst z; exact tour.irrefl (eu (mem_image_of_mem _ ye)) (mem_filter.mp vl).2
      exact ne (mem_image_of_mem _ (mem_erase.mpr ⟨e,hz⟩))
    change S.card + p ≤ L.card + 1 at deg
    change Quota n D R P {x} p at quota
    obtain ⟨l,cl,lu,root⟩ := quota _ _ (tour.restrict sdiff_subset) incl (by omega) (by omega)
    have cross : ∀ z ∈ P, ∀ w ∈ S, w ∉ P → T.Adj z w → z=x ∧ w=y :=
      fun _ h _ j k a => (cut yx).cross (mem_inter.mp h).2 (fun m => k (mem_inter.mpr ⟨j,m⟩)) a
    have zero := addPiece ok' he eu eq P ps dis (fun z h w j k a => (cross z h w j k a).2.symm ▸ ye) l cl lu (by
      intro w hw z hz
      have e := fun a => cross z hz w (es hw) (disjoint_left.mp dis hw) a
      constructor
      · intro a
        obtain ⟨rfl,rfl⟩ := e (ori.edge a).symm
        exact (ori.no xy a).elim
      · intro a
        obtain ⟨rfl,rfl⟩ := e (ori.edge a)
        exact (mem_filter.mp (mem_sdiff.mp (root (mem_image_of_mem _ (mem_singleton_self _)))).1).2)
    have inc : F ⊆ E ∪ P := by
      intro i hi
      by_cases m : i ∈ P
      · exact mem_union_right _ m
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,m⟩)
    have same := eq_of_subset_of_card_le inc zero
    exact (xf (same.symm ▸ (show x ∈ E ∪ P from mem_union_right _ xp))).elim
  · let P := S \ F
    have ps : P ⊆ S := sdiff_subset
    have sz := card_sdiff_of_subset fs
    have le := card_le_card fs
    have no : ∀ z ∈ F, ∀ w ∈ P, ¬T.Adj z w :=
      fun z i w j a => link ⟨z,i,w,ps j,(mem_sdiff.mp j).2,a⟩
    obtain ⟨l,cl,lu⟩ := ih P _ (lt_of_le_of_lt (card_le_card ps) small)
      (tour.restrict (show U \ F.image f ⊆ U from sdiff_subset)) (by unfold P;omega)
      (fun h => card_pos.mp (by unfold P at h;omega))
    have zero := addPiece (mem_filter.mp hF).2 hf fu eq P ps (disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 i)
      (fun z j w h k _ => by by_contra m; exact k (mem_sdiff.mpr ⟨h,m⟩)) l cl lu
      (fun z i w j => ⟨fun a => (no z i w j (ori.edge a)).elim,
      fun a => (no z i w j (ori.edge a).symm).elim⟩)
    rw [show F ∪ P = S by unfold P; exact union_sdiff_of_subset fs] at zero
    have same := eq_of_subset_of_card_le fs (by omega)
    rw [←same]
    exact ⟨f,hf,fu,eq⟩
end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S : Finset W} {top : W} {U A : Finset V}

def Cap (n : ℕ) (D : W → W → Prop) (R : V → V → Prop)
    (B : W → W → Finset W) (S : Finset W) (top : W) (e : ℕ) : Prop :=
  ∀ y ∈ reach D S top, ∀ x ∈ S, x ∉ reach D S top → D x y →
    Quota n D R (S ∩ B y x) {x} e

omit [Fintype W] in
theorem elementaryCap (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (small : S.card < n) (v : W) :
    Cap n D R B S v (S.card - (reach D S v).card - 2) := by
  intro y hy x hx nx xy
  have h := reach_away cut ori xy hy nx
  have dis : Disjoint (reach D S v) (S ∩ B y x) := h.mono_right inter_subset_right
  have le := (card_union_of_disjoint dis).symm.le.trans
    (card_le_card (union_subset reach_subset inter_subset_left))
  have root : ({x} : Finset W) ⊆ S ∩ B y x :=
    singleton_subset_iff.mpr (mem_inter.mpr ⟨hx,(cut (ori.edge xy).symm).inside⟩)
  intro U A tour sub big many
  exact ih.elementary (by omega) root U A tour sub big (by omega)

def ready (R : V → V → Prop) [DecidableRel R] (U A : Finset V) (b e : ℕ) :=
  A.filter fun z => b+e ≤ (wins (flip R) U z).card+1

theorem plantReach [DecidableRel R] (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (small : S.card < n) (base : top ∈ S)
    (tour : Tournament R U) (sub : A ⊆ U) (big : n + S.card ≤ U.card+2)
    {e : ℕ} (cap : Cap n D R B S top e)
    (many : (reach D S top).card + (outLeaves D (reach D S top)).card ≤
      (ready R U A S.card e).card + 1)
    (pos : (ready R U A S.card e).Nonempty) :
    Roots D R S {top} U A := by
  have inc : ready R U A S.card e ⊆ A := filter_subset _ _
  have dir : ∀ ⦃u v⦄, D u v → T.Adj u v ∧ ¬D v u := fun _ _ a => ⟨ori.edge a,ori.no a⟩
  obtain ⟨g,cg,good⟩ := Outward.dross_havet tree dir (reach_outward base)
    (tour.restrict (inc.trans sub)) pos many
  obtain ⟨f,hf,fu,eq⟩ := restore ori cut ih small tour big cg (good.trans (inc.trans sub))
    reach_subset (fun _ h _ j => reach_step h j) (by
      intro y hy x hx nx xy
      exact ⟨reach_away cut ori xy hy nx,e,cap y hy x hx nx xy,
        (mem_filter.mp (good (mem_image_of_mem _ hy))).2⟩)
  refine ⟨f,hf,fu,?_⟩
  rw [image_singleton,eq top (reach_root base)]
  exact singleton_subset_iff.mpr (inc (good (mem_image_of_mem _ (reach_root base))))

omit [DecidableEq W] in
theorem terminal_pos (ori : Arcs T D) (tree : T.IsTree) (cut : Branches T B)
    (base : top ∈ S) : 0 < (outLeaves D (reach D S top)).card := by
  classical
  by_contra! empty
  have next (x) (hx : x ∈ reach D S top) : ∃ y ∈ reach D S top, D x y := by
    by_contra e
    exact (not_lt_of_ge empty) (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,e⟩⟩)
  obtain ⟨u,hu,tu⟩ := next top (reach_root base)
  have smaller : ∀ k : ℕ, ∀ x y, x ∈ reach D S top → y ∈ reach D S top → D x y →
      (B x y).card ≤ k → False := by
    intro k
    induction k with
    | zero =>
      intro x y _ _ xy le
      have h := card_pos.mpr (show (B x y).Nonempty from ⟨_,(cut (ori.edge xy)).inside⟩)
      omega
    | succ k ih =>
      intro x y _ hy xy le
      obtain ⟨z,hz,yz⟩ := next y hy
      have ne : z ≠ x := by rintro rfl;exact ori.no xy yz
      have lt := card_lt_card (child_smaller tree cut (ori.edge xy) (ori.edge yz) ne)
      exact ih y z hy hz yz (by omega)
  exact smaller _ top u (reach_root base) hu tu le_rfl

theorem quota_of_caps (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (small : S.card < n) (base : top ∈ S)
    {e f : ℕ} (plus : Cap n D R B S top e) (minus : Cap n (flip D) (flip R) B S top f)
    (budget : S.card+e+f ≤ n) :
    Quota n D R S {top} (reachQuota D S top) := by
  classical
  intro U A tour sub big many
  let L := ready R U A S.card e
  let H := ready (flip R) U A S.card f
  have cover : A ⊆ L ∪ H := by
    intro z hz
    have sum := tour.degrees (sub hz)
    apply mem_union.mpr
    by_cases h : S.card+e ≤ (wins (flip R) U z).card+1
    · exact Or.inl (mem_filter.mpr ⟨hz,h⟩)
    · have aux : S.card+f ≤ (wins R U z).card+1 := by omega
      exact Or.inr (mem_filter.mpr ⟨hz,aux⟩)
  have h := (card_le_card cover).trans (card_union_le _ _)
  have out := terminal_pos ori tree cut base
  have inn := terminal_pos ori.reverse tree cut base
  have op := card_pos.mpr (show (reach D S top).Nonempty from ⟨top,reach_root base⟩)
  have ip := card_pos.mpr (show (reach (flip D) S top).Nonempty from ⟨top,reach_root base⟩)
  have eq := card_union_add_card_inter (reach D S top) (reach (flip D) S top)
  rw [reaches_meet tree cut ori base,card_singleton] at eq
  have un := card_le_card (show reach D S top ∪ reach (flip D) S top ⊆ S from union_subset reach_subset reach_subset)
  have diff := card_sdiff_of_subset (show reach D S top ∪ reach (flip D) S top ⊆ S from
    union_subset reach_subset reach_subset)
  unfold reachQuota missed at many
  have cd : (missed D S top).card = S.card - (reach D S top ∪ reach (flip D) S top).card := by
    unfold missed
    convert diff using 1
    congr!
  unfold missed at cd
  by_cases a : (reach D S top).card + (outLeaves D (reach D S top)).card ≤ L.card+1
  · exact plantReach tree ori cut ih small base tour sub big plus a
      (show L.Nonempty from card_pos.mp (by omega))
  have b : (reach (flip D) S top).card + (outLeaves (flip D) (reach (flip D) S top)).card
      ≤ H.card+1 := by omega
  obtain ⟨g,hg,u,m⟩ := plantReach tree ori.reverse cut ih.reverse small base tour.reverse sub
    big minus b (show H.Nonempty from card_pos.mp (by omega))
  exact ⟨g,hg.reverse,u,m⟩

theorem quota_of_missed (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n)
    (count : 2*S.card+(missed D S top).card ≤ n+5) :
    Quota n D R S {top} (reachQuota D S top) := by
  have pos := card_pos.mpr (show S.Nonempty from ⟨top,base⟩)
  have small : S.card < n := by omega
  apply quota_of_caps tree ori cut ih small base
    (elementaryCap ori cut ih small top) (elementaryCap ori.reverse cut ih.reverse small top)
  have eq := card_union_add_card_inter (reach D S top) (reach (flip D) S top)
  rw [reaches_meet tree cut ori base,card_singleton] at eq
  have un := card_le_card (show reach D S top ∪ reach (flip D) S top ⊆ S from union_subset reach_subset reach_subset)
  have diff := card_sdiff_of_subset (show reach D S top ∪ reach (flip D) S top ⊆ S from
    union_subset reach_subset reach_subset)
  unfold missed at count
  have cd : (missed D S top).card = S.card - (reach D S top ∪ reach (flip D) S top).card := by
    unfold missed
    convert diff using 1
    congr!
  unfold missed at cd
  omega

end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}
noncomputable def neg (D : W → W → Prop) (S : Finset W) (v : W) :=
  S.filter fun x => x ≠ v ∧ (¬∃ y ∈ S, D y x) ∧
    ∀ a ∈ S, ∀ b ∈ S, D x a → D x b → a = b

theorem placeNeg [DecidableRel R] (ori : Arcs T D)
    (tour : Tournament R U) (sub : A ⊆ U) (base : top ∈ S)
    (deg : ∀ z ∈ A, S.card ≤ (wins (flip R) U z).card+1)
    (ih : Smaller n D R) (small : S.card < n)
    (en : 2*S.card ≤ A.card + 2*(neg D S top).card + 2)
    (pos : 0 < A.card) (big : S.card ≤ U.card) :
    Roots D R S {top} U A := by
  classical
  let C := S \ neg D S top
  have tc : top ∈ C := mem_sdiff.mpr ⟨base,fun m => (mem_filter.mp m).2.1 rfl⟩
  have count : C.card = S.card - (neg D S top).card := card_sdiff_of_subset (filter_subset _ _)
  obtain ⟨g,cg,ga⟩ := ih C A (by omega) (tour.restrict sub) (by omega) (fun _ => card_pos.mp pos)
  let ok := fun F : Finset W => C ⊆ F ∧ ∃ f, CopyOn D R F f ∧ F.image f ⊆ U ∧ C.image f ⊆ A
  have start : ok C := ⟨Subset.rfl,g,cg,ga.trans sub,ga⟩
  obtain ⟨F,hF,maxF⟩ := exists_max_image ((S.powerset).filter ok) card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,start⟩⟩
  obtain ⟨fs,cf,f,hf,fu,fa⟩ := mem_filter.mp hF
  rw [mem_powerset] at fs
  by_cases eq : F=S
  · subst F
    exact ⟨f,hf,fu,(image_mono f (singleton_subset_iff.mpr tc)).trans fa⟩
  obtain ⟨x,xs,xf⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have sz := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have nx : x ∈ neg D S top := by by_contra h;exact xf (cf (mem_sdiff.mpr ⟨xs,h⟩))
  obtain ⟨_,_,src,uniq⟩ := mem_filter.mp nx
  have choice : ∃ v ∈ U, v ∉ F.image f ∧ ∀ y ∈ F, D x y → R v (f y) := by
    by_cases e : ∃ y ∈ F, D x y
    · obtain ⟨y,yf,xy⟩ := e
      have yc : y ∈ C := mem_sdiff.mpr ⟨fs yf,fun h => (mem_filter.mp h).2.2.1 ⟨x,xs,xy⟩⟩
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
    · rwa [image_congr (fun z hz => lf z (cf hz))]
  have h := maxF _ (mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset fs (singleton_subset_iff.mpr xs)),good⟩)
  rw [card_union_of_disjoint (by simpa using xf),card_singleton] at h
  omega

theorem quota_of_neg (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n)
    (en : S.card + (reach (flip D) S top).card +
       (outLeaves (flip D) (reach (flip D) S top)).card ≤
       2*(neg D S top).card + 4 + reachQuota D S top) :
    Quota n D R S {top} (reachQuota D S top) := by
  classical
  intro U A tour sub big many
  let I := reach (flip D) S top
  let e := S.card-I.card-2
  let H := ready (flip R) U A S.card e
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  have ip : 0 < I.card := card_pos.mpr ⟨_,reach_root base⟩
  have lp : 0 < (outLeaves (flip D) I).card := terminal_pos ori.reverse tree cut base
  have small : S.card < n := by omega
  by_cases a : I.card + (outLeaves (flip D) I).card ≤ H.card+1
  · obtain ⟨g,hg,u,m⟩ := plantReach tree ori.reverse cut ih.reverse small base tour.reverse sub
      big (elementaryCap ori.reverse cut ih.reverse small top) a
      (show H.Nonempty from card_pos.mp (by omega))
    exact ⟨g,hg.reverse,u,m⟩
  have hs : H ⊆ A := filter_subset _ _
  have co := card_sdiff_of_subset hs
  have good : ∀ z ∈ A \ H, S.card ≤ (wins (flip R) U z).card+1 := by
    intro z hz
    obtain ⟨za,nh⟩ := mem_sdiff.mp hz
    have l : ¬ S.card+e ≤ (wins R U z).card+1 := fun p => nh (mem_filter.mpr ⟨za,p⟩)
    have sum := tour.degrees (sub za)
    unfold e at l
    omega
  change S.card + I.card + (outLeaves (flip D) I).card ≤ _ at en
  have np : 0 < (A \ H).card := by
    by_contra! no
    have le := card_le_card (show I ⊆ S from reach_subset)
    have ll := card_le_card (show outLeaves (flip D) I ⊆ I from outLeaves_subset)
    have ha : A ⊆ H := by
      intro z hz
      by_contra nh
      exact (not_lt_of_ge no) (card_pos.mpr ⟨z,mem_sdiff.mpr ⟨hz,nh⟩⟩)
    have cap : Cap n (flip D) (flip R) B S top e := elementaryCap ori.reverse cut ih.reverse small top
    have leNeg : (neg D S top).card ≤ S.card :=
      card_le_card (filter_subset _ _)
    have low : S.card ≤ I.card + (outLeaves (flip D) I).card - 2 := by omega
    have lob := card_le_card (show outLeaves D (reach D S top) ⊆ reach D S top from outLeaves_subset)
    have pob := terminal_pos ori tree cut base
    have eq := card_union_add_card_inter (reach D S top) I
    rw [reaches_meet tree cut ori base,card_singleton] at eq
    have diff := card_sdiff_of_subset (show reach D S top ∪ I ⊆ S from union_subset reach_subset reach_subset)
    have cd : (missed D S top).card = S.card - (reach D S top ∪ I).card := by
      unfold missed
      convert diff using 1
      congr!
    unfold reachQuota at many
    dsimp [I] at *
    omega
  obtain ⟨g,hg,u,m⟩ := placeNeg ori tour (sdiff_subset.trans sub) base good ih small
    (by omega) np (by omega)
  exact ⟨g,hg,u,m.trans sdiff_subset⟩

theorem quota_of_source (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n)
    (src : ∀ y ∈ S, ¬ D y top)
    (en : S.card ≤ 2*(neg D S top).card + 2) :
    Quota n D R S {top} (reachQuota D S top) := by
  have h : reach (flip D) S top ⊆ ({top} : Finset W) := by
    intro x hx
    exact reach_induction (P := fun x => x ∈ ({top} : Finset W)) (mem_singleton_self _)
      (fun y z _ hz d hy => by rw [mem_singleton] at hy;subst y;exact (src z (reach_subset hz) d).elim) hx
  have a := card_le_card h
  rw [card_singleton] at a
  have l := card_le_card (show outLeaves (flip D) (reach (flip D) S top) ⊆ reach (flip D) S top from outLeaves_subset)
  exact quota_of_neg tree ori cut ih base half (by omega)
end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}
omit [Fintype W] [DecidableEq W] in
theorem missed_sub : missed D S top ⊆ S := sdiff_subset

theorem short_side (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n)
    (range : 3*S.card ≤ n+8)
    (o : (reach D S top).card ≤ 2) (i : (reach (flip D) S top).card = 1) :
    Quota n D R S {top} (reachQuota D S top) := by
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  classical
  have small : S.card < n := by omega
  have ri : reach (flip D) S top = {top} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (reach_root base)) (by rw [card_singleton,i])).symm
  have src : ∀ y ∈ S, ¬D y top := by
    intro y hy d
    have h : y ∈ reach (flip D) S top := reach_step (reach_root base) hy d
    rw [ri,mem_singleton] at h
    subst y;exact ori.irr _ d
  by_cases en : S.card ≤ 2*(neg D S top).card+2
  · exact quota_of_source tree ori cut ih base half src en
  by_cases tiny : S.card ≤ 7
  · by_cases a : (reach D S top).card = 1
    · have plus : Cap n D R B S top 0 := by
        intro y hy x hx _ xy
        have e : reach D S top = {top} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr (reach_root base)) (by rw [card_singleton,a])).symm
        rw [e,mem_singleton] at hy
        subst y;exact (src x hx xy).elim
      exact quota_of_caps tree ori cut ih small base plus
        (elementaryCap ori.reverse cut ih.reverse small top) (by omega)
    have op := card_pos.mpr (show (reach D S top).Nonempty from ⟨_,reach_root base⟩)
    exact quota_of_caps tree ori cut ih small base (elementaryCap ori cut ih small top)
      (elementaryCap ori.reverse cut ih.reverse small top) (by omega)
  have minus : Cap n (flip D) (flip R) B S top (S.card-4) := by
    intro y hy x hx nx xy
    rw [ri,mem_singleton] at hy
    subst y
    change D top x at xy
    have xt := (ori.edge xy).ne.symm
    let X := S ∩ B top x
    have c := cut (ori.edge xy)
    have xx : x ∈ X := mem_inter.mpr ⟨hx,c.inside⟩
    have sub : X ⊆ S.erase top := fun z hz => mem_erase.mpr
      ⟨by rintro rfl;exact c.outside (mem_inter.mp hz).2,(mem_inter.mp hz).1⟩
    have sz := card_le_card sub
    rw [card_erase_of_mem base] at sz
    have m := card_le_card (show missed D X x ⊆ X from missed_sub)
    have q := quota_of_missed tree ori cut ih xx (by omega) (by omega)
    have ro : reach D S top = insert x {top} := by
      refine (eq_of_subset_of_card_le (insert_subset (reach_step (reach_root base) hx xy)
        (singleton_subset_iff.mpr (reach_root base))) ?_).symm
      simpa [xt] using o
    have sx : ∀ z ∈ X, ¬D x z := by
      intro z hz xz
      have l := reach_step (reach_step (reach_root base) hx xy) (mem_inter.mp hz).1 xz
      rw [ro,mem_insert,mem_singleton] at l
      rcases l with rfl|rfl
      · exact ori.irr _ xz
      · exact ori.no xy xz
    have ou : reach D X x ⊆ ({x} : Finset W) := by
      intro z hz
      exact reach_induction (P := fun z => z ∈ ({x} : Finset W)) (mem_singleton_self _)
        (fun u v _ hv d hu => by rw [mem_singleton] at hu;subst u;exact (sx v (reach_subset hv) d).elim) hz
    have ol := card_le_card (outLeaves_subset.trans ou : outLeaves D (reach D X x) ⊆ _)
    rw [card_singleton] at ol
    let L := outLeaves (flip D) (reach (flip D) X x)
    have ls : L ⊆ X := outLeaves_subset.trans reach_subset
    have bound : L.card ≤ S.card - 3 := by
      by_contra large
      have xl : x ∉ L := by
        intro l
        have a := (outLeaves_reach (D := flip D) (reach_root xx)).mp l
        have b : reach (flip D) X x ⊆ ({x} : Finset W) := by
          intro z hz
          exact reach_induction (P := fun z => z ∈ ({x} : Finset W)) (mem_singleton_self _)
            (fun u v _ hv d hu => by rw [mem_singleton] at hu;subst u;exact (a ⟨v,reach_subset hv,d⟩).elim) hz
        have le := card_le_card (show L ⊆ {x} from outLeaves_subset.trans b)
        rw [card_singleton] at le
        omega
      have eq : L = X.erase x := eq_of_subset_of_card_le
        (fun z hz => mem_erase.mpr ⟨by rintro rfl;exact xl hz,ls hz⟩)
        (by rw [card_erase_of_mem xx];omega)
      have le : L ⊆ neg D S top := by
        intro z hz
        have zX := ls hz
        have ne : z ≠ x := by rintro rfl;exact xl hz
        have nb (w) (hw : w ∈ S) (d : T.Adj z w) : w ∈ X := by
          refine mem_inter.mpr ⟨hw,?_⟩
          by_contra out
          exact ne (c.cross (mem_inter.mp zX).2 out d).1
        have single (w) (hw : w ∈ S) (d : D z w) : w=x := by
          by_contra neq
          have wl : w ∈ L := eq.symm ▸ mem_erase.mpr ⟨neq,nb w hw (ori.edge d)⟩
          exact (outLeaves_reach (D := flip D) (outLeaves_subset wl)).mp wl ⟨z,zX,d⟩
        exact mem_filter.mpr ⟨(mem_inter.mp zX).1,(mem_erase.mp (sub zX)).1,
          fun ⟨w,hw,d⟩ => (outLeaves_reach (D := flip D) (outLeaves_subset hz)).mp hz
            ⟨w,nb w hw (ori.edge d).symm,d⟩,
          fun a ha b hb da db => (single a ha da).trans (single b hb db).symm⟩
      have l := card_le_card le
      omega
    have val : reachQuota D X x ≤ S.card - 4 := by
      unfold reachQuota
      unfold L at bound
      omega
    intro U A tour sub big many
    exact q.reverse U A tour sub big (by change X.card + _ ≤ _ at many;omega)
  by_cases a : (reach D S top).card < 2
  · have plus : Cap n D R B S top 0 := by
      intro y hy x hx _ xy
      have e : reach D S top = {top} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr (reach_root base)) (by rw [card_singleton];omega)).symm
      rw [e,mem_singleton] at hy
      subst y;exact (src x hx xy).elim
    exact quota_of_caps tree ori cut ih small base plus minus (by omega)
  exact quota_of_caps tree ori cut ih small base (elementaryCap ori cut ih small top) minus (by omega)

theorem quota_range (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n)
    (range : 3*S.card ≤ n+8) :
    Quota n D R S {top} (reachQuota D S top) := by
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  have op := card_pos.mpr (show (reach D S top).Nonempty from ⟨_,reach_root base⟩)
  have ip := card_pos.mpr (show (reach (flip D) S top).Nonempty from ⟨_,reach_root base⟩)
  by_cases a : 4 ≤ (reach D S top).card + (reach (flip D) S top).card
  · have small : S.card < n := by omega
    exact quota_of_caps tree ori cut ih small base (elementaryCap ori cut ih small top)
      (elementaryCap ori.reverse cut ih.reverse small top) (by omega)
  by_cases b : (reach (flip D) S top).card = 1
  · exact short_side tree ori cut ih base half range (by omega) b
  have h := short_side tree ori.reverse cut ih.reverse base half range (by omega)
    (show (reach D S top).card = 1 by omega)
  rw [reachQuota_reverse] at h
  exact h.reverse
end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}

noncomputable def spanR (D : W → W → Prop) (S : Finset W) (v : W) :=
  reach D S v ∪ reach (flip D) S v
omit [Fintype W] in
theorem span_sub : spanR D S top ⊆ S := union_subset reach_subset reach_subset

theorem span_bound (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (base : top ∈ S) :
    reachQuota D S top ≤ (spanR D S top).card := by
  have eq := card_union_add_card_inter (reach D S top) (reach (flip D) S top)
  rw [reaches_meet tree cut ori base,card_singleton] at eq
  have a := card_le_card (show outLeaves D (reach D S top) ⊆ reach D S top from outLeaves_subset)
  have b := card_le_card (show outLeaves (flip D) (reach (flip D) S top) ⊆ reach (flip D) S top from outLeaves_subset)
  unfold spanR reachQuota
  omega

structure Gate (D : W → W → Prop) (S : Finset W) (v y u : W) : Prop where
  parent : y ∈ reach (flip D) S v
  mem : u ∈ S
  outside : u ∉ reach (flip D) S v
  edge : D y u

variable {y u z w : W}
omit [Fintype W] in
theorem Gate.avoid (g : Gate D S top y u) (ori : Arcs T D) (cut : Branches T B) :
    Disjoint (reach (flip D) S top) (B y u) :=
  reach_away cut ori.reverse g.edge g.parent g.outside

theorem Gate.enter (g : Gate D S top y u) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S)
    (zo : z ∈ reach D S top) (zx : z ∈ B y u) :
    y = top ∧ z ∈ reach D (S ∩ B y u) u := by
  have start := disjoint_left.mp (g.avoid ori cut) (reach_root base)
  have c := cut (ori.edge g.edge)
  revert zx
  apply reach_induction (P := fun t => t ∈ B y u → y = top ∧ t ∈ reach D (S ∩ B y u) u)
    (fun h => (start h).elim) _ zo
  intro a b ha hb d ih bx
  have bx' := mem_inter.mpr ⟨reach_subset hb,bx⟩
  by_cases ax : a ∈ B y u
  · exact ⟨(ih ax).1,reach_step (ih ax).2 bx' d⟩
  obtain ⟨rfl,rfl⟩ := c.cross bx ax (ori.edge d).symm
  have t := mem_inter.mpr ⟨ha,g.parent⟩
  rw [reaches_meet tree cut ori base,mem_singleton] at t
  exact ⟨t,reach_root bx'⟩

theorem Gate.nested (g : Gate D S top y u) (h : Gate (flip D) S top z w)
    (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B) (base : top ∈ S)
    {t : W} (tx : t ∈ spanR D (S ∩ B y u) u) (ty : t ∈ B z w)
    (zx : z ∈ B y u) : y=top ∧ z=u := by
  obtain ⟨eq,zo⟩ := g.enter tree ori cut base h.parent zx
  have c := cut (ori.edge g.edge)
  have ux := mem_inter.mpr ⟨g.mem,c.inside⟩
  have uo : u ∈ reach D S top := reach_step (eq.symm ▸ reach_root base) g.mem g.edge
  have away : Disjoint (reach D S top) (B z w) := h.avoid ori.reverse cut
  rcases mem_union.mp tx with a|a
  · have to' : t ∈ reach D S top := reach_induction (P := fun l => l ∈ reach D S top)
      uo (fun _ _ _ hl d p => reach_step p (mem_inter.mp (reach_subset hl)).1 d) a
    exact (disjoint_left.mp away to' ty).elim
  have zi : z ∈ reach (flip D) (S ∩ B y u) u := by
    by_contra bad
    apply disjoint_left.mp (show Disjoint (reach (flip D) (S ∩ B y u) u) (B z w) from ?_) a ty
    apply Finset.disjoint_left.mpr
    intro l hl
    apply reach_induction (P := fun k => k ∉ B z w) (disjoint_left.mp away uo) _ hl
    intro i j hi _ d ih jl
    have e := ((cut (ori.edge h.edge).symm).cross jl ih (ori.edge d)).2
    exact bad (e ▸ hi)
  have m := mem_inter.mpr ⟨zo,zi⟩
  rw [reaches_meet tree cut ori ux,mem_singleton] at m
  exact ⟨eq,m⟩

theorem fork_at_root (g : Gate D S top y u) (h : Gate (flip D) S top z w)
    (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B) (base : top ∈ S)
    (large : S.card < reachQuota D (S ∩ B y u) u + reachQuota (flip D) (S ∩ B z w) w) :
    (y=top ∧ z=u) ∨ (z=top ∧ y=w) := by
  have c := cut (ori.edge g.edge)
  have d := cut (ori.edge h.edge).symm
  have a := span_bound tree ori cut (mem_inter.mpr ⟨g.mem,c.inside⟩)
  have b := span_bound tree ori.reverse cut (mem_inter.mpr ⟨h.mem,d.inside⟩)
  obtain ⟨t,tx,ty⟩ : ∃ t ∈ spanR D (S ∩ B y u) u, t ∈ spanR (flip D) (S ∩ B z w) w := by
    by_contra! dis
    have le := card_le_card (union_subset
      (show spanR D (S ∩ B y u) u ⊆ S from span_sub.trans inter_subset_left)
      (show spanR (flip D) (S ∩ B z w) w ⊆ S from span_sub.trans inter_subset_left))
    rw [card_union_of_disjoint (disjoint_left.mpr dis)] at le
    omega
  have x := (mem_inter.mp (span_sub tx)).2
  have l := (mem_inter.mp (span_sub ty)).2
  by_cases zx : z ∈ B y u
  · exact Or.inl (g.nested h tree ori cut base tx l zx)
  by_cases yl : y ∈ B z w
  · exact Or.inr (h.nested g tree ori.reverse cut base ty x yl)
  have no : ¬ (t ∈ B y u ∧ t ∈ B z w) := by
    apply propagate tree (P:=fun k => ¬(k ∈ B y u ∧ k ∈ B z w))
      (a:=y) (fun m => c.outside m.1) _ t
    intro i j ne adj m
    by_cases ix : i ∈ B y u
    · have il : i ∉ B z w := fun e => ne ⟨ix,e⟩
      exact zx ((d.cross m.2 il adj.symm).2 ▸ ix)
    obtain ⟨ju,iy⟩ := c.cross m.1 ix adj.symm
    have il : i ∉ B z w := iy.symm ▸ yl
    obtain ⟨jw,iz⟩ := d.cross m.2 il adj.symm
    have yw : y=z := iy.symm.trans iz
    have uw : u=w := ju.symm.trans jw
    apply ori.no g.edge;rw [yw,uw];exact h.edge
  exact (no ⟨x,l⟩).elim
end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}

def Peak (D : W → W → Prop) (B : W → W → Finset W) (S : Finset W) (v : W) (p : ℕ) :=
  ∀ y u, Gate D S v y u → reachQuota D (S ∩ B y u) u ≤ p

theorem peak_exists (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (S : Finset W) (v : W) :
    ∃ p ≤ S.card, Peak D B S v p ∧
      (p=0 ∨ ∃ y u, Gate D S v y u ∧ p=reachQuota D (S ∩ B y u) u) := by
  classical
  let F := (univ : Finset (W × W)).filter fun t => Gate D S v t.1 t.2
  let f := fun t : W × W => reachQuota D (S ∩ B t.1 t.2) t.2
  by_cases n : F.Nonempty
  · obtain ⟨⟨y,u⟩,m,maxi⟩ := exists_max_image F f n
    have g : Gate D S v y u := (mem_filter.mp m).2
    refine ⟨f (y,u),?_,fun i j h => maxi (i,j) (mem_filter.mpr ⟨mem_univ _,h⟩),Or.inr ⟨y,u,g,rfl⟩⟩
    exact (span_bound tree ori cut (mem_inter.mpr ⟨g.mem,(cut (ori.edge g.edge)).inside⟩)).trans
      (card_le_card (span_sub.trans inter_subset_left))
  exact ⟨0,Nat.zero_le _,fun i j h => (n ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩⟩).elim,Or.inl rfl⟩

def Prior (n : ℕ) (D : W → W → Prop) (R : V → V → Prop) (S : Finset W) :=
  ∀ X : Finset W, X.card < S.card → ∀ x ∈ X, Quota n D R X {x} (reachQuota D X x)

omit [DecidableEq W] [Fintype W] in
theorem Prior.rev (h : Prior n D R S) : Prior n (flip D) (flip R) S := by
  intro X lt x hx
  rw [reachQuota_reverse]
  exact (h X lt x hx).reverse

omit [Fintype W] in
theorem Peak.cap {p : ℕ} (h : Peak D B S top p) (ori : Arcs T D) (cut : Branches T B)
    (base : top ∈ S) (prior : Prior n D R S) : Cap n (flip D) (flip R) B S top p := by
  intro y hy u hu nu uy
  have g : Gate D S top y u := ⟨hy,hu,nu,uy⟩
  have lt : (S ∩ B y u).card < S.card := by
    apply card_lt_card
    exact ⟨inter_subset_left,fun sub => disjoint_left.mp (g.avoid ori cut)
      (reach_root base) (mem_inter.mp (sub base)).2⟩
  have q := prior _ lt u (mem_inter.mpr ⟨hu,(cut (ori.edge g.edge)).inside⟩)
  have le := h y u g
  intro U A tour sub big many
  exact q.reverse U A tour sub big (by omega)

structure Hard (n : ℕ) (D : W → W → Prop) (B : W → W → Finset W)
    (S : Finset W) (v u w : W) (p q : ℕ) : Prop where
  first : Gate D S v v u
  second : Gate (flip D) S v u w
  left : Peak D B S v p
  right : Peak (flip D) B S v q
  eqp : p = reachQuota D (S ∩ B v u) u
  eqq : q = reachQuota (flip D) (S ∩ B u w) w
  over : n < S.card+p+q
  beyond : n+8 < 3*S.card
  missedMany : n+5 < 2*S.card+(missed D S v).card
  scarce : 2*(neg D S v).card + 4 + reachQuota D S v <
    S.card + (reach (flip D) S v).card + (outLeaves (flip D) (reach (flip D) S v)).card

def Finish (n : ℕ) (D : W → W → Prop) (R : V → V → Prop) (B : W → W → Finset W) :=
  ∀ (S : Finset W) (v u w : W) (p q : ℕ), v ∈ S → 2*S.card ≤ n → Prior n D R S →
    Hard n D B S v u w p q → Quota n D R S {v} (reachQuota D S v)

theorem close_side (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n)
    (prior : Prior n D R S) (fin : Finish n D R B) {u w : W} {p q : ℕ}
    (g : Gate D S top top u) (h : Gate (flip D) S top u w)
    (a : Peak D B S top p) (b : Peak (flip D) B S top q)
    (x : p = reachQuota D (S ∩ B top u) u) (y : q = reachQuota (flip D) (S ∩ B u w) w)
    (over : n < S.card+p+q) :
    Quota n D R S {top} (reachQuota D S top) := by
  by_cases r : 3*S.card ≤ n+8
  · exact quota_range tree ori cut ih base half r
  by_cases m : 2*S.card+(missed D S top).card ≤ n+5
  · exact quota_of_missed tree ori cut ih base half m
  by_cases l : S.card + (reach (flip D) S top).card +
       (outLeaves (flip D) (reach (flip D) S top)).card ≤
       2*(neg D S top).card + 4 + reachQuota D S top
  · exact quota_of_neg tree ori cut ih base half l
  exact fin S top u w p q base half prior ⟨g,h,a,b,x,y,over,by omega,by omega,by omega⟩

theorem reduce_quota (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (fin : Finish n D R B) (rev : Finish n (flip D) (flip R) B)
    (base : top ∈ S) (half : 2*S.card ≤ n) :
    Quota n D R S {top} (reachQuota D S top) := by
  classical
  suffices aux : ∀ k : ℕ, ∀ X : Finset W, X.card = k → 2*k ≤ n → ∀ v ∈ X,
      Quota n D R X {v} (reachQuota D X v) from aux _ S rfl half top base
  intro k
  induction k using Nat.strong_induction_on with
  | h k ind =>
    intro X sz bound v hv
    have prior : Prior n D R X := fun Z lt => ind Z.card (by omega) Z rfl (by omega)
    obtain ⟨p,lp,a,ma⟩ := peak_exists tree ori cut X v
    obtain ⟨q,lq,b,mb⟩ := peak_exists tree ori.reverse cut X v
    have pos := card_pos.mpr (show X.Nonempty from ⟨_,hv⟩)
    by_cases budget : X.card+p+q ≤ n
    · exact quota_of_caps tree ori cut ih (by omega) hv (b.cap ori.reverse cut hv prior.rev)
        (a.cap ori cut hv prior) (by omega)
    obtain h|⟨y,u,g,x⟩ := ma
    · omega
    obtain h|⟨z,w,h,l⟩ := mb
    · omega
    rcases fork_at_root g h tree ori cut hv (by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact close_side tree ori cut ih hv (by omega) prior fin g h a b x l (by omega)
    · have t := close_side tree ori.reverse cut ih.reverse hv (by omega) prior.rev rev h g b a l x (by omega)
      rw [reachQuota_reverse] at t
      exact t.reverse

theorem Hard.light {u w z r : W} {p q : ℕ}
    (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n)
    (g : Gate (flip D) S top z r) (ne : z ≠ u) :
    S.card + p + reachQuota (flip D) (S ∩ B z r) r ≤ n := by
  by_contra hi
  rw [a.eqp] at hi
  rcases fork_at_root a.first g tree ori cut base (by omega) with ⟨_,e⟩|⟨_,e⟩
  · exact ne e
  · exact g.outside (e ▸ reach_root base)

theorem Hard.restore_off {u w : W} {p q : ℕ}
    (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n) (prior : Prior n D R S)
    [DecidableRel R] (ih : Smaller n D R) (tour : Tournament R U) (big : n+S.card ≤ U.card+2)
    {f : W → V} (cg : CopyOn D R (reach D S top) f) (inside : (reach D S top).image f ⊆ U)
    (deg : ∀ z ∈ reach D S top, z ≠ u → n ≤ (wins (flip R) U (f z)).card+1+p)
    (atU : S.card+q ≤ (wins (flip R) U (f u)).card+1) :
    ∃ l, CopyOn D R S l ∧ S.image l ⊆ U ∧ ∀ y ∈ reach D S top, l y = f y := by
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  apply restore ori cut ih (by omega) tour big cg inside reach_subset (fun _ h _ j => reach_step h j)
  intro z hz r hr nr d
  have g : Gate (flip D) S top z r := ⟨hz,hr,nr,d⟩
  have av := reach_away cut ori d hz nr
  have lt : (S ∩ B z r).card < S.card :=
    card_lt_card ⟨inter_subset_left,fun sub => disjoint_left.mp av (reach_root base) (mem_inter.mp (sub base)).2⟩
  refine ⟨av,_,prior _ lt r (mem_inter.mpr ⟨hr,(cut (ori.edge d).symm).inside⟩),?_⟩
  by_cases e : z=u
  · subst z
    have le := a.right _ _ g
    rw [reachQuota_reverse] at le
    omega
  have le := a.light tree ori cut base half g e
  rw [reachQuota_reverse] at le
  have l := deg z hz e
  omega
end SumnerCut
#print axioms SumnerCut.reaches_meet
#print axioms SumnerCut.reach_away
#print axioms SumnerCut.restore
#print axioms SumnerCut.elementaryCap
#print axioms SumnerCut.plantReach
#print axioms SumnerCut.terminal_pos
#print axioms SumnerCut.quota_of_caps
#print axioms SumnerCut.quota_of_missed
#print axioms SumnerCut.placeNeg
#print axioms SumnerCut.quota_of_neg
#print axioms SumnerCut.quota_of_source
#print axioms SumnerCut.missed_sub
#print axioms SumnerCut.short_side
#print axioms SumnerCut.quota_range
#print axioms SumnerCut.span_sub
#print axioms SumnerCut.span_bound
#print axioms SumnerCut.Gate.avoid
#print axioms SumnerCut.Gate.enter
#print axioms SumnerCut.Gate.nested
#print axioms SumnerCut.fork_at_root
#print axioms SumnerCut.peak_exists
#print axioms SumnerCut.Prior.rev
#print axioms SumnerCut.Peak.cap
#print axioms SumnerCut.close_side
#print axioms SumnerCut.reduce_quota
#print axioms SumnerCut.Hard.light
#print axioms SumnerCut.Hard.restore_off
