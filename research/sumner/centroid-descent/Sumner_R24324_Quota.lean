import Sumner_R24324
/- Sumner R24324, P01.1. Completion of the marked-root quota and marked sink.
Based on section 4 of the manuscript by @neeldhara (d6e5c793951b654737fdea22a83bf0af7453a832).
Requires the companion Sumner_R24324.lean and the same unmodified modules.
Hard.swap plants the outgoing part first. Hard.manyLeaves handles failure of
the swap budget via Hard.count. The final results are reach_lemma and marked_sink.
Smaller is the strong induction hypothesis, NOT a solution of the conjecture. -/
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}
variable {u w : W} {p q : ℕ}
theorem Hard.core (a : Hard n D B S top u w p q) (ori : Arcs T D) (cut : Branches T B)
    (base : top ∈ S) :
    top ∈ reach D S top \ B top u ∧ u ∈ reach D S top ∧
    S ∩ B top u ⊆ S ∧ S ∩ B top u ∪ (reach D S top \ B top u) ⊆ S :=
  ⟨mem_sdiff.mpr ⟨reach_root base,(cut (ori.edge a.first.edge)).outside⟩,
   reach_step (reach_root base) a.first.mem a.first.edge,inter_subset_left,
   union_subset inter_subset_left (sdiff_subset.trans reach_subset)⟩

theorem Hard.extendCore (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n)
    [DecidableRel R] (ih : Smaller n D R) (tour : Tournament R U) (big : n+S.card ≤ U.card+2)
    (ec : C = S ∩ B top u ∪ (reach D S top \ B top u))
    {f : W → V} (cg : CopyOn D R C f) (inside : C.image f ⊆ U)
    (deg : ∀ z ∈ reach D S top \ B top u, n ≤ (wins (flip R) U (f z)).card+1+p)
    (mark : f top ∈ A) :
    Roots D R S {top} U A := by
  subst C
  obtain ⟨ot,_,_,cs⟩ := a.core ori cut base
  have c := cut (ori.edge a.first.edge)
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  have ps := (span_bound tree ori cut (mem_inter.mpr ⟨a.first.mem,c.inside⟩)).trans
    (card_le_card (span_sub.trans (Subset.refl _)))
  rw [←a.eqp] at ps
  have sub := card_le_card cs
  rw [card_union_of_disjoint (show Disjoint (S ∩ B top u) (reach D S top \ B top u)
    from Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 (mem_inter.mp i).2)] at sub
  have step : ∀ z ∈ S ∩ B top u ∪ (reach D S top \ B top u), ∀ x ∈ S,
      x ∉ S ∩ B top u ∪ (reach D S top \ B top u) → T.Adj z x →
      z ∈ reach D S top \ B top u ∧ x ∉ reach D S top ∧ x ∉ B top u := by
    intro z hz x hx nx adj
    have nb : x ∉ B top u := fun h => nx (mem_union_left _ (mem_inter.mpr ⟨hx,h⟩))
    refine ⟨?_,fun h => nx (mem_union_right _ (mem_sdiff.mpr ⟨h,nb⟩)),nb⟩
    rcases mem_union.mp hz with h|h
    · exact (nx ((c.cross (mem_inter.mp h).2 nb adj).2.symm ▸ mem_union_right _ ot)).elim
    exact h
  obtain ⟨l,cl,lu,eq⟩ := restore ori cut ih (by omega) tour big cg inside cs (by
    intro z hz x hx d
    by_contra nx
    obtain ⟨m,k,_⟩ := step z hz x hx nx (ori.edge d)
    exact k (reach_step (mem_sdiff.mp m).1 hx d)) (by
    intro z hz x hx nx d
    obtain ⟨m,k,nb⟩ := step z hz x hx nx (ori.edge d).symm
    have av := reach_away cut ori d (mem_sdiff.mp m).1 k
    have dis : Disjoint (B top u) (B z x) := by
      apply Finset.disjoint_left.mpr
      intro t ht ht'
      apply propagate tree (P := fun r => ¬(r ∈ B top u ∧ r ∈ B z x))
        (a:=top) (fun j => c.outside j.1) _ t ⟨ht,ht'⟩
      intro i j ne adj both
      by_cases io : i ∈ B top u
      · have il : i ∉ B z x := fun e => ne ⟨io,e⟩
        exact (mem_sdiff.mp m).2 (((cut (ori.edge d).symm).cross both.2 il adj.symm).2 ▸ io)
      have e := c.cross both.1 io adj.symm
      have il : i ∉ B z x := e.2.symm ▸ disjoint_left.mp av (reach_root base)
      exact nb (((cut (ori.edge d).symm).cross both.2 il adj.symm).1 ▸ both.1)
    have ds := Finset.disjoint_union_left.mpr
      ⟨dis.mono_left (show S ∩ B top u ⊆ B top u from inter_subset_right),
       av.mono_left (show reach D S top \ B top u ⊆ reach D S top from sdiff_subset)⟩
    have le := card_le_card (union_subset cs (show S ∩ B z x ⊆ S from inter_subset_left))
    rw [card_union_of_disjoint (ds.mono_right inter_subset_right),card_union_of_disjoint
      (show Disjoint (S ∩ B top u) (reach D S top \ B top u)
        from Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 (mem_inter.mp i).2)] at le
    have dd := deg z m
    exact ⟨ds,_,ih.elementary (by omega)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx,(cut (ori.edge d).symm).inside⟩)),by omega⟩)
  refine ⟨l,cl,lu,?_⟩
  rw [image_singleton,eq top (mem_union_right _ ot)]
  exact singleton_subset_iff.mpr mark
theorem keepNeg [DecidableRel R] (ori : Arcs T D)
    (tour : Tournament R U) (sub : A ⊆ U) (base : top ∈ S)
    (deg : ∀ z ∈ A, S.card ≤ (wins (flip R) U z).card+1)
    (ih : Smaller n D R) (small : S.card < n)
    (en : 2*S.card ≤ A.card + 2*(neg D S top).card + 2)
    (pos : 0 < A.card) (big : S.card ≤ U.card) :
    Roots D R S (S \ neg D S top) U A := by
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
    exact ⟨f,hf,fu,fa⟩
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

theorem Hard.split (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n)
    [DecidableRel R] (ih : Smaller n D R) (prior : Prior n D R S)
    (tour : Tournament R U) (sub : A ⊆ U) (big : n+S.card ≤ U.card+2)
    (many : S.card+reachQuota D S top ≤ A.card)
    (alt : ∀ L ⊆ A, (∀ z ∈ L, n ≤ (wins (flip R) U z).card+1+p) →
      (reach D S top).card + (outLeaves D (reach D S top)).card ≤ L.card+1 →
      A.card+2 ≤ L.card+(reach (flip D) S top).card +
        (outLeaves (flip D) (reach (flip D) S top)).card →
      Roots D R S {top} U A) : Roots D R S {top} U A := by
  let I := reach (flip D) S top
  let H := ready (flip R) U A S.card p
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  have ip : 0 < I.card := card_pos.mpr ⟨_,reach_root base⟩
  have lp : 0 < (outLeaves (flip D) I).card := terminal_pos ori.reverse tree cut base
  by_cases good : I.card + (outLeaves (flip D) I).card ≤ H.card+1
  · obtain ⟨g,hg,l,m⟩ := plantReach tree ori.reverse cut ih.reverse (by omega) base tour.reverse
      sub big (a.left.cap ori cut base prior) good (show H.Nonempty from card_pos.mp (by omega))
    exact ⟨g,hg.reverse,l,m⟩
  have le := card_le_card (show H ⊆ A from filter_subset _ _)
  have co := card_sdiff_of_subset (show H ⊆ A from filter_subset _ _)
  apply alt (A \ H) sdiff_subset
  · intro z hz
    obtain ⟨za,nh⟩ := mem_sdiff.mp hz
    have l : ¬ S.card+p ≤ (wins R U z).card+1 := fun m => nh (mem_filter.mpr ⟨za,m⟩)
    have sum := tour.degrees (sub za)
    omega
  · have eq := card_union_add_card_inter (reach D S top) I
    rw [reaches_meet tree cut ori base,card_singleton] at eq
    have un : reach D S top ∪ I ⊆ S := union_subset reach_subset reach_subset
    have diff := card_sdiff_of_subset un
    have cd : (missed D S top).card = S.card - (reach D S top ∪ I).card := by
      unfold missed
      convert diff using 1
      congr!
    have s := card_le_card un
    unfold reachQuota at many
    dsimp [I] at *
    omega
  · dsimp [I] at *
    omega

theorem Hard.manyLeaves (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n)
    (ih : Smaller n D R) (prior : Prior n D R S)
    (ec : C = S ∩ B top u ∪ (reach D S top \ B top u))
    (en : S.card ≤ 2*(neg D C top).card+2) :
    Quota n D R S {top} (reachQuota D S top) := by
  classical
  intro U A tour sub big many
  apply a.split tree ori cut base half ih prior tour sub big many
  intro L la deg fit cnt
  obtain ⟨ot,_,_,cs⟩ := a.core ori cut base
  rw [←ec] at cs
  have op := card_pos.mpr (show (reach D S top).Nonempty from ⟨_,reach_root base⟩)
  have lp := terminal_pos ori tree cut base
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  have sz := card_le_card cs
  have oc : reach D S top ⊆ C := by
    rw [ec]
    intro z hz
    by_cases m : z ∈ B top u
    · exact mem_union_left _ (mem_inter.mpr ⟨reach_subset hz,m⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hz,m⟩)
  have cp : p ≤ S.card := by
    rw [a.eqp]
    exact (span_bound tree ori cut (mem_inter.mpr ⟨a.first.mem,(cut (ori.edge a.first.edge)).inside⟩)).trans
      (card_le_card (span_sub.trans inter_subset_left))
  have bound : C.card + (reach (flip D) S top).card ≤ S.card+1 := by
    have l := card_le_card (union_subset cs (show reach (flip D) S top ⊆ S from reach_subset))
    have eq := card_union_add_card_inter C (reach (flip D) S top)
    have h : C ∩ reach (flip D) S top ⊆ ({top} : Finset W) := by
      rw [ec]
      intro x hx
      obtain ⟨h,i⟩ := mem_inter.mp hx
      rcases mem_union.mp h with m|m
      · exact (disjoint_left.mp (a.first.avoid ori cut) i (mem_inter.mp m).2).elim
      rw [←reaches_meet tree cut ori base]
      exact mem_inter.mpr ⟨(mem_sdiff.mp m).1,i⟩
    have e := card_le_card h
    rw [card_singleton] at e
    omega
  have ll := card_le_card (show outLeaves (flip D) (reach (flip D) S top) ⊆ reach (flip D) S top from outLeaves_subset)
  obtain ⟨f,hf,fu,fl⟩ := keepNeg ori tour (la.trans sub) (oc (reach_root base))
    (fun z hz => by have := deg z hz;omega) ih (by omega) (by omega) (by omega) (by omega)
  have safe : ∀ z ∈ reach D S top, f z ∈ L := by
    intro z hz
    apply fl
    apply mem_image_of_mem
    refine mem_sdiff.mpr ⟨oc hz,fun h => ?_⟩
    obtain ⟨_,ne,no,_⟩ := mem_filter.mp h
    obtain ⟨r,hr,d⟩ := (reach_outward base).incoming z hz ne
    exact no ⟨r,oc hr,d⟩
  exact a.extendCore tree ori cut base half ih tour big ec hf fu
    (fun z hz => deg (f z) (safe z (mem_sdiff.mp hz).1)) (la (safe top (reach_root base)))
end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}
variable {u w : W} {p q : ℕ}

noncomputable def down (D : W → W → Prop) (B : W → W → Finset W) (S : Finset W) (u : W) :=
  S ∩ group B u (S.filter (D u))

theorem down_info (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (tu : D top u) {P : Finset W} (ep : P = down D B S u) :
    P ⊆ S ∩ B top u ∧ u ∉ P ∧ (∀ z ∈ S, D u z → z ∈ P) ∧
    (∀ z ∈ P, ∀ y ∈ S, y ∉ P → T.Adj z y → y=u ∧ D u z) ∧
    (∀ x ∈ S, D x u → Disjoint P (B u x)) := by
  classical
  subst P
  unfold down
  have adj : ∀ x ∈ S.filter (D u), T.Adj u x := fun x hx => ori.edge (mem_filter.mp hx).2
  have sep : ∀ x, D x u → Disjoint (group B u (S.filter (D u))) (B u x) := by
    intro x d
    apply Finset.disjoint_left.mpr
    intro z hz h
    obtain ⟨y,hy,zy⟩ := mem_group.mp hz
    exact disjoint_left.mp (separate tree cut (adj y hy) (ori.edge d).symm
      (by rintro rfl;exact ori.no d (mem_filter.mp hy).2)) zy h
  refine ⟨?_,fun m => group_away cut adj (mem_inter.mp m).2,
    fun z hz d => mem_inter.mpr ⟨hz,group_roots cut adj (mem_filter.mpr ⟨hz,d⟩)⟩,?_,
    fun x _ d => (sep x d).mono_left inter_subset_right⟩
  · intro t ht
    obtain ⟨ts,tg⟩ := mem_inter.mp ht
    refine mem_inter.mpr ⟨ts,?_⟩
    by_contra nb
    apply disjoint_left.mp (sep top tu) tg
    rw [opposite tree cut (ori.edge tu)]
    exact mem_sdiff.mpr ⟨mem_univ _,nb⟩
  · intro z hz y hy ny e
    obtain ⟨m,eq⟩ := group_cross cut adj (mem_inter.mp hz).2
      (fun h => ny (mem_inter.mpr ⟨hy,h⟩)) e
    exact ⟨eq,(mem_filter.mp m).2⟩

theorem Hard.swap (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n)
    (ih : Smaller n D R) (prior : Prior n D R S)
    (ec : C = S ∩ B top u ∪ (reach D S top \ B top u))
    {P : Finset W} (ep : P = down D B S u)
    (budget : C.card+p+q ≤ n+P.card) :
    Quota n D R S {top} (reachQuota D S top) := by
  classical
  intro U A tour sub big many
  apply a.split tree ori cut base half ih prior tour sub big many
  intro L la deg fit _
  obtain ⟨ot,uo,_,cs⟩ := a.core ori cut base
  rw [←ec] at cs
  have c := cut (ori.edge a.first.edge)
  have us := a.first.mem
  have op := card_pos.mpr (show (reach D S top).Nonempty from ⟨_,reach_root base⟩)
  have lp := terminal_pos ori tree cut base
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  have dir : ∀ ⦃x y⦄, D x y → T.Adj x y ∧ ¬D y x := fun _ _ e => ⟨ori.edge e,ori.no e⟩
  obtain ⟨f,hf,fl⟩ := Outward.dross_havet tree dir (reach_outward base)
    (tour.restrict (la.trans sub)) (card_pos.mp (by omega)) fit
  have safe (z) (hz : z ∈ reach D S top) := fl (mem_image_of_mem _ hz)
  have fu := fl.trans (la.trans sub)
  by_cases high : S.card+q ≤ (wins (flip R) U (f u)).card+1
  · obtain ⟨k,hk,ku,eq⟩ := a.restore_off tree ori cut base half prior ih tour big hf fu
      (fun z hz _ => deg _ (safe z hz)) high
    refine ⟨k,hk,ku,?_⟩
    rw [image_singleton,eq top (reach_root base)]
    exact singleton_subset_iff.mpr (la (safe top (reach_root base)))
  obtain ⟨px,nu,child,cross,sep⟩ := down_info tree ori cut a.first.edge ep
  have pc : P ⊆ C := by rw [ec];exact px.trans subset_union_left
  have ps := pc.trans cs
  have small := card_le_card cs
  have pl := card_le_card pc
  let E := reach D S top \ B top u
  let F := insert u E
  let Q := C \ P
  have ec' : E ⊆ C := by rw [ec];exact subset_union_right
  have uc : u ∈ C := by rw [ec];exact mem_union_left _ (mem_inter.mpr ⟨us,c.inside⟩)
  have fq : F ⊆ Q := insert_subset (mem_sdiff.mpr ⟨uc,nu⟩) (fun z hz =>
    mem_sdiff.mpr ⟨ec' hz,fun m => (mem_sdiff.mp hz).2 (mem_inter.mp (px m)).2⟩)
  have fo : F ⊆ reach D S top := insert_subset uo sdiff_subset
  have fs : F ⊆ S := fo.trans reach_subset
  have ue : u ∉ E := fun h => (mem_sdiff.mp h).2 c.inside
  have sz : F.card = E.card+1 := card_insert_of_notMem ue
  have total : (S ∩ B top u).card + E.card = C.card := by
    rw [ec]
    exact (card_union_of_disjoint (show Disjoint (S ∩ B top u) E from
      Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 (mem_inter.mp i).2)).symm
  have ws := a.second.mem
  have wu : D w u := a.second.edge
  have wy := (cut (ori.edge wu).symm).inside
  have wo : top ≠ w := by rintro rfl;exact a.second.outside (reach_root base)
  have yx : S ∩ B u w ⊆ S ∩ B top u := by
    intro t ht
    refine mem_inter.mpr ⟨(mem_inter.mp ht).1,?_⟩
    by_contra out
    have d := separate tree cut (ori.edge a.first.edge).symm (ori.edge wu).symm wo
    rw [opposite tree cut (ori.edge a.first.edge)] at d
    exact disjoint_left.mp d (mem_sdiff.mpr ⟨mem_univ _,out⟩) (mem_inter.mp ht).2
  have le := card_le_card (union_subset px yx)
  rw [card_union_of_disjoint ((sep w ws wu).mono_right inter_subset_right)] at le
  have ql := (span_bound tree ori.reverse cut (mem_inter.mpr ⟨ws,wy⟩)).trans
    (card_le_card (span_sub.trans (Subset.refl _)))
  rw [←a.eqq] at ql
  let Z := wins R U (f u) \ F.image f
  have uu := fu (mem_image_of_mem _ uo)
  have sum := tour.degrees uu
  have space := le_card_sdiff (F.image f) (wins R U (f u))
  rw [(hf.restrict fo).size] at space
  have ep1 := card_pos.mpr (show E.Nonempty from ⟨_,ot⟩)
  have yp1 := card_pos.mpr (show (S ∩ B u w).Nonempty from ⟨_,mem_inter.mpr ⟨ws,wy⟩⟩)
  obtain ⟨g,hg,gz⟩ := ih.twice (show P.card < n by omega)
    (tour.restrict (show Z ⊆ U from sdiff_subset.trans (filter_subset _ _))) (by unfold Z;omega)
  let M := U \ P.image g
  have mm : M ⊆ U := sdiff_subset
  have fm : F.image f ⊆ M := by
    intro t ht
    exact mem_sdiff.mpr ⟨fu (image_mono _ fo ht),fun h => (mem_sdiff.mp (gz h)).2 ht⟩
  have indeg : wins (flip R) U (f u) ⊆ wins (flip R) M (f u) := by
    intro t ht
    obtain ⟨hu,d⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,fun j => ?_⟩,d⟩
    have ne : f u ≠ t := by rintro rfl;exact tour.irrefl uu d
    exact (tour.arc uu hu ne).mp (mem_filter.mp (mem_sdiff.mp (gz j)).1).2 d
  have sq : Q.card = C.card-P.card := card_sdiff_of_subset pc
  have sm := le_card_sdiff (P.image g) U
  rw [hg.size] at sm
  have qs : Q ⊆ S := sdiff_subset.trans cs
  have key (z) (hz : z ∈ F) (x) (hx : x ∈ Q) (nx : x ∉ F) (adj : T.Adj z x) : z=u := by
    rcases mem_insert.mp hz with e|m
    · exact e
    have bx : x ∈ B top u := by
      have v := (mem_sdiff.mp hx).1
      rw [ec] at v
      exact (mem_inter.mp ((mem_union.mp v).resolve_right (fun k => nx (mem_insert_of_mem k)))).2
    exact (nx (mem_insert.mpr (Or.inl (c.cross bx (mem_sdiff.mp m).2 adj.symm).1))).elim
  obtain ⟨l,hl,lm,eq⟩ := restore (S:=Q) ori cut ih (by omega) (tour.restrict mm)
    (by unfold M;omega) (hf.restrict fo) fm fq (by
      intro z hz x hx d
      by_contra nx
      have e := key z hz x hx nx (ori.edge d)
      subst z
      exact (mem_sdiff.mp hx).2 (child x (qs hx) d)) (by
      intro z hz x hx nx d
      have e := key z hz x hx nx (ori.edge d).symm
      subst z
      have no : x ∉ reach D S top := by
        intro xo
        have v : x ∈ B top u := by
          by_contra nb
          exact nx (mem_insert_of_mem (mem_sdiff.mpr ⟨xo,nb⟩))
        have r := (a.first.enter tree ori cut base xo v).2
        have j : x ∈ reach (flip D) (S ∩ B top u) u :=
          reach_step (reach_root (mem_inter.mpr ⟨us,c.inside⟩)) (mem_inter.mpr ⟨qs hx,v⟩) d
        have z := mem_inter.mpr ⟨r,j⟩
        rw [reaches_meet tree cut ori (mem_inter.mpr ⟨us,c.inside⟩),mem_singleton] at z
        exact (ori.edge d).ne z
      have sv := qs hx
      have av := reach_away cut ori d uo no
      have sx : Q ∩ B u x = S ∩ B u x := by
        apply Subset.antisymm (inter_subset_inter_right qs)
        intro t ht
        obtain ⟨ts,tb⟩ := mem_inter.mp ht
        have bx : t ∈ B top u := by
          by_contra out
          have ne : top ≠ x := by rintro rfl;exact no (reach_root base)
          have dis := separate tree cut (ori.edge a.first.edge).symm (ori.edge d).symm ne
          rw [opposite tree cut (ori.edge a.first.edge)] at dis
          exact disjoint_left.mp dis (mem_sdiff.mpr ⟨mem_univ _,out⟩) tb
        have tc : t ∈ C := by rw [ec];exact mem_union_left _ (mem_inter.mpr ⟨ts,bx⟩)
        exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨tc,fun j => disjoint_left.mp (sep x sv d) j tb⟩,tb⟩
      rw [sx]
      have qx : Quota n D R (S ∩ B u x) {x} q :=
        a.right.cap ori.reverse cut base prior.rev u uo x sv no d
      have dd := deg _ (safe u uo)
      have l := card_le_card indeg
      exact ⟨av.mono_left fo,q,qx,by omega⟩)
  have qp : Disjoint Q P := Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  obtain ⟨k,hk,kl,kg⟩ := hl.glue hg qp (Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp (lm h)).2) (by
    intro z hz t ht
    have e := fun (d : T.Adj t z) => cross t ht z (qs hz) (mem_sdiff.mp hz).2 d
    constructor
    · intro d
      rw [(e (ori.edge d).symm).1,eq u (mem_insert_self _ _)]
      exact (mem_filter.mp (mem_sdiff.mp (gz (mem_image_of_mem _ ht))).1).2
    · intro d
      obtain ⟨rfl,b⟩ := e (ori.edge d)
      exact (ori.no b d).elim)
  have ke : ∀ z ∈ E, k z = f z := fun z hz =>
    (kl z (fq (mem_insert_of_mem hz))).trans (eq z (mem_insert_of_mem hz))
  have kk : (Q ∪ P).image k ⊆ U := by
    rw [image_union,image_congr kl,image_congr kg]
    exact union_subset (lm.trans mm) (gz.trans (sdiff_subset.trans (filter_subset _ _)))
  have un : Q ∪ P = C := by rw [union_comm];exact union_sdiff_of_subset pc
  rw [un] at kk hk
  apply a.extendCore tree ori cut base half ih tour big ec hk kk
  · intro z hz
    rw [ke z hz]
    exact deg _ (safe z (mem_sdiff.mp hz).1)
  · rw [ke top ot]
    exact la (safe top (reach_root base))
end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}
variable {u w : W} {p q : ℕ}

omit [Fintype W] in
theorem cross_reach {x b t : W} (ori : Arcs T D) (cut : Branches T B)
    (d : D x b) (no : t ∉ B x b) (h : b ∈ reach D S t) : x ∈ reach D S t := by
  suffices e : b ∈ B x b → x ∈ reach D S t from e (cut (ori.edge d)).inside
  apply reach_induction (P := fun z => z ∈ B x b → x ∈ reach D S t)
    (fun j => (no j).elim) _ h
  intro i j hi _ ij ih m
  by_cases l : i ∈ B x b
  · exact ih l
  exact ((cut (ori.edge d)).cross m l (ori.edge ij).symm).2 ▸ hi

omit [Fintype W] [DecidableEq W] in
theorem miss_iff {b : W} : b ∈ missed D S top ↔ b ∈ S ∧ b ∉ reach D S top ∧ b ∉ reach (flip D) S top := by
  simp only [missed,mem_sdiff,mem_union,not_or]

noncomputable def negativeLeaves (D : W → W → Prop) (S : Finset W) (v : W) :=
  (neg D S v).filter fun x => ∃ y ∈ S, D x y

theorem count_inward (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    {X K : Finset W} {r t : W} (rx : r ∈ X) (sub : X ⊆ C) (nt : top ∉ X ∨ top = r)
    (closed : ∀ z ∈ X, z ≠ r → ∀ b ∈ C, T.Adj z b → b ∈ X)
    (km : K ⊆ missed D X r)
    (avoid : ∀ z ∈ reach (flip D) X r, z ≠ t → ∀ b ∈ K, D z b → False) :
    (outLeaves (flip D) (reach (flip D) X r)).card + K.card ≤
      (negativeLeaves D C top).card + (missed D X r).card + 1 + (if t=r then 0 else 1) := by
  classical
  let I := reach (flip D) X r
  let L := outLeaves (flip D) I
  let J := negativeLeaves D C top
  let M := missed D X r
  let F := L \ insert r (insert t J)
  have orient : ∀ ⦃x y⦄, flip D x y → T.Adj x y ∧ ¬flip D y x :=
    fun _ _ a => ⟨ori.reverse.edge a,ori.reverse.no a⟩
  obtain ⟨par,rank,_,arc⟩ := Outward.parent tree orient (reach_outward (D:=flip D) rx)
  have extra : ∀ z ∈ F, ∃ b ∈ M \ K, D z b := by
    intro z hz
    obtain ⟨l,no⟩ := mem_sdiff.mp hz
    simp only [mem_insert, not_or] at no
    obtain ⟨nr,nt',nj⟩ := no
    have zi : z ∈ I := outLeaves_subset l
    have zx := reach_subset zi
    have src := (outLeaves_reach zi).mp l
    obtain ⟨b,bx,zb,bi⟩ : ∃ b ∈ X, D z b ∧ b ∉ I := by
      by_contra! all
      apply nj
      obtain ⟨y,yi,d⟩ := (reach_outward (D:=flip D) rx).incoming z zi nr
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨sub zx,?_,?_,?_⟩,y,sub (reach_subset yi),d⟩
      · intro e
        exact nt.elim (fun h => h (e ▸ zx)) (fun h => nr (e.trans h))
      · rintro ⟨b,hb,db⟩
        exact src ⟨b,closed z zx nr b hb (ori.edge db).symm,db⟩
      · intro a ha b hb da db
        have ai := all a (closed z zx nr a ha (ori.edge da)) da
        have bi := all b (closed z zx nr b hb (ori.edge db)) db
        exact ((arc a ai z zi).mp da).2.symm.trans ((arc b bi z zi).mp db).2
    have av : Disjoint I (B z b) := reach_away cut ori.reverse zb zi bi
    have bo : b ∉ reach D X r := by
      intro h
      have zo := cross_reach ori cut zb (disjoint_left.mp av (reach_root rx)) h
      have m := mem_inter.mpr ⟨zo,zi⟩
      rw [reaches_meet tree cut ori rx,mem_singleton] at m
      exact nr m
    have bm : b ∈ M := miss_iff.mpr ⟨bx,bo,bi⟩
    exact ⟨b,mem_sdiff.mpr ⟨bm,fun bk => avoid z zi nt' b bk zb⟩,zb⟩
  have bound : F.card ≤ (M \ K).card := by
    let _ : Nonempty W := ⟨r⟩
    choose! f fm fd using extra
    have inj : Set.InjOn f (↑F : Set W) := by
      intro x hx y hy eq
      have xi : x ∈ I := outLeaves_subset (mem_sdiff.mp hx).1
      have yi : y ∈ I := outLeaves_subset (mem_sdiff.mp hy).1
      have no : f x ∉ I := (miss_iff.mp (show f x ∈ M from (mem_sdiff.mp (fm x hx)).1)).2.2
      have av : Disjoint I (B x (f x)) := reach_away cut ori.reverse (fd x hx) xi no
      have d := fd y hy
      rw [←eq] at d
      have c := cut (ori.edge (fd x hx))
      exact (c.cross c.inside (disjoint_left.mp av yi) (ori.edge d).symm).2.symm
    have eq := card_image_of_injOn inj
    rw [←eq]
    exact card_le_card (image_subset_iff.mpr fm)
  have m : K ⊆ M := km
  rw [card_sdiff_of_subset m] at bound
  have s := card_le_card m
  have h := le_card_sdiff (insert r (insert t J)) L
  have j := card_insert_le r (insert t J)
  have k := card_insert_le t J
  change L.card + K.card ≤ J.card + M.card + 1 + (if t=r then 0 else 1)
  unfold F at bound
  split
  · next e =>
      subst t
      rw [insert_idem] at h bound
      omega
  · omega
end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}
variable {u w : W} {p q : ℕ}

theorem Hard.count (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n)
    (ec : C = S ∩ B top u ∪ (reach D S top \ B top u))
    {P : Finset W} (ep : P = down D B S u) :
    p + q ≤ P.card + 2*(neg D C top).card + 2 := by
  classical
  let X := S ∩ B top u
  let Y := S ∩ B u w
  let K := (outLeaves D (reach D Y w)).erase w
  obtain ⟨_,uo,_,cs⟩ := a.core ori cut base
  rw [←ec] at cs
  have c := cut (ori.edge a.first.edge)
  have us := a.first.mem
  have ws := a.second.mem
  have wu : D w u := a.second.edge
  have d := cut (ori.edge wu).symm
  have ux : u ∈ X := mem_inter.mpr ⟨us,c.inside⟩
  have wy : w ∈ Y := mem_inter.mpr ⟨ws,d.inside⟩
  have nx : top ∉ X := fun h => c.outside (mem_inter.mp h).2
  have xc : X ⊆ C := by rw [ec];exact subset_union_left
  have yx : Y ⊆ X := by
    intro t ht
    refine mem_inter.mpr ⟨(mem_inter.mp ht).1,?_⟩
    by_contra out
    have wo : top ≠ w := by rintro rfl;exact a.second.outside (reach_root base)
    have dis := separate tree cut (ori.edge a.first.edge).symm (ori.edge wu).symm wo
    rw [opposite tree cut (ori.edge a.first.edge)] at dis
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
  obtain ⟨px,nu,child,cross,_⟩ := down_info tree ori cut a.first.edge ep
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
  have eqp : p = reachQuota D X u := a.eqp
  have eqq : q = reachQuota D Y w := a.eqq.trans reachQuota_reverse
  have over := a.over
  have jj := card_le_card (show negativeLeaves D C top ⊆ neg D C top from filter_subset _ _)
  unfold reachQuota at eqp eqq xle yle
  omega

theorem finish_quota (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) : Finish n D R B := by
  intro X v r t i j base half prior a
  let C := X ∩ B v r ∪ (reach D X v \ B v r)
  let P := down D B X r
  by_cases budget : C.card+i+j ≤ n+P.card
  · exact a.swap tree ori cut base half ih prior (C:=C) rfl (P:=P) rfl budget
  have h := a.count tree ori cut base half (C:=C) rfl (P:=P) rfl
  have s := card_le_card (show C ⊆ X from (a.core ori cut base).2.2.2)
  exact a.manyLeaves tree ori cut base half ih prior (C:=C) rfl (by omega)

theorem marked_root_quota (tree : T.IsTree) (ori : Arcs T D)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n) :
    Quota n D R S {top} (reachQuota D S top) := by
  obtain ⟨B,cut⟩ := exists_branches tree
  exact reduce_quota tree ori cut ih (finish_quota tree ori cut ih)
    (finish_quota tree ori.reverse cut ih.reverse) base half

end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}

omit [Fintype W] [DecidableEq W] in
theorem sink_single (sink : ∀ x ∈ S, ¬D top x) :
    reach D S top ⊆ ({top} : Finset W) := by
  intro x hx
  exact reach_induction (P := fun y => y ∈ ({top} : Finset W)) (mem_singleton_self _)
    (fun i j _ hj d hi => by rw [mem_singleton] at hi;subst i;exact (sink j (reach_subset hj) d).elim) hx

theorem quota_bound (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (base : top ∈ S) :
    reachQuota D S top ≤ S.card - 2 - 2*(missed D S top).card := by
  let O := reach D S top
  let I := reach (flip D) S top
  let L := outLeaves D O
  let H := outLeaves (flip D) I
  have l : L ⊆ O := outLeaves_subset
  have h : H ⊆ I := outLeaves_subset
  have sub : O ∪ I ⊆ S := union_subset reach_subset reach_subset
  have diff := card_sdiff_of_subset sub
  have cd : (missed D S top).card = S.card - (O ∪ I).card := by
    unfold missed
    convert diff using 1
    congr!
  change L.card+H.card-(missed D S top).card-2 ≤ _
  by_cases d : Disjoint L H
  · have le := card_le_card (union_subset_union l h)
    rw [card_union_of_disjoint d] at le
    have size := card_le_card sub
    omega
  obtain ⟨x,xl,xh⟩ := Finset.not_disjoint_iff.mp d
  have e := mem_inter.mpr ⟨l xl,h xh⟩
  rw [reaches_meet tree cut ori base,mem_singleton] at e
  subst x
  have a := (outLeaves_reach (l xl)).mp xl
  have b := (outLeaves_reach (h xh)).mp xh
  have ll := card_le_card (l.trans (sink_single (fun y hy z => a ⟨y,hy,z⟩)))
  have hh := card_le_card (h.trans (sink_single (fun y hy z => b ⟨y,hy,z⟩)))
  rw [card_singleton] at ll hh
  omega

theorem reach_lemma (tree : T.IsTree) (ori : Arcs T D) (ih : Smaller n D R)
    (base : top ∈ S) (half : 2*S.card ≤ n) :
    Quota n D R S {top} (reachQuota D S top) ∧
    reachQuota D S top ≤ S.card - 2 - 2*(missed D S top).card := by
  obtain ⟨_,cut⟩ := exists_branches tree
  exact ⟨marked_root_quota tree ori ih base half,quota_bound tree ori cut base⟩

theorem marked_sink (tree : T.IsTree) (ori : Arcs T D) (ih : Smaller n D R)
    (base : top ∈ S) (half : 2*S.card ≤ n) (sink : ∀ x ∈ S, ¬D top x) :
    Quota n D R S {top} (reachQuota D S top) ∧
      reachQuota D S top ≤ min (S.card-2) (negativeLeaves D S top).card := by
  obtain ⟨_,cut⟩ := exists_branches tree
  obtain ⟨q,b⟩ := reach_lemma tree ori ih base half
  refine ⟨q,le_min (by omega) ?_⟩
  have h := count_inward tree ori cut base (Subset.refl S) (Or.inr rfl) (t:=top)
    (fun _ _ _ _ hy _ => hy) (empty_subset _) (by simp)
  rw [card_empty,if_pos rfl] at h
  have l := card_le_card (outLeaves_subset.trans (sink_single sink) :
    outLeaves D (reach D S top) ⊆ _)
  rw [card_singleton] at l
  unfold reachQuota
  omega
end SumnerCut
#print axioms SumnerCut.Hard.core
#print axioms SumnerCut.Hard.extendCore
#print axioms SumnerCut.keepNeg
#print axioms SumnerCut.Hard.split
#print axioms SumnerCut.Hard.manyLeaves
#print axioms SumnerCut.down_info
#print axioms SumnerCut.Hard.swap
#print axioms SumnerCut.cross_reach
#print axioms SumnerCut.miss_iff
#print axioms SumnerCut.count_inward
#print axioms SumnerCut.Hard.count
#print axioms SumnerCut.finish_quota
#print axioms SumnerCut.marked_root_quota
#print axioms SumnerCut.sink_single
#print axioms SumnerCut.quota_bound
#print axioms SumnerCut.reach_lemma
#print axioms SumnerCut.marked_sink
#check SumnerCut.reach_lemma
#check SumnerCut.marked_sink
