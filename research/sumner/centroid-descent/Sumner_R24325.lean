import Sumner_R24324_Quota
import Interface

/-!
Sumner R24325 (P01.2): mixed descent, purity of all centroids and reduction to a source.

After @neeldhara, centroid-descent §2–3 and the neighbour argument of §9.
Use the R24324 files (rafajero/open-math-agents, f27176a792ac92eb6230d740f1726d5ca7badf55)
and neeldhara/open-math-agents, d6e5c793951b654737fdea22a83bf0af7453a832,
research/sumner/centroid-descent/lean. For a minimal standalone check, the
accompanying Interface adapter uses the explicit target and only the required
definitions of FormalConjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53.

The proof is direct and does not need abstract traces. In jumpOn, compare
the first branch to the full outgoing placement. Deleting the tail frees at
most its order s in predecessors, and the tail quota is bounded by the
largest branch order m. The two strict failures then contradict the total.
No prefix enumeration and no bound on the order of the tree are used.

The final source_suffices is conditional. The pure-source case is open.
In particular, sourceNeighbour explicitly requires a complement quota.
-/

/- Section: Base -/
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}

structure Bad (T : SimpleGraph W) (B : W → W → Finset W)
    (D : W → W → Prop) (R : V → V → Prop) (U : Finset V) (N : ℕ) : Prop where
  tree : T.IsTree
  cut : Branches T B
  ori : Arcs T D
  tour : Tournament R U
  order : Fintype.card W = N+1
  host : U.card = 2*N
  positive : 0 < N
  ih : Smaller (N+1) D R
  miss : ¬ Fits D R univ U

omit [DecidableEq W] in
theorem Bad.rev (h : Bad T B D R U N) : Bad T B (flip D) (flip R) U N := by
  refine ⟨h.tree,h.cut,h.ori.reverse,h.tour.reverse,h.order,h.host,h.positive,h.ih.reverse,?_⟩
  rintro ⟨g,c,l⟩
  exact h.miss ⟨g,c.reverse,l⟩

noncomputable def kids (D : W → W → Prop) (o : W) := univ.filter (D o)
omit [DecidableEq W] in
theorem kid : u ∈ kids D o ↔ D o u := by simp [kids]

noncomputable def side (D : W → W → Prop) (B : W → W → Finset W) (o : W) := group B o (kids D o)
variable (h : Bad T B D R U N)
include h

omit [DecidableEq W] in
theorem adj (x) (hx : x ∈ kids D o) : T.Adj o x := h.ori.edge (kid.mp hx)
theorem apart (o : W) : Disjoint (side D B o) (side (flip D) B o) := by
  apply group_disjoint h.tree h.cut (adj h) (adj h.rev)
  exact Finset.disjoint_left.mpr fun _ i j => h.ori.no (kid.mp i) ((kid (D:=flip D)).mp j)
theorem out (o : W) : o ∉ side D B o := group_away h.cut (adj h)
theorem whole (o : W) : insert o (side D B o ∪ side (flip D) B o) = univ := by
  apply eq_univ_of_forall
  intro z
  rcases cover h.tree h.cut o z with e|⟨x,a,m⟩
  · exact mem_insert.mpr (Or.inl e)
  apply mem_insert_of_mem
  by_cases b : D x o
  · exact mem_union_right _ (mem_group.mpr ⟨x,kid.mpr b,m⟩)
  exact mem_union_left _ (mem_group.mpr ⟨x,kid.mpr ((h.ori.dir a).mpr b),m⟩)
theorem sizes (o : W) : (side D B o).card + (side (flip D) B o).card = N := by
  have e := congrArg card (whole h o)
  rw [card_insert_of_notMem (fun m => (mem_union.mp m).elim (out h o) (out h.rev o)),
    card_union_of_disjoint (apart h o),card_univ,h.order] at e
  omega
theorem basic (inc : E ⊆ kids D o) (cap : ∀ x ∈ E, (B o x).card ≤ P+2) :
    Quota (N+1) D R (group B o E) E P := by
  intro M L t sub big many
  obtain ⟨v,_⟩ := card_pos.mp (show 0 < U.card by rw [h.host];exact Nat.mul_pos (by decide) h.positive)
  let _ : Nonempty V := ⟨v⟩
  apply group_basic h.tree h.cut (fun x m => adj h x (inc m)) h.ori h.ih _ cap M L t sub big many
  intro x m
  rw [←h.order,←card_univ]
  exact card_lt_card ⟨subset_univ _,fun k => (h.cut (adj h x (inc m))).outside (k (mem_univ _))⟩
omit h [Fintype W] in
theorem subset_branch (m : u ∈ E) : B o u ⊆ group B o E :=
  fun _ i => mem_group.mpr ⟨u,m,i⟩

theorem tailQ (inc : E ⊆ kids D o) :
    Quota (N+1) D R (group B o E) E ((group B o E).card-2) :=
  basic h inc (fun _ m => by have := card_le_card (subset_branch (B:=B) (o:=o) m);omega)

theorem appendQ (e : D o u) (first : Quota (N+1) D R (B o u) {u} P)
    (tail : Quota (N+1) D R (group B o ((kids D o).erase u)) ((kids D o).erase u) A) :
    Quota (N+1) D R (side D B o) (kids D o)
      (max (P-(group B o ((kids D o).erase u)).card) A) := by
  let L := (kids D o).erase u
  have one : ∀ x ∈ ({u} : Finset W), T.Adj o x := by simpa using h.ori.edge e
  have more : ∀ x ∈ L, T.Adj o x := fun x m => adj h x (mem_erase.mp m).2
  have sep : Disjoint ({u} : Finset W) L := by simp [L]
  have a := group_disjoint h.tree h.cut one more sep
  have b := group_unlinked h.tree h.cut one h.ori more sep
  rw [group_single] at a b
  have q := first.append tail (singleton_subset_iff.mpr (h.cut (h.ori.edge e)).inside)
    (group_roots h.cut more) a b
  rw [singleton_union,←group_insert,insert_erase (kid.mpr e)] at q
  exact q

theorem splitBranch (e : D o u) :
    side D B o = B o u ∪ group B o ((kids D o).erase u) ∧
    Disjoint (B o u) (group B o ((kids D o).erase u)) := by
  constructor
  · rw [←group_insert,insert_erase (kid.mpr e)];rfl
  · apply Finset.disjoint_left.mpr
    intro z hz m
    obtain ⟨x,hx,i⟩ := mem_group.mp m
    exact disjoint_left.mp (separate h.tree h.cut (adj h x (mem_erase.mp hx).2)
      (h.ori.edge e) (mem_erase.mp hx).1) i hz

theorem sizeBranch (e : D o u) : (side D B o).card =
    (B o u).card + (group B o ((kids D o).erase u)).card := by
  rw [(splitBranch h e).1,card_union_of_disjoint (splitBranch h e).2]
end SumnerCut.Mixed

/- Section: Pair -/
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}

omit [Fintype W] [DecidableEq W] in
theorem pair (ih : Smaller (N+1) D R)
    {L H : Finset V} {F : Finset W} (tour : Tournament R U)
    (lu : L ⊆ U) (hu : H ⊆ U) (dis : Disjoint L H)
    (q : Quota (N+1) D R I E A) (r : Quota (N+1) D R O F P)
    (ei : E ⊆ I) (fo : F ⊆ O)
    (left : I.card+A ≤ L.card) (right : O.card+P ≤ H.card)
    (sz : I.card+O.card ≤ N) (space : N+I.card+O.card ≤ U.card+1)
    (plenty : 2*I.card ≤ L.card ∨ 2*O.card ≤ H.card) :
    ∃ g k, CopyOn D R I g ∧ CopyOn D R O k ∧ I.image g ⊆ U ∧ O.image k ⊆ U ∧
      E.image g ⊆ L ∧ F.image k ⊆ H ∧ Disjoint (I.image g) (O.image k) := by
  rcases plenty with a|a
  · obtain ⟨g,cg,gl⟩ := ih.twice (show I.card < N+1 by omega) (tour.restrict lu) a
    have le := le_card_sdiff (I.image g) U
    rw [cg.size] at le
    have hl : H ⊆ U \ I.image g := fun _ m =>
      mem_sdiff.mpr ⟨hu m,fun j => disjoint_left.mp dis (gl j) m⟩
    obtain ⟨k,ck,ku,kh⟩ := r _ _ (tour.restrict sdiff_subset) hl (by omega) right
    exact ⟨g,k,cg,ck,gl.trans lu,ku.trans sdiff_subset,(image_mono _ ei).trans gl,kh,
      Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp (ku j)).2 i⟩
  · obtain ⟨k,ck,kh⟩ := ih.twice (show O.card < N+1 by omega) (tour.restrict hu) a
    have le := le_card_sdiff (O.image k) U
    rw [ck.size] at le
    have ll : L ⊆ U \ O.image k := fun _ m =>
      mem_sdiff.mpr ⟨lu m,fun j => disjoint_left.mp dis m (kh j)⟩
    obtain ⟨g,cg,gu,gl⟩ := q _ _ (tour.restrict sdiff_subset) ll (by omega) left
    exact ⟨g,k,cg,ck,gu.trans sdiff_subset,kh.trans hu,gl,(image_mono _ fo).trans kh,
      Finset.disjoint_left.mpr fun _ i => (mem_sdiff.mp (gu i)).2⟩

variable (h : Bad T B D R U N)
include h
theorem graft [DecidableRel R] (sub : E ⊆ kids D o) (direct : CopyOn D R C f)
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

theorem missing_leaf [DecidableRel R] (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (leaf : ∀ x ∉ C, (¬∃ z, D z x) ∧
      (∀ a b, D x a → D x b → a=b) ∧
      ∀ y, D x y → y ∈ C ∧ N ≤ (wins (flip R) U (f y)).card) : False := by
  let ok := fun F : Finset W => C ⊆ F ∧ ∃ g, CopyOn D R F g ∧ F.image g ⊆ U ∧ ∀ z ∈ C, g z=f z
  obtain ⟨F,m,maxi⟩ := exists_max_image (univ.filter ok) card
    ⟨C,mem_filter.mpr ⟨mem_univ _,Subset.rfl,f,cf,fu,fun _ _ => rfl⟩⟩
  obtain ⟨sub,g,cg,gu,eq⟩ := (mem_filter.mp m).2
  by_cases full : F=univ
  · subst F; exact h.miss ⟨g,cg,gu⟩
  obtain ⟨x,_,nx⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ F,full⟩)
  have sz := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ F,full⟩)
  rw [card_univ,h.order] at sz
  obtain ⟨no,uniq,deg⟩ := leaf x (fun i => nx (sub i))
  have choice : ∃ b ∈ U, b ∉ F.image g ∧ ∀ y ∈ F, D x y → R b (g y) := by
    by_cases ex : ∃ y, D x y
    · obtain ⟨y,d⟩ := ex
      obtain ⟨yc,le⟩ := deg y d
      rw [←eq y yc] at le
      have size := (cg.restrict (erase_subset y F)).size
      rw [card_erase_of_mem (sub yc)] at size
      have pos := h.positive
      obtain ⟨b,hb,ne⟩ := exists_mem_notMem_of_card_lt_card
        (show ((F.erase y).image g).card < (wins (flip R) U (g y)).card by omega)
      refine ⟨b,(mem_filter.mp hb).1,?_,fun z _ e => uniq y z d e ▸ (mem_filter.mp hb).2⟩
      intro t
      obtain ⟨z,hz,rfl⟩ := mem_image.mp t
      by_cases a : z=y
      · subst z; exact h.tour.irrefl (gu (mem_image_of_mem _ hz)) (mem_filter.mp hb).2
      exact ne (mem_image_of_mem _ (mem_erase.mpr ⟨a,hz⟩))
    obtain ⟨b,hb,ne⟩ := exists_mem_notMem_of_card_lt_card (show (F.image g).card < U.card by
      rw [cg.size,h.host];have := h.positive;omega)
    exact ⟨b,hb,ne,fun y _ d => (ex ⟨y,d⟩).elim⟩
  obtain ⟨b,hb,ne,arc⟩ := choice
  have one : CopyOn D R {x} (fun _ => b) := by
    constructor
    · simp
    · intro i j a c d
      simp only [mem_singleton] at a c
      subst i;subst j;exact (h.ori.irr x d).elim
  obtain ⟨l,cl,lf,lb⟩ := cg.glue one (by simpa using nx) (by simpa using ne) (by
    intro z hz w hw
    rw [mem_singleton] at hw
    subst w
    exact ⟨fun d => (no ⟨z,d⟩).elim,arc z hz⟩)
  have good : ok (F ∪ {x}) := by
    refine ⟨sub.trans subset_union_left,l,cl,?_,fun z hz => (lf z (sub hz)).trans (eq z hz)⟩
    rw [image_union,image_congr lf,image_congr lb,image_singleton]
    exact union_subset gu (singleton_subset_iff.mpr hb)
  have bound := maxi _ (mem_filter.mpr ⟨mem_univ _,good⟩)
  rw [card_union_of_disjoint (by simpa using nx),card_singleton] at bound
  omega
end SumnerCut.Mixed

/- Section: Block -/
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}
variable [DecidableRel R]
def free (R : V → V → Prop) [DecidableRel R] (U : Finset V) (v : V) (L : Finset V) :=
  wins R U v \ L
def Leaves (D : W → W → Prop) (R : V → V → Prop) [DecidableRel R] (U : Finset V)
    (N : ℕ) (C I O : Finset W) (f : W → V) :=
  ∀ x ∉ C ∪ I ∪ O, (¬∃ z, D z x) ∧ (∀ a b, D x a → D x b → a=b) ∧
    ∀ y, D x y → y ∈ C ∧ N ≤ (wins (flip R) U (f y)).card

variable (h : Bad T B D R U N)
include h
omit [DecidableEq W] in
theorem parts {v : V} {L : Finset V} (lu : L ⊆ U) (vl : v ∈ L) :
    (free (flip R) U v L).card + (free R U v L).card = U.card - L.card ∧
    Disjoint (free (flip R) U v L) (free R U v L) := by
  have dis : Disjoint (free (flip R) U v L) (free R U v L) := by
    apply Finset.disjoint_left.mpr
    intro z hz m
    have ne : v ≠ z := by rintro rfl;exact (mem_sdiff.mp m).2 vl
    obtain ⟨zu,d⟩ := mem_filter.mp (mem_sdiff.mp m).1
    exact (h.tour.arc (lu vl) zu ne).mp d (mem_filter.mp (mem_sdiff.mp hz).1).2
  refine ⟨?_,dis⟩
  rw [←card_union_of_disjoint dis,←card_sdiff_of_subset lu]
  congr 1
  ext z
  simp only [mem_union,free,wins,mem_sdiff,mem_filter,flip]
  by_cases zl : z ∈ L
  · simp [zl]
  have ne : v ≠ z := by rintro rfl;exact zl vl
  by_cases zu : z ∈ U
  · simp [zu,zl,h.tour.arc (lu vl) zu ne,em]
  simp [zu]

theorem block (co : o ∈ C) (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (inc : E ⊆ kids D o) (di : Disjoint C (side (flip D) B o))
    (do' : Disjoint C (group B o E))
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (qo : Quota (N+1) D R (group B o E) E P)
    (leaves : Leaves D R U N C (side (flip D) B o) (group B o E) f)
    (left : (side (flip D) B o).card+A ≤ (free (flip R) U (f o) (C.image f)).card)
    (right : (group B o E).card+P ≤ (free R U (f o) (C.image f)).card) : False := by
  let X := side (flip D) B o
  let Y := group B o E
  let M := U \ C.image f
  let L := free (flip R) U (f o) (C.image f)
  let H := free R U (f o) (C.image f)
  have lu : L ⊆ M := sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  have hu : H ⊆ M := sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  have yo : Y ⊆ side D B o := by
    intro z hz
    obtain ⟨x,hx,i⟩ := mem_group.mp hz
    exact mem_group.mpr ⟨x,inc hx,i⟩
  have xy : Disjoint X Y := (apart h o).symm.mono_right yo
  have dy : Disjoint (C ∪ X) Y := Finset.disjoint_union_left.mpr ⟨do',xy⟩
  have size := card_le_univ (C ∪ X ∪ Y)
  rw [card_union_of_disjoint dy,card_union_of_disjoint di,h.order] at size
  change C.card + X.card + Y.card ≤ N+1 at size
  have cp := card_pos.mpr (show C.Nonempty from ⟨_,co⟩)
  have ms : M.card = 2*N-C.card := by
    unfold M;rw [card_sdiff_of_subset fu,h.host,cf.size]
  obtain ⟨count,sep⟩ := parts h fu (mem_image_of_mem _ co)
  rw [h.host,cf.size] at count
  change L.card + H.card = _ at count
  obtain ⟨g,k,cg,ck,gm,km,gl,kh,sk⟩ := pair h.ih (h.tour.restrict (show M ⊆ U from sdiff_subset))
    lu hu sep qi qo (group_roots h.cut (adj h.rev)) (group_roots h.cut (fun x i => adj h x (inc i)))
    left right (by change X.card+Y.card ≤ _;omega) (by change N+X.card+Y.card ≤ _;omega)
    (by change 2*X.card ≤ L.card ∨ 2*Y.card ≤ H.card;omega)
  obtain ⟨l,cl,lf,lg⟩ := graft h.rev (Subset.refl _) cf.reverse di cg.reverse
    (Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp (gm j)).2 i) (gl.trans sdiff_subset)
  have eq : (C ∪ X).image l = C.image f ∪ X.image g := by
    unfold X side;rw [image_union,image_congr lf,image_congr lg]
  have ds : Disjoint ((C ∪ X).image l) (Y.image k) := by
    rw [eq]
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp (km j)).2 i,sk⟩
  obtain ⟨b,cb,bl,bk⟩ := graft h inc cl.reverse dy ck ds (by
    rw [lf o co];exact kh.trans sdiff_subset)
  apply missing_leaf h cb
  · rw [image_union,image_congr bl,image_congr bk]; change (C ∪ X).image l ∪ Y.image k ⊆ U;rw [eq]
    exact union_subset (union_subset fu (gm.trans sdiff_subset)) (km.trans sdiff_subset)
  · intro x nx
    obtain ⟨s,t,w⟩ := leaves x nx
    refine ⟨s,t,fun y d => ?_⟩
    obtain ⟨yc,le⟩ := w y d
    have j := mem_union_left X yc
    rw [bl y j,lf y yc]
    exact ⟨mem_union_left _ j,le⟩

theorem gap {v : V} (vu : v ∈ U)
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (qo : Quota (N+1) D R (side D B o) (kids D o) P)
    (ok : (side (flip D) B o).card+A ≤ (wins (flip R) U v).card) :
    (wins R U v).card < (side D B o).card+P := by
  by_contra! high
  have one : CopyOn D R {o} (fun _ => v) := by
    constructor
    · simp
    · intro i j a b d
      simp only [mem_singleton] at a b
      subst i;subst j;exact (h.ori.irr o d).elim
  apply block h (mem_singleton_self o) one (by simpa using vu) (Subset.refl _)
    (by simpa using out h.rev o) (by simpa [side] using out h o) qi qo
  · intro x nx
    have e := whole h.rev o
    rw [singleton_union,insert_union] at nx
    exact (nx (show x ∈ insert o (side (flip D) B o ∪ side (flip (flip D)) B o) by rw [e];exact mem_univ _)).elim
  · simpa only [free,image_singleton,sdiff_singleton_eq_erase,erase_eq_of_notMem
      (show v ∉ wins (flip R) U v from fun m => h.tour.irrefl vu (mem_filter.mp m).2)] using ok
  · simpa only [side,free,image_singleton,sdiff_singleton_eq_erase,erase_eq_of_notMem
      (show v ∉ wins R U v from fun m => h.tour.irrefl vu (mem_filter.mp m).2)] using high
end SumnerCut.Mixed

/- Section: Jump -/
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}
variable [DecidableRel R]

def low (R : V → V → Prop) [DecidableRel R] (U : Finset V) (k : ℕ) :=
  U.filter fun x => k ≤ (wins (flip R) U x).card

def Trim (D : W → W → Prop) (X J : Finset W) : Prop :=
  J ⊆ X ∧ ∀ x ∈ J, (¬∃ z, D z x) ∧ (∀ a b, D x a → D x b → a=b) ∧
    ∀ y, D x y → y ∈ X \ J

variable (h : Bad T B D R U N)
include h

theorem jumpOn {L : Finset V} (e : D o u) (mx : ∀ x ∈ kids D o, (B o x).card ≤ (B o u).card)
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (qa : A < (side (flip D) B o).card)
    (qo : Quota (N+1) D R (side D B o) (kids D o) P)
    (ls : L ⊆ low R U ((side (flip D) B o).card+A))
    (eligible : 2*(side D B o).card ≤ L.card + 2*J.card)
    (trim : Trim D (B o u) J)
    (high : J.Nonempty → ∀ v ∈ L,
       N ≤ (wins (flip R) U v).card) :
    N + J.card + 2 ≤ (B o u).card + A + P := by
  let Z := B o u \ J
  let K := (kids D o).erase u
  let Y := group B o K
  let C := insert o Z
  let F := C ∪ Y
  have sub : K ⊆ kids D o := erase_subset _ _
  have left := sizes h o
  have split := sizeBranch h e
  change (side D B o).card = (B o u).card + Y.card at split
  have uz : u ∈ Z := mem_sdiff.mpr ⟨(h.cut (h.ori.edge e)).inside,
    fun m => (trim.2 u m).1 ⟨o,e⟩⟩
  have zo : Z ⊆ side D B o := sdiff_subset.trans (subset_branch (kid.mpr e))
  have yo : Y ⊆ side D B o := by rw [(splitBranch h e).1];exact subset_union_right
  have co : o ∈ C := mem_insert_self _ _
  have uc : u ∈ C := mem_insert_of_mem uz
  have cf : C ⊆ F := subset_union_left
  have ci : Disjoint C (side (flip D) B o) := Finset.disjoint_left.mpr (by
    intro x m i
    rcases mem_insert.mp m with rfl|m
    · exact out h.rev _ i
    exact disjoint_left.mp (apart h _) (zo m) i)
  have cy : Disjoint C Y := Finset.disjoint_left.mpr (by
    intro x m i
    rcases mem_insert.mp m with rfl|m
    · exact out h _ (yo i)
    exact disjoint_left.mp (splitBranch h e).2 (mem_sdiff.mp m).1 i)
  have fi : Disjoint F (side (flip D) B o) :=
    Finset.disjoint_union_left.mpr ⟨ci,(apart h _).mono_left yo⟩
  have oz : o ∉ Z := fun m => out h _ (zo m)
  have zc : Z.card = (B o u).card-J.card := card_sdiff_of_subset trim.1
  have cc : C.card = Z.card+1 := card_insert_of_notMem oz
  have fc : F.card = C.card+Y.card := card_union_of_disjoint cy
  have zp := card_pos.mpr (show Z.Nonempty from ⟨u,uz⟩)
  have lu : L ⊆ U := ls.trans (filter_subset _ _)
  have jle := card_le_card trim.1
  obtain ⟨g,cg,gl⟩ := h.ih F L (by omega) (h.tour.restrict lu) (by omega)
    (fun _ => card_pos.mp (by omega))
  have gu := gl.trans lu
  have gc := cg.restrict cf
  have vo := gl (mem_image_of_mem _ (cf co))
  have vu := lu vo
  have gap' := gap h vu qi qo (mem_filter.mp (ls vo)).2
  have total := h.tour.degrees vu
  rw [h.host] at total
  have coverJ : ∀ x ∉ F ∪ side (flip D) B o, x ∈ J := by
    intro x nx
    by_contra nj
    have m : x ∈ insert o (side D B o ∪ side (flip D) B o) := by rw [whole h o];exact mem_univ _
    apply nx
    rcases mem_insert.mp m with eq|s
    · exact mem_union_left _ (cf (eq.symm ▸ co))
    rcases mem_union.mp s with r|i
    · rw [(splitBranch h e).1] at r
      rcases mem_union.mp r with t|t
      · exact mem_union_left _ (cf (mem_insert_of_mem (mem_sdiff.mpr ⟨t,nj⟩)))
      exact mem_union_left _ (mem_union_right _ t)
    exact mem_union_right _ i
  have leaf (x) (m : x ∈ J) : (¬∃ z, D z x) ∧ (∀ a b, D x a → D x b → a=b) ∧
      ∀ y, D x y → y ∈ C ∧ N ≤ (wins (flip R) U (g y)).card := by
    obtain ⟨a,b,c⟩ := trim.2 x m
    refine ⟨a,b,fun y d => ?_⟩
    have yc : y ∈ C := mem_insert_of_mem (c y d)
    exact ⟨yc,high ⟨x,m⟩ _ (gl (mem_image_of_mem _ (cf yc)))⟩
  let M := wins (flip R) U (g o)
  have full : (M \ F.image g).card < (side (flip D) B o).card + A := by
    by_contra! big
    have q0 := tailQ h (o:=o) (empty_subset _)
    apply block h (cf co) cg gu (empty_subset _) fi (by rw [group_zero];simp) qi q0 _ big
    · rw [group_zero,card_empty];omega
    intro x nx
    obtain ⟨a,b,c⟩ := leaf x (coverJ x (fun m => nx (mem_union_left _ m)))
    exact ⟨a,b,fun y d => ⟨cf (c y d).1,(c y d).2⟩⟩
  have le := le_card_sdiff (Y.image g) (M \ C.image g)
  rw [(cg.restrict (show Y ⊆ F from subset_union_right)).size,sdiff_sdiff_left] at le
  have eq : C.image g ⊔ Y.image g = F.image g := by unfold F;rw [image_union];rfl
  rw [eq] at le
  have count := (parts h ((image_mono _ cf).trans gu) (mem_image_of_mem g co)).1
  rw [gc.size,h.host] at count
  change (M \ C.image g).card + _ = _ at count
  have qy := basic h sub (P:=(B o u).card) (fun x hx => by have := mx x (sub hx);omega)
  have small : (M \ C.image g).card < (side (flip D) B o).card + A := by
    by_contra! big
    apply block h co gc ((image_mono _ cf).trans gu) sub ci cy qi qy _ big
    · change Y.card+_ ≤ _
      omega
    intro x nx
    apply leaf x
    apply coverJ x
    unfold F
    rwa [union_right_comm]
  have ne : u ≠ o := (h.ori.edge e).ne.symm
  have nov : g o ∉ M := fun t => h.tour.irrefl vu (mem_filter.mp t).2
  have nu : g u ∉ M := fun t =>
    (h.tour.arc vu (gu (mem_image_of_mem g (cf uc))) (fun l => ne (cg.inj (cf uc) (cf co) l.symm))).mp
      (gc.arcs co uc e) (mem_filter.mp t).2
  have red : M \ (Z.erase u).image g ⊆ M \ C.image g := by
    intro z m
    obtain ⟨i,j⟩ := mem_sdiff.mp m
    refine mem_sdiff.mpr ⟨i,?_⟩
    intro t
    obtain ⟨x,hx,rfl⟩ := mem_image.mp t
    rcases mem_insert.mp hx with rfl|r
    · exact nov i
    exact j (mem_image_of_mem _ (mem_erase.mpr ⟨by rintro rfl;exact nu i,r⟩))
  have reserve := (le_card_sdiff ((Z.erase u).image g) M).trans (card_le_card red)
  have zsub : Z.erase u ⊆ C := (erase_subset _ _).trans (subset_insert _ _)
  rw [(gc.restrict zsub).size,card_erase_of_mem uz] at reserve
  change (wins R U (g o)).card + M.card + 1 = _ at total
  omega
theorem jump (e : D o u) (mx : ∀ x ∈ kids D o, (B o x).card ≤ (B o u).card)
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (qa : A < (side (flip D) B o).card)
    (qo : Quota (N+1) D R (side D B o) (kids D o) P)
    (eligible : 2*(side D B o).card ≤ (low R U ((side (flip D) B o).card+A)).card)
    (trim : Trim D (B o u) J)
    (high : J.Nonempty → ∀ v ∈ low R U ((side (flip D) B o).card+A),
       N ≤ (wins (flip R) U v).card) :
    N + J.card + 2 ≤ (B o u).card + A + P := by
  exact jumpOn h e mx qi qa qo (Subset.refl _) (eligible.trans (Nat.le_add_right _ _)) trim high
end SumnerCut.Mixed

/- Section: Sweep -/
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}
variable [DecidableRel R]
def eligible (D : W → W → Prop) (B : W → W → Finset W) (R : V → V → Prop)
    [DecidableRel R] (U : Finset V) (o : W) (A : ℕ) :=
  2*(side D B o).card ≤ (low R U ((side (flip D) B o).card+A)).card

variable (h : Bad T B D R U N)
include h
omit h [DecidableEq V] [DecidableRel R] in
theorem largest (pos : 0 < (side D B o).card) :
    ∃ u, D o u ∧ ∀ x ∈ kids D o, (B o x).card ≤ (B o u).card := by
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨x,hx,_⟩ := mem_group.mp hz
  obtain ⟨u,m,a⟩ := exists_max_image (kids D o) (fun t => (B o t).card) ⟨x,hx⟩
  exact ⟨u,kid.mp m,a⟩

theorem eitherSide (o : W) (ai : A ≤ (side (flip D) B o).card) (po : P ≤ (side D B o).card) :
    eligible D B R U o A ∨ eligible (flip D) B (flip R) U o P := by
  let L := low R U ((side (flip D) B o).card+A)
  let H := low (flip R) U ((side D B o).card+P)
  have size := sizes h o
  have sub : U ⊆ L ∪ H := by
    intro z hz
    have s := h.tour.degrees hz
    rw [h.host] at s
    by_cases m : (side (flip D) B o).card+A ≤ (wins (flip R) U z).card
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,m⟩)
    have b : (side D B o).card+P ≤ (wins R U z).card := by omega
    exact mem_union_right _ (mem_filter.mpr ⟨hz,b⟩)
  have l := (card_le_card sub).trans (card_union_le _ _)
  rw [h.host] at l
  change 2*(side D B o).card ≤ L.card ∨ 2*(side (flip D) B o).card ≤ H.card
  omega

theorem twoLists {b : ℕ}
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (qo : Quota (N+1) D R (side D B o) (kids D o) P)
    (ai : A < (side (flip D) B o).card) (po : P < (side D B o).card)
    (maxi : ∀ x, T.Adj o x → (B o x).card ≤ b) :
    N+2 ≤ b+A+P := by
  rcases eitherSide h o ai.le po.le with el|el
  · obtain ⟨u,e,m⟩ := largest (D:=D) (B:=B) (o:=o) (by omega)
    have l := jump h e m qi ai qo el (J:=∅) ⟨empty_subset _,by simp⟩ (by simp)
    rw [card_empty] at l
    have le := maxi _ (h.ori.edge e)
    omega
  · obtain ⟨u,e,m⟩ := largest (D:=flip D) (B:=B) (o:=o) (by omega)
    have l := jump h.rev e m qo.reverse po qi.reverse el (J:=∅) ⟨empty_subset _,by simp⟩ (by simp)
    rw [card_empty] at l
    have le := maxi _ (h.ori.reverse.edge e)
    omega

omit [DecidableRel R] in
theorem trimNeg (e : D o u) :
    Trim D (B o u) (negativeLeaves D (B o u) u) := by
  have c := h.cut (h.ori.edge e)
  refine ⟨(filter_subset _ _).trans (filter_subset _ _),?_⟩
  intro x hx
  obtain ⟨xs,ne,no,uniq⟩ := mem_filter.mp (mem_filter.mp hx).1
  have near (y) (a : T.Adj x y) : y ∈ B o u := by
    by_contra out
    exact ne (c.cross xs out a).1
  refine ⟨fun ⟨z,d⟩ => no ⟨z,near _ (h.ori.edge d).symm,d⟩,
    fun a b da db => uniq a (near _ (h.ori.edge da)) b (near _ (h.ori.edge db)) da db,?_⟩
  intro y d
  exact mem_sdiff.mpr ⟨near _ (h.ori.edge d),fun m =>
    (mem_filter.mp (mem_filter.mp m).1).2.2.1 ⟨x,xs,d⟩⟩

theorem forceChild (e : D o u) (mx : ∀ x ∈ kids D o, (B o x).card ≤ (B o u).card)
    (half : 2*(B o u).card ≤ N+1)
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (ai : A < (side (flip D) B o).card) (el : eligible D B R U o A) :
    (∃ y, D u y) ∧ ∀ z ∈ low R U ((side (flip D) B o).card+A),
      (wins R U z).card+3 ≤ 2*(B o u).card := by
  let X := B o u
  let s := (group B o ((kids D o).erase u)).card
  let p := reachQuota D X u
  let r := max (p-s) (s-2)
  have ux : u ∈ X := (h.cut (h.ori.edge e)).inside
  obtain ⟨q,bound⟩ := reach_lemma h.tree h.ori h.ih ux half
  have qo : Quota (N+1) D R (side D B o) (kids D o) r :=
    appendQ h e q (tailQ h (erase_subset _ _))
  have first := jump h e mx qi ai qo el (J:=∅) ⟨empty_subset _,by simp⟩ (by simp)
  rw [card_empty] at first
  have split : (side D B o).card = X.card+s := sizeBranch h e
  have sz := sizes h o
  change N+0+2 ≤ X.card+A+r at first
  have large : r = p-s ∧ s+2 ≤ p := by unfold r at *;omega
  have le : p ≤ X.card-2 := bound.trans (Nat.sub_le _ _)
  have cap : ∀ z ∈ low R U ((side (flip D) B o).card+A),
      (wins R U z).card+3 ≤ 2*X.card := by
    intro z hz
    obtain ⟨zu,c⟩ := mem_filter.mp hz
    have g := gap h zu qi qo c
    omega
  refine ⟨?_,cap⟩
  by_contra! sink
  have mark := (marked_sink h.tree h.ori h.ih ux half (fun x _ => sink x)).2
  have pj : p ≤ (negativeLeaves D X u).card := mark.trans (min_le_right _ _)
  have next := jump h e mx qi ai qo el (trimNeg h e) (by
    intro _ z hz
    have c := cap z hz
    have d := h.tour.degrees (mem_filter.mp hz).1
    rw [h.host] at d
    change 2*X.card ≤ _ at half
    omega)
  change N + (negativeLeaves D X u).card + 2 ≤ X.card+A+r at next
  omega
end SumnerCut.Mixed

/- Section: Descent -/
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R U N)
include h

theorem inheritChild (e : D o u) (half : 2*(B o u).card ≤ N+1)
    (child : ∃ y, D u y) (el : eligible D B R U o A)
    (cap : ∀ z ∈ low R U ((side (flip D) B o).card+A),
      (wins R U z).card+3 ≤ 2*(B o u).card) :
    (side D B u).card < (side D B o).card ∧ 0 < (side D B u).card ∧
    (∀ x ∈ kids D u, 2*(B u x).card ≤ N+1) ∧
    ∃ a, a < (side (flip D) B u).card ∧
      Quota (N+1) D R (side (flip D) B u) (kids (flip D) u) a ∧ eligible D B R U u a := by
  obtain ⟨y,d⟩ := child
  have pos := card_pos.mpr (show (side D B u).Nonempty from
    ⟨y,group_roots h.cut (adj h) (kid.mpr d)⟩)
  have b := opposite_card h.tree h.cut (h.ori.edge e)
  rw [h.order] at b
  have ord := sizes h u
  have old := sizeBranch h e
  let K := (kids (flip D) u).erase o
  let s := (group B u K).card
  have split : (side (flip D) B u).card = (B u o).card+s := sizeBranch h.rev e
  have small (x) (m : x ∈ kids D u) : 2*(B u x).card ≤ N+1 := by
    have ne : x ≠ o := by rintro rfl;exact h.ori.no e (kid.mp m)
    have lt := card_lt_card (child_smaller h.tree h.cut (h.ori.edge e) (adj h x m) ne)
    omega
  have maxi : ∀ x, T.Adj u x → (B u x).card ≤ (B u o).card := by
    intro x hx
    by_cases ne : x=o
    · rw [ne]
    have lt := card_lt_card (child_smaller h.tree h.cut (h.ori.edge e) hx ne)
    omega
  have one := h.ih.reverse.elementary (show (B u o).card < N+1 by omega)
    (singleton_subset_iff.mpr (h.cut (h.ori.edge e).symm).inside)
  let a := max ((B u o).card-2-s) (s-2)
  have qi : Quota (N+1) D R (side (flip D) B u) (kids (flip D) u) a :=
    (appendQ h.rev (o:=u) (u:=o) e one (tailQ h.rev (erase_subset _ _))).reverse
  have qo : Quota (N+1) D R (side D B u) (kids D u) ((side D B u).card-2) :=
    tailQ h (Subset.refl _)
  have ai : a < (side (flip D) B u).card := by unfold a;omega
  have jump' := twoLists h qi qo ai (by omega) maxi
  have exactA : (side (flip D) B u).card+a+2 = 2*(B u o).card := by unfold a at *;omega
  have sub : low R U ((side (flip D) B o).card+A) ⊆ low R U ((side (flip D) B u).card+a) := by
    intro z hz
    have c := cap z hz
    have zu := (mem_filter.mp hz).1
    have total := h.tour.degrees zu
    rw [h.host] at total
    exact mem_filter.mpr ⟨zu,by omega⟩
  refine ⟨by omega,pos,small,a,ai,qi,?_⟩
  exact le_trans (show 2*(side D B u).card ≤ 2*(side D B o).card by omega)
    (le_trans el (card_le_card sub))

theorem descent (pos : 0 < (side D B o).card)
    (half : ∀ x ∈ kids D o, 2*(B o x).card ≤ N+1)
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (ai : A < (side (flip D) B o).card) :
    (low R U ((side (flip D) B o).card+A)).card < 2*(side D B o).card := by
  suffices go : ∀ k : ℕ, ∀ t : W, (side D B t).card = k → 0 < k →
      (∀ x ∈ kids D t, 2*(B t x).card ≤ N+1) →
      ∀ a, Quota (N+1) D R (side (flip D) B t) (kids (flip D) t) a →
      a < (side (flip D) B t).card → ¬eligible D B R U t a from
    lt_of_not_ge (go _ o rfl pos half A qi ai)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro t eq p bound a q l el
    obtain ⟨r,e,m⟩ := largest (D:=D) (B:=B) (o:=t) (by omega)
    have sm := bound r (kid.mpr e)
    obtain ⟨child,cap⟩ := forceChild h e m sm q l el
    obtain ⟨lt,p',half',a',l',q',el'⟩ := inheritChild h e sm child el cap
    exact ih _ (lt.trans_eq eq) r rfl p' half' a' q' l' el'

omit [DecidableRel R] in
theorem pure_centroid (c : Centroid T B o) :
    (∀ x, ¬D x o) ∨ (∀ x, ¬D o x) := by
  classical
  by_contra! mix
  obtain ⟨⟨x,xi⟩,⟨y,yo⟩⟩ := mix
  have i := card_pos.mpr (show (side (flip D) B o).Nonempty from
    ⟨x,group_roots h.cut (adj h.rev) (kid.mpr xi)⟩)
  have d := card_pos.mpr (show (side D B o).Nonempty from
    ⟨y,group_roots h.cut (adj h) (kid.mpr yo)⟩)
  have a : (side (flip D) B o).card-2 < (side (flip D) B o).card := by omega
  have p : (side D B o).card-2 < (side D B o).card := by omega
  rcases eitherSide h o a.le p.le with el|el
  · have q := (tailQ h.rev (o:=o) (Subset.refl _)).reverse
    exact (not_lt_of_ge el) (descent h d (fun z m => (c (adj h z m)).trans_eq h.order) q a)
  · have q := (tailQ h (o:=o) (Subset.refl _)).reverse
    exact (not_lt_of_ge el) (descent h.rev i (fun z m => (c (adj h.rev z m)).trans_eq h.order) q p)
end SumnerCut.Mixed

/- Section: Neigh -/
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}

/-- The mixed neighbour restriction uses a quota for the complement as
a separate input. No assumption that its order is at most n/2. -/
theorem neighbour [DecidableRel R] (h : Bad T B D R U N)
    (e : D o u) (half : 2*(B o u).card ≤ N+1) (mixed : ∃ y, D u y)
    (comp : Quota (N+1) D R (B u o) {o} A) (small : A ≤ (B u o).card-2)
    (leaves : A ≤ (negativeLeaves (flip D) (B u o) o).card) :
    (B o u).card ≤ A ∧
    (low (flip R) U N).card + 2*(negativeLeaves (flip D) (B u o) o).card <
      2*(side (flip D) B u).card ∧
    (low (flip R) U N).card+A+4 ≤ 2*(B u o).card ∧
    (A < (negativeLeaves (flip D) (B u o) o).card →
      (low (flip R) U N).card+A+6 ≤ 2*(B u o).card) := by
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
  let H := low (flip R) U N
  let J := negativeLeaves (flip D) (B u o) o
  have cap : H.card + 2*J.card < 2*(side (flip D) B u).card := by
    by_contra! hi
    have mx : ∀ x ∈ kids (flip D) u, (B u x).card ≤ (B u o).card :=
      fun x m => maxi x (adj h.rev x m)
    have sub : H ⊆ low (flip R) U ((side D B u).card+((side D B u).card-2)) := by
      intro z hz
      obtain ⟨zu,c⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨zu,le_trans (by omega) c⟩
    have j := jumpOn h.rev (o:=u) (u:=o) e mx qo.reverse (by
      change (side D B u).card-2 < (side D B u).card;omega) qi.reverse sub hi
      (trimNeg h.rev (o:=u) (u:=o) e) (fun _ _ hz => (mem_filter.mp hz).2)
    unfold J at *
    omega
  have lower : (B o u).card ≤ A := by
    by_contra! lt
    have cover : U ⊆ H ∪ low R U ((side (flip D) B u).card+a) := by
      intro z hz
      have deg := h.tour.degrees hz
      rw [h.host] at deg
      by_cases c : N ≤ (wins R U z).card
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,c⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hz,by omega⟩)
    have count := (card_le_card cover).trans (card_union_le _ _)
    rw [h.host] at count
    have desc := descent h pos bound qi ai
    omega
  change A ≤ J.card at leaves
  exact ⟨lower,cap,by change H.card+_+_ ≤ _;omega,fun (l : A < J.card) => by change H.card+_+_ ≤ _;omega⟩
end SumnerCut.Mixed

/- Section: Pure -/
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}
theorem chargeExact (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    {X : Finset W} {r : W} (rx : r ∈ X)
    (notLeaf : r ∉ outLeaves (flip D) (reach (flip D) X r)) :
    (outLeaves (flip D) (reach (flip D) X r)).card ≤
      (negativeLeaves D X r).card + (missed D X r).card := by
  classical
  let I := reach (flip D) X r
  let L := outLeaves (flip D) I
  let J := negativeLeaves D X r
  let M := missed D X r
  let F := L \ J
  have orient : ∀ ⦃x y⦄, flip D x y → T.Adj x y ∧ ¬flip D y x :=
    fun _ _ a => ⟨ori.reverse.edge a,ori.reverse.no a⟩
  obtain ⟨par,rank,_,arc⟩ := Outward.parent tree orient (reach_outward (D:=flip D) rx)
  have extra : ∀ z ∈ F, ∃ b ∈ M, D z b := by
    intro z hz
    obtain ⟨l,no⟩ := mem_sdiff.mp hz
    have nr : z ≠ r := by rintro rfl; exact notLeaf l
    have zi : z ∈ I := outLeaves_subset l
    have zx := reach_subset zi
    have src := (outLeaves_reach zi).mp l
    obtain ⟨b,bx,zb,bi⟩ : ∃ b ∈ X, D z b ∧ b ∉ I := by
      by_contra! all
      apply no
      obtain ⟨y,yi,d⟩ := (reach_outward (D:=flip D) rx).incoming z zi nr
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨zx,nr,?_,?_⟩,y,reach_subset yi,d⟩
      · rintro ⟨b,hb,db⟩
        exact src ⟨b,hb,db⟩
      · intro a ha b hb da db
        have ai := all a ha da
        have bi := all b hb db
        exact ((arc a ai z zi).mp da).2.symm.trans ((arc b bi z zi).mp db).2
    have av : Disjoint I (B z b) := reach_away cut ori.reverse zb zi bi
    have bo : b ∉ reach D X r := by
      intro h
      have zo := cross_reach ori cut zb (disjoint_left.mp av (reach_root rx)) h
      have m := mem_inter.mpr ⟨zo,zi⟩
      rw [reaches_meet tree cut ori rx,mem_singleton] at m
      exact nr m
    have bm : b ∈ M := miss_iff.mpr ⟨bx,bo,bi⟩
    exact ⟨b,bm,zb⟩
  have bound : F.card ≤ (M).card := by
    let _ : Nonempty W := ⟨r⟩
    choose! f fm fd using extra
    have inj : Set.InjOn f (↑F : Set W) := by
      intro x hx y hy eq
      have xi : x ∈ I := outLeaves_subset (mem_sdiff.mp hx).1
      have yi : y ∈ I := outLeaves_subset (mem_sdiff.mp hy).1
      have no : f x ∉ I := (miss_iff.mp (show f x ∈ M from fm x hx)).2.2
      have av : Disjoint I (B x (f x)) := reach_away cut ori.reverse (fd x hx) xi no
      have d := fd y hy
      rw [←eq] at d
      have c := cut (ori.edge (fd x hx))
      exact (c.cross c.inside (disjoint_left.mp av yi) (ori.edge d).symm).2.symm
    have eq := card_image_of_injOn inj
    rw [←eq]
    exact card_le_card (image_subset_iff.mpr fm)
  have le := le_card_sdiff J L
  change L.card ≤ J.card + M.card
  unfold F at bound
  omega

theorem sourceNeighbour [DecidableRel R] (h : Bad T B D R U N)
    (src : ∀ z, ¬D z o) (e : D o u) (half : 2*(B o u).card ≤ N+1) (mixed : ∃ y, D u y)
    (comp : Quota (N+1) D R (B u o) {o} (reachQuota D (B u o) o)) :
    (B o u).card ≤ reachQuota D (B u o) o ∧
    (low (flip R) U N).card + reachQuota D (B u o) o + 6 ≤ 2*(B u o).card := by
  let X := B u o
  let J := negativeLeaves (flip D) X o
  let a := reachQuota D X o
  have ox : o ∈ X := (h.cut (h.ori.edge e).symm).inside
  have small : a ≤ X.card-2 := (quota_bound h.tree h.ori h.cut ox).trans (Nat.sub_le _ _)
  have pos := card_pos.mpr (show (B o u).Nonempty from ⟨_,(h.cut (h.ori.edge e)).inside⟩)
  have le : a=0 ∨ a<J.card := by
    have i := card_le_card (outLeaves_subset.trans
      (sink_single (D:=flip D) (S:=X) (top:=o) (fun z _ => src z)) :
      outLeaves (flip D) (reach (flip D) X o) ⊆ _)
    rw [card_singleton] at i
    by_cases m : o ∈ outLeaves D (reach D X o)
    · have sink := (outLeaves_reach (reach_root ox)).mp m
      have l := card_le_card (outLeaves_subset.trans
        (sink_single (D:=D) (S:=X) (top:=o) (fun z hz d => sink ⟨z,hz,d⟩)) :
        outLeaves D (reach D X o) ⊆ _)
      rw [card_singleton] at l
      left; unfold a reachQuota;omega
    have k := chargeExact h.tree h.ori.reverse h.cut ox m
    rw [missed_reverse] at k
    change (outLeaves D (reach D X o)).card ≤ J.card + (missed D X o).card at k
    unfold a reachQuota
    omega
  have aj : a ≤ J.card := by omega
  obtain ⟨lower,_,_,upper⟩ := neighbour h e half mixed comp small aj
  change (B o u).card ≤ a at lower
  exact ⟨lower,upper (show a < J.card by omega)⟩

theorem balancedSink (h : Bad T B D R U N) (src : ∀ z, ¬D z o) (e : D o u)
    (equal : 2*(B o u).card = N+1) : ∀ z, ¬D u z := by
  classical
  by_contra! child
  have b := opposite_card h.tree h.cut (h.ori.edge e)
  rw [h.order] at b
  have ox := (h.cut (h.ori.edge e).symm).inside
  obtain ⟨q,bound⟩ := reach_lemma h.tree h.ori h.ih ox (by omega)
  have le := (sourceNeighbour h src e equal.le child q).1
  omega
end SumnerCut.Mixed

/- Section: Bridge -/
open Finset SimpleGraph SumnerUniversalTournamentConjecture
namespace SumnerCut.Mixed

theorem ofFirst {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} {B : W → W → Finset W} {D : Digraph W}
    {R : V → V → Prop} {N : ℕ} (a : First T B D R N) :
    Bad T B D.Adj R univ N :=
  ⟨a.tree,a.branches,⟨fun _ _ => a.orient.1 _ _,fun _ _ => a.orient.2 _ _⟩,
    a.tournament,a.order,by rw [card_univ,a.host],a.bound,a.ih,a.missing⟩

theorem source_suffices
    (source : ∀ {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
      (T : SimpleGraph W) (B : W → W → Finset W) (D R) (N : ℕ),
      Bad T B D R (univ : Finset V) N → ∀ o, Centroid T B o → (∀ x, ¬D x o) → False) :
    ∀ (n : ℕ), 2 ≤ n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = n → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * n - 2 → G.IsTournament → Embeds D G := by
  apply reduction
  intro W V _ _ _ _ T B D R N a o c
  have bad := ofFirst a
  rcases pure_centroid bad c with s|s
  · exact source T B D.Adj R N bad o c s
  · exact source T B (flip D.Adj) (flip R) N bad.rev o c s

end SumnerCut.Mixed

#print axioms SumnerCut.Mixed.Bad.rev
#print axioms SumnerCut.Mixed.kid
#print axioms SumnerCut.Mixed.adj
#print axioms SumnerCut.Mixed.apart
#print axioms SumnerCut.Mixed.out
#print axioms SumnerCut.Mixed.whole
#print axioms SumnerCut.Mixed.sizes
#print axioms SumnerCut.Mixed.basic
#print axioms SumnerCut.Mixed.subset_branch
#print axioms SumnerCut.Mixed.tailQ
#print axioms SumnerCut.Mixed.appendQ
#print axioms SumnerCut.Mixed.splitBranch
#print axioms SumnerCut.Mixed.sizeBranch
#print axioms SumnerCut.Mixed.pair
#print axioms SumnerCut.Mixed.graft
#print axioms SumnerCut.Mixed.missing_leaf
#print axioms SumnerCut.Mixed.parts
#print axioms SumnerCut.Mixed.block
#print axioms SumnerCut.Mixed.gap
#print axioms SumnerCut.Mixed.jumpOn
#print axioms SumnerCut.Mixed.jump
#print axioms SumnerCut.Mixed.largest
#print axioms SumnerCut.Mixed.eitherSide
#print axioms SumnerCut.Mixed.twoLists
#print axioms SumnerCut.Mixed.trimNeg
#print axioms SumnerCut.Mixed.forceChild
#print axioms SumnerCut.Mixed.inheritChild
#print axioms SumnerCut.Mixed.descent
#print axioms SumnerCut.Mixed.pure_centroid
#print axioms SumnerCut.Mixed.neighbour
#print axioms SumnerCut.Mixed.chargeExact
#print axioms SumnerCut.Mixed.sourceNeighbour
#print axioms SumnerCut.Mixed.balancedSink
#print axioms SumnerCut.Mixed.ofFirst
#print axioms SumnerCut.Mixed.source_suffices
#check SumnerCut.Mixed.descent
#check SumnerCut.Mixed.pure_centroid
#check SumnerCut.Mixed.sourceNeighbour
#check SumnerCut.Mixed.source_suffices
