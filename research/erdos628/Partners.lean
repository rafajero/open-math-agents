import Block

/- Erdős 628 P3. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results. R2 and its colour interface are due to @aptimass.
   The critical-set extraction is from our PR 299239. Block.lean is P2.
   Transversals have their usual finite hypergraph meaning.
   Related special cases: Stiebitz (1988) and Kawarabayashi, Pedersen
   and Toft (2010), see Song's survey, Thm 2.2 and Prop 4.2 (b,c,h).
   All ranks in this file are induced chromatic numbers on finite sets. -/

namespace E628.Partners
open Finset E628.Block OMA.R_Erdos628_erdos_628_R2 OMA.R_Erdos628_erdos_628_R2_H2_R1

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W K B A X I J S T : Finset V} {a b : ℕ} {t x : V}

/-- A partner of B at t is an a-critical induced set meeting B only at t. -/
def Partner (W B : Finset V) (a : ℕ) (t : V) (A : Finset V) : Prop :=
  A ⊆ W ∧ Critical G A a ∧ A ∩ B = {t}

def Hits (W B : Finset V) (a : ℕ) (t : V) (S : Finset V) : Prop :=
  ∀ A, Partner G W B a t A → ∃ x ∈ A, x ∈ S

/-- A critical partner avoiding S exists whenever S fails to complete B minus t.
Only the original complement needs to be low. -/
theorem avoid (bal : a + b = rk G W + 1) (bw : B ⊆ W) (ht : t ∈ B)
    (lo : rk G (W \ B) < a) (sx : S ⊆ W \ B)
    (small : rk G (B.erase t ∪ S) < b) :
    ∃ A, Partner G W B a t A ∧ Disjoint A S := by
  let D := B.erase t ∪ S
  have dw : D ⊆ W := union_subset ((erase_subset _ _).trans bw) (sx.trans sdiff_subset)
  have h := runion G (W \ D) D
  rw [sdiff_union_of_subset dw] at h
  change rk G D < b at small
  obtain ⟨C,sub,rc,cc⟩ := rankCore (rankSmall G (rk G) (color_minimum G))
    (runion G) (show a ≤ rk G (W \ D) by omega)
  have cw : C ⊆ W := sub.trans sdiff_subset
  have tc : t ∈ C := by
    by_contra miss
    have cX : C ⊆ W \ B := by
      intro y hy
      exact mem_sdiff.mpr ⟨cw hy,fun yb => (mem_sdiff.mp (sub hy)).2
        (mem_union_left _ (mem_erase.mpr ⟨fun e => miss (e ▸ hy),yb⟩))⟩
    exact (not_le.mpr lo) (rc.ge.trans (rmono G cX))
  refine ⟨C,⟨cw,⟨rc,cc⟩,?_⟩,disjoint_left.mpr ?_⟩
  · ext y
    simp only [mem_inter,mem_singleton]
    exact ⟨fun ⟨yc,yb⟩ => by
      by_contra ne
      exact (mem_sdiff.mp (sub yc)).2 (mem_union_left _ (mem_erase.mpr ⟨ne,yb⟩)),
      by rintro rfl; exact ⟨tc,ht⟩⟩
  · exact fun _ hc hs => (mem_sdiff.mp (sub hc)).2 (mem_union_right _ hs)

/-- The search for a partition using a specified extension S.
The winning side is exactly the extended set. -/
theorem splitOfMiss (bw : B ⊆ W) (sx : S ⊆ W \ B)
    (high : b ≤ rk G (B.erase t ∪ S)) (hA : Partner G W B a t A)
    (miss : Disjoint A S) : a ≤ rk G (W \ (B.erase t ∪ S)) ∧ Split G W a b := by
  have sub : A ⊆ W \ (B.erase t ∪ S) := by
    intro y hy
    refine mem_sdiff.mpr ⟨hA.1 hy,?_⟩
    intro h
    rcases mem_union.mp h with e | s
    · have eq : y ∈ A ∩ B := mem_inter.mpr ⟨hy,(mem_erase.mp e).2⟩
      rw [hA.2.2] at eq
      exact (mem_erase.mp e).1 (mem_singleton.mp eq)
    · exact disjoint_left.mp miss hy s
  have dw := union_subset ((erase_subset t B).trans bw) (sx.trans sdiff_subset)
  have win := hA.2.1.1.ge.trans (rmono G sub)
  exact ⟨win, W \ (B.erase t ∪ S),sdiff_subset,win,by
    rw [Finset.sdiff_sdiff_eq_self dw]
    exact high⟩

/-- In a counterexample the b-extensions at t are exactly the sets hitting
every a-critical partner at t. No minimum-size requirement on B. -/
theorem extensionIffHits (bal : a + b = rk G W + 1) (ns : ¬ Split G W a b)
    (bw : B ⊆ W) (rb : b ≤ rk G B) (ht : t ∈ B) (sx : S ⊆ W \ B) :
    b ≤ rk G (B.erase t ∪ S) ↔ Hits G W B a t S := by
  constructor
  · intro h C hc
    by_contra! miss
    exact ns (splitOfMiss G bw sx h hc (disjoint_left.mpr miss)).2
  · intro hit
    by_contra! small
    have lo : rk G (W \ B) < a := by
      by_contra! h
      exact ns ⟨W \ B,sdiff_subset,h,by rw [Finset.sdiff_sdiff_eq_self bw]; exact rb⟩
    obtain ⟨C,hc,d⟩ := avoid G bal bw ht lo sx small
    obtain ⟨x,xc,xs⟩ := hit C hc
    exact disjoint_left.mp d xc xs

/-- After removing one indispensable point the partner can avoid all the others.
This direction does not assume failure of the desired partition. -/
theorem avoidExcept (bal : a + b = rk G W + 1) (bw : B ⊆ W) (ht : t ∈ B)
    (lo : rk G (W \ B) < a) (sx : S ⊆ W \ B)
    (drop : rk G (B.erase t ∪ S.erase x) < b) :
    ∃ C, Partner G W B a t C ∧ C ∩ S ⊆ {x} := by
  obtain ⟨C,hc,d⟩ := avoid G bal bw ht lo ((erase_subset _ _).trans sx) drop
  refine ⟨C,hc,?_⟩
  intro y hy
  obtain ⟨yc,ys⟩ := mem_inter.mp hy
  exact mem_singleton.mpr (by
    by_contra ne
    exact disjoint_left.mp d yc (mem_erase.mpr ⟨ne,ys⟩))

omit [Fintype V] in
theorem lowOutside (ns : ¬ Split G W a b) (bw : B ⊆ W) (rb : b ≤ rk G B) :
    rk G (W \ B) < a := by
  by_contra! h
  exact ns ⟨W \ B,sdiff_subset,h,by rw [Finset.sdiff_sdiff_eq_self bw]; exact rb⟩

/-- Every indispensable point of a successful replacement gives a new
partner with two controlled intersections unless a partition already exists. -/
theorem privatePartner (bal : a + b = rk G W + 1) (ns : ¬ Split G W a b)
    (bw : B ⊆ W) (rb : b ≤ rk G B) (ht : t ∈ B) (sx : S ⊆ W \ B)
    (high : b ≤ rk G (B.erase t ∪ S)) (drop : rk G (B.erase t ∪ S.erase x) < b) :
    ∃ C, Partner G W B a t C ∧ C ∩ S = {x} := by
  obtain ⟨C,hc,s⟩ := avoidExcept G bal bw ht (lowOutside G ns bw rb) sx drop
  obtain ⟨y,yc,ys⟩ := (extensionIffHits G bal ns bw rb ht sx).mp high C hc
  have h := mem_inter.mpr ⟨yc,ys⟩
  have e := mem_singleton.mp (s h)
  exact ⟨C,hc,Subset.antisymm s (singleton_subset_iff.mpr (e ▸ h))⟩

/-- A single-vertex replacement is legal precisely for the points common
to all partners. -/
theorem mandatory (bal : a + b = rk G W + 1) (ns : ¬ Split G W a b)
    (bw : B ⊆ W) (rb : b ≤ rk G B) (ht : t ∈ B) (hx : x ∈ W \ B) :
    b ≤ rk G (B.erase t ∪ {x}) ↔ ∀ C, Partner G W B a t C → x ∈ C := by
  rw [extensionIffHits G bal ns bw rb ht (singleton_subset_iff.mpr hx)]
  simp [Hits]

/-- A witness of rank a survives the removal of every prescribed
non-completing set, and both crossing bounds of P2 hold simultaneously. -/
theorem partnerFamily (bal : a + b = rk G W + 1) (ns : ¬ Split G W a b)
    (bw : B ⊆ W) (rb : rk G B = b) (ht : t ∈ B) (sx : S ⊆ W \ B)
    (small : rk G (B.erase t ∪ S) < b) :
    ∃ C, Partner G W B a t C ∧ Disjoint C S ∧
      a - 1 ≤ (C ∩ pool G (W \ B) B {t} b).card ∧
      b - 1 ≤ (B ∩ pool G (W \ C) C {t} a).card := by
  obtain ⟨C,hc,d⟩ := avoid G bal bw ht (lowOutside G ns bw rb.ge) sx small
  have st : Stable G {t} := by
    intro u hu v hv e
    exact e.ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)
  exact ⟨C,hc,d,crossBoth G bal ns hc.1 hc.2.1.1 bw rb hc.2.2.subset st⟩

/-- The signature of a colouring consists of the points in I that see
every available colour on K. -/
noncomputable def sig (K I : Finset V) (g : V → ℕ) : Finset V := by
  classical
  exact I.filter fun x => ∀ c ∈ K.image g, ∃ y ∈ K, G.Adj x y ∧ g y = c

omit [Fintype V] [DecidableEq V] in
theorem sigMem {g : V → ℕ} : x ∈ sig G K I g ↔
    x ∈ I ∧ ∀ c ∈ K.image g, ∃ y ∈ K, G.Adj x y ∧ g y = c := by
  classical
  unfold sig
  exact mem_filter

/-- All points of an independent block outside the signature can be
absorbed at the same time, without using any new colours. -/
theorem absorb {g : V → ℕ} (hg : Proper G K g) (st : Stable G I)
    (dis : Disjoint K I) :
    rk G (K ∪ (I \ sig G K I g)) ≤ (K.image g).card := by
  classical
  let D := I \ sig G K I g
  have can : ∀ x ∈ D, ∃ c ∈ K.image g, ∀ y ∈ K, G.Adj x y → g y ≠ c := by
    intro u hu
    obtain ⟨ui,no⟩ := mem_sdiff.mp hu
    have h : ¬ (∀ j ∈ K.image g, ∃ y ∈ K, G.Adj u y ∧ g y = j) :=
      fun q => no ((sigMem G).mpr ⟨ui,q⟩)
    push Not at h
    exact h
  choose! c cc ok using can
  let f := fun u => if u ∈ K then g u else c u
  have eq : ∀ u ∈ K, f u = g u := fun _ h => if_pos h
  have neq : ∀ u ∈ D, f u = c u :=
    fun _ h => if_neg (fun z => disjoint_left.mp dis z (mem_sdiff.mp h).1)
  have proper : Proper G (K ∪ D) f := by
    intro u hu v hv uv
    rcases mem_union.mp hu with uk|ud <;> rcases mem_union.mp hv with vk|vd
    · rw [eq u uk,eq v vk]
      exact hg _ uk _ vk uv
    · rw [eq u uk,neq v vd]
      exact ok v vd u uk uv.symm
    · rw [neq u ud,eq v vk]
      exact (ok u ud v vk uv).symm
    · exact False.elim (st _ (mem_sdiff.mp ud).1 _ (mem_sdiff.mp vd).1 uv)
  have sub : (K ∪ D).image f ⊆ K.image g := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    rcases mem_union.mp hu with uk|ud
    · rw [eq u uk]
      exact mem_image_of_mem _ uk
    · rw [neq u ud]
      exact cc _ ud
  exact le_trans ((color_minimum G (K ∪ D)).2 ⟨f,proper,rfl⟩) (card_le_card sub)

/-- A block admits a low extension exactly when a colouring can be
chosen with none of the proposed new vertices seeing the entire palette. -/
theorem lowIffAvoidSig (base : rk G K + 1 = b) (st : Stable G I)
    (dis : Disjoint K I) (si : S ⊆ I) :
    rk G (K ∪ S) < b ↔ ∃ g, Proper G K g ∧ (K.image g).card = rk G K ∧
      Disjoint S (sig G K I g) := by
  classical
  constructor
  · intro low
    obtain ⟨g,hg,eq⟩ := (color_minimum G (K ∪ S)).1
    change ((K ∪ S).image g).card = rk G (K ∪ S) at eq
    have pk : Proper G K g := fun u hu v hv => hg u (mem_union_left _ hu) v (mem_union_left _ hv)
    have bound : rk G K ≤ (K.image g).card := (color_minimum G K).2 ⟨g,pk,rfl⟩
    have it : K.image g ⊆ (K ∪ S).image g := image_mono g subset_union_left
    have lim := card_le_card it
    have same := eq_of_subset_of_card_le it (by omega)
    refine ⟨g,pk,by omega,disjoint_left.mpr ?_⟩
    intro v vs h
    have gv : g v ∈ K.image g := by rw [same]; exact mem_image_of_mem _ (mem_union_right _ vs)
    obtain ⟨y,yk,e,f⟩ := ((sigMem G).mp h).2 _ gv
    exact hg v (mem_union_right _ vs) y (mem_union_left _ yk) e f.symm
  · rintro ⟨g,hg,eq,none⟩
    have inc : S ⊆ I \ sig G K I g := fun _ hs =>
      mem_sdiff.mpr ⟨si hs,fun h => disjoint_left.mp none hs h⟩
    have h := (rmono G (union_subset_union (Subset.refl K) inc)).trans (absorb G hg st dis)
    omega

/-- Every optimal colouring of B minus t constructs a partner whose trace
on the given independent set is contained in that colouring's signature. -/
theorem partnerOfColor (bal : a + b = rk G W + 1) (bw : B ⊆ W) (ht : t ∈ B)
    (lo : rk G (W \ B) < a) (ix : I ⊆ W \ B) (st : Stable G I)
    {g : V → ℕ} (hg : Proper G (B.erase t) g) (small : ((B.erase t).image g).card < b) :
    ∃ C, Partner G W B a t C ∧ C ∩ I ⊆ sig G (B.erase t) I g := by
  have dis : Disjoint (B.erase t) I := disjoint_left.mpr
    (fun _ hb hi => (mem_sdiff.mp (ix hi)).2 (mem_erase.mp hb).2)
  obtain ⟨C,hc,d⟩ := avoid G bal bw ht lo (sdiff_subset.trans ix)
    ((absorb G hg st dis).trans_lt small)
  refine ⟨C,hc,?_⟩
  intro u hu
  obtain ⟨uc,ui⟩ := mem_inter.mp hu
  by_contra m
  exact disjoint_left.mp d uc (mem_sdiff.mpr ⟨ui,m⟩)

/-- Deletion from a critical base costs exactly one colour. -/
theorem eraseRank (cr : Critical G B b) (ht : t ∈ B) :
    rk G (B.erase t) + 1 = b := by
  have h := runion G {t} (B.erase t)
  rw [singleton_union,insert_erase ht,cr.1] at h
  have h1 := rankSmall G (rk G) (color_minimum G) {t}
  rw [card_singleton] at h1
  have h2 := cr.2 t ht
  omega

/-- New partition criterion. Test one independent block against all
colourings of K, without requiring a deficit in either degree count. -/
theorem splitOfNoSignature (bw : B ⊆ W) (cr : Critical G B b) (ht : t ∈ B)
    (ix : I ⊆ W \ B) (st : Stable G I) (hA : Partner G W B a t A)
    (gap : ∀ g, Proper G (B.erase t) g →
      ((B.erase t).image g).card = rk G (B.erase t) →
      ¬ sig G (B.erase t) I g ⊆ A ∩ I) :
    b ≤ rk G (B.erase t ∪ (I \ A)) ∧ Split G W a b := by
  have dis : Disjoint (B.erase t) I := disjoint_left.mpr
    (fun _ hb hi => (mem_sdiff.mp (ix hi)).2 (mem_erase.mp hb).2)
  have high : b ≤ rk G (B.erase t ∪ (I \ A)) := by
    by_contra! lo
    obtain ⟨g,hg,eq,d⟩ :=
      (lowIffAvoidSig G (eraseRank G cr ht) st dis sdiff_subset).mp lo
    apply gap g hg eq
    intro z hz
    have zi := ((sigMem G).mp hz).1
    exact mem_inter.mpr ⟨by
      by_contra za
      exact disjoint_left.mp d (mem_sdiff.mpr ⟨zi,za⟩) hz,zi⟩
  exact ⟨high,(splitOfMiss G bw (sdiff_subset.trans ix) high hA
    (disjoint_left.mpr (fun _ h m => (mem_sdiff.mp m).2 h))).2⟩

/-- Restrict all partners to any stable I. In a counterexample the
resulting set family and the signatures of optimal colourings have the same
upward closure. Thus their inclusion-minimal members are identical. -/
theorem traceIffSignature (bal : a + b = rk G W + 1) (ns : ¬ Split G W a b)
    (bw : B ⊆ W) (cr : Critical G B b) (ht : t ∈ B)
    (ix : I ⊆ W \ B) (st : Stable G I) (T : Finset V) :
    (∃ A, Partner G W B a t A ∧ A ∩ I ⊆ T) ↔
    ∃ g, Proper G (B.erase t) g ∧ ((B.erase t).image g).card = rk G (B.erase t) ∧
      sig G (B.erase t) I g ⊆ T := by
  constructor
  · rintro ⟨C,hc,s⟩
    by_contra! no
    exact ns (splitOfNoSignature G bw cr ht ix st hc
      (fun g hg eq sub => no g hg eq (sub.trans s))).2
  · rintro ⟨g,hg,eq,sub⟩
    have sm : ((B.erase t).image g).card < b := eq.trans_lt (cr.2 t ht)
    obtain ⟨C,hc,s⟩ := partnerOfColor G bal bw ht (lowOutside G ns bw cr.1.ge) ix st hg sm
    exact ⟨C,hc,s.trans sub⟩

/-- Replacing t by any point x that completes K forces *all* the colours
on the other side to occur among neighbours of x that see the entire
palette on K. The colourings of the two sides can be chosen independently. -/
theorem forcedColors (bal : a + b = rk G W + 1)
    {f g : V → ℕ} (hf : Proper G (W \ insert x K) f)
    (hfsize : ((W \ insert x K).image f).card < a)
    (hg : Proper G K g) (hgsize : (K.image g).card < b)
    {c : ℕ} (hc : c ∈ (W \ insert x K).image f) :
    ∃ z ∈ sig G K (W \ K) g, G.Adj x z ∧ f z = c := by
  classical
  let Y := W \ insert x K
  let I := Y.filter fun z => f z = c
  have cl : Class G Y I a := colorClass G hf hfsize hc
  let J := I.filter (G.Adj x)
  have ju : J ⊆ I := filter_subset _ _
  have sk : Disjoint K J := disjoint_left.mpr (fun _ zk zj =>
    (mem_sdiff.mp (cl.1 (ju zj))).2 (mem_insert_of_mem zk))
  have st : Stable G J := fun u hu v hv => cl.2.1 _ (ju hu) _ (ju hv)
  by_contra! fail
  have empty : sig G K J g = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨zj,hit⟩ := (sigMem G).mp hz
    have zw := (mem_sdiff.mp (cl.1 (ju zj))).1
    have zk : z ∉ K := fun m => disjoint_left.mp sk m zj
    have e := (mem_filter.mp zj).2
    exact fail z ((sigMem G).mpr ⟨mem_sdiff.mpr ⟨zw,zk⟩,hit⟩) e (mem_filter.mp (ju zj)).2
  have absorbJ := absorb G hg st sk
  rw [empty,sdiff_empty] at absorbJ
  have un : Stable G (insert x (I \ J)) := by
    intro u hu v hv edge
    rcases mem_insert.mp hu with ux|ud <;> rcases mem_insert.mp hv with vx|vd
    · exact edge.ne (ux.trans vx.symm)
    · subst u
      exact (mem_sdiff.mp vd).2 (mem_filter.mpr ⟨(mem_sdiff.mp vd).1,edge⟩)
    · subst v
      exact (mem_sdiff.mp ud).2 (mem_filter.mpr ⟨(mem_sdiff.mp ud).1,edge.symm⟩)
    · exact cl.2.1 _ (mem_sdiff.mp ud).1 _ (mem_sdiff.mp vd).1 edge
  have cover : W ⊆ ((Y \ I) ∪ insert x (I \ J)) ∪ (K ∪ J) := by
    intro z hz
    by_cases ex : z = x
    · subst z
      exact mem_union_left _ (mem_union_right _ (mem_insert_self _ _))
    by_cases zk : z ∈ K
    · exact mem_union_right _ (mem_union_left _ zk)
    by_cases zj : z ∈ J
    · exact mem_union_right _ (mem_union_right _ zj)
    by_cases zi : z ∈ I
    · exact mem_union_left _ (mem_union_right _
        (mem_insert_of_mem (mem_sdiff.mpr ⟨zi,zj⟩)))
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨hz,fun h => (mem_insert.mp h).elim ex zk⟩,zi⟩))
  have u := (rmono G cover).trans (runion G _ _)
  have v := runion G (Y \ I) (insert x (I \ J))
  have w := stableLow G un
  have l := cl.2.2
  omega

/-- The common set of all single-vertex completions. -/
noncomputable def completeAt (W K : Finset V) (b : ℕ) : Finset V := by
  classical
  exact (W \ K).filter fun y => b ≤ rk G (insert y K)

omit [Fintype V] in
theorem completeMem : x ∈ completeAt G W K b ↔ x ∈ W \ K ∧ b ≤ rk G (insert x K) := by
  classical
  unfold completeAt
  exact mem_filter

theorem completeSub {g : V → ℕ} (hg : Proper G K g) (size : (K.image g).card < b) :
    completeAt G W K b ⊆ sig G K (W \ K) g := by
  classical
  intro z hz
  obtain ⟨zw,rz⟩ := (completeMem G).mp hz
  apply (sigMem G).mpr
  refine ⟨zw,?_⟩
  intro c hc
  by_contra miss
  have st : Stable G {z} := by
    intro u hu v hv e
    exact e.ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)
  have dis : Disjoint K {z} := disjoint_left.mpr (by
    intro u hu eq
    rw [mem_singleton] at eq
    exact (mem_sdiff.mp zw).2 (eq ▸ hu))
  have empty : sig G K {z} g = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨ys,h⟩ := (sigMem G).mp hy
    rw [mem_singleton] at ys
    exact miss (ys ▸ h c hc)
  have d := absorb G hg st dis
  rw [empty,sdiff_empty,union_comm,singleton_union] at d
  exact not_le.mpr size (rz.trans d)

/-- A palette witness must be present for every neighbour colour. Even
vertices outside the signature need a non-neighbour in this neighbourhood
if they are not themselves in it. -/
theorem visibleNeighbors (bal : a + b = rk G W + 1)
    (kw : K ⊆ W) (hx : x ∈ completeAt G W K b)
    {g : V → ℕ} (hg : Proper G K g) (size : (K.image g).card < b)
    (lo : rk G (W \ insert x K) < a) :
    let R := sig G K (W \ K) g
    a - 1 ≤ (nb G R x).card ∧
    ∀ y ∈ W \ insert x K, ∃ z ∈ nb G R x, ¬ G.Adj y z := by
  classical
  intro R
  let D := W \ insert x K
  obtain ⟨f,hf,eq⟩ := (color_minimum G D).1
  change (D.image f).card = rk G D at eq
  have hit : ∀ c ∈ D.image f, ∃ z ∈ nb G R x, f z = c := by
    intro c hc
    obtain ⟨z,rz,e,fc⟩ := forcedColors G (x := x) bal hf (eq.trans_lt lo) hg size hc
    exact ⟨z,(nbMem G).mpr ⟨rz,e⟩,fc⟩
  obtain ⟨xw,high⟩ := (completeMem G).mp hx
  have sub : insert x K ⊆ W := insert_subset (mem_sdiff.mp xw).1 kw
  have up := runion G {x} K
  rw [singleton_union] at up
  have one := rankSmall G (rk G) (color_minimum G) {x}
  rw [card_singleton] at one
  have rkK : rk G K ≤ (K.image g).card := (color_minimum G K).2 ⟨g,hg,rfl⟩
  have h := runion G D (insert x K)
  rw [show D ∪ insert x K = W from sdiff_union_of_subset sub] at h
  constructor
  · have ia : D.image f ⊆ (nb G R x).image f := fun _ hc => mem_image.mpr (hit _ hc)
    have l := (card_le_card ia).trans card_image_le
    omega
  · intro y hy
    obtain ⟨z,nz,col⟩ := hit _ (mem_image_of_mem f (show y ∈ D from hy))
    obtain ⟨zR,xz⟩ := (nbMem G).mp nz
    obtain ⟨zw,zk⟩ := mem_sdiff.mp ((sigMem G).mp zR).1
    have zd : z ∈ D := mem_sdiff.mpr ⟨zw,fun h => (mem_insert.mp h).elim xz.ne.symm zk⟩
    exact ⟨z,nz,fun e => hf y hy z zd e col.symm⟩

/-- In a stable set of completions, no two different points have nested
neighbourhoods in a signature. It even suffices for the first point to have
a low complement and for the second to lie outside K. -/
theorem incomparable (bal : a + b = rk G W + 1) (kw : K ⊆ W)
    (hx : x ∈ completeAt G W K b) {y : V} (hy : y ∈ W \ K)
    (ne : x ≠ y) {g : V → ℕ}
    (hg : Proper G K g) (size : (K.image g).card < b)
    (lx : rk G (W \ insert x K) < a) :
    let R := sig G K (W \ K) g
    ¬ nb G R x ⊆ nb G R y := by
  intro R sub
  obtain ⟨yw,yk⟩ := mem_sdiff.mp hy
  have yd : y ∈ W \ insert x K :=
    mem_sdiff.mpr ⟨yw, fun h => (mem_insert.mp h).elim ne.symm yk⟩
  obtain ⟨z,hz,yz⟩ := (visibleNeighbors G bal kw hx hg size lx).2 y yd
  exact yz ((nbMem G).mp (sub hz)).2

/-- Stable-set refinement. Only x and y need to complete K. The remainder
of I need only see all colours. This extends the local counting argument
of Kawarabayashi, Pedersen and Toft for the double-critical case. -/
theorem surplusStable (bal : a + b = rk G W + 1) (kw : K ⊆ W)
    {y : V} (hx : x ∈ completeAt G W K b) (hy : y ∈ completeAt G W K b)
    (ne : x ≠ y) {g : V → ℕ} (hg : Proper G K g) (size : (K.image g).card < b)
    (st : Stable G I) (ir : I ⊆ sig G K (W \ K) g) (xi : x ∈ I) (yi : y ∈ I)
    (lx : rk G (W \ insert x K) < a) (ly : rk G (W \ insert y K) < a) :
    a + I.card ≤ (sig G K (W \ K) g).card := by
  let R := sig G K (W \ K) g
  let N := nb G R y
  obtain ⟨yw,yk⟩ := mem_sdiff.mp ((completeMem G).mp hy).1
  have yd : y ∈ W \ insert x K :=
    mem_sdiff.mpr ⟨yw, fun h => (mem_insert.mp h).elim ne.symm yk⟩
  obtain ⟨z,hz,yz⟩ := (visibleNeighbors G bal kw hx hg size lx).2 y yd
  obtain ⟨zr,xz⟩ := (nbMem G).mp hz
  have zn : z ∉ I ∪ N := fun m => (mem_union.mp m).elim
    (fun zi => st x xi z zi xz) (fun h => yz ((nbMem G).mp h).2)
  have dis : Disjoint I N := disjoint_left.mpr
    (fun z zi hz' => st y yi z zi ((nbMem G).mp hz').2)
  have upper := card_le_card (show insert z (I ∪ N) ⊆ R from
    insert_subset zr (union_subset ir (fun _ h => ((nbMem G).mp h).1)))
  rw [card_insert_of_notMem zn,card_union_of_disjoint dis] at upper
  have lower : a - 1 ≤ N.card := (visibleNeighbors G bal kw hy hg size ly).1
  change a + I.card ≤ R.card
  omega

/-- The stable-set test is constructive in its choice of candidate:
one of the given two points will work. -/
theorem chooseStable (bal : a + b = rk G W + 1) (kw : K ⊆ W)
    {y : V} (hx : x ∈ completeAt G W K b) (hy : y ∈ completeAt G W K b)
    (ne : x ≠ y) {g : V → ℕ} (hg : Proper G K g) (size : (K.image g).card < b)
    (st : Stable G I) (ir : I ⊆ sig G K (W \ K) g) (xi : x ∈ I) (yi : y ∈ I)
    (small : (sig G K (W \ K) g).card < a + I.card) :
    a ≤ rk G (W \ insert x K) ∨ a ≤ rk G (W \ insert y K) := by
  by_contra! h
  exact (not_le.mpr small) (surplusStable G bal kw hx hy ne hg size st ir xi yi h.1 h.2)

/-- Two nonadjacent completions require two extra vertices in every
signature, unless one of the two replacements wins immediately. -/
theorem surplusTwo (bal : a + b = rk G W + 1) (kw : K ⊆ W)
    {y : V} (hx : x ∈ completeAt G W K b) (hy : y ∈ completeAt G W K b)
    (ne : x ≠ y) (anti : ¬ G.Adj x y)
    {g : V → ℕ} (hg : Proper G K g) (size : (K.image g).card < b)
    (lx : rk G (W \ insert x K) < a) (ly : rk G (W \ insert y K) < a) :
    a + 2 ≤ (sig G K (W \ K) g).card := by
  have st : Stable G {x,y} := by
    intro u hu v hv e
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact e.ne rfl
    · exact anti e
    · exact anti e.symm
    · exact e.ne rfl
  have ir : ({x,y} : Finset V) ⊆ sig G K (W \ K) g :=
    insert_subset (completeSub G hg size hx) (singleton_subset_iff.mpr (completeSub G hg size hy))
  have h := surplusStable G bal kw hx hy ne hg size st ir (mem_insert_self _ _)
    (mem_insert_of_mem (mem_singleton_self _)) lx ly
  rw [card_pair ne] at h
  exact h

/-- Partition with an explicit choice between the two completions. -/
theorem splitOfSmallPalette (bal : a + b = rk G W + 1) (kw : K ⊆ W)
    {y : V} (hx : x ∈ completeAt G W K b) (hy : y ∈ completeAt G W K b)
    (ne : x ≠ y) (anti : ¬ G.Adj x y)
    {g : V → ℕ} (hg : Proper G K g) (size : (K.image g).card < b)
    (few : (sig G K (W \ K) g).card ≤ a + 1) :
    (a ≤ rk G (W \ insert x K) ∨ a ≤ rk G (W \ insert y K)) ∧ Split G W a b := by
  have alt : a ≤ rk G (W \ insert x K) ∨ a ≤ rk G (W \ insert y K) := by
    by_contra! h
    have h' := surplusTwo G bal kw hx hy ne anti hg size h.1 h.2
    omega
  have win : ∀ z ∈ completeAt G W K b, a ≤ rk G (W \ insert z K) → Split G W a b := by
    intro z hz h
    obtain ⟨zw,r⟩ := (completeMem G).mp hz
    exact ⟨W \ insert z K,sdiff_subset,h,by
      rw [Finset.sdiff_sdiff_eq_self (insert_subset (mem_sdiff.mp zw).1 kw)]
      exact r⟩
  exact ⟨alt,alt.elim (win x hx) (win y hy)⟩

/-- Common external neighbourhood. -/
noncomputable def common (W K : Finset V) : Finset V := by
  classical
  exact (W \ K).filter fun z => ∀ u ∈ K, G.Adj z u

theorem commonMem : x ∈ common G W K ↔ x ∈ W \ K ∧ ∀ u ∈ K, G.Adj x u := by
  classical
  unfold common
  exact mem_filter

omit [DecidableEq V] in
theorem clRank (cl : G.IsClique (K : Set V)) : rk G K = K.card := by
  obtain ⟨f,hf,eq⟩ := (color_minimum G K).1
  have inj : Set.InjOn f (K : Set V) := by
    intro u hu v hv e
    by_contra ne
    exact hf _ hu _ hv (cl hu hv ne) e
  exact eq.symm.trans (card_image_of_injOn inj)

theorem enlargeClique (cl : G.IsClique (K : Set V)) (sy : S ⊆ common G W K)
    (cs : G.IsClique (S : Set V)) : G.IsClique ((K ∪ S : Finset V) : Set V) := by
  intro u hu v hv ne
  rcases mem_union.mp hu with uk|us <;> rcases mem_union.mp hv with vk|vs
  · exact cl uk vk ne
  · exact (((commonMem G).mp (sy vs)).2 u uk).symm
  · exact ((commonMem G).mp (sy us)).2 v vk
  · exact cs us vs ne

/-- For a clique the signature of an optimal colouring is exactly the
common neighbourhood, and any of its points is a completion. -/
theorem cliquePalette (cl : G.IsClique (K : Set V)) (sz : K.card + 1 = b)
    {g : V → ℕ} (hg : Proper G K g) :
    sig G K (W \ K) g = common G W K ∧ common G W K ⊆ completeAt G W K b := by
  constructor
  · ext v
    rw [sigMem, commonMem]
    refine ⟨fun ⟨m,h⟩ => ⟨m,?_⟩,fun ⟨m,h⟩ => ⟨m,?_⟩⟩
    · intro u uk
      obtain ⟨y,yk,e,equ⟩ := h _ (mem_image_of_mem _ uk)
      by_cases sy : y = u
      · exact sy ▸ e
      exact False.elim (hg _ yk _ uk (cl yk uk sy) equ)
    · intro c hc
      obtain ⟨u,uk,rfl⟩ := mem_image.mp hc
      exact ⟨u,uk,h u uk,rfl⟩
  · intro v hv
    have vw := ((commonMem G).mp hv).1
    have sv : G.IsClique (({v} : Finset V) : Set V) := by
      intro u hu w hw ne
      exact False.elim (ne ((mem_singleton.mp hu).trans (mem_singleton.mp hw).symm))
    have h := clRank G (enlargeClique G cl (singleton_subset_iff.mpr hv) sv)
    rw [union_comm,singleton_union,card_insert_of_notMem (mem_sdiff.mp vw).2,sz] at h
    exact (completeMem G).mpr ⟨vw,h.ge⟩

/-- An extendible (b-1)-clique with at most a+1 common neighbours.
The conclusion singles out a winning b-clique containing the given base. -/
theorem cliqueStep (bal : a + b = rk G W + 1) (ha : 2 ≤ a)
    (gap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card < rk G W)
    (kw : K ⊆ W) (cl : G.IsClique (K : Set V)) (sz : K.card + 1 = b)
    (ext : (common G W K).Nonempty) (few : (common G W K).card ≤ a + 1) :
    ∃ z ∈ common G W K, rk G (insert z K) = b ∧ a ≤ rk G (W \ insert z K) := by
  classical
  let R := common G W K
  obtain ⟨g,hg,eq⟩ := (color_minimum G K).1
  have size : (K.image g).card < b := by
    change (K.image g).card = rk G K at eq
    rw [clRank G cl] at eq
    omega
  have proper : Proper G K g := hg
  obtain ⟨er,sub⟩ := cliquePalette G (W := W) cl sz proper
  have exactRank : ∀ z ∈ R, rk G (insert z K) = b := by
    intro z hz
    have h := rankSmall G (rk G) (color_minimum G) (insert z K)
    rw [card_insert_of_notMem (mem_sdiff.mp ((commonMem G).mp hz).1).2,sz] at h
    exact h.antisymm ((completeMem G).mp (sub hz)).2
  by_contra! fail
  have lo : ∀ z ∈ R, rk G (W \ insert z K) < a :=
    fun z hz => fail z hz (exactRank z hz)
  have cr : G.IsClique (R : Set V) := by
    intro u hu v hv ne
    by_contra anti
    have m := surplusTwo G bal kw (sub hu) (sub hv) ne anti proper size (lo u hu) (lo v hv)
    rw [er] at m
    omega
  obtain ⟨x,hx⟩ := ext
  have l := (visibleNeighbors G bal kw (sub hx) proper size (lo x hx)).1
  rw [er] at l
  have u : nb G R x ⊆ R.erase x := by
    intro y hy
    obtain ⟨yr,e⟩ := (nbMem G).mp hy
    exact mem_erase.mpr ⟨e.ne.symm,yr⟩
  have lb := (show a - 1 ≤ (nb G R x).card from l).trans (card_le_card u)
  have xp : 0 < R.card := card_pos.mpr ⟨x,hx⟩
  rw [card_erase_of_mem hx] at lb
  change a - 1 ≤ R.card - 1 at lb
  have rw' : R ⊆ W := fun _ h => (mem_sdiff.mp ((commonMem G).mp h).1).1
  have dis : Disjoint K R :=
    disjoint_left.mpr (fun _ uk ur => (mem_sdiff.mp ((commonMem G).mp ur).1).2 uk)
  have bad := gap _ (union_subset kw rw') (enlargeClique G cl (Subset.refl R) cr)
  rw [card_union_of_disjoint dis] at bad
  omega


/-- Vertex-cover version. In a counterexample the common neighbourhood
of any extendible (b-1)-clique has vertex cover number at least a. The
partition here preserves the whole prescribed base K on the b side. -/
theorem cliqueCoverStep (bal : a + b = rk G W + 1) (ha : 2 ≤ a)
    (gap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card < rk G W)
    (kw : K ⊆ W) (cl : G.IsClique (K : Set V)) (sz : K.card + 1 = b)
    (ext : (common G W K).Nonempty)
    (cover : Stable G (common G W K \ S)) (small : S.card < a) :
    ∃ z ∈ common G W K, rk G (insert z K) = b ∧ a ≤ rk G (W \ insert z K) := by
  classical
  by_cases few : (common G W K).card ≤ a + 1
  · exact cliqueStep G bal ha gap kw cl sz ext few
  let R := common G W K
  let U := R \ S
  have count : R.card ≤ U.card + S.card := by
    have h : R ⊆ U ∪ S := by
      intro v hv
      by_cases vs : v ∈ S
      · exact mem_union_right _ vs
      exact mem_union_left _ (mem_sdiff.mpr ⟨hv,vs⟩)
    exact (card_le_card h).trans (card_union_le _ _)
  change ¬ R.card ≤ a + 1 at few
  obtain ⟨x,xi,y,yi,ne⟩ := one_lt_card.mp (show 1 < U.card by omega)
  obtain ⟨g,hg,eq⟩ := (color_minimum G K).1
  have size : (K.image g).card < b := by
    change (K.image g).card = rk G K at eq
    rw [clRank G cl] at eq
    omega
  have proper : Proper G K g := hg
  obtain ⟨er,sub⟩ := cliquePalette G (W := W) cl sz proper
  have ir : U ⊆ sig G K (W \ K) g := by rw [er]; exact sdiff_subset
  have bound : (sig G K (W \ K) g).card < a + U.card := by
    rw [er]
    change R.card < a + U.card
    omega
  have xr := (mem_sdiff.mp xi).1
  have yr := (mem_sdiff.mp yi).1
  have exactRank : ∀ z ∈ R, rk G (insert z K) = b := by
    intro z hz
    have h := rankSmall G (rk G) (color_minimum G) (insert z K)
    rw [card_insert_of_notMem (mem_sdiff.mp ((commonMem G).mp hz).1).2,sz] at h
    exact h.antisymm ((completeMem G).mp (sub hz)).2
  rcases chooseStable G bal kw (sub xr) (sub yr) ne proper size cover ir xi yi bound with h|h
  · exact ⟨x,xr,exactRank x xr,h⟩
  · exact ⟨y,yr,exactRank y yr,h⟩

end E628.Partners
