import Escape
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/- Erdős 628, P5. Rafael Jerônimo (@rafajero) with Codex.
   The common restriction of two deletion colourings. Auxiliary
   results using the colour interface of R2 (@aptimass), P2–P4. -/
namespace E628.Coupling
open Finset E628.Block E628.Partners E628.Escape OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W B K X S T : Finset V} {b d : ℕ} {t u x y : V} {g h : V → ℕ}

def Omits (K : Finset V) (x : V) (h : V → ℕ) (d : ℕ) : Prop :=
  d ∈ K.image h ∧ ∀ v ∈ K, G.Adj x v → h v ≠ d

omit [Fintype V] [DecidableEq V] in
theorem omittedColor (hx : x ∈ X) (miss : x ∉ sig G K X h) :
    ∃ d, Omits G K x h d := by
  have m : ¬ (∀ j ∈ K.image h, ∃ y ∈ K, G.Adj x y ∧ h y = j) :=
    fun z => miss ((sigMem G).mpr ⟨hx,z⟩)
  push Not at m
  exact m

def overlap (B : Finset V) (t u : V) := (B.erase t).erase u

def RefinesOn (K : Finset V) (g h : V → ℕ) : Prop :=
  ∀ v ∈ K, ∀ w ∈ K, g v = g w → h v = h w

/-- A nonedge on the overlap. The first endpoint sees u and misses x,
the second sees x. The colourings disagree on whether the endpoints
lie in one colour class. -/
def Witness (B : Finset V) (t u x : V) (g h : V → ℕ) (v w : V) : Prop :=
  v ∈ overlap B t u ∧ w ∈ overlap B t u ∧ G.Adj u v ∧ ¬ G.Adj x v ∧
    G.Adj x w ∧ ¬ G.Adj v w ∧ g v = g w ∧ h v ≠ h w

omit [Fintype V] in
/-- A version with prescribed sets of representatives. The two
deletions may coincide. No rank assumptions are needed here. -/
theorem witnessOn (hg : Proper G (B.erase t) g) (xt : G.Adj x t)
    (allG : ∀ c ∈ (B.erase t).image g, ∃ w ∈ B.erase t, w ∈ S ∧ G.Adj x w ∧ g w = c)
    (repH : ∃ v ∈ B.erase u, v ∈ T ∧ G.Adj u v ∧ h v = d)
    (miss : Omits G (B.erase u) x h d) :
    ∃ v w, Witness G B t u x g h v w ∧ h v = d ∧ v ∈ T ∧ w ∈ S := by
  obtain ⟨v,vh,vt,uv,hd⟩ := repH
  have xv : ¬ G.Adj x v := fun e => miss.2 v vh e hd
  have vg : v ∈ B.erase t :=
    mem_erase.mpr ⟨fun e => xv (e.symm ▸ xt),(mem_erase.mp vh).2⟩
  obtain ⟨w,wg,ws,xw,eq⟩ := allG _ (mem_image_of_mem g vg)
  have vw : ¬ G.Adj v w := fun e => hg v vg w wg e eq.symm
  have wu : w ≠ u := fun e => vw (e.symm ▸ uv.symm)
  have wh := mem_erase.mpr ⟨wu,(mem_erase.mp wg).2⟩
  exact ⟨v,w,⟨mem_erase.mpr ⟨(mem_erase.mp vh).1,vg⟩,mem_erase.mpr ⟨wu,wg⟩,
    uv,xv,xw,vw,eq.symm,fun e => miss.2 w wh xw (e.symm.trans hd)⟩,hd,vt,ws⟩

/-- For every colour omitted by x after deleting u, a nonedge
witnesses failure of refinement. Only the rank lower bound on B
and the palette upper bound on the u-deletion are used. -/
theorem orientedWitness (rb : b ≤ rk G B) (ub : u ∈ B)
    (hg : Proper G (B.erase t) g) (hh : Proper G (B.erase u) h)
    (small : ((B.erase u).image h).card < b) (xt : G.Adj x t)
    (hit : x ∈ sig G (B.erase t) X g) (miss : Omits G (B.erase u) x h d) :
    ∃ v w, Witness G B t u x g h v w ∧ h v = d := by
  have comp : u ∈ completeAt G B (B.erase u) b := (completeMem G).mpr
    ⟨mem_sdiff.mpr ⟨ub,notMem_erase _ _⟩,by rw [insert_erase ub]; exact rb⟩
  have seen := ((sigMem G).mp (completeSub G hh small comp)).2
  have seen' := ((sigMem G).mp hit).2
  obtain ⟨v,w,p,q,_⟩ := witnessOn G (S := B.erase t) (T := B.erase u) hg xt
    (fun c hc => by
      obtain ⟨w,m,e,l⟩ := seen' _ hc
      exact ⟨w,m,m,e,l⟩)
    (by
      obtain ⟨v,m,e,l⟩ := seen _ miss.1
      exact ⟨v,m,m,e,l⟩) miss
  exact ⟨v,w,p,q⟩

omit [Fintype V] in
theorem witnessNotRefines {v w : V} (p : Witness G B t u x g h v w) :
    ¬ RefinesOn (overlap B t u) g h := by
  obtain ⟨a,c,_,_,_,_,e,n⟩ := p
  exact fun r => n (r v a w c e)

/-- Inclusion of signatures at the neighbours of the deleted vertex
is necessary for refinement on the overlap. -/
theorem refinementLaw (rb : b ≤ rk G B) (ub : u ∈ B)
    (hg : Proper G (B.erase t) g) (hh : Proper G (B.erase u) h)
    (small : ((B.erase u).image h).card < b)
    (refineOn : RefinesOn (overlap B t u) g h) :
    nb G (sig G (B.erase t) X g) t ⊆ sig G (B.erase u) X h := by
  intro z hz
  obtain ⟨hit,tz⟩ := (nbMem G).mp hz
  by_contra miss
  obtain ⟨d,md⟩ := omittedColor G ((sigMem G).mp hit).1 miss
  obtain ⟨v,w,p,_⟩ := orientedWitness G rb ub hg hh small tz.symm hit md
  exact witnessNotRefines G p refineOn

omit [Fintype V] in
/-- A form of P3 absorption retaining the original colouring. -/
theorem extendOutside (hg : Proper G K g) (st : Stable G X) (dis : Disjoint K X)
    (sub : S ⊆ K ∪ (X \ sig G K X g)) :
    ∃ f, Proper G S f ∧ S.image f ⊆ K.image g ∧ ∀ z ∈ K, f z = g z := by
  classical
  let D := X \ sig G K X g
  have can : ∀ z ∈ D, ∃ c, Omits G K z g c :=
    fun _ h => omittedColor G (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  choose! c hc using can
  let f := fun z => if z ∈ K then g z else c z
  have eq : ∀ z ∈ K, f z = g z := fun _ h => if_pos h
  have out : ∀ z ∈ D, f z = c z :=
    fun _ h => if_neg (fun z => disjoint_left.mp dis z (mem_sdiff.mp h).1)
  refine ⟨f,?_,?_,eq⟩
  · intro u hu v hv uv
    rcases mem_union.mp (sub hu) with uk|ud <;> rcases mem_union.mp (sub hv) with vk|vd
    · rw [eq u uk,eq v vk]
      exact hg _ uk _ vk uv
    · rw [eq u uk,out v vd]
      exact (hc v vd).2 u uk uv.symm
    · rw [out u ud,eq v vk]
      exact ((hc u ud).2 v vk uv).symm
    · exact False.elim (st _ (mem_sdiff.mp ud).1 _ (mem_sdiff.mp vd).1 uv)
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  rcases mem_union.mp (sub hu) with uk|ud
  · rw [eq u uk]
    exact mem_image_of_mem _ uk
  rw [out u ud]
  exact (hc u ud).1

/-- Each colour of a deletion colouring of singleton signature {x}
has a representative adjacent to both x and the deleted vertex t.
Only independence of the outside, not absence of a split, is used. -/
theorem commonColors (bal : 2 + b = rk G W + 1) (bw : B ⊆ W)
    (st : Stable G (W \ B)) (hx : x ∈ W \ B)
    (hg : Proper G (B.erase t) g) (size : ((B.erase t).image g).card < b)
    (sg : sig G (B.erase t) (W \ B) g = {x})
    (hc : d ∈ (B.erase t).image g) :
    ∃ w ∈ B.erase t, G.Adj t w ∧ G.Adj x w ∧ g w = d := by
  let S := W \ insert x {t}
  have dis : Disjoint (B.erase t) (W \ B) :=
    disjoint_left.mpr fun _ z m => (mem_sdiff.mp m).2 (mem_erase.mp z).2
  have sub : S ⊆ B.erase t ∪ ((W \ B) \ sig G (B.erase t) (W \ B) g) := by
    rw [sg]
    intro z hz
    obtain ⟨zw,nz⟩ := mem_sdiff.mp hz
    by_cases zb : z ∈ B
    · exact mem_union_left _ (mem_erase.mpr
        ⟨fun e => nz (mem_insert_of_mem (mem_singleton.mpr e)),zb⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨zw,zb⟩,
      fun m => nz (mem_insert.mpr (Or.inl (mem_singleton.mp m)))⟩)
  obtain ⟨f,hf,lim,eq⟩ := extendOutside G hg st dis sub
  have df : d ∈ S.image f := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
    obtain ⟨vt,vb⟩ := mem_erase.mp hv
    refine mem_image.mpr ⟨v,mem_sdiff.mpr ⟨bw vb,?_⟩,eq v hv⟩
    intro m
    exact (mem_insert.mp m).elim (fun e => (mem_sdiff.mp hx).2 (e ▸ vb))
      (fun h => vt (mem_singleton.mp h))
  let p := fun _ : V => (0 : ℕ)
  have hp : Proper G {t} p := fun _ a _ c e =>
    False.elim (e.ne ((mem_singleton.mp a).trans (mem_singleton.mp c).symm))
  have sp : (({t} : Finset V).image p).card < 2 := by simp
  obtain ⟨w,m,xw,fw⟩ := forcedColors G (x := x) (show b + 2 = rk G W + 1 by omega)
    hf ((card_le_card lim).trans_lt size) hp sp df
  obtain ⟨wm,hit⟩ := (sigMem G).mp m
  obtain ⟨ww,wt⟩ := mem_sdiff.mp wm
  obtain ⟨z,hz,wz,_⟩ := hit _ (mem_image_of_mem p (mem_singleton_self t))
  have wb : w ∈ B := by
    by_contra n
    exact st _ hx _ (mem_sdiff.mpr ⟨ww,n⟩) xw
  have m' := mem_erase.mpr ⟨fun e => wt (mem_singleton.mpr e),wb⟩
  exact ⟨w,m',(mem_singleton.mp hz) ▸ wz.symm,xw,(eq w m').symm.trans fw⟩

def IncomparableOn (K : Finset V) (g h : V → ℕ) : Prop :=
  ¬ RefinesOn K g h ∧ ¬ RefinesOn K h g

/-- Distinct singleton signatures force incomparable restrictions.
There is no requirement on the rank of the overlap, on the adjacency
of t and u or even on their being distinct. -/
theorem coupledSignatures (rb : b ≤ rk G B) (tb : t ∈ B) (ub : u ∈ B)
    (xt : G.Adj x t) (yu : G.Adj y u) (ne : x ≠ y)
    (hg : Proper G (B.erase t) g) (gg : ((B.erase t).image g).card < b)
    (hh : Proper G (B.erase u) h) (gh : ((B.erase u).image h).card < b)
    (sg : sig G (B.erase t) X g = {x}) (sh : sig G (B.erase u) X h = {y}) :
    IncomparableOn (overlap B t u) g h := by
  have a := refinementLaw G (X := X) rb ub hg hh gh
  have c := refinementLaw G (X := X) rb tb hh hg gg
  rw [sg,sh] at a
  rw [sg,sh,show overlap B u t = overlap B t u from erase_right_comm] at c
  exact ⟨fun r => ne (mem_singleton.mp (a r ((nbMem G).mpr ⟨mem_singleton_self _,xt.symm⟩))),
    fun r => ne.symm (mem_singleton.mp (c r ((nbMem G).mpr ⟨mem_singleton_self _,yu.symm⟩)))⟩

/-- The first endpoint lies in N(u) ∩ N(y) outside N(x) and the
second in N(t) ∩ N(x). Both survive both deletions. -/
def Cross (B : Finset V) (t u x y v w : V) : Prop :=
  v ∈ overlap B t u ∧ w ∈ overlap B t u ∧ G.Adj u v ∧ G.Adj y v ∧
    ¬ G.Adj x v ∧ G.Adj t w ∧ G.Adj x w ∧ ¬ G.Adj v w

/-- The oriented witness can be chosen in *both* common
neighbourhoods, for every colour missed by x in h. -/
theorem commonWitness (bal : 2 + b = rk G W + 1) (bw : B ⊆ W)
    (st : Stable G (W \ B)) (hx : x ∈ W \ B) (hy : y ∈ W \ B)
    (xt : G.Adj x t)
    (hg : Proper G (B.erase t) g) (gg : ((B.erase t).image g).card < b)
    (hh : Proper G (B.erase u) h) (gh : ((B.erase u).image h).card < b)
    (sg : sig G (B.erase t) (W \ B) g = {x}) (sh : sig G (B.erase u) (W \ B) h = {y})
    (miss : Omits G (B.erase u) x h d) :
    ∃ v w, Cross G B t u x y v w ∧ g v = g w ∧ h v ≠ h w ∧ h v = d := by
  obtain ⟨z,hz,uz,yz,ez⟩ := commonColors G bal bw st hy hh gh sh miss.1
  have reps : ∀ c ∈ (B.erase t).image g,
      ∃ w ∈ B.erase t, w ∈ nb G B t ∧ G.Adj x w ∧ g w = c := by
    intro c hc
    obtain ⟨w,m,tw,xw,e⟩ := commonColors G bal bw st hx hg gg sg hc
    exact ⟨w,m,(nbMem G).mpr ⟨(mem_erase.mp m).2,tw⟩,xw,e⟩
  obtain ⟨v,w,⟨vm,wm,uv,xv,xw,vw,ge,he⟩,hd,vy,wt⟩ :=
    witnessOn G (T := nb G B y) hg xt reps
      ⟨z,hz,(nbMem G).mpr ⟨(mem_erase.mp hz).2,yz⟩,uz,ez⟩ miss
  exact ⟨v,w,⟨vm,wm,uv,((nbMem G).mp vy).2,xv,((nbMem G).mp wt).2,xw,vw⟩,ge,he,hd⟩

def Opposed (B : Finset V) (t u x y : V) : Prop :=
  ∃ v w p q, Cross G B t u x y v w ∧ Cross G B u t y x p q ∧
    ({v,w} : Finset V) ≠ {p,q}

/-- Opposite witnesses must be different as unordered pairs. -/
theorem opposedWitnesses (bal : 2 + b = rk G W + 1) (bw : B ⊆ W)
    (st : Stable G (W \ B)) (hx : x ∈ W \ B) (hy : y ∈ W \ B)
    (xt : G.Adj x t) (yu : G.Adj y u) (ne : x ≠ y)
    (hg : Proper G (B.erase t) g) (gg : ((B.erase t).image g).card < b)
    (hh : Proper G (B.erase u) h) (gh : ((B.erase u).image h).card < b)
    (sg : sig G (B.erase t) (W \ B) g = {x}) (sh : sig G (B.erase u) (W \ B) h = {y}) :
    Opposed G B t u x y := by
  obtain ⟨_,md⟩ := omittedColor G (K := B.erase u) (h := h) hx (by rw [sh]; exact mt mem_singleton.mp ne)
  obtain ⟨_,mc⟩ := omittedColor G (K := B.erase t) (h := g) hy (by rw [sg]; exact mt mem_singleton.mp ne.symm)
  obtain ⟨v,w,cr,e,_,_⟩ := commonWitness G bal bw st hx hy xt hg gg hh gh sg sh md
  obtain ⟨p,q,rc,_,n,_⟩ := commonWitness G bal bw st hy hx yu hh gh hg gg sh sg mc
  refine ⟨v,w,p,q,cr,rc,fun he => n ?_⟩
  have one : ∀ z ∈ ({p,q} : Finset V), g z = g w := by
    rw [← he]
    intro z hz
    exact (mem_insert.mp hz).elim (fun eq => eq.symm ▸ e) (fun m => congrArg g (mem_singleton.mp m))
  exact (one p (by simp)).trans (one q (by simp)).symm

def SmallOn (K : Finset V) (b : ℕ) (g : V → ℕ) : Prop :=
  Proper G K g ∧ (K.image g).card < b

omit [Fintype V] [DecidableEq V] in
theorem smallRestrict (sub : S ⊆ K) (hg : Proper G K g) (sz : (K.image g).card < b) :
    SmallOn G S b g :=
  ⟨fun _ a _ c e => hg _ (sub a) _ (sub c) e,
    (card_le_card (image_mono g sub)).trans_lt sz⟩

def Obstruction (B : Finset V) (b : ℕ) (t u x y : V) : Prop :=
  Opposed G B t u x y ∧
  ∃ g h, SmallOn G (overlap B t u) b g ∧ SmallOn G (overlap B t u) b h ∧
    IncomparableOn (overlap B t u) g h

/-- The two tests use the same pair of deletions. Both colourings
come from singleton signatures before restriction. -/
theorem pairLaw (bal : 2 + b = rk G W + 1) (mn : LeastCore G W B b)
    (no : ¬ Split G W 2 b) (tb : t ∈ B) (ub : u ∈ B)
    (hx : x ∈ W \ B) (hy : y ∈ W \ B) (xt : G.Adj x t) (yu : G.Adj y u)
    (ne : x ≠ y) : Obstruction G B b t u x y := by
  obtain ⟨g,hg,eg,sg⟩ := (singletonLaw G bal mn no tb).mpr ⟨hx,xt.symm⟩
  obtain ⟨h,hh,eh,sh⟩ := (singletonLaw G bal mn no ub).mpr ⟨hy,yu.symm⟩
  have cr := leastCritical G mn
  have gg := eg.trans_lt (cr.2 t tb)
  have gh := eh.trans_lt (cr.2 u ub)
  have st := lowStable G (lowOutside G no mn.1 mn.2.1)
  have a : overlap B t u ⊆ B.erase t := erase_subset _ _
  have c : overlap B t u ⊆ B.erase u := by
    unfold overlap
    rw [erase_right_comm]
    exact erase_subset _ _
  exact ⟨opposedWitnesses G bal mn.1 st hx hy xt yu ne hg gg hh gh sg sh,
    g,h,smallRestrict G a hg gg,smallRestrict G c hh gh,
    coupledSignatures G mn.2.1 tb ub xt yu ne hg gg hh gh sg sh⟩

/-- A split follows if opposite nonedges cannot be chosen distinctly,
or if all proper partitions with fewer than b colours are comparable
on the common restriction. -/
theorem commonCoreSplit (bal : 2 + b = rk G W + 1) (mn : LeastCore G W B b)
    (tb : t ∈ B) (ub : u ∈ B) (hx : x ∈ W \ B) (hy : y ∈ W \ B)
    (xt : G.Adj x t) (yu : G.Adj y u) (ne : x ≠ y)
    (test : ¬ Opposed G B t u x y ∨
      ∀ g h, SmallOn G (overlap B t u) b g → SmallOn G (overlap B t u) b h →
        RefinesOn (overlap B t u) g h ∨ RefinesOn (overlap B t u) h g) :
    Split G W 2 b := by
  by_contra no
  obtain ⟨opp,g,h,a,c,n,r⟩ := pairLaw G bal mn no tb ub hx hy xt yu ne
  exact (test.resolve_left (fun z => z opp) g h a c).elim n r

/-- A *fixed* second neighbour y of a frozen deletion t gives the
obstruction simultaneously against all neighbours of x in B. In
particular this includes at least k-ω frozen neighbours of t if w=ω. -/
theorem frozenCoupling (bal : 2 + b = rk G W + 1) (mn : LeastCore G W B b)
    (no : ¬ Split G W 2 b) {w : ℕ}
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ w)
    (hx : x ∈ W \ B) (ht : t ∈ nb G (frozen G W B b) x) :
    ∃ y ∈ W \ B, y ≠ x ∧ G.Adj y t ∧
      (∀ u ∈ nb G B x, Obstruction G B b t u y x) ∧
      rk G W ≤ w + (nb G (nb G (frozen G W B b) x) t).card := by
  obtain ⟨fr,xt⟩ := (nbMem G).mp ht
  have tb := ((frozenMem G).mp fr).1
  obtain ⟨p,q,pq,sp,sq⟩ := (frozenIff G bal mn no tb).mp fr
  have other : ∃ y, y ≠ x ∧ Signature G B (W \ B) {y} t := by
    by_cases px : p = x
    · exact ⟨q,fun e => pq (px.trans e.symm),sq⟩
    exact ⟨p,px,sp⟩
  obtain ⟨y,ne,sy⟩ := other
  obtain ⟨hy,ty⟩ := (singletonLaw G bal mn no tb).mp sy
  refine ⟨y,hy,ne,ty.symm,?_,frozenDegree G bal mn no cap hx ((nbMem G).mpr ⟨tb,xt⟩)⟩
  intro u hu
  obtain ⟨ub,xu⟩ := (nbMem G).mp hu
  exact pairLaw G bal mn no tb ub hy hx ty.symm xu ne

end E628.Coupling

/- Erdős 628, P6. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results. R2 and the colour interface are due to @aptimass.
   We extend P3 transversals to arbitrary bases and compare two
   independent blocks using a single optimal colouring. -/
namespace E628.Twin
open Finset E628.Block E628.Partners E628.Escape E628.Coupling
open OMA.R_Erdos628_erdos_628_R2 OMA.R_Erdos628_erdos_628_R2_H2_R1
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W B K S A I P T : Finset V} {a b : ℕ} {t u x y : V} {g h : V → ℕ}

/-- On any prescribed ground set J, a subset S of J satisfies
this predicate exactly when it hits all traces A ∩ J. -/
def Covers (W K : Finset V) (a : ℕ) (S : Finset V) : Prop :=
  ∀ A ⊆ W \ K, Critical G A a → ∃ x ∈ A, x ∈ S

/-- Hitting all critical sets disjoint from K suffices without
assuming the failure of a partition. -/
theorem highOfCover (bal : a + b = rk G W + 1) (kw : K ⊆ W) (sw : S ⊆ W)
    (hit : Covers G W K a S) : b ≤ rk G (K ∪ S) := by
  by_contra! small
  have h := runion G (W \ (K ∪ S)) (K ∪ S)
  rw [sdiff_union_of_subset (union_subset kw sw)] at h
  obtain ⟨C,sub,rc,cc⟩ := rankCore (rankSmall G (rk G) (color_minimum G))
    (runion G) (show a ≤ rk G (W \ (K ∪ S)) by omega)
  have ck : C ⊆ W \ K := by
    intro z hz
    obtain ⟨zw,n⟩ := mem_sdiff.mp (sub hz)
    exact mem_sdiff.mpr ⟨zw,fun m => n (mem_union_left _ m)⟩
  obtain ⟨z,zc,zs⟩ := hit C ck ⟨rc,cc⟩
  exact (mem_sdiff.mp (sub zc)).2 (mem_union_right _ zs)

theorem coverLaw (bal : a + b = rk G W + 1) (no : ¬ Split G W a b)
    (kw : K ⊆ W) (sw : S ⊆ W) :
    b ≤ rk G (K ∪ S) ↔ Covers G W K a S := by
  refine ⟨?_,highOfCover G bal kw sw⟩
  intro hi A sub cr
  by_contra! miss
  have low := lowOutside G no (union_subset kw sw) hi
  have aw : A ⊆ W \ (K ∪ S) := by
    intro z hz
    obtain ⟨zw,n⟩ := mem_sdiff.mp (sub hz)
    exact mem_sdiff.mpr ⟨zw,fun m => (mem_union.mp m).elim n (miss z hz)⟩
  exact (not_le.mpr low) (cr.1.ge.trans (rmono G aw))

/-- No stability condition on the removed block or the transversal. -/
theorem coverBound (bal : a + b = rk G W + 1) (mn : LeastCore G W B b)
    (pb : P ⊆ B) (sw : S ⊆ W) (hit : Covers G W (B \ P) a S) :
    P.card ≤ S.card ∧ (P.card = S.card → LeastCore G W ((B \ P) ∪ S) b) := by
  have kw : B \ P ⊆ W := sdiff_subset.trans mn.1
  have hi := highOfCover G bal kw sw hit
  have uw := union_subset kw sw
  have q := (mn.2.2 _ uw hi).trans (card_union_le _ _)
  have sz := card_sdiff_add_card_eq_card pb
  refine ⟨by omega,fun eq => ⟨uw,hi,?_⟩⟩
  intro D dw hd
  have r := mn.2.2 _ dw hd
  exact (card_union_le _ _).trans (by omega)

theorem leastCover (bal : a + b = rk G W + 1) (mn : LeastCore G W B b)
    (no : ¬ Split G W a b) (pb : P ⊆ B) :
    Covers G W (B \ P) a P ∧
    ∀ S ⊆ W, Covers G W (B \ P) a S → P.card ≤ S.card := by
  refine ⟨?_,fun _ sw h => (coverBound G bal mn pb sw h).1⟩
  apply (coverLaw G bal no (sdiff_subset.trans mn.1) (pb.trans mn.1)).mp
  rw [sdiff_union_of_subset pb]
  exact mn.2.1

/-- Two stable sides complete the same base. -/
theorem twinRanks (bal : a + b = rk G W + 1) (mn : LeastCore G W B b)
    (pb : P ⊆ B) (st : Stable G P) (pos : P.Nonempty)
    (cl : Class G (W \ B) T a) :
    rk G (B \ P) + 1 = b ∧ b ≤ rk G ((B \ P) ∪ P) ∧ b ≤ rk G ((B \ P) ∪ T) := by
  obtain ⟨z,hz⟩ := pos
  have sub : B \ P ⊆ B.erase z := by
    intro v hv
    obtain ⟨vb,vp⟩ := mem_sdiff.mp hv
    exact mem_erase.mpr ⟨fun e => vp (e.symm ▸ hz),vb⟩
  have low := (rmono G sub).trans_lt ((leastCritical G mn).2 z (pb hz))
  have hi : b ≤ rk G ((B \ P) ∪ P) := by rw [sdiff_union_of_subset pb]; exact mn.2.1
  have le := hi.trans (runion G _ _)
  have sp := stableLow G st
  obtain ⟨D,ds,cr⟩ := blockExchange G bal cl st
  have incl : pool G T B P b ⊆ T := fun _ h => ((poolMem G).mp h).1
  exact ⟨by omega,hi,cr.1.ge.trans (rmono G (ds.trans (union_subset_union Subset.rfl incl)))⟩

/-- A colouring on the complement of A restricts to the base with
exactly the same palette. All signatures lie in A simultaneously. -/
theorem restrictLow (kw : K ⊆ W \ A) (base : rk G K + 1 = b)
    (low : rk G (W \ A) < b) :
    ∃ g, Proper G (W \ A) g ∧ Proper G K g ∧ (K.image g).card = rk G K ∧
      (W \ A).image g = K.image g ∧ ∀ I ⊆ W, sig G K I g ⊆ A ∩ I := by
  obtain ⟨f,hf,eq⟩ := (color_minimum G (W \ A)).1
  change ((W \ A).image f).card = rk G (W \ A) at eq
  have pk : Proper G K f := fun x hx y hy => hf x (kw hx) y (kw hy)
  have bound : rk G K ≤ (K.image f).card := (color_minimum G K).2 ⟨f,pk,rfl⟩
  have it := image_mono f kw
  have lim := card_le_card it
  have same := eq_of_subset_of_card_le it (by omega)
  refine ⟨f,hf,pk,by omega,same.symm,?_⟩
  intro I iw z hz
  obtain ⟨zi,hit⟩ := (sigMem G).mp hz
  refine mem_inter.mpr ⟨?_,zi⟩
  by_contra za
  have zw := mem_sdiff.mpr ⟨iw zi,za⟩
  have fc : f z ∈ K.image f := by rw [same]; exact mem_image_of_mem _ zw
  obtain ⟨v,vk,e,h⟩ := hit _ fc
  exact hf _ zw _ (kw vk) e h.symm

theorem nonemptySig (st : Stable G I) (dis : Disjoint K I) (hi : b ≤ rk G (K ∪ I))
    (hg : Proper G K g) (size : (K.image g).card < b) :
    (sig G K I g).Nonempty := by
  by_contra n
  have h := absorb G hg st dis
  rw [not_nonempty_iff_eq_empty.mp n,sdiff_empty] at h
  exact (not_le.mpr size) (hi.trans h)

def Joint (W A K : Finset V) (g : V → ℕ) : Prop :=
  Proper G (W \ A) g ∧ Proper G K g ∧ (K.image g).card = rk G K ∧
    (W \ A).image g = K.image g

/-- The same colouring works for both traces even if A is not critical. -/
theorem twinTrace (bal : a + b = rk G W + 1) (mn : LeastCore G W B b)
    (pb : P ⊆ B) (st : Stable G P) (pos : P.Nonempty)
    (cl : Class G (W \ B) T a) (ak : A ⊆ W \ (B \ P))
    (low : rk G (W \ A) < b) :
    ∃ g, Joint G W A (B \ P) g ∧
      (sig G (B \ P) P g).Nonempty ∧ sig G (B \ P) P g ⊆ A ∩ P ∧
      (sig G (B \ P) T g).Nonempty ∧ sig G (B \ P) T g ⊆ A ∩ T := by
  have kw : B \ P ⊆ W \ A := fun _ m => mem_sdiff.mpr
    ⟨mn.1 (mem_sdiff.mp m).1,fun h => (mem_sdiff.mp (ak h)).2 m⟩
  obtain ⟨base,hp,ht⟩ := twinRanks G bal mn pb st pos cl
  obtain ⟨f,hf,pk,sz,eq,sub⟩ := restrictLow G kw base low
  have dp : Disjoint (B \ P) P := disjoint_left.mpr fun _ m => (mem_sdiff.mp m).2
  have dt : Disjoint (B \ P) T :=
    disjoint_left.mpr fun _ m h => (mem_sdiff.mp (cl.1 h)).2 (mem_sdiff.mp m).1
  have small : ((B \ P).image f).card < b := by omega
  exact ⟨f,⟨hf,pk,sz,eq⟩,nonemptySig G st dp hp pk small,sub P (pb.trans mn.1),
    nonemptySig G cl.2.1 dt ht pk small,sub T (cl.1.trans sdiff_subset)⟩

def Realizes (K P T : Finset V) (t x : V) (g : V → ℕ) : Prop :=
  Proper G K g ∧ (K.image g).card = rk G K ∧
    sig G K P g = {t} ∧ sig G K T g = {x}

theorem twinSingleton (bal : a + b = rk G W + 1) (mn : LeastCore G W B b)
    (pb : P ⊆ B) (st : Stable G P) (cl : Class G (W \ B) T a)
    (ak : A ⊆ W \ (B \ P)) (low : rk G (W \ A) < b)
    (ap : A ∩ P = {t}) (atx : A ∩ T = {x}) :
    ∃ g, Joint G W A (B \ P) g ∧ Realizes G (B \ P) P T t x g := by
  have pos : P.Nonempty := ⟨t,(mem_inter.mp (ap.symm ▸ mem_singleton_self t :
    t ∈ A ∩ P)).2⟩
  obtain ⟨f,j,⟨u,hu⟩,su,⟨v,hv⟩,sv⟩ := twinTrace G bal mn pb st pos cl ak low
  rw [ap] at su
  rw [atx] at sv
  exact ⟨f,j,j.2.1,j.2.2.1,
    Subset.antisymm su (singleton_subset_iff.mpr ((mem_singleton.mp (su hu)) ▸ hu)),
    Subset.antisymm sv (singleton_subset_iff.mpr ((mem_singleton.mp (sv hv)) ▸ hv))⟩

/-- Failure of a simultaneous pair gives the partition A, W ∖ A. -/
theorem splitOfMissingPair (bal : a + b = rk G W + 1) (mn : LeastCore G W B b)
    (pb : P ⊆ B) (st : Stable G P) (cl : Class G (W \ B) T a)
    (ak : A ⊆ W \ (B \ P)) (hi : a ≤ rk G A)
    (ap : A ∩ P = {t}) (atx : A ∩ T = {x})
    (none : ¬ ∃ g, Realizes G (B \ P) P T t x g) :
    b ≤ rk G (W \ A) ∧ Split G W a b := by
  have h : b ≤ rk G (W \ A) := by
    by_contra! low
    obtain ⟨f,_,q⟩ := twinSingleton G bal mn pb st cl ak low ap atx
    exact none ⟨f,q⟩
  exact ⟨h,A,ak.trans sdiff_subset,hi,h⟩

omit [Fintype V] [DecidableEq V] in
/-- Refinement on a fixed domain implies signature inclusion,
even when the two palette sizes differ. -/
theorem sigMono (ref : RefinesOn K g h) : sig G K I g ⊆ sig G K I h := by
  intro z hz
  obtain ⟨zi,all⟩ := (sigMem G).mp hz
  refine (sigMem G).mpr ⟨zi,?_⟩
  intro d hd
  obtain ⟨w,wk,rfl⟩ := mem_image.mp hd
  obtain ⟨v,vk,e,c⟩ := all _ (mem_image_of_mem g wk)
  exact ⟨v,vk,e,ref v vk w wk c⟩

omit [Fintype V] [DecidableEq V] in
theorem pairUnique (pg : Realizes G K P T t x g) (ph : Realizes G K P T u y h)
    (ref : RefinesOn K g h) : t = u ∧ x = y := by
  have a := sigMono G (I := P) ref
  have c := sigMono G (I := T) ref
  rw [pg.2.2.1,ph.2.2.1] at a
  rw [pg.2.2.2,ph.2.2.2] at c
  exact ⟨mem_singleton.mp (a (mem_singleton_self _)),mem_singleton.mp (c (mem_singleton_self _))⟩

/-- The exact simultaneous pair is necessary for every cross edge. -/
theorem edgePair (bal : 2 + b = rk G W + 1) (mn : LeastCore G W B b)
    (no : ¬ Split G W 2 b) (pb : P ⊆ B) (st : Stable G P)
    (tp : t ∈ P) (hx : x ∈ W \ B) (tx : G.Adj t x) :
    ∃ g, Joint G W {t,x} (B \ P) g ∧ Realizes G (B \ P) P (W \ B) t x g := by
  have cl := twoClass G (lowOutside G no mn.1 mn.2.1)
  have ak : ({t,x} : Finset V) ⊆ W \ (B \ P) :=
    insert_subset (mem_sdiff.mpr ⟨mn.1 (pb tp),fun m => (mem_sdiff.mp m).2 tp⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
        fun m => (mem_sdiff.mp hx).2 (mem_sdiff.mp m).1⟩))
  have cq : G.IsClique (↑({t,x} : Finset V) : Set V) := by
    rw [coe_insert,coe_singleton]
    exact (G.isClique_singleton x).insert (by simpa using fun (_ : t ≠ x) => tx)
  have low : rk G (W \ {t,x}) < b :=
    lt_of_not_ge fun h => no ⟨_,ak.trans sdiff_subset,by rw [clRank G cq,card_pair tx.ne],h⟩
  apply twinSingleton G bal mn pb st cl ak low
  · ext z
    have nx : x ∉ P := fun m => (mem_sdiff.mp hx).2 (pb m)
    simp only [mem_inter,mem_insert,mem_singleton]
    exact ⟨fun ⟨e,m⟩ => e.resolve_right (fun q => nx (q ▸ m)),by rintro rfl; exact ⟨Or.inl rfl,tp⟩⟩
  ext z
  have nt : t ∉ W \ B := fun m => (mem_sdiff.mp m).2 (pb tp)
  simp only [mem_inter,mem_insert,mem_singleton]
  exact ⟨fun ⟨e,m⟩ => e.resolve_left (fun q => nt (q ▸ m)),by rintro rfl; exact ⟨Or.inr rfl,hx⟩⟩

noncomputable def both (K : Finset V) (t x : V) := nb G (nb G K t) x

omit [Fintype V] [DecidableEq V] in
theorem bothMem {v : V} : v ∈ both G K t x ↔ v ∈ K ∧ G.Adj t v ∧ G.Adj x v := by
  rw [both,nbMem,nbMem,and_assoc]

/-- Every colour on the complement of a cross edge has a common
representative in the fixed base K, by P3 forced colours. -/
theorem edgeColors (bal : 2 + b = rk G W + 1) (st : Stable G P) (sx : Stable G (W \ B))
    (tp : t ∈ P) (hx : x ∈ W \ B) (pg : Proper G (W \ {t,x}) g)
    (gg : ((W \ {t,x}).image g).card < b) :
    (W \ {t,x}).image g ⊆ (both G (B \ P) t x).image g := by
  let p := fun _ : V => (0 : ℕ)
  have hp : Proper G {x} p := fun _ a _ c e =>
    False.elim (e.ne ((mem_singleton.mp a).trans (mem_singleton.mp c).symm))
  have sp : (({x} : Finset V).image p).card < 2 := by simp
  intro d hd
  obtain ⟨v,m,tv,gv⟩ := forcedColors G (x := t) (show b + 2 = rk G W + 1 by omega)
    pg gg hp sp hd
  obtain ⟨vm,hit⟩ := (sigMem G).mp m
  obtain ⟨z,hz,vz,_⟩ := hit _ (mem_image_of_mem p (mem_singleton_self x))
  have xv : G.Adj x v := (mem_singleton.mp hz) ▸ vz.symm
  have vb : v ∈ B := by
    by_contra n
    exact sx _ hx _ (mem_sdiff.mpr ⟨(mem_sdiff.mp vm).1,n⟩) xv
  exact mem_image.mpr ⟨v,(bothMem G).mpr
    ⟨mem_sdiff.mpr ⟨vb,fun h => st _ tp _ h tv⟩,tv,xv⟩,gv⟩

theorem edgeLaw (bal : 2 + b = rk G W + 1) (mn : LeastCore G W B b)
    (no : ¬ Split G W 2 b) (pb : P ⊆ B) (st : Stable G P)
    (tp : t ∈ P) (hx : x ∈ W \ B) (tx : G.Adj t x) :
    b ≤ (both G (B \ P) t x).card + 1 ∧
    ∃ g, Proper G (W \ {t,x}) g ∧
      (W \ {t,x}).image g ⊆ (both G (B \ P) t x).image g := by
  obtain ⟨f,j,_⟩ := edgePair G bal mn no pb st tp hx tx
  have cl := twoClass G (lowOutside G no mn.1 mn.2.1)
  have size : ((W \ {t,x}).image f).card + 1 = b := by
    rw [j.2.2.2,j.2.2.1]
    exact (twinRanks G bal mn pb st ⟨t,tp⟩ cl).1
  have sub := edgeColors G bal st cl.2.1 tp hx j.1 (by omega)
  have le := (card_le_card sub).trans card_image_le
  exact ⟨by omega,f,j.1,sub⟩

/-- The colours of the other edge give distinct representatives
outside its common neighbourhood. This is an ordered difference. -/
theorem edgeSeparation (bal : 2 + b = rk G W + 1) (mn : LeastCore G W B b)
    (no : ¬ Split G W 2 b) (pb : P ⊆ B) (st : Stable G P)
    (tp : t ∈ P) (hx : x ∈ W \ B) (tx : G.Adj t x)
    (up : u ∈ P) (hy : y ∈ W \ B) (uy : G.Adj u y) (tu : t ≠ u) (xy : x ≠ y) :
    2 ≤ (both G (B \ P) u y \ both G (B \ P) t x).card := by
  obtain ⟨f,hf,sub⟩ := (edgeLaw G bal mn no pb st up hy uy).2
  have tm : t ∈ W \ {u,y} := mem_sdiff.mpr ⟨mn.1 (pb tp),fun m =>
    (mem_insert.mp m).elim tu (fun e => (mem_sdiff.mp hy).2 ((mem_singleton.mp e) ▸ pb tp))⟩
  have xm : x ∈ W \ {u,y} := mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun m =>
    (mem_insert.mp m).elim (fun e => (mem_sdiff.mp hx).2 (e.symm ▸ pb up))
      (fun e => xy (mem_singleton.mp e))⟩
  have inc : both G (B \ P) u y ⊆ W \ {u,y} := by
    intro z hz
    obtain ⟨zk,uz,yz⟩ := (bothMem G).mp hz
    exact mem_sdiff.mpr ⟨mn.1 (mem_sdiff.mp zk).1,fun m =>
      (mem_insert.mp m).elim uz.ne.symm (fun e => yz.ne.symm (mem_singleton.mp e))⟩
  obtain ⟨v,hv,ev⟩ := mem_image.mp (sub (mem_image_of_mem f tm))
  obtain ⟨w,hw,ew⟩ := mem_image.mp (sub (mem_image_of_mem f xm))
  have nv : v ∉ both G (B \ P) t x :=
    fun m => hf t tm v (inc hv) ((bothMem G).mp m).2.1 ev.symm
  have nw : w ∉ both G (B \ P) t x :=
    fun m => hf x xm w (inc hw) ((bothMem G).mp m).2.2 ew.symm
  have ne : v ≠ w := fun e => hf t tm x xm tx (ev.symm.trans ((congrArg f e).trans ew))
  exact one_lt_card.mpr ⟨v,mem_sdiff.mpr ⟨hv,nv⟩,w,mem_sdiff.mpr ⟨hw,nw⟩,ne⟩

/-- P2 Hall matching removes the need to assume given disjoint edges. -/
theorem stableBound (bal : 2 + b = rk G W + 1) (mn : LeastCore G W B b)
    (no : ¬ Split G W 2 b) (pb : P ⊆ B) (st : Stable G P) (big : 2 ≤ P.card) :
    b + 1 ≤ (B \ P).card ∧ b + 1 + P.card ≤ B.card := by
  obtain ⟨t,tp,u,up,ne⟩ := one_lt_card.mp big
  have cl := twoClass G (lowOutside G no mn.1 mn.2.1)
  obtain ⟨f,inj,hf⟩ := strongMatching G bal mn cl pb st
  let i : ↥P := ⟨t,tp⟩
  let j : ↥P := ⟨u,up⟩
  have eq : f i ≠ f j := fun e => ne (congrArg Subtype.val (inj e))
  have h := (edgeLaw G bal mn no pb st tp (hf i).1 (hf i).2.1.symm).1
  have sep := edgeSeparation G bal mn no pb st tp (hf i).1 (hf i).2.1.symm
    up (hf j).1 (hf j).2.1.symm ne eq
  have sub : both G (B \ P) t (f i) ⊆ B \ P := fun _ m => ((bothMem G).mp m).1
  have inc : both G (B \ P) u (f j) \ both G (B \ P) t (f i) ⊆
      (B \ P) \ both G (B \ P) t (f i) := fun _ m => mem_sdiff.mpr
        ⟨((bothMem G).mp (mem_sdiff.mp m).1).1,(mem_sdiff.mp m).2⟩
  have a := sep.trans (card_le_card inc)
  have c := card_sdiff_add_card_eq_card sub
  have d := card_sdiff_add_card_eq_card pb
  exact ⟨by omega,by omega⟩

theorem splitOfStable (bal : 2 + b = rk G W + 1) (mn : LeastCore G W B b)
    (pb : P ⊆ B) (st : Stable G P) (big : 2 ≤ P.card)
    (tight : B.card ≤ b + P.card) : Split G W 2 b := by
  by_contra no
  have h := (stableBound G bal mn no pb st big).2
  omega

end E628.Twin

/- Erdős 628, P7. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on maximum cliques. R2 and its colour interface
   are due to @aptimass. P4 supplies faceDegree and joinRank. -/
namespace E628.Incidence
open Finset E628.Block E628.Partners E628.Escape
open OMA.R_Erdos628_erdos_628_R2 OMA.R_Erdos628_erdos_628_R2_H2_R1
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W Q F R : Finset V} {a b : ℕ} {x y i : V}

def Stuck (W Q : Finset V) (a b : ℕ) : Prop :=
  ∀ F ⊆ Q, F.card = b → rk G (W \ F) < a

/-- A b-face contributes one incidence for each of its common neighbours.
A vertex contributes once for each b-subset of its neighbours in Q. -/
theorem countFaces (W Q : Finset V) (b : ℕ) :
    (∑ F ∈ powersetCard b Q, (common G W F).card) =
      ∑ x ∈ W, (nb G Q x).card.choose b := by
  classical
  let r := fun (F : Finset V) (x : V) => F ⊆ nb G Q x
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := powersetCard b Q) (t := W) r
  refine Eq.trans ?_ (h.trans ?_)
  · apply sum_congr rfl
    intro S hs
    have sq := (mem_powersetCard.mp hs).1
    apply congrArg Finset.card
    ext z
    rw [commonMem,mem_bipartiteAbove]
    constructor
    · rintro ⟨zw,e⟩
      exact ⟨(mem_sdiff.mp zw).1,fun v hv => (nbMem G).mpr ⟨sq hv,e v hv⟩⟩
    rintro ⟨zw,sub⟩
    exact ⟨mem_sdiff.mpr ⟨zw,fun m => ((nbMem G).mp (sub m)).2.ne rfl⟩,
      fun v hv => ((nbMem G).mp (sub hv)).2⟩
  apply sum_congr rfl
  intro z _
  rw [← card_powersetCard]
  apply congrArg Finset.card
  ext S
  rw [mem_bipartiteBelow,mem_powersetCard,mem_powersetCard]
  exact ⟨fun ⟨⟨_,n⟩,sub⟩ => ⟨sub,n⟩,fun ⟨sub,n⟩ =>
    ⟨⟨fun _ m => ((nbMem G).mp (sub m)).1,n⟩,sub⟩⟩

theorem incidenceLower (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V)) (low : Stuck G W Q a b) :
    (a - 1) * Q.card.choose b ≤ ∑ x ∈ W, (nb G Q x).card.choose b := by
  rw [← countFaces,Nat.mul_comm,← card_powersetCard,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro S hs
  obtain ⟨sq,n⟩ := mem_powersetCard.mp hs
  exact faceDegree G bal hb (sq.trans qw) (fun _ u _ v e => cq (sq u) (sq v) e)
    n (low S sq n)

omit [Fintype V] [DecidableEq V] in
theorem degreeMissing (Q : Finset V) (x : V) :
    (nb G Q x).card + (missing G Q x).card = Q.card := by
  classical
  unfold nb missing
  exact card_filter_add_card_filter_not (G.Adj x)

omit [Fintype V] [DecidableEq V] in
theorem missingSub (Q : Finset V) (x : V) : missing G Q x ⊆ Q :=
  fun _ h => ((missMem G).mp h).1

/-- If a clique misses only members of F in a maximum clique Q,
it cannot be larger than F. The two cliques may intersect. -/
theorem omissionBound (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ Q.card)
    (fq : F ⊆ Q) (rw : R ⊆ W) (cr : G.IsClique (R : Set V))
    (miss : ∀ z ∈ R, missing G Q z ⊆ F) : R.card ≤ F.card := by
  have sr : R ⊆ common G W (Q \ F) := by
    intro z hz
    have sees : ∀ v ∈ Q \ F, G.Adj z v := by
      intro v hv
      by_contra n
      exact (mem_sdiff.mp hv).2 (miss z hz ((missMem G).mpr ⟨(mem_sdiff.mp hv).1,n⟩))
    exact (commonMem G).mpr ⟨mem_sdiff.mpr ⟨rw hz,fun m => (sees z m).ne rfl⟩,sees⟩
  have dis : Disjoint (Q \ F) R := disjoint_left.mpr
    (fun _ m h => (mem_sdiff.mp ((commonMem G).mp (sr h)).1).2 m)
  have cl : G.IsClique (↑(Q \ F) : Set V) := fun _ u _ v n =>
    cq (mem_sdiff.mp u).1 (mem_sdiff.mp v).1 n
  have h := cap _ (union_subset (sdiff_subset.trans qw) rw) (enlargeClique G cl sr cr)
  rw [card_union_of_disjoint dis] at h
  have e := card_sdiff_add_card_eq_card fq
  omega

theorem omissionPos (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ Q.card) (xw : x ∈ W) :
    1 ≤ (missing G Q x).card := by
  have h := omissionBound G qw cq cap (missingSub G Q x) (singleton_subset_iff.mpr xw)
    (by rw [coe_singleton]; exact G.isClique_singleton x)
    (by intro z hz; rw [mem_singleton.mp hz])
  rwa [card_singleton] at h

theorem singleStable (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ Q.card)
    (xw : x ∈ W) (yw : y ∈ W) (mx : missing G Q x = {i}) (my : missing G Q y = {i}) :
    ¬ G.Adj x y := by
  intro e
  have cl : G.IsClique (↑({x,y} : Finset V) : Set V) := by
    rw [coe_insert,coe_singleton]
    exact (G.isClique_singleton y).insert (by simpa using fun (_ : x ≠ y) => e)
  have iq := missingSub G Q x
  rw [mx] at iq
  have h := omissionBound G qw cq cap iq (insert_subset xw (singleton_subset_iff.mpr yw)) cl
    (by
      intro z hz
      rcases mem_insert.mp hz with rfl|n
      · exact mx.subset
      rw [mem_singleton.mp n]
      exact my.subset)
  rw [card_pair e.ne,card_singleton] at h
  omega

noncomputable def exceptions (W Q : Finset V) (j : ℕ) :=
  W.filter fun z => j ≤ (missing G Q z).card

omit [Fintype V] [DecidableEq V] in
theorem exceptionMem {j : ℕ} : x ∈ exceptions G W Q j ↔
    x ∈ W ∧ j ≤ (missing G Q x).card := mem_filter

/-- Colour all one-omission profiles by their unique omitted point. -/
theorem ordinaryBound (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ Q.card) :
    rk G (W \ exceptions G W Q 2) ≤ Q.card := by
  let D := W \ exceptions G W Q 2
  have one : ∀ z ∈ D, ∃ i, missing G Q z = {i} := by
    intro z hz
    obtain ⟨zw,n⟩ := mem_sdiff.mp hz
    have pos := omissionPos G qw cq cap zw
    have bad : ¬ 2 ≤ (missing G Q z).card := fun h => n ((exceptionMem G).mpr ⟨zw,h⟩)
    exact card_eq_one.mp (by omega)
  by_cases hD : D.Nonempty
  · obtain ⟨v,_⟩ := hD
    let _ : Nonempty V := ⟨v⟩
    choose! i hi using one
    have iq : ∀ z ∈ D, i z ∈ Q := by
      intro z hz
      have h := missingSub G Q z
      rw [hi z hz] at h
      exact h (mem_singleton_self _)
    obtain ⟨g,hg,eg⟩ := (color_minimum G Q).1
    have good : Proper G D (g ∘ i) := by
      intro u hu w hw uw
      have ne : i u ≠ i w := fun e =>
        singleStable G qw cq cap (mem_sdiff.mp hu).1 (mem_sdiff.mp hw).1
          (hi u hu) (by rw [hi w hw,e]) uw
      exact hg _ (iq _ hu) _ (iq _ hw) (cq (iq _ hu) (iq _ hw) ne)
    have sub : D.image (g ∘ i) ⊆ Q.image g := by
      intro c hc
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
      exact mem_image_of_mem g (iq z hz)
    exact (show rk G D ≤ (D.image (g ∘ i)).card from
      (color_minimum G D).2 ⟨_,good,rfl⟩).trans ((card_le_card sub).trans card_image_le)
  change rk G D ≤ Q.card
  exact (rankSmall G (rk G) (color_minimum G) D).trans
    (by rw [not_nonempty_iff_eq_empty.mp hD,card_empty]; exact Nat.zero_le _)

theorem exceptionRank (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ Q.card) :
    rk G W - Q.card ≤ rk G (exceptions G W Q 2) ∧
      rk G W - Q.card ≤ (exceptions G W Q 2).card := by
  have e : exceptions G W Q 2 ⊆ W := fun _ h => ((exceptionMem G).mp h).1
  have h := runion G (W \ exceptions G W Q 2) (exceptions G W Q 2)
  rw [sdiff_union_of_subset e] at h
  have u := ordinaryBound G qw cq cap
  have z := rankSmall G (rk G) (color_minimum G) (exceptions G W Q 2)
  exact ⟨by omega,by omega⟩

theorem pascalStep {q r : ℕ} (hq : r + 1 ≤ q) (hb : 1 ≤ b) :
    (q - r).choose b =
      (q - (r+1)).choose (b-1) + (q - (r+1)).choose b := by
  have h := Nat.choose_succ_succ' (q - (r+1)) (b-1)
  rw [show q - (r+1) + 1 = q - r by omega,show b-1+1 = b by omega] at h
  exact h

/-- The first three levels of the omission count. -/
theorem pointCost {q m n : ℕ} (hq : 3 ≤ q) (hb : 1 ≤ b)
    (pos : 1 ≤ m) (total : n + m = q) :
    n.choose b + (if 2 ≤ m then (q-2).choose (b-1) else 0) +
      (if 3 ≤ m then (q-3).choose (b-1) else 0) ≤ (q-1).choose b := by
  have u : (q-1).choose b = (q-2).choose (b-1) + (q-2).choose b :=
    pascalStep (r := 1) (by omega) hb
  have v : (q-2).choose b = (q-3).choose (b-1) + (q-3).choose b :=
    pascalStep (r := 2) hq hb
  by_cases m3 : 3 ≤ m
  · rw [if_pos (show 2 ≤ m by omega),if_pos m3]
    have z := Nat.choose_le_choose b (show n ≤ q - 3 by omega)
    omega
  rw [if_neg m3,add_zero]
  by_cases m2 : 2 ≤ m
  · rw [if_pos m2]
    have z := Nat.choose_le_choose b (show n ≤ q - 2 by omega)
    omega
  rw [if_neg m2,add_zero]
  exact Nat.choose_le_choose b (by omega)

theorem incidenceUpper (hb : 1 ≤ b) (hq : 3 ≤ Q.card)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ Q.card) :
    (∑ x ∈ W, (nb G Q x).card.choose b) +
      (exceptions G W Q 2).card * (Q.card - 2).choose (b - 1) +
      (exceptions G W Q 3).card * (Q.card - 3).choose (b - 1) ≤
      W.card * (Q.card - 1).choose b := by
  have h := sum_le_sum (s := W) (fun x hx =>
    pointCost hq hb (omissionPos G qw cq cap hx) (degreeMissing G Q x))
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at h
  exact h

/-- A weighted lower bound on the order, with a chromatic contribution
from the exceptional set and an additional term for all larger profiles. -/
theorem weightedOrder (bal : a + b = rk G W + 1) (hb : 1 ≤ b) (hq : 3 ≤ Q.card)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ Q.card)
    (low : Stuck G W Q a b) :
    (a - 1) * Q.card.choose b +
      (rk G W - Q.card) * (Q.card - 2).choose (b - 1) +
      (exceptions G W Q 3).card * (Q.card - 3).choose (b - 1) ≤
      W.card * (Q.card - 1).choose b := by
  have lo := incidenceLower G bal hb qw cq low
  have ex := (exceptionRank G qw cq cap).2
  exact (Nat.add_le_add_right (Nat.add_le_add lo (Nat.mul_le_mul_right _ ex)) _).trans
    (incidenceUpper G hb hq qw cq cap)

theorem splitOfWeight (bal : a + b = rk G W + 1) (hb : 1 ≤ b) (hq : 3 ≤ Q.card)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ Q.card)
    (small : W.card * (Q.card - 1).choose b <
      (a - 1) * Q.card.choose b +
      (rk G W - Q.card) * (Q.card - 2).choose (b - 1) +
      (exceptions G W Q 3).card * (Q.card - 3).choose (b - 1)) :
    ∃ F ⊆ Q, F.card = b ∧ a ≤ rk G (W \ F) ∧ Split G W a b := by
  have h : ¬ Stuck G W Q a b := fun low =>
    (not_le.mpr small) (weightedOrder G bal hb hq qw cq cap low)
  unfold Stuck at h
  push Not at h
  obtain ⟨S,sq,n,hi⟩ := h
  have cl : G.IsClique (S : Set V) := fun _ u _ v ne => cq (sq u) (sq v) ne
  exact ⟨S,sq,n,hi,W \ S,sdiff_subset,hi,by
    rw [Finset.sdiff_sdiff_eq_self (sq.trans qw),clRank G cl,n]⟩

/-- If all omissions of a set R outside Q fit inside a failing
b-face F, R can use at most the chromatic gap above Q. Neither
maximality of Q nor failure at other faces is needed. -/
theorem supportRank (bal : a + b = rk G W + 1)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V)) (fq : F ⊆ Q)
    (n : F.card = b) (low : rk G (W \ F) < a)
    (out : R ⊆ W \ Q) (miss : ∀ z ∈ R, missing G Q z ⊆ F) :
    rk G R ≤ rk G W - Q.card := by
  have complete : ∀ z ∈ R, ∀ v ∈ Q \ F, G.Adj z v := by
    intro z hz v hv
    by_contra no
    exact (mem_sdiff.mp hv).2 (miss z hz ((missMem G).mpr ⟨(mem_sdiff.mp hv).1,no⟩))
  have cl : G.IsClique (↑(Q \ F) : Set V) :=
    fun _ u _ v ne => cq (mem_sdiff.mp u).1 (mem_sdiff.mp v).1 ne
  have sub : R ∪ (Q \ F) ⊆ W \ F := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · obtain ⟨vw,vq⟩ := mem_sdiff.mp (out h)
      exact mem_sdiff.mpr ⟨vw,fun m => vq (fq m)⟩
    exact mem_sdiff.mpr ⟨qw (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have le := (rmono G sub).trans_lt low
  rw [joinRank G complete,clRank G cl] at le
  have sz := card_sdiff_add_card_eq_card fq
  omega

/-- Consequently every outside set of rank exceeding the gap
has more than b distinct omissions, unless some face wins. -/
theorem supportSpread (bal : a + b = rk G W + 1)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V)) (bq : b ≤ Q.card)
    (low : Stuck G W Q a b) (out : R ⊆ W \ Q) (hi : rk G W - Q.card < rk G R) :
    b < (R.biUnion (missing G Q)).card := by
  by_contra! small
  have sub : R.biUnion (missing G Q) ⊆ Q := by
    intro i hi'
    obtain ⟨z,_,m⟩ := mem_biUnion.mp hi'
    exact missingSub G Q z m
  obtain ⟨S,m,sq,n⟩ := exists_subsuperset_card_eq sub small bq
  exact (not_le.mpr hi) (supportRank G bal qw cq sq n (low S sq n) out
    (fun z hz _ h => m (mem_biUnion.mpr ⟨z,hz,h⟩)))

theorem splitOfSupport (bal : a + b = rk G W + 1)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V)) (bq : b ≤ Q.card)
    (out : R ⊆ W \ Q) (hi : rk G W - Q.card < rk G R)
    (small : (R.biUnion (missing G Q)).card ≤ b) :
    ∃ F ⊆ Q, F.card = b ∧ a ≤ rk G (W \ F) ∧ Split G W a b := by
  have sub : R.biUnion (missing G Q) ⊆ Q := by
    intro i hi'
    obtain ⟨z,_,m⟩ := mem_biUnion.mp hi'
    exact missingSub G Q z m
  obtain ⟨S,m,sq,n⟩ := exists_subsuperset_card_eq sub small bq
  have win : a ≤ rk G (W \ S) := by
    by_contra! low
    exact (not_le.mpr hi) (supportRank G bal qw cq sq n low out
      (fun z hz _ h => m (mem_biUnion.mpr ⟨z,hz,h⟩)))
  have cl : G.IsClique (S : Set V) := fun _ u _ v ne => cq (sq u) (sq v) ne
  exact ⟨S,sq,n,win,W \ S,sdiff_subset,win,by
    rw [Finset.sdiff_sdiff_eq_self (sq.trans qw),clRank G cl,n]⟩

end E628.Incidence

/- Erdős 628, P8. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results. R2 and the colour interface are due to @aptimass.
   The existence result when ω ≥ max(a,b) is classical, due to Stiebitz
   [Sti88], see Zi-Xia Song's survey, Theorem 2.2(iii). We adapt the
   sequence of replacements to two prescribed cliques or to a prescribed
   transversal, keeping a base and tracking the number of genuine moves. -/
namespace E628.Routes
open Finset E628.Block E628.Partners E628.Escape
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W Q P B C D A S : Finset V} {a b n : ℕ}

/-- Each of the n steps changes the b-clique, preserving P throughout.
The strict inequality of consecutive faces rules out stationary steps. -/
inductive Route (W P : Finset V) (b : ℕ) : Finset V → Finset V → ℕ → Prop
  | stop {B : Finset V} (f : Face G W b B) (p : P ⊆ B) : Route W P b B B 0
  | move {B C D : Finset V} {m : ℕ} (f : Face G W b B) (p : P ⊆ B)
      (change : B ≠ C) (step : Step b B C) (tail : Route W P b C D m) :
      Route W P b B D (m + 1)

def Reach (W P B : Finset V) (a b n : ℕ) : Prop :=
  ∃ D m, m ≤ n ∧ Route G W P b B D m ∧ Face G W b D ∧ P ⊆ D ∧ a ≤ rk G (W \ D)

omit [Fintype V] [DecidableEq V] in
theorem appendMove (path : Route G W P b B C n)
    (change : C ≠ D) (step : Step b C D) (fd : Face G W b D) (pd : P ⊆ D) :
    Route G W P b B D (n+1) := by
  induction path with
  | stop f p => exact .move f p change step (.stop fd pd)
  | move f p ne s _ ih => exact .move f p ne s (ih change step)

theorem reachSplit (path : Reach G W P B a b n) : Split G W a b := by
  obtain ⟨D,_,_,_,⟨dw,cd,sd⟩,_,win⟩ := path
  exact ⟨W \ D,sdiff_subset,win,by rw [Finset.sdiff_sdiff_eq_self dw,clRank G cd,sd]⟩

/-- Small sets can always be avoided. For clique obstacles the usual
clique gap suffices regardless of the size of the obstacle. -/
def Allowed (W S : Finset V) (a : ℕ) : Prop :=
  S.card < a ∨ (G.IsClique (S : Set V) ∧
    ∀ D ⊆ W, G.IsClique (D : Set V) → D.card < rk G W)

theorem outsideCommon (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (start : Face G W b B) (low : rk G (W \ B) < a)
    (ok : Allowed G W S a) (touch : (B ∩ S).Nonempty) :
    ∃ x ∈ common G W B, x ∉ S := by
  have count := faceDegree G bal hb start.1 start.2.1 start.2.2 low
  by_contra! sub
  have inc : common G W B ⊆ S := fun x hx => sub x hx
  rcases ok with small|⟨cl,gap⟩
  · obtain ⟨t,ht⟩ := touch
    have nt : t ∉ common G W B := fun m =>
      (mem_sdiff.mp ((commonMem G).mp m).1).2 (mem_inter.mp ht).1
    have l := card_le_card (insert_subset (mem_inter.mp ht).2 inc)
    rw [card_insert_of_notMem nt] at l
    omega
  have cw : common G W B ⊆ W := fun _ h => (mem_sdiff.mp ((commonMem G).mp h).1).1
  have dis : Disjoint B (common G W B) := disjoint_left.mpr
    (fun _ m h => (mem_sdiff.mp ((commonMem G).mp h).1).2 m)
  have c : G.IsClique (↑(common G W B) : Set V) := fun _ m _ h e => cl (inc m) (inc h) e
  have bad := gap _ (union_subset start.1 cw) (enlargeClique G start.2.1 Subset.rfl c)
  rw [card_union_of_disjoint dis,start.2.2] at bad
  omega

/-- Every failed face meeting S has an actual replacement that keeps
all its vertices outside S and decreases the intersection by one. -/
theorem moveOff (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (start : Face G W b B) (low : rk G (W \ B) < a)
    (ok : Allowed G W S a) (touch : (B ∩ S).Nonempty) :
    ∃ C, Face G W b C ∧ B ≠ C ∧ Step b B C ∧ B \ S ⊆ C \ S ∧
      (C ∩ S).card + 1 = (B ∩ S).card := by
  obtain ⟨x,hx,xs⟩ := outsideCommon G bal hb start low ok touch
  obtain ⟨xw,xb⟩ := mem_sdiff.mp ((commonMem G).mp hx).1
  obtain ⟨t,ht⟩ := touch
  have ti : t ∈ insert x B := mem_insert_of_mem (mem_inter.mp ht).1
  have sz : (insert x B).card = b + 1 := by rw [card_insert_of_notMem xb,start.2.2]
  have f := faceErase G (insert_subset xw start.1) (cliqueAdd G start.2.1 hx) sz ti
  refine ⟨_,f,?_,⟨_,subset_insert x B,erase_subset t (insert x B),sz.le⟩,?_,?_⟩
  · intro e
    exact notMem_erase t (insert x B) (e ▸ (mem_inter.mp ht).1)
  · intro u hu
    obtain ⟨ub,us⟩ := mem_sdiff.mp hu
    exact mem_sdiff.mpr ⟨mem_erase.mpr
      ⟨fun e => us (e.symm ▸ (mem_inter.mp ht).2),mem_insert_of_mem ub⟩,us⟩
  rw [erase_inter,insert_inter_of_notMem xs,card_erase_of_mem ht]
  have n := card_pos.mpr (show (B ∩ S).Nonempty from ⟨t,ht⟩)
  omega

/-- Avoid S or find a winner earlier. Each move accounts for exactly
one member of the initial intersection. Choose P = B ∖ S to retain
every original vertex outside the obstacle at every intermediate face. -/
theorem avoidance {B : Finset V} (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (start : Face G W b B) (ok : Allowed G W S a) (base : P ⊆ B \ S) :
    ∃ D m, Route G W P b B D m ∧ Face G W b D ∧ P ⊆ D ∧
      B \ S ⊆ D \ S ∧ m + (D ∩ S).card = (B ∩ S).card ∧
      (a ≤ rk G (W \ D) ∨ Disjoint D S) := by
  have pb := base.trans sdiff_subset
  by_cases win : a ≤ rk G (W \ B)
  · exact ⟨B,0,.stop start pb,start,pb,Subset.rfl,zero_add _,Or.inl win⟩
  by_cases hit : (B ∩ S).Nonempty
  · obtain ⟨C,fc,ne,step,sub,drop⟩ := moveOff G bal hb start (lt_of_not_ge win) ok hit
    obtain ⟨D,m,r,fd,pd,inc,eq,finish⟩ := avoidance bal hb fc ok (base.trans sub)
    exact ⟨D,m+1,.move start pb ne step r,fd,pd,sub.trans inc,by omega,finish⟩
  exact ⟨B,0,.stop start pb,start,pb,Subset.rfl,zero_add _,
    Or.inr (disjoint_left.mpr fun z hz zs => hit ⟨z,mem_inter.mpr ⟨hz,zs⟩⟩)⟩
termination_by (B ∩ S).card
decreasing_by omega

/-- An avoidance problem in which every disjoint terminal face wins. -/
theorem winByAvoiding (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (start : Face G W b B) (ok : Allowed G W S a) (base : P ⊆ B \ S)
    (finish : ∀ D, Face G W b D → P ⊆ D → Disjoint D S → a ≤ rk G (W \ D)) :
    Reach G W P B a b (B ∩ S).card ∧ Split G W a b := by
  obtain ⟨D,m,r,fd,pd,_,eq,h⟩ := avoidance G bal hb start ok base
  have win : a ≤ rk G (W \ D) := h.elim id (finish D fd pd)
  have path : Reach G W P B a b (B ∩ S).card := ⟨D,m,by omega,r,fd,pd,win⟩
  exact ⟨path,reachSplit G path⟩

/-- Two prescribed cliques. At most their intersection size in moves,
starting at B and retaining B ∖ A throughout. -/
theorem twoCliques (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (gap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card < rk G W)
    (start : Face G W b B) (target : Face G W a A) :
    Reach G W (B \ A) B a b (B ∩ A).card ∧ Split G W a b := by
  apply winByAvoiding G bal hb start (Or.inr ⟨target.2.1,gap⟩) Subset.rfl
  intro D _ _ dis
  have sub : A ⊆ W \ D := fun _ m => mem_sdiff.mpr
    ⟨target.1 m,fun h => disjoint_left.mp dis h m⟩
  have hi := rmono G sub
  rwa [clRank G target.2.1,target.2.2] at hi

/-- Pick the a-clique so the overlap with a prescribed b-subclique
is minimal within Q. Every member of Q is in at least one of them. -/
theorem insideClique (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (gap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card < rk G W)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V)) (aq : a ≤ Q.card)
    (bq : B ⊆ Q) (sz : B.card = b) :
    ∃ A ⊆ Q, A.card = a ∧ B ∪ A = Q ∧ (B ∩ A).card = rk G W + 1 - Q.card ∧
      Reach G W (B \ A) B a b (rk G W + 1 - Q.card) ∧ Split G W a b := by
  have h := gap Q qw cq
  have l := card_sdiff_add_card_eq_card bq
  obtain ⟨A,sub,inc,n⟩ := exists_subsuperset_card_eq (show Q \ B ⊆ Q from sdiff_subset)
    (show (Q \ B).card ≤ a by omega) aq
  have eq : B ∪ A = Q := by
    apply Subset.antisymm (union_subset bq inc)
    intro z hz
    by_cases zb : z ∈ B
    · exact mem_union_left _ zb
    exact mem_union_right _ (sub (mem_sdiff.mpr ⟨hz,zb⟩))
  have m := card_union_add_card_inter B A
  rw [eq] at m
  have e : (B ∩ A).card = rk G W + 1 - Q.card := by omega
  have f : Face G W b B := ⟨bq.trans qw,fun _ u _ v ne => cq (bq u) (bq v) ne,sz⟩
  have g : Face G W a A := ⟨inc.trans qw,fun _ u _ v ne => cq (inc u) (inc v) ne,n⟩
  have result := twoCliques G bal hb gap f g
  rw [e] at result
  exact ⟨A,inc,n,eq,e,result⟩

/-- Classical clique range of Stiebitz [Sti88] in the rank interface. -/
theorem stiebitz (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (gap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card < rk G W)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V)) (large : max a b ≤ Q.card) :
    Split G W a b := by
  obtain ⟨aq,bq⟩ := max_le_iff.mp large
  obtain ⟨B,sub,sz⟩ := exists_subset_card_eq bq
  obtain ⟨_,_,_,_,_,_,win⟩ := insideClique G bal hb gap qw cq aq sub sz
  exact win

/-- S meets all n-cliques in W through P. -/
def HitsAll (W P S : Finset V) (n : ℕ) : Prop :=
  ∀ D, Face G W n D → P ⊆ D → ¬ Disjoint D S

/-- Transversals in the common neighbourhood give transversals
of cliques through P after restoring the base. -/
theorem liftHits (hit : ∀ U, Face G (common G W P) (n - P.card) U → ¬ Disjoint U S) :
    HitsAll G W P S n := by
  intro D fd pd dis
  have sub : D \ P ⊆ common G W P := by
    intro x hx
    obtain ⟨xd,xp⟩ := mem_sdiff.mp hx
    exact (commonMem G).mpr ⟨mem_sdiff.mpr ⟨fd.1 xd,xp⟩,fun y hy =>
      fd.2.1 xd (pd hy) (fun e => xp (e.symm ▸ hy))⟩
  have cl : G.IsClique (↑(D \ P) : Set V) :=
    fun _ u _ v e => fd.2.1 (mem_sdiff.mp u).1 (mem_sdiff.mp v).1 e
  have sz : (D \ P).card = n - P.card := by rw [card_sdiff_of_subset pd,fd.2.2]
  exact hit _ ⟨sub,cl,sz⟩ (disjoint_left.mpr
    (fun _ m h => disjoint_left.mp dis (mem_sdiff.mp m).1 h))

/-- No clique gap or order bound is needed for the first transversal test. -/
theorem hitRoute (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (start : Face G W b B) (base : P ⊆ B \ S) (small : S.card < a)
    (hit : HitsAll G W P S b) :
    Reach G W P B a b (B ∩ S).card ∧ Split G W a b := by
  apply winByAvoiding G bal hb start (Or.inl small) base
  exact fun D fd pd dis => False.elim (hit D fd pd dis)

theorem commonRoute (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (start : Face G W b B) (pb : P ⊆ B) (sc : S ⊆ common G W P) (small : S.card < a)
    (hit : ∀ U, Face G (common G W P) (b - P.card) U → ¬ Disjoint U S) :
    Reach G W P B a b (B ∩ S).card ∧ Split G W a b := by
  have base : P ⊆ B \ S := fun _ h => mem_sdiff.mpr
    ⟨pb h,fun m => (mem_sdiff.mp ((commonMem G).mp (sc m)).1).2 h⟩
  exact hitRoute G bal hb start base small (liftHits G hit)

variable {K : Finset V}

/-- If S hits all (b+1)-cliques through P, any (b-1)-clique through
P avoiding S has a common neighbourhood covered by S. -/
theorem coveredLink (hit : HitsAll G W P S (b+1))
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (sz : K.card + 1 = b)
    (pk : P ⊆ K) (dis : Disjoint K S) : Stable G (common G W K \ S) := by
  intro x hx y hy e
  obtain ⟨xc,xs⟩ := mem_sdiff.mp hx
  obtain ⟨yc,ys⟩ := mem_sdiff.mp hy
  obtain ⟨xw,xk⟩ := mem_sdiff.mp ((commonMem G).mp xc).1
  obtain ⟨yw,yk⟩ := mem_sdiff.mp ((commonMem G).mp yc).1
  have xn : x ∉ insert y K := fun h => (mem_insert.mp h).elim e.ne xk
  have hxc : x ∈ common G W (insert y K) := by
    apply (commonMem G).mpr
    refine ⟨mem_sdiff.mpr ⟨xw,xn⟩,?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|zk
    · exact e
    exact ((commonMem G).mp xc).2 _ zk
  have f : Face G W (b+1) (insert x (insert y K)) :=
    ⟨insert_subset xw (insert_subset yw kw),cliqueAdd G (cliqueAdd G ck yc) hxc,
      by rw [card_insert_of_notMem xn,card_insert_of_notMem yk,sz]⟩
  apply hit _ f (fun _ m => mem_insert_of_mem (mem_insert_of_mem (pk m)))
  apply disjoint_left.mpr
  intro z hz zs
  rcases mem_insert.mp hz with rfl|m
  · exact xs zs
  rcases mem_insert.mp m with rfl|m'
  · exact ys zs
  exact disjoint_left.mp dis m' zs

/-- A final failed b-clique avoiding a transversal of the next
clique size can be repaired by one more exchange, via P3. -/
theorem lastMove (bal : a + b = rk G W + 1) (ha : 2 ≤ a)
    (gap : ∀ U ⊆ W, G.IsClique (U : Set V) → U.card < rk G W)
    (few : P.card < b) (small : S.card < a) (hit : HitsAll G W P S (b+1))
    (fd : Face G W b D) (pd : P ⊆ D) (dis : Disjoint D S) (low : rk G (W \ D) < a) :
    ∃ C, Face G W b C ∧ P ⊆ C ∧ D ≠ C ∧ Step b D C ∧ a ≤ rk G (W \ C) := by
  have sz := card_sdiff_add_card_eq_card pd
  rw [fd.2.2] at sz
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (D \ P).card by omega)
  obtain ⟨td,tp⟩ := mem_sdiff.mp ht
  let K := D.erase t
  have kd : K ⊆ D := erase_subset _ _
  have pk : P ⊆ K := fun _ h => mem_erase.mpr ⟨fun e => tp (e ▸ h),pd h⟩
  have ck : G.IsClique (K : Set V) := fun _ u _ v ne => fd.2.1 (kd u) (kd v) ne
  have ksize : K.card + 1 = b := by
    rw [← fd.2.2,← insert_erase td,card_insert_of_notMem (notMem_erase t D)]
  have d : Disjoint K S := disjoint_left.mpr fun _ m => disjoint_left.mp dis (kd m)
  have cover := coveredLink G hit (kd.trans fd.1) ck ksize pk d
  have tc : t ∈ common G W K := (commonMem G).mpr
    ⟨mem_sdiff.mpr ⟨fd.1 td,notMem_erase _ _⟩,fun z hz =>
      fd.2.1 td (kd hz) (mem_erase.mp hz).1.symm⟩
  obtain ⟨x,hx,_,win⟩ := cliqueCoverStep G bal ha gap (kd.trans fd.1) ck ksize
    ⟨t,tc⟩ cover small
  obtain ⟨xw,xk⟩ := mem_sdiff.mp ((commonMem G).mp hx).1
  have fc : Face G W b (insert x K) :=
    ⟨insert_subset xw (kd.trans fd.1),cliqueAdd G ck hx,by rw [card_insert_of_notMem xk,ksize]⟩
  have step : Step b D (insert x K) := ⟨insert x D,subset_insert _ _,insert_subset_insert x kd,
    (card_insert_le _ _).trans (by rw [fd.2.2])⟩
  exact ⟨_,fc,pk.trans (subset_insert _ _),fun e => (not_le.mpr low) (e.symm ▸ win),step,win⟩

/-- The transversal need only hit (b+1)-cliques, at the cost of at
most one extra move. The protected set P survives even that move. -/
theorem nextHitRoute (bal : a + b = rk G W + 1) (ha : 2 ≤ a)
    (gap : ∀ U ⊆ W, G.IsClique (U : Set V) → U.card < rk G W)
    (start : Face G W b B) (base : P ⊆ B \ S) (few : P.card < b)
    (small : S.card < a) (hit : HitsAll G W P S (b+1)) :
    Reach G W P B a b ((B ∩ S).card + 1) ∧ Split G W a b := by
  obtain ⟨D,m,r,fd,pd,_,eq,h⟩ := avoidance G bal (by omega) start (Or.inl small) base
  have path : Reach G W P B a b ((B ∩ S).card + 1) := by
    by_cases win : a ≤ rk G (W \ D)
    · exact ⟨D,m,by omega,r,fd,pd,win⟩
    obtain ⟨C,fc,pc,ne,step,won⟩ :=
      lastMove G bal ha gap few small hit fd pd (h.resolve_left win) (lt_of_not_ge win)
    exact ⟨C,m+1,by omega,appendMove G r ne step fc pc,fc,pc,won⟩
  exact ⟨path,reachSplit G path⟩

theorem nextCommonRoute (bal : a + b = rk G W + 1) (ha : 2 ≤ a)
    (gap : ∀ U ⊆ W, G.IsClique (U : Set V) → U.card < rk G W)
    (start : Face G W b B) (pb : P ⊆ B) (few : P.card < b)
    (sc : S ⊆ common G W P) (small : S.card < a)
    (hit : ∀ U, Face G (common G W P) (b+1-P.card) U → ¬ Disjoint U S) :
    Reach G W P B a b ((B ∩ S).card + 1) ∧ Split G W a b := by
  have base : P ⊆ B \ S := fun _ h => mem_sdiff.mpr
    ⟨pb h,fun m => (mem_sdiff.mp ((commonMem G).mp (sc m)).1).2 h⟩
  exact nextHitRoute G bal ha gap start base few small (liftHits G hit)

end E628.Routes
