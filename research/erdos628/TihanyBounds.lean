import Links

/- Erdős 628, P10. Rafael Jerônimo (@rafajero) with Codex.
   Local colour tests via the links of pairs of positions. Auxiliary
   results using the R2 interface (@aptimass) and P4, P7, P9. -/
namespace E628.Pentagon
open Finset E628.Block E628.Partners E628.Escape E628.Incidence E628.Links
open OMA.R_Erdos628_erdos_628_R2 OMA.R_Erdos628_erdos_628_R2_H2_R1
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W Q R T : Finset V} {a b q m : ℕ} {x y i j k u v : V}

/-- Common neighbourhood of all but two positions. -/
noncomputable def link (W Q : Finset V) (i j : V) := common G W (Q \ {i,j})

theorem inLink (h : x ∈ cell G W Q T) (sub : T ⊆ {i,j}) : x ∈ link G W Q i j := by
  obtain ⟨xw,mx⟩ := (cellMem G).mp h
  have sees : ∀ w ∈ Q \ {i,j}, G.Adj x w := by
    intro w hw
    by_contra n
    exact (mem_sdiff.mp hw).2 (sub (mx ▸ (missMem G).mpr ⟨(mem_sdiff.mp hw).1,n⟩))
  exact (commonMem G).mpr ⟨mem_sdiff.mpr ⟨xw,fun r => (sees x r).ne rfl⟩,sees⟩

theorem linkEq (f : Face G W q Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ q) (ij : i ≠ j) :
    link G W Q i j = cell G W Q {i} ∪ cell G W Q {j} ∪ cell G W Q {i,j} := by
  ext x
  simp only [mem_union]
  constructor
  · intro h
    obtain ⟨xm,see⟩ := (commonMem G).mp h
    have xw := (mem_sdiff.mp xm).1
    have sub : missing G Q x ⊆ {i,j} := by
      intro z hz
      obtain ⟨zq,n⟩ := (missMem G).mp hz
      by_contra t
      exact n (see z (mem_sdiff.mpr ⟨zq,t⟩))
    by_cases eq : missing G Q x = {i,j}
    · exact Or.inr ((cellMem G).mpr ⟨xw,eq⟩)
    have pos := omissionPos G f.1 f.2.1 (by rw [f.2.2]; exact cap) xw
    have lt := card_lt_card (show missing G Q x ⊂ {i,j} from
      ⟨sub,fun d => eq (Subset.antisymm sub d)⟩)
    rw [card_pair ij] at lt
    obtain ⟨l,mx⟩ := card_eq_one.mp (show (missing G Q x).card = 1 by omega)
    have mem := sub (show l ∈ missing G Q x by rw [mx]; simp)
    rw [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact Or.inl (Or.inl ((cellMem G).mpr ⟨xw,mx⟩))
    exact Or.inl (Or.inr ((cellMem G).mpr ⟨xw,mx⟩))
  rintro ((h|h)|h)
  · exact inLink G h (by simp)
  · exact inLink G h (by simp)
  exact inLink G h (Subset.refl _)

omit [Fintype V] in
theorem coreSize (f : Face G W (b+1) Q) (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j) :
    (Q \ {i,j}).card + 1 = b := by
  have t := card_sdiff_add_card_eq_card (show ({i,j} : Finset V) ⊆ Q from
    insert_subset iq (singleton_subset_iff.mpr jq))
  rw [card_pair ij,f.2.2] at t
  omega

theorem linkThin (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j) : Thin G (link G W Q i j) :=
  noTriangle G (sdiff_subset.trans f.1)
    (fun _ h _ h' d => f.2.1 (mem_sdiff.mp h).1 (mem_sdiff.mp h').1 d)
    (coreSize G f iq jq ij) cap

theorem linkRich (bal : a + b = rk G W + 1) (bad : Trapped G W a b)
    (f : Face G W (b+1) Q) (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j) :
    Rich G (link G W Q i j) a := by
  have kw : Q \ {i,j} ⊆ W := sdiff_subset.trans f.1
  have ck : G.IsClique (↑(Q \ {i,j}) : Set V) :=
    fun _ h _ h' d => f.2.1 (mem_sdiff.mp h).1 (mem_sdiff.mp h').1 d
  have sz := coreSize G f iq jq ij
  apply commonRich G bal kw ck sz
  intro z hz
  obtain ⟨zw,zk⟩ := mem_sdiff.mp ((commonMem G).mp hz).1
  exact bad _ ⟨insert_subset zw kw,cliqueAdd G ck hz,by rw [card_insert_of_notMem zk,sz]⟩

/-- A closed walk of length five, necessarily a pentagon in a triangle-free link. -/
def Five (R : Finset V) : Prop :=
  ∃ x ∈ R, ∃ u ∈ R, ∃ i ∈ R, ∃ v ∈ R, ∃ y ∈ R,
    G.Adj x u ∧ G.Adj u i ∧ G.Adj i v ∧ G.Adj v y ∧ G.Adj y x

def Clear (W Q : Finset V) : Prop :=
  ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → ¬ Five G (link G W Q i j)

def ClearAfter (W Q : Finset V) : Prop :=
  ∀ j ∈ Q, ∀ z ∈ cell G W Q {j}, Clear G W (Replace Q j z)

/-- A repair at j and a conflict with an i-singleton exhibit x,u,i,j,y,x. -/
theorem fixedFive (f : Face G W q Q) (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j)
    (hx : x ∈ cell G W Q {i,j}) (hu : u ∈ cell G W Q {j}) (xu : G.Adj x u)
    (hy : y ∈ cell G W Q {i}) (xy : G.Adj x y) : Five G (link G W Q i j) :=
  ⟨x,inLink G hx (Subset.refl _),u,inLink G hu (by simp),
    i,reinsert G f.1 f.2.1 iq (by simp),j,reinsert G f.1 f.2.1 jq (by simp),
    y,inLink G hy (by simp),xu,otherAdj G hu iq ij,f.2.1 iq jq ij,
    (otherAdj G hy jq ij.symm).symm,xy.symm⟩

/-- Two repairs in the same direction exhibit x,u,i,v,y,x. -/
theorem parallelFive (f : Face G W q Q) (iq : i ∈ Q) (ij : i ≠ j)
    (hx : x ∈ cell G W Q {i,j}) (hu : u ∈ cell G W Q {j}) (xu : G.Adj x u)
    (hy : y ∈ cell G W Q {i,j}) (hv : v ∈ cell G W Q {j}) (yv : G.Adj y v)
    (xy : G.Adj x y) : Five G (link G W Q i j) :=
  ⟨x,inLink G hx (Subset.refl _),u,inLink G hu (by simp),
    i,reinsert G f.1 f.2.1 iq (by simp),v,inLink G hv (by simp),
    y,inLink G hy (Subset.refl _),xu,otherAdj G hu iq ij,(otherAdj G hv iq ij).symm,
    yv.symm,xy.symm⟩

theorem fixedIndependent (f : Face G W q Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ q)
    (clean : Clear G W Q) (iq : i ∈ Q) (hx : x ∈ cell G W Q {i})
    (o : Owner G W Q i y) : ¬ G.Adj x y := by
  rcases o with hy|⟨j,jq,ij,hy,u,hu,yu⟩
  · exact singleStable G f.1 f.2.1 (by rw [f.2.2]; exact cap)
      ((cellMem G).mp hx).1 ((cellMem G).mp hy).1 ((cellMem G).mp hx).2 ((cellMem G).mp hy).2
  exact fun e => clean i iq j jq ij (fixedFive G f iq jq ij hy hu yu hx e.symm)

omit [Fintype V] in
/-- A point with omitted set {i,k} retains both omissions after
a visible change in a third position. -/
theorem keepPair (ij : i ≠ j) (eq : k ≠ j) (hy : y ∈ cell G W Q {i,k})
    (e : G.Adj y u) : y ∈ cell G W (Replace Q j u) {i,k} := by
  obtain ⟨yw,m⟩ := (cellMem G).mp hy
  refine (cellMem G).mpr ⟨yw,?_⟩
  ext l
  rw [missMem,Replace,mem_insert,mem_erase,← m,missMem]
  constructor
  · rintro ⟨rfl|⟨_,r⟩,n⟩
    · exact (n e).elim
    exact ⟨r,n⟩
  rintro ⟨r,n⟩
  refine ⟨Or.inr ⟨?_,r⟩,n⟩
  rintro rfl
  have t := (missMem G).mpr ⟨r,n⟩
  rw [m,mem_insert,mem_singleton] at t
  exact t.elim ij.symm (Ne.symm eq)

def Avoids (W Q : Finset V) (i x : V) : Prop :=
  ∀ v ∈ cell G W Q {i}, ¬ G.Adj x v

omit [Fintype V] in
/-- The neighbours of adjacent vertices in a triangle-free graph
require twice the minimum degree in any set covering them. -/
theorem edgeSupport (tr : Thin G R) (deg : ∀ v ∈ R, m ≤ (nb G R v).card)
    (xr : x ∈ R) (yr : y ∈ R) (e : G.Adj x y) (cover : nb G R x ∪ nb G R y ⊆ T) :
    2*m ≤ T.card := by
  have dis : Disjoint (nb G R x) (nb G R y) := by
    apply disjoint_left.mpr
    intro z zx zy
    obtain ⟨zr,xz⟩ := (nbMem G).mp zx
    exact tr x xr y yr z zr e xz ((nbMem G).mp zy).2
  have c := card_le_card cover
  rw [card_union_of_disjoint dis] at c
  rw [two_mul]
  exact (Nat.add_le_add (deg _ xr) (deg _ yr)).trans c

/-- A shared neighbour u in direction j places the edge xy in
a new triangle-free link. Its two neighbourhoods miss both the
i-singletons (by hypothesis) and the j-singletons (by stability). -/
theorem sharedCost (bal : a + b = rk G W + 1) (bad : Trapped G W a b)
    (f : Face G W (b+1) Q) (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (iq : i ∈ Q) (jq : j ∈ Q) (kq : k ∈ Q)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ax : Avoids G W Q i x) (ay : Avoids G W Q i y)
    (hx : x ∈ cell G W Q {i,j}) (hy : y ∈ cell G W Q {i,k}) (e : G.Adj x y)
    (hu : u ∈ cell G W Q {j}) (xu : G.Adj x u) (yu : G.Adj y u) :
    2*(a-1) ≤ (cell G W Q {k}).card + (deep G W Q {i,j,k}).card := by
  let D := Replace Q j u
  let R := link G W D i k
  have fd := swapFace G f jq hu
  have idm : i ∈ D := inReplace iq ij
  have kdm : k ∈ D := inReplace kq jk.symm
  have rich := linkRich G bal bad fd idm kdm ik
  have xr : x ∈ R := inLink G (resolvePair G ij hx xu) (by simp)
  have yr : y ∈ R := inLink G (keepPair G ij jk.symm hy yu) (Subset.refl _)
  apply le_trans _ (card_union_le _ _)
  apply edgeSupport G (linkThin G fd cap idm kdm ik) (fun _ h => (rich _ h).1) xr yr e
  intro z hz
  have both : z ∈ R ∧ z ∉ cell G W Q {i} := by
    rcases mem_union.mp hz with zx|zy
    · obtain ⟨zr,xz⟩ := (nbMem G).mp zx
      exact ⟨zr,fun zi => ax z zi xz⟩
    obtain ⟨zr,yz⟩ := (nbMem G).mp zy
    exact ⟨zr,fun zi => ay z zi yz⟩
  obtain ⟨zm,see⟩ := (commonMem G).mp both.1
  have zw := (mem_sdiff.mp zm).1
  have ms : missing G Q z ⊆ {i,j,k} := by
    intro w hw
    obtain ⟨wq,n⟩ := (missMem G).mp hw
    by_contra out
    simp only [mem_insert,mem_singleton,not_or] at out
    exact n (see w (mem_sdiff.mpr ⟨inReplace wq out.2.1,by simp [out.1,out.2.2]⟩))
  by_cases two : 2 ≤ (missing G Q z).card
  · exact mem_union_right _ ((deepMem G).mpr ⟨zw,two,ms⟩)
  have pos := omissionPos G f.1 f.2.1 (by rw [f.2.2]; exact cap) zw
  obtain ⟨l,mz⟩ := card_eq_one.mp (show (missing G Q z).card = 1 by omega)
  have t := ms (show l ∈ missing G Q z by rw [mz]; simp)
  simp only [mem_insert,mem_singleton] at t
  rcases t with rfl|rfl|rfl
  · exact (both.2 ((cellMem G).mpr ⟨zw,mz⟩)).elim
  · have n := singleStable G f.1 f.2.1 (by rw [f.2.2]; exact cap)
      zw ((cellMem G).mp hu).1 mz ((cellMem G).mp hu).2
    have ui := (otherAdj G hu iq ij).ne
    have uk := (otherAdj G hu kq jk.symm).ne
    exact (n (see u (mem_sdiff.mpr ⟨mem_insert_self _ _,by simp [ui,uk]⟩))).elim
  exact mem_union_left _ ((cellMem G).mpr ⟨zw,mz⟩)

/-- A conflict between different repairs creates a b-clique whose
extensions, plus its two new points, all cost depth in one triple. -/
theorem mixedCost (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (bad : Trapped G W a b) (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (iq : i ∈ Q) (jq : j ∈ Q) (kq : k ∈ Q)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ax : Avoids G W Q i x)
    (nj : ∀ v ∈ cell G W Q {j}, G.Adj x v → ¬ G.Adj y v)
    (nk : ∀ v ∈ cell G W Q {k}, G.Adj y v → ¬ G.Adj x v)
    (hx : x ∈ cell G W Q {i,j}) (hy : y ∈ cell G W Q {i,k}) (e : G.Adj x y) :
    a-1+2 ≤ (deep G W Q {i,j,k}).card := by
  let F : Finset V := {i,j,k}
  let K := Q \ F
  have sub : F ⊆ Q := insert_subset iq (insert_subset jq (singleton_subset_iff.mpr kq))
  have sf : F.card = 3 := by simp [F,ij,ik,jk]
  have sk : K.card + 2 = b := by
    have s := card_sdiff_add_card_eq_card sub
    rw [sf,f.2.2] at s
    change K.card + 3 = b + 1 at s
    omega
  have kw : K ⊆ Q := sdiff_subset
  have ck : G.IsClique (K : Set V) := fun _ r _ s d => f.2.1 (kw r) (kw s) d
  have sees : ∀ z ∈ deep G W Q F, z ∈ common G W K := by
    intro z hz
    obtain ⟨zw,_,m⟩ := (deepMem G).mp hz
    have t : ∀ l ∈ K, G.Adj z l := by
      intro l hl
      by_contra no
      exact (mem_sdiff.mp hl).2 (m ((missMem G).mpr ⟨kw hl,no⟩))
    exact (commonMem G).mpr ⟨mem_sdiff.mpr ⟨zw,fun n => (t z n).ne rfl⟩,t⟩
  obtain ⟨xw,mx⟩ := (cellMem G).mp hx
  obtain ⟨yw,my⟩ := (cellMem G).mp hy
  have dx : x ∈ deep G W Q F := (deepMem G).mpr ⟨xw,by rw [mx,card_pair ij],
    by rw [mx]; exact insert_subset (by simp [F]) (singleton_subset_iff.mpr (by simp [F]))⟩
  have dy : y ∈ deep G W Q F := (deepMem G).mpr ⟨yw,by rw [my,card_pair ik],
    by rw [my]; exact insert_subset (by simp [F]) (singleton_subset_iff.mpr (by simp [F]))⟩
  have xc := sees _ dx
  obtain ⟨ym,ys⟩ := (commonMem G).mp (sees _ dy)
  have xn := (mem_sdiff.mp ((commonMem G).mp xc).1).2
  have yn : y ∉ insert x K := fun n => (mem_insert.mp n).elim e.ne.symm (mem_sdiff.mp ym).2
  have yc : y ∈ common G W (insert x K) := by
    refine (commonMem G).mpr ⟨mem_sdiff.mpr ⟨yw,yn⟩,fun l hl => ?_⟩
    rcases mem_insert.mp hl with rfl|hl
    · exact e.symm
    exact ys l hl
  let A := insert y (insert x K)
  have fa : Face G W b A := ⟨insert_subset yw (insert_subset xw (kw.trans f.1)),
    cliqueAdd G (cliqueAdd G ck xc) yc,by rw [card_insert_of_notMem yn,card_insert_of_notMem xn]; exact sk⟩
  have deg := faceDegree G bal hb fa.1 fa.2.1 fa.2.2 (bad _ fa)
  have ext : common G W A ⊆ deep G W Q F := by
    intro v hv
    obtain ⟨vm,vs⟩ := (commonMem G).mp hv
    have vw := (mem_sdiff.mp vm).1
    have xv := (vs x (by simp [A])).symm
    have yv := (vs y (by simp [A])).symm
    have ms : missing G Q v ⊆ F := by
      intro z hz
      obtain ⟨zq,no⟩ := (missMem G).mp hz
      by_contra n
      exact no (vs z (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨zq,n⟩))))
    refine (deepMem G).mpr ⟨vw,?_,ms⟩
    by_contra! lt
    have pos := omissionPos G f.1 f.2.1 (by rw [f.2.2]; exact cap) vw
    obtain ⟨l,m⟩ := card_eq_one.mp (show (missing G Q v).card = 1 by omega)
    have lF := ms (show l ∈ missing G Q v by rw [m]; simp)
    have vl := (cellMem G).mpr ⟨vw,m⟩
    simp only [F,mem_insert,mem_singleton] at lF
    rcases lF with rfl|rfl|rfl
    · exact ax v vl xv
    · exact nj v vl xv yv
    exact nk v vl yv xv
  have dis : Disjoint (common G W A) {x,y} := by
    apply disjoint_left.mpr
    intro v hv t
    have n := (mem_sdiff.mp ((commonMem G).mp hv).1).2
    rw [mem_insert,mem_singleton] at t
    rcases t with rfl|rfl <;> exact n (by simp [A])
  have c := card_le_card (union_subset ext (insert_subset dx (singleton_subset_iff.mpr dy)))
  rw [card_union_of_disjoint dis,card_pair e.ne] at c
  exact (Nat.add_le_add_right deg 2).trans c

omit [Fintype V] [DecidableEq V] in
/-- Every vertex sees at most two positions on the pentagon. -/
theorem fiveCost (tr : Thin G R) (deg : ∀ v ∈ R, m ≤ (nb G R v).card)
    (walk : Five G R) : 5*m ≤ 2*R.card := by
  classical
  obtain ⟨x,xr,u,ur,i,ir,v,vr,y,yr,xu,ui,iv,vy,yx⟩ := walk
  let hit := fun a z => if G.Adj a z then (1 : ℕ) else 0
  have count : ∀ a, ∑ z ∈ R, hit a z = (nb G R a).card := by
    intro a
    simp only [hit,nb,sum_boole,Nat.cast_id]
  have total : ∑ z ∈ R, (hit x z + hit u z + hit i z + hit v z + hit y z)
      ≤ ∑ _ ∈ R, (2 : ℕ) := by
    apply sum_le_sum
    intro z zr
    have gap : ∀ a ∈ R, ∀ b ∈ R, G.Adj a b → hit a z + hit b z ≤ 1 := by
      intro a ar b br ab
      by_cases az : G.Adj a z
      · simp [hit,az,tr a ar b br z zr ab az]
      by_cases bz : G.Adj b z <;> simp [hit,az,bz]
    have := gap _ xr _ ur xu
    have := gap _ ur _ ir ui
    have := gap _ ir _ vr iv
    have := gap _ vr _ yr vy
    have := gap _ yr _ xr yx
    omega
  simp only [sum_add_distrib,count,sum_const,smul_eq_mul] at total
  have := deg _ xr
  have := deg _ ur
  have := deg _ ir
  have := deg _ vr
  have := deg _ yr
  omega

theorem linkFiveCost (bal : a + b = rk G W + 1) (bad : Trapped G W a b)
    (f : Face G W (b+1) Q) (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j) (walk : Five G (link G W Q i j)) :
    5*(a-1) ≤ 2*(link G W Q i j).card :=
  fiveCost G (linkThin G f cap iq jq ij) (fun _ h => (linkRich G bal bad f iq jq ij _ h).1) walk

/-- All neighbours in this link of a point avoiding the i-cell either
lie in the opposite singleton cell or lie in the pair cell. -/
theorem sideCover (f : Face G W q Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ q)
    (ik : i ≠ k) (ax : Avoids G W Q i x) :
    nb G (link G W Q i k) x ⊆ nb G (cell G W Q {k}) x ∪ cell G W Q {i,k} := by
  intro z hz
  obtain ⟨zr,xz⟩ := (nbMem G).mp hz
  rw [linkEq G f cap ik,mem_union,mem_union] at zr
  rcases zr with (zi|zk)|zik
  · exact (ax z zi xz).elim
  · exact mem_union_left _ ((nbMem G).mpr ⟨zk,xz⟩)
  exact mem_union_right _ zik

/-- Equality is allowed. A point y with two omissions cannot count
itself as a neighbour in the pair cell. -/
def Budget (W Q : Finset V) (m : ℕ) : Prop :=
  ∀ i ∈ Q, ∀ j ∈ Q, ∀ k ∈ Q, i ≠ j → i ≠ k → j ≠ k →
    (cell G W Q {i,k}).card + (cell G W Q {j,k}).card + (cell G W Q {k}).card ≤ 2*m

theorem jointRepair (bal : a + b = rk G W + 1) (bad : Trapped G W a b)
    (f : Face G W (b+1) Q) (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (iq : i ∈ Q) (jq : j ∈ Q) (kq : k ∈ Q)
    (ik : i ≠ k) (jk : j ≠ k) (hy : y ∈ cell G W Q {i,k})
    (ay : Avoids G W Q i y) (hu : u ∈ cell G W Q {j})
    (small : (cell G W Q {i,k}).card + (cell G W Q {j,k}).card +
      (cell G W Q {k}).card ≤ 2*(a-1)) :
    ∃ v ∈ cell G W Q {k}, G.Adj y v ∧ G.Adj u v := by
  have au : Avoids G W Q j u := fun _ hz =>
    singleStable G f.1 f.2.1 (by rw [f.2.2]; exact cap)
      ((cellMem G).mp hu).1 ((cellMem G).mp hz).1 ((cellMem G).mp hu).2 ((cellMem G).mp hz).2
  have dy := (linkRich G bal bad f iq kq ik _ (inLink G hy (Subset.refl _))).1
  have du := (linkRich G bal bad f jq kq jk _ (inLink G hu (by simp))).1
  have cy := sideCover G f cap ik ay
  have cu := sideCover G f cap jk au
  have pay := card_le_card (insert_subset (mem_union_right _ hy) cy)
  have no : y ∉ nb G (link G W Q i k) y := fun h => ((nbMem G).mp h).2.ne rfl
  rw [card_insert_of_notMem no] at pay
  have := pay.trans (card_union_le _ _)
  have := (card_le_card cu).trans (card_union_le _ _)
  have := degreeMissing G (cell G W Q {k}) y
  have := degreeMissing G (cell G W Q {k}) u
  exact meetCell G (by omega)

/-- Transport the colour through a change seen by the vertex.
The three numerical costs refer only to the original clique. -/
theorem transport (bal : a + b = rk G W + 1) (bad : Trapped G W a b)
    (f : Face G W (b+1) Q) (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (clean : Clear G W Q) (budget : Budget G W Q (a-1))
    (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j) (hu : u ∈ cell G W Q {j})
    (o : Owner G W Q i y) (e : G.Adj y u) : Owner G W (Replace Q j u) i y := by
  rcases (show Owner G W Q i y from o) with hy|⟨k,kq,ik,hy,_,_,_⟩
  · exact Or.inl (transfer G ij hy e)
  by_cases eq : k = j
  · subst k
    exact Or.inl (resolvePair G ij hy e)
  have ay : Avoids G W Q i y :=
    fun _ hz yz => fixedIndependent G f cap clean iq hz o yz.symm
  obtain ⟨z,hz,yz,uz⟩ := jointRepair G bal bad f cap iq jq kq ik (Ne.symm eq) hy ay hu
    (budget i iq j jq k kq ij ik (Ne.symm eq))
  exact Or.inr ⟨k,inReplace kq eq,ik,keepPair G ij eq hy e,z,transfer G eq hz uz.symm,yz⟩

/-- For a mixed conflict the shared neighbour forces a pentagon
in one particular link of the changed clique. -/
theorem changedFive (bal : a + b = rk G W + 1) (bad : Trapped G W a b)
    (f : Face G W (b+1) Q) (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (iq : i ∈ Q) (jq : j ∈ Q) (kq : k ∈ Q)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ay : Avoids G W Q i y)
    (hx : x ∈ cell G W Q {i,j}) (hy : y ∈ cell G W Q {i,k}) (e : G.Adj x y)
    (hu : u ∈ cell G W Q {j}) (xu : G.Adj x u) (yu : G.Adj y u)
    (small : (cell G W Q {i,k}).card + (cell G W Q {j,k}).card +
      (cell G W Q {k}).card ≤ 2*(a-1)) :
    Five G (link G W (Replace Q j u) i k) := by
  obtain ⟨z,hz,yz,uz⟩ := jointRepair G bal bad f cap iq jq kq ik jk hy ay hu small
  exact fixedFive G (swapFace G f jq hu) (inReplace iq ij) (inReplace kq jk.symm) ik
    (keepPair G ij jk.symm hy yu) (transfer G jk.symm hz uz.symm) yz
    (resolvePair G ij hx xu) e.symm

/-- The two alternatives can be chosen independently for each ordered triple. -/
def LocalTest (W Q : Finset V) (m : ℕ) : Prop :=
  ∀ i ∈ Q, ∀ j ∈ Q, ∀ k ∈ Q, i ≠ j → i ≠ k → j ≠ k →
    (cell G W Q {k}).card + (deep G W Q {i,j,k}).card < 2*m ∨
    ((cell G W Q {i,k}).card + (cell G W Q {j,k}).card + (cell G W Q {k}).card ≤ 2*m ∧
      ∀ u ∈ cell G W Q {j}, ¬ Five G (link G W (Replace Q j u) i k))

theorem testOfBudget (budget : Budget G W Q m) (after : ClearAfter G W Q) :
    LocalTest G W Q m := by
  intro i iq j jq k kq ij ik jk
  exact Or.inr ⟨budget i iq j jq k kq ij ik jk, fun u hu =>
    after j jq u hu i (inReplace iq ij) k (inReplace kq jk.symm) ik⟩

theorem excludeShared (bal : a + b = rk G W + 1) (bad : Trapped G W a b)
    (f : Face G W (b+1) Q) (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (test : LocalTest G W Q (a-1))
    (iq : i ∈ Q) (jq : j ∈ Q) (kq : k ∈ Q)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ax : Avoids G W Q i x) (ay : Avoids G W Q i y)
    (hx : x ∈ cell G W Q {i,j}) (hy : y ∈ cell G W Q {i,k}) (e : G.Adj x y)
    (u : V) (hu : u ∈ cell G W Q {j}) (xu : G.Adj x u) : ¬ G.Adj y u := by
  intro yu
  rcases test i iq j jq k kq ij ik jk with lt|⟨small,clean⟩
  · exact (not_lt_of_ge (sharedCost G bal bad f cap iq jq kq ij ik jk ax ay hx hy e hu xu yu)) lt
  exact clean u hu (changedFive G bal bad f cap iq jq kq ij ik jk ay hx hy e hu xu yu small)

def SmallTriples (W Q : Finset V) (m : ℕ) : Prop :=
  ∀ S ⊆ Q, S.card = 3 → (deep G W Q S).card < m+2

def SmallPairs (W Q : Finset V) (m : ℕ) : Prop :=
  ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → (cell G W Q {i,j}).card < m

theorem mixedIndependent (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (bad : Trapped G W a b) (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (test : LocalTest G W Q (a-1)) (small : SmallTriples G W Q (a-1))
    (iq : i ∈ Q) (jq : j ∈ Q) (kq : k ∈ Q)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ax : Avoids G W Q i x) (ay : Avoids G W Q i y)
    (hx : x ∈ cell G W Q {i,j}) (hy : y ∈ cell G W Q {i,k}) : ¬ G.Adj x y := by
  intro e
  have nj := excludeShared G bal bad f cap test iq jq kq ij ik jk ax ay hx hy e
  have nk := excludeShared G bal bad f cap test iq kq jq ik ij jk.symm ay ax hy hx e.symm
  have cost := mixedCost G bal hb bad f cap iq jq kq ij ik jk ax nj nk hx hy e
  exact (not_lt_of_ge cost) (small _ (insert_subset iq (insert_subset jq
    (singleton_subset_iff.mpr kq))) (by simp [ij,ik,jk]))

theorem parallelCost (bal : a + b = rk G W + 1) (bad : Trapped G W a b)
    (f : Face G W (b+1) Q) (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j)
    (ax : Avoids G W Q i x) (ay : Avoids G W Q i y)
    (hx : x ∈ cell G W Q {i,j}) (hy : y ∈ cell G W Q {i,j}) (e : G.Adj x y) :
    2*(a-1) ≤ (cell G W Q {j}).card + (cell G W Q {i,j}).card := by
  have cover : ∀ z, Avoids G W Q i z →
      nb G (link G W Q i j) z ⊆ cell G W Q {j} ∪ cell G W Q {i,j} :=
    fun _ h => (sideCover G f cap ij h).trans
      (union_subset_union (fun _ r => ((nbMem G).mp r).1) (Subset.refl _))
  exact (edgeSupport G (linkThin G f cap iq jq ij) (fun _ h => (linkRich G bal bad f iq jq ij _ h).1)
    (inLink G hx (Subset.refl _)) (inLink G hy (Subset.refl _)) e
    (union_subset (cover x ax) (cover y ay))).trans (card_union_le _ _)

theorem ownerIndependent (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (bad : Trapped G W a b) (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (clean : Clear G W Q) (test : LocalTest G W Q (a-1)) (small : SmallTriples G W Q (a-1))
    (iq : i ∈ Q) (ox : Owner G W Q i x) (oy : Owner G W Q i y) : ¬ G.Adj x y := by
  intro e
  rcases (show Owner G W Q i x from ox) with hx|⟨j,jq,ij,hx,u,hu,xu⟩
  · exact fixedIndependent G f cap clean iq hx oy e
  rcases (show Owner G W Q i y from oy) with hy|⟨k,kq,ik,hy,v,hv,yv⟩
  · exact fixedIndependent G f cap clean iq hy ox e.symm
  by_cases jk : j = k
  · subst k
    exact clean i iq j jq ij (parallelFive G f iq ij hx hu xu hy hv yv e)
  exact mixedIndependent G bal hb bad f cap test small iq jq kq ij ik jk
    (fun _ h p => fixedIndependent G f cap clean iq h ox p.symm)
    (fun _ h p => fixedIndependent G f cap clean iq h oy p.symm) hx hy e

/-- Only pairs at the designated clique are tested. -/
theorem localCover (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (bad : Trapped G W a b) (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (h : SmallPairs G W Q (a-1)) :
    uncovered G W Q ⊆ exceptions G W Q 3 := by
  intro x hx
  obtain ⟨xw,no⟩ := (uncoveredMem G).mp hx
  refine (exceptionMem G).mpr ⟨xw,?_⟩
  have pos := omissionPos G f.1 f.2.1 (by rw [f.2.2]; exact cap) xw
  have sub := missingSub G Q x
  by_contra! lt
  apply no
  rcases (show (missing G Q x).card = 1 ∨ (missing G Q x).card = 2 by omega) with m|m
  · obtain ⟨i,hi⟩ := card_eq_one.mp m
    rw [hi] at sub
    exact ⟨i,sub (by simp),Or.inl ((cellMem G).mpr ⟨xw,hi⟩)⟩
  obtain ⟨i,j,ij,r⟩ := card_eq_two.mp m
  rw [r] at sub
  have iq : i ∈ Q := sub (by simp)
  have jq : j ∈ Q := sub (by simp)
  have t := pairOwner G bal hb bad f iq jq ij (h i iq j jq ij)
    ((cellMem G).mpr ⟨xw,r⟩) cap
  exact t.elim (fun z => ⟨i,iq,z⟩) (fun z => ⟨j,jq,z⟩)

/-- With no winning b-clique the first two layers use at most b+1 colours. -/
theorem twoLayerRank (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (bad : Trapped G W a b) (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (clean : Clear G W Q) (test : LocalTest G W Q (a-1)) (small : SmallTriples G W Q (a-1))
    (pairs : SmallPairs G W Q (a-1)) :
    rk G (W \ exceptions G W Q 3) ≤ b+1 := by
  have r := colorByOwner G f (fun _ hi _ _ =>
    ownerIndependent G bal hb bad f cap clean test small hi)
  have s := localCover G bal hb bad f cap pairs
  exact (rmono G (sdiff_subset_sdiff (Subset.refl _) s)).trans r

theorem residualRank (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (bad : Trapped G W a b) (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (clean : Clear G W Q) (test : LocalTest G W Q (a-1)) (small : SmallTriples G W Q (a-1))
    (pairs : SmallPairs G W Q (a-1)) :
    a-2 ≤ rk G (exceptions G W Q 3) := by
  have t := twoLayerRank G bal hb bad f cap clean test small pairs
  have s : exceptions G W Q 3 ⊆ W := fun _ hx => ((exceptionMem G).mp hx).1
  have e := runion G (W \ exceptions G W Q 3) (exceptions G W Q 3)
  rw [sdiff_union_of_subset s] at e
  omega

/-- Local criterion. Either count only at Q using sharedCost,
or test the corresponding changed links using changedFive. -/
theorem winLocal (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (clean : Clear G W Q) (test : LocalTest G W Q (a-1)) (small : SmallTriples G W Q (a-1))
    (pairs : SmallPairs G W Q (a-1)) (low : rk G (exceptions G W Q 3) < a-2) :
    ∃ B, Face G W b B ∧ a ≤ rk G (W \ B) := by
  by_contra! bad
  exact (not_lt_of_ge (residualRank G bal hb bad f cap clean test small pairs)) low

theorem splitLocal (bal : a + b = rk G W + 1) (hb : 2 ≤ b)
    (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (clean : Clear G W Q) (test : LocalTest G W Q (a-1)) (small : SmallTriples G W Q (a-1))
    (pairs : SmallPairs G W Q (a-1)) (low : rk G (exceptions G W Q 3) < a-2) :
    Split G W a b := by
  obtain ⟨D,⟨dw,cd,sd⟩,win⟩ := winLocal G bal (by omega) f cap clean test small pairs low
  refine ⟨W \ D,sdiff_subset,win,?_⟩
  rw [Finset.sdiff_sdiff_eq_self dw,clRank G cd,sd]

end E628.Pentagon

/- Erdős 628, P11. Rafael Jerônimo (@rafajero) with Codex.
   A bound on the order by colouring large pair cells separately.
   Auxiliary results using the R2 interface (@aptimass) and P2–P10. -/
namespace E628.Surplus
open Finset E628.Block E628.Partners E628.Escape E628.Incidence E628.Links E628.Pentagon
open OMA.R_Erdos628_erdos_628_R2 OMA.R_Erdos628_erdos_628_R2_H2_R1
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W Q R T S : Finset V} {a b q m s d r : ℕ} {x y i j k u v : V}

/-- Excess over a floor r in the cells with exactly d omissions. -/
noncomputable def extra (W Q : Finset V) (d r : ℕ) :=
  ∑ T ∈ powersetCard d Q, ((cell G W Q T).card - r)

omit [Fintype V] in
theorem cellTotal (floor : ∀ T ∈ powersetCard d Q, r ≤ (cell G W Q T).card) :
    Q.card.choose d * r + extra G W Q d r =
      ∑ T ∈ powersetCard d Q, (cell G W Q T).card := by
  unfold extra
  rw [← card_powersetCard,← smul_eq_mul,← sum_const,← sum_add_distrib]
  exact sum_congr rfl fun T ht => Nat.add_sub_of_le (floor T ht)

omit [Fintype V] in
theorem twoLayers (one : ∀ T ∈ powersetCard 1 Q, m ≤ (cell G W Q T).card)
    (two : ∀ T ∈ powersetCard 2 Q, 2 ≤ (cell G W Q T).card)
    (pos : ∀ z ∈ W, 1 ≤ (missing G Q z).card) :
    Q.card*m + Q.card.choose 2 * 2 + extra G W Q 1 m + extra G W Q 2 2 +
      (exceptions G W Q 3).card = W.card := by
  have c := cellTotal G one
  rw [Nat.choose_one_right] at c
  have t := congrArg₂ (· + ·) c (cellTotal G two)
  have dis : Disjoint (powersetCard 1 Q) (powersetCard 2 Q) := by
    refine disjoint_left.mpr fun T ht hu => ?_
    have h1 := (mem_powersetCard.mp ht).2
    have h2 := (mem_powersetCard.mp hu).2
    omega
  rw [← sum_union dis] at t
  unfold cell at t
  rw [sum_card_fiberwise_eq_card_filter] at t
  have eq : W.filter (fun z => missing G Q z ∈ powersetCard 1 Q ∪ powersetCard 2 Q) =
      W \ exceptions G W Q 3 := by
    ext z
    simp only [mem_filter,mem_union,mem_powersetCard,mem_sdiff,exceptionMem,missingSub,true_and]
    by_cases zw : z ∈ W
    · have := pos z zw
      simp only [zw,true_and]
      omega
    simp [zw]
  rw [eq] at t
  have sub : exceptions G W Q 3 ⊆ W := fun _ h => ((exceptionMem G).mp h).1
  have := card_sdiff_add_card_eq_card sub
  omega

/-- Exact global accounting. All three excesses are charged together. -/
theorem accounting (bal : a + b = rk G W + 1) (ha : 4 ≤ a) (hb : 1 ≤ b)
    (bad : Trapped G W a b) (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1) :
    (b+1)*rk G W + extra G W Q 1 (a-1) + extra G W Q 2 2 +
      (exceptions G W Q 3).card = W.card := by
  rw [← costEq G bal ha,cost,charge,if_pos ha,← f.2.2]
  apply twoLayers
  · intro T ht
    obtain ⟨tq,c⟩ := mem_powersetCard.mp ht
    obtain ⟨i,rfl⟩ := card_eq_one.mp c
    exact singleLower G bal hb cap bad f (tq (mem_singleton_self _))
  · intro T ht
    obtain ⟨tq,c⟩ := mem_powersetCard.mp ht
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp c
    exact pairLower G bal ha cap bad f (tq (by simp)) (tq (by simp)) ne
  exact fun _ zw => omissionPos G f.1 f.2.1 (by rw [f.2.2]; exact cap) zw

omit [Fintype V] in
/-- Restrict the accounting to any selected family of cells. -/
theorem selected (r : ℕ) {L : Finset (Finset V)} (sub : L ⊆ powersetCard d Q) :
    ∑ T ∈ L, (cell G W Q T).card ≤ L.card*r + extra G W Q d r := by
  have bound : ∑ T ∈ L, ((cell G W Q T).card - r) ≤ extra G W Q d r :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  refine le_trans ?_ (Nat.add_le_add_left bound _)
  rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
  exact sum_le_sum fun _ _ => by omega

omit [Fintype V] in
theorem oneBound (m : ℕ) (iq : i ∈ Q) :
    (cell G W Q {i}).card ≤ m + extra G W Q 1 m := by
  have sub : ({{i}} : Finset (Finset V)) ⊆ powersetCard 1 Q := by simp [iq]
  simpa using selected G (W := W) m sub

omit [Fintype V] in
theorem twoBound (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j) :
    (cell G W Q {i,j}).card ≤ 2 + extra G W Q 2 2 := by
  have sub : ({{i,j}} : Finset (Finset V)) ⊆ powersetCard 2 Q :=
    singleton_subset_iff.mpr (mem_powersetCard.mpr
      ⟨insert_subset iq (singleton_subset_iff.mpr jq),card_pair ij⟩)
  simpa using selected G (W := W) 2 sub

omit [Fintype V] in
theorem singlesBound (m : ℕ) (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j) :
    (cell G W Q {i}).card + (cell G W Q {j}).card ≤ 2*m + extra G W Q 1 m := by
  have sub : ({{i},{j}} : Finset (Finset V)) ⊆ powersetCard 1 Q := by
    exact insert_subset (by simp [iq]) (by simp [jq])
  have ne : ({i} : Finset V) ≠ {j} := by simp [ij]
  simpa only [card_pair ne,sum_insert (notMem_singleton.mpr ne),sum_singleton] using
    selected G (W := W) m sub

omit [Fintype V] in
theorem deepBound (sub : S ⊆ Q) (sz : S.card = 3) :
    (deep G W Q S).card ≤ 6 + extra G W Q 2 2 + (exceptions G W Q 3).card := by
  let L := powersetCard 2 S
  have ls : L ⊆ powersetCard 2 Q := by
    intro T ht
    obtain ⟨ts,tc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨ts.trans sub,tc⟩
  have c := selected G (W := W) 2 ls
  have cl : L.card * 2 = 6 := by rw [show L = powersetCard 2 S from rfl,card_powersetCard,sz]; decide
  rw [cl] at c
  have cover : deep G W Q S ⊆ L.biUnion (cell G W Q) ∪ exceptions G W Q 3 := by
    intro z hz
    obtain ⟨zw,t,ms⟩ := (deepMem G).mp hz
    by_cases three : 3 ≤ (missing G Q z).card
    · exact mem_union_right _ ((exceptionMem G).mpr ⟨zw,three⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨missing G Q z,mem_powersetCard.mpr ⟨ms,by omega⟩,
      (cellMem G).mpr ⟨zw,rfl⟩⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_biUnion_le.trans c) _))

noncomputable def spent (W Q : Finset V) (m : ℕ) :=
  extra G W Q 1 m + extra G W Q 2 2 + (exceptions G W Q 3).card

omit [Fintype V] in
theorem linkBound (m : ℕ) (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j) :
    (cell G W Q {i}).card + (cell G W Q {j}).card + (cell G W Q {i,j}).card ≤
      2*m + 2 + spent G W Q m := by
  have := singlesBound G (W := W) m iq jq ij
  have := twoBound G (W := W) iq jq ij
  unfold spent
  omega

omit [Fintype V] in
theorem trioBound (m : ℕ) (kq : k ∈ Q) (sq : S ⊆ Q) (sz : S.card = 3) :
    (cell G W Q {k}).card + (deep G W Q S).card ≤ m + 6 + spent G W Q m := by
  have := oneBound G (W := W) m kq
  have := deepBound G (W := W) sq sz
  unfold spent
  omega

omit [Fintype V] in
/-- For a two-edge path y,x,u the only possible double charges
among the three neighbourhoods come from common neighbours of y,u. -/
theorem forkCost (tr : Thin G R) (deg : ∀ v ∈ R, m ≤ (nb G R v).card)
    (xr : x ∈ R) (yr : y ∈ R) (ur : u ∈ R) (xy : G.Adj x y) (xu : G.Adj x u)
    (cover : nb G R y ∩ nb G R u ⊆ T) : 3*m ≤ R.card + T.card := by
  have dis : Disjoint (nb G R x) (nb G R y ∪ nb G R u) := by
    apply disjoint_left.mpr
    intro z zx h
    obtain ⟨zr,xz⟩ := (nbMem G).mp zx
    rcases mem_union.mp h with zy|zu
    · exact tr x xr y yr z zr xy xz ((nbMem G).mp zy).2
    exact tr x xr u ur z zr xu xz ((nbMem G).mp zu).2
  have sub : ∀ v, nb G R v ⊆ R := fun _ _ h => ((nbMem G).mp h).1
  have size := card_le_card (union_subset (sub x) (union_subset (sub y) (sub u)))
  rw [card_union_of_disjoint dis] at size
  have := card_union_add_card_inter (nb G R y) (nb G R u)
  have := card_le_card cover
  have := deg _ xr
  have := deg _ yr
  have := deg _ ur
  omega

/-- The cost of having neighbours on both singleton sides. -/
theorem bothCost (bal : a + b = rk G W + 1) (bad : Trapped G W a b)
    (f : Face G W (b+1) Q) (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j) (hx : x ∈ cell G W Q {i,j})
    (hy : y ∈ cell G W Q {i}) (hu : u ∈ cell G W Q {j}) (xy : G.Adj x y) (xu : G.Adj x u) :
    3*(a-1) ≤ (cell G W Q {i}).card + (cell G W Q {j}).card + 2*(cell G W Q {i,j}).card := by
  let R := link G W Q i j
  have eq : R = cell G W Q {i} ∪ cell G W Q {j} ∪ cell G W Q {i,j} := linkEq G f cap ij
  have cover : nb G R y ∩ nb G R u ⊆ cell G W Q {i,j} := by
    intro z hz
    obtain ⟨yz,uz⟩ := mem_inter.mp hz
    obtain ⟨zr,yz'⟩ := (nbMem G).mp yz
    rw [eq,mem_union,mem_union] at zr
    rcases zr with (zi|zj)|zij
    · exact (singleStable G f.1 f.2.1 (by rw [f.2.2]; exact cap)
        ((cellMem G).mp hy).1 ((cellMem G).mp zi).1
        ((cellMem G).mp hy).2 ((cellMem G).mp zi).2 yz').elim
    · exact (singleStable G f.1 f.2.1 (by rw [f.2.2]; exact cap)
        ((cellMem G).mp hu).1 ((cellMem G).mp zj).1
        ((cellMem G).mp hu).2 ((cellMem G).mp zj).2 ((nbMem G).mp uz).2).elim
    exact zij
  have c := forkCost G (linkThin G f cap iq jq ij) (fun _ h => (linkRich G bal bad f iq jq ij _ h).1)
    (inLink G hx (Subset.refl _)) (inLink G hy (by simp)) (inLink G hu (by simp)) xy xu cover
  have upper : R.card ≤ (cell G W Q {i}).card + (cell G W Q {j}).card +
      (cell G W Q {i,j}).card := by
    rw [eq]
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  change 3*(a-1) ≤ R.card + _ at c
  omega

/-- Assign i only to points avoiding the entire i-singleton cell.
No repair is required and a cell may be arbitrarily large. -/
def Paint (W Q : Finset V) (i x : V) :=
  x ∈ cell G W Q {i} ∨ ∃ j ∈ Q, i ≠ j ∧ x ∈ cell G W Q {i,j} ∧ Avoids G W Q i x

theorem lightPaint (bal : a + b = rk G W + 1) (bad : Trapped G W a b)
    (f : Face G W (b+1) Q) (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (small : spent G W Q (a-1) + 6 < a-1)
    (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j) (hx : x ∈ cell G W Q {i,j})
    (light : (cell G W Q {i,j}).card ≤ 4) :
    Paint G W Q i x ∨ Paint G W Q j x := by
  by_cases ai : Avoids G W Q i x
  · exact Or.inl (Or.inr ⟨j,jq,ij,hx,ai⟩)
  by_cases aj : Avoids G W Q j x
  · exact Or.inr (Or.inr ⟨i,iq,ij.symm,by rwa [pair_comm],aj⟩)
  unfold Avoids at ai aj
  push Not at ai aj
  obtain ⟨y,hy,xy⟩ := ai
  obtain ⟨u,hu,xu⟩ := aj
  have := bothCost G bal bad f cap iq jq ij hx hy hu xy xu
  have := linkBound G (W := W) (a-1) iq jq ij
  omega

theorem paintIndependent (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (bad : Trapped G W a b) (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (small : spent G W Q (a-1) + 6 < a-1)
    (iq : i ∈ Q) (ox : Paint G W Q i x) (oy : Paint G W Q i y) : ¬ G.Adj x y := by
  intro e
  rcases ox with hx|⟨j,jq,ij,hx,ax⟩
  · rcases oy with hy|⟨_,_,_,_,ay⟩
    · exact singleStable G f.1 f.2.1 (by rw [f.2.2]; exact cap)
        ((cellMem G).mp hx).1 ((cellMem G).mp hy).1 ((cellMem G).mp hx).2 ((cellMem G).mp hy).2 e
    exact ay x hx e.symm
  rcases oy with hy|⟨k,kq,ik,hy,ay⟩
  · exact ax y hy e
  by_cases jk : j = k
  · subst k
    have := parallelCost G bal bad f cap iq jq ij ax ay hx hy e
    have := oneBound G (W := W) (a-1) jq
    have := twoBound G (W := W) iq jq ij
    unfold spent at small
    omega
  have test : LocalTest G W Q (a-1) := by
    intro p pq t tq l lq pt pl tl
    left
    have := trioBound G (W := W) (a-1) lq (insert_subset pq (insert_subset tq
      (singleton_subset_iff.mpr lq))) (by simp [pt,pl,tl])
    omega
  have triples : SmallTriples G W Q (a-1) := by
    intro S sq sz
    have := deepBound G (W := W) sq sz
    unfold spent at small
    omega
  exact mixedIndependent G bal hb bad f cap test triples iq jq kq ij ik jk ax ay hx hy e

/-- Saving one colour by deleting an independent pair. -/
theorem nonedgeStep (cap : ∀ D ⊆ S, G.IsClique (D : Set V) → D.card ≤ 2)
    (big : 3 ≤ S.card) :
    ∃ T ⊆ S, T.card + 2 = S.card ∧ rk G S ≤ rk G T + 1 := by
  have h : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! full
    have cl : G.IsClique (S : Set V) := fun x hx y hy ne => full x hx y hy ne
    have := cap _ (Subset.refl _) cl
    omega
  obtain ⟨x,hx,y,hy,ne,no⟩ := h
  have st : Stable G {x,y} := by
    intro u hu v hv
    rw [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact fun e => e.ne rfl
    · exact no
    · exact fun e => no e.symm
    exact fun e => e.ne rfl
  have sub : ({x,y} : Finset V) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
  have c := card_sdiff_add_card_eq_card sub
  rw [card_pair ne] at c
  have u := runion G (S \ {x,y}) {x,y}
  rw [sdiff_union_of_subset sub] at u
  exact ⟨_,sdiff_subset,c,u.trans (Nat.add_le_add_left (stableLow G st) _)⟩

/-- Any triangle-free set with at least five points saves two colours. -/
theorem saveTwo (cap : ∀ D ⊆ S, G.IsClique (D : Set V) → D.card ≤ 2) (big : 5 ≤ S.card) :
    rk G S ≤ S.card - 2 := by
  obtain ⟨T,sub,ct,rt⟩ := nonedgeStep G cap (by omega)
  obtain ⟨R,_,cr,rr⟩ := nonedgeStep G (S := T)
    (fun D dt => cap D (dt.trans sub)) (by omega)
  have := rankSmall G (rk G) (color_minimum G) R
  omega

/-- The exceptional part of a single pair cell. -/
noncomputable def heavy (W Q T : Finset V) :=
  if 5 ≤ (cell G W Q T).card then cell G W Q T else ∅

theorem heavyBound (f : Face G W q Q) (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ q)
    (ht : T ∈ powersetCard 2 Q) :
    rk G (heavy G W Q T) ≤ (cell G W Q T).card - 2 := by
  unfold heavy
  split
  · rename_i big
    apply saveTwo G _ big
    intro D ds cl
    obtain ⟨tq,sz⟩ := mem_powersetCard.mp ht
    rw [← sz]
    exact omissionBound G f.1 f.2.1 (by rw [f.2.2]; exact cap) tq
      (fun _ h => ((cellMem G).mp (ds h)).1) cl (fun _ h => ((cellMem G).mp (ds h)).2.subset)
  exact (rankSmall G (rk G) (color_minimum G) ∅).trans (by simp)

theorem unionRank {ι : Type} (L : Finset ι) (F : ι → Finset V) :
    rk G (L.biUnion F) ≤ ∑ i ∈ L, rk G (F i) := by
  classical
  induction L using Finset.induction_on with
  | empty => exact (rankSmall G (rk G) (color_minimum G) _).trans (by simp)
  | @insert i L h ih =>
    rw [biUnion_insert,sum_insert h]
    exact (runion G _ _).trans (Nat.add_le_add_left ih _)

/-- All points with at least three omissions together with the large pair cells. -/
noncomputable def residue (W Q : Finset V) :=
  (powersetCard 2 Q).biUnion (heavy G W Q) ∪ exceptions G W Q 3

theorem residueBound (f : Face G W q Q) (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ q) :
    rk G (residue G W Q) ≤ extra G W Q 2 2 + (exceptions G W Q 3).card := by
  apply (runion G _ _).trans
  apply Nat.add_le_add _ (rankSmall G (rk G) (color_minimum G) _)
  exact (unionRank G _ _).trans (sum_le_sum fun _ ht => heavyBound G f cap ht)

theorem coverSmall (bal : a + b = rk G W + 1) (bad : Trapped G W a b)
    (f : Face G W (b+1) Q) (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (small : spent G W Q (a-1) + 6 < a-1) (hx : x ∈ W \ residue G W Q) :
    ∃ i ∈ Q, Paint G W Q i x := by
  obtain ⟨xw,out⟩ := mem_sdiff.mp hx
  have pos := omissionPos G f.1 f.2.1 (by rw [f.2.2]; exact cap) xw
  have sub := missingSub G Q x
  have lt : ¬ 3 ≤ (missing G Q x).card :=
    fun h => out (mem_union_right _ ((exceptionMem G).mpr ⟨xw,h⟩))
  rcases (show (missing G Q x).card = 1 ∨ (missing G Q x).card = 2 by omega) with m|m
  · obtain ⟨i,hi⟩ := card_eq_one.mp m
    rw [hi] at sub
    exact ⟨i,sub (by simp),Or.inl ((cellMem G).mpr ⟨xw,hi⟩)⟩
  obtain ⟨i,j,ij,r⟩ := card_eq_two.mp m
  rw [r] at sub
  have iq : i ∈ Q := sub (by simp)
  have jq : j ∈ Q := sub (by simp)
  have h := (cellMem G).mpr ⟨xw,r⟩
  have light : (cell G W Q {i,j}).card ≤ 4 := by
    by_contra! big
    apply out
    apply mem_union_left
    refine mem_biUnion.mpr ⟨{i,j},mem_powersetCard.mpr ⟨sub,card_pair ij⟩,?_⟩
    rwa [heavy,if_pos (show 5 ≤ (cell G W Q {i,j}).card by omega)]
  have t := lightPaint G bal bad f cap small iq jq ij h light
  exact t.elim (fun z => ⟨i,iq,z⟩) (fun z => ⟨j,jq,z⟩)

omit [DecidableEq V] in
/-- Any family of stable classes indexed by a clique covers a set
of rank at most the order of the clique. -/
theorem colorCover (f : Face G W q Q) (D : Finset V) (P : V → V → Prop)
    (ok : ∀ z ∈ D, ∃ i ∈ Q, P i z)
    (stable : ∀ i ∈ Q, ∀ x y, P i x → P i y → ¬ G.Adj x y) : rk G D ≤ q := by
  by_cases hD : D.Nonempty
  · obtain ⟨v,_⟩ := hD
    let _ : Nonempty V := ⟨v⟩
    choose! c hc ho using ok
    obtain ⟨g,hg,_⟩ := (color_minimum G Q).1
    have good : Proper G D (g ∘ c) := by
      intro x hx y hy e
      have ne : c x ≠ c y := fun d =>
        stable _ (hc x hx) x y (ho x hx) (by rw [d]; exact ho y hy) e
      exact hg _ (hc x hx) _ (hc y hy) (f.2.1 (hc x hx) (hc y hy) ne)
    have sub : D.image (g ∘ c) ⊆ Q.image g := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_image_of_mem g (hc x hx)
    exact (show rk G D ≤ (D.image (g ∘ c)).card from
      (color_minimum G D).2 ⟨_,good,rfl⟩).trans
        ((card_le_card sub).trans (card_image_le.trans f.2.2.le))
  exact (rankSmall G (rk G) (color_minimum G) D).trans
    (by rw [not_nonempty_iff_eq_empty.mp hD,card_empty]; exact Nat.zero_le _)

/-- Under the assumed expenditure the residue must supply
the missing colours. -/
theorem rankObstruction (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (bad : Trapped G W a b) (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (small : spent G W Q (a-1) + 6 < a-1) : a-2 ≤ rk G (residue G W Q) := by
  have r := colorCover G f (W \ residue G W Q) (Paint G W Q)
    (fun _ h => coverSmall G bal bad f cap small h)
    (fun _ hi _ _ => paintIndependent G bal hb bad f cap small hi)
  have sub : W ⊆ (W \ residue G W Q) ∪ residue G W Q := by
    intro x hx
    by_cases h : x ∈ residue G W Q
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  have := (rmono G sub).trans (runion G _ _)
  omega

/-- With q=b+1, any complete failure requires expenditure at least a−7. -/
theorem spentLower (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (bad : Trapped G W a b) (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1) :
    a-1 ≤ spent G W Q (a-1) + 6 := by
  by_contra! small
  have := rankObstruction G bal hb bad f cap small
  have := residueBound G f cap
  unfold spent at small
  omega

/-- Main P11 result. No assumptions on pentagons or individual cell sizes. -/
theorem winOfSurplus (bal : a + b = rk G W + 1) (ha : 4 ≤ a) (hb : 1 ≤ b)
    (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (small : W.card + 7 < (b+1)*rk G W + a) :
    ∃ B, Face G W b B ∧ a ≤ rk G (W \ B) := by
  by_contra! bad
  have := accounting G bal ha hb bad f cap
  have c := spentLower G bal hb bad f cap
  unfold spent at c
  omega

theorem splitOfSurplus (bal : a + b = rk G W + 1) (ha : 4 ≤ a) (hb : 2 ≤ b)
    (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (small : W.card + 7 < (b+1)*rk G W + a) :
    Split G W a b := by
  obtain ⟨D,⟨dw,cd,sd⟩,win⟩ := winOfSurplus G bal ha (by omega) f cap small
  refine ⟨W \ D,sdiff_subset,win,?_⟩
  rw [Finset.sdiff_sdiff_eq_self dw,clRank G cd,sd]

end E628.Surplus

/- Erdős 628, P12. Rafael Jerônimo (@rafajero) with Codex.
   The classical Erdős–Szekeres binomial Ramsey bound followed by
   successive stable-set deletion. Auxiliary results using the
   R2 interface (@aptimass), P2 and the weighted incidence bound of P7. -/
namespace E628.Ramsey
open Finset E628.Block E628.Partners E628.Escape E628.Incidence
open OMA.R_Erdos628_erdos_628_R2 OMA.R_Erdos628_erdos_628_R2_H2_R1
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W Q S T : Finset V} {a b q t d : ℕ} {x : V}

/-- Upper bound on the Ramsey number for a (q+1)-clique or a stable t-set.
In the applications t ≥ 1. -/
def R (q t : ℕ) := (q + (t-1)).choose (t-1)

theorem pascal (q t : ℕ) : R (q+1) (t+2) = R q (t+2) + R (q+1) (t+1) := by
  simp only [R,Nat.add_sub_cancel,show t+2-1=t+1 by omega]
  rw [show q+1+(t+1) = q+(t+1)+1 by omega, Nat.choose_succ_succ',
    show q+1+t = q+(t+1) by omega, Nat.add_comm ((q+(t+1)).choose t)]

omit [Fintype V] in
theorem neighbourCap (cap : ∀ D ⊆ S, G.IsClique (D : Set V) → D.card ≤ q+1)
    (xs : x ∈ S) : ∀ D ⊆ nb G S x, G.IsClique (D : Set V) → D.card ≤ q := by
  intro D sub cl
  have ds : D ⊆ S := fun _ h => ((nbMem G).mp (sub h)).1
  have xd : x ∉ D := fun h => ((nbMem G).mp (sub h)).2.ne rfl
  have bigger : G.IsClique (↑(insert x D) : Set V) := by
    rw [coe_insert]
    exact cl.insert (fun _ h _ => ((nbMem G).mp (sub h)).2)
  have c := cap _ (insert_subset xs ds) bigger
  rw [card_insert_of_notMem xd] at c
  omega

omit [Fintype V] in
theorem extendStable (xs : x ∈ S) (sub : T ⊆ (missing G S x).erase x)
    (st : Stable G T) :
    insert x T ⊆ S ∧ Stable G (insert x T) ∧ (insert x T).card = T.card+1 := by
  have ts : T ⊆ missing G S x := sub.trans (erase_subset _ _)
  have out : x ∉ T := fun h => (mem_erase.mp (sub h)).1 rfl
  refine ⟨insert_subset xs (ts.trans (missingSub G S x)),?_,card_insert_of_notMem out⟩
  intro u hu v hv
  rcases mem_insert.mp hu with rfl|ut
  · rcases mem_insert.mp hv with rfl|vt
    · exact fun e => e.ne rfl
    exact ((missMem G).mp (ts vt)).2
  rcases mem_insert.mp hv with rfl|vt
  · exact fun e => ((missMem G).mp (ts ut)).2 e.symm
  exact st _ ut _ vt

omit [Fintype V] in
/-- Binomial Ramsey bound. Split at a pivot into its neighbours
and its other non-neighbours. The pivot belongs to neither part. -/
theorem binomialStable (ht : 1 ≤ t)
    (cap : ∀ D ⊆ S, G.IsClique (D : Set V) → D.card ≤ q)
    (large : R q t ≤ S.card) : ∃ T ⊆ S, Stable G T ∧ T.card = t := by
  induction t, ht using Nat.le_induction generalizing S q with
  | base =>
    have pos : 0 < S.card := by simpa [R] using large
    obtain ⟨x,xs⟩ := card_pos.mp pos
    refine ⟨{x},singleton_subset_iff.mpr xs,?_,card_singleton _⟩
    intro u hu v hv e
    exact e.ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)
  | succ t ht ih =>
    have pos : 0 < S.card := lt_of_lt_of_le (Nat.choose_pos (by omega : (t+1)-1 ≤ q+((t+1)-1))) large
    induction q generalizing S with
    | zero =>
      obtain ⟨x,xs⟩ := card_pos.mp pos
      have n := cap _ (singleton_subset_iff.mpr xs)
        (by rw [coe_singleton]; exact G.isClique_singleton x)
      simp at n
    | succ q prev =>
      obtain ⟨x,xs⟩ := card_pos.mp pos
      by_cases big : R q (t+1) ≤ (nb G S x).card
      · have p : 0 < (nb G S x).card :=
          lt_of_lt_of_le (Nat.choose_pos (by omega : (t+1)-1 ≤ q+((t+1)-1))) big
        obtain ⟨T,tn,st,sz⟩ := prev (neighbourCap G cap xs) big p
        exact ⟨T,tn.trans (fun _ h => ((nbMem G).mp h).1),st,sz⟩
      have mem : x ∈ missing G S x := (missMem G).mpr ⟨xs,fun e => e.ne rfl⟩
      have sub : (missing G S x).erase x ⊆ S := (erase_subset _ _).trans (missingSub G S x)
      have enough : R (q+1) t ≤ ((missing G S x).erase x).card := by
        rw [card_erase_of_mem mem]
        have h := pascal q (t-1)
        rw [show t-1+2=t+1 by omega,show t-1+1=t by omega] at h
        have := degreeMissing G S x
        omega
      obtain ⟨T,ts,st,sz⟩ := ih (fun D ds => cap D (ds.trans sub)) enough
      obtain ⟨s',st',sz'⟩ := extendStable G xs ts st
      exact ⟨_,s',st',by rw [sz',sz]⟩

/-- One deletion saves all but one of the colours of a stable set. -/
theorem deleteStable (sub : T ⊆ S) (st : Stable G T) :
    rk G S ≤ rk G (S \ T) + 1 := by
  have h := runion G (S \ T) T
  rw [sdiff_union_of_subset sub] at h
  exact h.trans (Nat.add_le_add_left (stableLow G st) _)

/-- Additive error in t χ ≤ n + F(q,t). Integer division by
zero at t=0 gives the initial value F(q,1)=0. -/
def F (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => F q t + (R q (t+1) - 1 + F q t) / t

theorem first (q : ℕ) : F q 1 = 0 := by simp [F]
theorem second (q : ℕ) : F q 2 = q := by simp [F,R]
theorem third (q : ℕ) : F q 3 = q + ((q+2).choose 2 - 1 + q)/2 := by
  rw [F,second]
  rfl
theorem fourExample : F 5 4 = 41 := by decide

/-- Pass from t to t+1. Below the extraction threshold the old bound
controls the extra copy of χ. Above it, remove a stable (t+1)-set. -/
theorem nextRank (ht : 1 ≤ t)
    (prior : ∀ T : Finset V, (∀ D ⊆ T, G.IsClique (D : Set V) → D.card ≤ q) →
      t * rk G T ≤ T.card + F q t)
    (cap : ∀ D ⊆ S, G.IsClique (D : Set V) → D.card ≤ q) :
    (t+1) * rk G S ≤ S.card + F q (t+1) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases large : R q (t+1) ≤ S.card
    · obtain ⟨T,sub,st,sz⟩ := binomialStable G (by omega) cap large
      have count := card_sdiff_add_card_eq_card sub
      have strict : S \ T ⊂ S := by
        refine ⟨sdiff_subset,fun u => ?_⟩
        have := card_le_card u
        omega
      have prev := ih _ strict (fun D ds => cap D (ds.trans sdiff_subset))
      have drop := Nat.mul_le_mul_left (t+1) (deleteStable G sub st)
      rw [Nat.mul_add,Nat.mul_one] at drop
      omega
    have h := prior S cap
    have add : rk G S ≤ (R q (t+1) - 1 + F q t)/t := by
      apply (Nat.le_div_iff_mul_le ht).mpr
      rw [Nat.mul_comm]
      omega
    rw [Nat.add_mul,one_mul,F]
    omega

/-- Independent of any distinguished maximum clique. -/
theorem rankBound (ht : 1 ≤ t)
    (cap : ∀ D ⊆ S, G.IsClique (D : Set V) → D.card ≤ q) :
    t * rk G S ≤ S.card + F q t := by
  induction t, ht using Nat.le_induction generalizing S with
  | base =>
    rw [first,add_zero,one_mul]
    exact rankSmall G (rk G) (color_minimum G) S
  | succ t ht ih => exact nextRank G ht (fun _ h => ih h) cap

/-- With t=2, this is the familiar bound 2χ ≤ n+ω. -/
theorem doubleRank (cap : ∀ D ⊆ S, G.IsClique (D : Set V) → D.card ≤ q) :
    2 * rk G S ≤ S.card + q := by
  simpa only [second] using rankBound G (show 1 ≤ 2 by decide) cap

def demand (q t d : ℕ) := max d (t*d - F q t)

theorem sizeBound (ht : 1 ≤ t)
    (cap : ∀ D ⊆ S, G.IsClique (D : Set V) → D.card ≤ q) (hi : d ≤ rk G S) :
    demand q t d ≤ S.card := by
  apply max_le (hi.trans (rankSmall G (rk G) (color_minimum G) S))
  have := (Nat.mul_le_mul_left t hi).trans (rankBound G ht cap)
  omega

theorem exceptionSize (ht : 1 ≤ t) (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ Q.card) :
    demand Q.card t (rk G W - Q.card) ≤ (exceptions G W Q 2).card := by
  have sub : exceptions G W Q 2 ⊆ W := fun _ h => ((exceptionMem G).mp h).1
  exact sizeBound G ht (fun D ds => cap D (ds.trans sub)) (exceptionRank G qw cq cap).1

/-- The t-level cardinality contribution replaces the old rank gap.
The actual number of points with three or more omissions is retained. -/
theorem weightedRamsey (ht : 1 ≤ t) (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (hq : 3 ≤ Q.card) (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ Q.card)
    (low : Stuck G W Q a b) :
    (a - 1) * Q.card.choose b +
      demand Q.card t (rk G W - Q.card) * (Q.card - 2).choose (b - 1) +
      (exceptions G W Q 3).card * (Q.card - 3).choose (b - 1) ≤
      W.card * (Q.card - 1).choose b := by
  have lo := incidenceLower G bal hb qw cq low
  have ex := exceptionSize G ht qw cq cap
  exact (Nat.add_le_add_right (Nat.add_le_add lo (Nat.mul_le_mul_right _ ex)) _).trans
    (incidenceUpper G hb hq qw cq cap)

theorem splitOfRamsey (ht : 1 ≤ t) (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (hq : 3 ≤ Q.card) (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ Q.card)
    (small : W.card * (Q.card - 1).choose b <
      (a - 1) * Q.card.choose b +
      demand Q.card t (rk G W - Q.card) * (Q.card - 2).choose (b - 1) +
      (exceptions G W Q 3).card * (Q.card - 3).choose (b - 1)) :
    ∃ F ⊆ Q, F.card = b ∧ a ≤ rk G (W \ F) ∧ Split G W a b := by
  have h : ¬ Stuck G W Q a b := fun low =>
    (not_le.mpr small) (weightedRamsey G ht bal hb hq qw cq cap low)
  unfold Stuck at h
  push Not at h
  obtain ⟨S,sq,n,hi⟩ := h
  have cl : G.IsClique (S : Set V) := fun _ u _ v ne => cq (sq u) (sq v) ne
  exact ⟨S,sq,n,hi,W \ S,sdiff_subset,hi,by
    rw [Finset.sdiff_sdiff_eq_self (sq.trans qw),clRank G cl,n]⟩

end E628.Ramsey

/- Erdős 628, P13. Rafael Jerônimo (@rafajero) with Codex.
   Interpolating two Ramsey levels on the triangle-free pair cells,
   with a separate level on the higher omissions. Auxiliary results
   using R2 (@aptimass), P7, P9 and P11–P12. -/
namespace E628.WeightedCells
open Finset E628.Block E628.Partners E628.Escape E628.Incidence E628.Links
open E628.Surplus E628.Ramsey
open OMA.R_Erdos628_erdos_628_R2 OMA.R_Erdos628_erdos_628_R2_H2_R1
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W Q S T : Finset V} {a b q t p u v h w : ℕ}

omit [Fintype V] in
/-- The exact pairs and the third layer partition the exceptional set. -/
theorem layerCount (W Q : Finset V) :
    (∑ T ∈ powersetCard 2 Q, (cell G W Q T).card) +
      (exceptions G W Q 3).card = (exceptions G W Q 2).card := by
  unfold cell
  rw [sum_card_fiberwise_eq_card_filter]
  have eq : W.filter (fun z => missing G Q z ∈ powersetCard 2 Q) =
      exceptions G W Q 2 \ exceptions G W Q 3 := by
    ext z
    simp only [mem_filter,mem_powersetCard,mem_sdiff,exceptionMem,missingSub,true_and]
    by_cases zw : z ∈ W
    · simp only [zw,true_and]
      omega
    simp [zw]
  rw [eq]
  apply card_sdiff_add_card_eq_card
  intro z hz
  obtain ⟨zw,c⟩ := (exceptionMem G).mp hz
  exact (exceptionMem G).mpr ⟨zw,by omega⟩

theorem cellCap (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ Q.card)
    (ht : T ∈ powersetCard 2 Q) :
    ∀ D ⊆ cell G W Q T, G.IsClique (D : Set V) → D.card ≤ 2 := by
  intro D ds cl
  obtain ⟨tq,sz⟩ := mem_powersetCard.mp ht
  rw [← sz]
  exact omissionBound G qw cq cap tq
    (fun _ h => ((cellMem G).mp (ds h)).1) cl (fun _ h => ((cellMem G).mp (ds h)).2.subset)

/-- Interpolate adjacent Ramsey levels with integer weights.
This step works for an arbitrary clique bound. -/
theorem interpolate (hp : 1 ≤ p) (weights : u+v = w) (level : u*p+v*(p+1) = h)
    (cap : ∀ D ⊆ S, G.IsClique (D : Set V) → D.card ≤ q) :
    h * rk G S ≤ w*S.card + (u*F q p + v*F q (p+1)) := by
  have lo := Nat.mul_le_mul_left u (rankBound G hp cap)
  have hi := Nat.mul_le_mul_left v (rankBound G (show 1 ≤ p+1 by omega) cap)
  rw [← Nat.mul_assoc,Nat.mul_add _ S.card] at lo hi
  rw [← level,← weights,Nat.add_mul,Nat.add_mul]
  omega

/-- For small cells the trivial bound χ ≤ n can cost less. -/
theorem clippedRank (hp : 1 ≤ p) (weights : u+v = w) (level : u*p+v*(p+1) = h)
    (cap : ∀ D ⊆ S, G.IsClique (D : Set V) → D.card ≤ q) :
    h * rk G S ≤ w*S.card + min (u*F q p + v*F q (p+1)) ((h-w)*S.card) := by
  rw [min_def]
  split
  · exact interpolate G hp weights level cap
  have small := Nat.mul_le_mul_left h (rankSmall G (rk G) (color_minimum G) S)
  have pay := Nat.mul_le_mul_right S.card (show h ≤ w + (h-w) by omega)
  rw [Nat.add_mul] at pay
  exact small.trans pay

def P (p u v : ℕ) := u*F 2 p + v*F 2 (p+1)

/-- Sum of the errors actually needed by the pair cells. -/
noncomputable def charges (W Q : Finset V) (w h cost : ℕ) :=
  ∑ T ∈ powersetCard 2 Q, min cost ((h-w)*(cell G W Q T).card)

omit [Fintype V] in
theorem uniformCharges (W Q : Finset V) (w h cost : ℕ) :
    charges G W Q w h cost ≤ Q.card.choose 2 * cost := by
  unfold charges
  rw [← card_powersetCard,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => min_le_left _ _

theorem pairRankSum (hp : 1 ≤ p) (weights : u+v = w) (level : u*p+v*(p+1) = h)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ Q.card) :
    h * (∑ T ∈ powersetCard 2 Q, rk G (cell G W Q T)) ≤
      w * (∑ T ∈ powersetCard 2 Q, (cell G W Q T).card) + charges G W Q w h (P p u v) := by
  unfold charges
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ ht => clippedRank G hp weights level (cellCap G qw cq cap ht)

theorem layerRank (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ Q.card) :
    rk G W - Q.card ≤ (∑ T ∈ powersetCard 2 Q, rk G (cell G W Q T)) +
      rk G (exceptions G W Q 3) := by
  have cover : exceptions G W Q 2 ⊆
      (powersetCard 2 Q).biUnion (cell G W Q) ∪ exceptions G W Q 3 := by
    intro z hz
    obtain ⟨zw,c⟩ := (exceptionMem G).mp hz
    by_cases three : 3 ≤ (missing G Q z).card
    · exact mem_union_right _ ((exceptionMem G).mpr ⟨zw,three⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨missing G Q z,
      mem_powersetCard.mpr ⟨missingSub G Q z,by omega⟩, (cellMem G).mpr ⟨zw,rfl⟩⟩)
  exact (exceptionRank G qw cq cap).1.trans ((rmono G cover).trans
    ((runion G _ _).trans (Nat.add_le_add_right (unionRank G _ _) _)))

/-- B and D are the respective costs of an exact pair and a higher
omission in the weighted incidence count. -/
def B (q b : ℕ) := (q-2).choose (b-1)
def C (q b : ℕ) := (q-3).choose (b-1)
def D (q b : ℕ) := B q b + C q b
def H (q b t : ℕ) := t * D q b

/-- Integer weights matching the coefficient H on both layers. -/
def Levels (q b t p u v : ℕ) :=
  1 ≤ t ∧ 1 ≤ p ∧ u+v = B q b ∧ u*p + v*(p+1) = H q b t

noncomputable def localError (W Q : Finset V) (b t p u v : ℕ) :=
  charges G W Q (B Q.card b) (H Q.card b t) (P p u v) + D Q.card b * F Q.card t

def uniformError (q b t p u v : ℕ) := q.choose 2 * P p u v + D q b * F q t

theorem lateRank (ht : 1 ≤ t)
    (cap : ∀ A ⊆ W, G.IsClique (A : Set V) → A.card ≤ Q.card) (b : ℕ) :
    H Q.card b t * rk G (exceptions G W Q 3) ≤
      D Q.card b * (exceptions G W Q 3).card + D Q.card b * F Q.card t := by
  have sub : exceptions G W Q 3 ⊆ W := fun _ h => ((exceptionMem G).mp h).1
  have le := rankBound G ht (S := exceptions G W Q 3) (fun A s => cap A (s.trans sub))
  rw [H,Nat.mul_comm t,Nat.mul_assoc,← Nat.mul_add]
  exact Nat.mul_le_mul_left _ le

/-- The entire rank gap is charged to the two omission layers,
using each layer's own coefficient. -/
theorem gapCost (levels : Levels Q.card b t p u v)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ A ⊆ W, G.IsClique (A : Set V) → A.card ≤ Q.card) :
    H Q.card b t * (rk G W - Q.card) ≤
      (exceptions G W Q 2).card * B Q.card b + (exceptions G W Q 3).card * C Q.card b +
      localError G W Q b t p u v := by
  obtain ⟨ht,hp,weights,level⟩ := levels
  have pair := pairRankSum G hp weights level qw cq cap
  have late := lateRank G ht cap b
  have low := Nat.mul_le_mul_left (H Q.card b t) (layerRank G qw cq cap)
  rw [Nat.mul_add] at low
  have bound := low.trans (Nat.add_le_add pair late)
  unfold localError
  rw [← layerCount G W Q,Nat.add_mul]
  rw [D,Nat.add_mul] at bound
  unfold D
  rw [Nat.mul_comm _ (B Q.card b),Nat.mul_comm _ (B Q.card b),
    Nat.mul_comm _ (C Q.card b)]
  omega

omit [Fintype V] in
theorem localLeUniform (W Q : Finset V) (b t p u v : ℕ) :
    localError G W Q b t p u v ≤ uniformError Q.card b t p u v :=
  Nat.add_le_add_right (uniformCharges G W Q _ _ _) _

/-- If every b-face fails, the total incidence estimate pays
for the interpolated rank and the actual errors of the pair cells. -/
theorem localOrder (levels : Levels Q.card b t p u v)
    (bal : a + b = rk G W + 1) (hb : 1 ≤ b) (hq : 3 ≤ Q.card)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ A ⊆ W, G.IsClique (A : Set V) → A.card ≤ Q.card)
    (low : Stuck G W Q a b) :
    (a-1) * Q.card.choose b + H Q.card b t * (rk G W - Q.card) ≤
      W.card * (Q.card-1).choose b + localError G W Q b t p u v := by
  have lo := incidenceLower G bal hb qw cq low
  have hi := incidenceUpper G hb hq qw cq cap
  have cost := gapCost G levels qw cq cap
  unfold B C at cost
  omega

/-- A bound independent of the individual pair-cell sizes. -/
theorem uniformOrder (levels : Levels Q.card b t p u v)
    (bal : a + b = rk G W + 1) (hb : 1 ≤ b) (hq : 3 ≤ Q.card)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ A ⊆ W, G.IsClique (A : Set V) → A.card ≤ Q.card)
    (low : Stuck G W Q a b) :
    (a-1) * Q.card.choose b + H Q.card b t * (rk G W - Q.card) ≤
      W.card * (Q.card-1).choose b + uniformError Q.card b t p u v :=
  (localOrder G levels bal hb hq qw cq cap low).trans
    (Nat.add_le_add_left (localLeUniform G W Q b t p u v) _)

theorem splitOfCells (levels : Levels Q.card b t p u v)
    (bal : a + b = rk G W + 1) (hb : 1 ≤ b) (hq : 3 ≤ Q.card)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ A ⊆ W, G.IsClique (A : Set V) → A.card ≤ Q.card)
    (small : W.card * (Q.card-1).choose b + localError G W Q b t p u v <
      (a-1) * Q.card.choose b + H Q.card b t * (rk G W - Q.card)) :
    ∃ A ⊆ Q, A.card = b ∧ a ≤ rk G (W \ A) ∧ Split G W a b := by
  have h : ¬ Stuck G W Q a b := fun low =>
    (not_le.mpr small) (localOrder G levels bal hb hq qw cq cap low)
  unfold Stuck at h
  push Not at h
  obtain ⟨S,sq,n,hi⟩ := h
  have cl : G.IsClique (S : Set V) := fun _ u _ v ne => cq (sq u) (sq v) ne
  exact ⟨S,sq,n,hi,W \ S,sdiff_subset,hi,by
    rw [Finset.sdiff_sdiff_eq_self (sq.trans qw),clRank G cl,n]⟩

theorem splitOfUniform (levels : Levels Q.card b t p u v)
    (bal : a + b = rk G W + 1) (hb : 1 ≤ b) (hq : 3 ≤ Q.card)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ A ⊆ W, G.IsClique (A : Set V) → A.card ≤ Q.card)
    (small : W.card * (Q.card-1).choose b + uniformError Q.card b t p u v <
      (a-1) * Q.card.choose b + H Q.card b t * (rk G W - Q.card)) :
    ∃ A ⊆ Q, A.card = b ∧ a ≤ rk G (W \ A) ∧ Split G W a b :=
  splitOfCells G levels bal hb hq qw cq cap
    ((Nat.add_le_add_left (localLeUniform G W Q b t p u v) _).trans_lt small)

theorem exampleLevels : Levels 8 6 10 11 2 4 := by unfold Levels; decide

theorem exampleError : uniformError 8 6 10 11 2 4 = 63175 := by decide

/-- Numerical specialization. This conditional theorem makes no
assertion that the parameter tuple is realized by a graph. -/
theorem splitExample (order : W.card ≤ 60982) (rank : rk G W = 5008) (size : Q.card = 8)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ A ⊆ W, G.IsClique (A : Set V) → A.card ≤ Q.card) :
    ∃ A ⊆ Q, A.card = 6 ∧ 5003 ≤ rk G (W \ A) ∧ Split G W 5003 6 := by
  have levels : Levels Q.card 6 10 11 2 4 := by rw [size]; exact exampleLevels
  apply splitOfUniform G levels (by omega) (by decide) (by omega) qw cq cap
  rw [rank,size,exampleError]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ order) _).trans_lt (by decide)

/-- Number of pair profiles which occur at least once. -/
noncomputable def occupied (W Q : Finset V) :=
  ((powersetCard 2 Q).filter fun T => 0 < (cell G W Q T).card).card

omit [Fintype V] in
/-- Empty cells incur no charge, at any choice of the levels. -/
theorem supportCharges (W Q : Finset V) (w h cost : ℕ) :
    charges G W Q w h cost ≤ cost * occupied G W Q := by
  unfold charges occupied
  rw [Nat.mul_comm,← smul_eq_mul,← sum_const,sum_filter]
  apply sum_le_sum
  intro T _
  split
  · exact min_le_left _ _
  · rename_i empty
    rw [show (cell G W Q T).card = 0 by omega,Nat.mul_zero]
    exact min_le_right _ _

/-- First level with q=b+2. An occupied pair costs at most two. -/
theorem splitOfPairSupport (bal : a + b = rk G W + 1) (hb : 2 ≤ b) (size : Q.card = b+2)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ A ⊆ W, G.IsClique (A : Set V) → A.card ≤ Q.card)
    (small : W.card * (b+1) + 2 * occupied G W Q <
      (a-1) * Q.card.choose b + (b+1) * (rk G W - Q.card)) :
    ∃ A ⊆ Q, A.card = b ∧ a ≤ rk G (W \ A) ∧ Split G W a b := by
  have bw : B Q.card b = b := by
    rw [B,size,Nat.add_sub_cancel,Nat.choose_symm (show 1 ≤ b by omega),Nat.choose_one_right]
  have cw : C Q.card b = 1 := by
    rw [C,show Q.card-3=b-1 by omega,Nat.choose_self]
  have hw : H Q.card b 1 = b+1 := by rw [H,D,bw,cw,one_mul]
  have levels : Levels Q.card b 1 1 (b-1) 1 := by
    rw [Levels,bw,hw]
    omega
  have pay : localError G W Q b 1 1 (b-1) 1 ≤ 2 * occupied G W Q := by
    have pe : P 1 (b-1) 1 = 2 := by rw [P,first,second]; simp
    rw [localError,first,Nat.mul_zero,Nat.add_zero,pe]
    exact supportCharges G W Q _ _ _
  apply splitOfCells G levels bal (by omega) (by omega) qw cq cap
  rw [hw,show Q.card-1=b+1 by omega,Nat.choose_succ_self_right]
  exact (Nat.add_le_add_left pay _).trans_lt small

/-- In codimension two, a bound on the number of distinct occupied
pairs suffices, independent of their multiplicities. -/
theorem splitOfSparsePairs (bal : a + b = rk G W + 1) (hb : 2 ≤ b) (size : Q.card = b+2)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (cap : ∀ A ⊆ W, G.IsClique (A : Set V) → A.card ≤ Q.card)
    (few : 2 * occupied G W Q < b+1)
    (small : 2*(W.card+1) ≤ Q.card*(rk G W-b) + 2*(rk G W-Q.card)) :
    ∃ A ⊆ Q, A.card = b ∧ a ≤ rk G (W \ A) ∧ Split G W a b := by
  have binom : Q.card * (b+1) = Q.card.choose b * 2 := by
    rw [Nat.choose_symm_of_eq_add size,size]
    have h := Nat.add_one_mul_choose_eq (b+1) 1
    rw [Nat.choose_one_right] at h
    exact h
  have bound := Nat.mul_le_mul_right (b+1) small
  have eq : rk G W-b = a-1 := by omega
  rw [eq,Nat.mul_assoc 2,Nat.add_mul W.card,Nat.one_mul,Nat.add_mul,
    Nat.mul_right_comm Q.card,binom,Nat.mul_right_comm _ 2 (a-1),
    Nat.mul_comm (Q.card.choose b) (a-1),Nat.mul_assoc 2,
    Nat.mul_comm (rk G W-Q.card) (b+1)] at bound
  apply splitOfPairSupport G bal hb size qw cq cap
  omega

end E628.WeightedCells
