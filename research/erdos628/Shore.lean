import Partners

/- Erdős 628 P15. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results using the R2 interface of @aptimass and Partners (P3). -/
namespace E628.Shore
open Finset E628.Block E628.Partners OMA.R_Erdos628_erdos_628_R2 OMA.R_Erdos628_erdos_628_R2_H2_R1
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W I A K : Finset V} {x y z : V} {a : ℕ}

def Touch (A : Finset V) (x : V) := ∃ p ∈ A, G.Adj x p

/-- One colour class of a connected bipartite reserve suffices. Only
the following two properties of the class are needed. -/
def Side (I A : Finset V) :=
  A ⊆ I ∧ (∀ p ∈ I, p ∉ A → Touch G A p) ∧
  ∀ g, Proper G I g → (I.image g).card ≤ 2 → ∀ p ∈ A, ∀ q ∈ A, g p = g q

noncomputable def shared (U A : Finset V) (x y : V) : Finset V := by
  classical
  exact U.filter fun z => Touch G A z ∧ G.Adj x z ∧ G.Adj y z

omit [Fintype V] [DecidableEq V] in
theorem opposite {g : V → ℕ} (size : (K.image g).card ≤ 2)
    (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) (px : g x ≠ g z)
    (py : g y ≠ g z) : g x = g y := by
  by_contra ne
  have sub : ({g x,g y,g z} : Finset ℕ) ⊆ K.image g :=
    insert_subset (mem_image_of_mem g hx) (insert_subset (mem_image_of_mem g hy)
      (singleton_subset_iff.mpr (mem_image_of_mem g hz)))
  have := (card_le_card sub).trans size
  simp [ne,px,py] at this

omit [Fintype V] in
theorem starSide (c : V) (non : A.Nonempty) (hub : ∀ p ∈ A, G.Adj c p) :
    Side G (insert c A) A := by
  refine ⟨subset_insert _ _,?_,?_⟩
  · intro p hp out
    obtain ⟨q,hq⟩ := non
    rw [(mem_insert.mp hp).resolve_right out]
    exact ⟨q,hq,hub q hq⟩
  · intro g h s p hp q hq
    have hc := mem_insert_self c A
    have pi := mem_insert_of_mem (b := c) hp
    have qi := mem_insert_of_mem (b := c) hq
    exact opposite s pi qi hc (h p pi c hc (hub p hp).symm) (h q qi c hc (hub q hq).symm)

omit [Fintype V] [DecidableEq V] in
theorem aligned (side : Side G I A) (ik : I ⊆ K) {g : V → ℕ}
    (h : Proper G K g) (s : (K.image g).card ≤ 2)
    (hx : x ∈ K) (hy : y ∈ K) (tx : Touch G A x) (ty : Touch G A y) :
    g x = g y := by
  obtain ⟨p,hp,xp⟩ := tx
  obtain ⟨q,hq,yq⟩ := ty
  have eq := side.2.2 g (fun u hu v hv => h u (ik hu) v (ik hv))
    ((card_le_card (image_mono g ik)).trans s) p hp q hq
  have pk := ik (side.1 hp)
  exact opposite s hx hy pk (h x hx p pk xp) (by rw [eq]; exact h y hy q (ik (side.1 hq)) yq)

theorem oneLow (ns : ¬ Split G W a 3) (iw : I ⊆ W)
    (big : a < rk G (W \ I)) (hx : x ∈ W \ I) : rk G (insert x I) ≤ 2 := by
  by_contra! h
  have lo := lowOutside G ns (insert_subset (mem_sdiff.mp hx).1 iw) (by omega)
  have sub : W \ I ⊆ {x} ∪ (W \ insert x I) := by
    intro t ht
    by_cases e : t = x
    · exact mem_union_left _ (mem_singleton.mpr e)
    obtain ⟨tw,ti⟩ := mem_sdiff.mp ht
    exact mem_union_right _ (mem_sdiff.mpr ⟨tw,fun m => (mem_insert.mp m).elim e ti⟩)
  have l := (rmono G sub).trans (runion G _ _)
  have u := rankSmall G (rk G) (color_minimum G) {x}
  rw [card_singleton] at u
  omega

theorem pairHigh (side : Side G I A) (tx : Touch G A x) (ty : Touch G A y)
    (edge : G.Adj x y) : 3 ≤ rk G (insert y (insert x I)) := by
  by_contra! low
  obtain ⟨g,h,s⟩ := (color_minimum G (insert y (insert x I))).1
  have hx := mem_insert_of_mem (b := y) (mem_insert_self x I)
  have hy := mem_insert_self y (insert x I)
  exact h x hx y hy edge (aligned G side ((subset_insert x I).trans (subset_insert y _))
    h (s.le.trans (Nat.le_of_lt_succ low)) hx hy tx ty)

/-- A point seeing both colours of I+x has to meet A and x. Indeed, all
points of I outside A already have the colour of x, and none of them can
touch an external point meeting A if that point can be added to I. -/
theorem localize (side : Side G I A) (tx : Touch G A x)
    (ext : ∀ t ∈ W \ I, rk G (insert t I) ≤ 2)
    {g : V → ℕ} (h : Proper G (insert x I) g) (s : ((insert x I).image g).card ≤ 2)
    (hz : z ∈ sig G (insert x I) (W \ insert x I) g) :
    z ∈ W \ I ∧ Touch G A z ∧ G.Adj x z := by
  obtain ⟨out,sees⟩ := (sigMem G).mp hz
  have zu : z ∈ W \ I := mem_sdiff.mpr ⟨(mem_sdiff.mp out).1,
    fun zi => (mem_sdiff.mp out).2 (mem_insert_of_mem zi)⟩
  obtain ⟨p,hp,xp⟩ := tx
  have hx := mem_insert_self x I
  have pk : p ∈ insert x I := mem_insert_of_mem (side.1 hp)
  have diff := h x hx p pk xp
  have touch : Touch G A x := ⟨p,hp,xp⟩
  have tz : Touch G A z := by
    obtain ⟨q,hq,zq,eq⟩ := sees _ (mem_image_of_mem g pk)
    refine ⟨q,?_,zq⟩
    by_contra miss
    apply diff
    refine Eq.trans ?_ eq
    rcases mem_insert.mp hq with rfl | qi
    · rfl
    exact aligned G side (subset_insert x I) h s hx hq touch (side.2.1 q qi miss)
  refine ⟨zu,tz,?_⟩
  obtain ⟨w,hw,zw,eq⟩ := sees _ (mem_image_of_mem g hx)
  rcases mem_insert.mp hw with rfl | wi
  · exact zw.symm
  have wa : w ∉ A := by
    intro wa
    apply diff
    exact eq.symm.trans (side.2.2 g (fun u hu v hv =>
      h u (mem_insert_of_mem hu) v (mem_insert_of_mem hv))
      ((card_le_card (image_mono g (subset_insert x I))).trans s) w wa p hp)
  obtain ⟨f,hf,ef⟩ := (color_minimum G (insert z I)).1
  have zi := mem_insert_self z I
  have wk : w ∈ insert z I := mem_insert_of_mem wi
  exact False.elim (hf z zi w wk zw (aligned G side (subset_insert z I)
    hf (ef.le.trans (ext z zu)) zi wk tz (side.2.1 w wi wa)))

/-- In a counterexample every edge on the same side has many common
neighbours on that side, and no remaining vertex sees all of them. -/
theorem necessaryOfLow (bal : a + 3 = rk G W + 1) (ns : ¬ Split G W a 3)
    (iw : I ⊆ W) (ext : ∀ t ∈ W \ I, rk G (insert t I) ≤ 2) (side : Side G I A)
    (hx : x ∈ W \ I) (hy : y ∈ W \ I) (tx : Touch G A x) (ty : Touch G A y)
    (edge : G.Adj x y) :
    a - 1 ≤ (shared G (W \ I) A x y).card ∧
    ∀ t ∈ (W \ I) \ {x,y}, ∃ z ∈ shared G (W \ I) A x y, ¬ G.Adj t z := by
  classical
  have kw := insert_subset (mem_sdiff.mp hx).1 iw
  have hi := pairHigh G side tx ty edge
  have lo := lowOutside G ns (insert_subset (mem_sdiff.mp hy).1 kw) hi
  have yc : y ∈ completeAt G W (insert x I) 3 := by
    apply (completeMem G).mpr
    exact ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,fun m =>
      (mem_insert.mp m).elim edge.symm.ne (mem_sdiff.mp hy).2⟩,hi⟩
  obtain ⟨g,h,e⟩ := (color_minimum G (insert x I)).1
  have s := e.le.trans (ext x hx)
  obtain ⟨sz,miss⟩ := visibleNeighbors G bal kw yc h (Nat.lt_succ_of_le s) lo
  have sub : nb G (sig G (insert x I) (W \ insert x I) g) y ⊆ shared G (W \ I) A x y := by
    intro z hz
    obtain ⟨hz,yz⟩ := (nbMem G).mp hz
    obtain ⟨zu,tz,xz⟩ := localize G side tx ext h s hz
    unfold shared
    exact mem_filter.mpr ⟨zu,tz,xz,yz⟩
  refine ⟨sz.trans (card_le_card sub),?_⟩
  intro t ht
  have out : t ∈ W \ insert y (insert x I) := by
    simp only [mem_sdiff,mem_insert,mem_singleton] at ht ⊢
    tauto
  obtain ⟨z,hz,m⟩ := miss t out
  exact ⟨z,sub hz,m⟩

theorem split (bal : a + 3 = rk G W + 1) (iw : I ⊆ W) (big : a < rk G (W \ I))
    (side : Side G I A) (hx : x ∈ W \ I) (hy : y ∈ W \ I) (tx : Touch G A x)
    (ty : Touch G A y) (edge : G.Adj x y)
    (bad : (shared G (W \ I) A x y).card < a - 1 ∨
      ∃ t ∈ (W \ I) \ {x,y}, ∀ z ∈ shared G (W \ I) A x y, G.Adj t z) :
    Split G W a 3 := by
  by_contra ns
  obtain ⟨sz,h⟩ := necessaryOfLow G bal ns iw (fun _ => oneLow G ns iw big) side hx hy tx ty edge
  obtain ⟨t,ht,dom⟩ := bad.resolve_left (not_lt.mpr sz)
  obtain ⟨z,hz,m⟩ := h t ht
  exact m (dom z hz)

variable {c p q : V}

/-- The middle vertex c shares no triangle with the chosen leaves. -/
def Clean (W A : Finset V) (c : V) := ∀ z ∈ W, Touch G A z → ¬ G.Adj z c

theorem cleanOfLow (hub : ∀ v ∈ A, G.Adj c v) (non : A.Nonempty)
    (ext : ∀ t ∈ W \ insert c A, rk G (insert t (insert c A)) ≤ 2)
    (out : (W \ insert c A).Nonempty) : Clean G W A c := by
  intro z zw tz zc
  obtain ⟨t,ht,hz⟩ : ∃ t ∈ W \ insert c A, z ∈ insert t (insert c A) := by
    by_cases h : z ∈ insert c A
    · obtain ⟨t,ht⟩ := out
      exact ⟨t,ht,mem_insert_of_mem h⟩
    exact ⟨z,mem_sdiff.mpr ⟨zw,h⟩,mem_insert_self _ _⟩
  obtain ⟨g,h,e⟩ := (color_minimum G (insert t (insert c A))).1
  have hc : c ∈ insert t (insert c A) := mem_insert_of_mem (mem_insert_self _ _)
  obtain ⟨v,hv⟩ := non
  exact h z hz c hc zc (aligned G (starSide G c ⟨v,hv⟩ hub) (subset_insert t _)
    h (e.le.trans (ext t ht)) hz hc tz ⟨v,hv,hub v hv⟩)

theorem cleanLow (iw : insert c A ⊆ W) (hub : ∀ v ∈ A, G.Adj c v)
    (clean : Clean G W A c) (hz : z ∈ W \ insert c A) :
    rk G (insert z (insert c A)) ≤ 2 := by
  have st : Stable G A := fun u hu v hv e =>
    clean u (iw (mem_insert_of_mem hu)) ⟨v,hv,e⟩ (hub u hu).symm
  have add : ∀ B : Finset V, Stable G B → (∀ v ∈ B, ¬ G.Adj z v) →
      Stable G (insert z B) := by
    intro B hb hn u hu v hv edge
    rcases mem_insert.mp hu with rfl|ub <;> rcases mem_insert.mp hv with rfl|vb
    · exact edge.ne rfl
    · exact hn _ vb edge
    · exact hn _ ub edge.symm
    · exact hb _ ub _ vb edge
  have sc : Stable G {c} := fun _ hu _ hv e =>
    e.ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)
  by_cases tz : Touch G A z
  · have l := stableLow G (add {c} sc (by
      intro v hv
      rw [mem_singleton.mp hv]
      exact clean z (mem_sdiff.mp hz).1 tz))
    have b := stableLow G st
    have u := runion G (insert z {c}) A
    rw [insert_union,singleton_union] at u
    omega
  · have l := stableLow G (add A st (fun v hv e => tz ⟨v,hv,e⟩))
    have b := stableLow G sc
    have u := runion G (insert z A) {c}
    rw [insert_union,union_comm A,singleton_union] at u
    omega

/-- A star whose leaves only meet one endpoint each gives a bipartite
graph upon replacing its centre by the edge. -/
theorem replaceHub (iw : insert c A ⊆ W) (hub : ∀ v ∈ A, G.Adj c v)
    (clean : Clean G W A c) (sep : ∀ v ∈ A, G.Adj x v → ¬ G.Adj y v) :
    rk G (insert y (insert x A)) ≤ 2 := by
  classical
  let B := A.filter (G.Adj x)
  let D := A \ B
  have st : Stable G A := fun u hu v hv e =>
    clean u (iw (mem_insert_of_mem hu)) ⟨v,hv,e⟩ (hub u hu).symm
  have add : ∀ w : V, ∀ F ⊆ A, (∀ v ∈ F, ¬ G.Adj w v) →
      Stable G (insert w F) := by
    intro w F sub hn u hu v hv e
    rcases mem_insert.mp hu with rfl|ub <;> rcases mem_insert.mp hv with rfl|vb
    · exact e.ne rfl
    · exact hn _ vb e
    · exact hn _ ub e.symm
    · exact st _ (sub ub) _ (sub vb) e
  have bs : B ⊆ A := filter_subset _ _
  have l := stableLow G (add y B bs (fun v hv => sep v (bs hv) (mem_filter.mp hv).2))
  have m := stableLow G (add x D sdiff_subset (fun v hv e =>
    (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,e⟩)))
  have un := runion G (insert y B) (insert x D)
  rw [insert_union,union_insert,show B ∪ D = A by
    rw [union_comm]; exact sdiff_union_of_subset bs] at un
  omega

/-- Removing the centre last forces the second group of witnesses. -/
theorem hubBound (bal : a + 3 = rk G W + 1) (ns : ¬ Split G W a 3)
    (iw : insert c A ⊆ W) (hub : ∀ v ∈ A, G.Adj c v) (clean : Clean G W A c)
    (hx : x ∈ W \ insert c A) (hy : y ∈ W \ insert c A)
    (tx : Touch G A x) (ty : Touch G A y) (edge : G.Adj x y)
    (sep : ∀ v ∈ A, G.Adj x v → ¬ G.Adj y v) :
    a - 1 ≤ (nb G (nb G (nb G (W \ insert c A) x) y) c).card := by
  let K := insert y (insert x A)
  have aw := (subset_insert c A).trans iw
  have kw : K ⊆ W := insert_subset (mem_sdiff.mp hy).1 (insert_subset (mem_sdiff.mp hx).1 aw)
  have cw := iw (mem_insert_self _ _)
  have ck : c ∉ K := by
    intro h
    rcases mem_insert.mp h with e | h
    · exact (mem_sdiff.mp hy).2 (e ▸ mem_insert_self c A)
    rcases mem_insert.mp h with e | h
    · exact (mem_sdiff.mp hx).2 (e ▸ mem_insert_self c A)
    exact (hub c h).ne rfl
  have ne : A.Nonempty := by obtain ⟨v,hv,_⟩ := tx; exact ⟨v,hv⟩
  have hi := pairHigh G (starSide G c ne hub) tx ty edge
  rw [insert_comm x c,insert_comm y c] at hi
  have lo := lowOutside G ns (insert_subset cw kw) hi
  have cc : c ∈ completeAt G W K 3 :=
    (completeMem G).mpr ⟨mem_sdiff.mpr ⟨cw,ck⟩,hi⟩
  obtain ⟨g,h,e⟩ := (color_minimum G K).1
  have s := e.le.trans (replaceHub G iw hub clean sep)
  have bound := (visibleNeighbors G bal kw cc h (Nat.lt_succ_of_le s) lo).1
  refine bound.trans (card_le_card ?_)
  intro z hz
  obtain ⟨zs,cz⟩ := (nbMem G).mp hz
  obtain ⟨zo,hit⟩ := (sigMem G).mp zs
  obtain ⟨zw,zk⟩ := mem_sdiff.mp zo
  have zu : z ∈ W \ insert c A := mem_sdiff.mpr ⟨zw,fun m =>
    (mem_insert.mp m).elim cz.symm.ne (fun za => zk (mem_insert_of_mem (mem_insert_of_mem za)))⟩
  have xk : x ∈ K := mem_insert_of_mem (mem_insert_self _ _)
  have yk : y ∈ K := mem_insert_self _ _
  have diff := h x xk y yk edge
  have both : ∀ w ∈ K, G.Adj z w → w = y ∨ w = x := by
    intro w hw e
    rcases mem_insert.mp hw with rfl | hw
    · exact Or.inl rfl
    rcases mem_insert.mp hw with rfl | wa
    · exact Or.inr rfl
    exact False.elim (clean z zw ⟨w,wa,e⟩ cz.symm)
  obtain ⟨u,hu,zu',eu⟩ := hit _ (mem_image_of_mem g xk)
  obtain ⟨v,hv,zv,ev⟩ := hit _ (mem_image_of_mem g yk)
  have ux := (both u hu zu').resolve_left (fun eq => diff (eu.symm.trans (congrArg g eq)))
  have vy := (both v hv zv).resolve_right (fun eq => diff (congrArg g eq.symm |>.trans ev))
  rw [ux] at zu'
  rw [vy] at zv
  exact (nbMem G).mpr ⟨(nbMem G).mpr ⟨(nbMem G).mpr ⟨zu,zu'.symm⟩,zv.symm⟩,cz⟩

/-- In a counterexample, opposite the hub of such a pentagon there
must be two disjoint groups of a-1 common neighbours. -/
theorem doubleBound (bal : a + 3 = rk G W + 1) (ns : ¬ Split G W a 3)
    (iw : insert c A ⊆ W) (hub : ∀ v ∈ A, G.Adj c v)
    (ok : Clean G W A c ∨ a < rk G (W \ insert c A))
    (hx : x ∈ W \ insert c A) (hy : y ∈ W \ insert c A)
    (tx : Touch G A x) (ty : Touch G A y) (edge : G.Adj x y)
    (sep : ∀ v ∈ A, G.Adj x v → ¬ G.Adj y v) :
    2 * (a - 1) ≤ (nb G (nb G (W \ insert c A) x) y).card := by
  classical
  have ne : A.Nonempty := by obtain ⟨v,hv,_⟩ := tx; exact ⟨v,hv⟩
  have cl : Clean G W A c := ok.elim id (fun big =>
    cleanOfLow G hub ne (fun _ => oneLow G ns iw big) ⟨x,hx⟩)
  have first := (necessaryOfLow G bal ns iw (fun _ => cleanLow G iw hub cl)
    (starSide G c ne hub) hx hy tx ty edge).1
  have second := hubBound G bal ns iw hub cl hx hy tx ty edge sep
  let U := W \ insert c A
  let D := nb G (nb G U x) y
  have sub : shared G U A x y ⊆ D := by
    intro z hz
    unfold shared at hz
    obtain ⟨zu,_,xz,yz⟩ := mem_filter.mp hz
    exact (nbMem G).mpr ⟨(nbMem G).mpr ⟨zu,xz⟩,yz⟩
  have dis : Disjoint (shared G U A x y) (nb G D c) := by
    apply disjoint_left.mpr
    intro z hz hc
    unfold shared at hz
    obtain ⟨zu,tz,_⟩ := mem_filter.mp hz
    exact cl z (mem_sdiff.mp zu).1 tz ((nbMem G).mp hc).2.symm
  have h := card_le_card (union_subset sub
    (show nb G D c ⊆ D from fun _ hz => ((nbMem G).mp hz).1))
  rw [card_union_of_disjoint dis] at h
  change a - 1 ≤ (shared G U A x y).card at first
  change a - 1 ≤ (nb G D c).card at second
  change _ ≤ D.card
  omega

theorem frontA (rank : rk G W = 8) (iw : insert c A ⊆ W)
    (hub : ∀ v ∈ A, G.Adj c v) (ok : Clean G W A c ∨ 7 ≤ rk G (W \ insert c A))
    (hx : x ∈ W \ insert c A) (hy : y ∈ W \ insert c A)
    (tx : Touch G A x) (ty : Touch G A y) (edge : G.Adj x y)
    (sep : ∀ v ∈ A, G.Adj x v → ¬ G.Adj y v)
    (few : (nb G (nb G (W \ insert c A) x) y).card ≤ 9) :
    Split G W 6 3 := by
  by_contra ns
  have h := doubleBound G (by omega) ns iw hub ok hx hy tx ty edge sep
  omega
#print axioms opposite
#print axioms starSide
#print axioms aligned
#print axioms oneLow
#print axioms pairHigh
#print axioms localize
#print axioms necessaryOfLow
#print axioms split
#print axioms cleanOfLow
#print axioms cleanLow
#print axioms replaceHub
#print axioms hubBound
#print axioms doubleBound
#print axioms frontA

variable {C T : Finset V}

/-- A point with no second contact in the reserve C minus the two endpoints. -/
def Single (C : Finset V) (x y t z : V) :=
  ∀ w ∈ C, G.Adj z w → w = t ∨ w = x ∨ w = y

noncomputable def multi (W C : Finset V) (x y t : V) : Finset V := by
  classical
  exact (nb G (W \ C) t).filter fun z => ¬ Single G C x y t z

noncomputable def exclusive (W C : Finset V) (x y t : V) : Finset V := by
  classical
  exact (nb G (nb G (nb G (W \ C) x) y) t).filter (Single G C x y t)

/-- Every outside neighbour forced by the palette is either charged
to a multiple contact or to an exclusive common neighbour. -/
theorem deficit (bal : a + 3 = rk G W + 1) (ns : ¬ Split G W a 3) (cw : C ⊆ W)
    (hi : 3 ≤ rk G C) (xc : x ∈ C) (yc : y ∈ C) (edge : G.Adj x y)
    (hc : c ∈ C) (cx : c ≠ x) (cy : c ≠ y) (low : rk G (C.erase c) ≤ 2) :
    a - 1 - (multi G W C x y c).card ≤ (exclusive G W C x y c).card := by
  classical
  let K := C.erase c
  have kw := (erase_subset c C).trans cw
  have restore : insert c K = C := insert_erase hc
  have cc : c ∈ completeAt G W K 3 := by
    apply (completeMem G).mpr
    exact ⟨mem_sdiff.mpr ⟨cw hc,notMem_erase _ _⟩,by rw [restore]; exact hi⟩
  have lo := lowOutside G ns cw hi
  obtain ⟨g,h,e⟩ := (color_minimum G K).1
  have s := e.le.trans low
  have bound := (visibleNeighbors G bal kw cc h (Nat.lt_succ_of_le s)
    (by rw [restore]; exact lo)).1
  apply Nat.sub_le_iff_le_add.mpr
  refine bound.trans ((card_le_card ?_).trans (card_union_le _ _))
  intro z hz
  obtain ⟨zs,cz⟩ := (nbMem G).mp hz
  obtain ⟨zo,hit⟩ := (sigMem G).mp zs
  have zu : z ∈ W \ C := by
    rw [← restore]
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp zo).1,fun m =>
      (mem_insert.mp m).elim cz.symm.ne (mem_sdiff.mp zo).2⟩
  by_cases single : Single G C x y c z
  case neg =>
    apply mem_union_right
    unfold multi
    exact mem_filter.mpr ⟨(nbMem G).mpr ⟨zu,cz⟩,single⟩
  apply mem_union_left
  unfold exclusive
  apply mem_filter.mpr
  refine ⟨?_,single⟩
  have xk : x ∈ K := mem_erase.mpr ⟨cx.symm,xc⟩
  have yk : y ∈ K := mem_erase.mpr ⟨cy.symm,yc⟩
  have diff := h x xk y yk edge
  have both : ∀ w ∈ K, G.Adj z w → w = y ∨ w = x := by
    intro w hw ez
    obtain ⟨ne,hc'⟩ := mem_erase.mp hw
    exact ((single w hc' ez).resolve_left ne).symm
  obtain ⟨u,hu,zu',eu⟩ := hit _ (mem_image_of_mem g xk)
  obtain ⟨v,hv,zv,ev⟩ := hit _ (mem_image_of_mem g yk)
  have ux := (both u hu zu').resolve_left (fun eq => diff (eu.symm.trans (congrArg g eq)))
  have vy := (both v hv zv).resolve_right (fun eq => diff (congrArg g eq.symm |>.trans ev))
  rw [ux] at zu'
  rw [vy] at zv
  exact (nbMem G).mpr ⟨(nbMem G).mpr ⟨(nbMem G).mpr ⟨zu,zu'.symm⟩,zv.symm⟩,cz⟩

/-- For an induced odd cycle C every vertex other than the endpoints
qualifies. Multiple contacts are charged locally, with truncation. -/
theorem totalDeficit (bal : a + 3 = rk G W + 1) (ns : ¬ Split G W a 3) (cw : C ⊆ W)
    (hi : 3 ≤ rk G C) (xc : x ∈ C) (yc : y ∈ C) (edge : G.Adj x y)
    (qual : ∀ t ∈ T, t ∈ C ∧ t ≠ x ∧ t ≠ y ∧ rk G (C.erase t) ≤ 2) :
    ∑ t ∈ T, (a - 1 - (multi G W C x y t).card) ≤ (nb G (nb G (W \ C) x) y).card := by
  classical
  let D := nb G (nb G (W \ C) x) y
  have dis : (T : Set V).PairwiseDisjoint (exclusive G W C x y) := by
    intro u hu v hv ne
    apply disjoint_left.mpr
    intro z hz hz'
    unfold exclusive at hz hz'
    obtain ⟨vc,vx,vy,_⟩ := qual v hv
    have vz := ((nbMem G).mp (mem_filter.mp hz').1).2
    have h := (mem_filter.mp hz).2 v vc vz.symm
    exact h.elim ne.symm (fun e => e.elim vx vy)
  have sub : T.biUnion (exclusive G W C x y) ⊆ D := by
    intro z hz
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hz
    unfold exclusive at hv
    exact ((nbMem G).mp (mem_filter.mp hv).1).1
  have l := card_le_card sub
  rw [card_biUnion dis] at l
  refine le_trans (sum_le_sum ?_) l
  intro t ht
  obtain ⟨tc,tx,ty,low⟩ := qual t ht
  exact deficit G bal ns cw hi xc yc edge tc tx ty low

theorem deficitSplit (bal : a + 3 = rk G W + 1) (cw : C ⊆ W)
    (hi : 3 ≤ rk G C) (xc : x ∈ C) (yc : y ∈ C) (edge : G.Adj x y)
    (qual : ∀ t ∈ T, t ∈ C ∧ t ≠ x ∧ t ≠ y ∧ rk G (C.erase t) ≤ 2)
    (few : (nb G (nb G (W \ C) x) y).card < ∑ t ∈ T, (a - 1 - (multi G W C x y t).card)) :
    Split G W a 3 := by
  by_contra ns
  exact (not_lt.mpr (totalDeficit G bal ns cw hi xc yc edge qual)) few
#print axioms deficit
#print axioms totalDeficit
#print axioms deficitSplit
end E628.Shore
