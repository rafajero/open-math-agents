import Profiles

/- Erdős 628, P9. Rafael Jerônimo (@rafajero) with Codex.
   Recolouring the first TWO omission layers of a maximum clique.
   Auxiliary theorems, using the R2 interface of @aptimass and P1–P8. -/
namespace E628.Links
open Finset E628.Block E628.Partners E628.Escape E628.Incidence
open OMA.R_Erdos628_erdos_628_R2 OMA.R_Erdos628_erdos_628_R2_H2_R1
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W Q B S T : Finset V} {a b q p : ℕ} {x y i j k u v : V}

noncomputable def cell (W Q T : Finset V) :=
  W.filter fun x => missing G Q x = T

omit [Fintype V] in
theorem cellMem : x ∈ cell G W Q T ↔ x ∈ W ∧ missing G Q x = T := mem_filter

/-- Each bounded pair cell is measured at its own clique. -/
def BoundedPairs (W : Finset V) (q p : ℕ) : Prop :=
  ∀ Q, Face G W q Q → ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → (cell G W Q {i,j}).card ≤ p

def Replace (Q : Finset V) (j u : V) := insert u (Q.erase j)

omit [Fintype V] in
theorem inReplace (iq : i ∈ Q) (ij : i ≠ j) : i ∈ Replace Q j u :=
  mem_insert_of_mem (mem_erase.mpr ⟨ij,iq⟩)

omit [Fintype V] in
theorem otherAdj (hx : x ∈ cell G W Q {i}) (jq : j ∈ Q) (ji : j ≠ i) :
    G.Adj x j := by
  by_contra no
  have h := (missMem G).mpr ⟨jq,no⟩
  rw [((cellMem G).mp hx).2] at h
  exact ji (mem_singleton.mp h)

theorem swapFace (f : Face G W q Q) (jq : j ∈ Q) (hu : u ∈ cell G W Q {j}) :
    Face G W q (Replace Q j u) := by
  have er := erase_subset j Q
  have sees : ∀ x ∈ Q.erase j, G.Adj u x :=
    fun _ h => otherAdj G hu (mem_erase.mp h).2 (mem_erase.mp h).1
  have out : u ∉ Q.erase j := fun h => (sees u h).ne rfl
  have uc : u ∈ common G W (Q.erase j) :=
    (commonMem G).mpr ⟨mem_sdiff.mpr ⟨((cellMem G).mp hu).1,out⟩,sees⟩
  refine ⟨insert_subset ((cellMem G).mp hu).1 (er.trans f.1),
    cliqueAdd G (fun _ h _ h' d => f.2.1 (er h) (er h') d) uc,?_⟩
  rw [Replace,card_insert_of_notMem out,card_erase_of_mem jq,← f.2.2]
  have := card_pos.mpr (show Q.Nonempty from ⟨j,jq⟩)
  omega

omit [Fintype V] in
theorem transfer (ij : i ≠ j) (hx : x ∈ cell G W Q {i})
    (e : G.Adj x u) : x ∈ cell G W (Replace Q j u) {i} := by
  obtain ⟨xw,eq⟩ := (cellMem G).mp hx
  apply (cellMem G).mpr
  refine ⟨xw,?_⟩
  ext z
  rw [missMem,← eq,missMem,Replace,mem_insert,mem_erase]
  constructor
  · rintro ⟨rfl|⟨_,m⟩,h⟩
    · exact (h e).elim
    exact ⟨m,h⟩
  rintro ⟨m,h⟩
  have n := (missMem G).mpr ⟨m,h⟩
  rw [eq] at n
  exact ⟨Or.inr ⟨(mem_singleton.mp n).symm ▸ ij,m⟩,h⟩

omit [Fintype V] in
theorem resolvePair (ij : i ≠ j) (hx : x ∈ cell G W Q {i,j})
    (e : G.Adj x u) : x ∈ cell G W (Replace Q j u) {i} := by
  obtain ⟨xw,eq⟩ := (cellMem G).mp hx
  apply (cellMem G).mpr
  refine ⟨xw,?_⟩
  ext z
  rw [missMem,Replace,mem_insert,mem_erase,mem_singleton]
  constructor
  · rintro ⟨rfl|⟨d,m⟩,h⟩
    · exact (h e).elim
    have n := (missMem G).mpr ⟨m,h⟩
    rw [eq,mem_insert,mem_singleton] at n
    exact n.resolve_right d
  rintro rfl
  have n := (missMem G (Q := Q) (x := x) (y := z)).mp (by rw [eq]; simp)
  exact ⟨Or.inr ⟨ij,n.1⟩,n.2⟩

omit [Fintype V] in
theorem newPair (ij : i ≠ j) (hy : y ∈ cell G W Q {j})
    (no : ¬ G.Adj x y) : y ∈ cell G W (Replace Q i x) {x,j} := by
  obtain ⟨yw,eq⟩ := (cellMem G).mp hy
  apply (cellMem G).mpr
  refine ⟨yw,?_⟩
  ext z
  rw [missMem,Replace,mem_insert,mem_erase,mem_insert,mem_singleton]
  constructor
  · rintro ⟨h|⟨_,m⟩,n⟩
    · exact Or.inl h
    have r := (missMem G).mpr ⟨m,n⟩
    rw [eq] at r
    exact Or.inr (mem_singleton.mp r)
  rintro (rfl|rfl)
  · exact ⟨Or.inl rfl,fun e => no e.symm⟩
  have r := (missMem G (Q := Q) (x := y) (y := z)).mp (by rw [eq]; simp)
  exact ⟨Or.inr ⟨ij.symm,r.1⟩,r.2⟩

/-- A change at i charges every missed point of the j-cell to a
single pair cell at the new clique. -/
theorem crossBound (h : BoundedPairs G W q p) (f : Face G W q Q)
    (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j) (hx : x ∈ cell G W Q {i}) :
    (missing G (cell G W Q {j}) x).card ≤ p := by
  have fx := swapFace G f iq hx
  apply le_trans _ (h _ fx x (mem_insert_self _ _) j (inReplace jq ij.symm)
    (otherAdj G hx jq ij.symm).ne)
  apply card_le_card
  intro y hy
  exact newPair G ij ((missMem G).mp hy).1 ((missMem G).mp hy).2

/-- A singleton cell depends only on the opposite face. -/
theorem sameSide (f : Face G W q Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ q)
    (hu : u ∈ cell G W Q {j}) (hy : y ∈ cell G W Q {j}) :
    y ∈ cell G W (Replace Q j u) {u} := by
  obtain ⟨yw,eq⟩ := (cellMem G).mp hy
  have no := singleStable G f.1 f.2.1 (by rw [f.2.2]; exact cap)
    yw ((cellMem G).mp hu).1 eq ((cellMem G).mp hu).2
  apply (cellMem G).mpr
  refine ⟨yw,?_⟩
  ext z
  rw [missMem,Replace,mem_insert,mem_erase,mem_singleton]
  constructor
  · rintro ⟨d|⟨ne,m⟩,n⟩
    · exact d
    exact (n (otherAdj G hy m ne)).elim
  rintro rfl
  exact ⟨Or.inl rfl,no⟩

/-- A possible colour i. A two-omission point must be able to
eliminate the other omission by a single change. -/
def Owner (W Q : Finset V) (i x : V) :=
  x ∈ cell G W Q {i} ∨ ∃ j ∈ Q, i ≠ j ∧ x ∈ cell G W Q {i,j} ∧
    ∃ u ∈ cell G W Q {j}, G.Adj x u

/-- In the direction used by the change the loss is only p. -/
theorem along (h : BoundedPairs G W q p) (f : Face G W q Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ q)
    (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j)
    (hx : x ∈ cell G W Q {i,j}) (hu : u ∈ cell G W Q {j}) (e : G.Adj x u) :
    (missing G (cell G W Q {j}) x).card ≤ p := by
  have ft := swapFace G f jq hu
  have n := crossBound G h ft (inReplace iq ij) (mem_insert_self u (Q.erase j))
    (otherAdj G hu iq ij).ne.symm (resolvePair G ij hx e)
  apply le_trans _ n
  apply card_le_card
  intro y hy
  exact (missMem G).mpr ⟨sameSide G f cap hu ((missMem G).mp hy).1,((missMem G).mp hy).2⟩

/-- In every other direction the two changes cost at most 2p. -/
theorem across (h : BoundedPairs G W q p) (f : Face G W q Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ q)
    (iq : i ∈ Q) (kq : k ∈ Q) (ik : i ≠ k) (o : Owner G W Q i x) :
    (missing G (cell G W Q {k}) x).card ≤ 2*p := by
  rcases o with hx|⟨j,jq,ij,hx,u,hu,e⟩
  · have := crossBound G h f iq kq ik hx
    omega
  by_cases eq : k = j
  · subst k
    have := along G h f cap iq jq ij hx hu e
    omega
  have c := crossBound G h f jq kq (Ne.symm eq) hu
  have d := crossBound G h (swapFace G f jq hu) (inReplace iq ij)
    (inReplace kq eq) ik (resolvePair G ij hx e)
  rw [two_mul]
  apply le_trans _ (Nat.add_le_add c d)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro v hv
  obtain ⟨vk,no⟩ := (missMem G).mp hv
  by_cases uv : G.Adj u v
  · exact mem_union_right _ ((missMem G).mpr ⟨transfer G eq vk uv.symm,no⟩)
  exact mem_union_left _ ((missMem G).mpr ⟨vk,uv⟩)

omit [Fintype V] in
theorem meetCell (big : (missing G S x).card + (missing G S y).card < S.card) :
    ∃ v ∈ S, G.Adj x v ∧ G.Adj y v := by
  by_contra! n
  have sub : S ⊆ missing G S x ∪ missing G S y := by
    intro v hv
    by_cases e : G.Adj x v
    · exact mem_union_right _ ((missMem G).mpr ⟨hv,n v hv e⟩)
    exact mem_union_left _ ((missMem G).mpr ⟨hv,e⟩)
  exact (not_lt_of_ge ((card_le_card sub).trans (card_union_le _ _))) big

/-- A point already missing only i cannot see a proposed i-point. -/
theorem fixedStable (h : BoundedPairs G W q p) (f : Face G W q Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ q)
    (big : ∀ D, Face G W q D → ∀ l ∈ D, 2*p < (cell G W D {l}).card)
    (iq : i ∈ Q) (hx : x ∈ cell G W Q {i}) (o : Owner G W Q i y) : ¬ G.Adj x y := by
  rcases o with hy|⟨j,jq,ij,hy,u,hu,e⟩
  · exact singleStable G f.1 f.2.1 (by rw [f.2.2];exact cap)
      ((cellMem G).mp hx).1 ((cellMem G).mp hy).1 ((cellMem G).mp hx).2 ((cellMem G).mp hy).2
  obtain ⟨v,hv,xv,yv⟩ := meetCell G (S := cell G W Q {j}) (x := x) (y := y) (by
    have := crossBound G h f iq jq ij hx
    have := along G h f cap iq jq ij hy hu e
    have := big _ f j jq
    omega)
  have fv := swapFace G f jq hv
  exact singleStable G fv.1 fv.2.1 (by rw [fv.2.2]; exact cap)
    ((cellMem G).mp hx).1 ((cellMem G).mp hy).1
    ((cellMem G).mp (transfer G ij hx xv)).2 ((cellMem G).mp (resolvePair G ij hy yv)).2

/-- A proposed colour survives a change that the point sees. -/
theorem keepOwner (h : BoundedPairs G W q p) (f : Face G W q Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ q)
    (big : ∀ k ∈ Q, 2*p < (cell G W Q {k}).card)
    (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j) (hu : u ∈ cell G W Q {j})
    (o : Owner G W Q i y) (e : G.Adj y u) : Owner G W (Replace Q j u) i y := by
  rcases o with hy|⟨k,kq,ik,hy,v,hv,yv⟩
  · exact Or.inl (transfer G ij hy e)
  by_cases eq : k = j
  · subst k
    exact Or.inl (resolvePair G ij hy e)
  obtain ⟨z,hz,yz,uz⟩ := meetCell G (S := cell G W Q {k}) (x := y) (y := u) (by
    have := along G h f cap iq kq ik hy hv yv
    have := crossBound G h f jq kq (Ne.symm eq) hu
    have := big k kq
    omega)
  refine Or.inr ⟨k,inReplace kq eq,ik,?_,z,transfer G eq hz uz.symm,yz⟩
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

/-- Under the local bounds every possible i-class is independent. -/
theorem ownerStable (h : BoundedPairs G W q p) (f : Face G W q Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ q)
    (big : ∀ D, Face G W q D → ∀ l ∈ D, 3*p < (cell G W D {l}).card)
    (iq : i ∈ Q) (ox : Owner G W Q i x) (oy : Owner G W Q i y) : ¬ G.Adj x y := by
  have b2 : ∀ D, Face G W q D → ∀ l ∈ D, 2*p < (cell G W D {l}).card :=
    fun D fd l ld => lt_of_le_of_lt (by omega) (big _ fd _ ld)
  rcases ox with hx|⟨j,jq,ij,hx,u,hu,e⟩
  · exact fixedStable G h f cap b2 iq hx oy
  obtain ⟨v,hv,xv,yv⟩ := meetCell G (S := cell G W Q {j}) (x := x) (y := y) (by
    have := along G h f cap iq jq ij hx hu e
    have := across G h f cap iq jq ij oy
    have := big _ f j jq
    omega)
  exact fixedStable G h (swapFace G f jq hv) cap b2 (inReplace iq ij)
    (resolvePair G ij hx xv) (keepOwner G h f cap (b2 _ f) iq jq ij hv oy yv)

/-- The uncovered set is not restricted by its order. -/
noncomputable def uncovered (W Q : Finset V) := by
  classical
  exact W.filter fun x => ¬ ∃ i ∈ Q, Owner G W Q i x

omit [Fintype V] in
theorem uncoveredMem : x ∈ uncovered G W Q ↔ x ∈ W ∧ ¬ ∃ i ∈ Q, Owner G W Q i x := by
  classical
  unfold uncovered
  exact mem_filter

theorem colorByOwner (f : Face G W q Q)
    (stable : ∀ i ∈ Q, ∀ x y, Owner G W Q i x → Owner G W Q i y → ¬ G.Adj x y) :
    rk G (W \ uncovered G W Q) ≤ q := by
  let D := W \ uncovered G W Q
  have ok : ∀ z ∈ D, ∃ i ∈ Q, Owner G W Q i z := by
    intro z hz
    obtain ⟨zw,n⟩ := mem_sdiff.mp hz
    exact by_contra fun no => n ((uncoveredMem G).mpr ⟨zw,no⟩)
  change rk G D ≤ q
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

/-- This statement applies at arbitrary maximum clique size q. -/
theorem ownerRank (h : BoundedPairs G W q p) (f : Face G W q Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ q)
    (big : ∀ D, Face G W q D → ∀ l ∈ D, 3*p < (cell G W D {l}).card) :
    rk G (W \ uncovered G W Q) ≤ q := by
  exact colorByOwner G f (fun _ hi _ _ => ownerStable G h f cap big hi)

theorem uncoveredRank (h : BoundedPairs G W q p) (f : Face G W q Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ q)
    (big : ∀ D, Face G W q D → ∀ l ∈ D, 3*p < (cell G W D {l}).card) :
    rk G W - q ≤ rk G (uncovered G W Q) := by
  have s : uncovered G W Q ⊆ W := fun _ hx => ((uncoveredMem G).mp hx).1
  have e := runion G (W \ uncovered G W Q) (uncovered G W Q)
  rw [sdiff_union_of_subset s] at e
  have := ownerRank G h f cap big
  omega

/-- Local hypothesis: every b-clique fails. A contradiction gives a
winning clique, a stronger conclusion than the existence of a split. -/
def Trapped (W : Finset V) (a b : ℕ) :=
  ∀ D, Face G W b D → rk G (W \ D) < a

theorem singleLower (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (bad : Trapped G W a b) (f : Face G W (b+1) Q) (iq : i ∈ Q) :
    a-1 ≤ (cell G W Q {i}).card :=
  singleCost G hb bal f.1 f.2.1 f.2.2 cap iq (bad _ (faceErase G f.1 f.2.1 f.2.2 iq))

theorem pairLower (bal : a + b = rk G W + 1) (ha : 4 ≤ a)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (bad : Trapped G W a b) (f : Face G W (b+1) Q)
    (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j) : 2 ≤ (cell G W Q {i,j}).card := by
  have t := doubleCost G bal (by omega) f.1 f.2.1 f.2.2 cap iq jq ij
    (fun D fd _ => bad D fd)
  rw [charge,if_pos ha] at t
  exact t

/-- Complete x and Q minus its two omissions to a b-clique. One of
its many extensions must see one of the omitted vertices. -/
theorem pairOwner (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (bad : Trapped G W a b) (f : Face G W (b+1) Q)
    (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j)
    (few : (cell G W Q {i,j}).card < a-1) (hx : x ∈ cell G W Q {i,j})
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1) :
    Owner G W Q i x ∨ Owner G W Q j x := by
  let K := Q \ {i,j}
  have pq : ({i,j} : Finset V) ⊆ Q := insert_subset iq (singleton_subset_iff.mpr jq)
  have sk : K.card + 1 = b := by
    have t := card_sdiff_add_card_eq_card pq
    rw [card_pair ij,f.2.2] at t
    change K.card + 2 = b + 1 at t
    omega
  have kq : K ⊆ Q := sdiff_subset
  have ck : G.IsClique (K : Set V) := fun _ hu _ hv d => f.2.1 (kq hu) (kq hv) d
  obtain ⟨xw,mx⟩ := (cellMem G).mp hx
  have sees : ∀ w ∈ K, G.Adj x w := by
    intro w hw
    by_contra n
    exact (mem_sdiff.mp hw).2 (mx ▸ (missMem G).mpr ⟨kq hw,n⟩)
  have xk : x ∉ K := fun r => (sees x r).ne rfl
  have fd : Face G W b (insert x K) :=
    ⟨insert_subset xw (kq.trans f.1),cliqueAdd G ck
      ((commonMem G).mpr ⟨mem_sdiff.mpr ⟨xw,xk⟩,sees⟩),by rw [card_insert_of_notMem xk,sk]⟩
  have large := faceDegree G bal hb fd.1 fd.2.1 fd.2.2 (bad _ fd)
  obtain ⟨u,hu,out⟩ := exists_mem_notMem_of_card_lt_card (few.trans_le large)
  obtain ⟨um,us⟩ := (commonMem G).mp hu
  have uw := (mem_sdiff.mp um).1
  have e := (us x (mem_insert_self _ _)).symm
  have sub : missing G Q u ⊆ {i,j} := by
    intro z hz
    obtain ⟨zq,n⟩ := (missMem G).mp hz
    by_contra t
    exact n (us z (mem_insert_of_mem (mem_sdiff.mpr ⟨zq,t⟩)))
  have pos := omissionPos G f.1 f.2.1 (by rw [f.2.2]; exact cap) uw
  have lt := card_lt_card (show missing G Q u ⊂ {i,j} from
    ⟨sub,fun d => out ((cellMem G).mpr ⟨uw,Subset.antisymm sub d⟩)⟩)
  rw [card_pair ij] at lt
  obtain ⟨l,m⟩ := card_eq_one.mp (show (missing G Q u).card = 1 by omega)
  have mem := sub (show l ∈ missing G Q u by rw [m]; simp)
  rw [mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact Or.inr (Or.inr ⟨l,iq,ij.symm,by rwa [pair_comm],u,(cellMem G).mpr ⟨uw,m⟩,e⟩)
  exact Or.inl (Or.inr ⟨l,jq,ij,hx,u,(cellMem G).mpr ⟨uw,m⟩,e⟩)

theorem tripleOnly (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (bad : Trapped G W a b) (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (h : BoundedPairs G W (b+1) p) (small : p < a-1) :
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
  have t := pairOwner G bal hb bad f iq jq ij ((h _ f i iq j jq ij).trans_lt small)
    ((cellMem G).mpr ⟨xw,r⟩) cap
  exact t.elim (fun z => ⟨i,iq,z⟩) (fun z => ⟨j,jq,z⟩)

/-- With no winning b-clique the old rank obstruction on two or
more omissions now holds on THREE or more omissions. -/
theorem tripleRank (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (bad : Trapped G W a b) (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (h : BoundedPairs G W (b+1) p) (small : 3*p < a-1) :
    a-2 ≤ rk G (exceptions G W Q 3) := by
  have n := uncoveredRank G h f cap
    (fun _ fd _ ld => small.trans_le (singleLower G bal hb cap bad fd ld))
  have s := tripleOnly G bal hb bad f cap h (by omega)
  have m := rmono G s
  omega

omit [Fintype V] in
/-- Discard a set of points as long as each cell still pays its cost. -/
theorem discard (bal : a + b = rk G W + 1) (ha : 4 ≤ a)
    (f : Face G W (b+1) Q) (sw : S ⊆ W)
    (one : ∀ i ∈ Q, a-1 ≤ (cell G (W \ S) Q {i}).card)
    (two : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → 2 ≤ (cell G (W \ S) Q {i,j}).card) :
    (b+1) * rk G W + S.card ≤ W.card := by
  have c : cost a b ≤ (W \ S).card := countProfiles G f.2.2 one
    (fun i iq j jq ij => by rw [charge,if_pos ha]; exact two i iq j jq ij)
  rw [costEq G bal ha] at c
  exact (Nat.add_le_add_right c _).trans (card_sdiff_add_card_eq_card sw).le

theorem tripleOrder (bal : a + b = rk G W + 1) (ha : 4 ≤ a) (hb : 1 ≤ b)
    (bad : Trapped G W a b) (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1) :
    (b+1) * rk G W + (exceptions G W Q 3).card ≤ W.card := by
  have s : exceptions G W Q 3 ⊆ W := fun _ hx => ((exceptionMem G).mp hx).1
  have keep : ∀ T : Finset V, T.card ≤ 2 →
      cell G W Q T ⊆ cell G (W \ exceptions G W Q 3) Q T := by
    intro T t x hx
    obtain ⟨xw,m⟩ := (cellMem G).mp hx
    refine (cellMem G).mpr ⟨mem_sdiff.mpr ⟨xw,fun u => ?_⟩,m⟩
    have z := ((exceptionMem G).mp u).2
    rw [m] at z
    omega
  apply discard G bal ha f s
  · intro i iq
    exact (singleLower G bal hb cap bad f iq).trans (card_le_card (keep _ (by simp)))
  intro i iq j jq ij
  exact (pairLower G bal ha cap bad f iq jq ij).trans (card_le_card (keep _ (by simp [ij])))

/-- Expenditure beyond two points in any one pair cell is extra. -/
theorem pairOrder (bal : a + b = rk G W + 1) (ha : 4 ≤ a) (hb : 1 ≤ b)
    (bad : Trapped G W a b) (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j) :
    (b+1) * rk G W + (cell G W Q {i,j}).card ≤ W.card + 2 := by
  let T := cell G W Q {i,j}
  obtain ⟨D,ds,dc⟩ := exists_subset_card_eq (pairLower G bal ha cap bad f iq jq ij)
  have tw : T ⊆ W := fun _ hx => ((cellMem G).mp hx).1
  have keep : ∀ A : Finset V, A ≠ {i,j} → cell G W Q A ⊆ cell G (W \ (T \ D)) Q A := by
    intro A ne x hx
    obtain ⟨xw,m⟩ := (cellMem G).mp hx
    exact (cellMem G).mpr ⟨mem_sdiff.mpr ⟨xw,fun t =>
      ne (m.symm.trans ((cellMem G).mp (mem_sdiff.mp t).1).2)⟩,m⟩
  have step : (b+1) * rk G W + (T \ D).card ≤ W.card := by
    apply discard G bal ha f (sdiff_subset.trans tw)
    · intro k kq
      apply (singleLower G bal hb cap bad f kq).trans
      apply card_le_card
      apply keep
      intro e
      have c := congrArg Finset.card e
      rw [card_pair ij, card_singleton] at c
      omega
    intro k kq l lq kl
    by_cases eq : ({k,l} : Finset V) = {i,j}
    · rw [eq,← dc]
      apply card_le_card
      intro x xd
      exact (cellMem G).mpr ⟨mem_sdiff.mpr ⟨tw (ds xd),fun t => (mem_sdiff.mp t).2 xd⟩,
        ((cellMem G).mp (ds xd)).2⟩
    exact (pairLower G bal ha cap bad f kq lq kl).trans (card_le_card (keep _ eq))
  have eq : (T \ D).card + D.card = T.card := card_sdiff_add_card_eq_card ds
  change (b+1) * rk G W + T.card ≤ _
  omega

/-- No restriction on |W|. The bound on pair cells is uniform
over maximum cliques, the rank test needs just one of them. -/
theorem winOfTriples (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (h : BoundedPairs G W (b+1) p) (small : 3*p < a-1)
    (low : rk G (exceptions G W Q 3) < a-2) :
    ∃ B, Face G W b B ∧ a ≤ rk G (W \ B) := by
  by_contra! bad
  exact (not_lt_of_ge (tripleRank G bal hb bad f cap h small)) low

/-- The old strict threshold improves by an unbounded additive term.
The hypothesis is equivalent to n < (b+1)k + floor((a-2)/3) - 1
with the subtraction interpreted in the integers. -/
theorem winOfOrder (bal : a + b = rk G W + 1) (ha : 4 ≤ a) (hb : 1 ≤ b)
    (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (small : 3*W.card + 7 < 3*((b+1) * rk G W) + a) :
    ∃ B, Face G W b B ∧ a ≤ rk G (W \ B) := by
  by_contra! bad
  have tr := tripleOrder G bal ha hb bad f cap
  let d := W.card - (b+1)*rk G W
  have h : BoundedPairs G W (b+1) (d+2) := by
    intro D fd i hi j hj ne
    have := pairOrder G bal ha hb bad fd cap hi hj ne
    unfold d
    omega
  have r := tripleRank G bal hb bad f cap h (by unfold d; omega)
  have e := rankSmall G (rk G) (color_minimum G) (exceptions G W Q 3)
  omega

theorem splitOfOrder (bal : a + b = rk G W + 1) (ha : 4 ≤ a) (hb : 2 ≤ b)
    (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (small : 3*W.card + 7 < 3*((b+1) * rk G W) + a) :
    Split G W a b := by
  obtain ⟨D,⟨dw,cd,sd⟩,win⟩ := winOfOrder G bal ha (by omega) f cap small
  refine ⟨W \ D,sdiff_subset,win,?_⟩
  rw [Finset.sdiff_sdiff_eq_self dw,clRank G cd,sd]

/-- The three exceptional directions. A cell with two omissions
inside F is retained, along with all higher cells supported there. -/
noncomputable def deep (W Q F : Finset V) := by
  classical
  exact W.filter fun z => 2 ≤ (missing G Q z).card ∧ missing G Q z ⊆ F

omit [Fintype V] in
theorem deepMem : x ∈ deep G W Q S ↔ x ∈ W ∧ 2 ≤ (missing G Q x).card ∧ missing G Q x ⊆ S := by
  classical
  unfold deep
  exact mem_filter

/-- All the excess above the baseline can be spent in one triple
of directions. There are only three compulsory pair payments there. -/
theorem deepOrder (bal : a + b = rk G W + 1) (ha : 4 ≤ a) (hb : 1 ≤ b)
    (bad : Trapped G W a b) (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (sz : S.card = 3) :
    (b+1)*rk G W + (deep G W Q S).card ≤ W.card + 6 := by
  classical
  let L := (powersetCard 2 S).filter fun T => T ⊆ Q
  have pick : ∀ T ∈ L, ∃ R ⊆ cell G W Q T, R.card = 2 := by
    intro T ht
    obtain ⟨t,tq⟩ := mem_filter.mp ht
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp t).2
    exact exists_subset_card_eq (pairLower G bal ha cap bad f (tq (by simp)) (tq (by simp)) ne)
  choose! R rsub rsize using pick
  let U := L.biUnion R
  have bound : U.card ≤ 6 := by
    apply card_biUnion_le.trans
    apply le_trans (sum_le_sum (s := L) (g := fun _ => 2) (fun T ht => (rsize T ht).le))
    have lc : L.card ≤ 3 :=
      (card_filter_le _ _).trans (by rw [card_powersetCard,sz]; decide)
    rw [sum_const,smul_eq_mul]
    omega
  let E := deep G W Q S
  have sw : E ⊆ W := fun _ t => ((deepMem G).mp t).1
  have keep : ∀ T : Finset V, T.card < 2 ∨ ¬ T ⊆ S →
      cell G W Q T ⊆ cell G (W \ (E \ U)) Q T := by
    intro T n x h
    obtain ⟨xw,m⟩ := (cellMem G).mp h
    refine (cellMem G).mpr ⟨mem_sdiff.mpr ⟨xw,fun t => ?_⟩,m⟩
    obtain ⟨_,c,s⟩ := (deepMem G).mp (mem_sdiff.mp t).1
    rw [m] at c s
    exact n.elim (not_lt_of_ge c) (fun nn => nn s)
  have d : (b+1)*rk G W + (E \ U).card ≤ W.card := by
    apply discard G bal ha f (sdiff_subset.trans sw)
    · intro l lq
      exact (singleLower G bal hb cap bad f lq).trans
        (card_le_card (keep _ (Or.inl (by simp))))
    intro l lq t tq ne
    by_cases s : ({l,t} : Finset V) ⊆ S
    · have h : ({l,t} : Finset V) ∈ L := mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨s,card_pair ne⟩,insert_subset lq (singleton_subset_iff.mpr tq)⟩
      rw [← rsize _ h]
      apply card_le_card
      intro x hx
      obtain ⟨xw,m⟩ := (cellMem G).mp (rsub _ h hx)
      exact (cellMem G).mpr ⟨mem_sdiff.mpr ⟨xw,fun v =>
        (mem_sdiff.mp v).2 (mem_biUnion.mpr ⟨_,h,hx⟩)⟩,m⟩
    exact (pairLower G bal ha cap bad f lq tq ne).trans (card_le_card (keep _ (Or.inr s)))
  have t := card_sdiff_add_card_inter E U
  have c : (E ∩ U).card ≤ U.card := card_le_card inter_subset_right
  change (b+1)*rk G W + E.card ≤ _
  omega

/-- When two proposed i-points are adjacent, their common neighbours
cannot lie in the singleton direction which corrects one of them. -/
theorem noShared (h : BoundedPairs G W q p) (f : Face G W q Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ q)
    (big : ∀ D, Face G W q D → ∀ l ∈ D, 2*p < (cell G W D {l}).card)
    (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j) (hx : x ∈ cell G W Q {i,j})
    (oy : Owner G W Q i y) (e : G.Adj x y) (hv : v ∈ cell G W Q {j})
    (xv : G.Adj x v) : ¬ G.Adj y v := by
  intro yv
  exact fixedStable G h (swapFace G f jq hv) cap big (inReplace iq ij)
    (resolvePair G ij hx xv) (keepOwner G h f cap (big _ f) iq jq ij hv oy yv) e

/-- A conflict between different repairs creates a b-clique whose
extensions, plus its two new points, all cost depth in one triple. -/
theorem conflictCost (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (bad : Trapped G W a b) (h : BoundedPairs G W (b+1) p) (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (big : ∀ D, Face G W (b+1) D → ∀ l ∈ D, 2*p < (cell G W D {l}).card)
    (iq : i ∈ Q) (jq : j ∈ Q) (kq : k ∈ Q)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ox : Owner G W Q i x) (oy : Owner G W Q i y)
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
    · exact fixedStable G h f cap big iq vl ox xv.symm
    · exact noShared G h f cap big iq jq ij hx oy e vl xv yv
    exact noShared G h f cap big iq kq ik hy ox e.symm vl yv xv
  have dis : Disjoint (common G W A) {x,y} := by
    apply disjoint_left.mpr
    intro v hv t
    have n := (mem_sdiff.mp ((commonMem G).mp hv).1).2
    rw [mem_insert,mem_singleton] at t
    rcases t with rfl|rfl <;> exact n (by simp [A])
  have c := card_le_card (union_subset ext (insert_subset dx (singleton_subset_iff.mpr dy)))
  rw [card_union_of_disjoint dis,card_pair e.ne] at c
  exact (Nat.add_le_add_right deg 2).trans c

theorem ownerStableTwo (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (bad : Trapped G W a b) (h : BoundedPairs G W (b+1) p) (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1) (small : 2*p < a-1)
    (localBound : ∀ S ⊆ Q, S.card = 3 → (deep G W Q S).card < a-1+2)
    (iq : i ∈ Q) (ox : Owner G W Q i x) (oy : Owner G W Q i y) : ¬ G.Adj x y := by
  have big : ∀ D, Face G W (b+1) D → ∀ l ∈ D, 2*p < (cell G W D {l}).card :=
    fun _ fd _ ld => small.trans_le (singleLower G bal hb cap bad fd ld)
  intro e
  rcases (show Owner G W Q i x from ox) with hx|⟨j,jq,ij,hx,u,hu,xu⟩
  · exact fixedStable G h f cap big iq hx oy e
  rcases (show Owner G W Q i y from oy) with hy|⟨k,kq,ik,hy,v,hv,yv⟩
  · exact fixedStable G h f cap big iq hy ox e.symm
  by_cases jk : j = k
  · subst k
    obtain ⟨z,hz,xz,yz⟩ := meetCell G (S := cell G W Q {j}) (x := x) (y := y) (by
      have := along G h f cap iq jq ij hx hu xu
      have := along G h f cap iq jq ik hy hv yv
      have := big _ f j jq
      omega)
    exact noShared G h f cap big iq jq ij hx oy e hz xz yz
  have cost := conflictCost G bal hb bad h f cap big iq jq kq ij ik jk ox oy hx hy e
  exact (not_lt_of_ge cost) (localBound _ (insert_subset iq (insert_subset jq
    (singleton_subset_iff.mpr kq))) (by simp [ij,ik,jk]))

/-- A rank test at a single designated maximum clique. No order
assumption. The uniform pair bound is required also at changed cliques. -/
theorem winOfDeep (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (h : BoundedPairs G W (b+1) p) (small : 2*p < a-1)
    (localBound : ∀ S ⊆ Q, S.card = 3 → (deep G W Q S).card < a-1+2)
    (low : rk G (exceptions G W Q 3) < a-2) :
    ∃ B, Face G W b B ∧ a ≤ rk G (W \ B) := by
  by_contra! bad
  have r := colorByOwner G f (fun _ hi _ _ =>
    ownerStableTwo G bal hb bad h f cap small localBound hi)
  have s : uncovered G W Q ⊆ W := fun _ hx => ((uncoveredMem G).mp hx).1
  have e := runion G (W \ uncovered G W Q) (uncovered G W Q)
  rw [sdiff_union_of_subset s] at e
  have t := rmono G (tripleOnly G bal hb bad f cap h (by omega))
  omega

/-- Main P9 bound. In particular equality n=(b+1)k is included
for every a ≥ 6. The winning b-clique need not be a face of Q. -/
theorem winOfHalf (bal : a + b = rk G W + 1) (ha : 4 ≤ a) (hb : 1 ≤ b)
    (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (small : 2*W.card + 5 < 2*((b+1)*rk G W) + a) :
    ∃ B, Face G W b B ∧ a ≤ rk G (W \ B) := by
  by_contra! bad
  have tr := tripleOrder G bal ha hb bad f cap
  let d := W.card - (b+1)*rk G W
  have h : BoundedPairs G W (b+1) (d+2) := by
    intro D fd i hi j hj ne
    have := pairOrder G bal ha hb bad fd cap hi hj ne
    unfold d
    omega
  have loc : ∀ S ⊆ Q, S.card = 3 → (deep G W Q S).card < a-1+2 := by
    intro S _ sz
    have := deepOrder G bal ha hb bad f cap sz
    omega
  have r := rankSmall G (rk G) (color_minimum G) (exceptions G W Q 3)
  obtain ⟨D,fd,w⟩ := winOfDeep G bal hb f cap h (by unfold d;omega) loc (by omega)
  exact (not_lt_of_ge w) (bad D fd)

theorem splitOfHalf (bal : a + b = rk G W + 1) (ha : 4 ≤ a) (hb : 2 ≤ b)
    (f : Face G W (b+1) Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b+1)
    (small : 2*W.card + 5 < 2*((b+1)*rk G W) + a) :
    Split G W a b := by
  obtain ⟨D,⟨dw,cd,sd⟩,win⟩ := winOfHalf G bal ha (by omega) f cap small
  refine ⟨W \ D,sdiff_subset,win,?_⟩
  rw [Finset.sdiff_sdiff_eq_self dw,clRank G cd,sd]

end E628.Links
