import Partners

/- Erdős 628, P4. Rafael Jerônimo (@rafajero) with Codex.
   A two-replacement criterion. The colour interface comes from R2
   (@aptimass). See Partners.lean (P3) for the local palette argument.
   All results are auxiliary. -/
namespace E628.Escape
open Finset E628.Block E628.Partners OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W K B R Q T : Finset V} {a b : ℕ} {x y : V}

/-- In the complementary graph to a base of rank b-1, the critical
vertices are precisely the completions that fail to give a split. -/
theorem vertexLaw (bal : a + b = rk G W + 1) (kw : K ⊆ W)
    (xy : x ∈ W \ K) :
    rk G ((W \ K).erase x) < a ↔
    x ∈ completeAt G W K b ∧ rk G (W \ insert x K) < a := by
  have eq : (W \ K).erase x = W \ insert x K := by
    ext y; simp only [mem_erase,mem_sdiff,mem_insert]; tauto
  rw [eq]
  refine ⟨fun h => ⟨(completeMem G).mpr ⟨xy,?_⟩,h⟩,And.right⟩
  have d := runion G (insert x K) (W \ insert x K)
  rw [union_sdiff_of_subset (insert_subset (mem_sdiff.mp xy).1 kw)] at d
  omega

theorem complementRank (bal : a + b = rk G W + 1) (kw : K ⊆ W)
    (kr : rk G K + 1 = b) (xy : x ∈ W \ K)
    (lo : rk G (W \ insert x K) < a) : rk G (W \ K) = a := by
  have lb := runion G K (W \ K)
  rw [union_sdiff_of_subset kw] at lb
  have sm := OMA.R_Erdos628_erdos_628_R2_H2_R1.rankSmall G (rk G) (color_minimum G) {x}
  rw [card_singleton] at sm
  have u := runion G {x} (W \ insert x K)
  have eq : ({x} : Finset V) ∪ (W \ insert x K) = W \ K := by
    obtain ⟨xw,xk⟩ := mem_sdiff.mp xy
    ext y
    by_cases e : y = x
    · simp [e,xw,xk]
    simp [e]
  rw [eq] at u
  omega

/-- A property forced on a family of alternatives which are all unsuccessful. -/
def Rich (R : Finset V) (a : ℕ) : Prop :=
  ∀ x ∈ R, a - 1 ≤ (nb G R x).card ∧
    ∀ y ∈ R, y ≠ x → ∃ z ∈ nb G R x, ¬ G.Adj y z

def Thin (R : Finset V) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z

/-- This version needs no clique if a single colouring detects exactly
the legal completions. -/
theorem visibleRich (bal : a + b = rk G W + 1) (kw : K ⊆ W)
    {g : V → ℕ} (hg : Proper G K g) (size : (K.image g).card < b)
    (eq : sig G K (W \ K) g = R) (all : R ⊆ completeAt G W K b)
    (bad : ∀ z ∈ R, rk G (W \ insert z K) < a) : Rich G R a := by
  intro x xr
  have h := visibleNeighbors G bal kw (all xr) hg size (bad x xr)
  dsimp only at h
  rw [eq] at h
  refine ⟨h.1,fun y yr ne => h.2 y ?_⟩
  obtain ⟨yw,yk⟩ := mem_sdiff.mp ((completeMem G).mp (all yr)).1
  exact mem_sdiff.mpr ⟨yw,fun p => (mem_insert.mp p).elim ne yk⟩

omit [Fintype V] [DecidableEq V] in
theorem anotherNeighbor (ha : 3 ≤ a) (h : Rich G R a) (xr : x ∈ R) (y : V) :
    ∃ z ∈ R, G.Adj x z ∧ z ≠ y := by
  by_contra! no
  have sub : nb G R x ⊆ {y} := by
    intro z hz
    obtain ⟨zr,e⟩ := (nbMem G).mp hz
    exact mem_singleton.mpr (no z zr e)
  have c := card_le_card sub
  rw [card_singleton] at c
  have := (h _ xr).1
  omega

omit [Fintype V] [DecidableEq V] in
/-- For an edge xy, every other neighbour of x must have a neighbour
outside the two open neighbourhoods. -/
theorem outsideEdge (h : Rich G R a) (tr : Thin G R)
    (xr : x ∈ R) (yr : y ∈ R) {u : V} (ur : u ∈ R)
    (xu : G.Adj x u) (ne : u ≠ y) :
    ∃ z ∈ R, G.Adj u z ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z := by
  obtain ⟨z,hz,yz⟩ := (h u ur).2 _ yr ne.symm
  obtain ⟨zr,uz⟩ := (nbMem G).mp hz
  exact ⟨z,zr,uz,tr _ ur _ xr _ zr xu.symm uz,yz⟩

def charge (a : ℕ) := if 4 ≤ a then 2 else 1

omit [Fintype V] in
/-- Two vertices are forced off the ends' neighbourhoods as soon as
the minimum degree is three. At degree two a pentagon permits one. -/
theorem pairCost (ha : 3 ≤ a) (h : Rich G R a) (tr : Thin G R)
    (xr : x ∈ R) (yr : y ∈ R) (_e : G.Adj x y)
    (catchAll : ∀ z ∈ R, ¬ G.Adj x z → ¬ G.Adj y z → z ∈ T) :
    charge a ≤ T.card := by
  obtain ⟨u,ur,xu,ne⟩ := anotherNeighbor G ha h xr y
  obtain ⟨z,zr,uz,xz,yz⟩ := outsideEdge G h tr xr yr ur xu ne
  have zt := catchAll z zr xz yz
  have pos := card_pos.mpr (show T.Nonempty from ⟨z,zt⟩)
  unfold charge
  split
  · by_contra! small
    have uniq : ∀ w ∈ T, w = z :=
      fun w wt => card_le_one.mp (by omega : T.card ≤ 1) w wt z zt
    have sub : nb G R u ⊆ {x,z} := by
      intro w hw
      obtain ⟨wr,uw⟩ := (nbMem G).mp hw
      by_cases wx : w = x
      · exact mem_insert.mpr (Or.inl wx)
      have xw := tr _ ur _ xr _ wr xu.symm uw
      by_cases yw : G.Adj y w
      · obtain ⟨v,vr,wv,yv,xv⟩ := outsideEdge G h tr yr xr wr yw wx
        have vz := uniq v (catchAll v vr xv yv)
        exact False.elim (tr _ ur _ wr _ zr uw uz (vz ▸ wv))
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr (uniq w (catchAll w wr xw yw))))
    have c := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_singleton] at c
    have := (h _ ur).1
    omega
  · exact pos

/-- The profile includes x itself if x belongs to Q. -/
noncomputable def missing (Q : Finset V) (x : V) : Finset V := by
  classical
  exact Q.filter fun y => ¬ G.Adj x y

omit [Fintype V] [DecidableEq V] in
theorem missMem : y ∈ missing G Q x ↔ y ∈ Q ∧ ¬ G.Adj x y := by
  classical
  unfold missing
  exact mem_filter

/-- Only the single and double omissions are counted. -/
def cost (a b : ℕ) := (b+1) * (a-1) + (b+1).choose 2 * charge a

omit [Fintype V] in
theorem countProfiles (size : Q.card = b + 1)
    (one : ∀ i ∈ Q, a - 1 ≤ (W.filter fun x => missing G Q x = {i}).card)
    (two : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j →
      charge a ≤ (W.filter fun x => missing G Q x = {i,j}).card) :
    cost a b ≤ W.card := by
  let L := powersetCard 1 Q
  let H := powersetCard 2 Q
  let f := fun T => (W.filter fun x => missing G Q x = T).card
  have c : Disjoint L H := by
    refine disjoint_left.mpr fun T ht hu => ?_
    have h1 := (mem_powersetCard.mp ht).2
    have h2 := (mem_powersetCard.mp hu).2
    omega
  have d1 : ∑ _ ∈ L, (a-1) ≤ ∑ T ∈ L, f T := by
    apply sum_le_sum
    intro T ht
    obtain ⟨tq,sz⟩ := mem_powersetCard.mp ht
    obtain ⟨i,rfl⟩ := card_eq_one.mp sz
    exact one i (tq (mem_singleton_self i))
  have d2 : ∑ _ ∈ H, charge a ≤ ∑ T ∈ H, f T := by
    apply sum_le_sum
    intro T ht
    obtain ⟨tq,sz⟩ := mem_powersetCard.mp ht
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp sz
    exact two i (tq (by simp)) j (tq (by simp)) ne
  have lower := Nat.add_le_add d1 d2
  rw [← sum_union c] at lower
  simp only [sum_const,smul_eq_mul,L,H,card_powersetCard,size,Nat.choose_one_right] at lower
  refine lower.trans ?_
  unfold f
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

theorem cliqueAdd (ck : G.IsClique (K : Set V)) (hx : x ∈ common G W K) :
    G.IsClique (↑(insert x K) : Set V) := by
  rw [coe_insert]
  exact ck.insert (fun y hy _ => ((commonMem G).mp hx).2 y hy)

theorem noTriangle (kw : K ⊆ W) (ck : G.IsClique (K : Set V))
    (sz : K.card + 1 = b)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b + 1) :
    Thin G (common G W K) := by
  intro x xr y yr z zr xy xz yz
  obtain ⟨xw,xk⟩ := mem_sdiff.mp ((commonMem G).mp xr).1
  obtain ⟨yw,yk⟩ := mem_sdiff.mp ((commonMem G).mp yr).1
  obtain ⟨zw,zk⟩ := mem_sdiff.mp ((commonMem G).mp zr).1
  have vy : y ∉ insert x K := fun h => (mem_insert.mp h).elim xy.ne.symm yk
  have vz : z ∉ insert y (insert x K) := fun h =>
    (mem_insert.mp h).elim yz.ne.symm (fun j => (mem_insert.mp j).elim xz.ne.symm zk)
  have y' : y ∈ common G W (insert x K) := by
    apply (commonMem G).mpr
    refine ⟨mem_sdiff.mpr ⟨yw,vy⟩,?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl|wk
    · exact xy.symm
    exact ((commonMem G).mp yr).2 _ wk
  have z' : z ∈ common G W (insert y (insert x K)) := by
    apply (commonMem G).mpr
    refine ⟨mem_sdiff.mpr ⟨zw,vz⟩,?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl|h
    · exact yz.symm
    rcases mem_insert.mp h with rfl|wk
    · exact xz.symm
    exact ((commonMem G).mp zr).2 _ wk
  have ub := cap _ (insert_subset zw (insert_subset yw (insert_subset xw kw)))
    (cliqueAdd G (cliqueAdd G (cliqueAdd G ck xr) y') z')
  rw [card_insert_of_notMem vz,card_insert_of_notMem vy,card_insert_of_notMem xk] at ub
  omega

theorem commonRich (bal : a + b = rk G W + 1)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (sz : K.card + 1 = b)
    (bad : ∀ z ∈ common G W K, rk G (W \ insert z K) < a) :
    Rich G (common G W K) a := by
  obtain ⟨g,hg,eq⟩ := (color_minimum G K).1
  change (K.image g).card = rk G K at eq
  rw [clRank G ck] at eq
  have p : Proper G K g := hg
  obtain ⟨er,sub⟩ := cliquePalette G (W := W) ck sz p
  exact visibleRich G bal kw p (by omega) er sub bad

/-- The two deleted vertices are in the common neighbourhood. -/
theorem reinsert (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (xi : x ∈ Q) (xt : x ∈ T) : x ∈ common G W (Q \ T) := by
  apply (commonMem G).mpr
  refine ⟨mem_sdiff.mpr ⟨qw xi,fun h => (mem_sdiff.mp h).2 xt⟩,?_⟩
  exact fun v hv => cq xi (mem_sdiff.mp hv).1 (fun e => (mem_sdiff.mp hv).2 (e ▸ xt))

theorem profileOf (ha : T ⊆ Q) (xr : x ∈ common G W (Q \ T))
    (miss : ∀ i ∈ T, ¬ G.Adj i x) : missing G Q x = T := by
  ext y
  rw [missMem]
  exact ⟨fun ⟨yq,no⟩ => by
    by_contra yt
    exact no (((commonMem G).mp xr).2 y (mem_sdiff.mpr ⟨yq,yt⟩)),
    fun yt => ⟨ha yt,fun e => miss y yt e.symm⟩⟩

/-- Failure for a b-clique forces at least a-1 extensions to (b+1)-cliques. -/
theorem faceDegree (bal : a + b = rk G W + 1) (hb : 1 ≤ b)
    (bw : B ⊆ W) (cb : G.IsClique (B : Set V)) (size : B.card = b)
    (low : rk G (W \ B) < a) : a - 1 ≤ (common G W B).card := by
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < B.card by omega)
  let K := B.erase t
  have ksub : K ⊆ B := erase_subset _ _
  have ck : G.IsClique (K : Set V) := fun _ hu _ hv e => cb (ksub hu) (ksub hv) e
  have kt : insert t K = B := insert_erase ht
  have sz' : K.card + 1 = b := by
    have eq := card_insert_of_notMem (notMem_erase t B)
    change (insert t K).card = K.card + 1 at eq
    rw [kt,size] at eq
    exact eq.symm
  have tr : t ∈ common G W K := (commonMem G).mpr
    ⟨mem_sdiff.mpr ⟨bw ht,notMem_erase _ _⟩,fun y hy => cb ht (ksub hy) (mem_erase.mp hy).1.symm⟩
  obtain ⟨g,hg,eq⟩ := (color_minimum G K).1
  change (K.image g).card = rk G K at eq
  rw [clRank G ck] at eq
  have p : Proper G K g := hg
  obtain ⟨er,sub⟩ := cliquePalette G (W := W) ck sz' p
  have l : rk G (W \ insert t K) < a := by rw [kt]; exact low
  have dn := (visibleNeighbors G bal (ksub.trans bw) (sub tr) p (by omega) l).1
  rw [er] at dn
  apply dn.trans
  apply card_le_card
  intro v hv
  obtain ⟨vr,tv⟩ := (nbMem G).mp hv
  obtain ⟨vw,vk⟩ := mem_sdiff.mp ((commonMem G).mp vr).1
  have vb : v ∉ B := fun h => (mem_insert.mp (kt.symm ▸ h : v ∈ insert t K)).elim tv.ne.symm vk
  have d : v ∈ common G W B := by
    apply (commonMem G).mpr
    refine ⟨mem_sdiff.mpr ⟨vw,vb⟩,fun y hy => ?_⟩
    rw [← kt] at hy
    rcases mem_insert.mp hy with rfl|yk
    · exact tv.symm
    exact ((commonMem G).mp vr).2 y yk
  exact d

theorem singleCost (hb : 1 ≤ b) (bal : a + b = rk G W + 1)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V)) (sz : Q.card = b + 1)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b + 1)
    (xq : x ∈ Q) (low : rk G (W \ (Q.erase x)) < a) :
    a - 1 ≤ (W.filter fun v => missing G Q v = {x}).card := by
  let B := Q.erase x
  have bw := (erase_subset x Q).trans qw
  have cb : G.IsClique (B : Set V) := fun _ hu _ hv ne =>
    cq (mem_erase.mp hu).2 (mem_erase.mp hv).2 ne
  have size : B.card = b := by simp [B,card_erase_of_mem xq,sz]
  apply (faceDegree G bal hb bw cb size low).trans
  apply card_le_card
  intro v d
  obtain ⟨vw,vb⟩ := mem_sdiff.mp ((commonMem G).mp d).1
  have miss : ¬ G.Adj x v := by
    intro e
    have vq : v ∉ Q := fun h => vb (mem_erase.mpr ⟨e.ne.symm,h⟩)
    have vc : v ∈ common G W Q := by
      apply (commonMem G).mpr
      refine ⟨mem_sdiff.mpr ⟨vw,vq⟩,fun y hy => ?_⟩
      by_cases yx : y = x
      · exact yx.symm ▸ e.symm
      exact ((commonMem G).mp d).2 y (mem_erase.mpr ⟨yx,hy⟩)
    have c := cap _ (insert_subset vw qw) (cliqueAdd G cq vc)
    rw [card_insert_of_notMem vq,sz] at c
    omega
  have d' : v ∈ common G W (Q \ {x}) := by simpa [sdiff_singleton_eq_erase] using d
  exact mem_filter.mpr ⟨vw,profileOf G (singleton_subset_iff.mpr xq) d'
    (fun i hi => (mem_singleton.mp hi).symm ▸ miss)⟩

/-- A move between sets of equal order allows staying in place. -/
def Step (b : ℕ) (B C : Finset V) := ∃ S : Finset V, B ⊆ S ∧ C ⊆ S ∧ S.card ≤ b+1

def Face (W : Finset V) (b : ℕ) (B : Finset V) : Prop :=
  B ⊆ W ∧ G.IsClique (B : Set V) ∧ B.card = b

def TwoSteps (W B : Finset V) (a b : ℕ) : Prop :=
  ∃ C D, Face G W b C ∧ Face G W b D ∧ Step b B C ∧ Step b C D ∧ a ≤ rk G (W \ D)

omit [Fintype V] in
theorem faceErase (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V))
    (size : Q.card = b + 1) (xq : x ∈ Q) : Face G W b (Q.erase x) := by
  exact ⟨(erase_subset _ _).trans qw,fun _ hu _ hv ne =>
    cq (mem_erase.mp hu).2 (mem_erase.mp hv).2 ne,by simp [card_erase_of_mem xq,size]⟩

/-- If the face without x and all its one-step alternatives fail,
each pair of omissions has a separate cost. -/
theorem doubleCost (bal : a + b = rk G W + 1) (ha : 3 ≤ a)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V)) (sz : Q.card = b + 1)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b + 1)
    (xq : x ∈ Q) (yq : y ∈ Q) (ne : x ≠ y)
    (fail : ∀ D, Face G W b D → Step b (Q.erase x) D → rk G (W \ D) < a) :
    charge a ≤ (W.filter fun v => missing G Q v = {x,y}).card := by
  let K := Q \ {x,y}
  have pq : ({x,y} : Finset V) ⊆ Q := insert_subset xq (singleton_subset_iff.mpr yq)
  have sk : K.card + 1 = b := by
    have t := card_sdiff_add_card_eq_card pq
    rw [card_pair ne,sz] at t
    change K.card + 2 = b + 1 at t
    omega
  have kq : K ⊆ Q := sdiff_subset
  have kw := kq.trans qw
  have ck : G.IsClique (K : Set V) := fun _ hu _ hv d => cq (kq hu) (kq hv) d
  have xr : x ∈ common G W K := reinsert G qw cq xq (by simp)
  have yr : y ∈ common G W K := reinsert G qw cq yq (by simp)
  have f : ∀ z ∈ common G W K, Face G W b (insert z K) := by
    intro z hz
    obtain ⟨zw,zk⟩ := mem_sdiff.mp ((commonMem G).mp hz).1
    exact ⟨insert_subset zw kw,cliqueAdd G ck hz,by rw [card_insert_of_notMem zk,sk]⟩
  have rich : Rich G (common G W K) a := by
    apply commonRich G bal kw ck sk
    intro z hz
    apply fail _ (f _ hz)
    have ke : K ⊆ Q.erase x := by
      intro u uk
      exact mem_erase.mpr ⟨fun eq => (mem_sdiff.mp uk).2 (mem_insert.mpr (Or.inl eq)),kq uk⟩
    refine ⟨insert z (Q.erase x),subset_insert _ _,insert_subset (mem_insert_self _ _)
      (subset_trans ke (subset_insert _ _)),?_⟩
    exact (card_insert_le _ _).trans (by rw [(faceErase G qw cq sz xq).2.2])
  refine pairCost G ha rich (noTriangle G kw ck sk cap) xr yr (cq xq yq ne) ?_
  intro z zr xz yz
  apply mem_filter.mpr
  refine ⟨(mem_sdiff.mp ((commonMem G).mp zr).1).1,profileOf G pq zr ?_⟩
  intro i hi
  rcases mem_insert.mp hi with rfl|h
  · exact xz
  rw [mem_singleton.mp h]
  exact yz

/-- Local order obstruction. Only alternatives adjacent to faces of Q
have to fail. No assumptions on the rest of the exchange graph. -/
theorem trappedOrder (bal : a + b = rk G W + 1) (ha : 3 ≤ a) (hb : 1 ≤ b)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V)) (sz : Q.card = b + 1)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b + 1)
    (fail : ∀ C ⊆ Q, Face G W b C → ∀ D, Face G W b D → Step b C D → rk G (W \ D) < a) :
    cost a b ≤ W.card := by
  refine countProfiles G sz ?_ (fun i hx _ hy ne => doubleCost G bal ha qw cq sz cap hx hy ne
    (fail _ (erase_subset i Q) (faceErase G qw cq sz hx)))
  intro i hi
  have f := faceErase G qw cq sz hi
  exact singleCost G hb bal qw cq sz cap hi (fail _ (erase_subset i Q) f _ f
    ⟨Q,erase_subset _ _,erase_subset _ _,sz.le⟩)

omit [Fintype V] [DecidableEq V] in
/-- When a ≥ 4 the threshold is (b+1)χ(W). -/
theorem costEq (bal : a + b = rk G W + 1) (ha : 4 ≤ a) : cost a b = (b+1) * rk G W := by
  have eq : (b+1).choose 2 * 2 = (b+1) * b := by
    have h := Nat.add_one_mul_choose_eq b 1
    rw [Nat.choose_one_right] at h
    exact h.symm
  unfold cost charge
  rw [if_pos ha,eq,← Nat.mul_add,show a - 1 + b = rk G W by omega]

/-- Start at any b-clique, not just some favourable component.
For a=2 a failed clique would extend past the clique gap. -/
theorem escapeTwo (bal : a + b = rk G W + 1) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (start : Face G W b B)
    (gap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card < rk G W)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b + 1)
    (small : W.card < cost a b) :
    TwoSteps G W B a b := by
  have st : Step b B B := ⟨B,Subset.rfl,Subset.rfl,by rw [start.2.2]; omega⟩
  by_contra no
  have low : rk G (W \ B) < a :=
    lt_of_not_ge fun h => no ⟨B,B,start,start,st,st,h⟩
  have h := faceDegree G bal (by omega) start.1 start.2.1 start.2.2 low
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (common G W B).card by omega)
  obtain ⟨xw,xb⟩ := mem_sdiff.mp ((commonMem G).mp hx).1
  have qw := insert_subset xw start.1
  have cq := cliqueAdd G start.2.1 hx
  have sz : (insert x B).card = b+1 := by rw [card_insert_of_notMem xb,start.2.2]
  have ub := gap _ qw cq
  apply (not_le.mpr small)
  apply trappedOrder G bal (by omega) (by omega) qw cq sz cap
  intro C cQ fc D fd move
  exact lt_of_not_ge fun win => no ⟨C,D,fc,fd,⟨_,subset_insert x B,cQ,sz.le⟩,move,win⟩

theorem splitFromTwo (path : TwoSteps G W B a b) : Split G W a b := by
  obtain ⟨_,D,_,⟨dw,cd,sd⟩,_,_,win⟩ := path
  refine ⟨W \ D,sdiff_subset,win,?_⟩
  rw [Finset.sdiff_sdiff_eq_self dw,clRank G cd,sd]

theorem shortCliqueRange (bal : a + b = rk G W + 1) (ha : 4 ≤ a) (hb : 2 ≤ b)
    (start : Face G W b B)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b + 1)
    (small : W.card < (b+1) * rk G W) :
    TwoSteps G W B a b ∧ Split G W a b := by
  have e := escapeTwo G bal (by omega) hb start (fun D dw cd => by
    have := cap D dw cd
    omega) cap (by rw [costEq G bal ha]; exact small)
  exact ⟨e,splitFromTwo G e⟩

/-- Write X for W minus B. At each independent colour class I of X,
the vertices of B whose only neighbour in I is x form a clique with x. -/
noncomputable def privateAt (B I : Finset V) (x : V) : Finset V := by
  classical
  exact B.filter fun t => G.Adj t x ∧ ∀ y ∈ I, G.Adj t y → y = x

theorem privateMem : y ∈ privateAt G B R x ↔
    y ∈ B ∧ G.Adj y x ∧ ∀ z ∈ R, G.Adj y z → z = x := by
  classical
  unfold privateAt
  exact mem_filter

theorem privateClique (bal : a + b = rk G W + 1)
    (mn : LeastCore G W B b) (cl : Class G (W \ B) R a) (_xr : x ∈ R) :
    G.IsClique (↑(insert x (privateAt G B R x)) : Set V) := by
  have c : G.IsClique (privateAt G B R x : Set V) := by
    intro u hu v hv ne
    obtain ⟨ub,_,pu⟩ := (privateMem G).mp hu
    obtain ⟨vb,_,pv⟩ := (privateMem G).mp hv
    by_contra anti
    have su : Stable G {u,v} := by
      intro i hi j hj
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact (fun h => h.ne rfl)
      · exact anti
      · exact (fun e => anti e.symm)
      · exact (fun h => h.ne rfl)
    obtain ⟨lb,_⟩ := poolBound G bal mn cl (insert_subset ub (singleton_subset_iff.mpr vb)) su
    have sub : pool G R B {u,v} b ⊆ {x} := by
      intro z hz
      obtain ⟨zr,⟨i,h,e⟩,_⟩ := (poolMem G).mp hz
      simp only [mem_insert,mem_singleton] at h
      apply mem_singleton.mpr
      rcases h with rfl|rfl
      · exact pu _ zr e.symm
      exact pv _ zr e.symm
    have d := lb.trans (card_le_card sub)
    rw [card_pair ne,card_singleton] at d
    omega
  rw [coe_insert]
  exact c.insert (fun y hy _ => ((privateMem G).mp hy).2.1.symm)

theorem privateBound (bal : a + b = rk G W + 1)
    (mn : LeastCore G W B b) (cl : Class G (W \ B) R a) (xr : x ∈ R)
    {w : ℕ} (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ w) :
    (privateAt G B R x).card + 1 ≤ w := by
  have p := privateClique G bal mn cl xr
  have sub : privateAt G B R x ⊆ B := fun _ h => ((privateMem G).mp h).1
  have q := mem_sdiff.mp (cl.1 xr)
  have h := cap _ (insert_subset q.1 (sub.trans mn.1)) p
  rw [card_insert_of_notMem (fun m => q.2 (sub m))] at h
  exact h

/-- Directions in B along which there is no legal one-point replacement. -/
noncomputable def frozen (W B : Finset V) (b : ℕ) : Finset V := by
  classical
  exact B.filter fun t => ∀ y ∈ W \ B, rk G (insert y (B.erase t)) < b

theorem frozenMem : x ∈ frozen G W B b ↔
    x ∈ B ∧ ∀ y ∈ W \ B, rk G (insert y (B.erase x)) < b := by
  classical
  unfold frozen
  exact mem_filter

def Direct (W B : Finset V) (a b : ℕ) :=
  ∃ t ∈ B, ∃ y ∈ W \ B, b ≤ rk G (insert y (B.erase t)) ∧
    a ≤ rk G (W \ insert y (B.erase t))

omit [DecidableEq V] in
theorem lowStable (lo : rk G R < 2) : Stable G R := by
  obtain ⟨f,hf,eq⟩ := (color_minimum G R).1
  change (R.image f).card = rk G R at eq
  intro u hu v hv e
  exact hf _ hu _ hv e (card_le_one.mp (by omega : (R.image f).card ≤ 1)
    _ (mem_image_of_mem _ hu) _ (mem_image_of_mem _ hv))

theorem twoClass (lo : rk G (W \ B) < 2) : Class G (W \ B) (W \ B) 2 := by
  refine ⟨Subset.rfl,lowStable G lo,?_⟩
  rw [Finset.sdiff_self]
  have h := OMA.R_Erdos628_erdos_628_R2_H2_R1.rankSmall G (rk G) (color_minimum G) ∅
  rw [card_empty] at h
  omega

theorem mobilePrivate (bw : B ⊆ W) (fail : ¬ Direct G W B 2 b) (hx : x ∈ W \ B) :
    nb G B x \ frozen G W B b ⊆ privateAt G B (W \ B) x := by
  intro t ht
  obtain ⟨tn,mob⟩ := mem_sdiff.mp ht
  obtain ⟨tb,e⟩ := (nbMem G).mp tn
  rw [frozenMem] at mob
  have ex : ¬ ∀ y ∈ W \ B, rk G (insert y (B.erase t)) < b := fun h => mob ⟨tb,h⟩
  push Not at ex
  obtain ⟨z,zx,hi⟩ := ex
  have lo : rk G (W \ insert z (B.erase t)) < 2 :=
    lt_of_not_ge (fun h => fail ⟨t,tb,z,zx,hi,h⟩)
  have tw := bw tb
  have forced : ∀ y ∈ W \ B, G.Adj t y → y = z := by
    intro y hy ty
    by_contra yz
    have tz : t ≠ z := fun p => (mem_sdiff.mp zx).2 (p ▸ tb)
    have t' : t ∈ W \ insert z (B.erase t) := mem_sdiff.mpr ⟨tw,by simp [tz]⟩
    have y' : y ∈ W \ insert z (B.erase t) := mem_sdiff.mpr
      ⟨(mem_sdiff.mp hy).1,fun p => (mem_insert.mp p).elim yz
        (fun m => (mem_sdiff.mp hy).2 (mem_erase.mp m).2)⟩
    exact lowStable G lo t t' y y' ty
  exact (privateMem G).mpr ⟨tb,e.symm,fun y hy ty =>
    (forced _ hy ty).trans (forced _ hx e.symm).symm⟩

/-- In the a=2 case every outside vertex must see many frozen
directions if neither B nor any one-point replacement succeeds. -/
theorem frozenQuota (bal : 2 + b = rk G W + 1) (mn : LeastCore G W B b)
    (lo : rk G (W \ B) < 2) (fail : ¬ Direct G W B 2 b)
    {w : ℕ} (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ w)
    (hx : x ∈ W \ B) :
    (nb G B x).card + 1 ≤ w + (nb G (frozen G W B b) x).card := by
  have d := privateBound G bal mn (twoClass G lo) hx cap
  have sub : nb G B x ⊆ privateAt G B (W \ B) x ∪ nb G (frozen G W B b) x := by
    intro t ht
    by_cases h : t ∈ frozen G W B b
    · exact mem_union_right _ ((nbMem G).mpr ⟨h,((nbMem G).mp ht).2⟩)
    exact mem_union_left _ (mobilePrivate G mn.1 fail hx (mem_sdiff.mpr ⟨ht,h⟩))
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

theorem criticalQuota (bal : 2 + b = rk G W + 1) (mn : LeastCore G W B b)
    (lo : rk G (W \ B) < 2) (fail : ¬ Direct G W B 2 b)
    (crit : Critical G W (rk G W))
    {w : ℕ} (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ w)
    (hx : x ∈ W \ B) :
    rk G W ≤ w + (nb G (frozen G W B b) x).card := by
  have sub : nb G W x ⊆ nb G B x := by
    intro y hy
    obtain ⟨yw,e⟩ := (nbMem G).mp hy
    exact (nbMem G).mpr ⟨by
      by_contra yb
      exact lowStable G lo x hx y (mem_sdiff.mpr ⟨yw,yb⟩) e,e⟩
  exact (minDegree G crit (mem_sdiff.mp hx).1).trans
    ((Nat.add_le_add_right (card_le_card sub) 1).trans (frozenQuota G bal mn lo fail cap hx))

omit [Fintype V] in
theorem directSplit (bw : B ⊆ W) (move : Direct G W B a b) : Split G W a b := by
  obtain ⟨t,_,y,hy,hi,win⟩ := move
  have sub := insert_subset (mem_sdiff.mp hy).1 ((erase_subset t B).trans bw)
  exact ⟨_,sdiff_subset,win,by rw [Finset.sdiff_sdiff_eq_self sub];exact hi⟩

theorem escapeOfQuota (bal : 2 + b = rk G W + 1) (mn : LeastCore G W B b)
    (lo : rk G (W \ B) < 2) (crit : Critical G W (rk G W))
    {w : ℕ} (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ w)
    (hx : x ∈ W \ B) (few : w + (nb G (frozen G W B b) x).card < rk G W) :
    Direct G W B 2 b ∧ Split G W 2 b := by
  have e : Direct G W B 2 b := by
    by_contra fail
    exact (not_le.mpr few) (criticalQuota G bal mn lo fail crit cap hx)
  exact ⟨e,directSplit G mn.1 e⟩

/-- Every neighbour of x lies in B if X=W minus B is independent. -/
theorem fromOutside (bw : B ⊆ W) (lo : rk G (W \ B) < 2)
    (hx : x ∈ W \ B) : common G W {x} = nb G B x := by
  ext y
  rw [commonMem,nbMem]
  obtain ⟨xw,xb⟩ := mem_sdiff.mp hx
  constructor
  · rintro ⟨m,h⟩
    have e := h x (mem_singleton_self _)
    exact ⟨by
      by_contra yb
      exact lowStable G lo x hx y (mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,yb⟩) e.symm,e.symm⟩
  rintro ⟨yb,e⟩
  exact ⟨mem_sdiff.mpr ⟨bw yb,fun p => e.ne (mem_singleton.mp p).symm⟩,
    fun z hz => (mem_singleton.mp hz).symm ▸ e.symm⟩

omit [Fintype V] in
theorem noMove (mn : LeastCore G W B b) (no : ¬ Split G W 2 b) :
    ¬ Direct G W B 2 b := fun d => no (directSplit G mn.1 d)

/-- Covering the edges between frozen neighbours of a fixed x still
requires at least k-w vertices in a counterexample. -/
theorem frozenCover (bal : 2 + b = rk G W + 1) (hb : 2 ≤ b) (mn : LeastCore G W B b)
    (no : ¬ Split G W 2 b) (crit : Critical G W (rk G W))
    {w : ℕ} (hw : w < rk G W)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ w)
    (hx : x ∈ W \ B)
    (cover : Stable G (nb G (frozen G W B b) x \ T)) :
    rk G W ≤ w + T.card := by
  classical
  have lo := lowOutside G no mn.1 mn.2.1
  have cl := twoClass G lo
  have p := privateBound G bal mn cl hx cap
  have eq := fromOutside G mn.1 lo hx
  have gap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card < rk G W :=
    fun D dw cd => (cap D dw cd).trans_lt hw
  let S := privateAt G B (W \ B) x ∪ T
  have st : Stable G (common G W {x} \ S) := by
    rw [eq]
    have sub : nb G B x \ S ⊆ nb G (frozen G W B b) x \ T := by
      intro z hz
      obtain ⟨n,out⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨(nbMem G).mpr ⟨?_,((nbMem G).mp n).2⟩,fun u => out (mem_union_right _ u)⟩
      by_contra nf
      exact out (mem_union_left _ (mobilePrivate G mn.1 (noMove G mn no) hx (mem_sdiff.mpr ⟨n,nf⟩)))
    exact fun u hu v hv => cover _ (sub hu) _ (sub hv)
  have xw := (mem_sdiff.mp hx).1
  have one : G.IsClique (↑({x} : Finset V) : Set V) :=
    fun u hu v hv ne => False.elim (ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm))
  have ext : (common G W {x}).Nonempty := by
    have deg := minDegree G crit xw
    have sub : nb G W x ⊆ common G W {x} := by
      intro y hy
      obtain ⟨yw,e⟩ := (nbMem G).mp hy
      exact (commonMem G).mpr ⟨mem_sdiff.mpr ⟨yw,fun h => e.ne.symm (mem_singleton.mp h)⟩,
        fun z hz => (mem_singleton.mp hz).symm ▸ e.symm⟩
    have d := card_le_card sub
    apply card_pos.mp
    omega
  by_contra! small
  have sz : S.card < b := by
    have h : S.card ≤ (privateAt G B (W \ B) x).card + T.card := card_union_le _ _
    omega
  obtain ⟨z,hz,hi,win⟩ := cliqueCoverStep G (show b + 2 = rk G W + 1 by omega)
    hb gap (singleton_subset_iff.mpr xw) one (by simp) ext st sz
  exact no ⟨_,insert_subset (mem_sdiff.mp ((commonMem G).mp hz).1).1
    (singleton_subset_iff.mpr xw),hi.ge,win⟩

/-- Stronger than the minimum-degree quota, using two adjacent
vertices as the new shore. -/
theorem manyFrozen (bal : 2 + b = rk G W + 1) (hb : 2 ≤ b) (mn : LeastCore G W B b)
    (no : ¬ Split G W 2 b) (crit : Critical G W (rk G W))
    {w : ℕ} (hw : w < rk G W) (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ w)
    (hx : x ∈ W \ B) :
    rk G W + 2 ≤ w + (nb G (frozen G W B b) x).card := by
  have lo := lowOutside G no mn.1 mn.2.1
  have eq := fromOutside G mn.1 lo hx
  have gap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card < rk G W :=
    fun D dw cd => (cap D dw cd).trans_lt hw
  have xw := (mem_sdiff.mp hx).1
  have one : G.IsClique (↑({x} : Finset V) : Set V) :=
    fun u hu v hv ne => False.elim (ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm))
  have ext : (common G W {x}).Nonempty := by
    have deg := minDegree G crit xw
    have sub : nb G W x ⊆ common G W {x} := by
      intro y hy
      obtain ⟨yw,e⟩ := (nbMem G).mp hy
      exact (commonMem G).mpr ⟨mem_sdiff.mpr ⟨yw,fun h => e.ne.symm (mem_singleton.mp h)⟩,
        fun z hz => (mem_singleton.mp hz).symm ▸ e.symm⟩
    have d := card_le_card sub
    apply card_pos.mp
    omega
  have d := frozenQuota G bal mn lo (noMove G mn no) cap hx
  by_contra! small
  have sz : (common G W {x}).card ≤ b+1 := by rw [eq];omega
  obtain ⟨z,hz,hi,win⟩ := cliqueStep G (show b + 2 = rk G W + 1 by omega)
    hb gap (singleton_subset_iff.mpr xw) one (by simp) ext sz
  exact no ⟨_,insert_subset (mem_sdiff.mp ((commonMem G).mp hz).1).1
    (singleton_subset_iff.mpr xw),hi.ge,win⟩

/-- Every neighbour of x has k-w common neighbours with x that
are frozen, including when the given neighbour is itself frozen. -/
theorem frozenDegree (bal : 2 + b = rk G W + 1) (mn : LeastCore G W B b)
    (no : ¬ Split G W 2 b)
    {w : ℕ} (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ w)
    (hx : x ∈ W \ B) (hy : y ∈ nb G B x) :
    rk G W ≤ w + (nb G (nb G (frozen G W B b) x) y).card := by
  have lo := lowOutside G no mn.1 mn.2.1
  obtain ⟨yb,xy⟩ := (nbMem G).mp hy
  have xw := (mem_sdiff.mp hx).1
  have cl : G.IsClique (↑({x,y} : Finset V) : Set V) := by
    rw [coe_insert,coe_singleton]
    exact (G.isClique_singleton y).insert (by simpa using fun (_ : x ≠ y) => xy)
  have l : rk G (W \ {x,y}) < b :=
    lt_of_not_ge fun h => no ⟨_,insert_subset xw (singleton_subset_iff.mpr (mn.1 yb)),
      by rw [clRank G cl,card_pair xy.ne],h⟩
  have deg := faceDegree G (show b + 2 = rk G W + 1 by omega) (by decide)
    (insert_subset xw (singleton_subset_iff.mpr (mn.1 yb))) cl (card_pair xy.ne) l
  let P := privateAt G B (W \ B) x
  let D := nb G P y
  have dp : D ⊆ P := fun _ h => ((nbMem G).mp h).1
  have pb : P ⊆ B := fun _ h => ((privateMem G).mp h).1
  have small : D.card + 2 ≤ w := by
    have pc := privateClique G bal mn (twoClass G lo) hx
    have cc : G.IsClique (↑(insert x D) : Set V) := by
      have s : insert x D ⊆ insert x P := insert_subset_insert x dp
      exact fun _ h _ j n => pc (s h) (s j) n
    have big : G.IsClique (↑(insert y (insert x D)) : Set V) := by
      rw [coe_insert]
      apply cc.insert
      intro u hu _
      rcases mem_insert.mp hu with rfl|ud
      · exact xy.symm
      exact ((nbMem G).mp ud).2
    have c := cap _ (insert_subset (mn.1 yb) (insert_subset xw ((dp.trans pb).trans mn.1))) big
    have yd : y ∉ insert x D := fun h => (mem_insert.mp h).elim xy.ne.symm
      (fun m => ((nbMem G).mp m).2.ne rfl)
    rw [card_insert_of_notMem yd,card_insert_of_notMem (fun m => (mem_sdiff.mp hx).2 (pb (dp m)))] at c
    exact c
  have sub : common G W {x,y} ⊆ D ∪ nb G (nb G (frozen G W B b) x) y := by
    intro z hz
    obtain ⟨zw,c⟩ := (commonMem G).mp hz
    have yz := (c y (by simp)).symm
    have zx := c x (by simp)
    have zb : z ∈ B := by
      by_contra n
      exact lowStable G lo z (mem_sdiff.mpr ⟨(mem_sdiff.mp zw).1,n⟩) x hx zx
    by_cases fr : z ∈ frozen G W B b
    · exact mem_union_right _ ((nbMem G).mpr ⟨(nbMem G).mpr ⟨fr,zx.symm⟩,yz⟩)
    exact mem_union_left _ ((nbMem G).mpr ⟨mobilePrivate G mn.1 (noMove G mn no) hx
      (mem_sdiff.mpr ⟨(nbMem G).mpr ⟨zb,zx.symm⟩,fr⟩),yz⟩)
  have := (deg.trans (card_le_card sub)).trans (card_union_le _ _)
  omega

def Signature (B X S : Finset V) (t : V) : Prop :=
  ∃ g, Proper G (B.erase t) g ∧ ((B.erase t).image g).card = rk G (B.erase t) ∧
    sig G (B.erase t) X g = S

/-- Stable-side form of P3. It identifies the entire upward closure
of the optimal signatures with the sets meeting the neighbourhood of t. -/
theorem signatureLaw (bal : 2 + b = rk G W + 1) (mn : LeastCore G W B b)
    (no : ¬ Split G W 2 b) {t : V} (ht : t ∈ B) (T : Finset V) :
    (∃ S ⊆ T, Signature G B (W \ B) S t) ↔ ∃ x ∈ W \ B, x ∈ T ∧ G.Adj t x := by
  let X := W \ B
  let K := B.erase t
  have lo := lowOutside G no mn.1 mn.2.1
  have st := lowStable G lo
  have dis : Disjoint K X := disjoint_left.mpr fun _ hk m =>
    (mem_sdiff.mp m).2 (mem_erase.mp hk).2
  have rkK := eraseRank G (leastCritical G mn) ht
  have alt := lowIffAvoidSig G rkK st dis (show X \ T ⊆ X from sdiff_subset)
  have rel : (∃ S ⊆ T, Signature G B X S t) ↔ rk G (K ∪ (X \ T)) < b := by
    rw [alt]
    constructor
    · rintro ⟨S,sub,g,hg,eq,rfl⟩
      exact ⟨g,hg,eq,disjoint_left.mpr fun _ m s => (mem_sdiff.mp m).2 (sub s)⟩
    rintro ⟨g,hg,eq,ds⟩
    refine ⟨_,?_,g,hg,eq,rfl⟩
    intro z hz
    by_contra nz
    exact disjoint_left.mp ds (mem_sdiff.mpr ⟨((sigMem G).mp hz).1,nz⟩) hz
  rw [rel]
  constructor
  · intro low
    by_contra! anti
    have stable : Stable G (insert t (X ∩ T)) := by
      intro u hu v hv
      rcases mem_insert.mp hu with rfl|uu <;> rcases mem_insert.mp hv with rfl|vv
      · exact fun e => e.ne rfl
      · exact anti _ (mem_inter.mp vv).1 (mem_inter.mp vv).2
      · exact fun e => anti _ (mem_inter.mp uu).1 (mem_inter.mp uu).2 e.symm
      exact st _ (mem_inter.mp uu).1 _ (mem_inter.mp vv).1
    have sub : W ⊆ insert t (X ∩ T) ∪ (K ∪ (X \ T)) := by
      intro u hu
      by_cases ut : u = t
      · exact mem_union_left _ (mem_insert.mpr (Or.inl ut))
      by_cases ub : u ∈ B
      · exact mem_union_right _ (mem_union_left _ (mem_erase.mpr ⟨ut,ub⟩))
      have ux : u ∈ X := mem_sdiff.mpr ⟨hu,ub⟩
      by_cases m : u ∈ T
      · exact mem_union_left _ (mem_insert_of_mem (mem_inter.mpr ⟨ux,m⟩))
      exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨ux,m⟩))
    have h := (rmono G sub).trans (runion G _ _)
    have l := stableLow G stable
    omega
  rintro ⟨z,zx,zt,tz⟩
  have sub : K ∪ (X \ T) ⊆ W \ {t,z} := by
    intro u hu
    rcases mem_union.mp hu with uk|ux
    · obtain ⟨ut,ub⟩ := mem_erase.mp uk
      exact mem_sdiff.mpr ⟨mn.1 ub,fun p => (mem_insert.mp p).elim ut
        (fun h => (mem_sdiff.mp zx).2 ((mem_singleton.mp h) ▸ ub))⟩
    obtain ⟨⟨uw,ub⟩,nt⟩ := And.intro (mem_sdiff.mp (mem_sdiff.mp ux).1) (mem_sdiff.mp ux).2
    exact mem_sdiff.mpr ⟨uw,fun p => (mem_insert.mp p).elim (fun e => ub (e.symm ▸ ht))
      (fun h => nt ((mem_singleton.mp h).symm ▸ zt))⟩
  have cl : G.IsClique (↑({t,z} : Finset V) : Set V) := by
    rw [coe_insert,coe_singleton]
    exact (G.isClique_singleton z).insert (by simpa using fun (_ : t ≠ z) => tz)
  exact lt_of_not_ge fun h => no ⟨_,insert_subset (mn.1 ht)
    (singleton_subset_iff.mpr (mem_sdiff.mp zx).1),by rw [clRank G cl,card_pair tz.ne],
    h.trans (rmono G sub)⟩

theorem singletonLaw (bal : 2 + b = rk G W + 1) (mn : LeastCore G W B b)
    (no : ¬ Split G W 2 b) {t : V} (ht : t ∈ B) :
    Signature G B (W \ B) {x} t ↔ x ∈ W \ B ∧ G.Adj t x := by
  constructor
  · intro hx
    obtain ⟨v,hv,h,e⟩ := (signatureLaw G bal mn no ht {x}).mp ⟨_,Subset.rfl,hx⟩
    exact (mem_singleton.mp h) ▸ (show v ∈ W \ B ∧ G.Adj t v from ⟨hv,e⟩)
  rintro ⟨hx,e⟩
  obtain ⟨S,sub,p⟩ := (signatureLaw G bal mn no ht {x}).mpr ⟨x,hx,mem_singleton_self _,e⟩
  obtain ⟨y,_,ys,_⟩ := (signatureLaw G bal mn no ht S).mp ⟨_,Subset.rfl,p⟩
  have eq : S = {x} := eq_singleton_iff_unique_mem.mpr
    ⟨(mem_singleton.mp (sub ys)) ▸ ys,fun _ hz => mem_singleton.mp (sub hz)⟩
  rwa [← eq]

/-- Exactly the frozen directions have at least two distinct singleton
signatures. This assertion uses absence of a partition. -/
theorem frozenIff (bal : 2 + b = rk G W + 1) (mn : LeastCore G W B b)
    (no : ¬ Split G W 2 b) {t : V} (ht : t ∈ B) :
    t ∈ frozen G W B b ↔
      ∃ u v, u ≠ v ∧ Signature G B (W \ B) {u} t ∧ Signature G B (W \ B) {v} t := by
  let X := W \ B
  let K := B.erase t
  have lo := lowOutside G no mn.1 mn.2.1
  have h := eraseRank G (leastCritical G mn) ht
  have dis : Disjoint K X := disjoint_left.mpr
    fun _ hk hi => (mem_sdiff.mp hi).2 (mem_erase.mp hk).2
  have sig := signatureLaw G bal mn no ht
  have sn := fun u => singletonLaw G (x:=u) bal mn no ht
  constructor
  · intro fr
    obtain ⟨g,hg,eq⟩ := (color_minimum G K).1
    have p : Signature G B X (E628.Partners.sig G K X g) t := ⟨g,hg,eq,rfl⟩
    obtain ⟨u,ux,_,tu⟩ := (sig _).mp ⟨_,Subset.rfl,p⟩
    have h' := ((frozenMem G).mp fr).2 u ux
    have su : ({u} : Finset V) ⊆ X := singleton_subset_iff.mpr ux
    have hh : rk G (K ∪ {u}) < b := by simpa [union_comm,K] using h'
    obtain ⟨f,hf,ef,d⟩ := (lowIffAvoidSig G h (lowStable G lo) dis su).mp hh
    have q : Signature G B X (E628.Partners.sig G K X f) t := ⟨f,hf,ef,rfl⟩
    obtain ⟨v,vx,z,tv⟩ := (sig _).mp ⟨_,Subset.rfl,q⟩
    exact ⟨u,v,fun e => disjoint_left.mp d (mem_singleton.mpr e.symm) z,
      (sn u).mpr ⟨ux,tu⟩,(sn v).mpr ⟨vx,tv⟩⟩
  rintro ⟨u,v,ne,p,q⟩
  apply (frozenMem G).mpr
  refine ⟨ht,fun z hz => ?_⟩
  by_contra! hi
  have ev := (sn v).mp q
  have eu := (sn u).mp p
  have mob : t ∉ frozen G W B b := fun h' => (not_lt.mpr hi) (((frozenMem G).mp h').2 _ hz)
  have pr := mobilePrivate G mn.1 (noMove G mn no) eu.1
    (mem_sdiff.mpr ⟨(nbMem G).mpr ⟨ht,eu.2.symm⟩,mob⟩)
  exact ne (((privateMem G).mp pr).2.2 v ev.1 ev.2).symm

/-- In particular, high local signature complexity is necessary at
many different deletions of B for every fixed outside vertex. -/
theorem spectrum (bal : 2 + b = rk G W + 1) (hb : 2 ≤ b)
    (mn : LeastCore G W B b) (no : ¬ Split G W 2 b) (crit : Critical G W (rk G W))
    {w : ℕ} (hw : w < rk G W) (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ w)
    (hx : x ∈ W \ B) :
    ∃ D ⊆ B, rk G W + 2 ≤ w + D.card ∧
      (∀ t ∈ D, Signature G B (W \ B) {x} t ∧
        ∃ y, y ≠ x ∧ Signature G B (W \ B) {y} t) ∧
      (∀ y ∈ nb G B x, rk G W ≤ w + (nb G D y).card) := by
  refine ⟨nb G (frozen G W B b) x,fun _ h => ((frozenMem G).mp ((nbMem G).mp h).1).1,
    manyFrozen G bal hb mn no crit hw cap hx,?_,fun _ hy => frozenDegree G bal mn no cap hx hy⟩
  intro t ht
  obtain ⟨fr,xt⟩ := (nbMem G).mp ht
  have tb := ((frozenMem G).mp fr).1
  refine ⟨(singletonLaw G bal mn no tb).mpr ⟨hx,xt.symm⟩,?_⟩
  obtain ⟨u,v,ne,p,q⟩ := (frozenIff G bal mn no tb).mp fr
  by_cases ux : u = x
  · exact ⟨v,fun e => ne (ux.trans e.symm),q⟩
  exact ⟨u,ux,p⟩


def starCost (a b : ℕ) := (b+1)*(a-1) + b*charge a

omit [Fintype V] in
/-- Retaining just pairs through x counts obstructions to a single step. -/
theorem countStar (size : Q.card = b + 1) (xq : x ∈ Q)
    (one : ∀ i ∈ Q, a - 1 ≤ (W.filter fun z => missing G Q z = {i}).card)
    (two : ∀ j ∈ Q, x ≠ j →
      charge a ≤ (W.filter fun z => missing G Q z = {x,j}).card) :
    starCost a b ≤ W.card := by
  let L := powersetCard 1 Q
  let H := (Q.erase x).image fun j => ({x,j} : Finset V)
  let f := fun T => (W.filter fun z => missing G Q z = T).card
  have hh : H.card = b := by
    have inj : Set.InjOn (fun j => ({x,j} : Finset V)) (Q.erase x : Finset V) := by
      intro i hi j hj e
      change ({x,i} : Finset V) = {x,j} at e
      have t : i ∈ ({x,j} : Finset V) := e ▸ (show i ∈ ({x,i} : Finset V) by simp)
      exact mem_singleton.mp ((mem_insert.mp t).resolve_left (mem_erase.mp hi).1)
    unfold H
    rw [card_image_of_injOn inj,card_erase_of_mem xq,size]
    omega
  have dis : Disjoint L H := by
    refine disjoint_left.mpr fun T h1 h2 => ?_
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h2
    have sz := (mem_powersetCard.mp h1).2
    rw [card_pair (mem_erase.mp hj).1.symm] at sz
    omega
  have d1 : ∑ _ ∈ L, (a-1) ≤ ∑ T ∈ L, f T := by
    apply sum_le_sum
    intro T ht
    obtain ⟨tq,sz⟩ := mem_powersetCard.mp ht
    obtain ⟨i,rfl⟩ := card_eq_one.mp sz
    exact one i (tq (mem_singleton_self i))
  have d2 : ∑ _ ∈ H, charge a ≤ ∑ T ∈ H, f T := by
    apply sum_le_sum
    intro T ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact two i (mem_erase.mp hi).2 (mem_erase.mp hi).1.symm
  have lower := Nat.add_le_add d1 d2
  rw [← sum_union dis,sum_const,sum_const,hh] at lower
  simp only [smul_eq_mul,L,card_powersetCard,size,Nat.choose_one_right] at lower
  refine lower.trans ?_
  unfold f
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

theorem escapeOne (bal : a + b = rk G W + 1) (ha : 3 ≤ a) (hb : 2 ≤ b)
    (start : Face G W b B)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ b + 1)
    (small : W.card < starCost a b) :
    ∃ D, Face G W b D ∧ Step b B D ∧ a ≤ rk G (W \ D) := by
  by_contra no
  have fail : ∀ D, Face G W b D → Step b B D → rk G (W \ D) < a :=
    fun D fd st => lt_of_not_ge fun h => no ⟨D,fd,st,h⟩
  have st : Step b B B := ⟨B,Subset.rfl,Subset.rfl,by rw [start.2.2]; omega⟩
  have h := faceDegree G bal (by omega) start.1 start.2.1 start.2.2 (fail _ start st)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (common G W B).card by omega)
  obtain ⟨xw,xb⟩ := mem_sdiff.mp ((commonMem G).mp hx).1
  have qw := insert_subset xw start.1
  have cq := cliqueAdd G start.2.1 hx
  have sz : (insert x B).card = b+1 := by rw [card_insert_of_notMem xb,start.2.2]
  have xq := mem_insert_self x B
  apply (not_le.mpr small)
  apply countStar G sz xq
  · intro i hi
    have f := faceErase G qw cq sz hi
    exact singleCost G (by omega) bal qw cq sz cap hi
      (fail _ f ⟨insert x B,subset_insert _ _,erase_subset _ _,sz.le⟩)
  intro j hj ne
  apply doubleCost G bal ha qw cq sz cap xq hj ne
  rw [erase_insert xb]
  exact fail


/- Limitation of a global two-exchange statement. The following part
allows complete joins; it is not a reduction of the co-connected branch.
The lower bound is W5Gallai.join_lb (E628-01, @YevhenDiachenko0),
also used in B85. We specialize it here to avoid importing the
entire proof of Gallai's theorem. -/
theorem joinRank {X Y : Finset V}
    (hXY : ∀ p ∈ X, ∀ q ∈ Y, G.Adj p q) :
    rk G (X ∪ Y) = rk G X + rk G Y := by
  refine le_antisymm (runion G X Y) ?_
  obtain ⟨c, hc, hcard⟩ := (OMA.R_Erdos628_erdos_628_R2.color_minimum G (X ∪ Y)).1
  have hX := (OMA.R_Erdos628_erdos_628_R2.color_minimum G X).2
    ⟨c, fun p hp q hq hpq =>
      hc p (Finset.mem_union_left _ hp) q (Finset.mem_union_left _ hq) hpq, rfl⟩
  have hY := (OMA.R_Erdos628_erdos_628_R2.color_minimum G Y).2
    ⟨c, fun p hp q hq hpq =>
      hc p (Finset.mem_union_right _ hp) q (Finset.mem_union_right _ hq) hpq, rfl⟩
  have hdisj : Disjoint (X.image c) (Y.image c) := by
    rw [Finset.disjoint_left]
    intro i hiX hiY
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hiX
    obtain ⟨q, hq, hpq⟩ := Finset.mem_image.1 hiY
    exact hc p (Finset.mem_union_left _ hp) q (Finset.mem_union_right _ hq)
      (hXY p hp q hq) hpq.symm
  rw [Finset.image_union, Finset.card_union_of_disjoint hdisj] at hcard
  exact (Nat.add_le_add hX hY).trans hcard.le

variable {D H : Finset V}

/-- Replacing m members of a universal clique by m members of H
raises the complementary rank by exactly m before deleting the arrivals. -/
theorem replacementRank (bw : B ⊆ W) (cb : G.IsClique (B : Set V))
    (cross : ∀ p ∈ B, ∀ q ∈ W \ B, G.Adj p q)
    (eq : D.card = B.card) :
    rk G (W \ D) = (D \ B).card + rk G ((W \ B) \ (D \ B)) := by
  have c : G.IsClique (↑(B \ D) : Set V) :=
    fun _ hu _ hv ne => cb (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 ne
  have h : W \ D = B \ D ∪ ((W \ B) \ (D \ B)) := by
    ext z
    have bz : z ∈ B → z ∈ W := fun zB => bw zB
    simp only [mem_sdiff,mem_union]
    tauto
  have s : (B \ D).card = (D \ B).card := by
    have e := card_sdiff_add_card_inter B D
    have f := card_sdiff_add_card_inter D B
    rw [inter_comm] at e
    omega
  rw [h,joinRank G (X := B \ D) (Y := (W \ B) \ (D \ B)) (fun p hp q hq => cross p (mem_sdiff.mp hp).1 q (mem_sdiff.mp hq).1),
    clRank G c,s]

/-- This is exactly the edge-deletion conclusion of the usual
double-critical problem on H, with the positive formulation. -/
def SurvivingEdge (H : Finset V) : Prop :=
  ∃ E, Face G H 2 E ∧ rk G H ≤ rk G (H \ E) + 1

theorem shortMoveRequiresEdge (start : Face G W b B)
    (cross : ∀ p ∈ B, ∀ q ∈ W \ B, G.Adj p q)
    (crit : Critical G (W \ B) (rk G (W \ B))) (fd : Face G W b D)
    (two : (D \ B).card ≤ 2)
    (win : rk G (W \ B) + 1 ≤ rk G (W \ D)) :
    (D \ B).card = 2 ∧ SurvivingEdge G (W \ B) := by
  rw [replacementRank G start.1 start.2.1 cross (fd.2.2.trans start.2.2.symm)] at win
  have sub : D \ B ⊆ W \ B := fun _ h =>
    mem_sdiff.mpr ⟨fd.1 (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have sz : (D \ B).card = 2 := by
    have ub := rmono G (show (W \ B) \ (D \ B) ⊆ W \ B from sdiff_subset)
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (D \ B).card by omega)
    have d : (W \ B) \ (D \ B) ⊆ (W \ B).erase z := by
      intro u hu
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hu).2 (e.symm ▸ hz),(mem_sdiff.mp hu).1⟩
    have f := (rmono G d).trans_lt (crit.2 z (sub hz))
    omega
  exact ⟨sz,_,⟨sub,fun _ hu _ hv ne => fd.2.1 (mem_sdiff.mp hu).1
    (mem_sdiff.mp hv).1 ne,sz⟩,by omega⟩

/-- In complete joins, reaching a winning b-clique by at most two
replacements is equivalent to the edge problem on the other part. -/
theorem universalIff (hb : 2 ≤ b) (start : Face G W b B)
    (cross : ∀ p ∈ B, ∀ q ∈ W \ B, G.Adj p q)
    (crit : Critical G (W \ B) (rk G (W \ B))) :
    (∃ D, Face G W b D ∧ (D \ B).card ≤ 2 ∧ rk G (W \ B) + 1 ≤ rk G (W \ D)) ↔
      SurvivingEdge G (W \ B) := by
  constructor
  · rintro ⟨D,fd,two,win⟩
    exact (shortMoveRequiresEdge G start cross crit fd two win).2
  rintro ⟨E,⟨eh,ce,se⟩,ok⟩
  obtain ⟨P,pb,ps⟩ := exists_subset_card_eq
    (show b - 2 ≤ B.card by rw [start.2.2];omega)
  have dis : Disjoint P E := disjoint_left.mpr fun _ p e => (mem_sdiff.mp (eh e)).2 (pb p)
  have cp : G.IsClique (P : Set V) := fun _ u _ v ne => start.2.1 (pb u) (pb v) ne
  have c : E ⊆ common G W P := fun x hx => (commonMem G).mpr
    ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (eh hx)).1,fun p => disjoint_left.mp dis p hx⟩,
      fun y hy => (cross y (pb hy) x (eh hx)).symm⟩
  have sz : (P ∪ E).card = b := by rw [card_union_of_disjoint dis,ps,se];omega
  have diff : (P ∪ E) \ B = E := by
    ext z
    exact ⟨fun m => (mem_union.mp (mem_sdiff.mp m).1).resolve_left
      (fun zp => (mem_sdiff.mp m).2 (pb zp)),
      fun h => mem_sdiff.mpr ⟨mem_union_right _ h,(mem_sdiff.mp (eh h)).2⟩⟩
  refine ⟨_,⟨union_subset (pb.trans start.1) (eh.trans sdiff_subset),enlargeClique G cp c ce,sz⟩,
    by rw [diff,se],?_⟩
  rw [replacementRank G start.1 start.2.1 cross (sz.trans start.2.2.symm),diff,se]
  omega

end E628.Escape
