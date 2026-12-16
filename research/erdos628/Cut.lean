import Sync
import ReviewChain

/- Erdős 628 P17. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary criteria. TihanySeparator.paint and align are due to @rautej1
   in the proof of R3.H2 (separator strategy of @yuka30240).
   The profile argument uses P16 and the R2 interface of @aptimass. -/
namespace E628.Cut

open Finset E628.Block E628.Partners E628.Sync OMA.R_Erdos628_erdos_628_R2

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W K H A B X C L D S T : Finset V} {a b : ℕ} {x y t : V} {f g : V → ℕ}

/-- On a clique separator the chromatic lower bound persists on one side.
There is no criticality assumption on H. -/
theorem cliqueSide (ha : 2 ≤ a) (high : a ≤ rk G H) (dis : Disjoint A B)
    (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (cl : G.IsClique (↑(H \ (A ∪ B)) : Set V)) :
    a ≤ rk G (H \ B) ∨ a ≤ rk G (H \ A) := by
  by_contra! bad
  have hk : 0 < a - 1 := by omega
  have left : TihanySeparator.rank G (H \ B) ≤ a - 1 := Nat.le_pred_of_lt bad.1
  have right : TihanySeparator.rank G (H \ A) ≤ a - 1 := Nat.le_pred_of_lt bad.2
  obtain ⟨p,hp,_,_⟩ := TihanySeparator.paint G hk (univ : Finset (Fin (a - 1)))
    (by simpa using left)
  obtain ⟨q,hq,_,_⟩ := TihanySeparator.paint G hk (univ : Finset (Fin (a - 1)))
    (by simpa using right)
  have rain {U : Finset V} {r : V → Fin (a - 1)}
      (hr : TihanySeparator.Proper G U r) (sub : H \ (A ∪ B) ⊆ U) :
      TihanySeparator.Rainbow (H \ (A ∪ B)) r := by
    intro u hu v hv eq
    by_contra ne
    exact hr u (sub hu) v (sub hv) (cl hu hv ne) eq
  have bound : rk G H ≤ a - 1 := TihanySeparator.align G hp hq dis anti
    (rain hp (by intro z hz; simp only [mem_sdiff,mem_union] at hz ⊢; tauto))
    (rain hq (by intro z hz; simp only [mem_sdiff,mem_union] at hz ⊢; tauto))
  omega

/-- Either full extension suffices if its opposite side retains rank a.
The two extensions can contain many vertices, with no single completion. -/
theorem extensionCut (bal : a + b = rk G W + 1) (ha : 2 ≤ a)
    (kw : K ⊆ W) (low : rk G K < b) (ah : A ⊆ W \ K) (bh : B ⊆ W \ K)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (cl : G.IsClique (↑((W \ K) \ (A ∪ B)) : Set V))
    (left : b ≤ rk G (K ∪ A)) (right : b ≤ rk G (K ∪ B)) :
    (a ≤ rk G (W \ (K ∪ A)) ∨ a ≤ rk G (W \ (K ∪ B))) ∧ Split G W a b := by
  have bound := runion G (W \ K) K
  rw [sdiff_union_of_subset kw] at bound
  have high : a ≤ rk G (W \ K) := by omega
  have eq (U : Finset V) : (W \ K) \ U = W \ (K ∪ U) := by
    ext z
    simp only [mem_sdiff,mem_union]
    tauto
  have alt := (cliqueSide G ha high dis anti cl).symm
  rw [eq,eq] at alt
  refine ⟨alt,?_⟩
  by_contra ns
  exact alt.elim (not_le.mpr (lowOutside G ns (union_subset kw (ah.trans sdiff_subset)) left))
    (not_le.mpr (lowOutside G ns (union_subset kw (bh.trans sdiff_subset)) right))

/-- The two prescribed one-vertex choices can be kept as the only candidates. -/
theorem completionCut (bal : a + b = rk G W + 1) (ha : 2 ≤ a)
    (kw : K ⊆ W) (low : rk G K < b) (ah : A ⊆ W \ K) (bh : B ⊆ W \ K)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (cl : G.IsClique (↑((W \ K) \ (A ∪ B)) : Set V))
    (xa : x ∈ A) (yb : y ∈ B)
    (left : b ≤ rk G (insert x K)) (right : b ≤ rk G (insert y K)) :
    (a ≤ rk G (W \ insert x K) ∨ a ≤ rk G (W \ insert y K)) ∧ Split G W a b := by
  have sub {z : V} {U : Finset V} (hz : z ∈ U) : insert z K ⊆ K ∪ U :=
    insert_subset (mem_union_right _ hz) subset_union_left
  obtain ⟨alt,win⟩ := extensionCut G bal ha kw low ah bh dis anti cl
    (left.trans (rmono G (sub xa))) (right.trans (rmono G (sub yb)))
  refine ⟨alt.imp (fun h => h.trans (rmono G ?_)) (fun h => h.trans (rmono G ?_)),win⟩
  · exact fun _ hu => mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,fun e => (mem_sdiff.mp hu).2 (sub xa e)⟩
  · exact fun _ hu => mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,fun e => (mem_sdiff.mp hu).2 (sub yb e)⟩

#print axioms cliqueSide
#print axioms extensionCut
#print axioms completionCut

/-- Peel disjoint nonedges until the remainder is a clique. Each pair
costs at most one colour on the discarded part. -/
theorem peel (few : S.card < 2 * b) :
    ∃ K ⊆ S, rk G K < b ∧ G.IsClique (↑(S \ K) : Set V) := by
  induction b generalizing S with
  | zero => omega
  | succ b ih =>
    by_cases cl : G.IsClique (↑S : Set V)
    · refine ⟨∅,empty_subset _,?_,by simpa using cl⟩
      have sm := OMA.R_Erdos628_erdos_628_R2_H2_R1.rankSmall G (rk G)
        (color_minimum G) ∅
      rw [card_empty] at sm
      omega
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩,ne,anti⟩ := (SimpleGraph.not_isClique_iff G).mp cl
    have uv : u ≠ v := fun eq => ne (Subtype.ext eq)
    change ¬ G.Adj u v at anti
    have sub : ({u,v} : Finset V) ⊆ S := insert_subset hu (singleton_subset_iff.mpr hv)
    have small : (S \ {u,v}).card < 2 * b := by
      have c := card_le_card sub
      rw [card_pair uv] at c
      rw [card_sdiff_of_subset sub,card_pair uv]
      omega
    obtain ⟨K,ks,low,rem⟩ := ih small
    have st : Stable G {u,v} := by
      intro i hi j hj e
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact e.ne rfl
      · exact anti e
      · exact anti e.symm
      · exact e.ne rfl
    refine ⟨{u,v} ∪ K,union_subset sub (ks.trans sdiff_subset),?_,?_⟩
    · have h := runion G {u,v} K
      have l := stableLow G st
      omega
    · have inc : S \ ({u,v} ∪ K) ⊆ (S \ {u,v}) \ K := by
        intro z hz
        simp only [mem_sdiff,mem_union] at hz ⊢
        tauto
      exact fun _ hu' _ hv' => rem (inc hu') (inc hv')

/-- No shape restriction on the separator. Two anticomplete sets of
rank at least b force a split if fewer than 2b points remain. -/
theorem smallCut (bal : a + b = rk G W + 1) (ha : 2 ≤ a)
    (aw : A ⊆ W) (bw : B ⊆ W) (dis : Disjoint A B)
    (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (left : b ≤ rk G A) (right : b ≤ rk G B)
    (few : (W \ (A ∪ B)).card < 2 * b) : Split G W a b := by
  obtain ⟨K,ks,low,cl⟩ := peel G few
  have ah : A ⊆ W \ K := fun _ h =>
    mem_sdiff.mpr ⟨aw h,fun m => (mem_sdiff.mp (ks m)).2 (mem_union_left _ h)⟩
  have bh : B ⊆ W \ K := fun _ h =>
    mem_sdiff.mpr ⟨bw h,fun m => (mem_sdiff.mp (ks m)).2 (mem_union_right _ h)⟩
  have eq : (W \ K) \ (A ∪ B) = (W \ (A ∪ B)) \ K := by
    ext z
    simp only [mem_sdiff]
    tauto
  exact (extensionCut G bal ha (ks.trans sdiff_subset) low ah bh dis anti
    (by rw [eq]; exact cl) (left.trans (rmono G subset_union_right))
    (right.trans (rmono G subset_union_right))).2

#print axioms peel
#print axioms smallCut

/-- A single strict deletion on the A side is enough for this inequality.
Give A colours missing from the separator to contradict strictness. -/
theorem sideRank (hk : 2 ≤ rk G W) (drop : rk G (W \ A) < rk G W)
    (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    rk G W ≤ rk G A + (W \ (A ∪ B)).card := by
  let k := rk G W - 1
  have pos : 0 < k := by unfold k; omega
  have small : TihanySeparator.rank G (W \ A) ≤ k := Nat.le_pred_of_lt drop
  obtain ⟨f,hf,_,_⟩ := TihanySeparator.paint G pos (univ : Finset (Fin k))
    (by simpa using small)
  by_contra! bad
  have size : ((W \ (A ∪ B)).image f).card ≤ (W \ (A ∪ B)).card := card_image_le
  have fit : rk G A + ((W \ (A ∪ B)).image f).card ≤ k := by unfold k; omega
  have bound : rk G W ≤ k := TihanySeparator.fresh_boundary G pos hf anti fit
  unfold k at bound
  omega

/-- Both strict deletions suffice. This includes a critical W and any
nonempty anticomplete sides separated by fewer than min(a,2b) vertices. -/
theorem strictCut (bal : a + b = rk G W + 1) (ha : 2 ≤ a)
    (aw : A ⊆ W) (bw : B ⊆ W) (dis : Disjoint A B)
    (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (da : rk G (W \ A) < rk G W) (db : rk G (W \ B) < rk G W)
    (few : (W \ (A ∪ B)).card < min a (2 * b)) : Split G W a b := by
  have hk : 2 ≤ rk G W := by omega
  have ra := sideRank G hk da anti
  have rev : ∀ v ∈ B, ∀ u ∈ A, ¬ G.Adj v u := fun v hv u hu e => anti u hu v hv e.symm
  have rb := sideRank G hk db rev
  rw [union_comm B A] at rb
  exact smallCut G bal ha aw bw dis anti (by omega) (by omega) (by omega)

/-- Every separation of a critical counterexample has order at least min(a,2b).
For a=6, b=3 this gives six, without any bound on the clique number. -/
theorem criticalCut (bal : a + b = rk G W + 1) (ha : 2 ≤ a)
    (crit : ∀ u ∈ W, rk G (W.erase u) < rk G W) (ns : ¬ Split G W a b)
    (aw : A ⊆ W) (bw : B ⊆ W) (an : A.Nonempty) (bn : B.Nonempty)
    (dis : Disjoint A B) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    min a (2 * b) ≤ (W \ (A ∪ B)).card := by
  have strict {U : Finset V} (uw : U ⊆ W) (un : U.Nonempty) :
      rk G (W \ U) < rk G W := by
    obtain ⟨x,hx⟩ := un
    have contain : W \ U ⊆ W.erase x := by
      intro y hy
      obtain ⟨yw,yu⟩ := mem_sdiff.mp hy
      exact mem_erase.mpr ⟨fun e => yu (e ▸ hx),yw⟩
    exact lt_of_le_of_lt (rmono G contain) (crit x (uw hx))
  by_contra! few
  exact ns (strictCut G bal ha aw bw dis anti (strict aw an) (strict bw bn) few)

#print axioms sideRank
#print axioms strictCut
#print axioms criticalCut

omit [Fintype V] in
/-- If every permitted recolouring still uses the full original palette
on T, then one side contains all colours absent from the separator.
We may exchange two such colours locally on D. -/
theorem concentrate (tx : T ⊆ X) (hf : Proper G X f)
    (anti : ∀ u ∈ L, ∀ v ∈ D, ¬ G.Adj u v)
    (forced : ∀ h, Proper G X h → X.image h ⊆ X.image f → X.image f ⊆ T.image h) :
    let P := X.image f \ (X \ (L ∪ D)).image f
    P ⊆ (T ∩ L).image f ∨ P ⊆ (T ∩ D).image f := by
  intro P
  by_contra! bad
  obtain ⟨c,hc,missL⟩ := not_subset.mp bad.1
  obtain ⟨d,hd,missD⟩ := not_subset.mp bad.2
  obtain ⟨cx,cs⟩ := mem_sdiff.mp hc
  obtain ⟨dx,ds⟩ := mem_sdiff.mp hd
  let σ := Equiv.swap c d
  let h := fun x => if x ∈ D then σ (f x) else f x
  have fix {u v : V} (ux : u ∈ X) (ud : u ∉ D) (vd : v ∈ D)
      (e : G.Adj u v) : σ (f u) = f u := by
    have us : u ∈ X \ (L ∪ D) :=
      mem_sdiff.mpr ⟨ux,fun m => (mem_union.mp m).elim (fun ul => anti _ ul _ vd e) ud⟩
    exact Equiv.swap_apply_of_ne_of_ne
      (fun eq => cs (mem_image.mpr ⟨u,us,eq⟩)) (fun eq => ds (mem_image.mpr ⟨u,us,eq⟩))
  have ph : Proper G X h := by
    intro u ux v vx e
    have ne := hf u ux v vx e
    by_cases ud : u ∈ D <;> by_cases vd : v ∈ D
    · simpa only [h,if_pos ud,if_pos vd] using σ.injective.ne ne
    · simpa only [h,if_pos ud,if_neg vd,fix vx vd ud e.symm] using σ.injective.ne ne
    · simpa only [h,if_neg ud,if_pos vd,fix ux ud vd e] using σ.injective.ne ne
    · simpa only [h,if_neg ud,if_neg vd] using ne
  have sub : X.image h ⊆ X.image f := by
    intro i hi
    obtain ⟨u,ux,rfl⟩ := mem_image.mp hi
    have used := mem_image_of_mem f ux
    simp only [h,σ,Equiv.swap_apply_def]
    split_ifs <;> assumption
  obtain ⟨z,zt,eq⟩ := mem_image.mp (forced h ph sub cx)
  by_cases zd : z ∈ D
  · have e : f z = d := by
      have eq' : Equiv.swap c d (f z) = c := by simpa only [h,if_pos zd,σ] using eq
      exact (Equiv.swap c d).injective (eq'.trans (Equiv.swap_apply_right c d).symm)
    exact missD (mem_image.mpr ⟨z,mem_inter.mpr ⟨zt,zd⟩,e⟩)
  · have e : f z = c := by simpa only [h,if_neg zd] using eq
    have zl : z ∈ L := by
      by_contra no
      have zs := mem_sdiff.mpr ⟨tx zt,fun m => (mem_union.mp m).elim no zd⟩
      exact cs (mem_image.mpr ⟨z,zs,e⟩)
    exact missL (mem_image.mpr ⟨z,mem_inter.mpr ⟨zt,zl⟩,e⟩)

/-- In the balanced case the lower bound on the outside rank prevents
the swap from eliminating any colour from the whole outside set. -/
theorem profileSide (bal : a + 3 = rk G W + 1) (cw : C ⊆ W)
    (hi : 3 ≤ rk G C) (p : Profile G C t g)
    (hf : Proper G (W \ C) f) (size : ((W \ C).image f).card < a)
    (anti : ∀ u ∈ L, ∀ v ∈ D, ¬ G.Adj u v) :
    let P := (W \ C).image f \ ((W \ C) \ (L ∪ D)).image f
    P ⊆ (R G W C t g ∩ L).image f ∨ P ⊆ (R G W C t g ∩ D).image f := by
  apply concentrate G (rSub G) hf anti
  intro h ph sub
  have bound := runion G (W \ C) C
  rw [sdiff_union_of_subset cw,profileRank G hi p] at bound
  have lower : rk G (W \ C) ≤ ((W \ C).image h).card :=
    (color_minimum G _).2 ⟨h,ph,rfl⟩
  have eq := eq_of_subset_of_card_le sub (by omega)
  rw [profileImage G bal ph ((card_le_card sub).trans_lt size) p,eq]

#print axioms concentrate
#print axioms profileSide

/-- Count actual separator colours, bounded above by the number of
separator vertices. The larger side is chosen separately for each profile. -/
theorem profileCost (bal : a + 3 = rk G W + 1) (cw : C ⊆ W)
    (hi : 3 ≤ rk G C) (p : Profile G C t g)
    (hf : Proper G (W \ C) f) (size : ((W \ C).image f).card < a)
    (anti : ∀ u ∈ L, ∀ v ∈ D, ¬ G.Adj u v) :
    a - 1 ≤ (((W \ C) \ (L ∪ D)).image f).card +
      max (R G W C t g ∩ L).card (R G W C t g ∩ D).card := by
  have bound := runion G (W \ C) C
  rw [sdiff_union_of_subset cw,profileRank G hi p] at bound
  have lower : rk G (W \ C) ≤ ((W \ C).image f).card :=
    (color_minimum G _).2 ⟨f,hf,rfl⟩
  have diff := le_card_sdiff (((W \ C) \ (L ∪ D)).image f) ((W \ C).image f)
  rcases profileSide G bal cw hi p hf size anti with left|right
  · have l := (card_le_card left).trans card_image_le
    omega
  · have r := (card_le_card right).trans card_image_le
    omega

theorem profileCut (bal : a + 3 = rk G W + 1) (cw : C ⊆ W)
    (hi : 3 ≤ rk G C) (p : Profile G C t g)
    (anti : ∀ u ∈ L, ∀ v ∈ D, ¬ G.Adj u v)
    (few : ((W \ C) \ (L ∪ D)).card +
      max (R G W C t g ∩ L).card (R G W C t g ∩ D).card < a - 1) : Split G W a 3 := by
  by_contra ns
  obtain ⟨f,hf,eq⟩ := (color_minimum G (W \ C)).1
  have size := eq.trans_lt (lowOutside G ns cw hi)
  have cost := profileCost G bal cw hi p hf size anti
  exact (not_le.mpr few) (cost.trans (Nat.add_le_add_right card_image_le _))

#print axioms profileCost
#print axioms profileCut

/-- If the complement of a stable separator needs at most a−2 colours,
use one fresh colour on the whole separator. No failure of Split is assumed. -/
theorem stableCost (bal : a + 3 = rk G W + 1) (ha : 2 ≤ a) (cw : C ⊆ W)
    (hi : 3 ≤ rk G C) (p : Profile G C t g)
    (anti : ∀ u ∈ L, ∀ v ∈ D, ¬ G.Adj u v)
    (st : Stable G ((W \ C) \ (L ∪ D)))
    (small : rk G ((W \ C) \ ((W \ C) \ (L ∪ D))) ≤ a - 2) :
    a - 2 ≤ max (R G W C t g ∩ L).card (R G W C t g ∩ D).card := by
  let X := W \ C
  let S := X \ (L ∪ D)
  obtain ⟨f,hf,eq⟩ := (color_minimum G (X \ S)).1
  change ((X \ S).image f).card = rk G (X \ S) at eq
  change rk G (X \ S) ≤ a - 2 at small
  let h := fun x => if x ∈ S then 0 else f x + 1
  have proper : Proper G X h := by
    intro u hu v hv e
    by_cases us : u ∈ S <;> by_cases vs : v ∈ S
    · exact False.elim (st u us v vs e)
    · simp [h,us,vs]
    · simp [h,us,vs]
    · have ne := hf _ (mem_sdiff.mpr ⟨hu,us⟩) _ (mem_sdiff.mpr ⟨hv,vs⟩) e
      simpa [h,us,vs] using ne
  have one : (S.image h).card ≤ 1 := by
    have sub : S.image h ⊆ {0} := by
      intro i hi'
      obtain ⟨u,us,rfl⟩ := mem_image.mp hi'
      simp [h,us]
    simpa using card_le_card sub
  have sub : X.image h ⊆ insert 0 (((X \ S).image f).image Nat.succ) := by
    intro i hi'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi'
    by_cases us : u ∈ S
    · simp [h,us]
    · simp only [h,if_neg us]
      exact mem_insert_of_mem (mem_image_of_mem Nat.succ
        (mem_image_of_mem f (mem_sdiff.mpr ⟨hu,us⟩)))
  have size : (X.image h).card < a := by
    have up := (card_le_card sub).trans (card_insert_le _ _)
    have c : (((X \ S).image f).image Nat.succ).card ≤ ((X \ S).image f).card :=
      card_image_le
    omega
  have cost := profileCost G bal cw hi p proper size anti
  change a - 1 ≤ (S.image h).card + _ at cost
  omega

#print axioms stableCost
end E628.Cut
