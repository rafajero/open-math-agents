import Eight

-- Compile Eight.lean from ../R24138 first and include its .olean on LEAN_PATH.

open SimpleGraph Finset
namespace Sumner.Short
variable {W : Type} [Fintype W] [DecidableEq W] {T : SimpleGraph W}

private theorem partialLengths {i j : W} (p : T.Walk i j) (k : ℕ) (h : k ≤ p.length) :
    (p.take k).length = k ∧ (p.drop k).length = p.length-k := by
  induction p generalizing k with
  | nil =>
    have : k=0 := by simpa using h
    subst k; simp
  | cons e q ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h' : k ≤ q.length := by simpa using h
      obtain ⟨a,b⟩ := ih k h'
      simp [Walk.take,Walk.drop,a,b]

theorem radial {i j : W} (ht : T.Connected) (p : T.Walk i j)
    (shortest : p.length = T.dist i j) {k : ℕ} (hk : k ≤ p.length) :
    T.dist i (p.getVert k) = k := by
  obtain ⟨a,b⟩ := partialLengths p k hk
  have lower := T.dist_le (p.drop k)
  have upper := T.dist_le (p.take k)
  have tri := ht.dist_triangle (u := i) (v := p.getVert k) (w := j)
  omega

theorem closePins (ht : T.Connected) (M : Finset W) (hm : 4 ≤ M.card)
    (hw : Fintype.card W ≤ 12) : ∃ i ∈ M, ∃ j ∈ M, i ≠ j ∧ T.dist i j ≤ 5 := by
  classical
  by_contra! far
  let ball (i : W) := univ.filter fun w => T.dist i w ≤ 2
  have other (i : W) : ∃ j ∈ M, j ≠ i := by
    obtain ⟨x,y,hx,hy,hxy⟩ := one_lt_card_iff.mp (show 1<M.card by omega)
    by_cases h : x=i
    · exact ⟨y,hy,h ▸ hxy.symm⟩
    · exact ⟨x,hx,h⟩
  have small (i) (hi : i ∈ M) : 3 ≤ (ball i).card := by
    obtain ⟨j,hj,ne⟩ := other i
    obtain ⟨p,_,len⟩ := ht.exists_path_of_dist i j
    have big := far i hi j hj ne.symm
    let f (k : Fin 3) := p.getVert k.val
    have rad (k : Fin 3) : T.dist i (f k) = k.val := radial ht p len (by have := k.isLt; omega)
    have inj : Function.Injective f := fun k l e => Fin.ext ((rad k).symm.trans (e ▸ rad l))
    have sub : univ.image f ⊆ ball i := by
      intro x hx; obtain ⟨k,_,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _,by rw [rad]; have := k.isLt; omega⟩
    simpa [card_image_of_injective _ inj] using card_le_card sub
  have dis : (M : Set W).PairwiseDisjoint ball := by
    intro i hi j hj ne
    refine disjoint_left.mpr fun z hz hz' => ?_
    have ai := (mem_filter.mp hz).2
    have aj := (mem_filter.mp hz').2
    change T.dist i z ≤ 2 at ai
    change T.dist j z ≤ 2 at aj
    rw [dist_comm] at aj
    have tr := ht.dist_triangle (u:=i) (v:=z) (w:=j)
    have := far i hi j hj ne
    omega
  have lower := sum_le_sum (fun i hi => small i hi)
  rw [sum_const,smul_eq_mul,←card_biUnion dis] at lower
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<M.card by omega)
  obtain ⟨j,hj,ne⟩ := other i
  obtain ⟨p,_,len⟩ := ht.exists_path_of_dist i j
  have large := far i hi j hj ne.symm
  have rad := radial ht p len (k:=3) (by omega)
  have away : p.getVert 3 ∉ M.biUnion ball := by
    intro h; obtain ⟨w,hw',hin⟩ := mem_biUnion.mp h
    have near := (mem_filter.mp hin).2
    change T.dist w (p.getVert 3) ≤ 2 at near
    by_cases eq : i=w
    · subst w; omega
    rw [dist_comm] at near
    have := far i hi w hw' eq
    have := ht.dist_triangle (u:=i) (v:=p.getVert 3) (w:=w)
    omega
  have upper := card_le_univ (insert (p.getVert 3) (M.biUnion ball))
  rw [card_insert_of_notMem away] at upper
  omega
end Sumner.Short

open Digraph Finset Sumner.Eight.Helpers
open private two_mul_sum_inDeg_finset two_mul_sum_outDeg_finset
  from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Short
variable {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
def step (b : Bool) (v w : V) := if b then G.Adj v w else G.Adj w v
private theorem pivot (t : G.IsTournament) (S : Finset V) (sz : 7 ≤ S.card) :
    ∃ x ∈ S, 2 ≤ (S.filter (G.Adj x)).card ∧ 2 ≤ (S.filter (fun y => G.Adj y x)).card := by
  classical
  have low (R : V → V → Prop) [DecidableRel R]
      (count : ∀ K : Finset V, 2*(∑ x ∈ K, (K.filter (R x)).card) = K.card*(K.card-1)) :
      (S.filter (fun x => (S.filter (R x)).card < 2)).card ≤ 3 := by
    let K := S.filter fun x => (S.filter (R x)).card < 2
    have le : (∑ x ∈ K, (K.filter (R x)).card) ≤ ∑ _x ∈ K, 1 := by
      apply sum_le_sum; intro x hx
      have sub : K ⊆ S := filter_subset _ _
      exact (card_le_card (filter_subset_filter _ sub)).trans (by have := (mem_filter.mp hx).2; omega)
    simp only [sum_const,smul_eq_mul,mul_one] at le
    exact parent_bound K.card 1 0 (by have := count K; omega)
  by_contra! fail
  let A := S.filter fun x => (S.filter (G.Adj x)).card < 2
  let B := S.filter fun x => (S.filter (fun y => G.Adj y x)).card < 2
  have sub : S ⊆ A ∪ B := by
    intro x hx
    simp only [A,B,mem_union,mem_filter,hx,true_and]
    have := fail x hx
    omega
  have := (card_le_card sub).trans (card_union_le A B)
  have la : A.card ≤ 3 := low _ (two_mul_sum_outDeg_finset t)
  have lb : B.card ≤ 3 := low _ (two_mul_sum_inDeg_finset t)
  omega

private theorem arm (t : G.IsTournament) (S : Finset V) (x : V)
    (ho : 2 ≤ (S.filter (G.Adj x)).card) (hi : 2 ≤ (S.filter (fun y => G.Adj y x)).card)
    (b c : Bool) : ∃ u ∈ S, ∃ v ∈ S, x ≠ u ∧ x ≠ v ∧ u ≠ v ∧ step G b x u ∧ step G c u v := by
  classical
  have count : 1 < (S.filter (step G b x)).card := by
    cases b
    · have eq : S.filter (step G false x) = S.filter (fun y => G.Adj y x) := by ext y; simp [step]
      rw [eq]; omega
    · have eq : S.filter (step G true x) = S.filter (G.Adj x) := by ext y; simp [step]
      rw [eq]; omega
  obtain ⟨u,v,hu,hv,ne⟩ := one_lt_card_iff.mp count
  have xu := (mem_filter.mp hu).2
  have xv := (mem_filter.mp hv).2
  have irr : ¬ step G b x x := by cases b <;> simpa [step] using t.1 x
  have nu : x ≠ u := fun e => irr (e ▸ xu)
  have nv : x ≠ v := fun e => irr (e ▸ xv)
  by_cases h : step G c u v
  · exact ⟨u,(mem_filter.mp hu).1,v,(mem_filter.mp hv).1,nu,nv,ne,xu,h⟩
  · refine ⟨v,(mem_filter.mp hv).1,u,(mem_filter.mp hu).1,nv,nu,ne.symm,xv,?_⟩
    cases c <;> simp only [step,Bool.false_eq_true,↓reduceIte] at h ⊢
    · exact (t.2 _ _ ne).mpr h
    · exact (t.2 _ _ ne.symm).mpr h

theorem sixPath (t : G.IsTournament) (H : Finset V) (size : 14 ≤ H.card) (b : ℕ → Bool) :
    ∃ f : ℕ → V, (∀ k < 6, f k ∈ H) ∧ (∀ i < 6, ∀ j < 6, f i=f j → i=j) ∧
      ∀ k < 5, step G (b k) (f k) (f (k+1)) := by
  classical
  obtain ⟨A,hA,ac⟩ := exists_subset_card_eq (show 7≤H.card by omega)
  let B := H \ A
  have bc : 7 ≤ B.card := by dsimp [B]; rw [card_sdiff_of_subset hA]; omega
  obtain ⟨x,hx,xo,xi⟩ := pivot G t A (by omega)
  obtain ⟨y,hy,yo,yi⟩ := pivot G t B bc
  have join (L R : Finset V) (l r : V) (ls : L ⊆ H) (rs : R ⊆ H) (dis : Disjoint L R)
      (hl : l ∈ L) (hr : r ∈ R) (lo : 2 ≤ (L.filter (G.Adj l)).card)
      (li : 2 ≤ (L.filter (fun z => G.Adj z l)).card) (ro : 2 ≤ (R.filter (G.Adj r)).card)
      (ri : 2 ≤ (R.filter (fun z => G.Adj z r)).card) (mid : step G (b 2) l r) :
      ∃ f : ℕ → V, (∀ k < 6, f k ∈ H) ∧ (∀ i < 6, ∀ j < 6, f i=f j → i=j) ∧
      ∀ k < 5, step G (b k) (f k) (f (k+1)) := by
    obtain ⟨u,hu,v,hv,lu,lv,uv,e1,e0⟩ := arm G t L l lo li (!(b 1)) (!(b 0))
    obtain ⟨w,hw,z,hz,rw',rz,wz,e3,e4⟩ := arm G t R r ro ri (b 3) (b 4)
    have opposite (a : Bool) (i j : V) : step G (!a) i j → step G a j i := by cases a <;> exact id
    let words := [v,u,l,r,w,z]
    have cross {a b : V} (ha : a ∈ L) (hb : b ∈ R) : a ≠ b := fun eq => disjoint_left.mp dis ha (eq ▸ hb)
    have nd : words.Nodup := by
      simp [words,Ne.symm uv,Ne.symm lv,Ne.symm lu,rw',rz,wz,cross hv hr,cross hv hw,cross hv hz,
        cross hu hr,cross hu hw,cross hu hz,cross hl hr,cross hl hw,cross hl hz]
    let f (i : ℕ) := words[i]?.getD l
    refine ⟨f,?_,?_,?_⟩
    · intro k hk; have casesK : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
      rcases casesK with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact ls hv | exact ls hu | exact ls hl | exact rs hr | exact rs hw | exact rs hz
    · intro i hi j hj eq
      have si : i < words.length := hi
      have sj : j < words.length := hj
      simp only [f,List.getElem?_eq_getElem si,List.getElem?_eq_getElem sj,Option.getD_some] at eq
      exact (List.Nodup.getElem_inj_iff nd).mp eq
    · intro k hk; have casesK : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
      rcases casesK with rfl|rfl|rfl|rfl|rfl <;> first | exact opposite _ _ _ e0 | exact opposite _ _ _ e1 | exact mid | exact e3 | exact e4
  have dis : Disjoint A B := disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp hb).2 ha)
  have sub : B ⊆ H := sdiff_subset
  by_cases mid : step G (b 2) x y
  · exact join A B x y hA sub dis hx hy xo xi yo yi mid
  · have ne : x ≠ y := fun h => disjoint_left.mp dis hx (h ▸ hy)
    apply join B A y x sub hA dis.symm hy hx yo yi xo xi
    cases eq : b 2 <;> simp [step,eq] at mid ⊢
    · exact (t.2 _ _ ne).mpr mid
    · exact (t.2 _ _ ne.symm).mpr mid
end Sumner.Short

open SimpleGraph Digraph Finset SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open private adj_or_rev_orient from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Short
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj]

private theorem walkClosed {S : Finset W} (closed : ∀ x ∈ S, ∀ y, T.Adj x y → y ∈ S)
    {x y : W} (p : T.Walk x y) (hx : x ∈ S) : y ∈ S := by
  induction p with
  | nil => exact hx
  | cons e _ ih => exact ih (closed _ hx _ e)

theorem regrow (ht : T.IsTree) (ho : D.IsOrientation T) (hs : semi G (Fintype.card W))
    (r : W) (S : Finset W) (hr : r ∈ S)
    (conn : ∀ x ∈ S, ∃ p : T.Walk r x, ∀ z ∈ p.support, z ∈ S)
    (g : W → V) (inj : Set.InjOn g (↑S : Set W))
    (edges : ∀ x ∈ S, ∀ y ∈ S, D.Adj x y → G.Adj (g x) (g y)) :
    ∃ f : D →g G, Function.Injective f ∧ ∀ x ∈ S, f x = g x := by
  classical
  generalize hfuel : Fintype.card W - S.card = fuel
  induction fuel using Nat.strong_induction_on generalizing S g with
  | h fuel ih =>
    by_cases full : S = univ
    · subst S
      exact ⟨⟨g,fun {x y} e => edges x (mem_univ _) y (mem_univ _) e⟩,
        fun {x y} e => inj (mem_univ x) (mem_univ y) e, fun _ _ => rfl⟩
    have cross : ∃ x ∈ S, ∃ y ∉ S, T.Adj x y := by
      by_contra! h
      apply full
      apply eq_univ_of_forall
      intro w
      exact walkClosed (fun x hx y e => by by_contra hy; exact h x hx y hy e)
        (ht.connected r w).some hr
    obtain ⟨x,hx,y,hy,e⟩ := cross
    have uniq (z : W) (hz : z ∈ S) (a : T.Adj y z) : z = x := by
      obtain ⟨px,spx⟩ := conn x hx
      obtain ⟨pz,spz⟩ := conn z hz
      let walk := px.reverse.append pz
      let path := walk.toPath
      have inS : ∀ w ∈ (path.val).support, w ∈ S := by
        intro w hw
        have hmem := walk.support_toPath_subset_support hw
        rcases (Walk.mem_support_append_iff _ _).mp hmem with left|right
        · exact spx _ (by simpa using left)
        · exact spz _ right
      let q := path.val.cons e.symm
      have qp : q.IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨path.property,fun h => hy (inS _ h)⟩
      have ez := ht.isAcyclic.eq_snd_of_adj_start qp a
        (show z ∈ q.support by exact List.mem_cons_of_mem _ path.val.end_mem_support)
      simpa [q,Walk.snd_cons] using ez
    have room : S.card < Fintype.card W := by
      have sub := ssubset_univ_iff.mpr full
      simpa using card_lt_card sub
    let image := S.image g
    have pick (N : Finset V) (sz : Fintype.card W ≤ N.card) : ∃ v ∈ N, v ∉ image := by
      have := le_card_sdiff image N
      have small : image.card ≤ S.card := card_image_le
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (N \ image).card by omega)
      exact ⟨v,mem_sdiff.mp hv⟩
    obtain ⟨v,nv,outE,inE⟩ : ∃ v ∉ image, (D.Adj x y → G.Adj (g x) v) ∧
        (D.Adj y x → G.Adj v (g x)) := by
      rcases adj_or_rev_orient ho e with h|h
      · obtain ⟨v,hv,nv⟩ := pick _ (hs (g x)).1
        exact ⟨v,nv,fun _ => (mem_filter.mp hv).2,fun h' => absurd h' ((ho.2 _ _ e).mp h)⟩
      · obtain ⟨v,hv,nv⟩ := pick _ (hs (g x)).2
        exact ⟨v,nv,fun h' => absurd h' ((ho.2 _ _ e.symm).mp h),fun _ => (mem_filter.mp hv).2⟩
    let g' (w : W) := if w=y then v else g w
    have old (w) (hw : w ∈ S) : g' w = g w := if_neg (fun (eq : w=y) => hy (eq ▸ hw))
    have fresh (w) (hw : w ∈ S) : v ≠ g w := fun eq => nv (eq ▸ mem_image_of_mem g hw)
    have ins : Set.InjOn g' (↑(insert y S) : Set W) := by
      intro a ha b hb h
      rcases mem_insert.mp ha with ea|ha <;> rcases mem_insert.mp hb with eb|hb
      · exact ea.trans eb.symm
      · subst a; rw [old _ hb] at h; exact False.elim (fresh _ hb (by simpa [g'] using h))
      · subst b; rw [old _ ha] at h; exact False.elim (fresh _ ha (by simpa [g'] using h.symm))
      · exact inj ha hb ((old _ ha).symm.trans (h.trans (old _ hb)))
    have ed : ∀ a ∈ insert y S, ∀ b ∈ insert y S, D.Adj a b → G.Adj (g' a) (g' b) := by
      intro a ha b hb arc
      rcases mem_insert.mp ha with ea|ha <;> rcases mem_insert.mp hb with eb|hb
      · subst a; subst b; exact False.elim ((ho.1 _ _ arc).ne rfl)
      · subst a; have eq := uniq b hb (ho.1 _ _ arc); subst b; rw [old _ hb]; simpa [g'] using inE arc
      · subst b; have eq := uniq a ha (ho.1 _ _ arc).symm; subst a; rw [old _ ha]; simpa [g'] using outE arc
      · rw [old _ ha,old _ hb]; exact edges _ ha _ hb arc
    have co : ∀ w ∈ insert y S, ∃ p : T.Walk r w, ∀ z ∈ p.support, z ∈ insert y S := by
      intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · obtain ⟨p,pp⟩ := conn x hx
        refine ⟨p.concat e,fun z hz => ?_⟩
        simp only [Walk.support_concat,List.mem_append,List.mem_singleton] at hz
        exact hz.elim (fun h => mem_insert_of_mem (pp z h)) (fun eq => mem_insert.mpr (Or.inl eq))
      · obtain ⟨p,pp⟩ := conn w hw
        exact ⟨p,fun z hz => mem_insert_of_mem (pp z hz)⟩
    have smaller : Fintype.card W - (insert y S).card < fuel := by rw [card_insert_of_notMem hy]; omega
    obtain ⟨f,fi,fe⟩ := ih _ smaller (insert y S) (mem_insert_of_mem hr) co g' ins ed rfl
    exact ⟨f,fi,fun w hw => (fe _ (mem_insert_of_mem hw)).trans (old w hw)⟩
end Sumner.Short

open SimpleGraph Digraph Finset SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Eight
open private adj_or_rev_orient core_isTree degree_sum_finset leaf_partition_sum from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Short
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]

theorem embed_close_pair (ht : T.IsTree) (ho : D.IsOrientation T) (t : G.IsTournament)
    (M : Finset W) (hm : 4 ≤ M.card) (hw : Fintype.card W ≤ 12)
    (H : Finset V) (hsz : 14 ≤ H.card) (hs : semi G (Fintype.card W)) :
    ∃ i ∈ M, ∃ j ∈ M, i ≠ j ∧ ∃ f : D →g G, Function.Injective f ∧ f i ∈ H ∧ f j ∈ H := by
  classical
  obtain ⟨i,hi,j,hj,ij,d⟩ := closePins ht.connected M hm hw
  obtain ⟨p,_,len⟩ := ht.connected.exists_path_of_dist i j
  let b (k : ℕ) := decide (D.Adj (p.getVert k) (p.getVert (k+1)))
  obtain ⟨f,finH,fi,fe⟩ := sixPath G t H hsz b
  let S := p.support.toFinset
  let g (w : W) := f (T.dist i w)
  have recov (w : W) (hw : w ∈ S) : p.getVert (T.dist i w) = w ∧ T.dist i w ≤ p.length := by
    obtain ⟨k,eq,bnd⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hw)
    subst w; rw [radial ht.connected p len bnd]; exact ⟨rfl,bnd⟩
  have inj : Set.InjOn g (↑S : Set W) := by
    intro x hx y hy h
    obtain ⟨rx,bx⟩ := recov x hx
    obtain ⟨ry,by'⟩ := recov y hy
    rw [←rx,←ry,fi _ (by omega) _ (by omega) h]
  have edges : ∀ x ∈ S, ∀ y ∈ S, D.Adj x y → G.Adj (g x) (g y) := by
    intro x hx y hy arc
    obtain ⟨rx,bx⟩ := recov x hx
    obtain ⟨ry,by'⟩ := recov y hy
    rcases ht.dist_eq_dist_add_one_of_adj i (ho.1 _ _ arc) with h|h
    · have na := (ho.2 _ _ (ho.1 _ _ arc)).mp arc
      have dirs : b (T.dist i y) = false := by simp [b,←h,rx,ry,na]
      have edge := fe (T.dist i y) (by omega)
      rw [dirs,←h] at edge; exact edge
    · have dirs : b (T.dist i x) = true := by simp [b,←h,rx,ry,arc]
      have edge := fe (T.dist i x) (by omega)
      rw [dirs,←h] at edge; exact edge
  have si : i ∈ S := List.mem_toFinset.mpr p.start_mem_support
  have sj : j ∈ S := List.mem_toFinset.mpr p.end_mem_support
  obtain ⟨F,FI,ext⟩ := regrow ht ho hs i S si (fun w hw => ⟨p.takeUntil w (List.mem_toFinset.mp hw),
    fun _ hz => List.mem_toFinset.mpr (p.support_takeUntil_subset_support _ hz)⟩) g inj edges
  refine ⟨i,hi,j,hj,ij,F,FI,?_,?_⟩
  · rw [ext i si]; exact finH _ (by have := (recov i si).2; omega)
  · rw [ext j sj]; exact finH _ (by omega)


variable {n : ℕ} (hn : 2 ≤ n) (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hV : Fintype.card V = 2*n-2) (hG : G.IsTournament) (hc : 2 ≤ n-(leaves D).card)

private abbrev rev {α : Type} (A : Digraph α) : Digraph α := ⟨fun x y => A.Adj y x⟩

include hW hD hV hG hc in
theorem balanced_short (hk : (leaves D).card = 8) (hs : semi G (n-5))
    (hunit : ∀ v ∈ core D, pos D v + neg D v ≤ 1)
    (hp4 : (∑ v ∈ core D, pos D v) = 4) (hm4 : (∑ v ∈ core D, neg D v) = 4)
    (size : n-1 ≤ (highOut G n).card) (lo : 16 ≤ n) (up : n ≤ 20) : Embeds D G := by
  classical
  obtain ⟨i,hi,pi⟩ := supported (C := core D) (f := pos D) (by omega)
  obtain ⟨T,ht,ho⟩ := hD
  have ce (w : W) : w ∈ core D ↔ T.degree w ≠ 1 := by
    have eq : T.neighborFinset w = univ.filter (fun z => D.Adj w z ∨ D.Adj z w) := by
      ext z
      simp only [mem_neighborFinset,mem_filter,mem_univ,true_and]
      exact ⟨adj_or_rev_orient ho,fun h => h.elim (ho.1 _ _) (fun e => (ho.1 _ _ e).symm)⟩
    simp only [core,mem_filter,mem_univ,true_and,←eq,card_neighborFinset_eq_degree]
  have sets : (↑(core D) : Set W) = {w | T.degree w ≠ 1} := Set.ext ce
  have nonempty : Nonempty {w | T.degree w ≠ 1} := ⟨⟨i,(ce i).mp hi⟩⟩
  have tree := core_isTree T ht nonempty
  rw [←sets] at tree
  let C : Digraph ↥(core D) := ⟨fun x y => D.Adj x.val y.val⟩
  have ct : IsOrientedTree C := ⟨T.induce (↑(core D) : Set W),tree,fun _ _ e => ho.1 _ _ e,fun _ _ e => ho.2 _ _ e⟩
  have partition : (leaves D).card + (core D).card = n := by
    simpa [leaves,core,hW] using card_filter_add_card_filter_not (s := (univ : Finset W))
      (p := fun w => (univ.filter (fun z => D.Adj w z ∨ D.Adj z w)).card=1)

  let M := univ.filter (fun x : ↥(core D) => 0 < pos D x.val)
  have count : 4 ≤ M.card := by
    have eq : (∑ x : ↥(core D), pos D x.val) = 4 := by
      change (∑ x ∈ (core D).attach, pos D x.val) = 4
      rwa [sum_attach]
    rw [←eq]
    change _ ≤ (univ.filter _).card
    rw [card_filter]
    apply sum_le_sum
    intro x _
    have := hunit x.val x.property
    split <;> omega
  have cw := Fintype.card_coe (core D)
  have co : C.IsOrientation (T.induce (↑(core D) : Set W)) :=
    ⟨fun _ _ e => ho.1 _ _ e,fun _ _ e => ho.2 _ _ e⟩
  obtain ⟨x,hx,y,hy,xy,f,inj,fx,fy⟩ := embed_close_pair tree co hG M count (by change Fintype.card ↥(core D) ≤ 12; omega)
    (highOut G n) (by omega) (fun v => ⟨(show Fintype.card ↥(core D) ≤ n-5 by omega).trans (hs v).1,
      (show Fintype.card ↥(core D) ≤ n-5 by omega).trans (hs v).2⟩)
  apply embeds_balanced_pinned hW ⟨T,ht,ho⟩ hV hG hc hk hs hunit hp4 hm4 f inj
    (fun _ _ e => f.map_adj' e) x y xy (mem_filter.mp hx).2 (mem_filter.mp hy).2
  intro w hw
  rcases mem_insert.mp hw with h|h
  · subst w; exact (mem_filter.mp fx).2
  · rw [mem_singleton] at h; subst w; exact (mem_filter.mp fy).2

include hn hW hD hV hG hc in
theorem embeds_eight_short
    (lo : 16 ≤ n) (up : n ≤ 20)
    (hk : (leaves D).card = 8) (hs : semi G (n-5))
    (hunit : ∀ v ∈ core D, pos D v + neg D v ≤ 1) : Embeds D G := by
  classical
  by_cases hp : (∑ v ∈ core D, pos D v) = 4
  · have part := leaf_partition_sum D hW hD hc
    change (leaves D).card = ∑ p ∈ core D, (pos D p + neg D p) at part
    rw [sum_add_distrib] at part
    have hm : (∑ v ∈ core D, neg D v) = 4 := by omega
    let : DecidableRel (rev G).Adj := fun x y => inferInstanceAs (Decidable (G.Adj y x))
    let : DecidableRel (rev D).Adj := fun x y => inferInstanceAs (Decidable (D.Adj y x))
    have hgr : (rev G).IsTournament := ⟨hG.1,fun x y h => hG.2 y x h.symm⟩
    have cover : (univ : Finset V) ⊆ highOut G n ∪ highOut (rev G) n := by
      intro x hx
      have eq := degree_sum_finset hG univ x hx
      rw [card_univ,hV] at eq
      simp only [highOut,mem_union,mem_filter,mem_univ,true_and]
      change n-1 ≤ _ ∨ n-1 ≤ (univ.filter (fun z => G.Adj z x)).card
      omega
    have total := (card_le_card cover).trans (card_union_le _ _)
    rw [card_univ,hV] at total
    by_cases sz : n-1 ≤ (highOut G n).card
    · exact balanced_short hW hD hV hG hc hk hs hunit hp hm sz lo up
    · have szr : n-1 ≤ (highOut (rev G) n).card := by omega
      have l : leaves (rev D) = leaves D := by
        ext x; simp only [leaves,mem_filter,mem_univ,true_and]; simp only [or_comm]
      have c : core (rev D) = core D := by
        ext x; simp only [core,mem_filter,mem_univ,true_and]; simp only [or_comm]
      have p (x : W) : pos (rev D) x = neg D x := by unfold pos neg; rw [l]
      have q (x : W) : neg (rev D) x = pos D x := by unfold pos neg; rw [l]
      have tr : IsOrientedTree (rev D) := by
        obtain ⟨T,ht,ho⟩ := hD
        exact ⟨T,ht,(fun x y h => (ho.1 y x h).symm),fun x y e => ho.2 y x e.symm⟩
      obtain ⟨f,inj⟩ := balanced_short hW tr hV hgr (by rwa [l]) (by rwa [l])
        (fun x => ⟨(hs x).2,(hs x).1⟩) (by simpa only [c,p,q,Nat.add_comm] using hunit)
        (by simpa only [c,p] using hm) (by simpa only [c,q] using hp) szr lo up
      exact ⟨⟨f.toFun,fun {_ _} h => f.map_adj' h⟩,inj⟩
  · exact embeds_singletons_eight_unbalanced hn hW hD hV hG hc hp hk hs hunit

include hW hD hV hG hc in
theorem embeds_eight_H2 (cap : n+4 ≤ 3*(leaves D).card)
    (hk : (leaves D).card = 8) (hs : semi G (n-5))
    (hunit : ∀ v ∈ core D, pos D v + neg D v ≤ 1) : Embeds D G := by
  classical
  have partition : (leaves D).card + (core D).card = n := by
    simpa [leaves,core,hW] using card_filter_add_card_filter_not (s := (univ : Finset W))
      (p := fun w => (univ.filter (fun z => D.Adj w z ∨ D.Adj z w)).card=1)
  have part := leaf_partition_sum D hW hD hc
  change (leaves D).card = ∑ p ∈ core D, (pos D p + neg D p) at part
  have upper := sum_le_sum hunit
  rw [sum_const,smul_eq_mul,mul_one] at upper
  exact embeds_eight_short (by omega) hW hD hV hG hc (by omega) (by omega) hk hs hunit
end Sumner.Short
#print axioms Sumner.Short.closePins
#print axioms Sumner.Short.sixPath
#print axioms Sumner.Short.regrow
#print axioms Sumner.Short.embed_close_pair
#print axioms Sumner.Short.balanced_short
#print axioms Sumner.Short.embeds_eight_short
#print axioms Sumner.Short.embeds_eight_H2
