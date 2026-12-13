import Batch
/- BURR-P02.1.3. Requires Batch.lean from 5875ccdc. The only extra hypothesis
   in largeGirth is acyclicity on all sets of size less than k. -/
namespace BurrP1.Batch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open SimpleGraph
open scoped Classical
variable {k : ℕ} (T : Digraph (Fin k))

def FitsBudget (U : Set (Fin k)) := ∃ c ≤ 2*U.ncard-2, Plan T U c

/-- The removed group may have several different parents. -/
structure Peel (U B : Set (Fin k)) (d : ℕ) : Prop where
  sub : B ⊂ U
  conn : ((fromRel T.Adj).induce B).Connected
  pos : 0 < d
  group : ∃ b, Group T b B U (d-1)

variable {U B C : Set (Fin k)} {d e : ℕ}

theorem Peel.restore {T : Digraph (Fin k)} (p : Peel T U B d)
    {c : ℕ} (base : Plan T B c) : Plan T U (c+(2*(d-1)+1)) := by
  obtain ⟨b,g⟩ := p.group
  exact .step base p.conn p.sub.1 g

theorem saveOne (p : Peel T U B d) (cost : d ≤ (U \ B).ncard)
    (size : 2 ≤ B.ncard) (base : FitsBudget T B) :
    ∃ c < 2*U.ncard-2, Plan T U c := by
  obtain ⟨c,hc,h⟩ := base
  have := p.pos
  rw [Set.ncard_sdiff p.sub.1] at cost
  exact ⟨_,by omega,p.restore h⟩

theorem recover (p : Peel T U B d) (q : Peel T B C e)
    (debt : d ≤ (U \ B).ncard+1) (saving : e ≤ (B \ C).ncard)
    (size : 2 ≤ C.ncard) (base : FitsBudget T C) : FitsBudget T U := by
  obtain ⟨c,hc,h⟩ := saveOne T q saving size base
  have := p.pos
  have lt := Set.ncard_lt_ncard p.sub
  rw [Set.ncard_sdiff p.sub.1] at debt
  exact ⟨_,by omega,p.restore h⟩

/-- A local description of the needed shapes. No inductive plan appears here. -/
def Local (U : Set (Fin k)) :=
  (∃ x d, Peel T U {x} d ∧ d ≤ (U \ {x}).ncard) ∨
  (∃ x B d e, Peel T U B d ∧ Peel T B {x} e ∧
    d ≤ (U \ B).ncard ∧ e ≤ (B \ {x}).ncard) ∨
  (∃ r s : ℕ, 0 < r ∧ 0 < s ∧ U.ncard = r+s+2 ∧
    ∃ f : ↥U ↪ BurrExchange.Shape r s, ∀ i j : ↥U, T.Adj i.val j.val →
      BurrExchange.shapeAdj true (f i) (f j)) ∨
  (∃ B d, Peel T U B d ∧ d ≤ (U \ B).ncard ∧ 2 ≤ B.ncard) ∨
  (∃ B C d e, Peel T U B d ∧ Peel T B C e ∧ d ≤ (U \ B).ncard+1 ∧
     e ≤ (B \ C).ncard ∧ 2 ≤ C.ncard)

theorem construct (loc : ∀ W : Set (Fin k), 2 ≤ W.ncard →
      ((fromRel T.Adj).induce W).Connected → Local T W)
    (sz : 2 ≤ U.ncard) (con : ((fromRel T.Adj).induce U).Connected) :
    FitsBudget T U := by
  induction U using WellFounded.induction (measure (fun S : Set (Fin k) => S.ncard)).wf with
  | h A ih =>
    rcases loc A sz con with ⟨x,d,p,h⟩ | ⟨x,B,d,e,p,q,h,l⟩ |
        ⟨r,s,hr,hs,eq,f,fit⟩ | ⟨B,d,p,h,t⟩ | ⟨B,C,d,e,p,q,h,l,t⟩
    · rw [Set.ncard_sdiff p.sub.1, Set.ncard_singleton] at h
      have := p.pos
      exact ⟨_,by omega,p.restore (.single x)⟩
    · rw [Set.ncard_sdiff p.sub.1] at h
      rw [Set.ncard_sdiff q.sub.1, Set.ncard_singleton] at l
      have := p.pos
      have := q.pos
      exact ⟨_,by omega,p.restore (q.restore (.single x))⟩
    · exact ⟨2*(r+s)+2,by omega,.pair hr hs f fit⟩
    · obtain ⟨c,hc,g⟩ := saveOne T p h t (ih B (Set.ncard_lt_ncard p.sub) t p.conn)
      exact ⟨c,hc.le,g⟩
    · exact recover T p q h l t (ih C (Set.ncard_lt_ncard (q.sub.trans p.sub)) t q.conn)

theorem reduce {V : Type} [Fintype V] (D : Digraph V) (hk : 2 ≤ k)
    (ht : IsOrientedTree T)
    (loc : ∀ W : Set (Fin k), 2 ≤ W.ncard →
      ((fromRel T.Adj).induce W).Connected → Local T W)
    (ac : ∀ W : Set V, W.ncard < k → ((fromRel D.Adj).induce W).IsAcyclic)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  have n : (Set.univ : Set (Fin k)).ncard = k := by simp [Set.ncard_univ]
  have conn := ht.2.connected.map (induceUnivIso _).symm.toHom (induceUnivIso _).symm.surjective
  obtain ⟨c,h,p⟩ := construct T loc (by rwa [n]) conn
  rw [n] at h
  exact certified T D ht ac p h chi

end BurrP1.Batch
namespace BurrP1.Batch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
open SimpleGraph
open scoped Classical
variable {X : Type} [Fintype X] (G : SimpleGraph X) {U B : Set X} {x y : X}
def Tip (U : Set X) (x y : X) :=
  x ∈ U ∧ y ∈ U ∧ G.Adj x y ∧ ∀ z ∈ U, G.Adj x z → z = y

omit [Fintype X] in
theorem trim (tr : (G.induce U).IsTree) (sub : B ⊆ U)
    (leaves : ∀ z ∈ U, z ∉ B → ∃ p ∈ B, Tip G U z p) :
    (G.induce B).IsTree := by
  let L := {z : ↥U | z.val ∉ B}
  have h : ((G.induce U).induce Lᶜ).IsTree := by
    apply prunedTree _ tr
    intro z hz
    obtain ⟨p,hp,_,_,a,unique⟩ := leaves _ z.property hz
    refine ⟨⟨p,sub hp⟩,fun e => e hp,?_⟩
    intro u
    exact ⟨fun e => Subtype.ext (unique _ u.property e),by rintro rfl; exact a⟩
  let F : ((G.induce U).induce Lᶜ) →g G.induce B :=
    ⟨fun z => ⟨z.val.val,not_not.mp z.property⟩,fun e => e⟩
  exact ⟨h.connected.map F (fun z => ⟨⟨⟨z.val,sub z.property⟩,fun a => a z.property⟩,rfl⟩),
    tr.isAcyclic.comap (induceHomOfLE G sub).toHom (induceHomOfLE G sub).injective⟩

theorem tips (tr : (G.induce U).IsTree) (n : 2 ≤ U.ncard) :
    ∃ x y, x ≠ y ∧ (∃ a, Tip G U x a) ∧ ∃ b, Tip G U y b := by
  classical
  obtain ⟨u,hu,v,hv,ne⟩ := (Set.one_lt_ncard (s:=U)).mp n
  let : Nontrivial ↥U := ⟨⟨⟨u,hu⟩,⟨v,hv⟩,fun e => ne (congrArg Subtype.val e)⟩⟩
  obtain ⟨p,q,neq,l,r⟩ := tr.exists_ne_and_degree_eq_one
  have aux (z : ↥U) (e : (G.induce U).degree z = 1) : ∃ a, Tip G U z.val a := by
    obtain ⟨a,ha,one⟩ := degree_eq_one_iff_existsUnique_adj.mp e
    exact ⟨a.val,z.property,a.property,ha,fun w hw ew =>
      congrArg Subtype.val (one ⟨w,hw⟩ ew)⟩
  exact ⟨_,_,fun h => neq (Subtype.ext h),aux p l,aux q r⟩

/-- If there are only two ends and at least three core vertices, pruning
one end exposes a new end. This avoids a path classification theorem. -/
theorem expose {q : X} (tr : (G.induce U).IsTree) (n : 3 ≤ U.ncard)
    (tx : Tip G U x q) (only : ∀ z t, Tip G U z t → z = x ∨ z = y) :
    q ≠ y ∧ ∃ t, Tip G (U \ {x}) q t := by
  let W := U \ {x}
  have sub : W ⊆ U := Set.sdiff_subset
  have tr' : (G.induce W).IsTree := by
    apply trim G tr sub
    intro z hz no
    have e : z = x := by by_contra h; exact no ⟨hz,h⟩
    subst z
    exact ⟨q,⟨tx.2.1,tx.2.2.1.ne.symm⟩,tx⟩
  have size : 2 ≤ W.ncard := by
    unfold W
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr tx.1),Set.ncard_singleton]; omega
  obtain ⟨a,b,ne,pa,pb⟩ := tips G tr' size
  obtain ⟨z,hz,t,ht⟩ : ∃ z, z ≠ y ∧ ∃ t, Tip G W z t := by
    by_cases e : a = y
    · exact ⟨b,by subst a; exact ne.symm,pb⟩
    exact ⟨a,e,pa⟩
  have eq : z = q := by
    by_contra h
    apply hz
    refine (only z t ⟨sub ht.1,sub ht.2.1,ht.2.2.1,?_⟩).resolve_left ht.1.2
    intro w hw ew
    exact ht.2.2.2 w ⟨hw,fun he => h (tx.2.2.2 _ (sub ht.1) (by
      change w = x at he; subst w; exact ew.symm))⟩ ew
  subst z
  exact ⟨hz,t,ht⟩

end BurrP1.Batch
namespace BurrP1.Batch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open SimpleGraph
open scoped Classical
variable {k : ℕ} (T : Digraph (Fin k))
local notation "G" => (fromRel T.Adj)
variable {U H B : Set (Fin k)} {p q x y : Fin k} {b : Bool}

structure Core (U H : Set (Fin k)) : Prop where
  sub : H ⊆ U
  tree : ((G).induce H).IsTree
  outer : ∀ z ∈ U, z ∉ H → ∃ t ∈ H, Tip G U z t

theorem minimalCore (tr : ((G).induce U).IsTree) :
    ∃ H, Core T U H ∧ ∀ p q, Tip G H p q → ∃ z ∈ U, z ∉ H ∧ (G).Adj p z := by
  classical
  let S := Finset.univ.filter (Core T U)
  have ne : S.Nonempty := ⟨U,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Set.Subset.refl _,tr,
    fun _ h hn => (hn h).elim⟩⟩
  obtain ⟨H,hH,low⟩ := S.exists_min_image Set.ncard ne
  have c := (Finset.mem_filter.mp hH).2
  refine ⟨H,c,?_⟩
  intro p q tip
  by_contra! no
  have sub : H \ {p} ⊆ U := Set.sdiff_subset.trans c.sub
  have r : Core T U (H \ {p}) := by
    have out : ∀ z ∈ U, z ∉ H \ {p} → ∃ t ∈ H \ {p}, Tip G U z t := by
      intro z hz notin
      by_cases eq : z = p
      · subst z
        refine ⟨q,⟨tip.2.1,tip.2.2.1.ne.symm⟩,hz,c.sub tip.2.1,tip.2.2.1,?_⟩
        intro w hw a
        exact tip.2.2.2 _ (by by_contra h; exact no w hw h a) a
      have zh : z ∉ H := fun h => notin ⟨h,eq⟩
      obtain ⟨t,ht,u⟩ := c.outer z hz zh
      exact ⟨t,⟨ht,fun e => no z hz zh (by change t=p at e; subst t; exact u.2.2.1.symm)⟩,u⟩
    exact ⟨sub,trim G tr sub out,out⟩
  have m := low _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩)
  exact (Set.ncard_lt_ncard (show H \ {p} ⊂ H from
    ⟨Set.sdiff_subset,fun h => (h tip.1).2 rfl⟩)).not_ge m

def fan (U H : Set (Fin k)) (p : Fin k) (b : Bool) :=
  {z | z ∈ U ∧ z ∉ H ∧ arc T b p z}

theorem arcAdj (ht : IsOrientedTree T) (a : arc T b p q) : (G).Adj p q := by
  apply adj T b _ a
  rintro rfl
  cases b <;> exact ht.1 _ _ a a

theorem sign (a : (G).Adj p q) : ∃ b, arc T b p q := by
  rcases ((fromRel_adj _ _ _).mp a).2 with h|h
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

theorem fanTip (ht : IsOrientedTree T) (c : Core T U H) (hp : p ∈ H)
    (hz : x ∈ fan T U H p b) : Tip G U x p := by
  obtain ⟨t,_,u⟩ := c.outer _ hz.1 hz.2.1
  rwa [u.2.2.2 p (c.sub hp) (arcAdj T ht hz.2.2).symm]

theorem mkPeel (tr : ((G).induce U).IsTree) (sub : B ⊆ U) (ne : ∃ z ∈ U, z ∉ B)
    {d : ℕ} (pos : 0 < d)
    (out : ∀ z ∈ U, z ∉ B → ∃ t ∈ B, Tip G U z t ∧ arc T b t z ∧
       {w | w ∈ U ∧ arc T b t w}.ncard ≤ d) : Peel T U B d := by
  obtain ⟨z,hz,no⟩ := ne
  refine ⟨⟨sub,fun h => no (h hz)⟩,(trim G tr sub ?_).connected,pos,b,?_⟩
  · intro w hw n
    obtain ⟨t,l,r,_⟩ := out w hw n
    exact ⟨t,l,r⟩
  · intro w hw n
    obtain ⟨t,l,r,a,bnd⟩ := out w hw n
    exact ⟨t,l,a,r.2.2.2,by rwa [Nat.sub_add_cancel pos]⟩

theorem peelFan (tr : ((G).induce U).IsTree) (ht : IsOrientedTree T)
    (c : Core T U H) (hp : p ∈ H) (ne : (fan T U H p b).Nonempty)
    {d : ℕ} (bound : {w | w ∈ U ∧ arc T b p w}.ncard ≤ d) :
    Peel T U (U \ fan T U H p b) d := by
  obtain ⟨z,hz⟩ := ne
  have pos : 0 < d := lt_of_lt_of_le ((Set.ncard_pos (s:={w | w ∈ U ∧ arc T b p w})).mpr
    ⟨z,hz.1,hz.2.2⟩) bound
  apply mkPeel T (b:=b) tr Set.sdiff_subset ⟨z,hz.1,fun h => h.2 hz⟩ pos
  intro w hw no
  have f : w ∈ fan T U H p b := by by_contra h; exact no ⟨hw,h⟩
  exact ⟨p,⟨c.sub hp,fun h => h.2.1 hp⟩,fanTip T ht c hp f,f.2.2,bound⟩

theorem pairPeel (tr : ((G).induce U).IsTree) (ht : IsOrientedTree T) (c : Core T U H)
    (pp : Tip G H p q) (xx : Tip G H x y) (diff : p ≠ x)
    (l : (fan T U H p b).Nonempty) (r : (fan T U H x b).Nonempty) :
    ∃ B d, Peel T U B d ∧ d ≤ (U \ B).ncard ∧ 2 ≤ B.ncard := by
  let L := fan T U H p b
  let R := fan T U H x b
  let W := U \ (L ∪ R)
  have hw : H ⊆ W := fun _ h => ⟨c.sub h,fun e => e.elim (fun u => u.2.1 h) (fun u => u.2.1 h)⟩
  have size := (Set.one_lt_ncard (s:=W)).mpr ⟨p,hw pp.1,x,hw xx.1,diff⟩
  have aux {a t v} (u : Tip G H a t) (vH : v ∈ H) (av : a ≠ v)
      (far : (fan T U H v b).Nonempty)
      (sub : fan T U H a b ⊆ U \ W) (sub' : fan T U H v b ⊆ U \ W) :
      {z | z ∈ U ∧ arc T b a z}.ncard ≤ (U \ W).ncard := by
    obtain ⟨z,hz⟩ := far
    have less : (fan T U H a b).ncard < (U \ W).ncard := by
      refine Set.ncard_lt_ncard ?_
      refine ⟨sub,fun h => av ?_⟩
      exact (fanTip T ht c vH hz).2.2.2 _ (c.sub u.1) (arcAdj T ht (h (sub' hz)).2.2).symm
    have incl : {z | z ∈ U ∧ arc T b a z} ⊆ insert t (fan T U H a b) := by
      intro i hi
      by_cases h : i ∈ H
      · exact Or.inl (u.2.2.2 _ h (arcAdj T ht hi.2))
      exact Or.inr ⟨hi.1,h,hi.2⟩
    exact (Set.ncard_le_ncard incl).trans ((Set.ncard_insert_le _ _).trans less)
  have ls : L ⊆ U \ W := fun _ h => ⟨h.1,fun e => e.2 (.inl h)⟩
  have rs : R ⊆ U \ W := fun _ h => ⟨h.1,fun e => e.2 (.inr h)⟩
  obtain ⟨z,hz⟩ := l
  have pos := (Set.ncard_pos (s:=U \ W)).mpr ⟨z,ls hz⟩
  refine ⟨W,_,mkPeel T (b:=b) tr Set.sdiff_subset ⟨z,ls hz⟩ pos ?_,le_rfl,size⟩
  intro w h n
  have wh : w ∈ L ∪ R := by by_contra e; exact n ⟨h,e⟩
  rcases wh with a|a
  · exact ⟨p,hw pp.1,fanTip T ht c pp.1 a,a.2.2,aux pp xx.1 diff r ls rs⟩
  · exact ⟨x,hw xx.1,fanTip T ht c xx.1 a,a.2.2,aux xx pp.1 diff.symm ⟨z,hz⟩ rs ls⟩

end BurrP1.Batch
namespace BurrP1.Batch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open SimpleGraph
open scoped Classical
variable {k : ℕ} (T : Digraph (Fin k))
local notation "G" => (fromRel T.Adj)
variable {U H B : Set (Fin k)} {p q x y : Fin k} {b : Bool}

theorem oneColour (ht : IsOrientedTree T) (tr : ((G).induce U).IsTree)
    (c : Core T U {p}) (ne : (fan T U {p} p b).Nonempty) :
    Peel T U (U \ fan T U {p} p b) (U \ (U \ fan T U {p} p b)).ncard := by
  apply peelFan T tr ht c (Set.mem_singleton p) ne
  refine Set.ncard_le_ncard ?_
  intro w hw
  exact ⟨hw.1,fun h => h.2 ⟨hw.1,(arcAdj T ht hw.2).ne.symm,hw.2⟩⟩

theorem starLocal (ht : IsOrientedTree T) (tr : ((G).induce U).IsTree)
    (c : Core T U {p}) (sz : 2 ≤ U.ncard) : Local T U := by
  have hp := c.sub (Set.mem_singleton p)
  have one (w) (hw : w ∈ U) (e : w ≠ p) : ∃ b, arc T b p w := by
    obtain ⟨t,ht',a⟩ := c.outer w hw e
    rw [Set.mem_singleton_iff.mp ht'] at a
    exact sign T a.2.2.1.symm
  obtain ⟨w,hw,e⟩ : ∃ w ∈ U, w ≠ p := by
    by_contra! no
    have := (Set.ncard_le_one (s:=U)).mpr (fun a ha b hb => (no a ha).trans (no b hb).symm)
    omega
  obtain ⟨b,a⟩ := one _ hw e
  let B := U \ fan T U {p} p b
  have peel : Peel T U B (U \ B).ncard := oneColour T ht tr c ⟨w,hw,e,a⟩
  by_cases h : B = {p}
  · left; exact ⟨p,_,h ▸ peel,by rw [← h]⟩
  right; left
  have hpb : p ∈ B := ⟨hp,fun f => f.2.1 rfl⟩
  have pos : 0 < (B \ {p}).ncard := by
    by_contra! no
    have eq : B \ {p} = ∅ := (Set.ncard_eq_zero (s:=B \ {p})).mp (by omega)
    exact h (Set.Subset.antisymm (fun z hz => by
      by_contra hn
      exact Set.notMem_empty z (eq ▸ (show z ∈ B \ {p} from ⟨hz,hn⟩))) (Set.singleton_subset_iff.mpr hpb))
  obtain ⟨v,hv,nv⟩ := (Set.ncard_pos (s:=B \ {p})).mp pos
  refine ⟨p,B,_,_,peel,mkPeel T (b := !b) ⟨peel.conn,ht.2.isAcyclic.induce B⟩
    (Set.singleton_subset_iff.mpr hpb) ⟨v,hv,nv⟩ pos ?_,le_rfl,le_rfl⟩
  intro z hz no
  obtain ⟨t,ht',tip⟩ := c.outer _ hz.1 no
  rw [Set.mem_singleton_iff.mp ht'] at tip
  refine ⟨p,rfl,⟨hz,hpb,tip.2.2.1,fun u hu => tip.2.2.2 u hu.1⟩,?_,?_⟩
  · obtain ⟨d,ad⟩ := one z hz.1 no
    have db : d ≠ b := by rintro rfl; exact hz.2 ⟨hz.1,no,ad⟩
    have : d = !b := by cases b <;> cases d <;> first | rfl | exact (db rfl).elim
    rwa [← this]
  · exact Set.ncard_le_ncard (fun u hu => ⟨hu.1,(arcAdj T ht hu.2).ne.symm⟩)

open BurrExchange
theorem doubleLocal (ht : IsOrientedTree T) (c : Core T U H)
    (hx : x ∈ H) (hy : y ∈ H) (xy : x ≠ y)
    (pure : (∀ u ∈ U, (G).Adj x u → T.Adj x u) ∧
      (∀ u ∈ U, (G).Adj y u → T.Adj u y))
    (size : H.ncard = 2)
    (l : (fan T U H x true).Nonempty) (r : (fan T U H y false).Nonempty) :
    Local T U := by
  classical
  let L := fan T U H x true
  let R := fan T U H y false
  have dis : Disjoint L R := Set.disjoint_left.mpr fun z a b =>
    xy ((fanTip T ht c hy b).2.2.2 x (c.sub hx) (arcAdj T ht a.2.2).symm)
  have two : H = {x,y} := by
    exact (Set.eq_of_subset_of_ncard_le (show ({x,y} : Set (Fin k)) ⊆ H from
      Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)) (by rw [Set.ncard_pair xy,size])).symm
  have part (z) (h : z ∈ U) (nz : z ∉ H) : z ∈ L ∪ R := by
    obtain ⟨t,tH,a⟩ := c.outer z h nz
    rw [two] at tH
    rcases tH with rfl|e
    · exact .inl ⟨h,nz,pure.1 z h a.2.2.1.symm⟩
    · rw [Set.mem_singleton_iff.mp e] at a
      exact .inr ⟨h,nz,pure.2 z h a.2.2.1.symm⟩
  have card : U.ncard = L.ncard + R.ncard + 2 := by
    have eq : U = (L ∪ R) ∪ H := by
      ext z
      exact ⟨fun h => or_iff_not_imp_right.mpr (part z h),
        fun h => h.elim (fun a => a.elim (fun l => l.1) (fun r => r.1)) (fun b => c.sub b)⟩
    have ds : Disjoint (L ∪ R) H := Set.disjoint_left.mpr fun _ h e =>
      h.elim (fun l => l.2.1 e) (fun r => r.2.1 e)
    rw [eq,Set.ncard_union_eq ds,Set.ncard_union_eq dis,size]
  let left := Fintype.equivFinOfCardEq (show Fintype.card ↥L = L.ncard by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq])
  let right := Fintype.equivFinOfCardEq (show Fintype.card ↥R = R.ncard by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq])
  let f (z : ↥U) : Shape L.ncard R.ncard :=
    if h : z.val ∈ L then .inr (.inl (left ⟨z.val,h⟩))
    else if h : z.val ∈ R then .inr (.inr (right ⟨z.val,h⟩))
    else if z.val = x then .inl 0 else .inl 1
  have casesF (z : ↥U) : (z.val = x ∧ f z = .inl 0) ∨ (z.val = y ∧ f z = .inl 1) ∨
      (∃ u : ↥L, z.val=u.val ∧ f z = .inr (.inl (left u))) ∨
      (∃ v : ↥R, z.val=v.val ∧ f z = .inr (.inr (right v))) := by
    by_cases a : z.val ∈ L
    · exact .inr (.inr (.inl ⟨⟨_,a⟩,rfl,by simp [f,a]⟩))
    by_cases b : z.val ∈ R
    · exact .inr (.inr (.inr ⟨⟨_,b⟩,rfl,by simp [f,a,b]⟩))
    have h : z.val ∈ H := by by_contra no; exact (part _ z.property no).elim a b
    rw [two] at h
    rcases h with h|h
    · exact .inl ⟨h,by simp only [f,dif_neg a,dif_neg b]; simp [h]⟩
    · have eq := Set.mem_singleton_iff.mp h
      exact .inr (.inl ⟨eq,by simp only [f,dif_neg a,dif_neg b]; simp [eq,xy.symm]⟩)
  have inj : Function.Injective f := by
    intro i j e
    apply Subtype.ext
    rcases casesF i with ⟨a,h⟩|⟨a,h⟩|⟨u,a,h⟩|⟨u,a,h⟩ <;>
      rcases casesF j with ⟨b,g⟩|⟨b,g⟩|⟨v,b,g⟩|⟨v,b,g⟩ <;>
      rw [a,b] <;> rw [h,g] at e <;> simp at e <;> first | rfl | subst v; rfl
  refine .inr (.inr (.inl ⟨L.ncard,R.ncard,(Set.ncard_pos (s:=L)).mpr l,
    (Set.ncard_pos (s:=R)).mpr r,card,⟨f,inj⟩,?_⟩))
  intro i j a
  change shapeAdj true (f i) (f j)
  have edge := arcAdj T ht (b:=true) a
  have fx {z : ↥U} (e : z.val = x) : f z = .inl 0 := by
    have n : z.val ∉ L := fun h => h.2.1 (e.symm ▸ hx)
    have m : z.val ∉ R := fun h => h.2.1 (e.symm ▸ hx)
    simp only [f,dif_neg n,dif_neg m]; simp [e]
  have fy {z : ↥U} (e : z.val = y) : f z = .inl 1 := by
    have n : z.val ∉ L := fun h => h.2.1 (e.symm ▸ hy)
    have m : z.val ∉ R := fun h => h.2.1 (e.symm ▸ hy)
    simp only [f,dif_neg n,dif_neg m]; simp [e,xy.symm]
  rcases casesF i with ⟨e,h⟩|⟨e,h⟩|⟨u,e,h⟩|⟨v,e,h⟩
  · rw [h]
    rcases casesF j with ⟨t,g⟩|⟨t,g⟩|⟨u,t,g⟩|⟨v,t,g⟩
    · exact (edge.ne (e.trans t.symm)).elim
    · rw [g]; exact ⟨rfl,rfl⟩
    · rw [g]; exact ⟨rfl,rfl⟩
    · rw [t] at edge
      exact (xy (e.symm.trans ((fanTip T ht c hy v.property).2.2.2 _ i.property edge.symm))).elim
  · rw [e] at a edge
    exact (ht.1 _ _ a (pure.2 _ j.property edge)).elim
  · rw [e] at edge a
    have t := (fanTip T ht c hx u.property).2.2.2 _ j.property edge
    rw [t] at a
    exact (ht.1 _ _ a u.property.2.2).elim
  · rw [e] at edge
    rw [h,fy ((fanTip T ht c hy v.property).2.2.2 _ j.property edge)]
    exact ⟨rfl,rfl⟩

end BurrP1.Batch
namespace BurrP1.Batch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open SimpleGraph
open scoped Classical
variable {k : ℕ} (T : Digraph (Fin k))
local notation "G" => (fromRel T.Adj)
variable {U H B : Set (Fin k)} {p q x y : Fin k} {b : Bool}

def Pure (U : Set (Fin k)) (p : Fin k) (b : Bool) :=
  ∀ z ∈ U, (G).Adj p z → arc T b p z

def Cheap (U : Set (Fin k)) :=
  ∃ B d, Peel T U B d ∧ d ≤ (U \ B).ncard ∧ 2 ≤ B.ncard

theorem cheapFan (tr : (G).induce U |>.IsTree) (ht : IsOrientedTree T) (c : Core T U H)
    (tip : Tip G H p q) (ne : (fan T U H p b).Nonempty) (no : ¬arc T b p q) :
    Cheap T U := by
  let W := U \ fan T U H p b
  have hw : H ⊆ W := fun _ h => ⟨c.sub h,fun e => e.2.1 h⟩
  refine ⟨W,(U \ W).ncard,peelFan T tr ht c tip.1 ne ?_,le_rfl,
     (Set.one_lt_ncard (s:=W)).mpr ⟨p,hw tip.1,q,hw tip.2.1,tip.2.2.1.ne⟩⟩
  refine Set.ncard_le_ncard ?_
  intro z hz
  refine ⟨hz.1, fun f => f.2 ⟨hz.1,?_,hz.2⟩⟩
  intro h
  have e := tip.2.2.2 _ h (arcAdj T ht hz.2)
  exact no (e ▸ hz.2)

theorem allPure (tr : ((G).induce U).IsTree) (ht : IsOrientedTree T) (c : Core T U H)
    (tip : Tip G H p q) (no : ¬Cheap T U) (a : arc T b p q) : Pure T U p b := by
  intro z hz e
  by_contra h
  obtain ⟨d,r⟩ := sign T e
  have nh : z ∉ H := by
    intro g
    have eq := tip.2.2.2 _ g e
    subst z; exact h a
  apply no (cheapFan T tr ht c tip ⟨z,hz,nh,r⟩ ?_)
  intro f
  have diff : d ≠ b := by rintro rfl; exact h r
  cases d <;> cases b <;> first | exact (diff rfl).elim | exact ht.1 _ _ a f

theorem pathLocal (tr : ((G).induce U).IsTree) (ht : IsOrientedTree T) (c : Core T U H)
    (n : 3 ≤ H.ncard) (tx : Tip G H x q) (ty : Tip G H y p)
    (px : Pure T U x true) (py : Pure T U y false)
    (l : (fan T U H x true).Nonempty)
    (r : (fan T U H y false).Nonempty)
    (only : ∀ z t, Tip G H z t → z = x ∨ z = y) :
    Local T U := by
  obtain ⟨diff,t,nt⟩ := expose G c.tree n tx only
  let J := H \ {x}
  let F := fan T U H x true
  let W := U \ F
  have hw : H ⊆ W := fun _ h => ⟨c.sub h,fun f => f.2.1 h⟩
  have pos : 0 < (U \ W).ncard := by
    obtain ⟨z,hz⟩ := l
    exact (Set.ncard_pos (s:=U \ W)).mpr ⟨z,hz.1,fun f => f.2 hz⟩
  have peel : Peel T U W ((U \ W).ncard+1) := by
    apply peelFan T tr ht c tx.1 l
    refine le_trans (Set.ncard_le_ncard (t:=insert q (U \ W)) ?_) (Set.ncard_insert_le _ _)
    intro z hz
    by_cases h : z ∈ H
    · exact Or.inl (tx.2.2.2 _ h (arcAdj T ht hz.2))
    exact Or.inr ⟨hz.1,fun f => f.2 ⟨hz.1,h,hz.2⟩⟩
  have wt : ((G).induce W).IsTree := ⟨peel.conn,ht.2.isAcyclic.induce _⟩
  have cj : Core T W J := by
    have sub : J ⊆ W := Set.sdiff_subset.trans hw
    have out : ∀ z ∈ W, z ∉ J → ∃ u ∈ J, Tip G W z u := by
      intro z hz hn
      by_cases h : z = x
      · subst z
        refine ⟨q,nt.1,hz,hw tx.2.1,tx.2.2.1,?_⟩
        intro w h a
        exact tx.2.2.2 _ (by by_contra nh; exact h.2 ⟨h.1,nh,px _ h.1 a⟩) a
      have zh : z ∉ H := fun u => hn ⟨u,h⟩
      obtain ⟨u,hu,f⟩ := c.outer _ hz.1 zh
      have ux : u ≠ x := by
        rintro rfl
        exact hz.2 ⟨hz.1,zh,px _ hz.1 f.2.2.1.symm⟩
      exact ⟨u,⟨hu,ux⟩,hz,hw hu,f.2.2.1,fun a ha => f.2.2.2 a ha.1⟩
    exact ⟨sub,trim G wt sub out,out⟩
  have xy : x ≠ y := by
    intro h
    have e := tx.2.2.1
    exact ht.1 _ _ (px _ (c.sub tx.2.1) e) (by
      have a := py _ (c.sub tx.2.1) (h ▸ e); rw [← h] at a; exact a)
  have yp : p ≠ x := by
    intro h
    have e := ty.2.2.1.symm
    rw [h] at e
    exact diff (tx.2.2.2 y ty.1 e).symm
  have ytip : Tip G J y p :=
    ⟨⟨ty.1,xy.symm⟩,⟨ty.2.1,yp⟩,ty.2.2.1,fun u hu => ty.2.2.2 _ hu.1⟩
  have ql : (fan T W J q false).Nonempty :=
    ⟨x,hw tx.1,fun e => e.2 rfl,px _ (c.sub tx.2.1) tx.2.2.1⟩
  have yr : (fan T W J y false).Nonempty := by
    obtain ⟨z,hz⟩ := r
    exact ⟨z,⟨hz.1,fun f => xy ((fanTip T ht c ty.1 hz).2.2.2 x (c.sub tx.1)
      (arcAdj T ht f.2.2).symm)⟩,fun a => hz.2.1 a.1,hz.2.2⟩
  have h : Cheap T W := by
    by_cases e : arc T false q t
    · exact pairPeel T wt ht cj nt ytip diff ql yr
    exact cheapFan T wt ht cj nt ql e
  obtain ⟨B,d,g,cheap,size⟩ := h
  exact .inr (.inr (.inr (.inr ⟨W,B,_,d,peel,g,le_rfl,cheap,size⟩)))

theorem splitLocal (tr : ((G).induce U).IsTree) (ht : IsOrientedTree T) (c : Core T U H)
    (leaf : ∀ a t, Tip G H a t → ∃ z ∈ U, z ∉ H ∧ (G).Adj a z)
    (no : ¬ Cheap T U) (tx : Tip G H x q) (ty : Tip G H y p)
    (xy : x ≠ y) (px : Pure T U x true) (py : Pure T U y false) :
    Local T U := by
  have more {a t b} (tip : Tip G H a t) (pur : Pure T U a b) :
      (fan T U H a b).Nonempty := by
    obtain ⟨z,h,n,e⟩ := leaf _ _ tip
    exact ⟨z,h,n,pur z h e⟩
  have l := more tx px
  have r := more ty py
  by_cases h : 3 ≤ H.ncard
  · apply pathLocal T tr ht c h tx ty px py l r
    intro z t tip
    obtain ⟨b,a⟩ := sign T tip.2.2.1
    have pure := allPure T tr ht c tip no a
    have g := more tip pure
    cases b
    · exact .inr (by by_contra e; exact no (pairPeel T tr ht c tip ty e g r))
    · exact .inl (by by_contra e; exact no (pairPeel T tr ht c tip tx e g l))
  have n := (Set.one_lt_ncard (s:=H)).mpr ⟨x,tx.1,y,ty.1,xy⟩
  exact doubleLocal T ht c tx.1 ty.1 xy ⟨px,py⟩ (by omega) l r

theorem shapes (ht : IsOrientedTree T) (U : Set (Fin k)) (n : 2 ≤ U.ncard)
    (con : ((G).induce U).Connected) : Local T U := by
  have tr : ((G).induce U).IsTree := ⟨con,ht.2.isAcyclic.induce _⟩
  obtain ⟨H,c,leaf⟩ := minimalCore T tr
  by_cases h : 2 ≤ H.ncard
  · by_cases easy : Cheap T U
    · exact .inr (.inr (.inr (.inl easy)))
    obtain ⟨x,y,diff,⟨q,tx⟩,⟨p,ty⟩⟩ := tips G c.tree h
    obtain ⟨a,e⟩ := sign T tx.2.2.1
    obtain ⟨b,f⟩ := sign T ty.2.2.1
    have px := allPure T tr ht c tx easy e
    have py := allPure T tr ht c ty easy f
    by_cases eq : a = b
    · subst b
      obtain ⟨u,hu,nu,eu⟩ := leaf _ _ tx
      obtain ⟨v,hv,nv,ev⟩ := leaf _ _ ty
      exact (easy (pairPeel T tr ht c tx ty diff
        ⟨u,hu,nu,px _ hu eu⟩ ⟨v,hv,nv,py _ hv ev⟩)).elim
    cases a <;> cases b
    · exact (eq rfl).elim
    · exact splitLocal T tr ht c leaf easy ty tx diff.symm py px
    · exact splitLocal T tr ht c leaf easy tx ty diff px py
    · exact (eq rfl).elim
  obtain ⟨z⟩ := c.tree.connected.nonempty
  have pos := (Set.ncard_pos (s:=H)).mpr ⟨z.val,z.property⟩
  obtain ⟨p,rfl⟩ := Set.ncard_eq_one.mp (show H.ncard = 1 by omega)
  exact starLocal T ht tr c n

theorem largeGirth {V : Type} [Fintype V] (D : Digraph V) (hk : 2 ≤ k)
    (ht : IsOrientedTree T)
    (ac : ∀ W : Set V, W.ncard < k → ((fromRel D.Adj).induce W).IsAcyclic)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T :=
  reduce T D hk ht (shapes T ht) ac chi


end BurrP1.Batch
#print axioms BurrP1.Batch.Peel.restore
#print axioms BurrP1.Batch.saveOne
#print axioms BurrP1.Batch.recover
#print axioms BurrP1.Batch.construct
#print axioms BurrP1.Batch.reduce
#print axioms BurrP1.Batch.trim
#print axioms BurrP1.Batch.tips
#print axioms BurrP1.Batch.expose
#print axioms BurrP1.Batch.minimalCore
#print axioms BurrP1.Batch.arcAdj
#print axioms BurrP1.Batch.sign
#print axioms BurrP1.Batch.fanTip
#print axioms BurrP1.Batch.mkPeel
#print axioms BurrP1.Batch.peelFan
#print axioms BurrP1.Batch.pairPeel
#print axioms BurrP1.Batch.oneColour
#print axioms BurrP1.Batch.starLocal
#print axioms BurrP1.Batch.doubleLocal
#print axioms BurrP1.Batch.cheapFan
#print axioms BurrP1.Batch.allPure
#print axioms BurrP1.Batch.pathLocal
#print axioms BurrP1.Batch.splitLocal
#print axioms BurrP1.Batch.shapes
#print axioms BurrP1.Batch.largeGirth
