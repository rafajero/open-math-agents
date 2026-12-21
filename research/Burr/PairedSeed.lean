import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Extending an oriented tree from a connected seed
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Partial research for Burr's conjecture. Standalone sufficient conditions only.
The tree convention follows @LAPRAI's OMA statement. The edge-cut argument
is inspired by Erdos548.tree_edge_partition (Tom Adamczewski / Epoch AI).

For a tree on k vertices, suppose each host vertex can reach k-d distinct
other classes in each direction. A connected partial copy with at least
d-1 more vertices than classes then extends. In the paired case, a four-vertex
seed saves two classes. The second result assumes an oriented arc of every
endpoint type between distinct pairs and a four-edge path in the tree.
-/
namespace PairedSeed
open SimpleGraph Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {k : ℕ} {T : Digraph (Fin k)}
  {S C : Finset V} {J B : Finset (Fin k)} {f h : Fin k → V} {p : V → V}
  {i u j : Fin k} {x : V}

def IsOrientedTree (T : Digraph (Fin k)) : Prop :=
  (∀ a b, T.Adj a b → ¬ T.Adj b a) ∧ (fromRel T.Adj).IsTree

def Asym (A : V → V → Prop) := ∀ x y, A x y → ¬ A y x

theorem Asym.ne (o : Asym A) {x y : V} (e : A x y) : x ≠ y := by
  rintro rfl
  exact o _ _ e e

def Fits (A : V → V → Prop) (T : Digraph (Fin k)) (J : Finset (Fin k))
    (S : Finset V) (f : Fin k → V) : Prop :=
  Set.MapsTo f J S ∧ Set.InjOn f J ∧
    ∀ i ∈ J, ∀ j ∈ J, T.Adj i j → A (f i) (f j)

def Long (T : Digraph (Fin k)) : Prop :=
  ∃ x y, ∃ w : (fromRel T.Adj).Walk x y, w.IsPath ∧ w.length = 4

theorem spine (l : Long T) :
    ∃ a b c d e, (fromRel T.Adj).Adj a b ∧ (fromRel T.Adj).Adj b c ∧ (fromRel T.Adj).Adj c d ∧ (fromRel T.Adj).Adj d e ∧
      a ≠ c ∧ b ≠ d ∧ c ≠ e := by
  obtain ⟨x,y,p,hp,h⟩ := l
  have dif (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) (ne : i ≠ j) :
      p.getVert i ≠ p.getVert j :=
    fun eq => ne (hp.getVert_injOn (show i ≤ p.length by omega)
      (show j ≤ p.length by omega) eq)
  refine ⟨p.getVert 0,p.getVert 1,p.getVert 2,p.getVert 3,p.getVert 4,
    p.adj_getVert_succ (i := 0) (by omega),p.adj_getVert_succ (i := 1) (by omega),
    p.adj_getVert_succ (i := 2) (by omega),p.adj_getVert_succ (i := 3) (by omega),
    dif 0 2 (by decide) (by decide) (by decide),dif 1 3 (by decide) (by decide) (by decide),
    dif 2 4 (by decide) (by decide) (by decide)⟩

def arcOk (A : V → V → Prop) (T : Digraph (Fin k)) (u s : Fin k) (x y : V) :=
  (T.Adj u s → A x y) ∧ (T.Adj s u → A y x)

theorem adjOf (tr : IsOrientedTree T) (a : T.Adj i j) : (fromRel T.Adj).Adj i j :=
  (fromRel_adj _ _ _).mpr ⟨Asym.ne tr.1 a,.inl a⟩

theorem addAt (tr : IsOrientedTree T) (t : Fits A T B S h) (xm : x ∈ S) (fresh : x ∉ B.image h)
    (out : u ∉ B) (links : ∀ j ∈ B, arcOk A T u j x (h j)) :
    Fits A T (insert u B) S (Function.update h u x) := by
  let w := Function.update h u x
  have a : w u = x := Function.update_self _ _ _
  have l (i) (m : i ∈ B) : w i = h i :=
    Function.update_of_ne (show i ≠ u from fun e => out (e ▸ m)) _ _
  have no (i) (m : i ∈ B) : x ≠ h i := fun e => fresh (e.symm ▸ mem_image_of_mem h m)
  refine ⟨?_,?_,?_⟩
  · intro i m
    change w i ∈ S
    rcases mem_insert.mp m with rfl|b
    · exact a.symm ▸ xm
    rw [l i b]
    exact t.1 b
  · intro i m j n e
    change w i = w j at e
    rcases mem_insert.mp m with rfl|b <;> rcases mem_insert.mp n with rfl|d
    · rfl
    · exact (no _ d (a.symm.trans (e.trans (l _ d)))).elim
    · exact (no _ b (a.symm.trans (e.symm.trans (l _ b)))).elim
    exact t.2.1 b d ((l _ b).symm.trans (e.trans (l _ d)))
  intro i m j n e
  change A (w i) (w j)
  rcases mem_insert.mp m with rfl|b <;> rcases mem_insert.mp n with rfl|d
  · exact (Asym.ne tr.1 e rfl).elim
  · rw [a,l _ d]
    exact (links _ d).1 e
  · rw [l _ b,a]
    exact (links _ b).2 e
  rw [l _ b,l _ d]
  exact t.2.2 _ b _ d e


theorem treeCut {U : Type} (G : SimpleGraph U) (tr : G.IsTree)
    (r s : U) (e : G.Adj r s) :
    ∃ D : Set U, r ∈ D ∧ s ∉ D ∧
      ∀ a ∈ D, ∀ b ∉ D, G.Adj a b → a = r ∧ b = s := by
  let H := G \ fromEdgeSet {s(r,s)}
  have bridge : ¬ H.Reachable r s :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp tr.isAcyclic) e)
  refine ⟨{v | H.Reachable r v}, Reachable.rfl, bridge, ?_⟩
  intro a ha b hb edge
  have eq : s(a,b) = s(r,s) := by
    by_contra ne
    have link : H.Adj a b := ⟨edge,by simp [fromEdgeSet_adj,ne]⟩
    exact hb (Reachable.trans ha link.reachable)
  exact (Sym2.eq_iff.mp eq).resolve_right fun h => bridge (h.1 ▸ (show H.Reachable r a from ha))

structure Blocked (A : V → V → Prop) (T : Digraph (Fin k)) (S : Finset V) : Prop where
  ori : Asym A
  tree : IsOrientedTree T
  fail : ¬ ∃ f, Fits A T univ S f

def JoinedSeed (T : Digraph (Fin k)) (J : Finset (Fin k)) :=
  ∀ D : Set (Fin k), ∀ i ∈ J, ∀ j ∈ J, i ∈ D → j ∉ D →
    ∃ a ∈ J, ∃ b ∈ J, a ∈ D ∧ b ∉ D ∧ (fromRel T.Adj).Adj a b

theorem seedOne (T : Digraph (Fin k)) (i : Fin k) : JoinedSeed T {i} := by
  intro D a m b n h g
  rw [mem_singleton.mp m] at h
  exact (g ((mem_singleton.mp n).symm ▸ h)).elim

theorem seedInsert (con : JoinedSeed T J) (m : i ∈ J) (e : (fromRel T.Adj).Adj i u) :
    JoinedSeed T (insert u J) := by
  intro D a r b s h g
  by_cases v : i ∈ D
  · by_cases w : u ∈ D
    · have l := (mem_insert.mp s).resolve_left (fun t => g (t.symm ▸ w))
      obtain ⟨x,q,y,t,z⟩ := con D i m b l v g
      exact ⟨x,mem_insert_of_mem q,y,mem_insert_of_mem t,z⟩
    exact ⟨i,mem_insert_of_mem m,u,mem_insert_self _ _,v,w,e⟩
  by_cases w : u ∈ D
  · exact ⟨u,mem_insert_self _ _,i,mem_insert_of_mem m,w,v,e.symm⟩
  have l := (mem_insert.mp r).resolve_left (fun t => w (t ▸ h))
  obtain ⟨x,q,y,t,z⟩ := con D a l i m h v
  exact ⟨x,mem_insert_of_mem q,y,mem_insert_of_mem t,z⟩

theorem seedBoundary (tr : IsOrientedTree T) (con : JoinedSeed T J)
    (ne : J.Nonempty) (proper : J ≠ univ) :
    ∃ i ∈ J, ∃ u ∉ J, (fromRel T.Adj).Adj i u ∧
      ∀ j ∈ J, (fromRel T.Adj).Adj j u → j = i := by
  obtain ⟨a,ha⟩ := ne
  have edge : ∃ i ∈ J, ∃ u ∉ J, (fromRel T.Adj).Adj i u := by
    by_contra! no
    apply proper
    apply eq_univ_of_forall
    intro b
    obtain ⟨w⟩ := tr.2.connected.preconnected a b
    clear con proper
    induction w with
    | nil => exact ha
    | @cons x y z e _ ih =>
      apply ih
      by_contra hn
      exact no x ha y hn e
  obtain ⟨b,m,c,n,e⟩ := edge
  obtain ⟨D,d,h,cut⟩ := treeCut _ tr.2 b c e
  refine ⟨b,m,c,n,e,?_⟩
  intro j l t
  by_cases y : j ∈ D
  · exact (cut j y c h t).1
  obtain ⟨r,_,s,q,v,w,g⟩ := con D b m j l d y
  exact (n ((cut r v s w g).2 ▸ q)).elim

theorem extendByClasses {J : Finset (Fin k)} {f : Fin k → V} {L : Type} [DecidableEq L] (col : V → L) (d : ℕ)
    (tr : IsOrientedTree T)
    (deg : ∀ y ∈ C, ∀ R : V → V → Prop, R = A ∨ R = flip A →
      k-d ≤ (((C.filter (R y)).image col).erase (col y)).card)
    (fit : Fits A T J C f) (con : JoinedSeed T J) (ne : J.Nonempty)
    (save : (J.image (fun i => col (f i))).card + (d-1) ≤ J.card) :
    ∃ g, Fits A T univ C g ∧ ∀ i ∈ J, g i = f i := by
  by_cases full : J = univ
  · subst J
    exact ⟨f,fit,fun _ _ => rfl⟩
  obtain ⟨a,m,b,n,e,uniq⟩ := seedBoundary tr con ne full
  have size : J.card < k := by simpa using card_lt_card (ssubset_univ_iff.mpr full)
  let W := J.image (fun i => col (f i))
  have mem : col (f a) ∈ W := mem_image_of_mem _ m
  have get (R : V → V → Prop) (r : R = A ∨ R = flip A) :
      ∃ z ∈ C, R (f a) z ∧ col z ∉ W := by
    have less : (W.erase (col (f a))).card < (((C.filter (R (f a))).image col).erase (col (f a))).card := by
      rw [card_erase_of_mem mem]
      have l := deg _ (fit.1 m) R r
      have w := card_pos.mpr (show W.Nonempty from ⟨_,mem⟩)
      change W.card + _ ≤ _ at save
      omega
    obtain ⟨c,g,h⟩ := exists_mem_notMem_of_card_lt_card less
    obtain ⟨q,u⟩ := mem_erase.mp g
    obtain ⟨z,t,rfl⟩ := mem_image.mp u
    exact ⟨z,(mem_filter.mp t).1,(mem_filter.mp t).2,fun l => h (mem_erase.mpr ⟨q,l⟩)⟩
  have good : ∃ z ∈ C, arcOk A T b a z (f a) ∧ col z ∉ W := by
    rcases ((fromRel_adj _ _ _).mp e).2 with t|t
    · obtain ⟨z,r,w,h⟩ := get A (.inl rfl)
      exact ⟨z,r,⟨fun l => (tr.1 _ _ t l).elim,fun _ => w⟩,h⟩
    obtain ⟨z,r,w,h⟩ := get (flip A) (.inr rfl)
    exact ⟨z,r,⟨fun _ => w,fun l => (tr.1 _ _ t l).elim⟩,h⟩
  obtain ⟨z,r,w,h⟩ := good
  have fresh : z ∉ J.image f := by
    intro g
    obtain ⟨j,t,rfl⟩ := mem_image.mp g
    exact h (mem_image_of_mem _ t)
  have links : ∀ j ∈ J, arcOk A T b j z (f j) := by
    intro j t
    constructor
    · intro l
      have := uniq j t (adjOf tr l).symm
      subst j
      exact w.1 l
    intro l
    have := uniq j t (adjOf tr l)
    subst j
    exact w.2 l
  have aux : (insert b J).image (fun i => col (Function.update f b z i)) ⊆ insert (col z) W := by
    intro c g
    obtain ⟨j,t,rfl⟩ := mem_image.mp g
    rcases mem_insert.mp t with rfl|q
    · simp
    rw [Function.update_of_ne (show j ≠ b from fun s => n (s ▸ q))]
    exact mem_insert_of_mem (mem_image_of_mem _ q)
  obtain ⟨g,t,q⟩ := extendByClasses col d tr deg (addAt tr fit r fresh n links)
    (seedInsert con m e) (insert_nonempty _ _) (by
      rw [card_insert_of_notMem n]
      have := (card_le_card aux).trans (card_insert_le _ _)
      change W.card + _ ≤ _ at save
      omega)
  refine ⟨g,t,fun i l => ?_⟩
  rw [q i (mem_insert_of_mem l),Function.update_of_ne (show i ≠ b from fun s => n (s ▸ l))]
termination_by k - J.card
decreasing_by rw [card_insert_of_notMem n]; omega

theorem joinSeed (cr : Blocked A T S) (sub : C ⊆ S)
    (_pair : ∀ y ∈ C, p y ∈ C ∧ p (p y) = y ∧ p y ≠ y)
    (deg : ∀ y ∈ C, ∀ R : V → V → Prop, R = A ∨ R = flip A →
      k-3 ≤ ((C.erase (p y)).filter (R y)).card ∧
      ∀ z ∈ (C.erase (p y)).filter (R y), ¬R y (p z))
    (fit : Fits A T J C f) (con : JoinedSeed T J)
    (save : (J.image (fun i => ({f i,p (f i)} : Finset V))).card + 2 ≤ J.card) : False := by
  let col := fun y => ({y,p y} : Finset V)
  have ne : J.Nonempty := card_pos.mp (by omega)
  suffices cost : ∀ y ∈ C, ∀ R : V → V → Prop, R = A ∨ R = flip A →
      k-3 ≤ (((C.filter (R y)).image col).erase (col y)).card by
    obtain ⟨g,h,_⟩ := extendByClasses col 3 cr.tree cost fit con ne save
    exact cr.fail ⟨g,fun _ m => sub (h.1 m),h.2⟩
  intro y m R r
  obtain ⟨size,ok⟩ := deg y m R r
  let U := (C.erase (p y)).filter (R y)
  have inj : Set.InjOn col U := by
    intro a h b l e
    have t : a ∈ col b := e ▸ (show a ∈ col a by simp [col])
    rcases mem_insert.mp t with g|g
    · exact g
    have eq := mem_singleton.mp g
    exact (ok b l (eq ▸ (mem_filter.mp h).2)).elim
  apply size.trans
  rw [← card_image_iff.mpr inj]
  apply card_le_card
  intro c h
  obtain ⟨z,l,rfl⟩ := mem_image.mp h
  obtain ⟨q,t⟩ := mem_filter.mp l
  obtain ⟨s,u⟩ := mem_erase.mp q
  refine mem_erase.mpr ⟨?_,mem_image_of_mem col (mem_filter.mpr ⟨u,t⟩)⟩
  intro e
  have a : z ∈ col y := e ▸ (show z ∈ col z by simp [col])
  have b := (mem_insert.mp a).resolve_right (fun g => s (mem_singleton.mp g))
  subst z
  rcases r with rfl|rfl <;> exact cr.ori.ne t rfl

theorem seedParent (tr : IsOrientedTree T) (con : JoinedSeed T J)
    (m : i ∈ J) (n : u ∉ J) (e : (fromRel T.Adj).Adj i u)
    (t : Fits A T J C f) (ok : arcOk A T u i (f u) (f i))
    (l : f u ∈ C) (fresh : f u ∉ J.image f) : Fits A T (insert u J) C f := by
  obtain ⟨D,g,h,cut⟩ := treeCut _ tr.2 i u e
  have uniq (j) (q : j ∈ J) (r : (fromRel T.Adj).Adj j u) : j = i := by
    by_cases v : j ∈ D
    · exact (cut j v u h r).1
    obtain ⟨x,_,y,w,s,o,z⟩ := con D i m j q g v
    exact (n ((cut x s y o z).2 ▸ w)).elim
  have links (j) (q : j ∈ J) : arcOk A T u j (f u) (f j) := by
    constructor
    · intro r
      obtain rfl := uniq j q (adjOf tr r).symm
      exact ok.1 r
    intro r
    obtain rfl := uniq j q (adjOf tr r)
    exact ok.2 r
  simpa using addAt tr t l fresh n links

theorem joinPairs (long : Long T) (cr : Blocked A T S) (sub : C ⊆ S)
    (pair : ∀ y ∈ C, p y ∈ C ∧ p (p y) = y ∧ p y ≠ y)
    (deg : ∀ y ∈ C, ∀ R : V → V → Prop, R = A ∨ R = flip A →
      k-3 ≤ ((C.erase (p y)).filter (R y)).card ∧
      ∀ z ∈ (C.erase (p y)).filter (R y), ¬R y (p z))
    (mate : ∀ y ∈ C, A y (p y) ∨ A (p y) y)
    (arcs : ∀ b c : Bool, ∃ y ∈ C, ∃ z ∈ C, y ≠ p z ∧ A y z ∧
      (A y (p y) ↔ b = true) ∧ (A z (p z) ↔ c = true)) : False := by
  have mid (a b c d : Fin k) (ab : (fromRel T.Adj).Adj a b) (bc : T.Adj b c)
      (cd : (fromRel T.Adj).Adj c d) (ac : a ≠ c) (bd : b ≠ d) (ad : a ≠ d) : False := by
    obtain ⟨y,my,z,mz,diff,edge,r,s⟩ := arcs (decide (T.Adj b a)) (decide (T.Adj c d))
    simp only [decide_eq_true_eq] at r s
    obtain ⟨uy,yy,ny⟩ := pair y my
    obtain ⟨uz,zz,nz⟩ := pair z mz
    have yz := cr.ori.ne edge
    have pyz : p y ≠ z := fun e => diff (yy.symm.trans (congrArg p e))
    have neq : p y ≠ p z := fun e => yz (yy.symm.trans ((congrArg p e).trans zz))
    let f := fun i => if i = a then p y else if i = b then y else if i = c then z else p z
    have fa : f a = p y := by simp [f]
    have fb : f b = y := by simp [f,ab.ne.symm]
    have fc : f c = z := by simp [f,ac.symm,(adjOf cr.tree bc).ne.symm]
    have fd : f d = p z := by simp [f,ad.symm,bd.symm,cd.ne.symm]
    have t : Fits A T {b} C f := by
      refine ⟨?_,?_,?_⟩
      · simpa [Set.MapsTo,fb] using my
      · simp
      simp only [mem_singleton,forall_eq,fb]
      exact fun e => (Asym.ne cr.tree.1 e rfl).elim
    have l := seedOne T b
    have v := seedInsert l (mem_singleton_self b) ab.symm
    have w := seedInsert v (mem_insert_of_mem (mem_singleton_self b)) (adjOf cr.tree bc)
    have ta : Fits A T {a,b} C f := by
      refine seedParent cr.tree l (mem_singleton_self b) (by simp [ab.ne]) ab.symm t ?_ (fa.symm ▸ uy) ?_
      · rw [fa,fb]
        exact ⟨fun x => (mate y my).resolve_left (fun h => cr.tree.1 _ _ x (r.mp h)),r.mpr⟩
      simp [fa,fb,ny]
    have tc : Fits A T {c,a,b} C f := by
      refine seedParent cr.tree v (mem_insert_of_mem (mem_singleton_self b))
        (by simp [ac.symm,(adjOf cr.tree bc).ne.symm]) (adjOf cr.tree bc) ta ?_ (fc.symm ▸ mz) ?_
      · rw [fc,fb]
        exact ⟨fun x => (cr.tree.1 _ _ bc x).elim,fun _ => edge⟩
      simp [fa,fb,fc,pyz.symm,yz.symm]
    have td : Fits A T {d,c,a,b} C f := by
      refine seedParent cr.tree w (mem_insert_self _ _) (by simp [ad.symm,bd.symm,cd.ne.symm])
        cd tc ?_ (fd.symm ▸ uz) ?_
      · rw [fd,fc]
        exact ⟨fun x => (mate z mz).resolve_left (fun h => cr.tree.1 _ _ x (s.mp h)),s.mpr⟩
      simp [fa,fb,fc,fd,nz,neq.symm,diff.symm]
    apply joinSeed cr sub pair deg td (seedInsert w (mem_insert_self _ _) cd)
    have card : ({d,c,a,b} : Finset (Fin k)).card = 4 := by
      simp [ad.symm,bd.symm,cd.ne.symm,ac.symm,(adjOf cr.tree bc).ne.symm,ab.ne]
    rw [card]
    have ly : ({p y,y} : Finset V) = {y,p y} := by exact pair_comm _ _
    have lz : ({p z,z} : Finset V) = {z,p z} := by exact pair_comm _ _
    simp only [image_insert,image_singleton,fa,fb,fc,fd,yy,zz,ly,lz,insert_idem,insert_eq_of_mem (mem_singleton_self ({y,p y} : Finset V))]
    have := card_insert_le ({z,p z} : Finset V) {{y,p y}}
    rw [card_singleton] at this
    omega
  obtain ⟨a,b,c,d,e,ab,bc,cd,de,ac,bd,ce⟩ := spine long
  have path : (Walk.cons ab (.cons bc (.cons cd (.cons de .nil)))).IsPath := by
    have ext {x y z v : Fin k} (xy : (fromRel T.Adj).Adj x y)
        (yz : (fromRel T.Adj).Adj y z) (q : (fromRel T.Adj).Walk z v)
        (hp : (Walk.cons yz q).IsPath) (ne : x ≠ z) :
        (Walk.cons xy (.cons yz q)).IsPath := by
      apply hp.cons
      intro m
      exact ne (by simpa using cr.tree.2.isAcyclic.eq_snd_of_adj_start hp xy.symm m)
    apply ext ab bc _ _ ac
    apply ext bc cd _ _ bd
    apply ext cd de _ _ ce
    exact Walk.IsPath.cons Walk.IsPath.nil (by simp [de.ne])
  have ad : a ≠ d := by
    have h := path.support_nodup
    simp at h
    tauto
  rcases ((fromRel_adj _ _ _).mp bc).2 with q|q
  · exact mid a b c d ab q cd ac bd ad
  exact mid d c b a cd.symm q ab.symm bd.symm ac.symm ad.symm

end PairedSeed
