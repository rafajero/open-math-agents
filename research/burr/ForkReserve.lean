import Descent
namespace BurrP1.Twin.Spine.Ascent
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}

-- A partial Hall test suffices. Each postponed request may use its
-- own loss, paid for only by strictly cheaper postponed requests.
omit [Fintype V] in
theorem restore (F : Fin d → Finset V) (S : Finset (Fin d)) (L : Fin d → ℕ)
    (slots : ∀ z ∈ S, d ≤ (F z).card + L z)
    (rank : ∀ z ∈ S, L z ≤ (S.filter fun j => L j < L z).card)
    (rest : ∀ J : Finset (Fin d), Disjoint J S → J.card ≤ (J.biUnion F).card) :
    ∃ l : Fin d → V, Function.Injective l ∧ ∀ z, l z ∈ F z := by
  apply (all_card_le_biUnion_card_iff_existsInjective' F).mp
  intro J
  by_cases h : Disjoint J S
  · exact rest J h
  obtain ⟨z,hz,mn⟩ := (J ∩ S).exists_min_image L (not_disjoint_iff_nonempty_inter.mp h)
  obtain ⟨jz,sz⟩ := mem_inter.mp hz
  have sub : (S.filter fun j => L j<L z) ⊆ univ \ J := by
    intro j hj
    obtain ⟨u,v⟩ := mem_filter.mp hj
    exact mem_sdiff.mpr ⟨mem_univ _,fun t => v.not_ge (mn j (mem_inter.mpr ⟨t,u⟩))⟩
  have h1 := (rank z sz).trans (card_le_card sub)
  have h2 : (F z).card ≤ (J.biUnion F).card := card_le_card (subset_biUnion_of_mem F jz)
  have h3 := card_sdiff_add_card_eq_card (subset_univ J)
  rw [card_univ,Fintype.card_fin] at h3
  have := slots z sz
  omega
#print axioms restore

def Overlap (f : V → ℕ) (r : Fin c) (p : Fin c → V) :=
  ∀ i : Fin c, i.val<r.val → r.val<f (p i) →
    ∃ v, ∀ z, A (p i) z → r.val<f z →
      z=v ∨ ∃ j : Fin c, i.val+2≤j.val ∧ p j=z
set_option maxHeartbeats 4300000 in
omit [DecidableEq V] in
theorem joint (ori : ∀ x y, A x y → ¬ A y x) {f : V → ℕ}
    (r : Fin c) (ok : Stage A r.val a m r.val f) (size : r.val+a+1=c) (pos : 4≤r.val) (arm : 1≤a)
    (ex : ∃ x y w, Forked A f r.val a x y w) :
    ∃ p w, Frame A f r a p w ∧ Overlap A f r p := by
  let S := univ.filter fun y => ∃ x w, Forked A f r.val a x y w
  obtain ⟨x₀,y₀,w₀,h₀⟩ := ex
  obtain ⟨y,hy,mn⟩ := S.exists_min_image f ⟨y₀,mem_filter.mpr ⟨mem_univ _,x₀,w₀,h₀⟩⟩
  obtain ⟨x,w,⟨xy,xw,yw,ry,fw,fx⟩,px,b,cb,miss⟩ := (mem_filter.mp hy).2
  have min' (u v z) (g : Forked A f r.val a u v z) : f y≤f v :=
    mn v (mem_filter.mpr ⟨mem_univ _,u,z,g⟩)
  let n := r.val-1
  have N : n+1=r.val := by unfold n;omega
  obtain ⟨q,qy,qr,st,qe,sk⟩ := least A ok n y (by omega)
  let p (i : Fin c) := if i.val<r.val then q i.val else b (i.val-r.val)
  have er : p r=x := by simp [p,cb.root]
  have low (i : Fin c) (l : i.val<r.val) : p i=q i.val := if_pos l
  have high (i : Fin c) (l : r.val ≤ i.val) : p i=b (i.val-r.val) := if_neg (by omega)
  have diff (i : Fin c) (l : i.val<n) : f (p i)<f y := by
    rw [low i (by omega),← qy]
    exact st i.val n l le_rfl
  have up (i : Fin c) (l : i.val<r.val) : 0 < f (p i) ∧ f (p i) ≤ f y := by
    by_cases h : i.val=n
    · rw [low i l,h,qy];omega
    exact ⟨by rw [low i l];exact qr _ (by omega),(diff i (by omega)).le⟩
  have upper (i : Fin c) (l : r.val ≤ i.val) : f x≤f (p i) := by
    by_cases h : i=r
    · rw [h,er]
    have t := cb.rise 0 (i.val-r.val) (by omega) (by omega)
    rw [cb.root,← high i l] at t;omega
  have sep (i : Fin c) : p i ≠ w := by
    by_cases l : i.val<r.val
    · by_cases g : i.val=n
      · rw [low i l,g,qy];exact yw
      have := diff i (by omega)
      intro e;rw [e] at this;omega
    rw [high i (by omega)];exact miss _ (by omega)
  have path (i j : Fin c) (l : i.val+1=j.val) : A (p j) (p i) := by
    by_cases g : j=r
    · subst j;rw [er,low i (by omega),show i.val=n by omega,qy];exact xy
    by_cases u : j.val<r.val
    · rw [low i (by omega),low j u,← l]
      exact qe _ (by omega)
    rw [high i (by omega),high j (by omega),show j.val-r.val=i.val-r.val+1 by omega]
    exact cb.link _ (by omega)
  have strict (i j : Fin c) (lt : i.val<j.val) : f (p i)<f (p j) := by
    by_cases u : j.val<r.val
    · rw [low i (by omega),low j u];exact st _ _ lt (by omega)
    by_cases v : i.val<r.val
    · have := up i v;have := upper j (by omega);omega
    rw [high i (by omega),high j (by omega)]
    exact cb.rise _ _ (by omega) (by omega)
  have inj : Function.Injective p := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact False.elim ((strict _ _ h).ne (congrArg f eq))
    · exact Fin.ext h
    exact False.elim ((strict _ _ h).ne (congrArg f eq.symm))
  let d (i : Fin c) (l : ℕ) : Fin c := ⟨min (i.val+l) (c-1),by omega⟩
  have dv (i : Fin c) (u : i.val<r.val) (l) (b : l≤a) : (d i l).val=i.val+l := by dsimp [d];omega
  have short (i : Fin c) (u : i.val<r.val) (big : r.val<f (p i)) :
      ∃ v, f v+1=f (p i) ∧ ∀ z, A (p i) z → r.val<f z →
        z=v ∨ ∃ j∈Icc 2 a, p (d i j)=z := by
    obtain ⟨v,g,k⟩ := (ok.path (p i) (by omega)).2.2 (by omega)
    have cy : Chain A f a (p i) (p ∘ d i) := by
      refine ⟨congrArg p (Fin.ext (by rw [dv i u 0 (by omega),Nat.add_zero])),?_,?_⟩
      · intro l hl;apply path;rw [dv i u l hl.le,dv i u _ hl];omega
      intro l j lj hj;apply strict;rw [dv i u l (by omega),dv i u _ hj];omega
    refine ⟨v,k,?_⟩
    intro z e hz
    by_cases h : z=v
    · exact .inl h
    right;by_contra no
    have avoids (j) (hj : j≤a) : (p ∘ d i) j≠z := by
      intro eq
      by_cases h : 2≤j
      · exact no ⟨j,mem_Icc.mpr ⟨h,hj⟩,eq⟩
      have st : A z (p i) := by
        rw [← eq] at e ⊢
        by_cases l : j=0
        · rw [l,cy.root] at e ⊢;exact e
        exact path _ _ (by rw [dv i u _ hj];omega)
      exact ori _ _ e st
    obtain ⟨l,j,t,lt⟩ := two A (r:=r.val) cy g e (Ne.symm h) (by omega) hz.le (by omega) avoids
    have := min' _ _ _ t;have := up i u;omega
  have over : Overlap A f r p := by
    intro i u g
    obtain ⟨v,_,t⟩ := short i u g
    refine ⟨v,fun z e h => ?_⟩
    rcases t z e h with k|⟨j,hj,k⟩
    · exact .inl k
    obtain ⟨jl,ju⟩ := mem_Icc.mp hj
    exact .inr ⟨d i j,by rw [dv i u j ju];omega,k⟩
  refine ⟨p,w,?_,over⟩
  refine ⟨inj,sep,path,by rw [er];exact xw,by omega,?_,strict,?_,?_,?_,?_,?_⟩
  · intro i
    rcases lt_or_ge i.val r.val with h|h
    · exact (up i h).1
    have := upper i h;omega
  · intro i u e
    by_contra! big
    obtain ⟨v,l,t⟩ := short i u big
    have := up i u
    rcases t w e (by omega) with k|⟨j,_,g⟩
    · rw [← k] at l;omega
    exact sep _ g
  · intro i j u far e
    by_contra! big
    obtain ⟨v,l,t⟩ := short i u big
    have := strict i j (by omega)
    rcases t _ e (by omega) with k|⟨j',h,g⟩
    · rw [← k] at l;omega
    have z := dv i u _ (mem_Icc.mp h).2
    rw [inj g] at z;have := mem_Icc.mp h;omega
  · intro i u big
    obtain ⟨v,l,t⟩ := short i u big
    have sub : out A (High f r.val) (p i) ⊆ insert v ((Icc 2 a).image (p ∘ d i)) := by
      intro z hz
      obtain ⟨a,b⟩ := mem_filter.mp hz
      rcases t _ b (mem_filter.mp a).2 with g|⟨j,h,k⟩
      · exact mem_insert.mpr (.inl g)
      exact mem_insert_of_mem (mem_image.mpr ⟨j,h,k⟩)
    have h := (card_le_card sub).trans (card_insert_le _ _)
    have k := card_image_le (s:=Icc 2 a) (f:=p ∘ d i)
    rw [Nat.card_Icc] at k;omega
  · intro i j gap l e
    rw [low i (by omega)] at e ⊢
    rw [low j l] at e
    exact sk _ _ gap (by omega) e
  intro i gap e
  by_contra! big
  have h := diff i (by omega)
  rw [er] at e
  exact h.not_ge (min' x (p i) w ⟨⟨e,xw,sep i,big,by omega,.inr (by omega)⟩,px,b,cb,miss⟩)
#print axioms joint
end BurrP1.Twin.Spine.Ascent
namespace BurrP1.Twin.Spine.Ascent
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}
variable {r : Fin c} {p : Fin c → V} {w : V} {f : V → ℕ}
  (ori : ∀ x y, A x y → ¬ A y x) (ok : Stage A r.val a m r.val f)
  (size : r.val+a+1=c) (tr : Frame A f r a p w) (budget : c+d=m+1)
  (arm : 2≤a) (big : 4≤r.val)

def Improved (i r a n : ℕ) : Prop :=
  (i-1)+min (i-1) (a-1)+2 ≤ r+2*n ∧ 2*min (i-1) (a-1)+min a (r-i)+2 ≤ r+2*n

set_option maxHeartbeats 4000000 in
include ori ok size tr budget arm in
theorem sharpen (i : Fin c) (ir : i.val<r.val) (over : Overlap A f r p) (loss : Improved i.val r.val a n) :
    d ≤ (inc A univ (p i) \ insert w (univ.image p)).card+n := by
  let H := f (p i)
  have hi : 0<H := tr.positive i
  obtain ⟨t,ts,lt,cnt⟩ := ok.safe _ hi
  change t<H at lt
  let B := insert w (univ.image p)
  let J := inc A (pool f t) (p i) ∩ B
  let D := univ.filter fun j : Fin c => j.val < i.val ∧ p j∈J
  let K := univ.filter fun j : Fin c => H<j.val ∧ j.val<r.val
  let U := univ.filter fun j : Fin c => r.val<j.val
  let P := if H<r.val then insert (p r) (K.image p) else ∅
  let b : Fin c := ⟨i.val+1,by omega⟩
  have bv : b.val=i.val+1 := rfl

  have what (j) (v : j∈D) : j.val < i.val-1 ∧ t<f (p j) ∧ f (p j)<H ∧
      (r.val<f (p j) → i.val-a ≤ j.val) := by
    obtain ⟨ji,jm⟩ := (mem_filter.mp v).2
    obtain ⟨pl,e⟩ := mem_filter.mp (mem_inter.mp jm).1
    have nl : j.val+1≠i.val := fun k => ori _ _ e (tr.path _ _ k)
    refine ⟨by omega,(mem_filter.mp pl).2.resolve_left (tr.positive j).ne',tr.strict _ _ ji,?_⟩
    intro h;by_contra! small
    exact h.not_ge (tr.back j i (by omega) (by omega) e)
  have di : D.card ≤ i.val-1 := by
    have := width D 0 (i.val-1) fun j hj => ⟨by omega,(what j hj).1⟩
    omega
  have dc : D.card ≤ (r.val-t)+min (i.val-1) (a-1) := by
    have b := splitRank A tr D r.val t (i.val-a) (i.val-1)
      (fun j h => (what j h).2.1) (fun j h g => ⟨(what j h).2.2.2 g,(what j h).1⟩)
    omega
  have uc : U.card ≤ a := by
    have := width U (r.val+1) c fun j h => ⟨(mem_filter.mp h).2,j.isLt⟩
    omega
  have kc : K.card ≤ r.val-H-1 := by
    have sub : K.image Fin.val ⊆ Ioo H r.val := by
      intro v hv
      obtain ⟨j,a,rfl⟩ := mem_image.mp hv
      exact mem_Ioo.mpr (mem_filter.mp a).2
    have := card_le_card sub
    rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ioo] at this
    omega
  have sub : J ⊆ insert w (insert (p b) (D.image p ∪ P ∪ U.image p)) := by
    intro v hv
    obtain ⟨a,k⟩ := mem_inter.mp hv
    rcases mem_insert.mp k with e|e
    · exact mem_insert.mpr (.inl e)
    obtain ⟨j,_,rfl⟩ := mem_image.mp e
    apply mem_insert_of_mem
    have g := (mem_filter.mp a).2
    by_cases jb : j=b
    · exact mem_insert.mpr (.inl (congrArg p jb))
    apply mem_insert_of_mem
    by_cases upper : r.val<j.val
    · exact mem_union_right _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,upper⟩))
    apply mem_union_left
    by_cases ji : j.val < i.val
    · exact mem_union_left _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,ji,hv⟩))
    have gap : i.val+1<j.val := by
      have h : i≠j := by rintro rfl;exact ori _ _ g g
      omega
    apply mem_union_right
    by_cases jr : j=r
    · subst j
      have hr : H<r.val := tr.wall _ gap g
      unfold P;rw [if_pos hr];exact mem_insert_self _ _
    have hj : H<j.val := tr.skip _ _ gap (by omega) g
    unfold P;rw [if_pos (show H<r.val by omega)]
    exact mem_insert_of_mem (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,hj,by omega⟩))
  have total : J.card ≤ D.card+P.card+U.card+2 := by
    have e := (card_le_card sub).trans (card_insert_le _ _)
    have h := card_insert_le (p b) (D.image p ∪ P ∪ U.image p)
    have hu := card_union_le (D.image p ∪ P) (U.image p)
    have ku := card_image_le (f:=p) (s:=U)
    have j := card_union_le (D.image p) P
    have k := card_image_le (f:=p) (s:=D)
    omega

  apply external A _ B _ cnt _ budget
  change 2*J.card+bill A f r.val a t (p i) ≤ 2*c+2*n
  by_cases low : H<r.val
  · have pc : P.card ≤ K.card+1 := by
      unfold P;rw [if_pos low]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
    have lc := splitRank A tr D (H-1) t 0 0 (fun j h => (what j h).2.1)
      (by intro j h high;have := (what j h).2.2.1;omega)
    unfold bill;split <;> omega
  have pc : P.card=0 := by simp [P,low]
  unfold Improved at loss
  unfold bill;split
  · have cap := tr.cap i ir (by change r.val<H;omega)
    obtain ⟨v,hv⟩ := over i ir (by change r.val<H;omega)
    let O := out A (High f r.val) (p i)
    let Y := J ∩ U.image p
    let L := univ.filter fun j : Fin c => i.val+2≤j.val ∧ j.val≤r.val
    have lc : L.card ≤ r.val-i.val-1 := by
      have b := width L (i.val+2) (r.val+1) fun j h => by
        obtain ⟨g,k⟩ := (mem_filter.mp h).2
        exact ⟨g,by omega⟩
      omega
    have sb : O ∪ Y ⊆ insert v (L.image p ∪ U.image p) := by
      intro z hz
      rcases mem_union.mp hz with l|l
      · obtain ⟨u,e⟩ := mem_filter.mp l
        rcases hv z e (mem_filter.mp u).2 with k|⟨j,hj,rfl⟩
        · exact mem_insert.mpr (.inl k)
        apply mem_insert_of_mem
        by_cases y : r.val<j.val
        · exact mem_union_right _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,y⟩))
        exact mem_union_left _ (mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _,hj,by omega⟩))
      exact mem_insert_of_mem (mem_union_right _ (mem_inter.mp l).2)
    have ds : Disjoint O Y := by
      rw [Finset.disjoint_left]
      intro z hz hy
      exact ori _ _ (mem_filter.mp hz).2 (mem_filter.mp (mem_inter.mp (mem_inter.mp hy).1).1).2
    have x := (card_le_card sb).trans (card_insert_le _ _)
    rw [card_union_of_disjoint ds] at x
    have xu := card_union_le (L.image p) (U.image p)
    have xl := card_image_le (s:=L) (f:=p)
    have xv := card_image_le (s:=U) (f:=p)
    have sy : J ⊆ insert w (insert (p b) (D.image p ∪ P ∪ Y)) := by
      intro z hz
      have l := sub hz
      simp only [mem_insert,mem_union] at l ⊢
      exact l.imp_right fun g => g.imp_right fun k => k.imp_right fun m => mem_inter.mpr ⟨hz,m⟩
    have j1 := (card_le_card sy).trans (card_insert_le _ _)
    have j2 := card_insert_le (p b) (D.image p ∪ P ∪ Y)
    have j3 := card_union_le (D.image p ∪ P) Y
    have j4 := card_union_le (D.image p) P
    have j5 := card_image_le (s:=D) (f:=p)
    change O.card ≤ a at cap
    have oc : (out A (High f r.val) (p i)).card = O.card := rfl
    omega
  omega

#print axioms sharpen
end BurrP1.Twin.Spine.Ascent
namespace BurrP1.Twin.Spine.Ascent
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}

def PermitPlus (r : Fin c) (a : ℕ) (v : Wide.Base c) (n : ℕ) : Prop :=
  match v with
  | .inl i => if i.val<r.val then Improved i.val r.val a n else Upper i.val r.val a n
  | .inr _ => 2*a+1 ≤ r.val+2*n

def SchedulePlus (r : Fin c) (a g : ℕ) (u : Fin d → Wide.Base c) : Prop :=
  ∃ L : Fin d → ℕ, (∀ z, PermitPlus r a (u z) (g+L z)) ∧
    ∀ z, L z ≤ (univ.filter fun j => L j<L z).card

set_option maxHeartbeats 2000000 in
theorem fitPlus (ori : ∀ x y, A x y → ¬ A y x) (r : Fin c) (big : 4≤r.val)
    (arm : 2≤a) (size : r.val+a+1=c) (g : ℕ) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d+g) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (good : SchedulePlus r a g u) : Trio.FitsHere A r u := by
  let m := c+(d+g)-1
  have budget : c+(d+g)=m+1 := by unfold m;omega
  have ch : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*m+2=2*(c+d+g) by omega]
  obtain ⟨f,ok,ex⟩ := branch A ori big (by omega : 1≤a) (by omega) ch
  obtain ⟨p,w,tr,over⟩ := joint A ori r ok size big (by omega) ex
  let F (z) := inc A univ (Sum.elim p (fun _ => w) (u z)) \ insert w (univ.image p)
  obtain ⟨L,win,cert⟩ := good
  have avail (z) : d ≤ (F z).card+L z := by
    have h := win z
    suffices l : d+g ≤ (F z).card+(g+L z) by omega
    unfold F
    cases eq : u z with
    | inl i =>
      rw [eq] at h
      simp only [PermitPlus] at h
      simp only [Sum.elim_inl]
      split at h
      next ir => exact sharpen A ori ok size tr budget arm i ir over h
      next ir => exact above A ori ok size tr budget arm big i (by omega) h
    | inr j =>
      rw [eq] at h
      exact tip A ori ok size tr budget big h
  obtain ⟨l,li,le⟩ := matchLists F L avail cert
  exact ⟨p,w,l,tr.inj,tr.sep,tr.path,tr.br,li,fun z => by simpa only [F,mem_sdiff,mem_insert,mem_image,mem_filter] using (le z)⟩

#print axioms fitPlus
end BurrP1.Twin.Spine.Ascent
namespace BurrP1.Twin.Spine.Reserve
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L a : ℕ}
def ready (r : Fin c) (u : Fin d → Wide.Base c) :=
  Descent.eligible r u ∨ (4≤r.val ∧ ∃ a, 2≤a ∧ r.val+a+1=c ∧ Ascent.SchedulePlus r a 0 u)
def normalize (r : Fin c) (u : Fin d → Wide.Base c) :=
  ready r u ∨ (r.val+1<c ∧ Descent.Free u ∧
    ∀ n : ℕ, ∀ eq : c=n+1, ∀ R : Fin n, R.val=r.val → ∀ v : Fin (d+1) → Wide.Base n,
      (∃ i, v 0=Sum.inl i ∧ i.val+1=n) →
      (∀ z : Fin d, Sum.map (Fin.castLE (show n≤c by omega)) id (v z.succ)=u z) → ready R v)

theorem useReady (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (act : Relay.Active A (c+1+d)) (r : Fin c) (big : 3≤r.val) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (covered : ready r u) : Trio.FitsHere A r u := by
  rcases covered with old|⟨hr,a,arm,size,h⟩
  · exact Descent.exactFit A ori act r big u chi old
  exact Ascent.fitPlus A ori r hr arm size 0 u chi h

theorem applyBoth (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (act : Relay.Active A (c+1+d)) (r : Fin c) (big : 3≤r.val) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (covered : normalize r u) : Trio.FitsHere A r u := by
  rcases covered with good|⟨more,free,solve⟩
  · exact useReady A ori act r big u chi good
  apply Notch.crop A r u 0 chi more _ free
  intro n eq R h v ch t rel
  rw [show c+1+d=n+1+(d+1) by omega] at act
  exact useReady A ori act R (by omega) v ch (solve n eq R h v t rel)
#print axioms useReady
#print axioms applyBoth
def Shape (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ u : Fin d → Wide.Base c, ∃ r : Fin c,
    3≤r.val ∧ normalize r u ∧
      ∀ x y, T.Adj x y → Wide.Edge r u (e x) (e y)

set_option maxHeartbeats 1800000 in
theorem embed (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,r,rr,covered,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Wide.Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,hch,act⟩ := Relay.critical D hk chi
  rw [sz] at act
  have ch : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [show 2*(c+d)=2*k-2 by omega];exact hch
  obtain ⟨p,w,l,pi,sep,path,branch,li,gl⟩ := applyBoth E.Adj ori act r rr u ch covered
  let g : Wide.Base c → V := Sum.elim p (fun _ => w)
  have gi : Function.Injective g :=
    Thirteen.joinInj pi (fun _ _ _ => Subsingleton.elim _ _) (fun i _ => sep i)
  have gb (x) : g x ∈ insert w (univ.image p) := by
    rcases x with i|z
    · exact mem_insert_of_mem (mem_image_of_mem p (mem_univ i))
    exact mem_insert_self _ _
  have ge : ∀ x y, Wide.Link r x y → E.Adj (g x) (g y) := by
    rintro (j|j) (i|i) a <;> simp only [Wide.Link] at a
    · exact path i j a
    subst j;exact branch
  let f := Sum.elim g l
  have dis (x z) : g x ≠ l z := fun a => (mem_sdiff.mp (gl z)).2 (a ▸ gb x)
  have copy : ∀ x y, Wide.Edge r u x y → E.Adj (f x) (f y) := by
    rintro (i|z) (j|v) a <;> simp only [Wide.Edge] at a
    · exact ge _ _ a
    subst j;exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
  exact ⟨f ∘ e,(Thirteen.joinInj gi li dis).comp e.injective,
    fun x y a => sub _ _ (copy _ _ (arcs x y a))⟩

theorem embedDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := embed (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

#print axioms embed
#print axioms embedDual
end BurrP1.Twin.Spine.Reserve
