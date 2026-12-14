import DriftHall

/- PeakSelect -/
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c n a s m l t : ℕ}

-- Lower the pivot with the same tip. The tip stays out of the entire continuation.
def highCandidate (A : V → V → Prop) (f : V → ℕ) (R : Fin n) (w v : V) :=
  ∃ p : Fin n → V, p R = v ∧ A v w ∧ (∀ i, p i ≠ w) ∧
    (∀ i k, i.val+1=k.val → A (p k) (p i)) ∧
    (∀ i, 0 < f (p i) ∧ f (p i) ≤ i.val+R.val) ∧
    (∀ i k : Fin n, i.val < k.val → f (p i) < f (p k)) ∧
    (∀ i : Fin n, i.val<R.val → f (p i) ≤ f w)

set_option maxHeartbeats 1500000 in
theorem highSwitch (A : V → V → Prop) (f : V → ℕ) (ok : Wide.Good A f)
    (R : Fin n) (w v : V) (p : Fin n → V)
    (sep : ∀ i, p i ≠ w) (path : ∀ i k, i.val+1=k.val → A (p k) (p i))
    (cap : ∀ i, 0 < f (p i) ∧ f (p i) ≤ i.val+R.val)
    (mono : ∀ i k : Fin n, i.val < k.val → f (p i) < f (p k))
    (j : Fin n) (early : j.val<R.val) (atj : p j=v) (edge : A v w)
    (above : R.val < f v) (below : f v ≤ f w) :
    highCandidate A f R w v := by
  subst v
  have valid : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f := by
    intro z a
    refine ⟨mem_univ _,by omega,fun b => ?_⟩
    obtain ⟨u,g,k⟩ := (ok z b).1
    exact ⟨u,g,by omega⟩
  obtain ⟨q,qx,qr,qe⟩ := traceRank _ _ _ _ valid (f (p j)-1) (p j) (by omega)
  let u (i : Fin n) : Fin n := ⟨j.val+(i.val-R.val),by omega⟩
  let z := fun i : Fin n =>
    if i.val ≤ R.val then q (f (p j)-1-R.val+i.val) else p (u i)
  have low (i : Fin n) (a : i.val ≤ R.val) :
      f (z i)=f (p j)-1-R.val+i.val+1 := by
    unfold z;rw [if_pos a,qr _ (by omega)]
  have high (i : Fin n) (a : R.val ≤ i.val) : z i=p (u i) := by
    unfold z
    split
    · rw [show f (p j)-1-R.val+i.val=f (p j)-1 by omega,qx,
        show u i=j by apply Fin.ext;dsimp [u];omega]
    rfl
  have mid (i : Fin n) (a : R.val < i.val) : f (p j) < f (z i) := by
    rw [high i a.le]
    exact mono _ _ (by dsimp [u];omega)
  refine ⟨z,?_,edge,?_,?_,?_,?_,?_⟩
  · rw [high R le_rfl,show u R=j by apply Fin.ext;dsimp [u];omega]
  · intro i
    by_cases b : i.val < R.val
    · intro eq
      have := low i b.le
      rw [eq] at this;omega
    rw [high i (by omega)];exact sep _
  · intro i k eq
    by_cases b : k.val ≤ R.val
    · unfold z
      rw [if_pos b,if_pos (by omega),← eq,← Nat.add_assoc]
      exact qe _ (by omega)
    rw [high k (by omega),high i (by omega)]
    exact path _ _ (by dsimp [u];omega)
  · intro i
    by_cases b : i.val ≤ R.val
    · rw [low i b];have := cap j;omega
    rw [high i (by omega)]
    exact ⟨(cap _).1,(cap (u i)).2.trans (by dsimp [u];omega)⟩
  · intro i k lt
    by_cases b : k.val ≤ R.val
    · rw [low k b,low i (by omega)];omega
    by_cases a : i.val ≤ R.val
    · rw [low i a];have := mid k (by omega);omega
    rw [high i (by omega),high k (by omega)]
    exact mono _ _ (by dsimp [u];omega)
  intro i a
  rw [low i a.le];omega
#print axioms highSwitch

theorem highSelect (A : V → V → Prop) (f : V → ℕ) (ok : Wide.Good A f)
    (r : Fin c) (g : Fin n → V) (w : V) (sep : ∀ i, g i ≠ w)
    (path : ∀ i k, i.val+1=k.val → A (g k) (g i))
    (R : Fin n) (idx : R.val=r.val) (edge : A (g R) w)
    (cap : ∀ i, 0 < f (g i) ∧ f (g i) ≤ i.val+r.val)
    (mono : ∀ i k : Fin n, i.val < k.val → f (g i) < f (g k))
    (below : ∀ i : Fin n, i.val<r.val → f (g i) ≤ f w) :
    ∃ p : Fin n → V, A (p R) w ∧ (∀ i, p i ≠ w) ∧
      (∀ i k, i.val+1=k.val → A (p k) (p i)) ∧
      (∀ i, 0 < f (p i) ∧ f (p i) ≤ i.val+r.val) ∧
      (∀ i k : Fin n, i.val < k.val → f (p i) < f (p k)) ∧
      (∀ i : Fin n, i.val<r.val → A (p i) w → f (p i) ≤ r.val) := by
  let S := univ.filter (highCandidate A f R w)
  have first : g R ∈ S := mem_filter.mpr ⟨mem_univ _,g,rfl,edge,sep,path,
    by rw [idx];exact cap,mono,by rw [idx];exact below⟩
  obtain ⟨v,hv,mn⟩ := S.exists_min_image f ⟨_,first⟩
  obtain ⟨p,eq,e,dis,pe,bound,ord,bot⟩ := (mem_filter.mp hv).2
  subst v
  refine ⟨p,e,dis,pe,by rw [← idx];exact bound,ord,?_⟩
  intro i b arc
  by_contra! bad
  have alt : p i ∈ S := mem_filter.mpr ⟨mem_univ _,highSwitch A f ok R w (p i)
    p dis pe bound ord i (by omega) rfl arc (by omega) (bot i (by omega))⟩
  exact (ord i R (by omega)).not_ge (mn _ alt)
#print axioms highSelect
end BurrP1.Twin.Spine.Drift

/- PeakStock -/
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c n a s m l t : ℕ}

-- Only ranks through r can contribute from below the selected pivot.
set_option maxHeartbeats 1500000 in
theorem highStock (A : V → V → Prop) [DecidableRel A]
    (r : Fin c) (len : c=r.val+1+a) (popular : 1 ≤ l)
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (p : Fin c → V) (w : V) (wp : 0 < f w) (wh : f w < 2*r.val)
    (positive : ∀ i, 0 < f (p i)) (pi : Function.Injective (f ∘ p))
    (hits : ∀ i, i.val<r.val → A (p i) w → f (p i) ≤ r.val) :
    t ≤ (inc A univ w \ univ.image p).card := by
  obtain ⟨q,_,lt,res⟩ := ok.safe w wp
  let I := inc A (pool f q) w
  let B := univ.image p
  let J := I ∩ B
  let H := univ.filter fun i : Fin c => r.val ≤ i.val
  have all (v) (h : v ∈ J) : ∃ i, p i=v := by
    obtain ⟨i,_,e⟩ := mem_image.mp (mem_inter.mp h).2
    exact ⟨i,e⟩
  have fi : Set.InjOn f J := by
    intro x hx y hy eq
    obtain ⟨i,rfl⟩ := all x hx
    obtain ⟨j,rfl⟩ := all y hy
    exact congrArg p (pi eq)
  have sub : J.image f ⊆ Ioc q r.val ∪ H.image (f ∘ p) := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨i,rfl⟩ := all x hx
    by_cases b : i.val<r.val
    · obtain ⟨pool',arc⟩ := mem_filter.mp (mem_inter.mp hx).1
      exact mem_union_left _ (mem_Ioc.mpr ⟨(mem_filter.mp pool').2.resolve_left
        (positive i).ne',hits i b arc⟩)
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩)
  have bound : H.image Fin.val ⊆ Ico r.val c := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_Ico.mpr ⟨(mem_filter.mp hi).2,i.isLt⟩
  have b := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injOn fi,Nat.card_Ioc,card_image_of_injective _ pi] at b
  have hb := card_le_card bound
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at hb
  have out : I \ B ⊆ inc A univ w \ univ.image p :=
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl
  have := card_le_card out
  have count : (I \ B).card + J.card = I.card := card_sdiff_add_card_inter I B
  change 2*m+1 ≤ 2*I.card+q at res
  omega
#print axioms highStock
end BurrP1.Twin.Spine.Drift

/- PeakHigh -/
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c n a s m l t : ℕ}

set_option maxHeartbeats 1700000 in
theorem highTip (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (len : c=r.val+1+a) (popular : 1 ≤ l)
    (fit : l+t+fee r.val ≤ a) (long : n=r.val+1+2*a+2*(l+t))
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (g : Fin n → V) (w : V) (sep : ∀ i, g i ≠ w)
    (path : ∀ i k, i.val+1=k.val → A (g k) (g i))
    (R : Fin n) (idx : R.val=r.val) (edge : A (g R) w)
    (cap : ∀ i, 0 < f (g i) ∧ f (g i) ≤ i.val+r.val)
    (mono : ∀ i k : Fin n, i.val < k.val → f (g i) < f (g k))
    (wp : 0 < f w) (wh : f w < 2*r.val)
    (below : ∀ i : Fin n, i.val<r.val → f (g i) ≤ f w) :
    ContainsSubdigraph D (Relay.target r l t) := by
  obtain ⟨p,br,dis,pe,bd,ord,lo⟩ := highSelect A f ok.path r g w sep path R idx edge cap mono below
  have pi : Function.Injective (f ∘ p) := by
    intro i k eq
    change f (p i)=f (p k) at eq
    rcases lt_trichotomy i.val k.val with v|v|v
    · exact False.elim ((ord i k v).ne eq)
    · exact Fin.ext v
    exact False.elim ((ord k i v).ne eq.symm)
  have inj := Function.Injective.of_comp pi
  have raw := stock A ori R (j:=0) (R:=r.val) (a:=a) (d:=l+t) idx pos (by omega)
    (by omega) p w f ok pi pe bd ord br
  obtain ⟨h,hi,hr,_,gaps,arcs,slots⟩ := sectionOf A r R len (by omega) (j:=0)
    idx fit (by omega) p inj pe (by omega)
  have small (i : Fin c) (b : i.val<r.val) (e : A ((p ∘ h) i) w) :
      f ((p ∘ h) i) ≤ r.val := by
    have z := gaps i r b
    rw [hr] at z
    exact lo (h i) (by omega) e
  have good := highStock A r len popular budget f ok (p ∘ h) w wp wh
    (fun _ => (bd _).1) (pi.comp hi) small
  apply ready D A ori sub r (p ∘ h) w (inj.comp hi) (fun _ => dis _) arcs
    (by rw [Function.comp_apply,hr];exact br) good
  rw [Function.comp_apply,hr]
  exact slots.trans (card_le_card (sdiff_subset_sdiff Subset.rfl subset_union_right))
#print axioms highTip
end BurrP1.Twin.Spine.Drift

/- PeakFork -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Thirteen Wide
open scoped Classical
variable {V : Type} [Fintype V] {c : ℕ}

-- Retain the dichotomy witnessed by Jump.pickTail when forming a trace.
set_option maxHeartbeats 1500000 in
theorem forkTrace (A : V → V → Prop) {f : V → ℕ} (ok : Wide.Good A f) (r : Fin c) (pos : 0 < r.val)
    (reach : ∃ v, c+r.val-1 ≤ f v) :
    ∃ (p : Fin c → V) (w : V), (∀ i, p i ≠ w) ∧
      (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A (p r) w ∧
      (∀ i, 0 < f (p i) ∧ f (p i) ≤ i.val+r.val ∧ (r.val ≤ i.val → f (p i)=i.val+r.val)) ∧ 0 < f w ∧ f w < 2*r.val ∧
      (∀ i j : Fin c, i.val < j.val → f (p i) < f (p j)) ∧
      (f w+1=2*r.val ∨ (f w<r.val ∧ ∀ i : Fin c, f (p i)=r.val+i.val)) := by
  classical
  obtain ⟨v,h⟩ := reach
  have valid : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f := by
    intro x a
    refine ⟨mem_univ _,by omega,fun b => ?_⟩
    obtain ⟨y,e,l⟩ := (ok x b).1
    exact ⟨y,e,by omega⟩
  obtain ⟨q,_,qr,qe⟩ := traceRank _ _ _ _ valid (f v-1) v (by omega)
  let a := 2*r.val-1
  have top : f (q a)=2*r.val := by rw [qr _ (by unfold a;omega)];unfold a;omega
  obtain ⟨y,w,b,d,g,l,fw,tw,ny,sep,imm⟩ := Jump.pickTail A ok _ _ pos top
  obtain ⟨u,uy,ur,ue⟩ := traceRank _ _ _ _ valid (f y-1) y (by omega)
  let p := fun i : Fin c => if i.val < r.val then u (f y-r.val+i.val) else q (r.val-1+i.val)
  have low (i : Fin c) (e : i.val < r.val) : f (p i)=f y-r.val+i.val+1 := by
    unfold p;rw [if_pos e,ur _ (by omega)]
  have high (i : Fin c) (e : r.val ≤ i.val) : f (p i)=r.val+i.val := by
    unfold p;rw [if_neg (by omega),qr _ (by omega)];omega
  have pr : p r=q a := by simp [p,a,show r.val-1+r.val=2*r.val-1 by omega]
  have bounds (i : Fin c) : 0 < f (p i) ∧ f (p i) ≤ i.val+r.val ∧ (r.val ≤ i.val → f (p i)=i.val+r.val) := by
    by_cases e : i.val < r.val
    · rw [low i e];exact ⟨by omega,by omega,by omega⟩
    rw [high i (by omega)];exact ⟨by omega,by omega,by omega⟩
  refine ⟨p,w,?_,?_,pr.symm ▸ d,bounds,fw,tw,?_,?_⟩
  · intro i eq
    have e := congrArg f eq
    by_cases t : i.val < r.val
    · rw [low i t] at e
      have ii : f y-r.val+i.val=f y-1 := by omega
      unfold p at eq
      rw [if_pos t,ii,uy] at eq
      exact ny eq.symm
    rw [high i (by omega)] at e;omega
  case refine_3 =>
    intro i j lt
    by_cases b : j.val < r.val
    · rw [low i (by omega),low j b];omega
    have := (bounds i).2.1
    rw [high j (by omega)];omega
  case refine_4 =>
    by_cases e : f w+1=2*r.val
    · exact .inl e
    right
    refine ⟨by omega,?_⟩
    intro i
    by_cases u' : i.val<r.val
    · rw [low i u'];omega
    exact high i (by omega)
  intro i j e
  by_cases t : j.val < r.val
  · unfold p
    rw [if_pos t,if_pos (by omega),← e,← Nat.add_assoc]
    exact ue _ (by omega)
  by_cases t' : i.val < r.val
  · rw [show j=r by exact Fin.ext (by omega),pr]
    unfold p
    rw [if_pos t',show f y-r.val+i.val=f y-1 by omega,uy]
    exact b
  unfold p
  rw [if_neg t,if_neg t',← e,← Nat.add_assoc]
  exact qe _ (by omega)
#print axioms forkTrace
end BurrP1.Twin.Spine.Crook

/- PeakCases -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c n a s m l t : ℕ}

set_option maxHeartbeats 1700000 in
theorem split (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (len : c=r.val+1+a) (popular : 1 ≤ l)
    (fit : l+t+fee r.val ≤ a) (long : n=r.val+1+2*a+2*(l+t))
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (reach : ∃ v, n+r.val-1 ≤ f v) (miss : ¬ ContainsSubdigraph D (Relay.target r l t)) :
    ∃ (g : Fin n → V) (w : V) (R : Fin n), R.val=r.val ∧
      (∀ i, f (g i)=r.val+i.val) ∧ (∀ i, g i ≠ w) ∧
      (∀ i k, i.val+1=k.val → A (g k) (g i)) ∧ A (g R) w ∧ 0<f w ∧ f w<r.val := by
  let R : Fin n := ⟨r.val,by omega⟩
  have idx : R.val=r.val := rfl
  obtain ⟨g,w,sep,path,edge,bd,wp,wh,mono,alt⟩ :=
    forkTrace A ok.path R (by omega) reach
  rcases alt with eq|⟨low,rank⟩
  · exfalso
    apply miss
    exact highTip D A ori sub r pos len popular fit long budget f ok g w sep path R idx edge
      (fun i => ⟨(bd i).1,(bd i).2.1⟩) mono wp wh (fun i _ => by have := (bd i).2.1;omega)
  exact ⟨g,w,R,idx,rank,sep,path,edge,wp,low⟩
#print axioms split
end BurrP1.Twin.Spine.Crook

/- PeakRange -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c n a s m l t : ℕ}

def Bounds (r a l : ℕ) : Prop :=
  l+1+fee r ≤ a ∧ (r+1)/2-l ≤ a ∧
    (∀ j : ℕ, j ≤ (r+1)/2-l → ∃ lo p : ℕ,
      1≤lo ∧ lo+2≤r+j ∧ l+fee (lo-1) ≤ a ∧
      (lo=1 ∨ lo-1+a+(l+fee (lo-1)-1)<r+j) ∧
      l+p≤a ∧ j+(l+p-1)≤a+2*(l+1) ∧
      2*(a+l)+(r+j-1-lo)+(r+(r+j)-2)+(2-lo) ≤ 2*(r+a+l)+2+2*p) ∧
    (∃ lo P : ℕ, 1≤lo ∧ lo+2≤r ∧ l+fee (lo-1) ≤ a ∧
      (lo=1 ∨ lo-1+a+(l+fee (lo-1)-1)<r) ∧
      2*P+(r-1-lo)+(r+r-2)+(2-lo) ≤ 2*(r+a+l)+2 ∧
      (a≤P+2 ∨ l+(r+1)/2+1≤P) ∧ 2*l+2 ≤ P ∧ l+(r+1)/2 ≤ P)

theorem witnessBounds : Bounds 14 10 1 := by
  unfold Bounds fee
  refine ⟨by decide,by decide,?_,4,8,by decide⟩
  intro j hj
  refine ⟨(2*j+12)/3, (2*(14+j)-((2*j+12)/3)-3-14)/2,?_⟩
  omega
#print axioms witnessBounds

-- A closed sufficient condition with no upper bound on r or l.
set_option maxHeartbeats 2200000 in
theorem expandedBounds {r a l : ℕ} (pos : 3 ≤ r) (popular : 1 ≤ l)
    (wide : l+(r+1)/2 ≤ a) (first : 2*((r+1)/2) ≤ a+1)
    (last : 8*((r+1)/2) ≤ 2*a+7*l+r+19) : Bounds r a l := by
  unfold Bounds fee
  refine ⟨by omega,by omega,?_,1,a+l+2-(r+1)/2,?_⟩
  · intro j hj
    by_cases fast : (r+1)/2+2*j ≤ a+l+5
    · refine ⟨1,(r+1)/2+j-2,?_⟩
      omega
    let e := (r+1)/2+2*j-(a+l+5)
    refine ⟨max 2 (2*e-1), (r+1)/2+j-2-e,?_⟩
    unfold e
    omega
  omega
#print axioms expandedBounds

theorem linearBounds {r a l : ℕ} (pos : 3 ≤ r) (popular : 1 ≤ l)
    (wide : l+(r+1)/2 ≤ a) (first : 2*((r+1)/2) ≤ a+1)
    (last : 3*((r+1)/2) ≤ a+3*l+5) : Bounds r a l :=
  expandedBounds pos popular wide first (by omega)
#print axioms linearBounds

set_option maxHeartbeats 2800000 in
theorem smallBounds {r a : ℕ} (pos : 3 ≤ r) (cap : r ≤ 14) (wide : 10 ≤ a) :
    Bounds r a 1 := by
  by_cases fast : 2*((r+1)/2) ≤ a+1
  · exact expandedBounds pos le_rfl (by omega) fast (by omega)
  unfold Bounds fee
  refine ⟨by omega,by omega,?_,max 1 (r-a), max ((r+1)/2+1) (min (a-2) ((r+1)/2+2)),?_⟩
  · intro j hj
    let lo := if r+j ≤ a+1 then 1 else (2*(r+j-a)+4)/3
    refine ⟨lo, (r+2*j+(2-lo)-lo-4)/2,?_⟩
    unfold lo
    split_ifs <;> omega
  omega
#print axioms smallBounds
end BurrP1.Twin.Spine.Crook
