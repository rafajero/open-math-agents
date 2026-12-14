import CrookSeries

/- CrookWide -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c n a s m l t j : ℕ}

-- Use the complete continuation after the fork and the iterated jump window.
set_option maxHeartbeats 2200000 in
theorem wideSection (A : V → V → Prop) [DecidableRel A]
    (r : Fin c) (K : Fin n) (len : c=r.val+1+a) (arm : 0<a)
    (idx : K.val=r.val+j) (fit : Jump.Room s a l) (room : K.val+1+2*a+2*l ≤ n)
    (g : Fin n → V) (gi : Function.Injective g)
    (path : ∀ v w, v.val+1=w.val → A (g w) (g v))
    (stock : 2*(a+l) ≤ 2* (inc A univ (g K) \ Arm.prefixSet K g).card+s) :
    ∃ h : Fin c → Fin n, Function.Injective h ∧ h r=K ∧
      (∀ i, j+i.val ≤ (h i).val ∧ (h i).val ≤ j+i.val+(a+2*l)) ∧
      (∀ i k, i.val < k.val → k.val+(h i).val ≤ i.val+(h k).val) ∧
      (∀ i k, i.val+1=k.val → A (g (h k)) (g (h i))) ∧
      l ≤ (inc A univ (g K) \ (Arm.prefixSet K g ∪ univ.image (g ∘ h))).card := by
  let Q (v : ℕ) : Fin n := if k : K.val+1+v<n then ⟨K.val+1+v,k⟩ else K
  let q := g ∘ Q
  have qv (v) (h : v < 2*a+2*l) : (Q v).val=K.val+1+v := by
    have b : K.val+1+v<n := by omega
    simp [Q,b]
  let B := Arm.prefixSet K g
  have free (v) (h : v < 2*a+2*l) : q v ∉ B := by
    intro hx
    obtain ⟨i,hi,eq⟩ := mem_image.mp hx
    have b := (mem_filter.mp hi).2
    have c' : i.val=(Q v).val := congrArg Fin.val (gi eq)
    have := qv v h
    omega
  have qi (v z) (h : v < 2*a+2*l) (k : z < 2*a+2*l) (eq : q v=q z) : v=z := by
    have e' : (Q v).val=(Q z).val := congrArg Fin.val (gi eq)
    rw [qv v h,qv z k] at e';omega
  obtain ⟨b,cap,link,slots⟩ := Jump.choose A B (g K) q (r:=s) (a:=a) (d:=l) fit
    (fun _ => path K (Q 0) (by rw [qv _ (by omega)])) free qi stock
  let h (i : Fin c) : Fin n := ⟨if i.val ≤ r.val then j+i.val else j+i.val+b,by split <;> omega⟩
  have hr : h r=K := Fin.ext (by dsimp [h];split <;> omega)
  have hi : Function.Injective h := by
    intro i k eq
    have := congrArg Fin.val eq
    apply Fin.ext
    simp only [h] at this;split_ifs at this <;> omega
  let p := g ∘ h
  have pe (i k : Fin c) (d : i.val+1=k.val) : A (p k) (p i) := by
    by_cases piv : i=r
    · subst i
      have eq : h k=Q b := Fin.ext (by rw [qv _ (by omega)];dsimp [h];split <;> omega)
      simpa only [p,q,Function.comp_apply,hr,eq] using link arm
    have ne : i.val ≠ r.val := fun eq => piv (Fin.ext eq)
    apply path
    simp only [h];split_ifs <;> omega
  let S := B ∪ (Ico b (b+a)).image q
  have incl (v : Fin n) (le : v.val ≤ K.val) : g v ∈ S :=
    mem_union_left _ (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,le⟩,rfl⟩)
  have mem (i) : p i ∈ S := by
    by_cases lo : i.val ≤ r.val
    · exact incl _ (by dsimp [h];split <;> omega)
    let v := b+(i.val-(r.val+1))
    have eq : Q v=h i := Fin.ext (by rw [qv _ (by unfold v;omega)];dsimp [h,v];split <;> omega)
    exact mem_union_right _ (mem_image.mpr ⟨v,mem_Ico.mpr (by unfold v;omega),congrArg g eq⟩)
  refine ⟨h,hi,hr,?_,?_,pe,slots.trans (card_le_card (sdiff_subset_sdiff Subset.rfl ?_))⟩
  · intro i
    simp only [h]
    split <;> omega
  · intro i k lt
    simp only [h];split_ifs <;> omega
  apply union_subset (show Arm.prefixSet K g ⊆ S from subset_union_left)
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact mem i
#print axioms wideSection
end BurrP1.Twin.Spine.Crook

/- CrookHigh -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c n a s m l t : ℕ}

set_option maxHeartbeats 1700000 in
theorem highRoom (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (len : c=r.val+1+a) (popular : 1 ≤ l)
    (arm : 0<a) (fit : Jump.Room (r.val-2) a (l+t)) (long : n=r.val+1+2*a+2*(l+t))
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
  obtain ⟨h,hi,hr,_,gaps,arcs,slots⟩ := wideSection A r R len arm (j:=0)
    idx fit (by omega) p inj pe (by unfold fee at raw; omega)
  have small (i : Fin c) (b : i.val<r.val) (e : A ((p ∘ h) i) w) :
      f ((p ∘ h) i) ≤ r.val := by
    have z := gaps i r b
    rw [hr] at z
    exact lo (h i) (by omega) e
  have good := highStock A r len popular budget f ok (p ∘ h) w wp wh
    (fun _ => (bd _).1) (pi.comp hi) small
  apply Drift.ready D A ori sub r (p ∘ h) w (inj.comp hi) (fun _ => dis _) arcs
    (by rw [Function.comp_apply,hr];exact br) good
  rw [Function.comp_apply,hr]
  exact slots.trans (card_le_card (sdiff_subset_sdiff Subset.rfl subset_union_right))
#print axioms highRoom

set_option maxHeartbeats 1700000 in
theorem highSplit (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (len : c=r.val+1+a) (popular : 1 ≤ l)
    (arm : 0<a) (fit : Jump.Room (r.val-2) a (l+t)) (long : n=r.val+1+2*a+2*(l+t))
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
    exact highRoom D A ori sub r pos len popular arm fit long budget f ok g w sep path R idx edge
      (fun i => ⟨(bd i).1,(bd i).2.1⟩) mono wp wh (fun i _ => by have := (bd i).2.1;omega)
  exact ⟨g,w,R,idx,rank,sep,path,edge,wp,low⟩
#print axioms highSplit
end BurrP1.Twin.Spine.Crook

/- CrookTip -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c n a s m t : ℕ}

-- Only ranks through r can contribute from below the selected pivot.
set_option maxHeartbeats 1500000 in
theorem tipDegree (A : V → V → Prop) [DecidableRel A]
    (r : Fin c) (len : c=r.val+1+a)
    (budget : c+t=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (p : Fin c → V) (w : V) (wp : 0 < f w) (wh : f w < 2*r.val)
    (positive : ∀ i, 0 < f (p i)) (pi : Function.Injective (f ∘ p))
    (hits : ∀ i, i.val<r.val → A (p i) w → f (p i) ≤ r.val) :
    t ≤ (inc A univ w \ univ.image p).card ∨ c+t ≤ (inc A univ w).card+2 := by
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
  have big := card_le_card (show I ⊆ inc A univ w from filter_subset_filter _ (subset_univ _))
  omega
#print axioms tipDegree

-- At a failed section the last hit frees at least a+1-B predecessors.
-- Either they suffice at once or they pay for the full movement at ratio two.
set_option maxHeartbeats 2700000 in
theorem tipMove (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (len : c=r.val+1+a) (arm : 0<a) (long : n=r.val+1+2*a+2*t)
    (g : Fin n → V) (w : V) (gi : Function.Injective g) (sep : ∀ i, g i ≠ w)
    (path : ∀ i k, i.val+1=k.val → A (g k) (g i))
    (R : Fin n) (idx : R.val=r.val) (edge : A (g R) w)
    (B : ℕ) (deg : c+t ≤ (inc A univ w).card+B) (fit : 2*B ≤ a+2 ∨ B+t ≤ a+1) :
    ContainsSubdigraph D (Relay.target r 0 t) := by
  by_contra absent
  let H := fun j => (hits A w g j).card
  let S := univ.filter fun k : Fin n =>
    r.val ≤ k.val ∧ A (g k) w ∧ k.val-r.val ≤ a+2*t ∧
      (k.val-r.val ≤ 2*H (k.val-r.val) ∨ t ≤ H (k.val-r.val))
  have base : R ∈ S := mem_filter.mpr ⟨mem_univ _,idx.ge,edge,by omega,.inl (by omega)⟩
  obtain ⟨K,hK,mx⟩ := S.exists_max_image Fin.val ⟨R,base⟩
  obtain ⟨lo,br,paid,ratio⟩ := (mem_filter.mp hK).2
  let j := K.val-r.val
  change j ≤ a+2*t at paid
  change j ≤ 2*H j ∨ t ≤ H j at ratio
  have kj : K.val=r.val+j := by unfold j;omega
  let h (i : Fin c) := (⟨j+i.val,by omega⟩ : Fin n)
  have hv (i) : (h i).val=j+i.val := rfl
  have hr : h r=K := Fin.ext (by rw [hv];omega)
  have hi : Function.Injective h := by
    intro i k eq
    have := congrArg Fin.val eq
    rw [hv,hv] at this;exact Fin.ext (by omega)
  let p := g ∘ h
  have pivot : A (p r) w := by rw [show p r=g K by simp [p,hr]];exact br
  have lack : ¬ t ≤ (inc A univ w \ univ.image p).card := by
    intro good
    exact absent (readyDual D A ori sub r p w (gi.comp hi) (fun _ => sep _)
      (fun _ _ e => path _ _ (by rw [hv,hv];omega)) pivot (Nat.zero_le _) (by omega))
  have poor : H j<t := by
    have incl : hits A w g j ⊆ inc A univ w \ univ.image p := by
      intro x hx
      obtain ⟨hit,mem⟩ := mem_inter.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
      refine mem_sdiff.mpr ⟨hit,?_⟩
      intro out
      obtain ⟨u,_,eq⟩ := mem_image.mp out
      have le := (mem_filter.mp hi).2
      have eq' : (h u).val=i.val := congrArg Fin.val (gi eq)
      rw [hv] at eq';omega
    exact lt_of_le_of_lt (card_le_card incl) (lt_of_not_ge lack)
  obtain ⟨i,left,right,arc,cnt⟩ := lastHit A r p w pivot a (by omega)
  have eq : (univ.filter fun z : Fin c => z.val+r.val < i.val) =
      (univ.filter fun z : Fin c => z.val < i.val-r.val) := by
    ext z
    simp only [mem_filter]
    exact and_congr_right fun _ => by omega
  rw [eq] at cnt
  let e := i.val-r.val
  change (inc A univ w).card + a ≤ c +
    (inc A univ w \ univ.image p).card + (hits A w p e).card at cnt
  have extra : H j + (hits A w p e).card ≤ H (j+e) := grow A w g gi h hv e
  have up : (h i).val-r.val=j+e := by rw [hv];unfold e;omega
  have ne : (h i).val ≤ K.val := by
    apply mx
    refine mem_filter.mpr ⟨mem_univ _,by rw [hv];omega,arc,?_,?_⟩
    · rw [hv];omega
    rw [up]
    have : e ≤ a := by unfold e;omega
    omega
  rw [hv] at ne
  have ez : e=0 := by unfold e;omega
  rw [ez,Nat.add_zero] at extra
  rw [ez] at cnt
  omega
#print axioms tipMove

-- For a high tip the earliest permissible pivot can be used first.
-- For a low tip its own reserve certificate already gives the required degree.
set_option maxHeartbeats 2500000 in
theorem tipRange (D : Digraph V) (r : Fin c) (pos : 2≤r.val) (len : c=r.val+1+a)
    (fit : 2 * max 2 ((r.val+1)/2) ≤ a+2 ∨ max 2 ((r.val+1)/2)+t ≤ a+1)
    (chi : ((2*(c+1+(0+t))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (Relay.target r 0 t) := by
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  let m := c+t-2
  let n := r.val+1+2*a+2*t
  have budget : c+t=m+2 := by unfold m;omega
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(m+1)+2=2*(c+1+(0+t))-2 by omega];exact chi
  obtain ⟨s,f,ok,reach⟩ := Wide.longFork E.Adj ori (c:=n+r.val-1)
    (by unfold n;omega) (by unfold n;omega) ch
  let R : Fin n := ⟨r.val,by unfold n;omega⟩
  have idx : R.val=r.val := rfl
  obtain ⟨g,w,sep,path,edge,bd,wp,wh,mono,alt⟩ :=
    forkTrace E.Adj ok.path R (by omega) reach
  have inj (p : Fin n → V) (ord : ∀ i j : Fin n, i.val<j.val → f (p i)<f (p j)) :
      Function.Injective (f ∘ p) := by
    intro i j eq'
    change f (p i)=f (p j) at eq'
    rcases lt_trichotomy i.val j.val with v|v|v
    · exact False.elim ((ord i j v).ne eq')
    · exact Fin.ext v
    exact False.elim ((ord j i v).ne eq'.symm)
  rcases alt with high|⟨low,_⟩
  · obtain ⟨p,br,off,pe,bound,ord,back⟩ := highSelect E.Adj f ok.path r g w sep path R idx edge
      (fun i => ⟨(bd i).1,(bd i).2.1⟩) mono (fun i _ => by have := (bd i).2.1;omega)
    let u (i : Fin c) := (⟨i.val,by unfold n;omega⟩ : Fin n)
    have ui : Function.Injective u := fun _ _ e => Fin.ext (congrArg (@Fin.val n) e)
    have pi := inj p ord
    have pivot : E.Adj ((p ∘ u) r) w := by
      rw [Function.comp_apply,show u r=R by apply Fin.ext;exact idx.symm];exact br
    rcases tipDegree E.Adj r len budget f ok (p ∘ u) w wp wh (fun _ => (bound _).1)
      (pi.comp ui) (fun i h e => back (u i) h e) with done|deg
    · exact readyDual D E.Adj ori sub r (p ∘ u) w (Function.Injective.of_comp (pi.comp ui))
        (fun _ => off _) (fun i j e => pe (u i) (u j) e) pivot (Nat.zero_le _) (by omega)
    exact tipMove D E.Adj ori sub r len (by omega) rfl p w (Function.Injective.of_comp pi) off
      pe R idx br (max 2 ((r.val+1)/2)) (by omega) fit
  obtain ⟨q,_,lt,res⟩ := ok.safe w wp
  have := card_le_card (show inc E.Adj (pool f q) w ⊆ inc E.Adj univ w from
    filter_subset_filter _ (subset_univ _))
  exact tipMove D E.Adj ori sub r len (by omega) rfl g w (Function.Injective.of_comp (inj g mono))
    sep path R idx edge (max 2 ((r.val+1)/2)) (by omega) fit
#print axioms tipRange

theorem tipWide (D : Digraph V) (r : Fin c) (pos : 2≤r.val) (len : c=r.val+1+a)
    (fit : r.val ≤ a)
    (chi : ((2*(c+1+(0+t))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (Relay.target r 0 t) :=
  tipRange D r pos len (.inl (by omega)) chi
#print axioms tipWide

theorem tip (D : Digraph V) (r : Fin c) (pos : 2≤r.val) (len : c=r.val+1+a)
    (fit : r.val ≤ a ∧ (t=1 ∨ 2*r.val-2 ≤ a))
    (chi : ((2*(c+1+(0+t))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (Relay.target r 0 t) :=
  tipWide D r pos len fit.1 chi
#print axioms tip
end BurrP1.Twin.Spine.Crook

/- CrookSlide -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

-- With too few free neighbours at w, a long enough contiguous
-- section admits a new fork. Its displacement is paid by early hits.
set_option maxHeartbeats 2200000 in
theorem slide (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (L : ℕ) (okL : r.val ≤ L) (span : r.val+L<c)
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (p : Fin c → V) (w : V) (pi : Function.Injective (f ∘ p))
    (sep : ∀ i, p i ≠ w) (path : ∀ i k, i.val+1=k.val → A (p k) (p i))
    (cap : ∀ i, 0 < f (p i) ∧ f (p i) ≤ c+(r.val+j)-1)
    (mono : ∀ i k : Fin c, i.val < k.val → f (p i)<f (p k))
    (edge : A (p r) w) (pay : r.val+j ≤ 2*t+2)
    (deg : c+(l+t) ≤ (inc A univ w).card+(r.val+1)/2)
    (absent : ¬ ContainsSubdigraph D (Relay.target r l t)) :
    ∃ i : Fin c, r.val < i.val ∧ i.val ≤ r.val+L ∧ A (p i) w ∧
      L+1 ≤ (hits A w p (i.val-r.val)).card+(r.val+1)/2 := by
  let y : Fin c := ⟨r.val-1,by omega⟩
  let z : Fin c := ⟨r.val-2,by omega⟩
  have a : y.val+1=r.val := by dsimp [y];omega
  have b : z.val+1=y.val := by dsimp [z,y];omega
  have mem (v) : p v ∈ univ.image p := mem_image_of_mem _ (mem_univ _)
  have lim := (Jump.inside A ori f ok.safe p pi cap (p r) (p y) (p z) w
    (mem r) (mem y) (mem z) (path _ _ a) (mono z y (by omega)) (mono y r (by omega))
    (a:=0) (d:=l+t) (by omega)).2 edge
  have bound := card_le_card (sdiff_subset_sdiff (Subset.rfl (s:=inc A univ (p r)))
    (subset_insert w (univ.image p)))
  have lack : ¬ l+t ≤ (inc A univ w \ univ.image p).card :=
    fun h => absent (readyDual D A ori sub r p w (Function.Injective.of_comp pi) sep path edge (by omega) h)
  obtain ⟨i,lo,high,hit,count⟩ := lastHit A r p w edge _ span
  have eq : (univ.filter fun z : Fin c => z.val+r.val < i.val) =
      (univ.filter fun z : Fin c => z.val < i.val-r.val) := by
    ext z
    simp only [mem_filter]
    exact and_congr_right fun _ => by omega
  rw [eq] at count
  change (inc A univ w).card + L ≤ c +
    (inc A univ w \ univ.image p).card + (hits A w p (i.val-r.val)).card at count
  have lt : r.val < i.val := by
    by_contra bad
    rw [show i.val-r.val=0 by omega] at count
    simp [hits] at count
    omega
  exact ⟨i,lt,high,hit,by omega⟩
#print axioms slide

end BurrP1.Twin.Spine.Crook

/- CrookMax -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

set_option maxHeartbeats 3200000 in
theorem push (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (span : r.val+(2*r.val-2)<c)
    (large : r.val ≤ t) (room : c+2*t ≤ n)
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (g : Fin n → V) (w : V) (gi : Function.Injective (f ∘ g))
    (sep : ∀ i, g i ≠ w) (path : ∀ i k, i.val+1=k.val → A (g k) (g i))
    (cap : ∀ i, 0 < f (g i) ∧ f (g i) ≤ i.val+r.val)
    (mono : ∀ i k : Fin n, i.val < k.val → f (g i)<f (g k))
    (base : Fin n) (start : base.val=r.val) (edge : A (g base) w)
    (deg : c+(l+t) ≤ (inc A univ w).card+(r.val+1)/2)
    (absent : ¬ ContainsSubdigraph D (Relay.target r l t)) :
    ∃ (K : Fin n) (j : ℕ), K.val=r.val+j ∧ A (g K) w ∧ j ≤ 2*t ∧
      t ≤ (hits A w g j).card ∧ ∀ v ≤ j, v ≤ 2*(hits A w g v).card+2*r.val-2 := by
  let H := fun v => (hits A w g v).card
  let valid := fun k : Fin n =>
    r.val ≤ k.val ∧ A (g k) w ∧ k.val-r.val ≤ 2*t ∧
      (k.val=r.val ∨ r.val+(k.val-r.val) ≤ 2*H (k.val-r.val)+2) ∧
      ∀ v ≤ k.val-r.val, v ≤ 2*H v+2*r.val-2
  let S := univ.filter valid
  have b : base ∈ S := mem_filter.mpr ⟨mem_univ _,start.ge,edge,by omega,.inl start,by intros;omega⟩
  obtain ⟨K,hK,mx⟩ := S.exists_max_image Fin.val ⟨base,b⟩
  obtain ⟨lo,br,paid,ratio,prior⟩ := (mem_filter.mp hK).2
  let j := K.val-r.val
  change K.val=r.val ∨ r.val+j ≤ 2*H j+2 at ratio
  change j ≤ 2*t at paid
  have eqK : K.val=r.val+j := by unfold j;omega
  refine ⟨K,j,eqK,br,paid,?_,prior⟩
  change t ≤ H j
  by_contra poor
  let h := fun i : Fin c => (⟨j+i.val,by omega⟩ : Fin n)
  have idx (i) : (h i).val=j+i.val := rfl
  have hr : h r=K := Fin.ext (by rw [idx];omega)
  have hi : Function.Injective h := by
    intro i k a
    have := congrArg Fin.val a
    rw [idx,idx] at this;exact Fin.ext (by omega)
  let p := g ∘ h
  have fit (i) : 0 < f (p i) ∧ f (p i) ≤ c+(r.val+j)-1 :=
    ⟨(cap _).1,(cap (h i)).2.trans (by rw [idx];omega)⟩
  let L := if j=0 then 2*r.val-2 else r.val
  have lim : r.val ≤ L ∧ L ≤ 2*r.val-2 := by unfold L;split <;> omega
  obtain ⟨i,lt,le,tip,units⟩ := slide D A ori sub r pos L lim.1 (by omega) budget f ok p w (gi.comp hi)
    (fun _ => sep _) (fun _ _ e => path _ _ (by rw [idx,idx];omega)) fit
    (fun _ _ e => mono _ _ (by rw [idx,idx];omega))
    (by simp only [p,Function.comp_apply,hr];exact br) (by omega) deg absent
  let e := i.val-r.val
  have extra : H j+(hits A w p e).card ≤ H (j+e) := grow A w g (Function.Injective.of_comp gi) h idx e
  have up : (h i).val-r.val=j+e := by rw [idx];unfold e;omega
  change L+1 ≤ (hits A w p e).card+(r.val+1)/2 at units
  have maxL : j+L ≤ 2*t := by unfold L;split <;> omega
  have ne : (h i).val ≤ K.val := by
    apply mx
    refine mem_filter.mpr ⟨mem_univ _,by rw [idx];omega,tip,?_,?_,?_⟩
    · rw [idx];omega
    · rw [up];right
      have : e ≤ L := by unfold e;omega
      unfold L at *
      split_ifs at * <;> omega
    intro v hv
    by_cases small : v ≤ j
    · exact prior v small
    have hh : H j ≤ H v := card_le_card (hits_mono A w g (by omega))
    rw [idx] at hv;omega
  rw [idx] at ne;omega
#print axioms push

end BurrP1.Twin.Spine.Crook

/- CrookCut -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

-- Choose the t tip leaves after the reserve threshold q is known.
-- Old hits of rank at most q cost nothing against the fork's reserve.
theorem pick (A : V → V → Prop) [DecidableRel A] (g : Fin n → V) (w : V)
    (f : V → ℕ) (cap : ∀ i, 0 < f (g i) ∧ f (g i) ≤ i.val+R)
    (pos : 2 ≤ R) (paid : j ≤ 2*t) (mass : t ≤ (hits A w g j).card)
    (early : ∀ v ≤ j, v ≤ 2*(hits A w g v).card+2*R-2)
    (q : ℕ) (lim : q < R+j+R) :
    ∃ U ⊆ hits A w g j, U.card=t ∧ 2*(U ∩ pool f q).card+q ≤ 2*t+3*R-2 := by
  let v := min j (q-R)
  let W := hits A w g v
  have le : v ≤ j := min_le_left _ _
  have sub : W ⊆ hits A w g j := hits_mono A w g le
  have low (x) (h : x ∈ W) : x ∉ pool f q := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp h).2
    have lt : i.val < v := (mem_filter.mp hi).2
    have := cap i
    intro mem
    have := (mem_filter.mp mem).2
    unfold v at lt;omega
  by_cases enough : t ≤ W.card
  · obtain ⟨U,ss,eq⟩ := exists_subset_card_eq enough
    have dis : Disjoint U (pool f q) := Finset.disjoint_left.mpr fun x hx => low x (ss hx)
    exact ⟨U,ss.trans sub,eq,by rw [disjoint_iff_inter_eq_empty.mp dis,card_empty];omega⟩
  obtain ⟨U,su,hu,eq⟩ := exists_subsuperset_card_eq sub (le_of_not_ge enough) mass
  have vq : v=q-R := by
    by_cases ge : j ≤ q-R
    · exfalso;exact enough (by simpa only [W,v,min_eq_left ge] using mass)
    exact min_eq_right (le_of_not_ge ge)
  have small : U ∩ pool f q ⊆ U \ W := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨a,fun h => low x h b⟩
  have := card_le_card small
  have := card_sdiff_of_subset su
  have prior : v ≤ 2*W.card+2*R-2 := early v le
  exact ⟨U,hu,eq,by omega⟩
#print axioms pick

end BurrP1.Twin.Spine.Crook

/- CrookReserve -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

-- Remove the reserved vertices only as tails of arcs. The trace is
-- disjoint from them, and the remaining pivot leaves avoid them.


set_option maxHeartbeats 1800000 in
theorem reserveAfter (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (K : Fin n) (g : Fin n → V) (f : V → ℕ)
    (budget : K.val+1+a+(l+t)=m+2)
    (pos : 2 ≤ K.val)
    (path : ∀ i k, i.val+1=k.val → A (g k) (g i))
    (q : ℕ) (cnt : 2*m+1 ≤ 2*(inc A (pool f q) (g K)).card+q)
    (U : Finset V) (small : 2*(U ∩ pool f q).card+q ≤ 2*t+3*K.val-2) :
    a+l ≤ (inc (clearOf A U) univ (g K) \ Arm.prefixSet K g).card+((3*K.val-3)/2) := by
  let S := univ.filter fun i : Fin n => i.val < K.val-1
  let M := inc (clearOf A U) univ (g K) \ Arm.prefixSet K g
  let W := U ∩ pool f q
  have sub : inc A (pool f q) (g K) ⊆ M ∪ (W ∪ S.image g) := by
    intro x hx
    obtain ⟨inP,arc⟩ := mem_filter.mp hx
    by_cases mem : x ∈ U
    · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨mem,inP⟩))
    by_cases pre : x ∈ Arm.prefixSet K g
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp pre
      have ne : i ≠ K := fun e => by subst i;exact ori _ _ arc arc
      have l0 := lt_of_le_of_ne (mem_filter.mp hi).2 (fun e => ne (Fin.ext e))
      have lt : i.val < K.val-1 := by
        by_contra bad
        exact ori _ _ arc (path _ _ (by omega))
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,lt⟩,rfl⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,arc,mem⟩,pre⟩)
  have hs : S.image Fin.val ⊆ range (K.val-1) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (mem_filter.mp hi).2
  have bs := card_le_card hs
  rw [card_image_of_injective _ Fin.val_injective,card_range] at bs
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le W (S.image g)
  have := (show (S.image g).card ≤ K.val-1 from card_image_le.trans bs)
  change 2*W.card+q ≤ 2*t+3*K.val-2 at small
  change a+l ≤ M.card+((3*K.val-3)/2)
  omega
#print axioms reserveAfter

end BurrP1.Twin.Spine.Crook

/- CrookMany -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

set_option maxHeartbeats 2900000 in
theorem plenty (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (len : c=r.val+1+a)
    (span : 2*r.val-2 ≤ a) (fit : l+(3*r.val-3)/2 ≤ a) (pl : 1≤l)
    (large : r.val ≤ t) (long : n=r.val+1+2*a+2*(l+t))
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (reach : ∃ v, n+r.val-1 ≤ f v) : ContainsSubdigraph D (Relay.target r l t) := by
  by_contra miss
  obtain ⟨g,w,R,rr,rank,sep,path,br,wp,wh⟩ := highSplit D A ori sub r pos len pl
    (by omega) (by unfold Jump.Room;omega) long budget f ok reach miss
  have gi : Function.Injective (f ∘ g) := by
    intro i k h
    change f (g i)=f (g k) at h
    rw [rank,rank] at h
    exact Fin.ext (by omega)
  have mono (i k : Fin n) (lt : i.val<k.val) : f (g i)<f (g k) := by rw [rank,rank];omega
  have cap (i : Fin n) : 0 < f (g i) ∧ f (g i) ≤ i.val+r.val := by rw [rank];omega
  have inj : Function.Injective g := Function.Injective.of_comp gi
  have deg : c+(l+t) ≤ (inc A univ w).card+(r.val+1)/2 := by
    obtain ⟨q,_,lo,hq⟩ := ok.safe w wp
    have := card_le_card (show inc A (pool f q) w ⊆ inc A univ w from
      filter_subset_filter _ (subset_univ _))
    omega
  obtain ⟨K,j,idx,e,paid,mass,prior⟩ := push D A ori sub r pos (by omega) large
    (by omega) budget f ok g w gi sep path cap mono R rr br deg miss
  obtain ⟨q,_,lt,cnt⟩ := ok.safe _ (cap K).1
  obtain ⟨U,us,sz,cheap⟩ := pick A g w f cap pos (by omega) mass prior q (by have := cap K;omega)
  let h := fun i : Fin (n-j) => (⟨j+i.val,by omega⟩ : Fin n)
  let P : Fin (n-j) := ⟨r.val,by omega⟩
  have hp : h P=K := Fin.ext (by dsimp [h,P];omega)
  have pp : P.val=r.val := rfl
  let u := g ∘ h
  have up : u P=g K := by simp [u,hp]
  have hi : Function.Injective h := by
    intro i k a
    have := congrArg Fin.val a
    dsimp [h] at this;exact Fin.ext (by omega)
  have dis (i) : u i ∉ U := by
    intro v
    obtain ⟨z,hz,eq⟩ := mem_image.mp (mem_inter.mp (us v)).2
    have a : z=h i := inj eq
    have b := (mem_filter.mp hz).2
    rw [a] at b;dsimp [h] at b;omega
  have pe (i k) (b : i.val+1=k.val) : clearOf A U (u k) (u i) :=
    ⟨path _ _ (by dsimp [h];omega),dis _⟩
  have raw := reserveAfter A ori P u f (a:=a) (l:=l) (t:=t) (m:=m) (by omega) (by omega)
    (fun _ _ b => path _ _ (by dsimp [h];omega)) q (by rw [up];exact cnt) U cheap
  obtain ⟨b,bi,bp,_,_,arcs,slots⟩ := sectionOf (clearOf A U) r P len (by omega)
    (j:=0) (by omega) fit (by omega) u (inj.comp hi) pe (by rw [pp] at raw;exact raw)
  apply miss
  have pivot : (u ∘ b) r=u P := by simp only [Function.comp_apply,bp]
  refine finish D A ori sub r (u ∘ b) w ((inj.comp hi).comp bi) (fun _ => sep _)
    (fun i k a => (arcs i k a).1) (by rw [pivot,up];exact e) U ?_ sz.ge ?_
  · intro x hx
    refine mem_sdiff.mpr ⟨(mem_inter.mp (us hx)).1,?_⟩
    intro v
    obtain ⟨i,_,rfl⟩ := mem_image.mp v
    exact dis (b i) hx
  rw [pivot]
  apply slots.trans
  apply card_le_card
  intro x hx
  obtain ⟨hx,free⟩ := mem_sdiff.mp hx
  obtain ⟨arc,no⟩ := (mem_filter.mp hx).2
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,arc⟩,fun z =>
    (mem_union.mp z).elim no (fun y => free (mem_union_right _ y))⟩
#print axioms plenty

end BurrP1.Twin.Spine.Crook

/- CrookFew -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

set_option maxHeartbeats 4400000 in
theorem moderate (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (len : c=r.val+1+a)
    (span : 2*r.val-2 ≤ a) (light : 2*l≤r.val) (pl : 1≤l)
    (short : t<r.val) (long : n=r.val+1+2*a+2*(l+t))
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (reach : ∃ v, n+r.val-1 ≤ f v) : ContainsSubdigraph D (Relay.target r l t) := by
  let d := if t≤l then l+t else l
  let S := fee r.val-(l+t-d)
  let L := if t≤l then t+(r.val+1)/2-1-l else t+(r.val+1)/2-1
  let J := (d+S-1)+L
  let F := fee (r.val+J)
  have arm : 0<a := by omega
  have check : d+S ≤ a ∧ L ≤ a ∧ l+F ≤ a ∧ J+(l+F-1) ≤ a+2*(l+t) := by
    unfold F J L S d fee
    split_ifs <;> omega
  obtain ⟨fit,up,fit',end'⟩ := check
  by_contra miss
  obtain ⟨g,w,R,rr,rank,sep,path,br,wp,wh⟩ := highSplit D A ori sub r pos len pl
    (by omega) (by unfold Jump.Room;omega) long budget f ok reach miss
  have gi : Function.Injective (f ∘ g) := by
    intro i k h
    change f (g i)=f (g k) at h
    rw [rank,rank] at h
    exact Fin.ext (by omega)
  have mono (i k : Fin n) (lt : i.val<k.val) : f (g i)<f (g k) := by rw [rank,rank];omega
  have cap (i : Fin n) : 0 < f (g i) ∧ f (g i) ≤ i.val+r.val := by rw [rank];omega
  have inj : Function.Injective g := Function.Injective.of_comp gi
  have deg : c+(l+t) ≤ (inc A univ w).card+(r.val+1)/2 := by
    obtain ⟨q,_,lo,hq⟩ := ok.safe w wp
    have := card_le_card (show inc A (pool f q) w ⊆ inc A univ w from
      filter_subset_filter _ (subset_univ _))
    omega
  have raw := stock A ori R (j:=0) (R:=r.val) (a:=a) (d:=l+t) rr pos (by omega)
    (by omega) g w f ok gi path cap mono br
  obtain ⟨h,hi,hr,span,gaps,pe,slots⟩ := sectionOf A r R len arm (j:=0) rr fit
    (by omega) g inj path (by unfold S d;split_ifs <;> omega)
  let p := g ∘ h
  have pr : p r=g R := by simp [p,hr]
  have branch : A (p r) w := pr.symm ▸ br
  have used : d ≤ (inc A univ (p r) \ univ.image p).card := by
    rw [pr]
    exact slots.trans (card_le_card (sdiff_subset_sdiff Subset.rfl subset_union_right))
  have lack : (inc A univ w \ univ.image p).card < (if t≤l then t else l+t) := by
    by_contra! enough
    apply miss
    unfold d at used
    split_ifs at enough used
    · exact Drift.ready D A ori sub r p w (inj.comp hi) (fun _ => sep _) pe branch enough used
    exact readyDual D A ori sub r p w (inj.comp hi) (fun _ => sep _) pe branch used enough
  obtain ⟨i,lo,high,hit,count⟩ := lastHit A r p w branch L (by omega)
  let U := inc A univ w ∩ (univ.filter fun z : Fin c => z.val+r.val < i.val).image p
  have big : t ≤ U.card := by
    change (inc A univ w).card+L ≤ c+(inc A univ w \ univ.image p).card+U.card at count
    unfold L at count
    split_ifs at count lack <;> omega
  let K := h i
  let j := K.val-r.val
  have bound : j ≤ J := by
    have x : K.val ≤ i.val+(d+S-1) := by simpa only [zero_add] using (span i).2
    unfold j J;omega
  have idx : K.val=r.val+j := by
    have x : i.val ≤ K.val := by simpa only [zero_add] using (span i).1
    unfold j;omega
  have small : fee (r.val+j) ≤ F := by unfold F fee;omega
  apply miss
  refine reuse D A ori sub r pos len arm (j:=j) (by omega) (by omega)
    budget f ok g w gi sep path cap mono K idx hit (big.trans (card_le_card ?_))
  intro x hx
  refine mem_inter.mpr ⟨(mem_inter.mp hx).1,?_⟩
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_inter.mp hx).2
  have sm := (mem_filter.mp hz).2
  have key : i.val+(h z).val ≤ z.val+K.val := gaps z i (by omega)
  exact mem_image.mpr ⟨h z,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩
#print axioms moderate
end BurrP1.Twin.Spine.Crook

/- CrookUniform -/
namespace BurrP1.Twin.Spine.Crook
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c a l t : ℕ}

-- The dual of this statement follows by reversing the whole host.
theorem uniform (D : Digraph V) (r : Fin c) (pos : 0<r.val) (len : c=r.val+1+a)
    (arm : 2*r.val ≤ a+2)
    (chi : ((2*(c+1+(l+t))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (Relay.target r l t) := by
  by_cases one : r.val=1
  · exact Drift.first D r one l t chi
  have two : 2 ≤ r.val := by omega
  by_cases empty : l=0
  · subst l;exact tipWide D r two len (by omega) chi
  by_cases heavy : r.val+1 ≤ 2*l
  · apply Drift.pair D r len _ chi
    refine .inr ⟨two,.inl ⟨heavy,?_⟩⟩
    unfold Jump.Room Jump.loss
    split_ifs <;> omega
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  let m := c+(l+t)-2
  let n := r.val+1+2*a+2*(l+t)
  have budget : c+(l+t)=m+2 := by unfold m;omega
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(m+1)+2=2*(c+1+(l+t))-2 by omega];exact chi
  obtain ⟨s,f,ok,reach⟩ := Wide.longFork E.Adj ori (c:=n+r.val-1)
    (by unfold n;omega) (by unfold n;omega) ch
  by_cases many : r.val ≤ t
  · exact plenty D E.Adj ori sub r two len (by omega) (by omega) (by omega)
      many (n:=n) rfl budget f ok reach
  exact moderate D E.Adj ori sub r two len (by omega) (by omega) (by omega)
    (by omega) (n:=n) rfl budget f ok reach
#print axioms uniform

-- A single leaf at the extra tip, with arbitrary load at the fork.
theorem oneTip (D : Digraph V) (r : Fin c) (pos : 3≤r.val) (len : c=r.val+1+a)
    (wide : r.val ≤ a) (extra : 3*((r.val+1)/2) ≤ a+8)
    (chi : ((2*(c+1+(l+1))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (Relay.target r l 1) := by
  by_cases empty : l=0
  · subst l;exact tipWide D r (by omega) len wide chi
  by_cases heavy : r.val+1 ≤ 2*l
  · apply Drift.pair D r len _ chi
    refine .inr ⟨by omega,.inl ⟨heavy,?_⟩⟩
    unfold Jump.Room Jump.loss
    split_ifs <;> omega
  exact pair D r (by omega) len (by omega)
    (linearBounds pos (by omega) (by omega) (by omega) (by omega)) chi
#print axioms oneTip
end BurrP1.Twin.Spine.Crook
