import Notch
namespace BurrP1.Twin.Spine.Offset
open Finset SimpleGraph Wide Notch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
variable (cl : Clean A f r p w)

def LowEnd (A : V → V → Prop) (f : V → ℕ) (p : Fin c → V) (w : V) :=
  ∀ o i : Fin c, o.val=0 → i.val=1 → ∀ y, A (p i) y → f y=1 → y≠w → f (p o)=1

omit [Fintype V] [DecidableRel A] in
include b best cl rr in
theorem reset (o i : Fin c) (O : o.val=0) (I : i.val=1) (y : V)
    (ey : A (p i) y) (ry : f y=1) (ny : y≠w) :
    ∃ q, Frame A f r q w ∧ Best A f r q ∧ Clean A f r q w ∧ LowEnd A f q w := by
  have cap := b.cap i
  have := b.mono o i (by omega)
  have := b.pos o
  let q (a : Fin c) := if a.val=0 then y else p a
  have same (a : Fin c) (h : 0<a.val) : q a=p a := if_neg (by omega)
  have top : q r=p r := same _ (by omega)
  have fr : Frame A f r q w := by
    refine ⟨b.wp,b.wh,?_,?_,?_,?_,?_,by rw [top];exact b.br⟩
    · intro a;unfold q;split
      · omega
      exact b.cap _
    · intro a;unfold q;split
      · omega
      exact b.pos _
    · intro a d ad
      rw [same d (by omega)]
      unfold q;split
      · by_cases g : i=d
        · subst d;omega
        have := b.mono i d (by omega);omega
      exact b.mono a d ad
    · intro a;unfold q;split
      · exact ny
      exact b.sep _
    intro a d ad
    rw [same d (by omega)]
    unfold q;split
    · rw [show d=i by apply Fin.ext;omega]
      exact ey
    exact b.path _ _ ad
  have bst : Best A f r q := fun t z h => by rw [top];exact best t z h
  have lo (a : Fin c) (h : a.val=0) : f (q a)=1 := by simp [q,h,ry]
  refine ⟨q,fr,bst,⟨?_,?_⟩,?_⟩
  · intro j j1 t ht eq
    rw [same j (by omega)]
    exact cl.1 j j1 t ht (eq.trans top)
  · intro j hj hi;have := lo j hj;omega
  intro j k hj _ _ _ _ _
  exact lo j hj

omit [DecidableRel A] in
include good in
theorem selectLow (hr : 6≤r.val) (reach : ∃ v, c+r.val-2≤f v) :
    ∃ (p : Fin c → V) (w : V), Frame A f r p w ∧ Best A f r p ∧ Clean A f r p w ∧ LowEnd A f p w := by
  let o : Fin c := ⟨0,by omega⟩
  let i : Fin c := ⟨1,by omega⟩
  let h : Fin c := ⟨2,by omega⟩
  let l : Fin c := ⟨r.val-1,by omega⟩
  have R : l.val+1=r.val := by dsimp [l];omega
  obtain ⟨p,w,b,bst,mn,av⟩ := Notch.select good (by omega) reach o i h l rfl rfl rfl R
  have clean : Clean A f r p w := by
    constructor
    · intro j hj;rw [show j=i by apply Fin.ext;exact hj];exact mn
    intro j hj hi
    rw [show j=o by apply Fin.ext;exact hj] at hi
    refine ⟨?_,(av hi).2⟩
    intro a ha
    rw [show a=l by apply Fin.ext;omega]
    exact (av hi).1.2
  by_cases low : LowEnd A f p w
  · exact ⟨p,w,b,bst,clean,low⟩
  unfold LowEnd at low
  push Not at low
  obtain ⟨j,k,hj,hk,y,e,t,n,_⟩ := low
  obtain ⟨q,a,d,u,v⟩ := reset (by omega) b bst clean j k hj hk y e t n
  exact ⟨q,w,a,d,u,v⟩
#print axioms reset
#print axioms selectLow
end BurrP1.Twin.Spine.Offset
namespace BurrP1.Twin.Spine.Offset
open Finset SimpleGraph Wide Notch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
variable (cl : Clean A f r p w)

set_option maxHeartbeats 2200000 in
omit [Fintype V] [DecidableRel A] in
include good b best in
theorem down (hr : 6≤r.val) (i l : Fin c) (I : i.val=1) (R : l.val+1=r.val)
    (y z : V) (ey : A (p i) y) (hy : 1<f y) (ly : f y<f (p i))
    (ez : A (p l) z) (pz : 0<f z) (lz : f z<f (p l)) (ne : y≠z)
    (sep : ∀ a : Fin c, 0<a.val → p a≠z) : False := by
  obtain ⟨v,ev,pv,lv,nv⟩ := lower good y z hy
  let u (a : Fin c) : Fin c := ⟨a.val-1,by omega⟩
  let q (a : Fin c) := if a.val=0 then v else if a.val=1 then y else p (u a)
  have same (a : Fin c) (h : 2≤a.val) : q a=p (u a) := by unfold q;split_ifs <;> first | rfl | omega
  have high (a : Fin c) (h : 2≤a.val) : f y < f (p (u a)) := by
    by_cases g : a.val=2
    · rw [show u a=i by apply Fin.ext;dsimp [u];omega];exact ly
    exact ly.trans (b.mono i (u a) (by dsimp [u];omega))
  have pivot : q r=p l := by rw [same _ (by omega),show u r=l by apply Fin.ext;dsimp [u];omega]
  have fr : Frame A f r q z := by
    refine ⟨pz,by have := b.cap l;omega,?_,?_,?_,?_,?_,by rw [pivot];exact ez⟩
    · intro a;have := b.cap i;unfold q;split_ifs <;> try omega
      apply (b.cap _).trans;dsimp [u];omega
    · intro a;unfold q;split_ifs <;> first | omega | exact b.pos _
    · intro a d ad
      by_cases g : 2≤a.val
      · rw [same a g,same d (by omega)];exact b.mono _ _ (by dsimp [u];omega)
      by_cases j : 2≤d.val
      · rw [same d j];have := high d j;unfold q;split_ifs <;> omega
      unfold q;split_ifs <;> omega
    · intro a;unfold q;split_ifs
      · exact nv
      · exact ne
      exact sep _ (by dsimp [u];omega)
    intro a d ad
    by_cases g : 2≤a.val
    · rw [same a g,same d (by omega)];exact b.path _ _ (by dsimp [u];omega)
    by_cases j : d.val=2
    · rw [same d (by omega),show u d=i by apply Fin.ext;dsimp [u];omega]
      simp [q,show a.val=1 by omega,ey]
    simp [q,show a.val=0 by omega,show d.val=1 by omega,ev]
  have := best _ _ fr
  rw [pivot] at this
  exact (b.mono l r (by omega)).not_ge this

set_option maxHeartbeats 2400000 in
omit [DecidableRel A] in
include good b cl in
theorem tail (hr : 6≤r.val) (i l : Fin c) (I : i.val=1) (R : l.val+1=r.val)
    (hi : r.val-1≤f (p i)) (hw : r.val-2≤f w) (z y : V)
    (ez : A (p l) z) (hz : f z=r.val-1) (nz : z≠w)
    (ey : A z y) (hy : f y=r.val-2) (ny : y≠w) : False := by
  have il := b.mono i l (by omega)
  obtain ⟨u,top,rank,step⟩ := traceRank _ _ _ _ (valid good) (f y-1) y (by omega)
  let t (n : ℕ) := if n=r.val-2 then z else u n
  have tr (n) (h : n<l.val) : f (t n)=n+1 := by
    unfold t;split
    · omega
    rw [rank _ (by omega)]
  have te (n) (h : n+1<l.val) : A (t (n+1)) (t n) := by
    unfold t;rw [if_neg (show n≠r.val-2 by omega)]
    split
    · rw [show n=f y-1 by omega,top];exact ey
    exact step _ (by omega)
  let q (a : Fin c) := if a.val<l.val then t a.val else p a
  have lo (a : Fin c) (s : a.val<l.val) : f (q a)=a.val+1 := by unfold q;rw [if_pos s,tr _ s]
  have up (a : Fin c) (s : l.val≤a.val) : q a=p a := if_neg (by omega)
  have high (a : Fin c) (h : l.val≤a.val) : f (p i)<f (p a) := b.mono _ _ (by omega)
  have fr : Frame A f r q w := by
    refine ⟨b.wp,b.wh,?_,?_,?_,?_,?_,by rw [up _ (by omega)];exact b.br⟩
    · intro a
      rcases lt_or_ge a.val l.val with h|h
      · rw [lo _ h];omega
      rw [up _ h];exact b.cap _
    · intro a
      rcases lt_or_ge a.val l.val with h|h
      · rw [lo _ h];omega
      rw [up _ h];exact b.pos _
    · intro a d ad
      rcases lt_or_ge d.val l.val with s|s
      · rw [lo _ s,lo _ (by omega)];omega
      rw [up _ s]
      rcases lt_or_ge a.val l.val with g|g
      · rw [lo _ g];have := high d s;omega
      rw [up _ g];exact b.mono _ _ ad
    · intro a
      rcases lt_or_ge a.val l.val with h|h
      · intro e
        have k := lo _ h
        rw [e] at k
        unfold q at e;rw [if_pos h] at e
        unfold t at e;split at e
        · contradiction
        rw [show a.val=f y-1 by omega,top] at e;contradiction
      rw [up _ h];exact b.sep _
    intro a d ad
    rcases lt_or_ge d.val l.val with s|s
    · unfold q;rw [if_pos s,if_pos (by omega),← ad];exact te _ (by omega)
    rw [up _ s]
    rcases lt_or_ge a.val l.val with g|g
    · unfold q;rw [if_pos g,show d=l by apply Fin.ext;omega]
      unfold t;rw [if_pos (by omega)];exact ez
    rw [up _ g];exact b.path _ _ ad
  have := cl.1 i I q fr (up _ (by omega))
  have := lo i (by omega);omega
#print axioms down
#print axioms tail
end BurrP1.Twin.Spine.Offset
namespace BurrP1.Twin.Spine.Offset
open Finset SimpleGraph Wide Notch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
variable (cl : Clean A f r p w)

set_option maxHeartbeats 2500000 in
omit [DecidableRel A] in
include good b best cl in
theorem lock (hr : 6≤r.val) (o i : Fin c) (O : o.val=0) (I : i.val=1)
    (hi : r.val-1≤f (p i)) (hw : r.val-2≤f w)
    (exit : f (p i)<r.val → f (p o)=r.val-2)
    : ((∃ y z, A (p i) y ∧ A (p i) z ∧ 1<f y ∧ f y<f (p i) ∧ 1<f z ∧ f z<f (p i) ∧ y≠z) ∨
      (r.val≤f (p i) ∧ r.val≤f w)) → False := by
  let l : Fin c := ⟨r.val-1,by omega⟩
  let j : Fin c := ⟨r.val-2,by omega⟩
  have R : l.val+1=r.val := by dsimp [l];omega
  have J : j.val+1=l.val := by dsimp [j];omega
  have il := b.mono i l (by omega)
  have ci := b.cap i
  obtain ⟨z,ed,pz,lz,nz⟩ := lower good (p l) (p j) (by omega)
  have sep (a : Fin c) (h : 0<a.val) : p a≠z := by
    intro eq
    subst z
    have lt : a.val<l.val := by
      by_contra! ge
      rcases eq_or_lt_of_le ge with g|g
      · rw [Fin.ext g] at lz;omega
      exact (b.mono l a g).not_ge lz.le
    have : a.val≠j.val := fun g => nz (congrArg p (Fin.ext g))
    by_cases k : r.val≤f (p a)
    · exact noSkip good (by omega) b best l a R (by omega) k ed
    have eqi : a=i := by
      by_contra u
      have := b.mono i a (by omega);omega
    subst a
    exact tail good b cl hr i l I R hi hw _ _ ed (by omega) (b.sep _) (b.path o i (by omega))
      (exit (by omega)) (b.sep _)
  intro fork
  rcases fork with ⟨v,u,a,b',hv,lv,hu,lu,ne⟩|⟨big,high⟩
  · by_cases e : v=z
    · exact down good b best hr i l I R u z b' hu lu ed pz lz (by subst z;exact ne.symm) sep
    exact down good b best hr i l I R v z a hv lv ed pz lz e sep
  obtain ⟨v,e,rank⟩ := (good (p i) (by omega)).1
  by_cases same : v=z
  · subst z
    obtain ⟨u,h,t⟩ := (good v (by omega)).1
    exact tail good b cl hr i l I R hi hw v u ed (by omega) (by intro a;rw [a] at rank;omega)
      h (by omega) (by intro a;rw [a] at t;omega)
  exact down good b best hr i l I R v z e (by omega) (by omega) ed pz lz same sep

omit [DecidableRel A] in
include good b best cl in
theorem lowStart (hr : 6≤r.val) (low : LowEnd A f p w) (o : Fin c) (O : o.val=0)
    (ho : r.val-2≤f (p o)) (hw : r.val-2≤f w) : False := by
  let i : Fin c := ⟨1,by omega⟩
  have I : i.val=1 := rfl
  have h := b.mono o i (by omega)
  obtain ⟨y,e,py,ly,n⟩ := lower good (p i) (p o) (by omega)
  have hy : 1<f y := by
    by_contra! a
    have := low o i O I y e (by omega) (by intro q;rw [q] at a;omega);omega
  exact lock good b best cl hr o i O I (by omega) hw (by intro;omega)
    (.inl ⟨y,p o,e,b.path o i (by omega),hy,ly,by omega,h,n⟩)
#print axioms lock
#print axioms lowStart
end BurrP1.Twin.Spine.Offset
namespace BurrP1.Twin.Spine.Offset
open Finset SimpleGraph Wide Notch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
variable (cl : Clean A f r p w)
set_option maxHeartbeats 2400000 in
omit [Fintype V] [DecidableRel A] in
include ori good rr b cl in
theorem repair (j k : Fin c) (hj : j.val≤1) (hk : k.val=3)
    (rank : 3≤f (p j)) (high : A w (p j)) (e : A (p k) (p j)) : False := by
  have := b.cap j
  let i : Fin c := ⟨1,by omega⟩
  have hi : i.val=1 := rfl
  obtain ⟨y,ey,ry⟩ := (good (p j) (by omega)).1
  obtain ⟨z,ez,pz,rz,nz⟩ := lower good y w (by omega)
  let q (l : Fin c) := if l.val=0 then z else if l.val=1 then y else if l.val=2 then p j else p l
  have same (l : Fin c) (l3 : 3≤l.val) : q l=p l := by unfold q;split_ifs <;> first | rfl | omega
  have ge (l : Fin c) (l3 : 3≤l.val) : f (p j)<f (p l) := b.mono j l (by omega)
  have fr : Frame A f r q w := by
    refine ⟨b.wp,b.wh,?_,?_,?_,?_,?_,by rw [same _ (by omega)];exact b.br⟩
    · intro l;unfold q;split_ifs <;> first | omega | exact b.cap _
    · intro l;unfold q;split_ifs <;> first | omega | exact b.pos _
    · intro l m lm
      by_cases a : 3≤l.val
      · rw [same l a,same m (by omega)];exact b.mono _ _ lm
      by_cases d : 3≤m.val
      · rw [same m d];have := ge m d;unfold q;split_ifs <;> omega
      unfold q;split_ifs <;> omega
    · intro l;unfold q;split_ifs
      · exact nz
      · intro eq;subst y;exact ori _ _ high ey
      · exact b.sep _
      exact b.sep _
    intro l m step
    by_cases a : 3≤l.val
    · rw [same l a,same m (by omega)];exact b.path _ _ step
    by_cases d : m.val=3
    · rw [show m=k by apply Fin.ext;omega,same k (by omega)]
      simp [q,show l.val=2 by omega]
      exact e
    unfold q;split_ifs <;> omega
  have cmp := cl.1 i hi q fr (same _ (by omega))
  have : f (p j)≤f (p i) := by
    rcases lt_or_eq_of_le (show j.val ≤ i.val by omega) with a|a
    · exact (b.mono j i a).le
    rw [Fin.ext a]
  simp [q,hi] at cmp
  omega
#print axioms repair
end BurrP1.Twin.Spine.Offset
namespace BurrP1.Twin.Spine.Offset
open Finset SimpleGraph Wide Notch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
variable (cl : Clean A f r p w)

omit [Fintype V] [DecidableRel A] in
include b in
theorem quota {S : Finset V} (sub : S ⊆ insert w (univ.image p)) (X : Finset (Fin c))
    (cost : c+1≤S.card+X.card) (absent : ∀ i∈X, p i∉S) :
    w∈S ∧ ∀ j, j∉X → p j∈S := by
  have inj : Function.Injective p := Function.Injective.of_comp b.base.inj
  have dis : Disjoint S (X.image p) := by
    apply Finset.disjoint_left.mpr
    intro v hv he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact absent i hi hv
  have eq : S ∪ X.image p = insert w (univ.image p) := by
    apply eq_of_subset_of_card_le (union_subset sub (Subset.trans (image_mono p (subset_univ _)) (subset_insert _ _)))
    rw [card_union_of_disjoint dis,card_image_of_injective _ inj]
    exact (card_insert_le _ _).trans ((Nat.add_le_add_right
      (card_image_le.trans (by simp : (univ : Finset (Fin c)).card ≤ c)) _).trans cost)
  constructor
  · have : w∈S ∪ X.image p := by rw [eq];exact mem_insert_self _ _
    apply (mem_union.mp this).resolve_right
    intro yes
    obtain ⟨i,_,e⟩ := mem_image.mp yes
    exact b.sep i e
  intro j hj
  have : p j∈S ∪ X.image p := by rw [eq];exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))
  exact (mem_union.mp this).resolve_right (by simpa [inj.eq_iff] using hj)
#print axioms quota

end BurrP1.Twin.Spine.Offset
namespace BurrP1.Twin.Spine.Offset
open Finset SimpleGraph Wide Notch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
variable (cl : Clean A f r p w)

set_option maxHeartbeats 3000000 in
include ori good safe budget b best in
theorem upperCut (hr : 6≤r.val) (n : ℕ) (hn : r.val=2*n+4) (i : Fin c)
    (bad : (inc A univ (p i) \ insert w (univ.image p)).card+n<d) :
    ∃ t, t<f (p i) ∧ t<r.val ∧
      2*c+2*n ≤ 2*(inc A (pool f t) (p i) ∩ insert w (univ.image p)).card+t+1 := by
  let v := p i
  have vb : v∈insert w (univ.image p) := mem_insert_of_mem (mem_image_of_mem p (mem_univ i))
  let B := insert w (univ.image p)
  have rr : 4≤r.val := by omega
  have fit (i) : 0 < f (p i) ∧ f (p i) ≤ c+(r.val-1)-1 :=
    ⟨b.pos i,by have := b.cap i;omega⟩
  have vf : 0<f v ∧ f v < c+(r.val-1) := ⟨b.pos i,by have := fit i;unfold v;omega⟩
  obtain ⟨t,lt,bill⟩ := need safe budget vf.1 bad
  let S := inc A (pool f t) v ∩ B
  let C := B ∩ pool f t
  change 2*c+2*n≤2*S.card+t+1 at bill
  have lim : C.card+t ≤ c+(r.val-1) := Wide.capPool f p w b.base.inj fit t (by omega)
  have vc : v∈C := mem_inter.mpr ⟨vb,mem_filter.mpr ⟨mem_univ _,.inr lt⟩⟩
  have u : S ⊆ C.erase v := by
    intro y hy
    obtain ⟨a,b'⟩ := mem_inter.mp hy
    obtain ⟨k,e⟩ := mem_filter.mp a
    exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e e,mem_inter.mpr ⟨b',k⟩⟩
  have := card_le_card u
  have := card_erase_add_one vc

  change t<f (p i) at lt
  suffices small : t<r.val from ⟨t,lt,small,bill⟩
  by_contra! big
  have cap := b.cap i
  have self : p i∉S := fun a => (mem_erase.mp (u a)).1 rfl
  have out (j) (e : f (p j) ≤ t) : p j∉S := fun a =>
    (not_lt.mpr e) ((mem_filter.mp (mem_filter.mp (mem_inter.mp a).1).1).2.resolve_left (b.pos j).ne')
  have sub : S⊆B := inter_subset_right
  let o : Fin c := ⟨0,by omega⟩
  let j : Fin c := ⟨1,by omega⟩
  let h : Fin c := ⟨2,by omega⟩
  let l : Fin c := ⟨r.val-1,by omega⟩
  have O : o.val=0 := rfl
  have J : j.val=1 := rfl
  have H : h.val=2 := rfl
  have R : l.val+1=r.val := by dsimp [l];omega
  have a := out o (by have := b.cap o;omega)
  have a' := out j (by have := b.cap j;omega)
  have yes (k : Fin c) (k0 : t+2≤r.val+k.val) (ne : k.val≠i.val) : A (p k) (p i) := by
    suffices y : p k∈S from (mem_filter.mp (mem_inter.mp y).1).2
    by_cases same : t=r.val
    · apply (quota b sub {o,j,i} ?_ ?_).2
      · simp;omega
      · rw [card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),card_singleton]
        omega
      simp only [mem_insert,mem_singleton]
      rintro _ (rfl|rfl|rfl) <;> assumption
    have a'' := out h (by have := b.cap h;omega)
    apply (quota b sub {o,j,h,i} ?_ ?_).2
    · simp;omega
    · rw [card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),
        card_insert_of_notMem (by simp;omega),card_singleton]
      omega
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl|rfl) <;> assumption
  by_cases small : i.val≤3
  · exact noSkip good rr b best l i R (by omega) (by omega) (yes l (by omega) (by omega))
  let y : Fin c := ⟨i.val-1,by omega⟩
  have Y : y.val+1=i.val := by dsimp [y];omega
  exact ori _ _ (b.path _ _ Y) (yes y (by omega) (by omega))
#print axioms upperCut

end BurrP1.Twin.Spine.Offset
namespace BurrP1.Twin.Spine.Offset
open Finset SimpleGraph Wide Notch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
variable (cl : Clean A f r p w)
set_option maxHeartbeats 4200000 in
include ori good safe budget b best cl in
theorem rigid (lowEnd : LowEnd A f p w) (hr : 6≤r.val) (n : ℕ) (hn : r.val=2*n+4) (i : Fin c)
    (bad : (inc A univ (p i) \ insert w (univ.image p)).card+n<d) :
    False := by
  let B := insert w (univ.image p)
  let o : Fin c := ⟨0,by omega⟩
  let h : Fin c := ⟨2,by omega⟩
  let k : Fin c := ⟨3,by omega⟩
  let l : Fin c := ⟨r.val-1,by omega⟩
  have O : o.val=0 := rfl
  have H : h.val=2 := rfl
  have K : k.val=3 := rfl
  have R : l.val+1=r.val := by dsimp [l];omega
  have rr : 4≤r.val := by omega
  have sz : B.card ≤ c+1 := (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (by simp : (univ : Finset (Fin c)).card ≤ c)) _)
  have incl (j) : p j ∈ B := mem_insert_of_mem (mem_image_of_mem p (mem_univ j))
  have pi : Function.Injective p := Function.Injective.of_comp b.base.inj
  obtain ⟨t,lt,tl,bill⟩ := upperCut ori good safe budget b best hr n hn i bad
  let S := inc A (pool f t) (p i) ∩ B
  change 2*c+2*n≤2*S.card+t+1 at bill
  have sub : S ⊆ B := inter_subset_right
  have out {x} (e : ¬ A x (p i)) : x∉S := fun u => e (mem_filter.mp (mem_inter.mp u).1).2
  have self : p i∉S := out (fun e => ori _ _ e e)
  have low : 1<f (p i) := by
    have := card_le_card (show S⊆B.erase (p i) from fun v u =>
      mem_erase.mpr ⟨by rintro rfl;contradiction,sub u⟩)
    have := card_erase_add_one (incl i);omega
  let y : Fin c := if i.val=0 then h else ⟨i.val-1,by omega⟩
  have Y : (i.val=0 ∧ y.val=2) ∨ y.val+1=i.val := by unfold y;split_ifs <;> dsimp [h] <;> omega
  have no : p y∉S := by
    apply out
    rcases Y with e|e
    · exact (cl.2 i e.1 low).2 _ _ (by omega) (by omega)
    exact ori _ _ (b.path _ _ e)
  have ne : p i≠p y := fun e => by have := pi e;omega
  have := Trio.two sz sub (incl i) self (incl y) no ne

  have cut : r.val-3≤t := by omega
  by_cases high : t=r.val-1
  · let j : Fin c := ⟨1,by omega⟩
    have J : j.val=1 := rfl
    have ci := b.cap i
    have miss : p o∉S := by
      intro a
      have := (mem_filter.mp (mem_filter.mp (mem_inter.mp a).1).1).2.resolve_left (b.pos o).ne'
      have := b.cap o;omega
    let z := if i.val=1 then l else y
    have Z : (i.val=1 ∧ z.val=l.val) ∨ (2 ≤ i.val ∧ z.val+1=i.val) := by
      unfold z;split_ifs <;> omega
    have missz : p z∉S := by
      unfold z;split
      · exact out (noSkip good rr b best l i R (by omega) (by omega))
      exact no
    have cost : c+1≤S.card+({o,i,z} : Finset (Fin c)).card := by
      rw [card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),card_singleton]
      omega
    have full := quota b sub {o,i,z} cost (by
      simp only [mem_insert,mem_singleton]
      rintro _ (rfl|rfl|rfl) <;> assumption)
    obtain ⟨tw,ew⟩ := mem_filter.mp (mem_inter.mp full.1).1
    have fw := (mem_filter.mp tw).2.resolve_left b.wp.ne'
    by_cases one : i.val=1
    · have a := full.2 k (by simp;omega)
      exact repair ori good rr b cl i k (by omega) K (by omega) ew (mem_filter.mp (mem_inter.mp a).1).2
    by_cases two : i.val=2
    · have a := full.2 l (by simp;omega)
      exact noSkip good rr b best l i R (by omega) (by omega) (mem_filter.mp (mem_inter.mp a).1).2
    have a := full.2 j (by simp;omega)
    have := (mem_filter.mp (mem_filter.mp (mem_inter.mp a).1).1).2.resolve_left (b.pos j).ne'
    exact lock good b best cl hr o j O J (by omega) (by omega) (by intro;omega)
      (.inr ⟨by omega,by omega⟩)
  have num : c≤S.card+1 := by omega
  have yes {z : V} := allBut (z:=z) sz sub num (incl i) (incl y) self no ne
  have hit (j : Fin c) (a : j.val ≠ i.val) (q : j.val≠y.val) : t<f (p j) ∧ A (p j) (p i) := by
    have u := yes (incl j) (fun e => a (congrArg Fin.val (pi e.symm)))
      (fun e => q (congrArg Fin.val (pi e.symm)))
    obtain ⟨s,e⟩ := mem_filter.mp (mem_inter.mp u).1
    exact ⟨(mem_filter.mp s).2.resolve_left (b.pos j).ne',e⟩
  have sw := yes (mem_insert_self _ _) (b.sep i) (b.sep y)
  obtain ⟨tw,ew⟩ := mem_filter.mp (mem_inter.mp sw).1
  have fw := (mem_filter.mp tw).2.resolve_left b.wp.ne'

  have big : 2 ≤ i.val := by
    by_contra! small
    exact repair ori good rr b cl i k (by omega) K (by omega) ew (hit k (by omega) (by omega)).2
  have ho := (hit o (by omega) (by omega)).1
  exact lowStart good b best cl hr lowEnd o O (by omega) (by omega)
#print axioms rigid

end BurrP1.Twin.Spine.Offset
namespace BurrP1.Twin.Spine.Offset
open Finset SimpleGraph Wide Notch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
variable (cl : Clean A f r p w)

set_option maxHeartbeats 1800000 in
include ori good safe rr budget b best cl in
theorem slots (arm : r.val+1<c) (x : Wide.Base c) :
    d ≤ (inc A univ (Sum.elim p (fun _ => w) x) \ insert w (univ.image p)).card+
        loss r x := by
  let o : Fin c := ⟨0,by omega⟩
  let i : Fin c := ⟨1,by omega⟩
  let h : Fin c := ⟨2,by omega⟩
  let l : Fin c := ⟨r.val-1,by omega⟩
  let j : Fin c := ⟨r.val-2,by omega⟩
  have R : l.val+1=r.val := by dsimp [l];omega
  have J : j.val+1=l.val := by dsimp [j];omega

  obtain ⟨a0,a1⟩ := Notch.start ori good safe rr budget b best o i h l rfl rfl rfl R
    (fun v => (cl.2 o rfl v).2 o h rfl (by dsimp [h];omega))
  have aw := Notch.tip ori good safe rr budget b best o i j l rfl rfl J R (fun v => (cl.2 o rfl v).1 _ R)
  rcases x with k|x
  · simp only [loss,Sum.elim_inl]
    by_cases sm : k.val<2
    · rw [price,if_pos sm]
      rcases (show k=o ∨ k=i by have : o.val=0 := rfl;have : i.val=1 := rfl;omega) with e|e
      · rwa [e]
      rwa [e]
    exact body ori good safe rr budget b best k (by omega) arm
  exact aw
#print axioms slots

end BurrP1.Twin.Spine.Offset
namespace BurrP1.Twin.Spine.Offset
open Finset SimpleGraph Wide Notch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)

def critical (r : Fin c) (n : ℕ) (x : Wide.Base c) : Prop :=
  n<loss r x ∧ (r.val=2*n+4 → x=Sum.inr ())

def Test (r : Fin c) (u : Fin d → Wide.Base c) (g : ℕ) : Prop :=
  ∀ n : ℕ, n<(r.val-1)/2 →
    (univ.filter (fun j => critical r n (u j))).card+n < d+g

include ori good safe budget b best in
theorem isolated (cl : Clean A f r p w) (low : LowEnd A f p w) (hr : 6≤r.val) (n : ℕ) (hn : r.val=2*n+4)
    (x : Wide.Base c)
    (bad : (inc A univ (Sum.elim p (fun _ => w) x) \ insert w (univ.image p)).card+n<d) :
    x=Sum.inr () := by
  rcases x with i|u
  · exact (rigid ori good safe budget b best cl low hr n hn i bad).elim
  rfl
#print axioms isolated
end BurrP1.Twin.Spine.Offset
namespace BurrP1.Twin.Spine.Offset
open Finset SimpleGraph Wide Notch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
set_option maxHeartbeats 2500000 in
theorem pack (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (hr : 6≤r.val) (arm : r.val+1<c) (u : Fin d → Wide.Base c) (g : ℕ)
    (chi : ((2*(c+d+g) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (test : Test r u g) : Trio.FitsHere A r u := by
  let m := c+d+g-2
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*(m+1)+2=2*(c+d+g) by unfold m;omega]
  obtain ⟨s,f,ok,h⟩ := Wide.longFork A ori (c:=c+r.val-2) (by omega) (by unfold m;omega) ch
  have bd : c+(d+g)=m+2 := by unfold m;omega
  have rr : 4≤r.val := by omega
  obtain ⟨p,w,b,bst,cl,lowEnd⟩ := selectLow ok.path hr h
  have hd := slots ori ok.path ok.safe rr bd b bst cl arm
  let F (z : Fin d) := inc A univ (Sum.elim p (fun _ => w) (u z)) \ insert w (univ.image p)
  suffices ex : ∃ l : Fin d → V, Function.Injective l ∧ ∀ z, l z ∈ F z by
    obtain ⟨l,li,le⟩ := ex
    exact ⟨p,w,l,Function.Injective.of_comp b.base.inj,b.sep,b.path,b.br,li,le⟩
  apply (all_card_le_biUnion_card_iff_existsInjective' F).mp
  intro J
  by_contra! bad
  obtain ⟨y,hy⟩ := (show J.Nonempty from (card_pos.mp (by omega)))
  let n := d+g-J.card
  have := card_le_univ J
  rw [Fintype.card_fin] at this
  have size : J.card+n=d+g := by unfold n;omega
  have fail (j) (a : j∈J) : (F j).card+n<d+g := by
    have := card_le_card (subset_biUnion_of_mem F a)
    omega
  have more (j) (a : j∈J) : n<loss r (u j) := by
    have bound : d+g ≤ (F j).card+loss r (u j) := hd (u j)
    have := fail j a;omega
  have low := (more y hy).trans_le (upper r (u y) rr)
  have sub : J ⊆ univ.filter (fun j => critical r n (u j)) := by
    intro j a
    refine mem_filter.mpr ⟨mem_univ _,more j a,fun e => ?_⟩
    exact isolated ori ok.path ok.safe bd b bst cl lowEnd hr n e _ (fail j a)
  have := card_le_card sub
  have := test n low
  omega
#print axioms pack
end BurrP1.Twin.Spine.Offset
namespace BurrP1.Twin.Spine.Offset
open Finset SimpleGraph Wide Notch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
set_option maxHeartbeats 1800000 in
theorem transport (r : Fin c) (R : Fin m) (e : c=m+1) (h : R.val=r.val)
    (n : ℕ) (x : Wide.Base m) (crit : critical R n x) :
    critical r n (Sum.map (Fin.castLE (show m≤c by omega)) id x) := by
  rcases x with i|i
  · let j : Fin c := Fin.castLE (show m≤c by omega) i
    change critical r n (Sum.inl j)
    have ij : j.val=i.val := rfl
    have eq : i=R ↔ j=r := by constructor <;> intro g <;> apply Fin.ext <;> omega
    simp only [critical,loss,Sum.elim_inl,price] at crit ⊢
    simp only [eq,Sum.inl_ne_inr,imp_false] at crit ⊢
    split_ifs at crit ⊢ <;> omega
  change critical r n (Sum.inr i)
  simp only [critical,loss,Sum.elim_inr,h] at crit ⊢
  exact crit
set_option maxHeartbeats 2000000 in
theorem packedFree (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (hr : 6≤r.val) (arm : r.val+2<c) (u : Fin d → Wide.Base c) (g : ℕ)
    (chi : ((2*(c+d+g) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (empty : ∀ z j, u z=Sum.inl j → j.val+1≠c)
    (test : Test r u (g+1)) : Trio.FitsHere A r u := by
  apply crop A r u g chi (by omega) _ empty
  intro m e R h v ch hv rel
  obtain ⟨i,a,last⟩ := hv
  apply pack A ori R (by omega) (by omega) v g ch
  intro n low
  have sub : univ.filter (fun j => critical R n (v j)) ⊆
      (univ.filter (fun j => critical r n (u j))).image Fin.succ := by
    intro j hj
    have l := (mem_filter.mp hj).2
    cases j using Fin.cases with
    | zero =>
      have t := l.1
      rw [a,zero R i (by omega) last] at t;omega
    | succ z =>
      refine mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      rw [← rel z];exact transport r R e h n _ l
  have := (card_le_card sub).trans card_image_le
  have := test n (by omega);omega
#print axioms transport
#print axioms packedFree
end BurrP1.Twin.Spine.Offset
namespace BurrP1.Twin.Spine.Offset
open Finset SimpleGraph Wide Notch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
variable (cl : Clean A f r p w)

def Tight (A : V → V → Prop) (f : V → ℕ) (r : Fin c) (p : Fin c → V) (w : V) : Prop :=
  f w < 2*r.val-1 ∧ ∀ q v, Frame A f r q v → f v < 2*r.val-1 → f (p r) ≤ f (q r)

omit [DecidableRel A] in
include good rr in
theorem choose (reach : ∃ v, c+r.val-2≤f v) :
    ∃ p w, Frame A f r p w ∧ Tight A f r p w := by
  let S := univ.filter fun x : (Fin c → V) × V => Frame A f r x.1 x.2 ∧ f x.2 < 2*r.val-1
  have ex : S.Nonempty := by
    obtain ⟨p,w,b,h⟩ := makeFrame good r (by omega) reach
    exact ⟨(p,w),mem_filter.mpr ⟨mem_univ _,b,h⟩⟩
  obtain ⟨⟨p,w⟩,a,z⟩ := S.exists_min_image (fun x => f (x.1 r)) ex
  obtain ⟨b,h⟩ := (mem_filter.mp a).2
  exact ⟨p,w,b,h,fun q v l g => z (q,v) (mem_filter.mpr ⟨mem_univ _,l,g⟩)⟩

variable (tight : Tight A f r p w)
set_option maxHeartbeats 2300000 in
omit [DecidableRel A] in
include good rr b tight in
theorem shiftFork (j : Fin c) (early : j.val<r.val) (y z : V)
    (ey : A (p j) y) (ez : A (p j) z) (ne : y≠z) (ry : r.val≤f y)
    (lt : f y<f (p j)) (yz : f y≤f z) (limit : f z<2*r.val-1)
    (away : ∀ i : Fin c, j.val ≤ i.val → i.val+r.val < c+j.val → p i≠z) : False := by
  obtain ⟨q,qy,qr,qe⟩ := traceRank _ _ _ _ (valid good) (f y-1) y (by omega)
  let u (i : Fin c) : Fin c := ⟨j.val+(i.val-r.val),by omega⟩
  let t (i : Fin c) := if i.val<r.val then q (f y-r.val+i.val) else p (u i)
  have lo (i : Fin c) (l : i.val<r.val) : f (t i)=f y-r.val+i.val+1 := by
    unfold t;rw [if_pos l,qr _ (by omega)]
  have hi (i : Fin c) (l : r.val ≤ i.val) : t i=p (u i) := if_neg (by omega)
  have eq : t r=p j := by rw [hi _ le_rfl,show u r=j by apply Fin.ext;simp [u]]
  have mid (i : Fin c) (l : r.val ≤ i.val) : f y<f (t i) := by
    by_cases a : i=r
    · rwa [a,eq]
    rw [hi i l];exact lt.trans (b.mono _ _ (by dsimp [u];omega))
  have alt : Frame A f r t z := by
    refine ⟨by omega,by omega,?_,?_,?_,?_,?_,by rw [eq];exact ez⟩
    · intro i
      rcases lt_or_ge i.val r.val with l|l
      · rw [lo _ l];have := b.cap j;omega
      rw [hi i l];exact (b.cap (u i)).trans (by dsimp [u];omega)
    · intro i
      rcases lt_or_ge i.val r.val with l|l
      · rw [lo _ l];omega
      rw [hi i l];exact b.pos _
    · intro i k ik
      rcases lt_or_ge k.val r.val with l|l
      · rw [lo _ (by omega),lo _ l];omega
      rcases lt_or_ge i.val r.val with g|g
      · rw [lo _ g];have := mid k l;omega
      rw [hi i g,hi k l];exact b.mono _ _ (by dsimp [u];omega)
    · intro i
      rcases lt_or_ge i.val r.val with l|l
      · intro e
        have a := lo i l;rw [e] at a
        unfold t at e
        rw [if_pos l,show f y-r.val+i.val=f y-1 by omega,qy] at e
        exact ne e
      rw [hi i l];exact away _ (by dsimp [u];omega) (by dsimp [u];omega)
    intro i k ik
    by_cases l : k.val<r.val
    · unfold t;rw [if_pos l,if_pos (by omega),← ik,← Nat.add_assoc]
      exact qe _ (by omega)
    by_cases g : i.val<r.val
    · rw [show k=r by apply Fin.ext;omega,eq]
      unfold t;rw [if_pos g,show f y-r.val+i.val=f y-1 by omega,qy];exact ey
    rw [hi i (by omega),hi k (by omega)]
    exact b.path _ _ (by dsimp [u];omega)
  have bad := tight.2 _ _ alt limit
  rw [eq] at bad;exact (b.mono _ _ early).not_ge bad


omit [DecidableRel A] in
include good rr b tight in
theorem cannotPair (l j : Fin c) (last : l.val<r.val) (step : j.val+1=l.val)
    (hi : r.val≤f (p j)) (hw : r.val≤f w) : ¬ A (p l) w := by
  intro e
  have hl := b.mono _ _ (show j.val<l.val by omega)
  rcases le_total (f (p j)) (f w) with q|q
  · exact shiftFork good rr b tight l (by omega) _ _ (b.path j l step) e
      (b.sep _) hi hl q tight.1 (fun k _ _ => b.sep k)
  apply shiftFork good rr b tight l (by omega) w (p j) e (b.path j l step)
    (b.sep j).symm hw (by omega) q (by have := b.cap j;omega)
  intro k hk _ eq;exact (b.mono j k (by omega)).ne (congrArg f eq.symm)


omit [DecidableRel A] in
include good rr b tight in
theorem noPeak (j : Fin c) (lt : j.val<r.val) (top : 2*r.val-3<f (p j))
    (wh : 2*r.val-3<f w) (ed : A (p j) w) : False := by
  obtain ⟨y,ey,fy⟩ := (good (p j) (by omega)).1
  have := b.cap j
  exact shiftFork good rr b tight j lt y w ey ed (by intro e;rw [e] at fy;omega)
    (by omega) (by omega) (by omega) tight.1 (fun k _ _ => b.sep k)
#print axioms choose
#print axioms shiftFork
#print axioms cannotPair
#print axioms noPeak

end BurrP1.Twin.Spine.Offset
namespace BurrP1.Twin.Spine.Offset
open Finset SimpleGraph Wide Notch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
variable (cl : Clean A f r p w)

variable (tight : Tight A f r p w)

set_option maxHeartbeats 3000000 in
include good rr b tight in
theorem earlyCount (q : ℕ → V) (index : ℕ → Fin c) (val : ∀ i, i<r.val → (index i).val=i)
    (eq : ∀ i, q i=p (index i)) (t : ℕ) (lt : t<f w) (high : r.val-1≤t) :
    let E := (range r.val).filter (fun i => t<f (q i) ∧ A (q i) w)
    E.card≤1 ∧ (2*r.val-3≤t → E.card=0) := by
  intro E
  have hw := tight.1
  have pair (i j : ℕ) (hi : i∈E) (hj : j∈E) (h : i<j) : False := by
    obtain ⟨ii,gi,_⟩ := mem_filter.mp hi
    obtain ⟨jj,_,ed⟩ := mem_filter.mp hj
    rw [eq] at gi ed
    have vi := val i (mem_range.mp ii)
    have vj := val j (mem_range.mp jj)
    have := mem_range.mp jj
    let k : Fin c := ⟨j-1,by omega⟩
    have step : k.val+1=(index j).val := by dsimp [k];omega
    have lower : f (p (index i))≤f (p k) := by
      rcases lt_or_eq_of_le (show (index i).val ≤ k.val by omega) with a|a
      · exact (b.mono _ _ a).le
      rw [Fin.ext a]
    exact cannotPair good rr b tight (index j) k (by omega) step (by omega) (by omega) ed
  constructor
  · apply Finset.card_le_one.mpr
    intro i hi j hj
    exact le_antisymm (le_of_not_gt (pair j i hj hi)) (le_of_not_gt (pair i j hi hj))
  intro big
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro j a
  obtain ⟨jj,g,ed⟩ := mem_filter.mp a
  rw [eq] at g ed
  have := val j (mem_range.mp jj)
  have := mem_range.mp jj
  exact noPeak good rr b tight (index j) (by omega) (by omega) (by omega) ed

set_option maxHeartbeats 3000000 in
include good safe rr b tight in
theorem charge (u : ℕ) (hr : r.val=2*u+6) (size : L+(d+u)=m+2) (long : r.val+4≤L)
    (q : ℕ → V) (index : ℕ → Fin c) (val : ∀ i, i<r.val → (index i).val=i)
    (eq : ∀ i, q i=p (index i))
    (bad : (inc A univ w \ (range (L+1)).image q).card+1<d) :
    r.val-2≤((range r.val).filter (fun x => A (q x) w)).card ∧ L+d≤(inc A univ w).card+3 := by
  let B := (range (L+1)).image q
  have lack : (inc A univ w \ B).card+(u+1)<d+u := by unfold B;omega
  obtain ⟨t,_,lt,cnt⟩ := safe w b.wp
  have bill : 2*L+2*(u+1)≤2*(inc A (pool f t) w ∩ B).card+t+1 := by
    have sub : inc A (pool f t) w \ B ⊆ inc A univ w \ B :=
      sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl
    have := card_le_card sub
    have := card_sdiff_add_card_inter (inc A (pool f t) w) B
    omega
  let E := (range r.val).filter (fun i => t<f (q i) ∧ A (q i) w)
  let S := inc A (pool f t) w ∩ B
  change 2*L+2*(u+1)≤2*S.card+t+1 at bill
  have sub : S ⊆ (E ∪ Ico r.val (L+1)).image q := by
    intro v hv
    obtain ⟨i,a,rfl⟩ := mem_image.mp (mem_inter.mp hv).2
    have hi := mem_range.mp a
    apply mem_image_of_mem
    by_cases low : i<r.val
    · obtain ⟨v,e⟩ := mem_filter.mp (mem_inter.mp hv).1
      have pos : 0<f (q i) := by rw [eq];exact b.pos _
      exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr low,(mem_filter.mp v).2.resolve_left pos.ne',e⟩)
    exact mem_union_right _ (mem_Ico.mpr ⟨by omega,hi⟩)
  have num := ((card_le_card sub).trans card_image_le).trans (card_union_le _ _)
  rw [Nat.card_Ico] at num
  have bound : t≤r.val-2 := by
    by_contra! high
    obtain ⟨one,none⟩ := earlyCount good rr b tight q index val eq t lt (by omega)
    change E.card≤1 at one
    have := tight.1
    have z : E.card=0 := none (by omega)
    omega
  have fst : E ⊆ (range r.val).filter (fun i => A (q i) w) := by
    intro i a
    obtain ⟨u,_,e⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨u,e⟩
  constructor
  · have := card_le_card fst;omega
  have sub' : inc A (pool f t) w ⊆ inc A univ w := filter_subset_filter _ (subset_univ _)
  have := card_le_card sub'
  omega
#print axioms earlyCount
#print axioms charge

end BurrP1.Twin.Spine.Offset
namespace BurrP1.Twin.Spine.Offset
open Finset SimpleGraph Wide Notch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
set_option maxHeartbeats 2400000 in
theorem window (P : ℕ → Prop) [DecidablePred P] (d R : ℕ) (hr : 5≤R)
    (start : P R) (first : R-2≤((range R).filter P).card) :
    ∃ b, R≤b ∧ b≤2*d+R+3 ∧ P b ∧
      (d+(R-1) ≤ ((range b).filter P).card ∨ ((Ico b (b+5)).filter P).card ≤ 2) := by
  let S := (range (2*d+R+4)).filter fun b => R≤b ∧ P b ∧ b+(R-4) ≤ 2*((range b).filter P).card
  have h0 : R ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),le_rfl,start,by omega⟩
  obtain ⟨b,hb,top⟩ := S.exists_max_image id ⟨R,h0⟩
  obtain ⟨k,ge,p,t⟩ := mem_filter.mp hb
  have := mem_range.mp k
  by_cases big : d+(R-1) ≤ ((range b).filter P).card
  · exact ⟨b,ge,by omega,p,.inl big⟩
  by_cases dense : ((Ico b (b+5)).filter P).card ≤ 2
  · exact ⟨b,ge,by omega,p,.inr dense⟩
  push Not at dense
  let T := (Ico b (b+5)).filter P
  have start : b ∈ T := mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩,p⟩
  obtain ⟨j,hj,mx⟩ := T.exists_max_image id ⟨b,start⟩
  have gj : b ≤ j := mx _ start
  have lt := (mem_Ico.mp (mem_filter.mp hj).1).2
  change 2 < T.card at dense
  have gt : b < j := by
    by_contra! le
    have sub : T ⊆ {b} := by
      intro x h
      have lo := (mem_Ico.mp (mem_filter.mp h).1).1
      have hi : x ≤ j := mx _ h
      exact mem_singleton.mpr (by omega)
    have h := card_le_card sub
    rw [card_singleton] at h
    omega
  have sub : (range b).filter P ∪ T.erase j ⊆ (range j).filter P := by
    apply union_subset
    · exact filter_subset_filter _ (range_mono gj)
    intro x h
    obtain ⟨ne,v⟩ := mem_erase.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_ne (mx x v) ne),(mem_filter.mp v).2⟩
  have dis : Disjoint ((range b).filter P) (T.erase j) := by
    apply Finset.disjoint_left.mpr
    intro x h g
    exact (not_lt.mpr (mem_Ico.mp (mem_filter.mp (mem_erase.mp g).2).1).1)
      (mem_range.mp (mem_filter.mp h).1)
  have cnt := card_le_card sub
  rw [card_union_of_disjoint dis] at cnt
  have := card_erase_add_one hj
  by_cases edge : j=2*d+R+4
  · have ex : ∃ i∈T, i≠b ∧ i≠j := by
      by_contra! no
      have sub' : T⊆{b,j} := by
        intro i hi
        by_cases h : i=b
        · exact mem_insert.mpr (.inl h)
        exact mem_insert.mpr (.inr (mem_singleton.mpr (no i hi h)))
      have := (card_le_card sub').trans (card_insert_le _ _)
      rw [card_singleton] at this;omega
    obtain ⟨i,a,ne,diff⟩ := ex
    have : i ≤ j := mx _ a
    have := (mem_Ico.mp (mem_filter.mp a).1).1
    have inc : insert b ((range b).filter P) ⊆ (range i).filter P := by
      apply insert_subset
      · exact mem_filter.mpr ⟨mem_range.mpr (by omega),p⟩
      exact filter_subset_filter _ (range_mono (by omega))
    have nu := card_le_card inc
    rw [card_insert_of_notMem (by simp)] at nu
    exact ⟨i,by omega,by omega,(mem_filter.mp a).2,.inl (by omega)⟩
  have jm : j ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,(mem_filter.mp hj).2,by omega⟩
  exact (gt.not_ge (top _ jm)).elim
#print axioms window

set_option maxHeartbeats 1800000 in
theorem locate {A : V → V → Prop} [DecidableRel A] (w : V) (q : ℕ → V)
    (R : ℕ) (hr : 5≤R) (long : R+4≤c) (inj : ∀ i j, i<c+2*d+4 → j<c+2*d+4 → q i=q j → i=j)
    (start : A (q R) w) (first : R-2≤((range R).filter (fun x => A (q x) w)).card)
    (total : c+d≤(inc A univ w).card+3) :
    ∃ b, R≤b ∧ b≤2*d+R+3 ∧ A (q b) w ∧
      d≤(inc A univ w \ (Ico (b-R) (b-R+c+1)).image q).card+1 := by
  let P := fun i => A (q i) w
  obtain ⟨b,lo,hi,e,h⟩ := window P d R hr start first
  refine ⟨b,lo,hi,e,?_⟩
  let W := Ico (b-R) (b-R+c+1)
  let U := inc A univ w
  let M := W.image q
  change d≤(U \ M).card+1
  rcases h with h|h
  · let S := (range b).filter P
    have ix : Set.InjOn q S := by
      intro i a j k eq
      have := mem_range.mp (mem_filter.mp a).1
      have := mem_range.mp (mem_filter.mp k).1
      exact inj i j (by omega) (by omega) eq
    have sub : S.image q ⊆ (U \ M) ∪ (Ico (b-R) b).image q := by
      intro v a
      obtain ⟨i,k,rfl⟩ := mem_image.mp a
      have := mem_range.mp (mem_filter.mp k).1
      by_cases low : i<b-R
      · apply mem_union_left
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp k).2⟩,?_⟩
        intro hit
        obtain ⟨j,t,eq⟩ := mem_image.mp hit
        obtain ⟨l,g⟩ := mem_Ico.mp t
        have := inj _ _ (by omega) (by omega) eq
        omega
      exact mem_union_right _ (mem_image_of_mem _ (mem_Ico.mpr ⟨by omega,by omega⟩))
    change d+(R-1)≤S.card at h
    have h' := (card_le_card sub).trans (card_union_le _ _)
    rw [card_image_of_injOn ix] at h'
    have h'' := card_image_le (f:=q) (s:=Ico (b-R) b)
    rw [Nat.card_Ico] at h'';omega
  let T := Ico b (b+5)
  have sub : U ∩ M ⊆ ((W \ T) ∪ T.filter P).image q := by
    intro x a
    obtain ⟨v,l⟩ := mem_inter.mp a
    obtain ⟨i,k,rfl⟩ := mem_image.mp l
    apply mem_image_of_mem
    by_cases u : i∈T
    · exact mem_union_right _ (mem_filter.mpr ⟨u,(mem_filter.mp v).2⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨k,u⟩)
  have tw : T ⊆ W := by
    intro i a
    obtain ⟨l,r⟩ := mem_Ico.mp a
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have := ((card_le_card sub).trans card_image_le).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card tw
  have := card_sdiff_add_card_inter U M
  have : W.card=c+1 := by unfold W;rw [Nat.card_Ico];omega
  have : T.card=5 := by unfold T;rw [Nat.card_Ico];omega
  change (T.filter P).card≤2 at h
  change c+d≤U.card+3 at total
  omega
#print axioms locate
end BurrP1.Twin.Spine.Offset
namespace BurrP1.Twin.Spine.Offset
open Finset SimpleGraph Wide Notch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)

set_option maxHeartbeats 2000000 in
theorem shiftPath (ori : ∀ x y, A x y → ¬ A y x) (r : Fin c) (hr : 5≤r.val) (long : r.val+4≤c) (u : Fin d → Wide.Base c)
    (y : Fin d) (i : Fin c) (last : i.val+1=c) (target : u y=Sum.inl i)
    (only : ∀ z, z ≠ y → u z=Sum.inr ()) (q : ℕ → V)
    (inj : ∀ i j, i<c+2*d+4 → j<c+2*d+4 → q i=q j → i=j)
    (away : ∀ i, q i≠w) (step : ∀ j, j+1<c+2*d+4 → A (q (j+1)) (q j))
    (start : A (q r.val) w)
    (fees : (inc A univ w \ (range (c+1)).image q).card+1<d →
      r.val-2≤((range r.val).filter (fun x => A (q x) w)).card ∧ c+d≤(inc A univ w).card+3) :
    Trio.FitsHere A r u := by
  have ex : ∃ a, r.val≤a ∧ a≤2*d+r.val+3 ∧ A (q a) w ∧
      d≤(inc A univ w \ (Ico (a-r.val) (a-r.val+c+1)).image q).card+1 := by
    by_cases bad : (inc A univ w \ (range (c+1)).image q).card+1<d
    · exact locate w q r.val hr long inj start (fees bad).1 (fees bad).2
    refine ⟨r.val,le_rfl,by omega,start,?_⟩
    have a : Ico (r.val-r.val) (r.val-r.val+c+1) = range (c+1) := by
      ext i;simp
    rw [a];omega
  obtain ⟨a,lo,hi,br,num⟩ := ex
  let g (j : Fin c) := q (a-r.val+j.val)
  let t := q (a-r.val+c)
  let M := (Ico (a-r.val) (a-r.val+c+1)).image q
  have gi : Function.Injective g := by
    intro j k eq
    have := inj (a-r.val+j.val) (a-r.val+k.val) (by omega) (by omega) eq
    apply Fin.ext;omega
  have sep (j) : g j ≠ w := away _
  have path (j k : Fin c) (jk : j.val+1=k.val) : A (g k) (g j) := by
    unfold g;rw [← jk,← Nat.add_assoc]
    exact step _ (by omega)
  have branch : A (g r) w := by unfold g;rw [show a-r.val+r.val=a by omega];exact br
  apply reserveOne u y i target only gi sep path branch t
  · apply mem_sdiff.mpr
    constructor
    · refine mem_filter.mpr ⟨mem_univ _,?_⟩
      unfold t g;rw [show a-r.val+c=a-r.val+i.val+1 by omega];exact step _ (by omega)
    intro a'
    rcases mem_insert.mp a' with eq|eq
    · exact away _ eq
    obtain ⟨j,_,eq⟩ := mem_image.mp eq
    have := inj (a-r.val+j.val) (a-r.val+c) (by omega) (by omega) eq
    omega
  have sub : inc A univ w \ M ⊆ (inc A univ w \ insert w (univ.image g)).erase t := by
    intro v hv
    obtain ⟨e,ne⟩ := mem_sdiff.mp hv
    refine mem_erase.mpr ⟨fun eq => ne ?_,mem_sdiff.mpr ⟨e,?_⟩⟩
    · rw [eq];exact mem_image_of_mem q (mem_Ico.mpr ⟨by omega,by omega⟩)
    intro hit
    rcases mem_insert.mp hit with eq|eq
    · subst v
      exact False.elim (by
        have := (mem_filter.mp e).2
        exact ori _ _ this this)
    obtain ⟨j,_,rfl⟩ := mem_image.mp eq
    exact ne (mem_image_of_mem q (mem_Ico.mpr ⟨by omega,by omega⟩))
  exact num.trans (Nat.add_le_add_right (card_le_card sub) _)

#print axioms shiftPath
end BurrP1.Twin.Spine.Offset
namespace BurrP1.Twin.Spine.Offset
open Finset SimpleGraph Wide Notch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
set_option maxHeartbeats 2600000 in
theorem tipOnly (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) {sl : ℕ} (hr : r.val=2*sl+6) (long : r.val+4≤c) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d+sl) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (y : Fin d) (i : Fin c) (last : i.val+1=c) (target : u y=Sum.inl i)
    (only : ∀ z, z ≠ y → u z=Sum.inr ()) : Trio.FitsHere A r u := by
  let m := c+d+sl-2
  let n := c+2*d+4
  let R : Fin n := ⟨r.val,by unfold n;omega⟩
  have hR : R.val=r.val := rfl
  have size : n=c+2*d+4 := rfl
  have bd : c+(d+sl)=m+2 := by unfold m;omega
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*(m+1)+2=2*(c+d+sl) by omega]
  obtain ⟨s,f,ok,h⟩ := Wide.longFork A ori (c:=n+R.val-2) (by omega) (by omega) ch
  obtain ⟨g,w,b,ht⟩ := choose ok.path (r:=R) (by omega) h
  let index (a : ℕ) := if h : a<n then (⟨a,h⟩ : Fin n) else R
  let q := g ∘ index
  have val (a : ℕ) (ha : a<c+2*d+4) : (index a).val=a := by
    unfold index;rw [dif_pos (by omega)]
  have inj (a e) (ha : a<c+2*d+4) (he : e<c+2*d+4) (same : q a=q e) : a=e := by
    have gi : Function.Injective g := Function.Injective.of_comp b.base.inj
    exact (val a ha).symm.trans ((congrArg Fin.val (gi same)).trans (val e he))
  have step (a) (ha : a+1<c+2*d+4) : A (q (a+1)) (q a) :=
    b.path (index a) (index (a+1)) (by rw [val a (by omega),val _ ha])
  have start : A (q r.val) w := by
    have eq : index r.val=R := Fin.ext ((val _ (by omega)).trans hR.symm)
    unfold q;rw [Function.comp_apply,eq];exact b.br
  apply shiftPath ori r (by omega) long u y i last target only q inj
    (fun a => b.sep (index a)) step start
  exact charge ok.path ok.safe (by omega) b ht sl hr bd long q index
    (fun a h => val a (by omega)) (fun _ => rfl)
#print axioms tipOnly
end BurrP1.Twin.Spine.Offset
namespace BurrP1.Twin.Spine.Offset
open Finset SimpleGraph Wide Notch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
theorem loaded (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) {g : ℕ} (hr : r.val=2*g+6) (long : r.val+4≤c) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d+g) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hit : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) : Trio.FitsHere A r u := by
  by_cases ok : Test r u g
  · exact pack A ori r (by omega) (by omega) u g chi ok
  obtain ⟨y,i,t,last⟩ := hit
  unfold Test at ok
  push Not at ok
  obtain ⟨n,small,num⟩ := ok
  let J := univ.filter (fun j => critical r n (u j))
  change d+g≤J.card+n at num
  have out : y∉J := by
    intro h
    have l := (mem_filter.mp h).2.1
    rw [t,zero r i (by omega) last] at l;omega
  have sz := card_le_univ (insert y J)
  rw [Fintype.card_fin,card_insert_of_notMem out] at sz
  apply tipOnly A ori r hr long u chi y i last t
  intro z ne
  have a : z∈J := by
    by_contra no
    have h := card_le_univ (insert z (insert y J))
    rw [Fintype.card_fin,card_insert_of_notMem (show z∉insert y J by simp [ne,no]),
      card_insert_of_notMem out] at h
    omega
  exact (mem_filter.mp a).2.2 (by omega)

theorem allLoads (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (rr : 4≤r.val) (u : Fin d → Wide.Base c) (g : ℕ)
    (chi : ((2*(c+d+g) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (bound : r.val≤2*g+6) : Trio.FitsHere A r u := by
  by_cases easy : r.val≤2*g+5
  · exact Notch.allLoads A ori r rr u g chi easy
  have hr : r.val=2*g+6 := by omega
  by_cases old : Ascent.eligible r u
  · have orig : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
      apply le_trans _ chi;exact_mod_cast (show 2*(c+d)≤2*(c+d+g) by omega)
    exact Ascent.exactFit A ori r (by omega) u orig old
  have long : r.val+4≤c := by by_contra! a;exact old (.inr (.inl (by omega)))
  by_cases hit : ∃ z i, u z=Sum.inl i ∧ i.val+1=c
  · exact loaded A ori r hr long u chi hit
  have empty : ∀ z j, u z=Sum.inl j → j.val+1≠c := fun z j e eq => hit ⟨z,j,e,eq⟩
  have more : r.val+5≤c := by
    by_contra! a
    exact old (.inr (.inr (.inl ⟨by omega,.inr empty⟩)))
  apply crop A r u g chi (by omega) _ empty
  intro m e R h v ch hv _
  obtain ⟨i,b,l⟩ := hv
  exact loaded A ori R (by omega) (by omega) v ch ⟨0,i,b,l⟩

theorem six (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (hr : r.val=6) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) : Trio.FitsHere A r u :=
  allLoads A ori r (by omega) u 0 chi (by omega)
#print axioms loaded
#print axioms allLoads
#print axioms six
end BurrP1.Twin.Spine.Offset
namespace BurrP1.Twin.Spine.Offset
open Finset SimpleGraph Wide Notch
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {k : ℕ}
variable {c d : ℕ}

def eligible (r : Fin c) (u : Fin d → Wide.Base c) : Prop :=
  Notch.eligible r u ∨ r.val≤6 ∨ Test r u 0 ∨
  ((∀ z j, u z=Sum.inl j → j.val+1≠c) ∧ Test r u 1)

theorem exactFit (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (big : 3≤r.val) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (covered : eligible r u) : Trio.FitsHere A r u := by
  by_cases old : Notch.eligible r u
  · exact Notch.exactFit A ori r big u chi old
  have prev : ¬Ascent.eligible r u := fun a => old (.inl a)
  have hi : 4≤r.val ∧ r.val+3<c :=
    ⟨by by_contra! x;exact prev (.inl (by omega)),by by_contra! x;exact prev (.inr (.inl x))⟩
  by_cases e : r.val≤6
  · exact allLoads A ori r hi.1 u 0 chi e
  rcases covered with k|k|k|⟨emp,k⟩
  · contradiction
  · contradiction
  · exact pack A ori r (by omega) (by omega) u 0 chi k
  exact packedFree A ori r (by omega) (by omega) u 0 chi emp k
#print axioms exactFit
def Shape (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ u : Fin d → Wide.Base c, ∃ r : Fin c,
    3≤r.val ∧ eligible r u ∧
      ∀ x y, T.Adj x y → Wide.Edge r u (e x) (e y)

set_option maxHeartbeats 1800000 in
theorem embed (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,r,rr,covered,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Wide.Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  have ch : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(c+d)=2*k-2 by omega];exact chi
  obtain ⟨p,w,l,pi,sep,path,branch,li,gl⟩ := exactFit E.Adj ori r rr u ch covered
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

def ShapeAt (g : ℕ) (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ u : Fin d → Wide.Base c, ∃ r : Fin c,
    4≤r.val ∧ r.val≤2*g+6 ∧
      ∀ x y, T.Adj x y → Wide.Edge r u (e x) (e y)

set_option maxHeartbeats 1800000 in
theorem extra {g : ℕ} (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2+2*g : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : ShapeAt g T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,r,rr,covered,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Wide.Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  have ch : ((2*(c+d+g) : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(c+d+g)=2*k-2+2*g by omega];exact chi
  obtain ⟨p,w,l,pi,sep,path,branch,li,gl⟩ := allLoads E.Adj ori r rr u g ch covered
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

theorem extraDual {g : ℕ} (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2+2*g : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : ShapeAt g (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := extra (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

#print axioms extra
#print axioms extraDual

theorem reduce (rest : ∀ (k : ℕ), 2 ≤ k → ∀ (W : Type) [Fintype W] (D : Digraph W),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ¬ Thirteen.Hub T →
      ¬ Fits T → ¬ Fits (rev T) → ¬ AllLoads T → ¬ AllLoads (rev T) →
      ¬ Fork.Shape T → ¬ Fork.Shape (rev T) →
      ¬ Third.Shape T → ¬ Third.Shape (rev T) →
      ¬ Wide.Shape 0 T → ¬ Wide.Shape 0 (rev T) →
      ¬ Jump.Shape T → ¬ Jump.Shape (rev T) →
      ¬ JumpSource.Shape T → ¬ JumpSource.Shape (rev T) →
      ¬ Arm.Shape 0 T → ¬ Arm.Shape 0 (rev T) →
      ¬ Arm.Mixed T → ¬ Arm.Mixed (rev T) →
      ¬ Relay.Mixed T → ¬ Relay.Mixed (rev T) →
      ¬ Drift.Covered T → ¬ Drift.Covered (rev T) →
      ¬ Crook.Covered T → ¬ Crook.Covered (rev T) →
      ¬ Bridge.Covered T → ¬ Bridge.Covered (rev T) →
      ¬ Sieve.Shape 0 T → ¬ Sieve.Shape 0 (rev T) →
      ¬ Trio.Shape T → ¬ Trio.Shape (rev T) →
      ¬ Chord.Shape T → ¬ Chord.Shape (rev T) →
      ¬ Ascent.Shape T → ¬ Ascent.Shape (rev T) →
      ¬ Notch.Shape T → ¬ Notch.Shape (rev T) →
      ¬ Shape T → ¬ Shape (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply Notch.reduce
  intro k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj kk ll mm nn oo pp qq rr ss tt uu vv ww xx
  by_cases x : Shape T
  · exact embed D hk chi T x
  by_cases y : Shape (rev T)
  · exact embedDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj kk ll mm nn oo pp qq rr ss tt uu vv ww xx x y


#print axioms reduce
end BurrP1.Twin.Spine.Offset
