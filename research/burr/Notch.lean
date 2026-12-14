import Ascent
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}

omit [Fintype V] in
theorem lower (good : Wide.Good A f) (x y : V) (high : 1<f x) :
    ∃ z, A x z ∧ 0<f z ∧ f z<f x ∧ z≠y := by
  obtain ⟨u,v,e,h,pu,qu,pv,qv,n⟩ := (good x high).2.2 (by omega)
  by_cases k : u=y
  · exact ⟨v,h,pv,by omega,by subst y;exact n.symm⟩
  exact ⟨u,e,pu,by omega,k⟩

omit [Fintype V] in
theorem pair (good : Wide.Good A f) (x : V) (b : ℕ) (hr : 2≤b) (top : f x=2*b-1) :
    ∃ y w, A x y ∧ A x w ∧ b≤f y ∧ f y<f x ∧ 0<f w ∧ f w<f x ∧ y≠w ∧
      (f w ≤ f y+1-b ∨ f y ≤ f w) := by
  obtain ⟨z,e,u⟩ := (good x (by omega)).1
  obtain ⟨w,h,p,q,n⟩ := lower good x z (by omega)
  by_cases k : b≤f w
  · exact ⟨w,z,h,e,k,q,by omega,by omega,n,by omega⟩
  exact ⟨z,w,e,h,by omega,by omega,p,q,n.symm,by omega⟩

theorem valid (good : Wide.Good A f) : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f := by
  intro z a
  refine ⟨mem_univ _,by omega,fun b => ?_⟩
  obtain ⟨u,g,k⟩ := (good z b).1
  exact ⟨u,g,by omega⟩

structure Frame (A : V → V → Prop) (f : V → ℕ) (r : Fin c) (p : Fin c → V) (w : V) : Prop where
  wp : 0 < f w
  wh : f w ≤ r.val+c-2
  cap : ∀ i, f (p i) ≤ r.val-1+i.val
  pos : ∀ i, 0 < f (p i)
  mono : ∀ i j : Fin c, i.val < j.val → f (p i) < f (p j)
  sep : ∀ i, p i ≠ w
  path : ∀ i j, i.val+1=j.val → A (p j) (p i)
  br : A (p r) w

omit [Fintype V] in
theorem Frame.base (b : Frame A f r p w) : Trio.Frame A f r p w :=
  ⟨b.wp,by have := b.wh;omega,fun i => by have := b.cap i;omega,b.pos,b.mono,b.sep,b.path,b.br⟩

set_option maxHeartbeats 2800000 in
theorem makeFrame (good : Wide.Good A f) (r : Fin c) (pos : 3≤r.val)
    (reach : ∃ v, c+r.val-2 ≤ f v) : ∃ p w, Frame A f r p w ∧ f w < 2*r.val-1 := by
  obtain ⟨v,h⟩ := reach
  obtain ⟨q,_,qr,qe⟩ := traceRank _ _ _ _ (valid good) (f v-1) v (by omega)
  let a := 2*r.val-2
  have top : f (q a)=2*r.val-1 := by rw [qr _ (by unfold a;omega)];unfold a;omega
  obtain ⟨y,w,b,d,g,l,fw,tw,ny,avoid⟩ := pair good (q a) r.val (by omega) top
  obtain ⟨u,uy,ur,ue⟩ := traceRank _ _ _ _ (valid good) (f y-1) y (by omega)
  let i : Fin c := ⟨1,by omega⟩
  have ii : i.val=1 := rfl
  let t (j : Fin c) := if j.val < r.val then u (f y-r.val+j.val) else q (r.val-2+j.val)
  have lo (j : Fin c) (e : j.val<r.val) : f (t j)=f y-r.val+j.val+1 := by
    unfold t;rw [if_pos e,ur _ (by omega)]
  have hi (j : Fin c) (e : r.val≤j.val) : f (t j)=r.val-1+j.val := by
    unfold t;rw [if_neg (by omega),qr _ (by omega)];omega
  have tr : t r=q a := by simp [t,a,show r.val-2+r.val=2*r.val-2 by omega]
  obtain ⟨z,ez,pz,kz,nz⟩ := lower good (t i) w (by have := lo i (by omega);omega)
  let p (j : Fin c) := if j.val=0 then z else t j
  have same (j : Fin c) (e : 0<j.val) : p j=t j := if_neg (by omega)
  have pr : p r=q a := (same _ (by omega)).trans tr
  have lb (j : Fin c) (e : 0<j.val) (k : j.val<r.val) :
      f (p j)=f y-r.val+j.val+1 := by rw [same _ e,lo _ k]
  have hb (j : Fin c) (e : r.val≤j.val) : f (p j)=r.val-1+j.val := by
    rw [same _ (by omega),hi _ e]
  have start := lo i (by omega)
  have lim (j : Fin c) (e : j.val=0) : p j=z := if_pos e
  refine ⟨p,w,⟨fw,by omega,?_,?_,?_,?_,?_,by rw [pr];exact d⟩,by omega⟩
  · intro j
    by_cases k : j.val=0
    · rw [lim j k];omega
    rcases lt_or_ge j.val r.val with o|o
    · rw [lb j (by omega) o];omega
    rw [hb j o]
  · intro j
    by_cases k : j.val=0
    · rw [lim j k];omega
    rcases lt_or_ge j.val r.val with o|o
    · rw [lb j (by omega) o];omega
    rw [hb j o];omega
  · intro j k jk
    by_cases a : j.val=0
    · rw [lim j a]
      rcases lt_or_ge k.val r.val with o|o
      · rw [lb k (by omega) o];omega
      rw [hb k o];omega
    rcases lt_or_ge k.val r.val with o|o
    · rw [lb j (by omega) (by omega),lb k (by omega) o];omega
    rw [hb k o]
    rcases lt_or_ge j.val r.val with b|b
    · rw [lb j (by omega) b];omega
    rw [hb j b];omega
  · intro j eq
    by_cases k : j.val=0
    · rw [lim j k] at eq;exact nz eq
    have fe := congrArg f eq
    rcases lt_or_ge j.val r.val with o|o
    · rw [lb j (by omega) o] at fe
      have jj : f y-r.val+j.val=f y-1 := by omega
      rw [same _ (by omega)] at eq;unfold t at eq
      rw [if_pos o,jj,uy] at eq;exact ny eq
    rw [hb j o] at fe;omega
  intro j k e
  by_cases z' : j.val=0
  · rw [lim j z',same k (by omega),show k=i by apply Fin.ext;omega]
    exact ez
  by_cases u' : k.val < r.val
  · rw [same k (by omega),same j (by omega)]
    unfold t
    rw [if_pos u',if_pos (by omega),← e,← Nat.add_assoc]
    exact ue _ (by omega)
  by_cases v' : j.val < r.val
  · rw [show k=r by exact Fin.ext (by omega),pr,same j (by omega)]
    unfold t
    rw [if_pos v',show f y-r.val+j.val=f y-1 by omega,uy]
    exact b
  rw [same k (by omega),same j (by omega)]
  unfold t
  rw [if_neg u',if_neg v',← e,← Nat.add_assoc]
  exact qe _ (by omega)
#print axioms lower
#print axioms pair
#print axioms valid
#print axioms Frame.base
#print axioms makeFrame
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}

def Best (A : V → V → Prop) (f : V → ℕ) (r : Fin c) (p : Fin c → V) : Prop :=
  ∀ q v, Frame A f r q v → f (p r) ≤ f (q r)

set_option maxHeartbeats 3000000 in
theorem select (good : Wide.Good A f) (rr : 4≤r.val) (reach : ∃ v, c+r.val-2 ≤ f v)
    (o i h l : Fin c) (I : i.val=1) (O : o.val=0) (H : h.val=2) (R : l.val+1=r.val) :
    ∃ (p : Fin c → V) (w : V), Frame A f r p w ∧ Best A f r p ∧
      (∀ q, Frame A f r q w → q r=p r → f (p i)≤f (q i)) ∧
      (1 < f (p o) → (¬ A (p h) (p o) ∧ ¬ A (p l) w) ∧
        ∀ x y : Fin c, x.val+2=y.val → y.val≤r.val → ¬ A (p y) (p x)) := by
  let S := univ.filter fun x : (Fin c → V) × V => Frame A f r x.1 x.2
  have ex : S.Nonempty := by
    obtain ⟨p,w,b,_⟩ := makeFrame good r (by omega) reach
    exact ⟨(p,w),mem_filter.mpr ⟨mem_univ _,b⟩⟩
  obtain ⟨⟨p,w⟩,inS,minS⟩ := S.exists_min_image (fun x => (r.val+1)*f (x.1 r)+f (x.1 i)) ex
  have b : Frame A f r p w := (mem_filter.mp inS).2
  have opt (z : Fin c → V) (y : V) (hz : Frame A f r z y) :
      (r.val+1)*f (p r)+f (p i) ≤ (r.val+1)*f (z r)+f (z i) :=
    minS (z,y) (mem_filter.mpr ⟨mem_univ _,hz⟩)
  clear minS inS ex
  refine ⟨p,w,b,?_,?_,?_⟩
  · intro z y hz
    have t := opt z y hz
    have := hz.cap i
    have := b.pos i
    by_contra! lt
    have ll := Nat.mul_le_mul_left (r.val+1) (show f (z r)+1≤f (p r) by omega)
    rw [Nat.mul_succ] at ll;omega
  · intro q hq eq
    have := opt q w hq
    rw [eq] at this
    omega
  intro high
  obtain ⟨y,ey,py,hy,ny⟩ := lower good _ w high
  have less (j) : f y < f (p j) := by
    by_cases eq : j=o
    · rwa [eq]
    exact hy.trans (b.mono o j (by have : j.val ≠ o.val := fun u => eq (Fin.ext u);omega))
  have impossible (n : ℕ) (np : 0 < n)
      (skip : ∀ j k : Fin c, j.val+1=n → k.val=n+1 → A (p k) (p j))
      (tip : ∀ j : Fin c, j.val+1=r.val → r.val≤n → A (p j) w) : False := by
    let u (j : Fin c) : Fin c := ⟨if j.val≤n then j.val-1 else j.val, by split <;> omega⟩
    let z (j : Fin c) := if j.val=0 then y else p (u j)
    have prev (j : Fin c) (a : 0 < j.val) (b' : j.val≤n) : (u j).val+1=j.val := by
      simp only [u,if_pos b'];omega
    have same (j : Fin c) (a : n<j.val) : u j=j := by
      apply Fin.ext;simp [u,show ¬j.val≤n by omega]
    have lt (j k : Fin c) (hj : 0<j.val) (jk : j.val<k.val) : (u j).val<(u k).val := by
      dsimp [u];split_ifs <;> omega
    have fr : Frame A f r z w := by
      refine ⟨b.wp,b.wh,?_,?_,?_,?_,?_,?_⟩
      · intro j
        unfold z;split
        · have := b.cap o;omega
        apply (b.cap _).trans;dsimp [u];split <;> omega
      · intro j;unfold z;split
        · exact py
        exact b.pos _
      · intro j k jk
        unfold z;rw [if_neg (show k.val ≠ 0 by omega)]
        split
        · exact less _
        exact b.mono _ _ (lt j k (by omega) jk)
      · intro j;unfold z;split
        · exact ny
        exact b.sep _
      · intro j k jk
        unfold z;rw [if_neg (show k.val ≠ 0 by omega)]
        split
        · rw [show u k=o by apply Fin.ext;have := prev k (by omega) (by omega);omega]
          exact ey
        by_cases a : k.val≤n
        · exact b.path _ _ (by have := prev k (by omega) a;have := prev j (by omega) (by omega);omega)
        rw [same k (by omega)]
        by_cases g : j.val≤n
        · exact skip _ _ (by have := prev j (by omega) g;omega) (by omega)
        rw [same j (by omega)];exact b.path _ _ jk
      unfold z;rw [if_neg (show r.val≠0 by omega)]
      by_cases a : r.val≤n
      · exact tip _ (prev r (by omega) a) a
      rw [same r (by omega)];exact b.br
    have cmp := opt z w fr
    unfold z at cmp
    rw [if_neg (show r.val≠0 by omega),if_neg (show i.val≠0 by omega),show u i=o by apply Fin.ext;have := prev i (by omega) (by omega);omega] at cmp
    have := b.mono o i (by omega)
    by_cases a : r.val≤n
    · have := b.mono (u r) r (by have := prev r (by omega) a;omega)
      have hh := Nat.mul_le_mul_left (r.val+1) this.le
      omega
    rw [same r (by omega)] at cmp;omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro e
    apply impossible 1 (by omega) _ (by intros;omega)
    intro j k jn kn
    rw [show j=o by apply Fin.ext;omega,show k=h by apply Fin.ext;omega]
    exact e
  · intro e
    apply impossible c (by omega) (by intros;omega)
    intro j jr _
    rw [show j=l by apply Fin.ext;omega]
    exact e
  intro x y xy yr e
  apply impossible (x.val+1) (by omega) _ (by intros;omega)
  intro j k hj hk
  rw [show j=x by apply Fin.ext;omega,show k=y by apply Fin.ext;omega]
  exact e
#print axioms select
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
variable (good : Wide.Good A f) (rr : 4≤r.val) (b : Frame A f r p w) (best : Best A f r p)
set_option maxHeartbeats 2100000 in
include good rr b best in
theorem changePivot (j : Fin c) (early : j.val<r.val) (y z : V)
    (ey : A (p j) y) (ez : A (p j) z) (ne : y≠z) (ry : r.val≤f y)
    (lt : f y<f (p j)) (yz : f y≤f z) (cap : f z≤r.val+c-2)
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
    refine ⟨by omega,cap,?_,?_,?_,?_,?_,by rw [eq];exact ez⟩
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
  have bad := best _ _ alt
  rw [eq] at bad;exact (b.mono _ _ early).not_ge bad

include good rr b best in
theorem noSkip (l i : Fin c) (last : l.val+1=r.val) (gap : i.val+1<l.val)
    (hi : r.val≤f (p i)) : ¬ A (p l) (p i) := by
  intro e
  let j : Fin c := ⟨l.val-1,by omega⟩
  have jj : j.val+1=l.val := by dsimp [j];omega
  have h := b.mono i j (by omega)
  apply changePivot good rr b best l (by omega) (p i) (p j) e (b.path j l jj)
    (fun t => h.ne (congrArg f t)) hi (b.mono i l (by omega)) h.le (by have := b.cap j;omega)
  intro k hk _ e
  exact (b.mono j k (by omega)).ne (congrArg f e.symm)

include good rr b best in
theorem noTip (l j : Fin c) (last : l.val+1=r.val) (step : j.val+1=l.val)
    (hi : r.val≤f (p j)) (hw : r.val≤f w) : ¬ A (p l) w := by
  intro e
  have hl := b.mono _ _ (show j.val<l.val by omega)
  rcases le_total (f (p j)) (f w) with q|q
  · exact changePivot good rr b best l (by omega) _ _ (b.path j l step) e
      (b.sep _) hi hl q b.wh (fun k _ _ => b.sep k)
  apply changePivot good rr b best l (by omega) w (p j) e (b.path j l step)
    (b.sep j).symm hw (by omega) q (by have := b.cap j;omega)
  intro k hk _ eq;exact (b.mono j k (by omega)).ne (congrArg f eq.symm)

include good rr b best in
theorem back (len : c=r.val+1+L) (u v : Fin c) (far : u.val+L<v.val) (ed : A (p u) (p v)) :
    f (p u) ≤ r.val := by
  by_contra! big
  obtain ⟨y,e,eq⟩ := (good (p u) (by omega)).1
  have lt := b.mono u v (by omega)
  apply changePivot good rr b best u (by omega) y (p v) e ed
    (by intro h;rw [h] at eq;omega) (by omega) (by omega) (by omega) (by have := b.cap v;omega)
  intro i _ hi e
  exact (b.mono i v (by omega)).ne (congrArg f e)
#print axioms changePivot
#print axioms noSkip
#print axioms noTip
#print axioms back
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
omit [Fintype V] in
theorem missingTwo {B J : Finset V} (base : B.card≤c+1) (sub : J⊆B)
    {x y z : V} (xb : x∈B) (yb : y∈B) (zb : z∈B) (nx : x∉J) (ny : y∉J) (nz : z∉J)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) : J.card+2 ≤ c := by
  have ye := mem_erase.mpr ⟨xy.symm,yb⟩
  have ze := mem_erase.mpr ⟨yz.symm,mem_erase.mpr ⟨xz.symm,zb⟩⟩
  have u : J⊆((B.erase x).erase y).erase z := by
    intro i hi
    exact mem_erase.mpr ⟨by rintro rfl;contradiction,mem_erase.mpr ⟨by rintro rfl;contradiction,
      mem_erase.mpr ⟨by rintro rfl;contradiction,sub hi⟩⟩⟩
  have := card_le_card u
  have := card_erase_add_one xb
  have := card_erase_add_one ye
  have := card_erase_add_one ze
  omega

include safe budget in
theorem need {v : V} {B : Finset V} (pv : 0 < f v) {n : ℕ}
    (bad : (inc A univ v \ B).card+n<d) :
    ∃ t, t<f v ∧ 2*c+2*n ≤ 2*(inc A (pool f t) v ∩ B).card+t+1 := by
  obtain ⟨t,_,lt,cnt⟩ := safe v pv
  have sub : inc A (pool f t) v \ B ⊆ inc A univ v \ B :=
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl
  have := card_le_card sub
  have := card_sdiff_add_card_inter (inc A (pool f t) v) B
  exact ⟨t,lt,by omega⟩

set_option maxHeartbeats 2800000 in
include ori good safe rr budget b best in
theorem start (o i h l : Fin c) (O : o.val=0) (I : i.val=1) (H : h.val=2) (R : l.val+1=r.val)
    (avoid : 1 < f (p o) → ¬ A (p h) (p o)) :
    let B := insert w (univ.image p)
    d ≤ (inc A univ (p o) \ B).card+(r.val-1)/2 ∧
    d ≤ (inc A univ (p i) \ B).card+(r.val-1)/2 := by
  intro B
  have sz : B.card ≤ c+1 := (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (by simp : (univ : Finset (Fin c)).card ≤ c)) _)
  have incl (j) : p j ∈ B := mem_insert_of_mem (mem_image_of_mem p (mem_univ j))
  have oi := b.mono o i (by omega)
  have il := b.mono i l (by omega)
  have co := b.cap o
  have ci := b.cap i
  have oh := b.mono o h (by omega)
  have self (v : V) (t : ℕ) : v ∉ inc A (pool f t) v ∩ B := by
    intro a;have e := (mem_filter.mp (mem_inter.mp a).1).2;exact ori _ _ e e
  constructor
  · by_contra! bad
    obtain ⟨t,lt,bill⟩ := need safe budget (b.pos o) bad
    have cap : (inc A (pool f t) (p o) ∩ B).card ≤ c := by
      have k := card_le_card (show inc A (pool f t) (p o) ∩ B ⊆ B.erase (p o) from
        fun v hv => mem_erase.mpr ⟨by rintro rfl;exact self _ _ hv,(mem_inter.mp hv).2⟩)
      have := card_erase_add_one (incl o);omega
    have high : 1<f (p o) := by omega
    have no : p h∉inc A (pool f t) (p o) ∩ B :=
      fun a => avoid high (mem_filter.mp (mem_inter.mp a).1).2
    have := Trio.two sz inter_subset_right (incl o) (self (p o) t) (incl h) no
      (fun e => oh.ne (congrArg f e))
    omega
  by_contra! bad
  obtain ⟨t,lt,bill⟩ := need safe budget (b.pos i) bad
  have no : p o∉inc A (pool f t) (p i) ∩ B := fun a =>
    ori _ _ (b.path o i (by omega)) (mem_filter.mp (mem_inter.mp a).1).2
  have := Trio.two sz inter_subset_right (incl i) (self (p i) t) (incl o) no
    (fun e => oi.ne (congrArg f e.symm))
  have h : r.val≤f (p i) := by omega
  have no' : p l∉inc A (pool f t) (p i) ∩ B := fun a =>
    noSkip good rr b best l i R (by omega) h (mem_filter.mp (mem_inter.mp a).1).2
  have := missingTwo sz inter_subset_right (incl o) (incl i) (incl l) no (self _ _) no'
    (fun e => oi.ne (congrArg f e)) (fun e => (oi.trans il).ne (congrArg f e))
    (fun e => il.ne (congrArg f e))
  omega

#print axioms missingTwo
#print axioms need
#print axioms start
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
set_option maxHeartbeats 3200000 in
include ori good safe rr budget b best in
theorem tip (o i j l : Fin c) (O : o.val=0) (I : i.val=1)
    (J : j.val+1=l.val) (R : l.val+1=r.val)
    (avoid : 1 < f (p o) → ¬ A (p l) w) :
    d ≤ (inc A univ w \ insert w (univ.image p)).card+(r.val-1)/2 := by
  let B := insert w (univ.image p)
  let D := univ.image p
  have incl (j) : p j ∈ D := mem_image_of_mem p (mem_univ j)
  have sz : D.card ≤ c := card_image_le.trans (by simp)
  have co := b.cap o
  have ci := b.cap i
  have il := b.mono i l (by omega)
  have ij := b.mono i j (by omega)
  have ol := b.mono o l (by omega)
  by_contra! bad
  obtain ⟨t,lt,bill⟩ := need safe budget b.wp bad
  let S := inc A (pool f t) w ∩ B
  change 2*c+2*((r.val-1)/2) ≤ 2*S.card+t+1 at bill
  have sub : S ⊆ D := by
    intro u hu
    obtain ⟨v,hv⟩ := mem_inter.mp hu
    exact (mem_insert.mp hv).resolve_left (by
      rintro rfl;have e := (mem_filter.mp v).2;exact ori _ _ e e)
  have qualifies (k) (e : p k ∈ S) : t < f (p k) ∧ A (p k) w := by
    obtain ⟨h,g⟩ := mem_filter.mp (mem_inter.mp e).1
    exact ⟨(mem_filter.mp h).2.resolve_left (b.pos k).ne',g⟩
  have inj : Set.InjOn f S := by
    intro v hv u hu eq
    obtain ⟨j,_,rfl⟩ := mem_image.mp (sub hv)
    obtain ⟨k,_,rfl⟩ := mem_image.mp (sub hu)
    exact congrArg p (b.base.inj eq)
  have bound : S.image f ⊆ Ioc t (r.val+c-2) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨k,_,rfl⟩ := mem_image.mp (sub hu)
    exact mem_Ioc.mpr ⟨(qualifies k hu).1,by have := b.cap k;omega⟩
  have cnt := card_le_card bound
  rw [card_image_of_injOn inj,Nat.card_Ioc] at cnt
  have := b.wh
  have ss := card_le_card sub
  have pt : 0<t := by omega
  have miss : S.card+1≤c := by
    by_contra! big
    have all : ∀ k, p k∈S := by
      intro k;by_contra no
      have u := card_le_card (show S⊆D.erase (p k) from
        fun v hv => mem_erase.mpr ⟨by rintro rfl;contradiction,sub hv⟩)
      have := card_erase_add_one (incl k);omega
    exact avoid (by have := qualifies o (all o);omega) (qualifies l (all l)).2
  have hi : t=r.val-1 := by omega
  have no : p o∉S := fun e => by have := qualifies o e;omega
  have sz' : D.card ≤ (c-1)+1 := by omega
  have yes (k : Fin c) (ok : o.val<k.val) : p k∈S := by
    by_contra a
    have := Trio.two sz' sub (incl o) no (incl k) a (fun e => (b.mono o k ok).ne (congrArg f e))
    omega
  have v := qualifies i (yes i (by omega))
  exact noTip good rr b best l j R J (by omega) (by omega) (qualifies l (yes l (by omega))).2
#print axioms tip
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
def price (r i : Fin c) :=
  if i.val<2 then (r.val-1)/2 else
  min (if i=r then (r.val-3)/2 else (r.val-1)/2)
    (if i=r then (c-(i.val+2))/2 else (c-i.val)/2)

def loss (r : Fin c) : Wide.Base c → ℕ :=
  Sum.elim (price r) (fun _ => (r.val-1)/2)

theorem upper (r : Fin c) (x : Wide.Base c) (rr : 4≤r.val) : loss r x ≤ (r.val-1)/2 := by
  rcases x with i|j
  · simp only [loss,Sum.elim_inl,price];split_ifs <;> omega
  exact le_rfl
theorem zero (r i : Fin c) (rr : 4≤r.val) (last : i.val+1=c) :
    loss r (Sum.inl i)=0 := by
  simp only [loss,Sum.elim_inl,price];split_ifs <;> omega
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)

set_option maxHeartbeats 2400000 in
include ori good safe rr budget b best in
theorem body (j : Fin c) (big : 2≤j.val) (arm : r.val+1<c) :
    d ≤ (inc A univ (p j) \ insert w (univ.image p)).card+price r j := by
  let y : Fin c := ⟨j.val-1,by omega⟩
  let z : Fin c := ⟨j.val-2,by omega⟩
  have Y : y.val+1=j.val := by dsimp [y];omega
  have Z : z.val+1=y.val := by dsimp [z,y];omega
  have incl (i) : p i ∈ univ.image p := mem_image_of_mem p (mem_univ i)
  have fit (i) : 0 < f (p i) ∧ f (p i) ≤ c+(r.val-1)-1 :=
    ⟨b.pos i,by have := b.cap i;omega⟩
  obtain ⟨one,two⟩ := Jump.inside A ori f safe p b.base.inj fit (p j) (p y) (p z) w
    (incl j) (incl y) (incl z) (b.path _ _ Y)
    (b.mono z y (by omega)) (b.mono y j (by omega)) (a:=0) (d:=d) (by omega)
  let L := c-1-r.val
  have len : c=r.val+1+L := by dsimp [L];omega
  have more : 0<L := by omega
  have rev (i k : Fin c) (far : i.val+L<k.val) (ed : A (p i) (p k)) : f (p i) ≤ r.val :=
    back good rr b best len _ _ far ed
  have cost := Arm.outside A ori r j len (by omega) more budget p w b.br
    (Trio.interior A ori r j (by omega) more f safe p b.base.cap b.pos b.mono b.path b.base.inj rev)
  unfold price;rw [if_neg (by omega)]
  by_cases h : j=r
  · have := two (by rw [h];exact b.br)
    rw [if_pos h,if_pos h];rw [if_pos h] at cost;omega
  rw [if_neg h,if_neg h];rw [if_neg h] at cost;omega

set_option maxHeartbeats 2300000 in
include ori good safe rr budget in
theorem slots (arm : r.val+1<c) (reach : ∃ v, c+r.val-2≤f v) :
    ∃ p w, Frame A f r p w ∧ Best A f r p ∧
      (∀ i : Fin c, i.val=1 → ∀ q, Frame A f r q w → q r=p r → f (p i)≤f (q i)) ∧
      (∀ o : Fin c, o.val=0 → 1 < f (p o) → (∀ l : Fin c, l.val+1=r.val → ¬ A (p l) w) ∧
        ∀ x y : Fin c, x.val+2=y.val → y.val≤r.val → ¬ A (p y) (p x)) ∧
      ∀ x : Wide.Base c, d ≤ (inc A univ (Sum.elim p (fun _ => w) x) \ insert w (univ.image p)).card+
        loss r x := by
  let o : Fin c := ⟨0,by omega⟩
  let i : Fin c := ⟨1,by omega⟩
  let h : Fin c := ⟨2,by omega⟩
  let l : Fin c := ⟨r.val-1,by omega⟩
  let j : Fin c := ⟨r.val-2,by omega⟩
  have R : l.val+1=r.val := by dsimp [l];omega
  have J : j.val+1=l.val := by dsimp [j];omega
  obtain ⟨p,w,b,bst,mn,avoid⟩ := select good rr reach o i h l rfl rfl rfl R
  have av := fun v => (avoid v).1
  obtain ⟨a0,a1⟩ := start ori good safe rr budget b bst o i h l rfl rfl rfl R (fun v => (av v).1)
  have aw := tip ori good safe rr budget b bst o i j l rfl rfl J R (fun v => (av v).2)
  refine ⟨p,w,b,bst,?_,?_,?_⟩
  · intro k hk
    rw [show k=i by apply Fin.ext;omega]
    exact mn
  · intro k hk hi
    rw [show k=o by apply Fin.ext;omega] at hi
    refine ⟨?_,(avoid hi).2⟩
    intro a ha
    rw [show a=l by apply Fin.ext;omega]
    exact (av hi).2
  rintro (k|x)
  · simp only [loss,Sum.elim_inl]
    by_cases sm : k.val<2
    · rw [price,if_pos sm]
      rcases (show k=o ∨ k=i by have : o.val=0 := rfl;have : i.val=1 := rfl;omega) with e|e
      · rwa [e]
      rwa [e]
    exact body ori good safe rr budget b bst k (by omega) arm
  exact aw
#print axioms upper
#print axioms zero
#print axioms body
#print axioms slots
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}

def Schedule (r : Fin c) (g : ℕ) (u : Fin d → Wide.Base c) : Prop :=
  ∀ z, loss r (u z) ≤ g+(univ.filter fun j => loss r (u j)<loss r (u z)).card

omit [Fintype V] in
theorem matchPrice (F : Fin d → Finset V) (r : Fin c) (u : Fin d → Wide.Base c) (g : ℕ)
    (suff : ∀ z, d+g ≤ (F z).card+loss r (u z)) (sch : Schedule r g u) :
    ∃ l : Fin d → V, Function.Injective l ∧ ∀ z, l z ∈ F z := by
  apply (all_card_le_biUnion_card_iff_existsInjective' F).mp
  intro J
  by_cases a : J.Nonempty
  · obtain ⟨z,hz,mn⟩ := J.exists_min_image (fun j => loss r (u j)) a
    have sub : (univ.filter fun j => loss r (u j)<loss r (u z)) ⊆ univ \ J := by
      intro j h
      exact mem_sdiff.mpr ⟨mem_univ _,fun t => (mem_filter.mp h).2.not_ge (mn j t)⟩
    have h := card_le_card sub
    have p : (F z).card ≤ (J.biUnion F).card := card_le_card (subset_biUnion_of_mem F hz)
    have := card_sdiff_add_card_eq_card (subset_univ J)
    rw [card_univ,Fintype.card_fin] at this
    have := suff z;have := sch z;omega
  simp [not_nonempty_iff_eq_empty.mp a]

theorem direct (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (rr : 4≤r.val) (arm : r.val+1<c) (u : Fin d → Wide.Base c) (g : ℕ)
    (chi : ((2*(c+d+g) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (sch : Schedule r g u) : Trio.FitsHere A r u := by
  let m := c+d+g-2
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*(m+1)+2=2*(c+d+g) by unfold m;omega]
  obtain ⟨s,f,ok,h⟩ := Wide.longFork A ori (c:=c+r.val-2) (by omega) (by unfold m;omega) ch
  obtain ⟨p,w,b,_,_,_,hd⟩ := slots ori ok.path ok.safe rr (d:=d+g) (by unfold m;omega) arm h
  let F (z : Fin d) := inc A univ (Sum.elim p (fun _ => w) (u z)) \ insert w (univ.image p)
  obtain ⟨l,li,le⟩ := matchPrice F r u g (fun z => hd (u z)) sch
  exact ⟨p,w,l,Function.Injective.of_comp b.base.inj,b.sep,b.path,b.br,li,le⟩

theorem scheduleOfSource (r : Fin c) (rr : 4≤r.val) (u : Fin d → Wide.Base c) (g : ℕ)
    (bound : (r.val-1)/2≤g+1)
    (hit : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) : Schedule r g u := by
  obtain ⟨y,i,e,last⟩ := hit
  intro z
  have l := upper r (u z) rr
  by_cases sm : loss r (u z)≤g
  · omega
  have pos : y∈univ.filter (fun j => loss r (u j)<loss r (u z)) :=
    mem_filter.mpr ⟨mem_univ _,by rw [e,zero _ _ rr last];omega⟩
  have := card_pos.mpr ⟨_,pos⟩;omega
#print axioms matchPrice
#print axioms direct
#print axioms scheduleOfSource
-- Reinterpret the old source as the first attached leaf.
set_option maxHeartbeats 2000000 in
theorem crop (A : V → V → Prop) [DecidableRel A]
    (r : Fin c) (u : Fin d → Wide.Base c)
    (g : ℕ) (chi : ((2*(c+d+g) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (more : r.val+1<c)
    (solve : ∀ (n : ℕ) (eq : c=n+1), ∀ (R : Fin n), R.val=r.val → ∀ (v : Fin (d+1) → Wide.Base n),
      ((2*(n+(d+1)+g) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber →
      (∃ i, v 0=Sum.inl i ∧ i.val+1=n) →
      (∀ z : Fin d, Sum.map (Fin.castLE (show n≤c by omega)) id (v z.succ)=u z) → Trio.FitsHere A R v)
    (empty : ∀ z j, u z=Sum.inl j → j.val+1≠c) : Trio.FitsHere A r u := by
  let n := c-1
  have eq : c=n+1 := by unfold n;omega
  let top : Fin n := ⟨n-1,by omega⟩
  let R : Fin n := ⟨r.val,by omega⟩
  let crop (x : Wide.Base c) : Wide.Base n := Sum.elim
    (fun i => Sum.inl (if a : i.val<n then (⟨i.val,a⟩ : Fin n) else top)) Sum.inr x
  let v : Fin (d+1) → Wide.Base n := Fin.cons (Sum.inl top) (crop ∘ u)
  have ch : ((2*(n+(d+1)+g) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show n+(d+1)+g=c+d+g by omega]
  have rel (z : Fin d) : Sum.map (Fin.castLE (show n≤c by omega)) id (v z.succ)=u z := by
    simp only [v,Fin.cons_succ,Function.comp_apply]
    cases e : u z with
    | inl j =>
      have h := empty z j e
      simp [crop,show j.val<n by omega]
    | inr y => rfl
  obtain ⟨p,w,l,pi,sep,path,br,li,le⟩ := solve n eq R rfl v ch ⟨top,by simp [v],by dsimp [top];omega⟩ rel
  let q (i : Fin c) : V := if a : i.val<n then p ⟨i.val,a⟩ else l 0
  have dis (j i) : l j ≠ p i := by
    intro e
    exact (mem_sdiff.mp (le j)).2 (e.symm ▸ mem_insert_of_mem (mem_image_of_mem p (mem_univ i)))
  have dw (j) : l j ≠ w := by
    intro e
    exact (mem_sdiff.mp (le j)).2 (e.symm ▸ mem_insert_self _ _)
  have qi : Function.Injective q := by
    intro i j e
    unfold q at e
    split_ifs at e
    · exact Fin.ext (congrArg (@Fin.val n) (pi e))
    · exact False.elim (dis _ _ e.symm)
    · exact False.elim (dis _ _ e)
    apply Fin.ext;omega
  refine ⟨q,w,fun z => l z.succ,qi,?_,?_,?_,li.comp (Fin.succ_injective d),?_⟩
  · intro i;unfold q;split
    · exact sep _
    exact dw _
  · intro i j ij
    unfold q;rw [dif_pos (show i.val<n by omega)]
    split
    · exact path _ _ ij
    have a := (mem_filter.mp (mem_sdiff.mp (le 0)).1).2
    simp only [v,Fin.cons_zero,Sum.elim_inl] at a
    rw [show (⟨i.val,by omega⟩ : Fin n)=top by apply Fin.ext;dsimp [top];omega]
    exact a
  · unfold q;rw [dif_pos (show r.val<n by omega)];exact br
  intro z
  obtain ⟨a,na⟩ := mem_sdiff.mp (le z.succ)
  refine mem_sdiff.mpr ⟨?_,?_⟩
  · have ge : Sum.elim p (fun _ => w) (v z.succ)=Sum.elim q (fun _ => w) (u z) := by
      simp only [v,Fin.cons_succ,Function.comp_apply]
      cases e : u z with
      | inl j =>
        have h := empty z j e
        simp [crop,q,show j.val<n by omega]
      | inr y => rfl
    rw [← ge];exact a
  intro bad
  rcases mem_insert.mp bad with e|e
  · exact dw _ e
  obtain ⟨i,_,e⟩ := mem_image.mp e
  unfold q at e
  split at e
  · exact dis _ _ e.symm
  exact (Fin.succ_ne_zero z) (li e.symm)

theorem unrestricted (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (rr : 4≤r.val) (u : Fin d → Wide.Base c) (g : ℕ)
    (chi : ((2*(c+d+g) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (bound : (r.val-1)/2≤g+1) : Trio.FitsHere A r u := by
  have orig : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    apply le_trans _ chi;exact_mod_cast (show 2*(c+d)≤2*(c+d+g) by omega)
  by_cases short : c≤r.val+2
  · exact Chord.fit A ori r (by omega) u orig (by unfold Chord.eligible;omega)
  by_cases hit : ∃ z i, u z=Sum.inl i ∧ i.val+1=c
  · exact direct A ori r rr (by omega) u g chi (scheduleOfSource r rr u g bound hit)
  apply crop A r u g chi (by omega) _ (fun z j e eq => hit ⟨z,j,e,eq⟩)
  intro n eq R he v ch hv _
  obtain ⟨i,a,l⟩ := hv
  exact direct A ori R (by omega) (by omega) v g ch (scheduleOfSource R (by omega) v g (by omega) ⟨0,i,a,l⟩)

theorem four (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (rr : r.val=4) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Trio.FitsHere A r u := unrestricted A ori r (by omega) u 0 chi (by omega)
#print axioms crop
#print axioms unrestricted
#print axioms four
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
omit [Fintype V] in
theorem allBut {B J : Finset V} (sz : B.card≤c+1) (sub : J ⊆ B)
    (large : c≤J.card+1) {x y : V} (xb : x∈B) (yb : y∈B) (nx : x∉J)
    (ny : y∉J) (xy : x≠y) {z : V} (zb : z∈B) (xz : x≠z) (yz : y≠z) : z∈J := by
  by_contra no
  have := missingTwo sz sub xb yb zb nx ny no xy xz yz
  omega

set_option maxHeartbeats 2500000 in
include ori good safe budget b best in
theorem forced (hr : 5≤r.val) (n : ℕ) (hn : r.val=2*n+3) (v : V)
    (vb : v∈insert w (univ.image p)) (bad : (inc A univ v \ insert w (univ.image p)).card+n<d) :
    ∃ t, t<f v ∧ t<r.val ∧
      c ≤ (inc A (pool f t) v ∩ insert w (univ.image p)).card+1 ∧
      2*c+2*n ≤ 2*(inc A (pool f t) v ∩ insert w (univ.image p)).card+t+1 := by
  let B := insert w (univ.image p)
  have rr : 4≤r.val := by omega
  have fit (i) : 0 < f (p i) ∧ f (p i) ≤ c+(r.val-1)-1 :=
    ⟨b.pos i,by have := b.cap i;omega⟩
  have vf : 0<f v ∧ f v < c+(r.val-1) := by
    rcases mem_insert.mp vb with e|e
    · rw [e];have := b.wp;have := b.wh;omega
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    have := fit i;omega
  have incl (i) : p i ∈ B := mem_insert_of_mem (mem_image_of_mem p (mem_univ i))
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
  suffices lt' : t<r.val from ⟨t,lt,lt',by change c≤S.card+1;omega,bill⟩
  by_contra! big
  have eq : t=r.val := by omega
  have eq' : S=C.erase v := eq_of_subset_of_card_le u (by omega)
  have yes (i : Fin c) (hi : 2 ≤ i.val) : t < f (p i) := by
    by_contra! no
    let o : Fin c := ⟨0,by omega⟩
    let j : Fin c := ⟨1,by omega⟩
    have O : o.val=0 := rfl
    have J : j.val=1 := rfl
    have sz : B.card≤c+1 := (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans (by simp : (univ : Finset (Fin c)).card ≤ c)) _)
    have out (k) (e : f (p k) ≤ t) : p k∉C := fun h =>
      (not_lt.mpr e) ((mem_filter.mp (mem_inter.mp h).2).2.resolve_left (b.pos k).ne')
    have oj := b.mono o j (by omega)
    have ji := b.mono j i (by omega)
    have := missingTwo sz (show C⊆B from inter_subset_left) (incl o) (incl j) (incl i)
      (out o (by omega)) (out j (by omega)) (out i no)
      (fun e => oj.ne (congrArg f e)) (fun e => (oj.trans ji).ne (congrArg f e))
      (fun e => ji.ne (congrArg f e))
    -- v is above the cutoff and the path already omits three vertices.
    omega
  have send (i : Fin c) (hi : 2 ≤ i.val) (ne : p i ≠ v) : A (p i) v := by
    have h : p i∈S := by
      rw [eq']
      exact mem_erase.mpr ⟨ne,mem_inter.mpr ⟨incl _,mem_filter.mpr ⟨mem_univ _,.inr (yes i hi)⟩⟩⟩
    exact (mem_filter.mp (mem_inter.mp h).1).2
  let l : Fin c := ⟨r.val-1,by omega⟩
  let j : Fin c := ⟨r.val-2,by omega⟩
  have R : l.val+1=r.val := by dsimp [l];omega
  have J : j.val+1=l.val := by dsimp [j];omega
  rcases mem_insert.mp vb with e|e
  · subst v
    exact noTip good rr b best l j R J (by have := yes j (by omega);omega)
      (by omega) (send l (by omega) (b.sep l))
  obtain ⟨i,_,rfl⟩ := mem_image.mp e
  have ci := b.cap i
  by_cases low : i.val ≤ 2
  · exact noSkip good rr b best l i R (by omega) (by omega)
      (send l (by omega) (fun e => (b.mono i l (by omega)).ne (congrArg f e.symm)))
  let y : Fin c := ⟨i.val-1,by omega⟩
  have Y : y.val+1=i.val := by dsimp [y];omega
  exact ori _ _ (b.path _ _ Y) (send y (by omega) (fun e => (b.mono y i (by omega)).ne (congrArg f e)))
#print axioms allBut
#print axioms forced
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
def Clean (A : V → V → Prop) (f : V → ℕ) (r : Fin c) (p : Fin c → V) (w : V) :=
  (∀ i : Fin c, i.val=1 → ∀ q, Frame A f r q w → q r=p r → f (p i)≤f (q i)) ∧
  (∀ o : Fin c, o.val=0 → 1 < f (p o) → (∀ l : Fin c, l.val+1=r.val → ¬ A (p l) w) ∧
    ∀ x y : Fin c, x.val+2=y.val → y.val≤r.val → ¬ A (p y) (p x))
variable (cl : Clean A f r p w)

set_option maxHeartbeats 2400000 in
omit [Fintype V] [DecidableRel A] in
include good rr b cl in
theorem rebuild (j k : Fin c) (hj : j.val≤1) (hk : k.val=3)
    (rank : f (p j)=r.val-1) (high : r.val-1≤f w) (e : A (p k) (p j)) : False := by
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
      · intro eq;rw [eq] at ry;omega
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
#print axioms rebuild
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
variable (cl : Clean A f r p w)
set_option maxHeartbeats 2100000 in
omit [Fintype V] [DecidableRel A] in
include good b best in
theorem slide (hr : 5≤r.val) (o l : Fin c) (O : o.val=0) (R : l.val+1=r.val)
    (high : 1<f (p o)) (z : V) (pos : 0 < f z) (lt : f z ≤ r.val+c-2) (edge : A (p l) z)
    (sep : ∀ i, p i ≠ z) : False := by
  obtain ⟨y,ey,py,hy,ny⟩ := lower good _ z high
  let u (i : Fin c) : Fin c := ⟨i.val-1,by omega⟩
  let q (i : Fin c) := if i.val=0 then y else p (u i)
  have same (i : Fin c) (h : 0 < i.val) : q i=p (u i) := if_neg (by omega)
  have less (j) : f y < f (p j) := by
    by_cases eq : j=o
    · rwa [eq]
    exact hy.trans (b.mono o j (by omega))
  have pivot : q r=p l := by rw [same _ (by omega),show u r=l by apply Fin.ext;dsimp [u];omega]
  have fr : Frame A f r q z := by
    refine ⟨pos,lt,?_,?_,?_,?_,?_,by rw [pivot];exact edge⟩
    · intro i
      unfold q;split
      · have := b.cap o;omega
      apply (b.cap _).trans;dsimp [u];omega
    · intro i;unfold q;split
      · exact py
      exact b.pos _
    · intro i j ij
      rw [same j (by omega)]
      unfold q;split
      · exact less _
      exact b.mono _ _ (by dsimp [u];omega)
    · intro i;unfold q;split
      · exact ny
      exact sep _
    intro i j step
    rw [same _ (by omega)]
    unfold q;split
    · rw [show u j=o by apply Fin.ext;dsimp [u];omega];exact ey
    exact b.path _ _ (by dsimp [u];omega)
  have cmp := best _ _ fr
  rw [pivot] at cmp
  exact (b.mono l r (by omega)).not_ge cmp

set_option maxHeartbeats 2400000 in
include good b best cl in
theorem shorten (hr : 5≤r.val) (o : Fin c) (O : o.val=0)
    (low : r.val-1≤f (p o)) (hw : r.val-1≤f w) : False := by
  let l : Fin c := ⟨r.val-1,by omega⟩
  let j : Fin c := ⟨r.val-2,by omega⟩
  let i : Fin c := ⟨1,by omega⟩
  have R : l.val+1=r.val := by dsimp [l];omega
  have J : j.val+1=l.val := by dsimp [j];omega
  have I : i.val=1 := rfl
  have oi := b.mono o i (by omega)
  have ol := b.mono o l (by omega)
  have co := b.cap o
  obtain ⟨z,ed,pz,lz,nz⟩ := lower good (p l) (p j) (by omega)
  have arc : A (p l) (p o) := by
    by_contra no
    apply slide good b best hr o l O R (by omega) z pz (by have := b.cap l;omega) ed
    intro a e
    subst z
    have lt : a.val<l.val := by
      by_contra! ge
      rcases eq_or_lt_of_le ge with g|g
      · rw [Fin.ext g] at lz;omega
      exact (b.mono l a g).not_ge lz.le
    have : a.val≠j.val := fun g => nz (congrArg p (Fin.ext g))
    by_cases s : a=o
    · subst a;contradiction
    have := b.mono o a (by omega)
    exact noSkip good (by omega) b best l a R (by omega) (by omega) ed
  obtain ⟨t,top,rank,step⟩ := traceRank _ _ _ _ (valid good) (f (p o)-1) (p o) (by omega)
  let q (a : Fin c) := if a.val<l.val then t a.val else p a
  have lo (a : Fin c) (s : a.val<l.val) : f (q a)=a.val+1 := by
    unfold q;rw [if_pos s,rank _ (by omega)]
  have hi (a : Fin c) (s : l.val≤a.val) : q a=p a := if_neg (by omega)
  have tall (a : Fin c) (s : l.val≤a.val) : f (p o)<f (p a) := b.mono _ _ (by omega)
  have fr : Frame A f r q w := by
    refine ⟨b.wp,b.wh,?_,?_,?_,?_,?_,by rw [hi _ (by omega)];exact b.br⟩
    · intro a
      rcases lt_or_ge a.val l.val with s|s
      · rw [lo _ s];omega
      rw [hi _ s];exact b.cap _
    · intro a
      rcases lt_or_ge a.val l.val with s|s
      · rw [lo _ s];omega
      rw [hi _ s];exact b.pos _
    · intro a d ad
      rcases lt_or_ge d.val l.val with s|s
      · rw [lo _ s,lo _ (by omega)];omega
      rw [hi _ s]
      rcases lt_or_ge a.val l.val with g|g
      · rw [lo _ g];have := tall d s;omega
      rw [hi _ g];exact b.mono _ _ ad
    · intro a
      rcases lt_or_ge a.val l.val with s|s
      · intro e
        have x := lo a s
        rw [e] at x
        have t' : a.val=f (p o)-1 := by omega
        unfold q at e;rw [if_pos s,t',top] at e
        exact b.sep o e
      rw [hi _ s];exact b.sep _
    intro a d ad
    rcases lt_or_ge d.val l.val with s|s
    · unfold q;rw [if_pos s,if_pos (by omega),← ad]
      exact step _ (by omega)
    rw [hi _ s]
    rcases lt_or_ge a.val l.val with g|g
    · unfold q;rw [if_pos g,show a.val=f (p o)-1 by omega,top,show d=l by apply Fin.ext;omega]
      exact arc
    rw [hi _ g];exact b.path _ _ ad
  have := cl.1 i I q fr (hi _ (by omega))
  have := lo i (by omega);omega
#print axioms slide
#print axioms shorten
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
variable (cl : Clean A f r p w)
set_option maxHeartbeats 3600000 in
include ori good safe budget b best cl in
theorem rigid (hr : 5≤r.val) (n : ℕ) (hn : r.val=2*n+3) (i : Fin c)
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
  obtain ⟨t,lt,tl,num,bill⟩ := forced ori good safe budget b best hr n hn _ (incl i) bad
  let S := inc A (pool f t) (p i) ∩ B
  change c≤S.card+1 at num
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
  have cut : r.val-2≤t := by omega
  have yes {z : V} := allBut (z:=z) sz sub num (incl i) (incl y) self no ne
  have hit (j : Fin c) (a : j.val ≠ i.val) (q : j.val≠y.val) : t<f (p j) ∧ A (p j) (p i) := by
    have u := yes (incl j) (fun e => a (congrArg Fin.val (pi e.symm)))
      (fun e => q (congrArg Fin.val (pi e.symm)))
    obtain ⟨s,e⟩ := mem_filter.mp (mem_inter.mp u).1
    exact ⟨(mem_filter.mp s).2.resolve_left (b.pos j).ne',e⟩
  have sw := yes (mem_insert_self _ _) (b.sep i) (b.sep y)
  obtain ⟨tw,ew⟩ := mem_filter.mp (mem_inter.mp sw).1
  have fw := (mem_filter.mp tw).2.resolve_left b.wp.ne'
  have skip (e : i.val+1<l.val) : f (p i)<r.val :=
    lt_of_not_ge (fun hi => noSkip good rr b best l i R e hi (hit l (by omega) (by omega)).2)
  have big : 2 ≤ i.val := by
    by_contra! small
    have := skip (by omega)
    exact rebuild good rr b cl i k (by omega) K (by omega) (by omega) (hit k (by omega) (by omega)).2
  have ho := (hit o (by omega) (by omega)).1
  exact shorten good b best cl hr o O (by omega) (by omega)
#print axioms rigid
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)

def critical (r : Fin c) (n : ℕ) (x : Wide.Base c) : Prop :=
  n<loss r x ∧ (r.val=2*n+3 → x=Sum.inr ())

def Test (r : Fin c) (u : Fin d → Wide.Base c) (g : ℕ) : Prop :=
  ∀ n : ℕ, n<(r.val-1)/2 →
    (univ.filter (fun j => critical r n (u j))).card+n < d+g

include ori good safe budget b best in
theorem isolated (cl : Clean A f r p w) (hr : 5≤r.val) (n : ℕ) (hn : r.val=2*n+3)
    (x : Wide.Base c)
    (bad : (inc A univ (Sum.elim p (fun _ => w) x) \ insert w (univ.image p)).card+n<d) :
    x=Sum.inr () := by
  rcases x with i|u
  · exact (rigid ori good safe budget b best cl hr n hn i bad).elim
  rfl
#print axioms isolated
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
set_option maxHeartbeats 2500000 in
theorem pack (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (hr : 5≤r.val) (arm : r.val+1<c) (u : Fin d → Wide.Base c) (g : ℕ)
    (chi : ((2*(c+d+g) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (test : Test r u g) : Trio.FitsHere A r u := by
  let m := c+d+g-2
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*(m+1)+2=2*(c+d+g) by unfold m;omega]
  obtain ⟨s,f,ok,h⟩ := Wide.longFork A ori (c:=c+r.val-2) (by omega) (by unfold m;omega) ch
  have bd : c+(d+g)=m+2 := by unfold m;omega
  have rr : 4≤r.val := by omega
  obtain ⟨p,w,b,bst,mn,av,hd⟩ := slots ori ok.path ok.safe rr bd arm h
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
    exact isolated ori ok.path ok.safe bd b bst ⟨mn,av⟩ hr n e _ (fail j a)
  have := card_le_card sub
  have := test n low
  omega
#print axioms pack
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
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
    (r : Fin c) (hr : 5≤r.val) (arm : r.val+2<c) (u : Fin d → Wide.Base c) (g : ℕ)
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
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
theorem window (P : ℕ → Prop) [DecidablePred P] (d R : ℕ) (hr : 5≤R)
    (start : P R) (first : R-1≤((range R).filter P).card) :
    ∃ b, R≤b ∧ b≤2*d+R+2 ∧ P b ∧
      (d+(R-1) ≤ ((range b).filter P).card ∨ ((Ico b (b+5)).filter P).card ≤ 2) := by
  let S := (range (2*d+R+3)).filter fun b => R≤b ∧ P b ∧ b+(R-2) ≤ 2*((range b).filter P).card
  have h0 : R ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),le_rfl,start,by omega⟩
  obtain ⟨b,hb,top⟩ := S.exists_max_image id ⟨R,h0⟩
  obtain ⟨k,ge,p,t⟩ := mem_filter.mp hb
  have := mem_range.mp k
  refine ⟨b,ge,by omega,p,?_⟩
  by_cases big : d+(R-1) ≤ ((range b).filter P).card
  · exact .inl big
  right
  by_contra! dense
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
  have jm : j ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,(mem_filter.mp hj).2,by omega⟩
  exact gt.not_ge (top _ jm)
#print axioms window

set_option maxHeartbeats 1800000 in
theorem locate {A : V → V → Prop} [DecidableRel A] (w : V) (q : ℕ → V)
    (R : ℕ) (hr : 5≤R) (long : R+4≤c) (inj : ∀ i j, i<c+2*d+3 → j<c+2*d+3 → q i=q j → i=j)
    (start : A (q R) w) (first : R-1≤((range R).filter (fun x => A (q x) w)).card)
    (total : c+d≤(inc A univ w).card+3) :
    ∃ b, R≤b ∧ b≤2*d+R+2 ∧ A (q b) w ∧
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
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
omit [Fintype V] [DecidableRel A] in
include good b best in
theorem avoidLast (hr : 5≤r.val) (o i l : Fin c) (O : o.val=0) (I : i.val=1)
    (R : l.val+1=r.val) (ri : f (p i)=r.val-1) (fw : r.val-1≤f w) (e : A (p l) w) : False := by
  obtain ⟨y,ey,ry⟩ := (good (p i) (by omega)).1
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
      · intro eq;rw [eq] at ry;omega
      exact b.sep _
    intro a d ad
    rw [same d (by omega)]
    unfold q;split
    · rw [show d=i by apply Fin.ext;omega]
      exact ey
    exact b.path _ _ ad
  have bst : Best A f r q := fun t z h => by rw [top];exact best t z h
  apply slide good fr bst (by omega) o l O R _ w b.wp b.wh _ fr.sep
  · simp [q,O];omega
  rw [same _ (by omega)];exact e

set_option maxHeartbeats 2500000 in
include ori good safe budget b best in
theorem peak {g : ℕ} (hr : r.val=2*g+5)
    (bad : (inc A univ w \ insert w (univ.image p)).card+(g+1)<d) :
    f (p r)=2*r.val-1 ∧ c+d≤(inc A univ w).card+3+g ∧
      c≤(inc A (univ.image p) w).card+1 := by
  let B := insert w (univ.image p)
  let o : Fin c := ⟨0,by omega⟩
  let i : Fin c := ⟨1,by omega⟩
  let j : Fin c := ⟨r.val-2,by omega⟩
  let l : Fin c := ⟨r.val-1,by omega⟩
  have O : o.val=0 := rfl
  have I : i.val=1 := rfl
  have J : j.val+2=r.val := by dsimp [j];omega
  have R : l.val+1=r.val := by dsimp [l];omega
  have sz : B.card ≤ c+1 := (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (by simp : (univ : Finset (Fin c)).card ≤ c)) _)
  have incl (k) : p k ∈ B := mem_insert_of_mem (mem_image_of_mem p (mem_univ k))
  have pi : Function.Injective p := Function.Injective.of_comp b.base.inj
  obtain ⟨t,lt,_,num,bill⟩ := forced ori good safe budget b best (by omega) (g+1) (by omega) w
    (mem_insert_self _ _) bad
  let S := inc A (pool f t) w ∩ B
  change c≤S.card+1 at num
  change 2*c+2*(g+1)≤2*S.card+t+1 at bill
  have sub : S ⊆ B := inter_subset_right
  have self : w∉S := fun e => by have a := (mem_filter.mp (mem_inter.mp e).1).2;exact ori _ _ a a
  have wb : w∈B := mem_insert_self _ _
  have hit (k) (a : p k∈S) : t<f (p k) ∧ A (p k) w := by
    obtain ⟨s,e⟩ := mem_filter.mp (mem_inter.mp a).1
    exact ⟨(mem_filter.mp s).2.resolve_left (b.pos k).ne',e⟩
  have avoid : 1<f (p o) → ¬ A (p l) w :=
    fun a e => slide good b best (by omega) o l O R a w b.wp b.wh e b.sep
  have hi : r.val≤f (p i) := by
    by_cases e : p o∈S
    · have := card_le_card (show S⊆B.erase w from fun v a =>
        mem_erase.mpr ⟨by rintro rfl;contradiction,sub a⟩)
      have := card_erase_add_one wb
      have := (hit o e).1
      have no : p l∉S := fun a => avoid (by omega) (hit l a).2
      have := Trio.two sz sub wb self (incl l) no (b.sep l).symm
      have := b.mono o i (by omega);omega
    have := Trio.two sz sub wb self (incl o) e (b.sep o).symm
    have yes (k : Fin c) (h : 0<k.val) : p k∈S :=
      allBut sz sub num wb (incl o) self e (b.sep o).symm (incl k)
        (b.sep k).symm (fun eq => by have := pi eq;omega)
    have := (hit i (yes _ (by omega))).1
    by_contra! low
    exact avoidLast good b best (by omega) o i l O I R (by omega) (by omega) (hit l (yes _ (by omega))).2
  refine ⟨?_,?_,?_⟩
  · have grow (a : ℕ) (ha : a+1<c) : r.val+a ≤ f (p ⟨a+1,ha⟩) := by
      induction a with
      | zero => rw [show (⟨0+1,ha⟩ : Fin c)=i by apply Fin.ext;omega];exact hi
      | succ a ih =>
        have ha' : a+1<c := by omega
        have := ih ha'
        have := b.mono ⟨a+1,ha'⟩ ⟨a+1+1,ha⟩ (by simp)
        omega
    have e := grow (r.val-1) (by omega)
    rw [show (⟨r.val-1+1,by omega⟩ : Fin c)=r by apply Fin.ext;omega] at e
    have := b.cap r;omega
  · have a := tip ori good safe (by omega) budget b best o i j l O I (by omega) R avoid
    have ss : S⊆inc A univ w ∩ B := inter_subset_inter
      (filter_subset_filter _ (subset_univ _)) Subset.rfl
    have := card_le_card ss
    have := card_sdiff_add_card_inter (inc A univ w) B
    change d≤(inc A univ w \ B).card+(r.val-1)/2 at a
    omega
  have ss : S⊆inc A (univ.image p) w := by
    intro v a
    have u := (mem_insert.mp (sub a)).resolve_left (fun e => self (e ▸ a))
    exact mem_filter.mpr ⟨u,(mem_filter.mp (mem_inter.mp a).1).2⟩
  have := card_le_card ss;omega
#print axioms avoidLast
#print axioms peak
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {r : Fin c} {p : Fin c → V} {w : V}
  (ori : ∀ x y, A x y → ¬ A y x) (good : Wide.Good A f)
  (safe : Wide.Reserve A m s f) (rr : 4≤r.val) (budget : c+d=m+2)
  (b : Frame A f r p w) (best : Best A f r p)
theorem reserveOne (u : Fin d → Wide.Base c) (y : Fin d) (i : Fin c) (target : u y=Sum.inl i)
    (only : ∀ z, z ≠ y → u z=Sum.inr ()) (pi : Function.Injective p) (sep : ∀ j, p j≠w)
    (path : ∀ j k, j.val+1=k.val → A (p k) (p j)) (br : A (p r) w)
    (t : V) (source : t ∈ inc A univ (p i) \ insert w (univ.image p))
    (room : d≤((inc A univ w \ insert w (univ.image p)).erase t).card+1) : Trio.FitsHere A r u := by
  let B := insert w (univ.image p)
  let G := (inc A univ w \ B).erase t
  let F (z : Fin d) := if z=y then ({t} : Finset V) else G
  have ex : ∃ l : Fin d → V, Function.Injective l ∧ ∀ z, l z∈F z := by
    apply (all_card_le_biUnion_card_iff_existsInjective' F).mp
    intro J
    by_cases rest : ∃ z∈J, z≠y
    · obtain ⟨z,hz,ne⟩ := rest
      have sub : G ⊆ J.biUnion F := (show G=F z by simp [F,ne]).symm ▸ subset_biUnion_of_mem F hz
      change d≤G.card+1 at room
      by_cases hy : y∈J
      · have hs : insert t G ⊆ J.biUnion F := insert_subset
          (mem_biUnion.mpr ⟨y,hy,by simp [F]⟩) sub
        have ct := card_le_card hs
        rw [card_insert_of_notMem (show t∉G from notMem_erase _ _)] at ct
        have lim : J.card≤d := by simpa using card_le_univ J
        omega
      have := card_le_card sub
      have sz := card_le_univ (insert y J)
      rw [Fintype.card_fin,card_insert_of_notMem hy] at sz;omega
    by_cases hy : y∈J
    · have : J ⊆ {y} := fun z hz => mem_singleton.mpr (by by_contra ne;exact rest ⟨z,hz,ne⟩)
      have := card_le_card this
      rw [card_singleton] at this
      have := card_pos.mpr (show (J.biUnion F).Nonempty from ⟨t,mem_biUnion.mpr ⟨y,hy,by simp [F]⟩⟩)
      omega
    have : J=∅ := eq_empty_of_forall_notMem (fun z hz => rest ⟨z,hz,fun e => hy (e ▸ hz)⟩)
    simp [this]
  obtain ⟨l,li,le⟩ := ex
  refine ⟨p,w,l,pi,sep,path,br,li,?_⟩
  intro z
  have h := le z
  by_cases a : z=y
  · subst z;simp [F] at h
    rw [h,target];exact source
  rw [only z a]
  rw [show F z=G by simp [F,a]] at h
  exact (mem_erase.mp h).2

include ori good safe b best in
theorem failsTip {g : ℕ} (hr : r.val=2*g+5) (budget : c+(d+g)=m+2) (long : r.val+4≤c) (u : Fin d → Wide.Base c) (y : Fin d) (i : Fin c)
    (last : i.val+1=c) (target : u y=Sum.inl i)
    (only : ∀ z, z ≠ y → u z=Sum.inr ()) (no : ¬ Trio.FitsHere A r u) :
    f (p r)=2*r.val-1 ∧ c+d≤(inc A univ w).card+3 ∧ c≤(inc A (univ.image p) w).card+1 := by
  suffices k : (inc A univ w \ insert w (univ.image p)).card+1<d by
    obtain ⟨a,t,h⟩ := peak ori good safe budget b best hr (by omega)
    exact ⟨a,by omega,h⟩
  by_contra! enough
  let B := insert w (univ.image p)
  let G := inc A univ w \ B
  let F := inc A univ (p i) \ B
  have space : d≤F.card := by
    have a := body ori good safe (by omega) budget b best i (by omega) (by omega)
    have z : price r i=0 := zero r i (by omega) last
    rw [z] at a;exact (show d≤d+g by omega).trans a
  have ex : ∃ t∈F, d≤(G.erase t).card+1 := by
    change d≤G.card+1 at enough
    by_cases large : d≤G.card
    · obtain ⟨t,e⟩ := card_pos.mp (show 0<F.card by have := y.isLt;omega)
      have := card_le_card (show G⊆insert t (G.erase t) by intro x h;by_cases e : x=t; exact mem_insert.mpr (.inl e);exact mem_insert_of_mem (mem_erase.mpr ⟨e,h⟩))
      have := card_insert_le t (G.erase t)
      exact ⟨t,e,by omega⟩
    have a : ¬ F ⊆ G := fun s => large (space.trans (card_le_card s))
    obtain ⟨t,m,n⟩ := not_subset.mp a
    exact ⟨t,m,by rwa [erase_eq_of_notMem n]⟩
  obtain ⟨t,src,h⟩ := ex
  exact no (reserveOne u y i target only (Function.Injective.of_comp b.base.inj)
    b.sep b.path b.br t src h)
#print axioms reserveOne
#print axioms failsTip
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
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
    (inj : ∀ i j, i<c+2*d+3 → j<c+2*d+3 → q i=q j → i=j)
    (away : ∀ i, q i≠w) (step : ∀ j, j+1<c+2*d+3 → A (q (j+1)) (q j))
    (start : A (q r.val) w) (first : r.val-1≤((range r.val).filter (fun x => A (q x) w)).card)
    (total : c+d≤(inc A univ w).card+3) : Trio.FitsHere A r u := by
  obtain ⟨a,lo,hi,br,num⟩ := locate w q r.val hr long inj start first total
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

omit [Fintype V] in
theorem firstBlock (r : Fin c) (long : r.val+4≤c) (q : ℕ → V)
    (pre : ∀ i : Fin c, p i=q i.val)
    (count : c≤(inc A (univ.image p) w).card+1) :
    r.val-1≤((range r.val).filter (fun x => A (q x) w)).card := by
  let S := (range r.val).filter (fun x => A (q x) w)
  have sub : inc A (univ.image p) w ⊆ (S ∪ Ico r.val c).image q := by
    intro v hv
    obtain ⟨m,e⟩ := mem_filter.mp hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    rw [pre i] at e ⊢
    apply mem_image_of_mem
    by_cases l : i.val<r.val
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr l,e⟩)
    exact mem_union_right _ (mem_Ico.mpr ⟨by omega,i.isLt⟩)
  have z := ((card_le_card sub).trans card_image_le).trans (card_union_le _ _)
  rw [Nat.card_Ico] at z
  change r.val-1≤S.card;omega
#print axioms shiftPath
#print axioms firstBlock
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
set_option maxHeartbeats 2600000 in
theorem tipOnly (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) {sl : ℕ} (hr : r.val=2*sl+5) (long : r.val+4≤c) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d+sl) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (y : Fin d) (i : Fin c) (last : i.val+1=c) (target : u y=Sum.inl i)
    (only : ∀ z, z ≠ y → u z=Sum.inr ()) : Trio.FitsHere A r u := by
  by_contra no
  let m := c+d+sl-2
  let n := c+2*d+3
  let R : Fin n := ⟨r.val,by unfold n;omega⟩
  have hR : R.val=r.val := rfl
  have size : n=c+2*d+3 := rfl
  have bd : c+(d+sl)=m+2 := by unfold m;omega
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*(m+1)+2=2*(c+d+sl) by omega]
  obtain ⟨s,f,ok,h⟩ := Wide.longFork A ori (c:=n+R.val-2) (by omega) (by omega) ch
  have reach : ∃ v, c+r.val-2≤f v := by obtain ⟨v,h⟩ := h;exact ⟨v,by omega⟩
  obtain ⟨p0,w0,b0,best0,_⟩ := slots ori ok.path ok.safe (by omega) bd (by omega) reach
  have peak0 := (failsTip ori ok.path ok.safe b0 best0 hr bd long u y i last target only no).1
  obtain ⟨g,w,b,wh⟩ := makeFrame ok.path R (by omega) h
  let j (a : Fin c) := (⟨a.val,by omega⟩ : Fin n)
  let p := g ∘ j
  have eq : j r = R := by apply Fin.ext;dsimp [j]
  have fr : Frame A f r p w := by
    refine ⟨b.wp,by omega,?_,fun k => b.pos (j k),?_,fun k => b.sep (j k),?_,?_⟩
    · intro k;have := b.cap (j k);unfold p;dsimp [Function.comp,j] at *;omega
    · intro a d ad;exact b.mono (j a) (j d) ad
    · intro a d ad;exact b.path (j a) (j d) ad
    change A (g (j r)) w
    rw [eq];exact b.br
  have bst : Best A f r p := by
    intro a v fa
    have := best0 _ _ fa
    have := fr.cap r;omega
  obtain ⟨_,total,count⟩ := failsTip ori ok.path ok.safe fr bst hr bd long u y i last target only no
  let index (a : ℕ) := if h : a<n then (⟨a,h⟩ : Fin n) else R
  let q := g ∘ index
  have val (a : ℕ) (ha : a<c+2*d+3) : (index a).val=a := by
    unfold index;rw [dif_pos (by omega)]
  have pre (a : Fin c) : p a=q a.val := by
    exact congrArg g (Fin.ext (val a.val (by omega)).symm)
  have inj (a e) (ha : a<c+2*d+3) (he : e<c+2*d+3) (same : q a=q e) : a=e := by
    have gi : Function.Injective g := Function.Injective.of_comp b.base.inj
    exact (val a ha).symm.trans ((congrArg Fin.val (gi same)).trans (val e he))
  have step (a) (ha : a+1<c+2*d+3) : A (q (a+1)) (q a) :=
    b.path (index a) (index (a+1)) (by rw [val a (by omega),val _ ha])
  have start : A (q r.val) w := by rw [← pre];exact fr.br
  exact no (shiftPath ori r (by omega) long u y i last target only q inj
    (fun a => b.sep (index a)) step start (firstBlock r long q pre count) total)
#print axioms tipOnly
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
theorem loaded (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) {g : ℕ} (hr : r.val=2*g+5) (long : r.val+4≤c) (u : Fin d → Wide.Base c)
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
    (bound : r.val≤2*g+5) : Trio.FitsHere A r u := by
  by_cases easy : (r.val-1)/2≤g+1
  · exact unrestricted A ori r rr u g chi easy
  have hr : r.val=2*g+5 := by omega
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

theorem five (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (hr : r.val=5) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) : Trio.FitsHere A r u :=
  allLoads A ori r (by omega) u 0 chi (by omega)
#print axioms loaded
#print axioms allLoads
#print axioms five
end BurrP1.Twin.Spine.Notch
namespace BurrP1.Twin.Spine.Notch
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {k : ℕ}
variable {c d : ℕ}

def eligible (r : Fin c) (u : Fin d → Wide.Base c) : Prop :=
  Ascent.eligible r u ∨ r.val≤5 ∨ Schedule r 0 u ∨ Test r u 0 ∨
  ((∀ z j, u z=Sum.inl j → j.val+1≠c) ∧ Test r u 1)

theorem exactFit (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (big : 3≤r.val) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (covered : eligible r u) : Trio.FitsHere A r u := by
  by_cases old : Ascent.eligible r u
  · exact Ascent.exactFit A ori r big u chi old
  have hi : 4≤r.val ∧ r.val+3<c :=
    ⟨by by_contra! x;exact old (.inl (by omega)),by by_contra! x;exact old (.inr (.inl x))⟩
  by_cases e : r.val≤5
  · exact allLoads A ori r hi.1 u 0 chi e
  rcases covered with k|k|k|k|⟨emp,k⟩
  · contradiction
  · contradiction
  · exact direct A ori r hi.1 (by omega) u 0 chi k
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
    4≤r.val ∧ r.val≤2*g+5 ∧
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
      ¬ Shape T → ¬ Shape (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply Ascent.reduce
  intro k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj kk ll mm nn oo pp qq rr ss tt uu vv
  by_cases x : Shape T
  · exact embed D hk chi T x
  by_cases y : Shape (rev T)
  · exact embedDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj kk ll mm nn oo pp qq rr ss tt uu vv x y


#print axioms reduce
end BurrP1.Twin.Spine.Notch
