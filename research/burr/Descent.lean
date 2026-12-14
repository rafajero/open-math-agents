import Trail
namespace BurrP1.Twin.Spine.Descent
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L a n B : ℕ}
theorem least (A : V → V → Prop) [DecidableRel A] {f : V → ℕ} (ok : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f) (n : ℕ) (y : V) (enough : n<f y) :
    ∃ q : ℕ → V, q n=y ∧ (∀ i, i≤n → 0<f (q i)) ∧
      (∀ i j, i<j → j≤n → f (q i)<f (q j)) ∧ (∀ i, i<n → A (q (i+1)) (q i)) ∧
      ∀ i j, i+1<j → j≤n → A (q j) (q i) → f (q i)<j := by
  induction n generalizing y with
  | zero =>
    exact ⟨fun _ => y,rfl,fun _ _ => enough,by intros;omega,by intros;omega,by intros;omega⟩
  | succ n ih =>
    obtain ⟨v,e,rank⟩ := (ok y (by omega)).2.2 (by omega)
    let S := univ.filter fun z => A y z ∧ n<f z
    obtain ⟨w,hw,mn⟩ := S.exists_min_image f ⟨v,mem_filter.mpr ⟨mem_univ _,e,by omega⟩⟩
    have h := mn v (mem_filter.mpr ⟨mem_univ _,e,by omega⟩)
    obtain ⟨a,b⟩ := (mem_filter.mp hw).2
    obtain ⟨p,eq,po,st,ed,sk⟩ := ih w b
    refine ⟨fun j => if j=n+1 then y else p j,if_pos rfl,?_,?_,?_,?_⟩
    · intro i hi;dsimp only; split
      · omega
      exact po _ (by omega)
    · intro i j ij jn
      dsimp only
      rw [if_neg (show i≠n+1 by omega)]
      split
      · by_cases k : i=n
        · rw [k,eq];omega
        have t := st i n (by omega) le_rfl
        rw [eq] at t;omega
      exact st i j ij (by omega)
    · intro i hi
      dsimp only
      rw [if_neg (show i≠n+1 by omega)]
      split
      · rw [show i=n by omega,eq];exact a
      exact ed i (by omega)
    intro i j gap lim
    dsimp only
    rw [if_neg (show i≠n+1 by omega)]
    split
    next l =>
      intro g
      have t := st i n (by omega) le_rfl
      rw [eq] at t
      by_contra! big
      exact t.not_ge (mn _ (mem_filter.mpr ⟨mem_univ _,g,by omega⟩))
    exact sk _ _ gap (by omega)



#print axioms least

-- Only ranks up to the pivot threshold need the shortcut rule.
def Short (A : V → V → Prop) (f : V → ℕ) (r : Fin c) (p : Fin c → V) : Prop :=
  ∀ i j, i.val+1<j.val → j.val<r.val → f (p i)≤r.val → A (p j) (p i) → f (p i)<j.val

def Choice (a B : ℕ) (A : V → V → Prop) (f : V → ℕ) (r : Fin c) (v : V) : Prop :=
  ∃ (p : Fin c → V) (w : V), p r=v ∧ (∀ i, f (p i) ≤ B+i.val) ∧
    (∀ j, 0 < f (p j)) ∧ (∀ i j : Fin c, i.val < j.val → f (p i) < f (p j)) ∧
    (∀ j, j.val ≤ r.val+a → p j ≠ w) ∧ (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧
    A v w ∧ Short A f r p

theorem gap {f : ℕ → ℕ} (st : ∀ i j, i<j → j≤n → f i<f j)
    (i j : ℕ) (ij : i≤j) (jn : j≤n) : f i+j≤f j+i := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases h : i=j+1
    · rw [h]
    have := ih (by omega) (by omega)
    have := st j (j+1) (by omega) jn
    omega
#print axioms gap

end BurrP1.Twin.Spine.Descent
namespace BurrP1.Twin.Spine.Descent
open Finset SimpleGraph Wide
open scoped Classical
variable {V : Type} [Fintype V] {c d m s a n B : ℕ}

-- Start the lower path afresh, then choose the spare exit. The long
-- continuation above the old pivot is retained up to a translation.
set_option maxHeartbeats 2800000 in
theorem rebuild (A : V → V → Prop) [DecidableRel A] {f : V → ℕ}
    (ok : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f)
    (r : Fin c) (pos : 0<r.val) (p : Fin c → V)
    (mono : ∀ i j : Fin c, i.val < j.val → f (p i) < f (p j))
    (path : ∀ i j, i.val+1=j.val → A (p j) (p i))
    (ceil : ∀ i, f (p i) ≤ B+i.val)
    (j : Fin c) (early : j.val ≤ r.val) (y : V)
    (edge : A (p j) y) (lo : r.val ≤ f y) (up : f y < f (p j))
    (usable : ∀ z : Fin c → V,
      (∀ i, i.val < r.val → z i=y ∨ f (z i)<f y) →
      (∀ i, r.val ≤ i.val → ∃ k, k.val=j.val+(i.val-r.val) ∧ z i=p k) →
      ∃ w, A (p j) w ∧ ∀ i, i.val ≤ r.val+a → z i ≠ w) :
    Choice a B A f r (p j) := by
  let n := r.val-1
  have nr : n+1=r.val := by dsimp [n];omega
  obtain ⟨q,qy,po,st,ed,sk⟩ := least A ok n y (by omega)
  let u (i : Fin c) : Fin c := ⟨j.val+(i.val-r.val),by omega⟩
  let z (i : Fin c) := if i.val<r.val then q i.val else p (u i)
  have low (i : Fin c) (b : i.val < r.val) : z i=q i.val := if_pos b
  have high (i : Fin c) (b : r.val ≤ i.val) : z i=p (u i) := if_neg (by omega)
  have before (i : Fin c) (b : i.val < r.val) : z i=y ∨ f (z i)<f y := by
    rw [low i b,← qy]
    by_cases h : i.val=n
    · exact .inl (by rw [h])
    exact .inr (st _ _ (by omega) le_rfl)
  have after (i : Fin c) (b : r.val ≤ i.val) : f (p j)≤f (z i) := by
    rw [high i b]
    by_cases h : j=u i
    · rw [← h]
    have h' : j.val≠(u i).val := fun e => h (Fin.ext e)
    exact (mono j (u i) (by dsimp [u] at *;omega)).le
  obtain ⟨w,br,sep⟩ := usable z before (fun i hi => ⟨u i,rfl,high i hi⟩)
  refine ⟨z,w,?_,?_,?_,?_,sep,?_,br,?_⟩
  · rw [high r le_rfl,show u r=j by apply Fin.ext;dsimp [u];omega]
  · intro i
    by_cases h : i.val<r.val
    · rw [low i h]
      have g := gap (f:=fun v => f (q v)) st i.val n (by omega) le_rfl
      rw [qy] at g
      have := ceil j;omega
    rw [high i (by omega)];exact (ceil (u i)).trans (by dsimp [u];omega)
  · intro i
    by_cases b : i.val<r.val
    · rw [low i b];exact po _ (by omega)
    have := after i (by omega);omega
  · intro i k lt
    by_cases b : k.val<r.val
    · rw [low k b,low i (by omega)];exact st _ _ lt (by omega)
    by_cases h : i.val<r.val
    · have := after k (by omega)
      rcases before i h with g|g
      · rw [g];omega
      omega
    rw [high i (by omega),high k (by omega)]
    exact mono _ _ (by dsimp [u];omega)
  · intro i k eq
    by_cases b : k.val<r.val
    · rw [low k b,low i (by omega),← eq];exact ed _ (by omega)
    rw [high k (by omega)]
    by_cases h : i.val<r.val
    · rw [low i h,show i.val=n by omega,qy,show u k=j by apply Fin.ext;dsimp [u];omega]
      exact edge
    rw [high i (by omega)]
    exact path _ _ (by dsimp [u];omega)
  intro i k gap' lim _ e
  rw [low i (by omega),low k lim] at *
  exact sk _ _ gap' (by omega) e
#print axioms rebuild
end BurrP1.Twin.Spine.Descent
namespace BurrP1.Twin.Spine.Descent
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L a n B : ℕ}
set_option maxHeartbeats 2000000 in
theorem ranked (A : V → V → Prop) [DecidableRel A]
    (r : Fin c) (pos : 0 < r.val) (a : ℕ)
    (f : V → ℕ) (ok : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f)
    (init : ∃ v, Choice a B A f r v) :
    ∃ (p : Fin c → V) (w : V), Function.Injective p ∧ (∀ j, j.val ≤ r.val+a → p j ≠ w) ∧
      (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A (p r) w ∧
      (∀ i, f (p i) ≤ B+i.val) ∧ (∀ i, 0 < f (p i)) ∧
      (∀ i j : Fin c, i.val < j.val → f (p i) < f (p j)) ∧
      Function.Injective (f ∘ p) ∧ Short A f r p ∧
      (∀ j K, j.val < r.val → j.val+a<K.val → A (p j) (p K) → f (p j) ≤ r.val) ∧
      ∀ j, j.val < r.val → r.val < f (p j) → (out A univ (p j)).card ≤ r.val+1+a := by
  let S := univ.filter (Choice a B A f r)
  obtain ⟨v,hv⟩ := init
  have ex : S.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  obtain ⟨x,hx,mn⟩ := S.exists_min_image f ex
  obtain ⟨p,w,eq,ceil,positive,mono,sep,path,branch,skip⟩ := (mem_filter.mp hx).2
  subst x
  have pi : Function.Injective (f ∘ p) := by
    intro i j h
    change f (p i)=f (p j) at h
    rcases lt_trichotomy i.val j.val with b|b|b
    · exact False.elim ((mono i j b).ne h)
    · exact Fin.ext b
    exact False.elim ((mono j i b).ne h.symm)
  refine ⟨p,w,Function.Injective.of_comp pi,sep,path,branch,ceil,positive,mono,pi,skip,?_,?_⟩
  · intro j K early far e
    by_contra! no
    have hit : p j ∈ S := by
      apply mem_filter.mpr
      obtain ⟨y,e',h'⟩ := (ok (p j) (by omega)).2.2 (by omega)
      refine ⟨mem_univ _,rebuild A ok r pos p mono path ceil j early.le y e' (by omega) (by omega) ?_⟩
      intro z low high
      refine ⟨p K,e,?_⟩
      intro i kept eq
      by_cases b : i.val < r.val
      · have l := low i b
        rw [eq] at l
        have g := mono j K (by omega)
        rcases l with h|h
        · rw [h] at g;omega
        omega
      obtain ⟨k,v,sk⟩ := high i (by omega)
      rw [sk] at eq
      exact (mono k K (by omega)).ne (congrArg f eq)
    exact (mono j r (by omega)).not_ge (mn _ hit)
  intro j early big
  by_contra! no
  have hit : p j ∈ S := by
    apply mem_filter.mpr
    obtain ⟨y,e',h'⟩ := (ok (p j) (by omega)).2.2 (by omega)
    refine ⟨mem_univ _,rebuild A ok r pos p mono path ceil j early.le y e' (by omega) (by omega) ?_⟩
    intro z _ _
    let T := univ.filter fun i : Fin c => i.val ≤ r.val+a
    have bound : T.image Fin.val ⊆ range (r.val+1+a) := by
      intro i hi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (by have := (mem_filter.mp hk).2;omega)
    have sz := card_le_card bound
    rw [card_image_of_injective _ Fin.val_injective,card_range] at sz
    obtain ⟨y,hy,off⟩ := exists_mem_notMem_of_card_lt_card
      (s:=T.image z) (t:=out A univ (p j)) (lt_of_le_of_lt (card_image_le.trans sz) no)
    exact ⟨y,(mem_filter.mp hy).2,fun i hi eq => off (mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_univ _,hi⟩,eq⟩)⟩
  exact (mono j r (by omega)).not_ge (mn _ hit)
#print axioms ranked

end BurrP1.Twin.Spine.Descent
namespace BurrP1.Twin.Spine.Descent
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L a n B : ℕ}

-- At rank 2r the alternative exit may have very low rank. In that
-- case a unit descent works unless one of its internal vertices can
-- itself serve as an earlier fork, using the shortcut and the old exit.
set_option maxHeartbeats 2300000 in
theorem initial (A : V → V → Prop) [DecidableRel A] {f : V → ℕ}
    (ok : Wide.Good A f) (r : Fin c) (pos : 0<r.val) (a : ℕ)
    (reach : ∃ v, c+r.val-1 ≤ f v) :
    ∃ v, Choice a r.val A f r v := by
  obtain ⟨v,hv⟩ := reach
  have valid := Notch.valid ok
  obtain ⟨q,_,qr,qe⟩ := traceRank _ _ _ _ valid (f v-1) v (by omega)
  let p := fun i : Fin c => q (r.val-1+i.val)
  have lev (i : Fin c) : f (p i)=r.val+i.val := by
    unfold p;rw [qr _ (by omega)];omega
  have ceil (i) := (lev i).le
  have mono (i j : Fin c) (lt : i.val<j.val) : f (p i)<f (p j) := by rw [lev,lev];omega
  have path (i j : Fin c) (e : i.val+1=j.val) : A (p j) (p i) := by
    unfold p;rw [← e,← Nat.add_assoc];exact qe _ (by omega)
  have two (j : Fin c) (jr : j.val≤r.val) (y w : V)
      (e : A (p j) y) (g : A (p j) w) (lo : r.val≤f y)
      (le : f y≤f w) (up : f w<f (p j)) (ne : y≠w) :
      ∃ v, Choice a r.val A f r v := by
    refine ⟨p j,rebuild A valid r pos p mono path ceil j jr y e lo (by omega) ?_⟩
    intro z low high
    refine ⟨w,g,?_⟩
    intro i _ eq
    by_cases t : i.val<r.val
    · have l := low i t
      rw [eq] at l
      rcases l with k|k
      · exact ne k.symm
      omega
    obtain ⟨k,g,h⟩ := high i (by omega)
    rw [← eq,h,lev,lev] at up
    omega
  let b : Fin c := ⟨r.val-1,by omega⟩
  have bv : b.val+1=r.val := by dsimp [b];omega
  obtain ⟨w,ew,pw,uw,nw⟩ := Notch.lower ok (p r) (p b) (by rw [lev];omega)
  by_cases l : r.val≤f w
  · exact two r le_rfl w (p b) ew (path b r bv) l
      (by rw [lev] at uw;rw [lev];omega) (mono b r (by omega)) nw
  by_cases skip : Short A f r p
  · exact ⟨p r,p,w,rfl,ceil,fun i => by rw [lev];omega,mono,
      fun i _ e => by have := lev i;rw [e] at this;omega,path,ew,skip⟩
  unfold Short at skip
  push Not at skip
  obtain ⟨i,j,ij,jr,_,e,_⟩ := skip
  let k : Fin c := ⟨j.val-1,by omega⟩
  have kv : k.val+1=j.val := by dsimp [k];omega
  have t := mono i k (by omega)
  exact two j jr.le (p i) (p k) e (path k j kv) (by rw [lev];omega)
    t.le (mono k j (by omega)) (fun g => t.ne (congrArg f g))
#print axioms initial

end BurrP1.Twin.Spine.Descent

namespace BurrP1.Twin.Spine.Descent
open Finset SimpleGraph Wide
open scoped Classical
variable {V : Type} [Fintype V] {c d a m n : ℕ}

-- A ranked spine of the required length, plus a much longer continuation.
set_option maxHeartbeats 2100000 in
theorem track (A : V → V → Prop) [DecidableRel A]
    (r : Fin c) (pos : 0 < r.val) (len : c=r.val+1+a) (long : n=r.val+1+(2*a+2*d))
    {s : ℕ} (f : V → ℕ) (ok : Wide.Stage A m s f) (reach : ∃ v, n+r.val-1 ≤ f v) :
    ∃ (p : Fin c → V) (w : V) (q : ℕ → V),
      Function.Injective p ∧ (∀ j, p j ≠ w) ∧
      (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A (p r) w ∧
      (∀ i, f (p i) ≤ r.val+i.val) ∧ (∀ i, 0 < f (p i)) ∧
      (∀ i j : Fin c, i.val < j.val → f (p i) < f (p j)) ∧
      Function.Injective (f ∘ p) ∧ Short A f r p ∧
      (∀ j K, j.val+a<K.val → A (p j) (p K) → f (p j) ≤ r.val) ∧
      (∀ j, j.val < r.val → r.val < f (p j) → (out A univ (p j)).card ≤ c) ∧
      (0 < a → A (q 0) (p r)) ∧
      (∀ i, i+1 < 2*a+2*d → A (q (i+1)) (q i)) ∧
      (∀ i < 2*a+2*d, q i ∉ Arm.prefixSet r p) ∧
      (∀ i j, i < 2*a+2*d → j < 2*a+2*d → q i=q j → i=j) := by
  let R : Fin n := ⟨r.val,by omega⟩
  obtain ⟨g,w,gi,sep,path,br,ceil,positive,mono,pi,sk,back,thin⟩ :=
    ranked A R pos a f (Notch.valid ok.path) (initial A ok.path R pos a reach)
  let h := fun i : Fin c => (⟨i.val,by omega⟩ : Fin n)
  let Q (v : ℕ) : Fin n := if k : r.val+1+v<n then ⟨r.val+1+v,k⟩ else R
  have qv (v : ℕ) (l : v < 2*a+2*d) : (Q v).val=r.val+1+v := by
    have b : r.val+1+v<n := by omega
    simp [Q,b]
  have hi : Function.Injective h := fun _ _ e => Fin.ext (congrArg (@Fin.val n) e)
  refine ⟨g ∘ h,w,g ∘ Q,gi.comp hi,fun j => sep _ (by change j.val ≤ r.val+a;omega),
    fun i j t => path _ _ t,br,fun i => ceil (h i),fun i => positive (h i),
    fun i j e => mono (h i) (h j) e,pi.comp hi,fun i j => sk (h i) (h j),?_,?_,?_,?_,?_,?_⟩
  · intro j K far e
    exact back (h j) (h K) (by change j.val<r.val;omega) far e
  · intro j early big
    exact (thin (h j) early big).trans len.ge
  · intro e
    exact path R (Q 0) (by rw [qv _ (by omega)])
  · intro i l
    exact path _ _ (by rw [qv _ (by omega),qv _ l];omega)
  · intro i l hit
    obtain ⟨j,hj,eq⟩ := mem_image.mp hit
    have t := (mem_filter.mp hj).2
    have b : j.val=(Q i).val := congrArg Fin.val (gi eq)
    rw [qv i l] at b;omega
  intro i j l v eq
  have b := congrArg Fin.val (gi eq)
  rw [qv i l,qv j v] at b
  omega
#print axioms track
end BurrP1.Twin.Spine.Descent
namespace BurrP1.Twin.Spine.Descent
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L a n B : ℕ}

-- This estimate survives every replacement of the stem and of the tip.
-- The successor of the pivot may be counted even without a rank.
set_option maxHeartbeats 2800000 in
theorem count (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (big : 3≤r.val) (size : r.val+a+1=c)
    (p : Fin c → V) (w : V) (f : V → ℕ)
    (po : ∀ j, j.val<r.val → 0<f (p j))
    (st : ∀ i j, i.val<j.val → j.val<r.val → f (p i)<f (p j))
    (path : ∀ i j, i.val+1=j.val → A (p j) (p i))
    (skip : Short A f r p) (i : Fin c) (ir : i.val<r.val)
    (small : f (p i)≤r.val) (t : ℕ) (lt : t<f (p i)) :
    2*(inc A (pool f t) (p i) ∩ insert w (univ.image p)).card+t ≤ 2*c := by
  let H := f (p i)
  change H≤r.val at small
  change t<H at lt
  let B := insert w (univ.image p)
  let J := inc A (pool f t) (p i) ∩ B
  let D := univ.filter fun j : Fin c => j.val < i.val ∧ p j∈J
  let K := univ.filter fun j : Fin c => H<j.val ∧ j.val<r.val
  let U := univ.filter fun j : Fin c => r.val<j.val
  let P := if H<r.val then insert (p r) (K.image p) else
    if i.val+1<r.val then {p r} else ∅
  let b : Fin c := ⟨i.val+1,by omega⟩
  have bv : b.val=i.val+1 := rfl


  have what (j) (v : j∈D) : j.val < i.val-1 ∧ t<f (p j) ∧ f (p j)<H := by
    obtain ⟨ji,jm⟩ := (mem_filter.mp v).2
    obtain ⟨pl,e⟩ := mem_filter.mp (mem_inter.mp jm).1
    have nl : j.val+1≠i.val := fun k => ori _ _ e (path _ _ k)
    exact ⟨by omega,(mem_filter.mp pl).2.resolve_left (po j (by omega)).ne',st _ _ ji ir⟩
  have di : D.card ≤ i.val-1 := by
    have := Ascent.width D 0 (i.val-1) fun j hj => ⟨by omega,(what j hj).1⟩
    omega
  have dc : D.card ≤ H-1-t := by
    have sub : D.image (f ∘ p) ⊆ Ioo t H := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact mem_Ioo.mpr (what j hj).2
    have inj : Set.InjOn (f ∘ p) D := by
      intro j hj k hk e
      have u := (what j hj).1
      have v := (what k hk).1
      rcases lt_trichotomy j.val k.val with h|h|h
      · exact False.elim ((st j k h (by omega)).ne e)
      · exact Fin.ext h
      exact False.elim ((st k j h (by omega)).ne e.symm)
    have := card_le_card sub
    rw [card_image_iff.mpr inj,Nat.card_Ioo] at this
    omega
  have uc : U.card ≤ a := by
    have := Ascent.width U (r.val+1) c fun j h => ⟨(mem_filter.mp h).2,j.isLt⟩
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
      unfold P;split
      · exact mem_insert_self _ _
      exact mem_singleton_self _
    have hj : H<j.val := skip _ _ gap (by omega) small g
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


  change 2*J.card+t≤2*c
  by_cases h : H<r.val
  · have pc : P.card ≤ K.card+1 := by
      unfold P;rw [if_pos h]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
    omega
  by_cases u : i.val+1<r.val
  · have pc : P.card=1 := by simp [P,h,u]
    omega
  have pc : P.card=0 := by simp [P,h,u]
  omega
#print axioms count

end BurrP1.Twin.Spine.Descent
namespace BurrP1.Twin.Spine.Descent
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L a n B : ℕ}

set_option maxHeartbeats 2200000 in
theorem below (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r : Fin c) (big : 4≤r.val) (size : r.val+a+1=c)
    (act : Relay.Active A (c+1+d)) (bud : c+d=m+1+n)
    (f : V → ℕ) (p P : Fin c → V) (w : V)
    (po : ∀ j, 0<f (p j)) (st : ∀ i j, i.val<j.val → f (p i)<f (p j))
    (path : ∀ i j, i.val+1=j.val → A (P j) (P i))
    (skip : Short A f r p)
    (thin : ∀ j, j.val<r.val → r.val<f (p j) → (out A univ (p j)).card ≤ c)
    (valid : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f)
    (safe : ∀ x, 0<f x → f x≤r.val → ∃ t, t<f x ∧ 2*m+1 ≤ 2*(inc A (pool f t) x).card+t)
    (agree : ∀ i, i.val≤r.val → P i=p i)
    (i : Fin c) (ir : i.val<r.val) :
    d ≤ (inc A univ (P i) \ insert w (univ.image P)).card+n := by
  by_cases thick : r.val < f (p i)
  · obtain ⟨v,e,_⟩ := (valid (p i) (po i)).2.2 (by omega)
    have slots := Lower.high A ori act P w i (by rw [agree _ ir.le];exact thin i ir thick)
      (by rw [agree _ ir.le];exact ⟨v,e⟩)
    omega
  have sh : Short A f r P := by
    intro j k gap lim sm e
    rw [agree j (by omega),agree k lim.le] at *
    exact skip j k gap lim sm e
  obtain ⟨t,lt,cnt⟩ := safe (P i) (by rw [agree _ ir.le];exact po _)
    (by rw [agree _ ir.le];omega)
  have bd := count A ori r (by omega) size P w f
    (fun j hj => by rw [agree _ hj.le];exact po _)
    (fun j k jk kr => by rw [agree _ (by omega),agree _ kr.le];exact st _ _ jk)
    path sh i ir (by rw [agree i ir.le];omega) t lt
  have le := card_le_card (show inc A (pool f t) (P i) \ insert w (univ.image P) ⊆
      inc A univ (P i) \ insert w (univ.image P) from
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  have := card_sdiff_add_card_inter (inc A (pool f t) (P i)) (insert w (univ.image P))
  omega
#print axioms below

-- With no pivot request we may use the larger reserve of Ascent.
set_option maxHeartbeats 2600000 in
theorem full (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (act : Relay.Active A (c+1+d)) (r : Fin c) (big : 4≤r.val)
    (size : r.val+a+1=c) (arm : 1≤a)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ (P : Fin c → V) (y : V), Function.Injective P ∧ (∀ j, P j ≠ y) ∧
      (∀ j k, j.val+1=k.val → A (P k) (P j)) ∧ A (P r) y ∧
      ∀ j, j.val<r.val → d ≤ (inc A univ (P j) \ insert y (univ.image P)).card := by
  let m := c+d-1
  have bud : c+d=m+1 := by unfold m;omega
  have ch : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*m+2=2*(c+d) by omega]
  obtain ⟨f,ok,ex⟩ := Ascent.branch A ori big arm (by omega) ch
  obtain ⟨p,w,tr⟩ := Ascent.select A ori r ok size big arm ex
  have init : ∃ v, Choice a (f (p r)+univ.sup f) A f r v :=
    ⟨p r,p,w,rfl,fun i => (show f (p i) ≤ univ.sup f from le_sup (mem_univ _)).trans (by omega),
      tr.positive,tr.strict,fun i _ => tr.sep i,tr.path,tr.br,fun i j h l _ => tr.skip i j h l⟩
  obtain ⟨P,y,inj,sep,path,br,_,po,st,_,sk,_,thin⟩ :=
    ranked A r (by omega) a f ok.path init
  refine ⟨P,y,inj,fun i => sep _ (by omega),path,br,?_⟩
  intro i ir
  apply below A ori r big size act (n:=0) (m:=m) (by omega) f P P y po st path sk
    (fun j h e => (thin j h e).trans (by omega)) ok.path _ (fun _ _ => rfl) i ir
  intro x pos low
  obtain ⟨t,_,lt,cnt⟩ := ok.safe x pos
  unfold Ascent.bill at cnt
  rw [if_neg (by omega),Nat.add_zero] at cnt
  exact ⟨t,lt,cnt⟩
#print axioms full

end BurrP1.Twin.Spine.Descent
namespace BurrP1.Twin.Spine.Descent
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L a n B : ℕ}
set_option maxHeartbeats 2500000 in
theorem pivot (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (act : Relay.Active A (c+1+d)) (r : Fin c) (big : 4≤r.val)
    (budget : c+d=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (reach : ∃ v, 2*m+2 ≤ f v) :
    ∃ (P : Fin c → V) (y : V), Function.Injective P ∧ (∀ j, P j ≠ y) ∧
      (∀ j k, j.val+1=k.val → A (P k) (P j)) ∧ A (P r) y ∧
      ∀ j, j.val ≤ r.val → d ≤
        (inc A univ (P j) \ insert y (univ.image P)).card+(if j=r then 0 else 1) := by
  have pos : 0<r.val := by omega
  let a := c-(r.val+1)
  have len : c=r.val+1+a := by unfold a;omega
  let n := r.val+1+(2*a+2*d)
  rw [show 2*m+2=n+r.val-1 by unfold n;omega] at reach
  obtain ⟨p,w,q,injp,sep,path,br,ceil,positive,mono,pi,sk,back,thin,start,chain,free,injq⟩ :=
    track A r pos len (n:=n) (d:=d) rfl f ok reach
  obtain ⟨P,y,gi,ne,e,branch,agree,all⟩ :=
    Lower.choose A ori act r pos len budget f ok p q w injp sep br path
      ceil positive mono pi back start chain free injq
  refine ⟨P,y,gi,ne,e,branch,?_⟩
  intro j jl
  by_cases piv : j=r
  · subst j;simpa using all
  have early : j.val < r.val := lt_of_le_of_ne jl (fun u => piv (Fin.ext u))

  rw [if_neg piv]
  apply below A ori r big (a:=a) (by omega) act (m:=m) (by omega) f p P y positive mono e sk
    thin (Notch.valid ok.path) _ agree j early
  intro x pos _
  obtain ⟨t,_,lt,cnt⟩ := ok.safe x pos
  exact ⟨t,lt,cnt⟩
#print axioms pivot

end BurrP1.Twin.Spine.Descent
namespace BurrP1.Twin.Spine.Descent
open Finset SimpleGraph Wide
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L a n B : ℕ}

def Down (r : Fin c) (u : Fin d → Wide.Base c) :=
  ∀ z, ∃ i, u z=Sum.inl i ∧ i.val≤r.val

set_option maxHeartbeats 2600000 in
theorem fit (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (act : Relay.Active A (c+1+d))
    (r : Fin c) (big : 4≤r.val) (long : r.val+2≤c) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (down : Down r u) : Trio.FitsHere A r u := by
  choose i eq low using down
  by_cases atR : ∃ z, i z=r
  · obtain ⟨x,hx⟩ := atR
    let m := c+d-2
    have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
      rwa [show 2*(m+1)+2=2*(c+d) by unfold m;omega]
    obtain ⟨s,f,ok,h⟩ := Wide.longFork A ori (c:=2*m+2) (by omega) le_rfl ch
    obtain ⟨p,w,inj,sep,path,br,res⟩ := pivot A ori act r big (by unfold m;omega) f ok h
    let F (z) := inc A univ (Sum.elim p (fun _ => w) (u z)) \ insert w (univ.image p)
    let L (z) := if i z=r then 0 else 1
    have av (z) : d ≤ (F z).card+L z := by
      unfold F;rw [eq];exact res (i z) (low z)
    have win (z) : L z ≤ (univ.filter fun v => L v<L z).card := by
      by_cases e : i z=r
      · simp [L,e]
      have hi : x∈univ.filter fun v => L v<L z := by simp [L,e,hx]
      have := card_pos.mpr ⟨x,hi⟩
      exact le_trans (show L z ≤ 1 by simp [L,e]) this
    obtain ⟨l,li,gl⟩ := Ascent.matchLists F L av win
    exact ⟨p,w,l,inj,sep,path,br,li,gl⟩
  obtain ⟨p,w,inj,sep,path,br,res⟩ := full A ori act r big
    (a:=c-1-r.val) (by omega) (by omega) chi
  let F (z) := inc A univ (Sum.elim p (fun _ => w) (u z)) \ insert w (univ.image p)
  have av (z) : d ≤ (F z).card+0 := by
    unfold F;rw [eq];exact res (i z)
      (lt_of_le_of_ne (low z) (fun e => atR ⟨z,Fin.ext e⟩))
  obtain ⟨l,li,gl⟩ := Ascent.matchLists F (fun _ => 0) av (fun _ => Nat.zero_le _)
  exact ⟨p,w,l,inj,sep,path,br,li,gl⟩

#print axioms fit
end BurrP1.Twin.Spine.Descent
namespace BurrP1.Twin.Spine.Descent
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L a n B : ℕ}

-- A second use of the same minimum with the original upper path fixed.
-- The source costs zero, every strict lower target costs at most one.
def price (r i : Fin c) : ℕ :=
  if i.val<r.val then 1 else
    (if i=r then c-(i.val+2) else c-i.val)/2

def Mixed (r : Fin c) (u : Fin d → Wide.Base c) :=
  ∃ i : Fin d → Fin c, (∀ z, u z=Sum.inl (i z)) ∧
    ∀ z, price r (i z) ≤ (univ.filter fun j => price r (i j)<price r (i z)).card

set_option maxHeartbeats 3000000 in
theorem combine (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (act : Relay.Active A (c+1+d))
    (r : Fin c) (big : 4≤r.val) (long : r.val+2≤c) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (mix : Mixed r u) : Trio.FitsHere A r u := by
  let m := c+d-2
  have budget : c+d=m+2 := by unfold m;omega
  let a := c-(r.val+1)
  have len : c=r.val+1+a := by unfold a;omega
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*(m+1)+2=2*(c+d) by omega]
  obtain ⟨s,f,ok,h⟩ := Wide.longFork A ori (c:=c+r.val-1) (by omega) (by omega) ch
  obtain ⟨p,w,inj,sep',path,br,ceil,po,st,pi,sk,back',thin⟩ :=
    ranked A r (by omega) a f (Notch.valid ok.path) (initial A ok.path r (by omega) a h)
  have sep (i) := sep' i (by omega)
  have back (j K : Fin c) (l : j.val+a<K.val) := back' j K (by omega) l
  obtain ⟨v,eq,win⟩ := mix
  let F (z) := inc A univ (Sum.elim p (fun _ => w) (u z)) \ insert w (univ.image p)
  have all (i : Fin c) : d ≤ (inc A univ (p i) \ insert w (univ.image p)).card+price r i := by
    unfold price
    split
    next lo =>
      apply below A ori r big (a:=a) (by omega) act (m:=m) (by omega) f p p w po st path sk
        (fun j h e => (thin j h e).trans (by omega)) (Notch.valid ok.path) _ (fun _ _ => rfl) i lo
      intro x pos _
      obtain ⟨t,_,lt,cnt⟩ := ok.safe x pos
      exact ⟨t,lt,cnt⟩
    have h := Arm.outside A ori r i len (by omega) (by omega) budget p w br
      (Arm.interior A ori r i (by omega) (L:=a) (by omega) f ok p ceil po st path pi back)
    omega
  have av (z) : d ≤ (F z).card+price r (v z) := by
    unfold F;rw [eq];exact all _
  obtain ⟨l,li,gl⟩ := Ascent.matchLists F (fun z => price r (v z)) av win
  exact ⟨p,w,l,inj,sep,path,br,li,gl⟩
#print axioms combine

-- A completely unrestricted block near the source, in addition to the
-- full lower arm, as long as the source supplies enough requests.
def Ends (r : Fin c) (u : Fin d → Wide.Base c) :=
  ∃ S : Finset (Fin d), S.Nonempty ∧
    (∀ z∈S, ∃ i, u z=Sum.inl i ∧ i.val+1=c) ∧
    ∀ z, ∃ i, u z=Sum.inl i ∧ (i.val<r.val ∨ c ≤ i.val+2*S.card+1 ∨
      (i=r ∧ c ≤ i.val+2*S.card+3))

theorem ends (r : Fin c) (u : Fin d → Wide.Base c) (long : r.val+2≤c)
    (e : Ends r u) : Mixed r u := by
  obtain ⟨S,ne,top,all⟩ := e
  choose i eq rule using all
  have count := card_pos.mpr ne
  have zero (z) (hz : z∈S) : price r (i z)=0 := by
    obtain ⟨j,h,l⟩ := top z hz
    rw [eq] at h
    have : i z=j := Sum.inl.inj h
    rw [this];unfold price;split_ifs <;> omega
  refine ⟨i,eq,?_⟩
  intro z
  by_cases h : price r (i z)=0
  · omega
  have le : price r (i z)≤S.card := by
    have := rule z
    unfold price;split_ifs <;> omega
  apply le.trans
  exact card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _,by rw [zero j hj];omega⟩
#print axioms ends

end BurrP1.Twin.Spine.Descent
namespace BurrP1.Twin.Spine.Descent
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L a n B : ℕ}

-- Use the cheap source requests and one further request with cost at
-- most |S|. All remaining ones may cost one more. If there is no such
-- further request, change the frame instead of paying for it.
set_option maxHeartbeats 1900000 in
theorem splitCost (r : Fin c) (u : Fin d → Wide.Base c) (a : ℕ)
    (S : Finset (Fin d)) (zero : ∀ z∈S, Ascent.Permit r a (u z) 0)
    (x : Fin d) (out : x∉S) (next : Ascent.Permit r a (u x) S.card)
    (all : ∀ z, Ascent.Permit r a (u z) (S.card+1)) :
    Ascent.Schedule r a 0 u := by
  let L (z : Fin d) := if z∈S then 0 else if z=x then S.card else S.card+1
  have lx : L x=S.card := by simp [L,out]
  refine ⟨L,?_,?_⟩
  · intro z
    rw [zero_add]
    by_cases m : z∈S
    · rw [show L z=0 by simp [L,m]];exact zero _ m
    by_cases e : z=x
    · subst z;rw [lx];exact next
    rw [show L z=S.card+1 by simp [L,m,e]];exact all z
  intro z
  by_cases e : L z=0
  · omega
  have sub : S ⊆ univ.filter fun t => L t<L z := by
    intro t h
    exact mem_filter.mpr ⟨mem_univ _,by rw [show L t=0 by simp [L,h]];omega⟩
  by_cases h : L z≤S.card
  · exact h.trans (card_le_card sub)
  have sub' := insert_subset (a:=x) (mem_filter.mpr ⟨mem_univ _,by omega⟩) sub
  have := card_le_card sub'
  rw [card_insert_of_notMem out] at this
  have le : L z≤S.card+1 := by unfold L;split_ifs <;> omega
  omega
#print axioms splitCost

def Range (r a s : ℕ) :=
  2*a≤r+1 ∧ a≤2*s+3 ∧ 3*a≤r+2*s+2 ∧ 4*a≤r+2*s+3

def Band (r : Fin c) (u : Fin d → Wide.Base c) :=
  ∃ S : Finset (Fin d), S.Nonempty ∧
    (∀ z∈S, ∃ i, u z=Sum.inl i ∧ i.val+1=c) ∧ Range r.val (c-1-r.val) S.card

set_option maxHeartbeats 2800000 in
theorem band (r : Fin c) (big : 4≤r.val) (u : Fin d → Wide.Base c) (arm : 2≤a)
    (size : r.val+a+1=c) (win : Band r u) : Mixed r u ∨ Ascent.Schedule r a 0 u := by
  obtain ⟨S,ne,top,rg⟩ := win
  rw [show c-1-r.val=a by omega] at rg
  obtain ⟨src,b,l,h⟩ := rg
  by_cases ex : ∃ z, z∉S ∧ Ascent.Permit r a (u z) S.card
  · right
    obtain ⟨x,hx,nx⟩ := ex
    apply splitCost r u a S _ x hx nx
    · exact fun z => Ascent.uniform r big arm size b (by omega) (by omega) _
    intro z hz
    obtain ⟨i,eq,hi⟩ := top z hz
    rw [eq];simp only [Ascent.Permit,Ascent.Upper];split_ifs <;> omega
  left
  apply ends r u (by omega)
  refine ⟨S,ne,top,?_⟩
  intro z
  by_cases g : z∈S
  · obtain ⟨i,eq,t⟩ := top z g
    exact ⟨i,eq,.inr (.inl (by omega))⟩
  have no : ¬Ascent.Permit r a (u z) S.card := fun p => ex ⟨z,g,p⟩
  cases e : u z with
  | inl i =>
    refine ⟨i,rfl,.inl ?_⟩
    by_contra! high
    apply no;rw [e];simp only [Ascent.Permit,Ascent.Upper];split_ifs <;> omega
  | inr w =>
    exfalso;apply no;rw [e];simp only [Ascent.Permit]
    have := card_pos.mpr ne
    omega
#print axioms band

theorem unrestricted (r : Fin c) (u : Fin d → Wide.Base c) (len : r.val+a+1=c)
    (win : Range r.val a 1) (used : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) : Band r u := by
  obtain ⟨z,i,eq,t⟩ := used
  refine ⟨{z},singleton_nonempty _,?_,?_⟩
  · intro y h;rw [mem_singleton.mp h];exact ⟨i,eq,t⟩
  rw [card_singleton,show c-1-r.val=a by omega];exact win
#print axioms unrestricted

end BurrP1.Twin.Spine.Descent
namespace BurrP1.Twin.Spine.Descent
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L a n B : ℕ}

def Free (u : Fin d → Wide.Base c) := ∀ z i, u z=Sum.inl i → i.val+1≠c

-- In the free case move the source into the leaf set, preserving k.
def eligible (r : Fin c) (u : Fin d → Wide.Base c) :=
  Trail.eligible r u ∨ Down r u ∨ Mixed r u ∨ Band r u ∨
  (Free u ∧ (Range r.val (c-2-r.val) 1 ∨
    ∀ z, ∃ i, u z=Sum.inl i ∧ (i.val<r.val ∨ c ≤ i.val+4 ∨ (i=r ∧ c ≤ i.val+6))))

theorem fromBand (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (act : Relay.Active A (c+1+d))
    (r : Fin c) (big : 4≤r.val) (long : r.val+3≤c) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (bd : Band r u) : Trio.FitsHere A r u := by
  let a := c-1-r.val
  have len : r.val+a+1=c := by unfold a;omega
  rcases band r big u (by omega : 2≤a) len bd with g|g
  · exact combine A ori act r big (by omega) u chi g
  exact Ascent.fit A ori r big (by omega) len 0 u chi g
#print axioms fromBand

set_option maxHeartbeats 3000000 in
theorem exactFit (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (act : Relay.Active A (c+1+d))
    (r : Fin c) (big : 3≤r.val) (u : Fin d → Wide.Base c)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (covered : eligible r u) : Trio.FitsHere A r u := by
  by_cases old : Trail.eligible r u
  · exact Trail.exactFit A ori r big u chi old
  have prev : ¬Ascent.eligible r u := fun a => old (.inl (.inl (.inl a)))
  have hr : 7≤r.val := by by_contra! e;exact old (.inl (.inr (.inl (by omega))))
  have long : r.val+4≤c := by by_contra! x;exact prev (.inr (.inl (by omega)))
  rcases covered.resolve_left old with g|g|g|⟨emp,g⟩
  · exact fit A ori act r (by omega) (by omega) u chi g
  · exact combine A ori act r (by omega) (by omega) u chi g
  · exact fromBand A ori act r (by omega) (by omega) u chi g
  apply Notch.crop A r u 0 chi (by omega) _ emp
  intro n eq R h v ch t rel
  have ac : Relay.Active A (n+1+(d+1)) := by rw [show n+1+(d+1)=c+1+d by omega];exact act
  obtain ⟨i,vi,iv⟩ := t
  rcases g with cost|good
  · apply fromBand A ori ac R (by omega) (by omega) v ch
    apply unrestricted R v (a:=c-2-r.val) (by omega) _ ⟨0,i,vi,iv⟩
    rwa [h]
  apply combine A ori ac R (by omega) (by omega) v ch
  apply ends R v (by omega)
  refine ⟨{0},singleton_nonempty _,fun z hz => ⟨i,by rw [mem_singleton.mp hz,vi],iv⟩,?_⟩
  intro z
  rw [card_singleton]
  cases z using Fin.cases with
  | zero => exact ⟨i,vi,.inr (.inl (by omega))⟩
  | succ z =>
    obtain ⟨j,e,l⟩ := good z
    have p := (rel z).trans e
    cases u' : v z.succ with
    | inl k =>
      rw [u'] at p
      have val : k.val=j.val := congrArg Fin.val (Sum.inl.inj p)
      refine ⟨k,rfl,?_⟩
      rcases l with a|b|⟨t,g⟩
      · exact .inl (by omega)
      · exact .inr (.inl (by omega))
      exact .inr (.inr ⟨Fin.ext (by omega),by omega⟩)
    | inr w => rw [u'] at p;contradiction
#print axioms exactFit

-- In particular: a=4 with r≥11, a=5 with r≥15, and one extra edge
-- in each case when the source is free.
theorem all (r : Fin c) (u : Fin d → Wide.Base c) (large : 7≤r.val)
    (len : r.val+a+1=c)
    (arm : a≤3 ∨ (a=4 ∧ 11≤r.val) ∨ (a=5 ∧ 15≤r.val) ∨
      (Free u ∧ ((a=4) ∨ (a=5 ∧ 11≤r.val) ∨ (a=6 ∧ 15≤r.val)))) :
    eligible r u := by
  have old (p : Ascent.eligible r u) : eligible r u := .inl (.inl (.inl (.inl p)))
  by_cases sm : a≤3
  · apply old;unfold Ascent.eligible;omega
  by_cases used : ∃ z i, u z=Sum.inl i ∧ i.val+1=c
  · have no : ¬Free u := by obtain ⟨z,i,t,e⟩ := used;exact fun f => f z i t e
    have win : Range r.val a 1 := by
      rcases arm with e|e|e|⟨f,_⟩
      · contradiction
      · unfold Range;omega
      · unfold Range;omega
      exact False.elim (no f)
    exact .inr (.inr (.inr (.inl (unrestricted r u len win used))))
  have emp : Free u := fun z i e h => used ⟨z,i,e,h⟩
  by_cases t : a=4
  · exact old (.inr (.inr (.inr (.inl ⟨by omega,large,emp⟩))))
  exact .inr (.inr (.inr (.inr ⟨emp,.inl (by unfold Range;omega)⟩)))
#print axioms all

end BurrP1.Twin.Spine.Descent
namespace BurrP1.Twin.Spine.Descent
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L : ℕ}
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
  obtain ⟨E,ori,sub,hch,act⟩ := Relay.critical D hk chi
  rw [sz] at act
  have ch : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [show 2*(c+d)=2*k-2 by omega];exact hch
  obtain ⟨p,w,l,pi,sep,path,branch,li,gl⟩ := exactFit E.Adj ori act r rr u ch covered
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
      ¬ Offset.Shape T → ¬ Offset.Shape (rev T) →
      ¬ Trail.Shape T → ¬ Trail.Shape (rev T) →
      ¬ Shape T → ¬ Shape (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply Trail.reduce
  intro k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj kk ll mm nn oo pp qq rr ss tt uu vv ww xx yy zz s1 s2
  by_cases x : Shape T
  · exact embed D hk chi T x
  by_cases y : Shape (rev T)
  · exact embedDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj kk ll mm nn oo pp qq rr ss tt uu vv ww xx yy zz s1 s2 x y


#print axioms reduce

end BurrP1.Twin.Spine.Descent
namespace BurrP1.Twin.Spine.Descent
open Finset SimpleGraph Wide
open scoped Classical
variable {c d s a : ℕ}

-- A pair of additional values of r. The only requests which can be
-- expensive in both constructions are on the first upper vertex and,
-- at the odd endpoint of the interval for a, the pivot itself.
def Fringe (r a s : ℕ) :=
  2*a≤r+1 ∧ a≤2*s+3 ∧ 3*a≤r+2*s+2 ∧ 4*a≤r+2*s+5

def Hard (r : Fin c) (a s : ℕ) (v : Wide.Base c) :=
  ∃ i, v=Sum.inl i ∧ (i.val=r.val+1 ∨ (i=r ∧ a=2*s+3))

set_option maxHeartbeats 2400000 in
theorem eitherCost (r : Fin c) (len : r.val+a+1=c) (rg : Fringe r.val a s)
    (pos : 0<s) (v : Wide.Base c) (no : ¬Ascent.Permit r a v s) :
    ∃ i, v=Sum.inl i ∧ price r i ≤ s+1 ∧ (¬Hard r a s v → price r i ≤ s) := by
  obtain ⟨src,b,l,h⟩ := rg
  rcases v with i|w
  · refine ⟨i,rfl,?_,?_⟩
    · unfold price;split_ifs <;> omega
    intro nh
    have k : i.val≠r.val+1 := fun t => nh ⟨i,rfl,.inl t⟩
    have p : i=r → a≠2*s+3 := fun u t => nh ⟨i,rfl,.inr ⟨u,t⟩⟩
    simp only [Ascent.Permit,Ascent.Upper] at no
    unfold price
    split_ifs at * <;> omega
  exfalso;apply no;simp only [Ascent.Permit];omega
#print axioms eitherCost

set_option maxHeartbeats 3000000 in
theorem edge (r : Fin c) (big : 4≤r.val) (u : Fin d → Wide.Base c) (arm : 2≤a)
    (size : r.val+a+1=c) (S : Finset (Fin d)) (ne : S.Nonempty)
    (top : ∀ z∈S, ∃ i, u z=Sum.inl i ∧ i.val+1=c)
    (rg : Fringe r.val a S.card) (escape : ∃ z, z∉S ∧ ¬Hard r a S.card (u z)) :
    eligible r u := by
  have pos := card_pos.mpr ne
  obtain ⟨src,b,l,h⟩ := rg
  by_cases ex : ∃ z, z∉S ∧ Ascent.Permit r a (u z) S.card
  · have old (p : Ascent.eligible r u) : eligible r u := .inl (.inl (.inl (.inl p)))
    apply old
    refine .inr (.inr (.inr (.inr ⟨a,arm,size,?_⟩)))
    obtain ⟨x,hx,nx⟩ := ex
    apply splitCost r u a S _ x hx nx
    · exact fun z => Ascent.uniform r big arm size b (by omega) (by omega) _
    intro z hz
    obtain ⟨i,eq,hi⟩ := top z hz
    rw [eq];simp only [Ascent.Permit,Ascent.Upper];split_ifs <;> omega
  have prices (z) : ∃ i, u z=Sum.inl i ∧ price r i ≤ S.card+1 ∧
      (¬Hard r a S.card (u z) → price r i ≤ S.card) := by
    by_cases m : z∈S
    · obtain ⟨i,eq,hi⟩ := top z m
      have p : price r i=0 := by unfold price;split_ifs <;> omega
      exact ⟨i,eq,by omega,fun _ => by omega⟩
    exact eitherCost r size ⟨src,b,l,h⟩ pos (u z) (fun g => ex ⟨z,m,g⟩)
  choose i eq cap cheap using prices
  refine .inr (.inr (.inl ⟨i,eq,?_⟩))
  intro z
  by_cases zero : price r (i z)=0
  · omega
  have sub : S ⊆ univ.filter fun t => price r (i t)<price r (i z) := by
    intro t ht
    obtain ⟨j,g,endp⟩ := top t ht
    have same : i t=j := Sum.inl.inj ((eq t).symm.trans g)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have free : price r j=0 := by unfold price;split_ifs <;> omega
    rw [same,free];omega
  by_cases lo : price r (i z)≤S.card
  · exact lo.trans (card_le_card sub)
  obtain ⟨x,out,good⟩ := escape
  have cost := cheap x good
  have ext := insert_subset (a:=x) (mem_filter.mpr ⟨mem_univ _,by omega⟩) sub
  have := card_le_card ext
  rw [card_insert_of_notMem out] at this
  exact (cap z).trans this
#print axioms edge

-- The remaining pattern has exactly one source request and at least
-- one other request. This is a sufficient condition, not a converse.
def Cluster (r : Fin c) (a : ℕ) (u : Fin d → Wide.Base c) :=
  ∃ x i, u x=Sum.inl i ∧ i.val+1=c ∧ (∃ z, z≠x) ∧ ∀ z, z≠x → Hard r a 1 (u z)

set_option maxHeartbeats 2100000 in
theorem fringe45 (r : Fin c) (u : Fin d → Wide.Base c) (size : r.val+a+1=c)
    (win : (a=4 ∧ 9≤r.val) ∨ (a=5 ∧ 13≤r.val))
    (noncluster : ¬Cluster r a u) : eligible r u := by
  by_cases used : ∃ z i, u z=Sum.inl i ∧ i.val+1=c
  · obtain ⟨x,i,eq,hi⟩ := used
    have src : ∀ z∈({x} : Finset (Fin d)), ∃ j, u z=Sum.inl j ∧ j.val+1=c := by
      intro z h;rw [mem_singleton.mp h];exact ⟨i,eq,hi⟩
    by_cases extra : ∃ z, z≠x
    · apply edge r (by omega) u (by omega : 2≤a) size {x} (singleton_nonempty _) src
      · rw [card_singleton];unfold Fringe;omega
      rw [card_singleton]
      by_contra fail
      apply noncluster
      refine ⟨x,i,eq,hi,extra,?_⟩
      intro z nz
      by_contra bad
      exact fail ⟨z,by simpa using nz,bad⟩
    refine .inr (.inr (.inl (ends r u (by omega) ⟨{x},singleton_nonempty _,src,?_⟩)))
    intro z
    have e : z=x := by by_contra f;exact extra ⟨z,f⟩
    rw [e];exact ⟨i,eq,.inr (.inl (by omega))⟩
  have emp : Free u := fun z i eq hi => used ⟨z,i,eq,hi⟩
  apply all r u (by omega) size
  exact .inr (.inr (.inr ⟨emp,by omega⟩))
#print axioms fringe45

end BurrP1.Twin.Spine.Descent
