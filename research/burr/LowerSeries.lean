import DriftHall

/- LowerRank -/
namespace BurrP1.Twin.Spine.Lower
open Finset SimpleGraph Wide
open scoped Classical
variable {V : Type} [Fintype V] {c d k m s L a : ℕ}

-- Keep L upper edges available. Protect only the nearest a from the tip.
-- The spare tip may have rank zero. Hence no lower vertex above rank r
-- can have more than r+1+a outgoing arcs at a minimum-rank pivot.
def Candidate (a : ℕ) (A : V → V → Prop) (f : V → ℕ) (r : Fin c) (v : V) : Prop :=
  f v ≤ 2*r.val ∧ ∃ (p : Fin c → V) (w : V), p r=v ∧ (∀ i, f (p i) ≤ r.val+i.val) ∧
    (∀ j, 0 < f (p j)) ∧ (∀ i j : Fin c, i.val < j.val → f (p i) < f (p j)) ∧
    (∀ j, j.val ≤ r.val+a → p j ≠ w) ∧ (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A v w

set_option maxHeartbeats 1600000 in
theorem switch (A : V → V → Prop) {f : V → ℕ} (ok : Wide.Good A f)
    (r : Fin c) (len : c=r.val+1+L) (p : Fin c → V)
    (mono : ∀ i j : Fin c, i.val < j.val → f (p i) < f (p j))
    (path : ∀ i j, i.val+1=j.val → A (p j) (p i)) (lim : f (p r) ≤ 2*r.val)
    (ceil : ∀ i, f (p i) ≤ r.val+i.val)
    (j : Fin c) (early : j.val < r.val) (enough : r.val < f (p j))
    (usable : ∀ z : Fin c → V,
      (∀ i, i.val ≤ r.val → f (z i) ≤ f (p j)) →
      (∀ i, r.val ≤ i.val → ∃ k, k.val=j.val+(i.val-r.val) ∧ z i=p k) →
      ∃ y, A (p j) y ∧ ∀ i, i.val ≤ r.val+a → z i ≠ y) :
    Candidate a A f r (p j) := by
  have valid : Valid (Thirteen.flip A) univ (fun _ => 0) 0 f := by
    intro z a
    refine ⟨mem_univ _,by omega,fun b => ?_⟩
    obtain ⟨v,g,k⟩ := (ok z b).1
    exact ⟨v,g,by omega⟩
  obtain ⟨q,qx,qr,qe⟩ := traceRank _ _ _ _ valid (f (p j)-1) (p j) (by omega)
  let u (i : Fin c) : Fin c := ⟨j.val+(i.val-r.val),by omega⟩
  let z := fun i : Fin c =>
    if i.val ≤ r.val then q (f (p j)-1-r.val+i.val) else p (u i)
  have low (i : Fin c) (a : i.val ≤ r.val) :
      f (z i)=f (p j)-1-r.val+i.val+1 := by
    unfold z;rw [if_pos a,qr _ (by omega)]
  have high (i : Fin c) (a : r.val ≤ i.val) : z i=p (u i) := by
    unfold z
    split
    · rw [show f (p j)-1-r.val+i.val=f (p j)-1 by omega,qx,
        show u i=j by apply Fin.ext;dsimp [u];omega]
    rfl
  have up := mono j r (by omega)
  have mid (i : Fin c) (a : r.val < i.val) : f (p j) < f (z i) := by
    rw [high i a.le]
    exact mono _ _ (by dsimp [u];omega)
  obtain ⟨y,edge,sep⟩ := usable z (fun i hi => by rw [low i hi];omega)
    (fun i hi => ⟨u i,rfl,high i hi⟩)
  refine ⟨by omega,z,y,?_,?_,?_,?_,sep,?_,edge⟩
  · rw [high r le_rfl,show u r=j by apply Fin.ext;dsimp [u];omega]
  · intro i
    by_cases h : i.val ≤ r.val
    · rw [low i h];have := ceil j;omega
    rw [high i (by omega)];exact (ceil (u i)).trans (by dsimp [u];omega)
  · intro i
    by_cases b : i.val ≤ r.val
    · rw [low i b];omega
    have := mid i (by omega);omega
  · intro i k lt
    by_cases b : k.val ≤ r.val
    · rw [low k b,low i (by omega)];omega
    by_cases a : i.val ≤ r.val
    · rw [low i a];have := mid k (by omega);omega
    rw [high i (by omega),high k (by omega)]
    exact mono _ _ (by dsimp [u];omega)
  intro i k eq
  by_cases b : k.val ≤ r.val
  · unfold z
    rw [if_pos b,if_pos (by omega),← eq,← Nat.add_assoc]
    exact qe _ (by omega)
  rw [high k (by omega),high i (by omega)]
  exact path _ _ (by dsimp [u];omega)

set_option maxHeartbeats 2000000 in
theorem ranked (A : V → V → Prop) [DecidableRel A]
    (r : Fin c) (len : c=r.val+1+L) (pos : 0 < r.val) (a : ℕ)
    (f : V → ℕ) (ok : Wide.Stage A m s f) (reach : ∃ v, c+r.val-1 ≤ f v) :
    ∃ (p : Fin c → V) (w : V), Function.Injective p ∧ (∀ j, j.val ≤ r.val+a → p j ≠ w) ∧
      (∀ i j, i.val+1=j.val → A (p j) (p i)) ∧ A (p r) w ∧
      (∀ i, f (p i) ≤ r.val+i.val) ∧ (∀ i, 0 < f (p i)) ∧
      (∀ i j : Fin c, i.val < j.val → f (p i) < f (p j)) ∧
      Function.Injective (f ∘ p) ∧
      (∀ j K, j.val < r.val → j.val+a<K.val → A (p j) (p K) → f (p j) ≤ r.val) ∧
      ∀ j, j.val < r.val → r.val < f (p j) → (out A univ (p j)).card ≤ r.val+1+a := by
  let S := univ.filter (Candidate a A f r)
  have ex : S.Nonempty := by
    obtain ⟨p,w,_,sep,path,br,bd,_,_,mono,_⟩ := Jump.forkTrace A ok.path r pos reach
    exact ⟨p r,mem_filter.mpr ⟨mem_univ _,(bd r).2.1.trans (by omega),p,w,rfl,
      fun i => (bd i).2.1.trans (by omega),fun j => (bd j).1,mono,(fun j _ => sep j),path,br⟩⟩
  obtain ⟨x,hx,mn⟩ := S.exists_min_image f ex
  obtain ⟨top,p,w,eq,ceil,positive,mono,sep,path,branch⟩ := (mem_filter.mp hx).2
  subst x
  have pi : Function.Injective (f ∘ p) := by
    intro i j h
    change f (p i)=f (p j) at h
    rcases lt_trichotomy i.val j.val with b|b|b
    · exact False.elim ((mono i j b).ne h)
    · exact Fin.ext b
    exact False.elim ((mono j i b).ne h.symm)
  refine ⟨p,w,Function.Injective.of_comp pi,sep,path,branch,ceil,positive,mono,pi,?_,?_⟩
  · intro j K early far e
    by_contra! no
    have hit : p j ∈ S := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,switch A ok.path r len p mono path top ceil j early no ?_⟩
      intro z low high
      refine ⟨p K,e,?_⟩
      intro i kept eq
      by_cases b : i.val ≤ r.val
      · have l := low i b
        rw [eq] at l
        exact (mono j K (by omega)).not_ge l
      obtain ⟨k,v,sk⟩ := high i (by omega)
      rw [sk] at eq
      exact (mono k K (by omega)).ne (congrArg f eq)
    exact (mono j r (by omega)).not_ge (mn _ hit)
  intro j early big
  by_contra! no
  have hit : p j ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,switch A ok.path r len p mono path top ceil j early big ?_⟩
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
#print axioms switch
#print axioms ranked
end BurrP1.Twin.Spine.Lower

/- LowerTrack -/
namespace BurrP1.Twin.Spine.Lower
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
      Function.Injective (f ∘ p) ∧
      (∀ j K, j.val+a<K.val → A (p j) (p K) → f (p j) ≤ r.val) ∧
      (∀ j, j.val < r.val → r.val < f (p j) → (out A univ (p j)).card ≤ c) ∧
      (0 < a → A (q 0) (p r)) ∧
      (∀ i, i+1 < 2*a+2*d → A (q (i+1)) (q i)) ∧
      (∀ i < 2*a+2*d, q i ∉ Arm.prefixSet r p) ∧
      (∀ i j, i < 2*a+2*d → j < 2*a+2*d → q i=q j → i=j) := by
  let R : Fin n := ⟨r.val,by omega⟩
  obtain ⟨g,w,gi,sep,path,br,ceil,positive,mono,pi,back,thin⟩ :=
    ranked A R long pos a f ok reach
  let h := fun i : Fin c => (⟨i.val,by omega⟩ : Fin n)
  let Q (v : ℕ) : Fin n := if k : r.val+1+v<n then ⟨r.val+1+v,k⟩ else R
  have qv (v : ℕ) (l : v < 2*a+2*d) : (Q v).val=r.val+1+v := by
    have b : r.val+1+v<n := by omega
    simp [Q,b]
  have hi : Function.Injective h := fun _ _ e => Fin.ext (congrArg (@Fin.val n) e)
  refine ⟨g ∘ h,w,g ∘ Q,gi.comp hi,fun j => sep _ (by change j.val ≤ r.val+a;omega),
    fun i j t => path _ _ t,br,fun i => ceil (h i),fun i => positive (h i),
    fun i j e => mono (h i) (h j) e,pi.comp hi,?_,?_,?_,?_,?_,?_⟩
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
end BurrP1.Twin.Spine.Lower

/- LowerSlots -/
namespace BurrP1.Twin.Spine.Lower
open Finset SimpleGraph Wide
open scoped Classical
variable {V : Type} [Fintype V] {c d a m s : ℕ}

-- At ranks above r, the minimal pivot caps the outdegree and hence forces
-- enough global indegree for all d requests, even with a replacement tip.
theorem high (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (act : Relay.Active A (c+1+d)) (P : Fin c → V) (y : V) (j : Fin c)
    (thin : (out A univ (P j)).card ≤ c) (arc : ∃ z, A (P j) z) :
    d ≤ (inc A univ (P j) \ insert y (univ.image P)).card := by
  obtain ⟨z,e⟩ := arc
  have total := act _ _ e
  let B := insert y (univ.image P)
  let I := inc A univ (P j)
  have size : B.card ≤ c+1 := (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (by simp : (univ : Finset (Fin c)).card ≤ c)) _)
  have mem : P j ∈ B := mem_insert_of_mem (mem_image_of_mem P (mem_univ j))
  have sub : I ∩ B ⊆ B.erase (P j) := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    have edge := (mem_filter.mp a).2
    exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ edge edge,b⟩
  have u := card_le_card sub
  have v := card_erase_add_one mem
  have diff := card_sdiff_add_card_inter I B
  change 2*(c+1+d)-3 ≤ I.card+_ at total
  change d ≤ (I \ B).card
  omega
#print axioms high

-- At a low rank, only the prefix through j matters. Its maximum rank is
-- at most r, so the doubled loss here is r-j rather than r.
set_option maxHeartbeats 1800000 in
theorem onPrefix (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r j : Fin c) (len : c=j.val+1+a) (jl : j.val < r.val) (hi : 2 ≤ j.val)
    (budget : c+d=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (p : Fin c → V) (bound : f (p j) ≤ r.val) (positive : ∀ i, 0 < f (p i))
    (mono : ∀ i j : Fin c, i.val < j.val → f (p i) < f (p j))
    (path : ∀ i j, i.val+1=j.val → A (p j) (p i)) (pi : Function.Injective (f ∘ p))
    (P : Fin c → V) (y : V) (agree : ∀ k, k.val ≤ j.val → P k=p k) :
    2*d ≤ 2*(inc A univ (P j) \ insert y (univ.image P)).card+(r.val-j.val) := by
  let h := fun v : Fin (j.val+1) => (⟨v.val,by omega⟩ : Fin c)
  let u := p ∘ h
  have ui : Function.Injective (f ∘ u) := pi.comp (show Function.Injective h from
    fun _ _ e => Fin.ext (congrArg (@Fin.val c) e))
  have fit (v : Fin (j.val+1)) : 0 < f (u v) ∧ f (u v) ≤ j.val+1+(r.val-j.val)-1 := by
    refine ⟨positive _,?_⟩
    have small : f (u v) ≤ f (p j) := by
      by_cases eq : h v=j
      · simp [u,eq]
      have ne : (h v).val ≠ j.val := fun e => eq (Fin.ext e)
      exact (mono (h v) j (by dsimp [h] at ne ⊢;omega)).le
    omega
  let i : Fin c := ⟨j.val-1,by omega⟩
  let z : Fin c := ⟨j.val-2,by omega⟩
  have Y : i.val+1=j.val := by dsimp [i];omega
  have Z : z.val+1=i.val := by dsimp [z,i];omega
  have incl (v : Fin c) (b : v.val ≤ j.val) : p v ∈ univ.image u :=
    mem_image.mpr ⟨⟨v.val,by omega⟩,mem_univ _,rfl⟩
  have full := (Jump.inside A ori f ok.safe u ui fit (p j) (p i) (p z) y
    (incl j le_rfl) (incl i (by omega)) (incl z (by omega)) (path _ _ Y)
    (mono z i (by omega)) (mono i j (by omega)) (a:=a) (d:=d) (by omega)).1
  let D := univ.filter fun v : Fin c => j.val < v.val
  have dc : D.image Fin.val ⊆ Ico (j.val+1) c := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    exact mem_Ico.mpr ⟨(mem_filter.mp hk).2,k.isLt⟩
  have ct := card_le_card dc
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at ct
  have cd : (D.image P).card ≤ D.card := card_image_le
  rw [agree j le_rfl]
  have sub : inc A univ (p j) \ insert y (univ.image u) ⊆
      (inc A univ (p j) \ insert y (univ.image P)) ∪ D.image P := by
    intro v hv
    obtain ⟨g,b⟩ := mem_sdiff.mp hv
    by_cases t : v ∈ insert y (univ.image P)
    · rcases mem_insert.mp t with e|e
      · exact False.elim (b (mem_insert.mpr (.inl e)))
      obtain ⟨k,hk,rfl⟩ := mem_image.mp e
      by_cases l : k.val ≤ j.val
      · rw [agree k l] at b
        exact False.elim (b (mem_insert_of_mem (incl k l)))
      exact mem_union_right _ (mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,by omega⟩,rfl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨g,t⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  omega
#print axioms onPrefix
end BurrP1.Twin.Spine.Lower

/- LowerLists -/
namespace BurrP1.Twin.Spine.Lower
open Finset SimpleGraph Wide
open scoped Classical
variable {V : Type} [Fintype V] {c d a m s : ℕ}

def weight (r j : Fin c) : ℕ :=
  if j=r then 0 else if j.val=0 then r.val+2 else
  if j.val=1 then r.val else r.val-j.val

-- The source case a=0 needs no upper interval. The switch inequality with
-- a one-edge exclusion gives the fork its full d places directly.
set_option maxHeartbeats 1800000 in
theorem choose (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (act : Relay.Active A (c+1+d)) (r : Fin c) (pos : 0<r.val) (len : c=r.val+1+a)
    (budget : c+d=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (p : Fin c → V) (q : ℕ → V) (w : V) (injp : Function.Injective p)
    (sep : ∀ j, p j ≠ w) (br : A (p r) w)
    (path : ∀ j k, j.val+1=k.val → A (p k) (p j))
    (ceil : ∀ i, f (p i) ≤ r.val+i.val) (positive : ∀ i, 0 < f (p i))
    (mono : ∀ i j : Fin c, i.val < j.val → f (p i) < f (p j))
    (pi : Function.Injective (f ∘ p))
    (back : ∀ j K, j.val+a<K.val → A (p j) (p K) → f (p j) ≤ r.val)
    (start : 0 < a → A (q 0) (p r))
    (chain : ∀ i, i+1 < 2*a+2*d → A (q (i+1)) (q i))
    (free : ∀ i < 2*a+2*d, q i ∉ Arm.prefixSet r p)
    (injq : ∀ i j, i < 2*a+2*d → j < 2*a+2*d → q i=q j → i=j) :
    ∃ (P : Fin c → V) (y : V), Function.Injective P ∧ (∀ j, P j ≠ y) ∧
      (∀ j k, j.val+1=k.val → A (P k) (P j)) ∧ A (P r) y ∧
      (∀ j, j.val ≤ r.val → P j=p j) ∧ d ≤ (inc A univ (P r) \ insert y (univ.image P)).card := by
  by_cases arm : 0<a
  · have cnt := Arm.interior A ori r r pos arm f ok p ceil positive mono path pi back
    exact Relay.move A ori act r len arm p q w injp sep br path start chain free injq (by omega)
  have cnt := Arm.interior A ori r r pos (L:=1) (by omega) f ok p ceil positive mono path pi
    (fun j k e => back _ _ (by omega))
  refine ⟨p,w,injp,sep,path,br,fun _ _ => rfl,?_⟩
  have slots : d ≤ (inc A univ (p r) \ Arm.prefixSet r p).card := by omega
  apply slots.trans
  apply card_le_card
  intro x hx
  obtain ⟨mem,off⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨mem,?_⟩
  intro hk
  rcases mem_insert.mp hk with e|h
  · subst x;exact ori _ _ br (mem_filter.mp mem).2
  obtain ⟨i,_,eq⟩ := mem_image.mp h
  exact off (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,eq⟩)
#print axioms choose

set_option maxHeartbeats 2500000 in
theorem lists (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (act : Relay.Active A (c+1+d)) (r : Fin c) (pos : 0<r.val)
    (budget : c+d=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (reach : ∃ v, 2*m+2 ≤ f v) :
    ∃ (P : Fin c → V) (y : V), Function.Injective P ∧ (∀ j, P j ≠ y) ∧
      (∀ j k, j.val+1=k.val → A (P k) (P j)) ∧ A (P r) y ∧
      ∀ j, j.val ≤ r.val → 2*d ≤
        2*(inc A univ (P j) \ insert y (univ.image P)).card+weight r j := by
  let a := c-(r.val+1)
  have len : c=r.val+1+a := by unfold a;omega
  let n := r.val+1+(2*a+2*d)
  rw [show 2*m+2=n+r.val-1 by unfold n;omega] at reach
  obtain ⟨p,w,q,injp,sep,path,br,ceil,positive,mono,pi,back,thin,start,chain,free,injq⟩ :=
    track A r pos len (n:=n) (d:=d) rfl f ok reach
  obtain ⟨P,y,gi,ne,e,branch,agree,all⟩ :=
    choose A ori act r pos len budget f ok p q w injp sep br path
      ceil positive mono pi back start chain free injq
  refine ⟨P,y,gi,ne,e,branch,?_⟩
  intro j jl
  by_cases piv : j=r
  · subst j;omega
  have early : j.val < r.val := lt_of_le_of_ne jl (fun u => piv (Fin.ext u))
  by_cases big : r.val < f (p j)
  · obtain ⟨z,arc,_⟩ := (ok.path (p j) (by omega)).1
    have slots := high A ori act P y j (by rw [agree _ jl];exact thin j early big)
      (by rw [agree _ jl];exact ⟨z,arc⟩)
    omega
  have small : f (p j) ≤ r.val := by omega
  unfold weight
  rw [if_neg piv]
  by_cases sm : j.val ≤ 1
  · have h := Relay.low A ori f ok.safe budget P y j e
      (by rw [agree j jl];exact positive _) (a:=r.val-j.val)
      (by rw [agree j jl];omega) sm
    split_ifs at * <;> omega
  rw [if_neg (by omega),if_neg (by omega)]
  exact onPrefix A ori r j (a:=c-(j.val+1)) (by omega) early (by omega) budget f ok p small
    positive mono path pi P y (fun i b => agree i (b.trans jl))
#print axioms lists
end BurrP1.Twin.Spine.Lower

/- LowerHall -/
namespace BurrP1.Twin.Spine.Lower
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k : ℕ}

def Schedule (r : Fin c) (u : Fin d → Fin c) : Prop :=
  ∀ z, 2*(univ.filter (fun v => weight r (u z) ≤ weight r (u v))).card +
    weight r (u z) ≤ 2*d+1

def Mixed (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ u : Fin d → Fin c, ∃ r : Fin c,
    0 < r.val ∧ (∀ z, (u z).val ≤ r.val) ∧ Schedule r u ∧
    ∀ x y, T.Adj x y → Wide.Edge r (fun z => Sum.inl (u z)) (e x) (e y)


-- Any number of leaves may enter either of the last two positions
-- at the fork. Every s such leaves also protect 2s more positions.
theorem close (r : Fin c) (u : Fin d → Fin c)
    (fit : ∀ z, 2 ≤ (u z).val ∧ (u z).val ≤ r.val ∧
      r.val ≤ (u z).val + 2*(univ.filter fun v => r.val ≤ (u v).val+1).card + 1) :
    Schedule r u := by
  let S := univ.filter fun v => r.val ≤ (u v).val+1
  have sm (v) (hv : v ∈ S) : weight r (u v) ≤ 1 := by
    have := (mem_filter.mp hv).2
    have low := (fit v).1
    unfold weight;split_ifs <;> omega
  intro z
  let C := univ.filter fun v => weight r (u z) ≤ weight r (u v)
  change 2*C.card+weight r (u z) ≤ 2*d+1
  have ub : C.card ≤ d := by simpa using card_le_univ C
  by_cases low : weight r (u z) ≤ 1
  · omega
  have dis : Disjoint C S := by
    apply Finset.disjoint_left.mpr
    intro t a b
    have cmp := (mem_filter.mp a).2
    have := sm t b
    omega
  have both := card_le_univ (C ∪ S)
  rw [card_union_of_disjoint dis,Fintype.card_fin] at both
  obtain ⟨hi,_,bound⟩ := fit z
  change r.val ≤ (u z).val+2*S.card+1 at bound
  unfold weight;split_ifs <;> omega
#print axioms close

theorem adjacent (r : Fin c) (u : Fin d → Fin c) (pos : 3 ≤ r.val)
    (fit : ∀ z, (u z).val ≤ r.val ∧ r.val ≤ (u z).val+1) :
    Schedule r u := by
  apply close
  intro z
  have := fit z
  omega
#print axioms adjacent

set_option maxHeartbeats 1700000 in
theorem embedMixed (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Mixed T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,r,pos,lower,count,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,hch,act⟩ := Relay.critical D hk chi
  rw [sz] at act
  let m := c+d-2
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [show 2*(m+1)+2 = 2*k-2 by unfold m;omega];exact hch
  obtain ⟨s,F,ok,reach⟩ := longFork E.Adj ori (c:=2*m+2) (by omega) le_rfl ch
  obtain ⟨p,w,pi,sep,path,branch,free⟩ :=
    lists E.Adj ori act r pos (by unfold m;omega) F ok reach
  let B := insert w (univ.image p)
  let g : Wide.Base c → V := Sum.elim p (fun _ => w)
  have gi : Function.Injective g :=
    Thirteen.joinInj pi (fun _ _ _ => Subsingleton.elim _ _) (fun i _ => sep i)
  have gb (x) : g x ∈ B := by
    rcases x with j|t
    · exact mem_insert_of_mem (mem_image_of_mem p (mem_univ j))
    exact mem_insert_self _ _
  have ge : ∀ x y, Wide.Link r x y → E.Adj (g x) (g y) := by
    rintro (j|j) (i|i) a <;> simp only [Wide.Link] at a
    · exact path i j a
    subst j;exact branch
  let L := fun z => inc E.Adj univ (p (u z)) \ B
  have hall (J : Finset (Fin d)) : J.card ≤ (J.biUnion L).card := by
    have get (z) (hz : z ∈ J) := card_le_card (show L z ⊆ J.biUnion L from
      fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩)
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz,mn⟩ := J.exists_min_image (fun t => weight r (u t)) ne
      have lim := card_le_card (show J ⊆ univ.filter (fun v => weight r (u z) ≤ weight r (u v)) from
        fun t ht => mem_filter.mpr ⟨mem_univ _,mn t ht⟩)
      have slots : 2*d ≤ 2*(L z).card+weight r (u z) := free (u z) (lower z)
      have := count z
      have := get z hz
      omega
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨l,li,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let f := Sum.elim g l
  have dis (x z) : g x ≠ l z := fun a => (mem_sdiff.mp (gl z)).2 (a ▸ gb x)
  have copy : ∀ x y, Wide.Edge r (fun z => Sum.inl (u z)) x y → E.Adj (f x) (f y) := by
    rintro (i|z) (j|v) a <;> simp only [Wide.Edge] at a
    · exact ge _ _ a
    subst j;exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
  exact ⟨f ∘ e,(Thirteen.joinInj gi li dis).comp e.injective,
    fun x y a => sub _ _ (copy _ _ (arcs x y a))⟩

theorem embedMixedDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Mixed (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := embedMixed (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

#print axioms embedMixed
#print axioms embedMixedDual
end BurrP1.Twin.Spine.Lower
