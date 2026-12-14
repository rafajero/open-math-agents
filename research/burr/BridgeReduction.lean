import BridgeSwitch
import BridgeMove

/- DualFamily -/
namespace BurrP1.Twin.Spine.Bridge
open Finset SimpleGraph Wide Drift
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c a l t : ℕ}

-- A single expression for the two parities of the fork distance.
def Span (r : ℕ) := if r=2 then 2 else (3*r+1)/2-2

set_option maxHeartbeats 4600000 in
theorem few {r : ℕ} (pos : 3≤r) (pl : 1≤l) (light : 2*l < r)
    (pt : 1≤t) (small : 2*t+2 < r) (en : Span r ≤ a) : Bounds r a l t := by
  unfold Span at en; rw [if_neg (by omega)] at en
  unfold Bounds
  dsimp only
  refine ⟨by omega,pt,by unfold Jump.Room;omega,by omega,?_,1,
    a+l+t+1-(r+1)/2,a+l+t-(r+1)/2,?_⟩
  · intro j h
    refine ⟨1,(r+1)/2+j-1-t,?_⟩
    unfold Clear cost
    omega
  unfold Clear cost
  omega
#print axioms few

theorem noTip (D : Digraph V) (r : Fin c) (pos : 0<r.val)
    (chi : ((2*(c+1+(l+0))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (Relay.target r l 0) := by
  let k := c+1+(l+0)
  let e : Fin k ≃ (Wide.Base c ⊕ (Fin l ⊕ Fin 0)) :=
    (Fintype.equivFinOfCardEq (by simp [Wide.Base,k])).symm
  let T : Digraph (Fin k) := ⟨fun x y => (Relay.target r l 0).Adj (e x) (e y)⟩
  let σ : (Fin l ⊕ Fin 0) ≃ Fin l := Fintype.equivFinOfCardEq (by simp)
  let b := Equiv.sumCongr (Equiv.refl (Wide.Base c)) σ
  have move : ∀ x y, (Relay.target r l 0).Adj x y →
      Wide.Edge r (fun _ : Fin l => Sum.inl r) (b x) (b y) := by
    rintro ((i|i)|(i|i)) ((v|v)|(v|v)) h <;> simp only [Relay.target,Wide.Link] at h <;>
      simp [b,Wide.Edge,Wide.Link,h]
    exact Fin.elim0 i
  have shape : Relay.Point T := ⟨c,l,e.trans b,r,pos,fun x y h => move _ _ h⟩
  obtain ⟨p,pi,pe⟩ := Relay.embedPoint D (by omega) chi T shape
  refine ⟨p ∘ e.symm,pi.comp e.symm.injective,fun x y h => pe _ _ ?_⟩
  simpa [T] using h
#print axioms noTip

theorem uniform (D : Digraph V) (r : Fin c) (pos : 0<r.val) (len : c=r.val+1+a)
    (arm : Span r.val ≤ a)
    (chi : ((2*(c+1+(l+t))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (Relay.target r l t) := by
  by_cases one : r.val=1
  · exact Drift.first D r one l t chi
  have two : 2≤r.val := by omega
  have span := arm
  unfold Span at span; split at span
  · exact Crook.uniform D r pos len (by omega) chi
  by_cases tip : t=0
  · subst t;exact noTip D r pos chi
  by_cases empty : l=0
  · subst l;exact Crook.tipRange D r two len (by left;omega) chi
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
  by_cases medium : r.val ≤ 2*l
  · by_contra miss
    have fit : Jump.Room (r.val-2) a (l+t) := by unfold Jump.Room;omega
    obtain ⟨g,w,R,rr,rank,sep,path,br,wp,wh⟩ := Crook.highSplit D E.Adj ori sub r two len
      (by omega) (by omega) fit (n:=n) rfl budget f ok reach miss
    have gi : Function.Injective (f ∘ g) := by
      intro i k h
      change f (g i)=f (g k) at h
      rw [rank,rank] at h
      exact Fin.ext (by omega)
    have inj := Function.Injective.of_comp gi
    have stock := exactStock E.Adj ori R rr two (a:=a) (d:=l+t) (j:=r.val)
      (by omega) g w f ok gi path (by intro i;rw [rank];omega)
      (by intro i j u;rw [rank,rank];omega) br
    obtain ⟨b,bi,eqb,_,_,pa,ct⟩ := Crook.wideSection E.Adj r R len (by omega)
      (j:=0) rr fit (by unfold n;omega) g inj path (by unfold fee at stock;omega)
    apply miss
    refine Drift.ready D E.Adj ori sub r (g ∘ b) w (inj.comp bi) (fun _ => sep _) pa
      (by rw [Function.comp_apply,eqb];exact br) ?_ ?_
    · obtain ⟨q,_,lo,hq⟩ := ok.safe w wp
      have := card_le_card (show inc E.Adj (pool f q) w ⊆ inc E.Adj univ w from
        filter_subset_filter _ (subset_univ _))
      have := card_sdiff_add_card_inter (inc E.Adj univ w) (univ.image (g ∘ b))
      have := card_le_card (show inc E.Adj univ w ∩ univ.image (g ∘ b) ⊆ univ.image (g ∘ b)
        from inter_subset_right)
      have num : (univ.image (g ∘ b)).card ≤ c := card_image_le.trans (by simp)
      omega
    rw [Function.comp_apply,eqb]
    exact ct.trans (card_le_card (sdiff_subset_sdiff Subset.rfl subset_union_right))
  by_cases many : r.val ≤ 2*t+2
  · exact plenty D E.Adj ori sub r (by omega) len (by omega) (by omega) (by omega)
      many (n:=n) rfl budget f ok reach
  exact pair D r two len (by omega) (few (by omega) (by omega) (by omega) (by omega)
    (by omega) arm) chi
#print axioms uniform
end BurrP1.Twin.Spine.Bridge

/- DualTurn -/
namespace BurrP1.Twin.Spine.Bridge
open Finset SimpleGraph Third
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k : ℕ}

-- Reverse the host before taking the critical core so the bound holds at a sink as well.
theorem receive (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ∃ E : Digraph V, (∀ x y, E.Adj x y → ¬ E.Adj y x) ∧
      (∀ x y, E.Adj x y → D.Adj x y) ∧
      ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber ∧
      ∀ x y, E.Adj x y → 2*k-3 ≤ (inc E.Adj univ y).card + (out E.Adj univ y).card := by
  have same (G : Digraph V) : fromRel (rev G).Adj = fromRel G.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same D] at chi
  obtain ⟨F,ori,sub,ch,act⟩ := Relay.critical (rev D) hk chi
  refine ⟨rev F,fun x y => ori y x,fun x y => sub y x,by rw [same];exact ch,?_⟩
  intro x y e
  rw [Nat.add_comm]
  exact act y x e
#print axioms receive

set_option maxHeartbeats 1800000 in
theorem turn (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (hc : 2<c) (p : Fin c → V) (w : V) (pi : Function.Injective p)
    (sep : ∀ i, p i ≠ w) (path : ∀ i j, i.val+1=j.val → A (p j) (p i))
    (branch : ∀ i : Fin c, i.val=2 → A (p i) w)
    (full : ∀ i, d ≤ (inc A univ (p i) \ insert w (univ.image p)).card)
    (deg : 2*(c+1+d)-3 ≤ (inc A univ w).card + (out A univ w).card) :
    ∃ (g : Fin c → V) (v : V), Function.Injective g ∧ (∀ i, g i ≠ v) ∧
      (∀ i j, i.val+1=j.val → A (g j) (g i)) ∧
      (∀ i : Fin c, i.val=2 → A (g i) v) ∧
      d ≤ (inc A univ v \ insert v (univ.image g)).card := by
  by_cases enough : d ≤ (inc A univ w \ univ.image p).card
  · refine ⟨p,w,pi,sep,path,branch,enough.trans (card_le_card ?_)⟩
    intro x hx
    obtain ⟨h,f⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨h,fun a => ?_⟩
    rcases mem_insert.mp a with rfl|h'
    · exact ori _ _ (mem_filter.mp h).2 (mem_filter.mp h).2
    exact f h'
  let b : Fin c := ⟨1,by omega⟩
  obtain ⟨S,good,sz⟩ := exists_subset_card_eq (full b)
  let I := (univ : Finset (Fin c)).erase ⟨0,by omega⟩
  have num : I.card=c-1 := by simp [I]
  have bd : (I.image p ∪ S).card ≤ c-1+d :=
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans num.le) sz.le)
  have h := card_sdiff_add_card_inter (inc A univ w) (univ.image p)
  have lim : (inc A univ w ∩ univ.image p).card ≤ c :=
    (card_le_card inter_subset_right).trans (card_image_le.trans (by simp))
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
    (s:=I.image p ∪ S) (t:=out A univ w) (by omega)
  have edge := (mem_filter.mp hz).2
  have zw : z ≠ w := by intro e;subst z;exact ori _ _ edge edge
  have zp (i : Fin c) (hi : 0 < i.val) : z ≠ p i := by
    intro e
    apply nz
    exact mem_union_left _ (mem_image.mpr ⟨i,mem_erase.mpr ⟨by intro t;have u := congrArg Fin.val t;exact hi.ne' u,mem_univ _⟩,e.symm⟩)
  let g := fun i : Fin c => if i.val=0 then z else if i.val=1 then w else p i
  refine ⟨g,p b,?_,?_,?_,?_,?_⟩
  · intro i j eq
    unfold g at eq
    split_ifs at eq <;> first | omega | exact pi eq | exact (zw eq).elim |
      exact (zw eq.symm).elim | exact (zp _ (by omega) eq).elim |
      exact (zp _ (by omega) eq.symm).elim | exact (sep _ eq).elim | exact (sep _ eq.symm).elim
  · intro i
    unfold g
    split_ifs
    · exact zp b (by change 0 < 1;omega)
    · exact (sep b).symm
    intro e
    have := pi e
    have u : i.val = 1 := congrArg Fin.val this;omega
  · intro i j hj
    unfold g
    split_ifs <;> first | omega | exact edge | exact branch _ (by omega) | exact path _ _ hj
  · intro i hi
    simp only [g,hi,show ¬(2:ℕ)=0 by decide,show ¬(2:ℕ)=1 by decide,↓reduceIte]
    exact path b i hi.symm
  rw [← sz]
  apply card_le_card
  intro x hx
  obtain ⟨u,v⟩ := mem_sdiff.mp (good hx)
  refine mem_sdiff.mpr ⟨u,fun bad => ?_⟩
  rcases mem_insert.mp bad with e|e
  · exact v (mem_insert_of_mem (mem_image.mpr ⟨b,mem_univ _,e.symm⟩))
  obtain ⟨i,_,eq⟩ := mem_image.mp e
  unfold g at eq
  split_ifs at eq
  · exact nz (mem_union_right _ (eq.symm ▸ hx))
  · exact v (mem_insert.mpr (.inl eq.symm))
  exact v (mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,eq⟩))
#print axioms turn
end BurrP1.Twin.Spine.Bridge

/- DualSecond -/
namespace BurrP1.Twin.Spine.Bridge
open Third Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k : ℕ}
def Second (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Third.Base c ⊕ Fin d), ∃ u : Fin d → Third.Base c,
    2 < c ∧ ∀ x y, T.Adj x y → Third.Edge u (e x) (e y)

set_option maxHeartbeats 1000000 in
theorem second (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Second T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,hc,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Third.Base] using Fintype.card_congr e
  by_cases other : ∃ z, u z ≠ Third.tip c
  · exact Third.embed D hk chi T ⟨c,d,e,u,hc,fun _ _ => other,arcs⟩
  push Not at other
  obtain ⟨E,ori,sub,high,deg⟩ := receive D hk chi
  let m := c+d-2
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [show 2*(m+1)+2 = 2*k-2 by unfold m;omega];exact high
  obtain ⟨q,v,qi,ns,pa,br,full,_⟩ := splitPair E.Adj ori hc (by unfold m;omega) ch
  rw [sz] at deg
  obtain ⟨p,w,pi,sep,path,branch,stock⟩ := turn E.Adj ori hc q v qi ns pa br (d:=d)
    (fun i => by have := full i;unfold m at this;omega) (deg _ _ (br ⟨2,hc⟩ rfl))
  let B := insert w (univ.image p)
  let g : Third.Base c → V := Sum.elim p (fun _ => w)
  have gi : Function.Injective g :=
    Thirteen.joinInj pi (fun _ _ _ => Subsingleton.elim _ _) (fun i _ => sep i)
  have gb (x) : g x ∈ B := by
    rcases x with i|z
    · exact mem_insert_of_mem (mem_image_of_mem p (mem_univ i))
    exact mem_insert_self _ _
  have ge : ∀ x y, Third.Link x y → E.Adj (g x) (g y) := by
    rintro (j|j) (i|i) a <;> simp only [Third.Link] at a
    · exact path i j a
    exact branch _ a
  obtain ⟨l,li,gl⟩ := Drift.select _ stock
  let f := Sum.elim g l
  have dis (x z) : g x ≠ l z := fun h =>
    (mem_sdiff.mp (gl z)).2 (h ▸ (show g x ∈ B from gb _))
  have copy : ∀ x y, Third.Edge u x y → E.Adj (f x) (f y) := by
    rintro (i|z) (j|v) h <;> simp only [Third.Edge] at h
    · exact ge _ _ h
    subst j
    rw [other z]
    exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
  exact ⟨f ∘ e,(Thirteen.joinInj gi li dis).comp e.injective,
    fun x y a => sub _ _ (copy _ _ (arcs x y a))⟩
#print axioms second
end BurrP1.Twin.Spine.Bridge

/- DualFinal -/
namespace BurrP1.Twin.Spine.Bridge
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {k : ℕ}

def Case (r a l t : ℕ) :=
  Span r ≤ a ∨ (2≤r ∧ 1≤l ∧ Bounds r a l t) ∨ t=0

def Shape (T : Digraph (Fin k)) :=
  ∃ c a l t : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ (Fin l ⊕ Fin t)), ∃ r : Fin c,
    c=r.val+1+a ∧ 0<r.val ∧ Case r.val a l t ∧
    ∀ x y, T.Adj x y → (Relay.target r l t).Adj (e x) (e y)

theorem combine (D : Digraph V) {c l a t : ℕ} (r : Fin c)
    (pos : 0<r.val) (len : c=r.val+1+a) (fit : Case r.val a l t)
    (chi : ((2*(c+1+(l+t))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D (Relay.target r l t) := by
  rcases fit with arm|⟨two,pl,u⟩|rfl
  · exact uniform D r pos len arm chi
  · exact pair D r two len pl u chi
  exact noTip D r pos chi
#print axioms combine

theorem embedPair (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape T) : ContainsSubdigraph D T := by
  obtain ⟨c,a,l,t,e,r,len,pos,fit,arcs⟩ := shape
  have sz : k=c+1+(l+t) := by simpa [Wide.Base] using Fintype.card_congr e
  have high : ((2*(c+1+(l+t))-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber := by
    rwa [← sz]
  obtain ⟨g,gi,ge⟩ := combine D r pos len fit high
  exact ⟨g ∘ e,gi.comp e.injective,fun _ _ h => ge _ _ (arcs _ _ h)⟩
#print axioms embedPair

def Covered (T : Digraph (Fin k)) := Shape T ∨ Second T

theorem embed (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Covered T) : ContainsSubdigraph D T :=
  shape.elim (embedPair D chi T) (second D hk chi T)
#print axioms embed

theorem embedDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Covered (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := embed (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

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
      ¬ Covered T → ¬ Covered (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply Crook.reduce
  intro k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj kk ll
  by_cases x : Covered T
  · exact embed D hk chi T x
  by_cases y : Covered (rev T)
  · exact embedDual D hk chi T y
  exact @rest k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj kk ll x y


#print axioms reduce
end BurrP1.Twin.Spine.Bridge
