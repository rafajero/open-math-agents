import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.SDiff

/-!
# Oppositely oriented leaf pairs over a fixed embedding

Rafael Jerônimo de Lima e Silva with Codex. Fix the image of the exterior.
The ambient type may be restricted to the unused vertices. X and Y are
the possible parents with all exterior incidences already checked.
The two parents have no constraint between them. The missing arcs are
x → u and v → y. No minimality assumption is required.
-/
namespace SignedInterface

variable {V : Type*} {A : V → V → Prop} {X Y : V → Prop}

/-- Two genuinely different active parent images. -/
def Rich (A : V → V → Prop) (X : V → Prop) : Prop :=
  ∃ x z u v, X x ∧ A x u ∧ X z ∧ A z v ∧ x ≠ z

def Fits (A : V → V → Prop) (X Y : V → Prop) : Prop :=
  ∃ x u y v, X x ∧ A x u ∧ Y y ∧ A v y ∧ x ≠ y ∧ x ≠ v ∧ u ≠ y ∧ u ≠ v

def Hub (A : V → V → Prop) (X : V → Prop) (w : V) : Prop :=
  ∀ ⦃x u⦄, X x → A x u → x = w ∨ u = w

def Wide (A : V → V → Prop) (x : V) : Prop :=
  ∀ a b, ∃ z, A x z ∧ z ≠ a ∧ z ≠ b

def Spread (A : V → V → Prop) (X Y : V → Prop) : Prop :=
  ∀ ⦃x⦄, X x → Y x → Wide A x ∨ Wide (flip A) x

private theorem reverseFail (h : ¬ Fits A X Y) : ¬ Fits (flip A) Y X := by
  rintro ⟨y,v,x,u,hy,hv,hx,hu,a,b,c,d⟩
  exact h ⟨x,u,y,v,hx,hu,hy,hv,a.symm,c.symm,b.symm,d.symm⟩

private theorem meet (h : ¬ Fits A X Y) {x u y v : V}
    (a : X x) (b : A x u) (c : Y y) (d : A v y) :
    x = y ∨ x = v ∨ u = y ∨ u = v := by
  by_contra! e
  exact h ⟨x,u,y,v,a,b,c,d,e.1,e.2.1,e.2.2.1,e.2.2.2⟩

private theorem forces (h : ¬ Fits A X Y) {x : V} (a : X x) (b : Wide A x) :
    Hub (flip A) Y x := by
  intro y v c d
  obtain ⟨u,f,g,i⟩ := b y v
  rcases meet h a f c d with e | e | e | e
  · exact .inl e.symm
  · exact .inr e.symm
  · exact (g e).elim
  · exact (i e).elim

private theorem uniqueHub (o : ∀ ⦃x y⦄, A x y → ¬ A y x)
    (a : Rich A X) {p q : V} (b : Hub A X p) (c : Hub A X q) : p = q := by
  obtain ⟨x,z,u,v,hx,hu,hz,hv,n⟩ := a
  have e := b hx hu
  have f := b hz hv
  have g := c hx hu
  have i := c hz hv
  have j := o hu
  grind

private theorem opposite (o : ∀ ⦃x y⦄, A x y → ¬ A y x)
    (b : Rich (flip A) Y) (s : Spread A X Y) (h : ¬ Fits A X Y)
    {x : V} (a : X x) (w : Wide A x) :
    Hub A X x ∧ Hub (flip A) Y x := by
  have m := forces h a w
  refine ⟨?_,m⟩
  obtain ⟨y,v,hy,hv,n⟩ : ∃ y v, Y y ∧ A v y ∧ y ≠ x := by
    obtain ⟨y,z,v,u,hy,hv,hz,hu,n⟩ := b
    by_cases e : y = x
    · exact ⟨z,u,hz,hu,fun f => n (e.trans f.symm)⟩
    exact ⟨y,v,hy,hv,e⟩
  have vx := (m hy hv).resolve_left n
  subst v
  have ny : ¬ X y := by
    intro k
    rcases s k hy with r | r
    · exact n (uniqueHub (A := flip A) (fun _ _ e => o e) b (forces h k r) m)
    obtain ⟨u,hu,g,_⟩ := w y y
    exact g (((forces (reverseFail h) hy r) a hu).resolve_left n.symm)
  intro z u hz hu
  rcases meet h hz hu hy hv with e | e | e | e
  · exact (ny (e ▸ hz)).elim
  · exact .inl e
  · subst u
    exact .inl ((m hy hu).resolve_left n)
  · exact .inr e

private theorem sameSide (h : ¬ Fits A X Y) (d : ∀ ⦃x⦄, X x → ¬ Y x)
    (b : Rich (flip A) Y) ⦃x z u v : V⦄ (hx : X x) (hu : A x u) (hz : X z) (hv : A z v) :
    x = z ∨ x = v ∨ u = z ∨ u = v := by
  by_contra! e
  obtain ⟨y,_,w,_,hy,hw,_⟩ := b
  have r := meet h hx hu hy hw
  have t := meet h hz hv hy hw
  have g : u ≠ y := by
    rintro rfl
    exact h ⟨z,v,u,x,hz,hv,hy,hu,e.2.2.1.symm,e.1.symm,e.2.2.2.symm,e.2.1.symm⟩
  have f : v ≠ y := by
    rintro rfl
    exact h ⟨x,u,v,z,hx,hu,hy,hv,e.2.1,e.1,e.2.2.2,e.2.2.1⟩
  have a := d hx
  have c := d hz
  grind

private theorem separate (a : Rich A X) (b : Rich (flip A) Y)
    (h : ¬ Fits A X Y) (d : ∀ ⦃x⦄, X x → ¬ Y x) :
    ∃ w, Hub A X w ∧ Hub (flip A) Y w := by
  have r := sameSide h d b
  have t := sameSide (reverseFail h) (fun _ e f => d f e) a
  obtain ⟨x,z,u,v,hx,hu,hz,hv,n⟩ := a
  obtain ⟨y,w,p,q,hy,hp,hw,hq,m⟩ := b
  have xy := meet h hx hu hy hp
  have xw := meet h hx hu hw hq
  have zy := meet h hz hv hy hp
  have zw := meet h hz hv hw hq
  have xz := r hx hu hz hv
  have yw := t hy hp hw hq
  have dx := d hx
  have dz := d hz
  have star : ∃ k, (x = k ∨ u = k) ∧ (z = k ∨ v = k) ∧
      (y = k ∨ p = k) ∧ (w = k ∨ q = k) := by
    by_cases e : (z = x ∨ v = x) ∧ (y = x ∨ p = x) ∧ (w = x ∨ q = x)
    · exact ⟨x,.inl rfl,e⟩
    refine ⟨u,.inr rfl,?_⟩
    grind
  obtain ⟨k,kx,kz,ky,kw⟩ := star
  refine ⟨k,?_,?_⟩
  · intro i j hi hj
    have e := r hi hj hx hu
    have f := r hi hj hz hv
    have g := meet h hi hj hy hp
    have l := meet h hi hj hw hq
    grind
  · intro i j hi hj
    have e := meet h hx hu hi hj
    have f := meet h hz hv hi hj
    have g := t hi hj hy hp
    have l := t hi hj hw hq
    grind

/-- All options are forced through a *single* vertex, or the two
arcs can be inserted simultaneously. The degree test only concerns
positions eligible for both parents. -/
theorem obstruction (o : ∀ ⦃x y⦄, A x y → ¬ A y x)
    (a : Rich A X) (b : Rich (flip A) Y) (s : Spread A X Y)
    (h : ¬ Fits A X Y) : ∃! w, Hub A X w ∧ Hub (flip A) Y w := by
  suffices e : ∃ w, Hub A X w ∧ Hub (flip A) Y w by
    obtain ⟨w,m,n⟩ := e
    exact ⟨w,⟨m,n⟩,fun _ k => uniqueHub o a k.1 m⟩
  by_cases d : ∃ x, X x ∧ Y x
  · obtain ⟨x,hx,hy⟩ := d
    rcases s hx hy with r | r
    · exact ⟨x,opposite o b s h hx r⟩
    exact ⟨x, (opposite (A := flip A) (fun _ _ e => o e) a
      (fun _ i j => (s j i).symm) (reverseFail h) hy r).symm⟩
  exact separate a b h (fun x i j => d ⟨x,i,j⟩)

def Two (A : V → V → Prop) (x : V) : Prop :=
  ∃ p q, A x p ∧ A x q ∧ p ≠ q

private theorem ends (h : ¬ Fits A X Y) {w : V} (k : Y w)
    (l : Two (flip A) w) {i j : V} (hi : X i) (hj : A i j) (a : i ≠ w) (b : j ≠ w) :
    A i w ∧ A j w := by
  obtain ⟨p,q,hp,hq,n⟩ := l
  change A p w at hp
  change A q w at hq
  have u := meet h hi hj k hp
  have v := meet h hi hj k hq
  grind

private theorem balanced (o : ∀ ⦃x y⦄, A x y → ¬ A y x) (a : Rich A X)
    (h : ¬ Fits A X Y) {w : V} (x : X w) (y : Y w)
    (d : Two A w) (e : Two (flip A) w) : Hub (flip A) Y w := by
  intro i j hi hj
  by_contra! f
  obtain ⟨gi,gj⟩ := ends (reverseFail h) x d hi hj f.1 f.2
  change A w i at gi
  change A w j at gj
  obtain ⟨z,u,hz,hu,ne⟩ : ∃ z u, X z ∧ A z u ∧ z ≠ w := by
    obtain ⟨s,t,k,l,hs,hk,ht,hl,n⟩ := a
    by_cases r : s = w
    · exact ⟨t,l,ht,hl,fun g => n (r.trans g.symm)⟩
    exact ⟨s,k,hs,hk,r⟩
  have zw : A z w := by
    by_cases g : u = w
    · exact g ▸ hu
    exact (ends h y e hz hu ne g).1
  have c := meet h hz hu hi hj
  have nw := o zw
  by_cases g : u = w
  · grind
  have nu := o (ends h y e hz hu ne g).2
  grind

/-- The four-neighbour condition is needed only on the intersection. -/
def Ample (A : V → V → Prop) (X Y : V → Prop) : Prop :=
  ∀ ⦃x⦄, X x → Y x → Wide A x ∨ Wide (flip A) x ∨ (Two A x ∧ Two (flip A) x)

theorem single (o : ∀ ⦃x y⦄, A x y → ¬ A y x)
    (a : Rich A X) (b : Rich (flip A) Y) (s : Ample A X Y)
    (h : ¬ Fits A X Y) : ∃! w, Hub A X w ∧ Hub (flip A) Y w := by
  by_cases f : ∃ w, X w ∧ Y w ∧ Two A w ∧ Two (flip A) w
  · obtain ⟨w,x,y,d,e⟩ := f
    have m := balanced (A := flip A) (fun _ _ i => o i) b (reverseFail h) y x e d
    exact ⟨w,⟨m,balanced o a h x y d e⟩,fun _ k => uniqueHub o a k.1 m⟩
  apply obstruction o a b _ h
  intro w x y
  exact (s x y).imp_right (fun g => g.resolve_right (fun r => f ⟨w,x,y,r⟩))

open Finset

private theorem wideOf {x : V} {U : Finset V}
    (m : ∀ z ∈ U, A x z) (d : 3 ≤ U.card) : Wide A x := by
  classical
  intro a b
  have lt : ({a,b} : Finset V).card < U.card := by
    have e := card_insert_le a ({b} : Finset V)
    rw [card_singleton] at e
    omega
  obtain ⟨z,i,j⟩ := exists_mem_notMem_of_card_lt_card lt
  simp only [mem_insert,mem_singleton,not_or] at j
  exact ⟨z,m z i,j⟩

private theorem twoOf {x : V} {U : Finset V}
    (m : ∀ z ∈ U, A x z) (d : 2 ≤ U.card) : Two A x := by
  obtain ⟨p,i,q,j,n⟩ := one_lt_card.mp d
  exact ⟨p,q,m p i,m q j,n⟩

/-- It suffices to have total degree at least four at the doubly legal positions. -/
theorem ofDegree (m : ∀ ⦃x⦄, X x → Y x →
    ∃ P Q : Finset V, (∀ z ∈ P, A x z) ∧ (∀ z ∈ Q, A z x) ∧ 4 ≤ P.card + Q.card) :
    Ample A X Y := by
  intro x i j
  obtain ⟨P,Q,p,q,d⟩ := m i j
  by_cases g : 3 ≤ P.card
  · exact .inl (wideOf p g)
  by_cases l : 3 ≤ Q.card
  · exact .inr (.inl (wideOf q l))
  exact .inr (.inr ⟨twoOf p (by omega),twoOf (A := flip A) q (by omega)⟩)

/-- A pinned parent, its sole remaining mate, and no reverse
pressure from any legal replacement in this exterior. -/
def Anchor (A : V → V → Prop) (X : V → Prop) (x w : V) : Prop :=
  X x ∧ x ≠ w ∧ A x w ∧ (∀ ⦃u⦄, A x u → u = w) ∧
    (∀ ⦃z⦄, X z → ¬ A z x)

private theorem anchorOf (o : ∀ ⦃x y⦄, A x y → ¬ A y x)
    (a : Rich A X) {w : V} (m : Hub A X w) : ∃ x, Anchor A X x w := by
  obtain ⟨x,u,hx,hu,n⟩ : ∃ x u, X x ∧ A x u ∧ x ≠ w := by
    obtain ⟨s,t,k,l,hs,hk,ht,hl,n⟩ := a
    by_cases r : s = w
    · exact ⟨t,l,ht,hl,fun g => n (r.trans g.symm)⟩
    exact ⟨s,k,hs,hk,r⟩
  have e := (m hx hu).resolve_left n
  subst u
  refine ⟨x,hx,n,hu,fun _ g => (m hx g).resolve_left n,?_⟩
  intro z i j
  have f := (m i j).resolve_right n
  exact o hu (f ▸ j)

theorem synchronize (o : ∀ ⦃x y⦄, A x y → ¬ A y x)
    (a : Rich A X) (b : Rich (flip A) Y) (s : Ample A X Y)
    (h : ¬ Fits A X Y) :
    ∃ w x y, Hub A X w ∧ Hub (flip A) Y w ∧
      Anchor A X x w ∧ Anchor (flip A) Y y w ∧ x ≠ y := by
  obtain ⟨w,⟨r,t⟩,_⟩ := single o a b s h
  obtain ⟨x,hx⟩ := anchorOf o a r
  obtain ⟨y,hy⟩ := anchorOf (A := flip A) (fun _ _ e => o e) b t
  refine ⟨w,x,y,r,t,hx,hy,?_⟩
  rintro rfl
  exact o hx.2.2.1 hy.2.2.1

theorem exactTest (o : ∀ ⦃x y⦄, A x y → ¬ A y x)
    (a : Rich A X) (b : Rich (flip A) Y) (s : Ample A X Y) :
    Fits A X Y ↔ ¬ ∃ w, Hub A X w ∧ Hub (flip A) Y w := by
  constructor
  · rintro ⟨x,u,y,v,hx,hu,hy,hv,i,j,k,l⟩ ⟨w,r,t⟩
    have e := r hx hu
    have f := t hy hv
    grind
  · intro n
    exact Classical.byContradiction (fun h => n (single o a b s h).exists)

/-- Incoming prefix and outgoing arm at the same fixed root. The
two parent lists can be further restricted. No degree hypothesis. -/
theorem atRoot (o : ∀ ⦃x y⦄, A x y → ¬ A y x)
    (a : Rich A X) (b : Rich (flip A) Y) (dis : ∀ ⦃x⦄, X x → ¬ Y x)
    (e : ∀ w, (∃ x z, X x ∧ X z ∧ x ≠ w ∧ z ≠ w ∧ A x z) ∨
      (∃ y t, Y y ∧ Y t ∧ y ≠ w ∧ t ≠ w ∧ A y t)) : Fits A X Y := by
  by_contra n
  obtain ⟨w,⟨r,t⟩,_⟩ := single o a b (fun _ j k => (dis j k).elim) n
  rcases e w with ⟨x,z,hx,_,i,j,k⟩ | ⟨y,l,_,hl,i,j,k⟩
  · exact j ((r hx k).resolve_left i)
  · exact i ((t hl k).resolve_left j)

/-- Every arc avoiding the unique collision vertex avoids the
positive parent list at its tail and the negative list at its head. -/
theorem cut {w : V} (l : Hub A X w) (r : Hub (flip A) Y w)
    {i j : V} (a : i ≠ w) (b : j ≠ w) (e : A i j) : ¬ X i ∧ ¬ Y j :=
  ⟨fun k => b ((l k e).resolve_left a), fun k => a ((r k e).resolve_left b)⟩

/-- Removing a fixed exterior loses its size only once, since
successors and predecessors are disjoint. -/
theorem residual [DecidableEq V] (o : ∀ ⦃x y⦄, A x y → ¬ A y x)
    (P Q F : Finset V) {x : V} (p : ∀ z ∈ P, A x z) (q : ∀ z ∈ Q, A z x)
    {k : ℕ} (size : F.card + 4 = k) (d : 2*k-3 ≤ P.card + Q.card) :
    k+1 ≤ (P \ F).card + (Q \ F).card := by
  have e : Disjoint (P ∩ F) (Q ∩ F) := by
    apply disjoint_left.mpr
    intro z a b
    exact o (p z (mem_inter.mp a).1) (q z (mem_inter.mp b).1)
  have h := card_le_card (show (P ∩ F) ∪ (Q ∩ F) ⊆ F from
    union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint e] at h
  have u := card_sdiff_add_card_inter P F
  have v := card_sdiff_add_card_inter Q F
  omega

theorem pressure {x w : V} (a : Anchor A X x w) (P Q : Finset V)
    (p : ∀ z ∈ P, A x z) (q : ∀ z ∈ Q, A z x) {k : ℕ} (d : k+1 ≤ P.card + Q.card) :
    k ≤ Q.card ∧ ∀ z ∈ Q, ¬ X z := by
  classical
  have t := card_le_card (show P ⊆ {w} from fun z i =>
    mem_singleton.mpr (a.2.2.2.1 (p z i)))
  rw [card_singleton] at t
  exact ⟨by omega,fun z i h => a.2.2.2.2 h (q z i)⟩

/- The exterior can be an arbitrary labelled relation. -/
inductive Label (I : Type*)
  | old (i : I)
  | pos
  | outTip
  | neg
  | inTip

open Label

variable {I : Type*} {D : V → V → Prop} {f : I → V}

abbrev Free (f : I → V) := {x : V // ∀ i, f i ≠ x}
def leftOver (D : V → V → Prop) (f : I → V) (x y : Free f) := D x.val y.val

def paint (f : I → V) (x u y v : Free f) : Label I → V
  | old i => f i
  | pos => x.val
  | outTip => u.val
  | neg => y.val
  | inTip => v.val

/-- The old vertices and the two parent contacts specify the frame.
The two leaves have no other contacts and the parents are nonadjacent. -/
inductive Graft (R : I → I → Prop) (P Q : I → Prop) (S T : I → Prop) :
    Label I → Label I → Prop
  | oldArc {i j} : R i j → Graft R P Q S T (old i) (old j)
  | toPos {i} : P i → Graft R P Q S T (old i) pos
  | fromPos {i} : Q i → Graft R P Q S T pos (old i)
  | toNeg {i} : S i → Graft R P Q S T (old i) neg
  | fromNeg {i} : T i → Graft R P Q S T neg (old i)
  | positive : Graft R P Q S T pos outTip
  | negative : Graft R P Q S T inTip neg

def legal (D : V → V → Prop) (f : I → V) (P Q : I → Prop) (x : Free f) :=
  (∀ i, P i → D (f i) x.val) ∧ (∀ i, Q i → D x.val (f i))

variable {R : I → I → Prop} {P Q S T : I → Prop}

private theorem arcs (g : ∀ ⦃i j⦄, R i j → D (f i) (f j))
    {x u y v : Free f} (hx : legal D f P Q x) (hu : leftOver D f x u)
    (hy : legal D f S T y) (hv : leftOver D f v y) :
    ∀ ⦃i j⦄, Graft R P Q S T i j → D (paint f x u y v i) (paint f x u y v j) := by
  intro i j e
  cases e with
  | oldArc h => exact g h
  | toPos h => exact hx.1 _ h
  | fromPos h => exact hx.2 _ h
  | toNeg h => exact hy.1 _ h
  | fromNeg h => exact hy.2 _ h
  | positive => exact hu
  | negative => exact hv

private theorem collisions (m : Function.Injective f)
    {x u y v : Free f} (a : x ≠ u) (b : x ≠ y) (c : x ≠ v)
    (d : u ≠ y) (e : y ≠ v) ⦃i j : Label I⦄
    (h : paint f x u y v i = paint f x u y v j) :
    i = j ∨ (u = v ∧ ((i = outTip ∧ j = inTip) ∨ (i = inTip ∧ j = outTip))) := by
  have l := x.property
  have r := y.property
  have s := u.property
  have t := v.property
  have eq : ∀ i j, f i = f j → i = j := fun _ _ z => m z
  have ext : ∀ z w : Free f, z.val = w.val → z = w := fun _ _ z => Subtype.ext z
  cases i <;> cases j <;> simp only [paint] at h <;> grind

/-- A successful choice gives an actual embedding fixing every old label. -/
theorem glue (o : ∀ ⦃x y⦄, D x y → ¬ D y x) (m : Function.Injective f)
    (g : ∀ ⦃i j⦄, R i j → D (f i) (f j))
    (t : Fits (leftOver D f) (legal D f P Q) (legal D f S T)) :
    ∃ h : Label I → V, (∀ i, h (old i) = f i) ∧ Function.Injective h ∧
      ∀ ⦃i j⦄, Graft R P Q S T i j → D (h i) (h j) := by
  obtain ⟨x,u,y,v,hx,hu,hy,hv,a,b,c,d⟩ := t
  have n : x ≠ u := by
    rintro rfl
    exact o hu hu
  have l : y ≠ v := by
    rintro rfl
    exact o hv hv
  refine ⟨paint f x u y v,fun _ => rfl,?_,arcs g hx hu hy hv⟩
  intro i j e
  exact (collisions m n a b c l e).resolve_right (fun z => d z.1)

/-- If the full graft does not fit, both one-leaf deletions have
one common map, injective off either leaf. Only the tips coincide. -/
theorem commonMap (o : ∀ ⦃x y⦄, D x y → ¬ D y x) (m : Function.Injective f)
    (g : ∀ ⦃i j⦄, R i j → D (f i) (f j))
    (a : Rich (leftOver D f) (legal D f P Q))
    (b : Rich (flip (leftOver D f)) (legal D f S T))
    (s : Ample (leftOver D f) (legal D f P Q) (legal D f S T))
    (no : ¬ ∃ h : Label I → V, (∀ i, h (old i) = f i) ∧ Function.Injective h ∧
      ∀ ⦃i j⦄, Graft R P Q S T i j → D (h i) (h j)) :
    ∃ h : Label I → V, (∀ i, h (old i) = f i) ∧
      (∀ ⦃i j⦄, Graft R P Q S T i j → D (h i) (h j)) ∧ h outTip = h inTip ∧
      (∀ i j, i ≠ outTip → j ≠ outTip → h i = h j → i = j) ∧
      (∀ i j, i ≠ inTip → j ≠ inTip → h i = h j → i = j) := by
  obtain ⟨w,x,y,_,_,hx,hy,n⟩ :=
    synchronize (fun _ _ e => o e) a b s (fun z => no (glue o m g z))
  have c := collisions (u := w) (v := w) m hx.2.1 n hx.2.1 hy.2.1.symm hy.2.1
  refine ⟨paint f x w y w,fun _ => rfl,arcs g hx.1 hx.2.2.1 hy.1 hy.2.2.1,rfl,?_,?_⟩
  · intro i j p q h
    rcases c h with e | ⟨_,e | e⟩
    · exact e
    · exact (p e.1).elim
    · exact (q e.2).elim
  intro i j p q h
  rcases c h with e | ⟨_,e | e⟩
  · exact e
  · exact (q e.2).elim
  · exact (p e.1).elim

/-- A two-edge incoming prefix and an outgoing arm on the same root
of an arbitrary frozen exterior. Only the first neighbour of each
arm must be adjacent to the root. -/
theorem rootedFinish (o : ∀ ⦃x y⦄, D x y → ¬ D y x) (m : Function.Injective f)
    (g : ∀ ⦃i j⦄, R i j → D (f i) (f j)) (root : I)
    (a : Rich (leftOver D f) (fun x => D (f root) x.val))
    (b : Rich (flip (leftOver D f)) (fun y => D y.val (f root)))
    (avoid : ∀ w : Free f,
      (∃ x u : Free f, D (f root) x.val ∧ D x.val u.val ∧ x ≠ w ∧ u ≠ w) ∨
      (∃ y v : Free f, D y.val (f root) ∧ D v.val y.val ∧ y ≠ w ∧ v ≠ w)) :
    ∃ h : Label I → V, (∀ i, h (old i) = f i) ∧ Function.Injective h ∧
      ∀ ⦃i j⦄, Graft R (· = root) (fun _ => False) (fun _ => False) (· = root) i j →
        D (h i) (h j) := by
  have dis : Ample (leftOver D f) (fun x => D (f root) x.val)
      (fun y => D y.val (f root)) := fun _ e k => (o e k).elim
  have ok := (exactTest (fun _ _ e => o e) a b dis).2
  apply glue o m g
  have r : Fits (leftOver D f) (fun x => D (f root) x.val)
      (fun y => D y.val (f root)) := by
    apply ok
    rintro ⟨w,r,t⟩
    rcases avoid w with ⟨x,u,hx,hu,i,j⟩ | ⟨y,v,hy,hv,i,j⟩
    · exact j ((r hx hu).resolve_left i)
    · exact j ((t hy hv).resolve_left i)
  obtain ⟨x,u,y,v,hx,hu,hy,hv,k⟩ := r
  exact ⟨x,u,y,v,⟨fun i e => e.symm ▸ hx,fun _ e => e.elim⟩,hu,
    ⟨fun _ e => e.elim,fun i e => e.symm ▸ hy⟩,hv,k⟩


open scoped Classical

/-- Degree comparison in the *global* parent set, summed over
eligible rows. Arcs internal to the rows cancel in this test. -/
def Budget (A : V → V → Prop) (P L : Finset V) : Prop :=
  ∑ x ∈ L, (P.filter (flip A x)).card <
    (∑ x ∈ L, (P.filter (A x)).card) + L.card

theorem light {B L : Finset V} (t : Budget A B L) :
    ∃ x ∈ L, (B.filter (flip A x)).card ≤ (B.filter (A x)).card := by
  by_contra! f
  have j := sum_le_sum (s := L) (f := fun x => (B.filter (A x)).card + 1)
    (g := fun x => (B.filter (flip A x)).card) (fun x i => Nat.succ_le_of_lt (f x i))
  have one (n : ℕ) : n • (1 : ℕ) = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [succ_nsmul,ih]
  rw [sum_add_distrib,sum_const,one] at j
  exact t.not_ge j

/-- Search supported rows first and then one fibre. C can carry
an arbitrary pinned embedding and any required common marks.
The first and second degree tests use the full sets B and H. -/
theorem paired {B H L : Finset V} {C : V → V → Prop} {W : V → Finset V}
    (l : L ⊆ B) (r : ∀ x ∈ L, W x ⊆ H)
    (cert : ∀ x ∈ L, ∀ y ∈ W x, C x y)
    (p : Budget A B L) (q : ∀ x ∈ L, Budget (flip A) H (W x)) :
    ∃ x ∈ B, ∃ y ∈ H, C x y ∧ (B.filter (flip A x)).card ≤ (B.filter (A x)).card ∧
      (H.filter (A y)).card ≤ (H.filter (flip A y)).card := by
  obtain ⟨x,i,a⟩ := light p
  obtain ⟨y,j,b⟩ := light (q x i)
  exact ⟨x,l i,y,r x i j,cert x i y j,a,b⟩

end SignedInterface
