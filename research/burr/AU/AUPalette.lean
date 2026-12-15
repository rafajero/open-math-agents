import ATFull
namespace BurrP1.Twin.Spine.Secure
open Ascent Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}
variable {f h : V → ℕ} {x y z : V}
/-- The fork can be chosen with a lower tip, a deep tip, or a
    pivot every long chain of which consists entirely of deep vertices. -/
def Has (f : V → ℕ) (a : ℕ) (x : V) := ∃ q, Chain A f a x q
def FullArm (f : V → ℕ) (a : ℕ) (x : V) :=
  ∀ q, Chain A f a x q → ∀ i, i≤a → Has A f a (q i)
def Useful (f : V → ℕ) (a : ℕ) (x w : V) :=
  f w<f x ∨ Has A f a w ∨ FullArm A f a x
def Promising (f : V → ℕ) (r a : ℕ) (x y w : V) :=
  Forked A f r a x y w ∧ Useful A f a x w

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem ofLevel (lv : Level A f a h) (eq : h y=a) : Has A f a y := by
  obtain ⟨q,c⟩ := (lv y).2.1
  exact ⟨q,eq ▸ c⟩

omit [DecidableEq V] in
theorem pin (ok : DownCut.Stage A r a m r f) (pos : 1≤r)
    (no : ¬∃ x y w, Promising A f r a x y w) {q : ℕ → V} (cx : Chain A f a x q)
    (hx : r<f x) (hy : r<f y) (e : A x y) (useful : Useful A f a x y) :
    f y+1=f x ∨ ∃ i≤a,q i=y := by
  by_cases k : f y+1=f x
  · exact .inl k
  right;by_contra! miss
  obtain ⟨v,g,l⟩ := (ok.path x (by omega)).2.2 (by omega)
  have ne : v≠y := by rintro rfl;omega
  by_cases le : f v≤f y
  · exact no ⟨x,v,y,⟨⟨g,e,ne,by omega,le,.inr (by omega)⟩,by omega, q,cx,miss⟩,useful⟩
  have av (i) (b : i≤a) : q i≠v := by
    intro eq
    by_cases z : i=0
    · rw [z,cx.root] at eq;subst v;omega
    have := cx.rise 0 i (by omega) b
    rw [cx.root,eq] at this;omega
  exact no ⟨x,y,v,⟨⟨e,g,ne.symm,hy.le,by omega,.inr (by omega)⟩,by omega,q,cx,av⟩,.inl (by omega)⟩
#print axioms ofLevel

omit [DecidableEq V] in
theorem step (ok : DownCut.Stage A r a m r f) (pos : 1≤r)
    (no : ¬∃ x y w, Promising A f r a x y w) (lv : Level A f a h)
    (deep : h x=a) (hy : r<f y) (lt : f y<f x) (e : A x y) : f y+1=f x := by
  obtain ⟨q,cx⟩ := (lv x).2.1
  rw [deep] at cx
  rcases pin A ok pos no cx (by omega) hy e (.inl lt) with l|⟨i,b,eq⟩
  · exact l
  by_cases l : i=0
  · rw [l,cx.root] at eq;rw [eq] at lt;omega
  have t := cx.rise 0 i (by omega) b
  rw [cx.root,eq] at t;omega

omit [DecidableEq V] in
theorem gap (ok : DownCut.Stage A r a m r f) (pos : 1≤r)
    (no : ¬∃ x y w, Promising A f r a x y w) (lv : Level A f a h)
    (hx : r<f x) (dx : h x=a) (dy : h y=a) (ge : f x<f y) (e : A x y) : f y≤f x+a := by
  obtain ⟨q,cx⟩ := (lv x).2.1
  rw [dx] at cx
  have many (i) (b : i≤a) (d : h (q i)=a) : f (q i)=f x+i := by
    induction i with
    | zero => rw [cx.root,Nat.add_zero]
    | succ i ih =>
      have l := cx.rise i (i+1) (by omega) b
      have u := cx.link i (by omega)
      have j := ascend A lv u l
      have t := (lv (q i)).1
      have v := ih (by omega) (by omega)
      have l' := step A ok pos no lv d (by omega : r<f (q i)) l u
      omega
  rcases pin A ok pos no cx hx (by omega) e (.inr (.inl (ofLevel A lv dy))) with l|⟨i,b,eq⟩
  · omega
  subst y;have := many i b dy;omega

#print axioms pin
#print axioms step
#print axioms gap
end BurrP1.Twin.Spine.Secure
namespace BurrP1.Twin.Spine.Secure
open Ascent Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}
variable {f h : V → ℕ} {x y z : V}
  (ori : ∀ x y, A x y → ¬A y x) (peak : DownCut.Peak A r a m r f)
  (pos : 1≤r) (arm : 2≤a) (lv : Level A f a h) (no : ¬∃ x y w, Promising A f r a x y w)
omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem attach {x y : V} (e : A y x) (lt : f x<f y) {q : ℕ → V} (hy : Chain A f n y q) (lim : a≤n+1) :
    Chain A f a x (fun i => if i=0 then x else q (i-1)) := by
  let p (i : ℕ) := if i=0 then x else q (i-1)
  change Chain A f a x p
  refine ⟨if_pos rfl,?_,?_⟩
  · intro i hi
    by_cases b : i=0
    · subst i;simp [p,hy.root,e]
    simp only [p,if_neg b,if_neg (show i+1≠0 by omega),Nat.add_sub_cancel]
    simpa only [show i-1+1=i by omega] using hy.link (i-1) (by omega)
  intro i j ij bound
  unfold p;rw [if_neg (show j≠0 by omega)]
  split
  · by_cases l : j=1
    · subst j;simpa [hy.root] using lt
    have u := hy.rise 0 (j-1) (by omega) (by omega)
    rw [hy.root] at u;omega
  exact hy.rise _ _ (by omega) (by omega)
#print axioms attach

def Deep (f h : V → ℕ) (r a : ℕ) (x : V) := r<f x ∧ h x=a
def Jump (A : V → V → Prop) (f h : V → ℕ) (r a : ℕ) (x : V) :=
  ∃ y, Deep f h r a y ∧ A x y ∧ f y=f x+a

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
include lv in
theorem chainDeep {q : ℕ → V} (cx : Chain A f a x q) {i j : ℕ}
    (le : i≤j) (b : j≤a) (dy : h (q j)=a) : h (q i)=a := by
  induction j with
  | zero => rwa [show i=0 by omega]
  | succ j ih =>
    by_cases eq : i=j+1
    · rwa [eq]
    have := ascend A lv (cx.link j b) (cx.rise j (j+1) (by omega) b)
    have := (lv (q j)).1
    exact ih (by omega) (by omega) (by omega)
#print axioms chainDeep

omit [DecidableEq V] in
include peak pos no lv in
theorem traceChain {q : ℕ → V} (cx : Chain A f a x q) (hx : r<f x)
    {i : ℕ} (b : i≤a) (d : h (q i)=a) : f (q i)=f x+i := by
  induction i with
  | zero => rw [cx.root,Nat.add_zero]
  | succ i ih =>
    have l := cx.rise i (i+1) (by omega) b
    have v := ih (by omega) (chainDeep A lv cx (by omega) b d)
    have := step A peak.1 pos no lv d (by omega : r<f (q i)) l (cx.link i b)
    omega
#print axioms traceChain

omit [DecidableEq V] in
include ori peak pos no lv arm in
theorem isolated (dx : Deep f h r a x) (jump : Jump A f h r a x)
    (hy : r<f y) (e : A x y ∨ A y x) : h y+1≠a := by
  obtain ⟨z,dz,ex,eq⟩ := jump
  obtain ⟨hx,mx⟩ := dx
  have mz := dz.2
  intro sm
  have full (q : ℕ → V) (cx : Chain A f a x q) (i : ℕ) (hi : i≤a) : h (q i)=a := by
    rcases pin A peak.1 pos no cx hx dz.1 ex (.inr (.inl (ofLevel A lv dz.2))) with g|⟨j,b,u⟩
    · omega
    have d : h (q j)=a := u.symm ▸ mz
    have l := traceChain A peak pos lv no cx hx b d
    rw [u] at l
    exact chainDeep A lv cx (by omega) b d
  rcases e with e|e
  · obtain ⟨q,cx⟩ := (lv x).2.1
    rw [mx] at cx
    have rich : FullArm A f a x := fun q c i b => ofLevel A lv (full q c i b)
    rcases pin A peak.1 pos no cx hx hy e (.inr (.inr rich)) with g|⟨i,b,eq'⟩
    · have := ascend A lv e (by omega);omega
    have := full q cx i b
    rw [eq'] at this;omega
  have ne : y≠x := by rintro rfl;exact ori _ _ e e
  have lt : f x<f y := by
    by_contra! g
    have := Terminal.shallowStrict A lv (DownCut.forceWalk A peak le_rfl e ne hy g) (by omega) ne
    omega
  obtain ⟨q,cy⟩ := (lv y).2.1
  have := full _ (attach A e lt cy (by omega)) 1 (by omega)
  simp only [Nat.one_ne_zero,if_false,Nat.sub_self,cy.root] at this
  omega
#print axioms isolated

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
include lv no in
theorem uniqueDown (dx : Deep f h r a x) (e : A x y) (u : f y+1=f x)
    (g : A x z) (v : f z+1=f x) : y=z := by
  obtain ⟨hx,mx⟩ := dx
  obtain ⟨q,cx⟩ := (lv x).2.1
  rw [mx] at cx
  by_contra ne
  have miss (i) (hi : i≤a) : q i≠z := by
    intro eq
    by_cases l : i=0
    · rw [l,cx.root] at eq;rw [eq] at v;omega
    have := cx.rise 0 i (by omega) hi
    rw [cx.root,eq] at this;omega
  exact no ⟨x,y,z,⟨⟨e,g,ne,by omega,by omega,.inr (by omega)⟩,by omega,q,cx,miss⟩,.inl (by omega)⟩
#print axioms uniqueDown
end BurrP1.Twin.Spine.Secure

namespace BurrP1.Twin.Spine.Secure
open Ascent Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}
variable {f h : V → ℕ} {x y z : V}
  (ori : ∀ x y, A x y → ¬A y x) (peak : DownCut.Peak A r a m r f)
  (pos : 1≤r) (arm : 2≤a) (lv : Level A f a h) (no : ¬∃ x y w, Promising A f r a x y w)
def Parent (A : V → V → Prop) (f h : V → ℕ) (r a : ℕ) (P : V → V) :=
  ∀ x y, Deep f h r a x → A x y → f y+1=f x → P x=y

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
include lv no in
theorem parents : ∃ P, Parent A f h r a P := by
  have ex (x : V) : ∃ z, ∀ y, Deep f h r a x → A x y → f y+1=f x → z=y := by
    by_cases u : ∃ y, A x y ∧ f y+1=f x
    · obtain ⟨y,e,b⟩ := u
      exact ⟨y,fun _ dx g v => uniqueDown A lv no dx e b g v⟩
    exact ⟨x,fun y _ e b => False.elim (u ⟨y,e,b⟩)⟩
  choose P hp using ex
  exact ⟨P,hp⟩
#print axioms parents

variable {P : V → V} (hp : Parent A f h r a P)
omit [DecidableEq V] in
include peak pos lv no hp in
theorem track {q : ℕ → V} (cx : Chain A f a x q) (hx : r<f x)
    {i j : ℕ} (le : i≤j) (b : j≤a) (d : h (q j)=a) :
    P^[j-i] (q j)=q i := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases eq : i=j+1
    · simp [eq]
    have l := cx.rise j (j+1) (by omega) b
    have g := chainDeep A lv cx (by omega : j≤j+1) b d
    have t := traceChain A peak pos lv no cx hx (by omega : j≤a) g
    have u := traceChain A peak pos lv no cx hx b d
    have par := hp _ _ ⟨by omega,d⟩ (cx.link j b) (by omega)
    rw [show j+1-i=j-i+1 by omega,Function.iterate_succ_apply,par]
    exact ih (by omega) (by omega) g
#print axioms track

omit [DecidableEq V] in
include peak pos lv no hp arm in
theorem follow (dx : Deep f h r a x) (dy : Deep f h r a y)
    (lt : f x<f y) (e : A x y ∨ A y x) :
    P^[f y-f x] y = x ∧ f y≤f x+a ∧ (f y=f x+a → 2≤a → Jump A f h r a x) := by
  rcases e with e|e
  · obtain ⟨q,cx⟩ := (lv x).2.1
    rw [dx.2] at cx
    rcases pin A peak.1 pos no cx dx.1 dy.1 e (.inr (.inl (ofLevel A lv dy.2))) with l|⟨j,b,u⟩
    · omega
    have d : h (q j)=a := by rw [u,dy.2]
    have l := traceChain A peak pos lv no cx dx.1 b d
    have t := track A peak pos lv no hp cx dx.1 (Nat.zero_le j) b d
    rw [u] at l
    rw [u,cx.root,Nat.sub_zero] at t
    exact ⟨by rwa [show f y-f x=j by omega],by omega,fun eq _ => ⟨y,dy,e,eq⟩⟩
  have v := step A peak.1 pos no lv dy.2 dx.1 lt e
  have t := hp y x dy e v
  exact ⟨by rw [show f y-f x=1 by omega,Function.iterate_one,t],by omega,by intros;omega⟩
#print axioms follow

omit [DecidableEq V] in
include peak pos lv no hp in
theorem fixedChild (dx : Deep f h r a x) (dy : Deep f h r a y)
    (lt : f x<f y) (e : A x y) (dz : Deep f h r a z)
    (fz : f z=f x+1) (g : A z x) : P^[f y-f x-1] y=z := by
  obtain ⟨q,cz⟩ := (lv z).2.1
  rw [dz.2] at cz
  let u := fun i : ℕ => if i=0 then x else q (i-1)
  have cx : Chain A f a x u := attach A g (by omega) cz (by omega)
  rcases pin A peak.1 pos no cx dx.1 dy.1 e (.inr (.inl (ofLevel A lv dy.2))) with l|⟨j,b,v⟩
  · omega
  have d : h (u j)=a := by rw [v,dy.2]
  have l := traceChain A peak pos lv no cx dx.1 b d
  rw [v] at l
  have t := track A peak pos lv no hp cx dx.1 (by omega : 1≤j) b d
  rw [v,show u 1=z by simp [u,cz.root]] at t
  rwa [show f y-f x=j by omega]
#print axioms fixedChild
end BurrP1.Twin.Spine.Secure

namespace BurrP1.Twin.Spine.Secure
open Ascent Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}
variable {f h : V → ℕ} {x y z : V}
  (ori : ∀ x y, A x y → ¬A y x) (peak : DownCut.Peak A r a m r f)
  (pos : 1≤r) (arm : 2≤a) (lv : Level A f a h) (no : ¬∃ x y w, Promising A f r a x y w)

omit [DecidableEq V] in
include peak pos lv no in
theorem pinned (dx : Deep f h r a x) (dy : Deep f h r a y) (lt : f x<f y)
    (e : A x y) {q : ℕ → V} (cx : Chain A f a x q) : q (f y-f x)=y := by
  rcases pin A peak.1 pos no cx dx.1 dy.1 e (.inr (.inl (ofLevel A lv dy.2))) with l|⟨j,b,v⟩
  · omega
  have d : h (q j)=a := by rw [v,dy.2]
  have l := traceChain A peak pos lv no cx dx.1 b d
  rw [v] at l
  rwa [show f y-f x=j by omega]
#print axioms pinned

omit [DecidableEq V] in
include peak pos lv no arm in
theorem sparse (dx : Deep f h r a x) (dy : Deep f h r a y) (lt : f x<f y)
    (e : A x y) (S : Finset V)
    (mem : ∀ z∈S, Deep f h r a z ∧ f x<f z ∧ (A x z ∨ A z x)) :
    S.card < (if Jump A f h r a x then a+1 else a) := by
  obtain ⟨P,hp⟩ := parents A (r:=r) lv no
  have freeze (z : V) (dz : Deep f h r a z) (lz : f x<f z) (g : A z x) :
      ∃ q, Chain A f a x q ∧ q (f z-f x)=z := by
    have v := step A peak.1 pos no lv dz.2 dx.1 lz g
    obtain ⟨q,cz⟩ := (lv z).2.1
    rw [dz.2] at cz
    refine ⟨_,attach A g lz cz (by omega),?_⟩
    simp [show f z-f x=1 by omega,cz.root]
  have inj : Set.InjOn f ↑S := by
    intro u hu v hv eq
    obtain ⟨du,lu,eu⟩ := mem u hu
    obtain ⟨dv,ll,ev⟩ := mem v hv
    rcases eu with eu|eu <;> rcases ev with ev|ev
    · obtain ⟨q,cq⟩ := (lv x).2.1
      rw [dx.2] at cq
      have g := pinned A peak pos lv no dx du lu eu cq
      rw [eq,pinned A peak pos lv no dx dv ll ev cq] at g
      exact g.symm
    · obtain ⟨q,cq,tt⟩ := freeze v dv ll ev
      rw [← eq,pinned A peak pos lv no dx du lu eu cq] at tt
      exact tt
    · obtain ⟨q,cq,tt⟩ := freeze u du lu eu
      rw [eq,pinned A peak pos lv no dx dv ll ev cq] at tt
      exact tt.symm
    have v1 := step A peak.1 pos no lv du.2 dx.1 lu eu
    have q1 := fixedChild A peak pos lv no hp dx dy lt e du v1.symm eu
    have q2 := fixedChild A peak pos lv no hp dx dy lt e dv (by omega) ev
    exact q1.symm.trans q2
  let b := if Jump A f h r a x then a+1 else a
  have sub : S.image f ⊆ Ioo (f x) (f x+b) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨du,lu,eu⟩ := mem u hu
    obtain ⟨_,l,j⟩ := follow A peak pos arm lv no hp dx du lu eu
    refine mem_Ioo.mpr ⟨lu,?_⟩
    unfold b;split
    · omega
    next bad => exact lt_of_le_of_ne l fun eq => bad (j eq arm)
  have z := card_le_card sub
  rw [card_image_of_injOn inj,Nat.card_Ioo] at z
  unfold b at z;split_ifs at * <;> omega
#print axioms sparse

def Good (A : V → V → Prop) (f h : V → ℕ) (r a : ℕ) (S : Finset V) (b : V → ℕ) :=
  (∀ x∈S, b x < (if Jump A f h r a x then a+1 else a)) ∧
  ∀ x∈S, ∀ y∈S, f x < f y → (A x y ∨ A y x) → b x≠b y

omit [DecidableEq V] in
include peak pos arm lv no in
theorem turn (x : V) (S : Finset V)
    (deep : ∀ y∈S, Deep f h r a y) (mn : ∀ y∈S, f x<f y)
    (b : V → ℕ) (gb : Good A f h r a S b)
    :
    ∃ b', Good A f h r a S b' ∧ ∀ y∈S, f x+1=f y → b' y≠0 := by
  obtain ⟨P,hp⟩ := parents A (r:=r) lv no
  let root (y : V) := P^[f y-f x-1] y
  let swap (j : ℕ) := if j=0 then 1 else if j=1 then 0 else j
  let col (y : V) := if b (root y)=0 then swap (b y) else b y
  refine ⟨col,⟨?_,?_⟩,?_⟩
  · intro y hy
    have := gb.1 y hy
    unfold col swap;split_ifs at * <;> omega
  · intro y hy z hz lt e
    have ny := gb.2 y hy z hz lt e
    have same : root y=root z := by
      have yy := mn y hy
      have v := (follow A peak pos arm lv no hp (deep y hy) (deep z hz) lt e).1
      unfold root
      rw [show f z-f x-1=(f y-f x-1)+(f z-f y) by omega,Function.iterate_add_apply,v]
    unfold col;rw [same];split
    · unfold swap;split_ifs <;> omega
    exact ny
  intro y _ v
  have u : root y=y := by simp [root,show f y-f x-1=0 by omega]
  unfold col;rw [u];unfold swap;split_ifs <;> omega
#print axioms turn
end BurrP1.Twin.Spine.Secure

namespace BurrP1.Twin.Spine.Secure
open Ascent Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] {c d k m n t s a r : ℕ}
variable {f h : V → ℕ} {x y z : V}
  (ori : ∀ x y, A x y → ¬A y x) (peak : DownCut.Peak A r a m r f)
  (pos : 1≤r) (arm : 2≤a) (lv : Level A f a h) (no : ¬∃ x y w, Promising A f r a x y w)

set_option maxHeartbeats 2000000 in
include peak pos arm lv no in
theorem palette (S : Finset V) (dS : ∀ x∈S, Deep f h r a x) : ∃ b, Good A f h r a S b := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    swap
    · exact ⟨fun _ => 0,by simp [Good,not_nonempty_iff_eq_empty.mp ne]⟩
    obtain ⟨v,hv,mn⟩ := S.exists_min_image f ne
    by_cases up : ∃ x∈S, f x=f v ∧ ∃ y∈S, f x<f y ∧ A x y
    · obtain ⟨x,hx,l,y,hy,lt,e⟩ := up
      obtain ⟨b,gb⟩ := ih (S.erase x) (erase_ssubset hx) (fun z hz => dS z (mem_erase.mp hz).2)
      let U := S.filter fun z => f x<f z ∧ (A x z ∨ A z x)
      let k := if Jump A f h r a x then a+1 else a
      have small : U.card<k := sparse A peak pos arm lv no (dS x hx) (dS y hy) lt e U
        fun z hz => ⟨dS z (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
      obtain ⟨i,hi,miss⟩ : ∃ i, i<k ∧ i∉U.image b := by
        by_contra! full
        have sub : range k ⊆ U.image b := fun i t => full i (mem_range.mp t)
        have z := (card_le_card sub).trans card_image_le
        rw [card_range] at z;omega
      refine ⟨fun z => if z=x then i else b z,?_,?_⟩
      · intro z hz;dsimp only;split
        next eq => subst z;exact hi
        next neq => exact gb.1 _ (mem_erase.mpr ⟨neq,hz⟩)
      intro z hz t ht g edge
      have nx : t≠x := by intro eq;subst t;have := mn z hz;omega
      dsimp only;rw [if_neg nx];split
      next eq =>
        subst z
        exact fun eq => miss (mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,g,edge⟩,eq.symm⟩)
      next neq => exact gb.2 _ (mem_erase.mpr ⟨neq,hz⟩) _ (mem_erase.mpr ⟨nx,ht⟩) g edge
    let T := S.filter fun z => f v<f z
    have sub : T ⊂ S := ⟨filter_subset _ _,fun g => (lt_irrefl _) (mem_filter.mp (g hv)).2⟩
    have deep (z) (hz : z∈T) := dS z (mem_filter.mp hz).1
    obtain ⟨b,gb⟩ := ih T sub deep
    obtain ⟨c,gc,off⟩ := turn A peak pos arm lv no v T deep (fun z hz => (mem_filter.mp hz).2) b gb
    refine ⟨fun z => if f v<f z then c z else 0,?_,?_⟩
    · intro z hz;dsimp only;split
      next h => exact gc.1 z (mem_filter.mpr ⟨hz,h⟩)
      split <;> omega
    intro z hz t ht lt e
    have minz := mn z hz
    have min' : f v<f t := by omega
    have mem : t∈T := mem_filter.mpr ⟨ht,min'⟩
    dsimp only;rw [if_pos min'];split
    next gt => exact gc.2 z (mem_filter.mpr ⟨hz,gt⟩) _ mem lt e
    next le =>
      have rev := e.resolve_left fun g => up ⟨z,hz,by omega,t,ht,lt,g⟩
      have := step A peak.1 pos no lv (dS t ht).2 (dS z hz).1 lt rev
      exact (off t mem (by omega)).symm
#print axioms palette

def dye (f h b : V → ℕ) (r a : ℕ) (x : V) :=
  if r<f x then (if h x=a then (if b x=a then r+(a-1) else r+a+b x) else r+h x) else f x-1

noncomputable def Core (f h : V → ℕ) (r a : ℕ) := univ.filter fun x => Deep f h r a x

omit [DecidableEq V] [DecidableRel A] in
theorem ceiling {b : V → ℕ} (gb : Good A f h r a (Core f h r a) b)
    (hx : r<f x) (mx : h x=a) : b x≤a ∧ (b x=a → Jump A f h r a x) := by
  have g := gb.1 x (mem_filter.mpr ⟨mem_univ _,hx,mx⟩)
  split at g
  next j => exact ⟨by omega,fun _ => j⟩
  omega
#print axioms ceiling
end BurrP1.Twin.Spine.Secure

