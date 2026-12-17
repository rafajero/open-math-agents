/-
Erdős 628, P81–82. Rafael Jerônimo (@rafajero) with Codex. Partial results
in the (6,3) case related to @aptimass R2.H2. No full proof or reduction.
Lean 4.33.1, narrow imports. Uses a finite painting convention as in
@rautej1's work. For context see P79 and P80 in research/erdos628.

E628-412–415: Rect.fromGraph goes from an induced graph to the normalized
exterior model. Scene.uniqueEight is conditional on equality. Eight.four
checks the concrete edge list. Scene.pinned requires both prescribed joints.
E628-416: group uses the SAME high set for all defects identifying one pair.
It does not assert that a quotient coloring extends to the omitted center.
E628-417–418: price applies to each cover separately. forceEdge rules out
an independent disagreement set even when all three matching edges clash.
E628-419: the switched-link control is described after the code.
E628-420: unified with B a bipartite rectangle pins all mixed witnesses
at once. locked gives a witness with neighbors of every other color.
E628-421: route and deepEdge hold in each fixed high induced subset.
E628-422: strips extends forceEdge beyond a cross matching. Indeed any two
disjoint triangles in a 3-colorable union meet its three strips once each.
In particular no opposite point sees a whole triangle, and a complete 2x2
cross block would be K4. This is a restriction on disagreements for each
relative permutation, not an exclusion of a residual profile.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic.SplitIfs

/-!
Erdős 628 P81, Rafael Jerônimo (@rafajero) with Codex.
Exterior presentation. No claim on R2.H2.
E628-412 in exterior coordinates. Related: Hit80.both, Cross80.extendShore.
The vertices are a,b, optional c,t, and a disjoint copy of V. Terminal
edges are ab,bc,ct,ta whenever present. No ac or bt. G is induced on V.
A,B,C,T are incidences to the respective terminals (empty if absent).
Off a,b take c on false, t on true. Off c,t,b normalize a to false,
and likewise for b. The three proper bits below encode these bipartitions.
A 4-critical graph in particular admits none of the extensions High forbids.
There is no assumption that the exterior is connected or has a given size.
-/
namespace E628.P81
variable {V : Type}

inductive Ink where
  | red | blue | gray
  deriving DecidableEq
open Ink

set_option maxHeartbeats 1600000

structure Scene (V : Type) where
  G : SimpleGraph V
  A : V → Prop
  B : V → Prop
  C : V → Prop
  T : V → Prop
  hasC : Prop
  hasT : Prop
  leftBit : V → Bool
  bitA : V → Bool
  bitB : V → Bool
  bip : ∀ i j, G.Adj i j → leftBit i ≠ leftBit j
  bipA : ∀ i j, G.Adj i j → bitA i ≠ bitA j
  bipB : ∀ i j, G.Adj i j → bitB i ≠ bitB j
  na : ∀ i, A i → bitA i = true
  nb : ∀ i, B i → bitB i = true
  nc : ∀ i, C i → hasC ∧ leftBit i = true
  nt : ∀ i, T i → hasT ∧ leftBit i = false

namespace Scene
variable (s : Scene V)
def Fits (c t : Ink) (f : V → Ink) (i : V) : Prop :=
  (s.A i → f i ≠ red) ∧ (s.B i → f i ≠ blue) ∧
  (s.C i → f i ≠ c) ∧ (s.T i → f i ≠ t)

def Ext (c t : Ink) (f : V → Ink) : Prop :=
  (∀ i, s.Fits c t f i) ∧ (∀ i j, s.G.Adj i j → f i ≠ f j)

def High : Prop := ∀ c t : Ink, c ≠ blue → t ≠ red → c ≠ t →
  ∀ f : V → Ink, ¬ s.Ext c t f

/-- Same component via edge-closed sets. Equivalent to reachability. -/
def Together (i j : V) : Prop :=
  ∀ D : V → Prop, (∀ u v, s.G.Adj u v → D u → D v) → D i → D j

theorem reach (i j : V) : s.Together i j ↔ s.G.Reachable i j := by
  constructor
  · intro h
    exact h (s.G.Reachable i) (fun _ _ e r => r.trans e.reachable)
      (SimpleGraph.Reachable.refl i)
  · rintro ⟨p⟩ D h
    induction p with
    | nil => exact fun d => d
    | cons e _ ih => exact fun d => ih (h _ _ e d)

theorem backwards {i j : V} (h : s.Together i j) : s.Together j i := by
  intro D cl dj
  by_contra n
  exact h (fun k => ¬ D k) (fun u v e a b => a (cl v u e.symm b)) n dj

theorem across {i j : V} (e : s.G.Adj i j) : s.Together i j :=
  fun _ cl => cl i j e

theorem parity (p : V → Bool) (b : ∀ i j, s.G.Adj i j → p i ≠ p j)
    {i j : V} (h : s.Together i j) (u : p i = true) (v : p j = true) :
    s.leftBit i = s.leftBit j := by
  have q := h (fun k => (s.leftBit i = s.leftBit k ↔ p k = true))
  have step : ∀ x y, s.G.Adj x y →
      (s.leftBit i = s.leftBit x ↔ p x = true) →
      (s.leftBit i = s.leftBit y ↔ p y = true) := by
    intro x y e
    have r := s.bip x y e
    have t := b x y e
    cases hi : s.leftBit i <;> cases hx : s.leftBit x <;>
      cases hy : s.leftBit y <;> cases px : p x <;> cases py : p y <;>
      grind
  exact (q step (by simp [u])).mpr v

def Mix (i : V) : Prop := (s.A i ∨ s.C i) ∧ (s.B i ∨ s.T i)

open Classical in
noncomputable def pick (i : V) : Ink := if s.A i ∨ s.C i then blue else red

def Flag (i : V) : Prop :=
  ∃ j, s.leftBit j = false ∧ s.Mix j ∧ s.Together j i

theorem flagStep {i j : V} (e : s.G.Adj i j) (h : s.Flag i) : s.Flag j := by
  obtain ⟨k,l,m,r⟩ := h
  exact ⟨k,l,m,fun D cl a => cl i j e (r D cl a)⟩

theorem crossed01 (h : ∀ f, ¬ s.Ext red blue f) :
    ∃ y z, s.leftBit y = false ∧ s.leftBit z = true ∧ s.Together y z ∧
      s.A y ∧ s.T y ∧ ¬ s.B y ∧ ¬ s.C y ∧ s.B z ∧ s.C z ∧ ¬ s.A z ∧ ¬ s.T z := by
  classical
  have pair : ∃ z, s.leftBit z = true ∧ s.Mix z ∧ s.Flag z := by
    by_contra no
    let graySide := fun i => (s.leftBit i = false ↔ s.Flag i)
    let f := fun i => if graySide i then gray else s.pick i
    apply h f
    constructor
    · intro i
      have aux : s.Mix i → graySide i := by
        intro m
        unfold graySide
        cases e : s.leftBit i with
        | false => exact iff_of_true rfl ⟨i,e,m,fun _ _ a => a⟩
        | true => exact iff_of_false (by decide) (fun w => no ⟨i,e,m,w⟩)
      unfold Fits
      unfold Mix at aux
      simp only [f, pick]
      split_ifs <;> grind
    · intro i j e
      have st := s.bip i j e
      have fl : s.Flag i ↔ s.Flag j := ⟨s.flagStep e,s.flagStep e.symm⟩
      have op : graySide i ↔ ¬ graySide j := by
        unfold graySide
        cases a : s.leftBit i <;> cases b : s.leftBit j <;> grind
      simp only [f,pick]
      split_ifs <;> grind
  obtain ⟨z,r,⟨az,bz⟩,y,l,⟨ay,by'⟩,yz⟩ := pair
  have cy : ¬ s.C y := fun v => Bool.false_ne_true (l.symm.trans (s.nc y v).2)
  have tz : ¬ s.T z := fun v => Bool.false_ne_true ((s.nt z v).2.symm.trans r)
  have a := ay.resolve_right cy
  have b := bz.resolve_right tz
  have diff : s.leftBit y ≠ s.leftBit z := by simp [l,r]
  have ny : ¬ s.B y := fun v => diff (s.parity s.bitB s.bipB yz (s.nb y v) (s.nb z b))
  have nz : ¬ s.A z := fun v => diff (s.parity s.bitA s.bipA yz (s.na y a) (s.na z v))
  exact ⟨y,z,l,r,yz,a,by'.resolve_left ny,ny,cy,b,az.resolve_left nz,nz,tz⟩

def Joint (i : V) : Prop := s.A i ∧ s.B i

/-- A witness is either attached directly or has a neighbour in Y. -/
theorem jointAt (h : s.High) (d : Bool) :
    ∃ i, s.leftBit i = d ∧ s.Joint i ∧
      ((if d then s.C i else s.T i) ∨ ∃ j, s.G.Adj i j) := by
  classical
  by_contra no
  have bad : ∀ i, s.leftBit i = d → s.Joint i →
      (¬ (if d then s.C i else s.T i)) ∧ ∀ j, ¬ s.G.Adj i j :=
    fun i l a => ⟨fun p => no ⟨i,l,a,.inl p⟩,fun j e => no ⟨i,l,a,.inr ⟨j,e⟩⟩⟩
  let f := fun i => if s.leftBit i = d ∧ ¬ s.Joint i then
    (if s.A i then blue else red) else gray
  apply h (if d then gray else red) (if d then blue else gray)
    (by cases d <;> decide) (by cases d <;> decide) (by cases d <;> decide) f
  constructor
  · intro i
    have b := bad i
    have c := s.nc i
    have t := s.nt i
    unfold Joint at b
    simp only [Fits,f,Joint]
    cases d <;> cases l : s.leftBit i <;> split_ifs <;> grind
  · intro i j e
    have ne := s.bip i j e
    have x : s.leftBit i = d → ¬ s.Joint i := fun a b => (bad i a b).2 j e
    have y : s.leftBit j = d → ¬ s.Joint j := fun a b => (bad j a b).2 i e.symm
    simp only [f]
    cases d <;> cases l : s.leftBit i <;> cases r : s.leftBit j <;>
      split_ifs <;> grind

structure Frame (y z u v : V) : Prop where
  ly : s.leftBit y = false
  rz : s.leftBit z = true
  lu : s.leftBit u = false
  rv : s.leftBit v = true
  path : s.Together y z
  ay : s.A y
  ty : s.T y
  nby : ¬ s.B y
  ncy : ¬ s.C y
  bz : s.B z
  cz : s.C z
  naz : ¬ s.A z
  ntz : ¬ s.T z
  ju : s.Joint u
  jv : s.Joint v
  outU : s.T u ∨ ∃ j, s.G.Adj u j
  outV : s.C v ∨ ∃ j, s.G.Adj v j

theorem frame (h : s.High) : ∃ y z u v, s.Frame y z u v := by
  obtain ⟨y,z,l,r,p,a,t,b,c,b',c',a',t'⟩ := s.crossed01 (h red blue (by decide) (by decide) (by decide))
  obtain ⟨u,i,j,k⟩ := s.jointAt h false
  obtain ⟨v,m,n,o⟩ := s.jointAt h true
  exact ⟨y,z,u,v,l,r,i,m,p,a,t,b,c,b',c',a',t',j,n,k,o⟩

variable {y z u v : V}
theorem separation (w : s.Frame y z u v) :
    ¬ s.Together u v ∧ ¬ s.Together u y ∧ ¬ s.Together v y := by
  have a : s.leftBit u ≠ s.leftBit v := by simp [w.lu,w.rv]
  have b : s.leftBit u ≠ s.leftBit z := by simp [w.lu,w.rz]
  have c : s.leftBit v ≠ s.leftBit y := by simp [w.rv,w.ly]
  refine ⟨fun h => a (s.parity s.bitA s.bipA h (s.na u w.ju.1) (s.na v w.jv.1)),?_,
    fun h => c (s.parity s.bitA s.bipA h (s.na v w.jv.1) (s.na y w.ay))⟩
  intro h
  have q : s.Together u z := fun D cl i => w.path D cl (h D cl i)
  exact b (s.parity s.bitB s.bipB q (s.nb u w.ju.2) (s.nb z w.bz))

open Classical in
theorem four (w : s.Frame y z u v) : ({y,z,u,v} : Finset V).card = 4 := by
  have card : ({y,z,u,v} : Finset V).card = 4 := by
    have l := w.ly
    have r := w.rz
    have m := w.lu
    have n := w.rv
    have p := w.nby
    have q := w.naz
    have a := w.ju.2
    have b := w.jv.1
    have yz : y ≠ z := by grind
    have yu : y ≠ u := by grind
    have yv : y ≠ v := by grind
    have zu : z ≠ u := by grind
    have zv : z ≠ v := by grind
    have uv : u ≠ v := by grind
    simp [Finset.card_insert_of_notMem,yz,yu,yv,zu,zv,uv]
  exact card

theorem bound [Fintype V] (w : s.Frame y z u v) :
    s.hasC ∧ s.hasT ∧ 8 ≤ Fintype.card V + 4 := by
  classical
  have card := s.four w
  have le := Finset.card_le_univ ({y,z,u,v} : Finset V)
  exact ⟨(s.nc z w.cz).1,(s.nt y w.ty).1,by omega⟩

/-- Full edge list in the equality case. Frame supplies all four
terminal incidences of y,z and the a,b incidences of u,v. -/
theorem uniqueEight [Fintype V] (w : s.Frame y z u v)
    (eq : Fintype.card V + 4 = 8) :
    (∀ i, i = y ∨ i = z ∨ i = u ∨ i = v) ∧
    s.T u ∧ ¬ s.C u ∧ s.C v ∧ ¬ s.T v ∧
    ∀ i j, s.G.Adj i j ↔ (i = y ∧ j = z) ∨ (i = z ∧ j = y) := by
  classical
  have all : ({y,z,u,v} : Finset V) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ,s.four w]; omega)
  have cover : ∀ i, i = y ∨ i = z ∨ i = u ∨ i = v := by
    intro i
    have hi : i ∈ ({y,z,u,v} : Finset V) := by rw [all]; exact Finset.mem_univ i
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hi
  obtain ⟨uv,uy,vy⟩ := s.separation w
  have iso : ∀ k, ¬ s.Together k y → (k = u ∨ k = v) → ∀ i, ¬ s.G.Adj k i := by
    intro k ky kv i e
    have a := s.across e
    rcases cover i with rfl|rfl|rfl|rfl
    · exact ky a
    · exact ky (fun D cl b => s.backwards w.path D cl (a D cl b))
    · rcases kv with rfl|rfl
      · exact e.ne rfl
      · exact uv (s.backwards a)
    · rcases kv with rfl|rfl
      · exact uv a
      · exact e.ne rfl
  have iu := iso u uy (.inl rfl)
  have iv := iso v vy (.inr rfl)
  have tu := w.outU.resolve_right (fun ⟨i,e⟩ => iu i e)
  have cv := w.outV.resolve_right (fun ⟨i,e⟩ => iv i e)
  have cu : ¬ s.C u := fun a => Bool.false_ne_true (w.lu.symm.trans (s.nc u a).2)
  have tv : ¬ s.T v := fun a => Bool.false_ne_true ((s.nt v a).2.symm.trans w.rv)
  have yz : s.G.Adj y z := by
    by_contra no
    have ze : z = y := by
      refine w.path (fun i => i = y) ?_ rfl
      intro i j e h
      subst i
      rcases cover j with rfl|rfl|rfl|rfl
      · rfl
      · exact (no e).elim
      · exact (iu _ e.symm).elim
      · exact (iv _ e.symm).elim
    exact Bool.false_ne_true (w.ly.symm.trans ((congrArg s.leftBit ze.symm).trans w.rz))
  refine ⟨cover,tu,cu,cv,tv,?_⟩
  intro i j
  constructor
  · intro e
    have ni : i ≠ u := fun h => iu j (h ▸ e)
    have mi : i ≠ v := fun h => iv j (h ▸ e)
    have nj : j ≠ u := fun h => iu i (h ▸ e.symm)
    have mj : j ≠ v := fun h => iv i (h ▸ e.symm)
    have a := cover i
    have b := cover j
    have n := e.ne
    grind
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact yz
    · exact yz.symm

/-- A normalized three-colouring after deleting one exterior point.
All four terminals are now present by bound. -/
def Drop (i : V) (p : Ink × Ink) (f : V → Ink) : Prop :=
  p.1 ≠ blue ∧ p.2 ≠ red ∧ p.1 ≠ p.2 ∧
  (∀ j, j ≠ i → s.Fits p.1 p.2 f j) ∧
  (∀ j k, j ≠ i → k ≠ i → s.G.Adj j k → f j ≠ f k)

def Minimal : Prop := ∀ i, ∃ p f, s.Drop i p f

theorem splice (h : s.High) {i j : V} {p : Ink × Ink} {f g : V → Ink}
    (a : s.Drop i p f) (b : s.Drop j p g) : s.Together i j := by
  classical
  intro D cl di
  by_contra nj
  let F := fun k => if D k then g k else f k
  apply h p.1 p.2 a.1 a.2.1 a.2.2.1 F
  constructor
  · intro k
    by_cases e : D k
    · have n : k ≠ j := fun eq => nj (eq ▸ e)
      simpa only [Fits,F,if_pos e] using b.2.2.2.1 k n
    · have n : k ≠ i := fun eq => e (eq.symm ▸ di)
      simpa only [Fits,F,if_neg e] using a.2.2.2.1 k n
  · intro k l e
    by_cases d : D k
    · have m := cl k l e d
      have u : k ≠ j := fun eq => nj (eq ▸ d)
      have v' : l ≠ j := fun eq => nj (eq ▸ m)
      simpa only [F,if_pos d,if_pos m] using b.2.2.2.2 k l u v' e
    · have m : ¬ D l := fun x => d (cl l k e.symm x)
      have u : k ≠ i := fun eq => d (eq.symm ▸ di)
      have v' : l ≠ i := fun eq => m (eq.symm ▸ di)
      simpa only [F,if_neg d,if_neg m] using a.2.2.2.2 k l u v' e

def Legal (p : Ink × Ink) : Prop := p.1 ≠ blue ∧ p.2 ≠ red ∧ p.1 ≠ p.2

theorem threePatterns : ∀ p q r t : Ink × Ink, Legal p → Legal q → Legal r → Legal t →
    p ≠ q → p ≠ r → q ≠ r → p = t ∨ q = t ∨ r = t := by
  have list : ∀ p, Legal p →
      p = (red,blue) ∨ p = (red,gray) ∨ p = (gray,blue) := by
    rintro ⟨a,b⟩
    unfold Legal; cases a <;> cases b <;> decide
  intro p q r t i j k l
  have a := list p i
  have b := list q j
  have c := list r k
  have d := list t l
  grind

/-- In the critical case the three separated components exhaust Y. -/
theorem exactThree (h : s.High) (m : s.Minimal) (w : s.Frame y z u v) (i : V) :
    s.Together u i ∨ s.Together v i ∨ s.Together y i := by
  obtain ⟨a,b,c⟩ := s.separation w
  obtain ⟨p,f,hp⟩ := m u
  obtain ⟨q,g,hq⟩ := m v
  obtain ⟨r,k,hr⟩ := m y
  obtain ⟨t,l,ht⟩ := m i
  have pq : p ≠ q := by rintro rfl; exact a (s.splice h hp hq)
  have pr : p ≠ r := by rintro rfl; exact b (s.splice h hp hr)
  have qr : q ≠ r := by rintro rfl; exact c (s.splice h hq hr)
  rcases threePatterns p q r t ⟨hp.1,hp.2.1,hp.2.2.1⟩ ⟨hq.1,hq.2.1,hq.2.2.1⟩
      ⟨hr.1,hr.2.1,hr.2.2.1⟩ ⟨ht.1,ht.2.1,ht.2.2.1⟩ pq pr qr with e|e|e
  · subst t; exact .inl (s.splice h hp ht)
  · subst t; exact .inr (.inl (s.splice h hq ht))
  · subst t; exact .inr (.inr (s.splice h hr ht))

theorem main412 [Fintype V] (h : s.High) :
    s.hasC ∧ s.hasT ∧ 8 ≤ Fintype.card V + 4 ∧
    ∃ y z u v, s.Frame y z u v ∧ ¬ s.G.Reachable u v ∧
      ¬ s.G.Reachable u y ∧ ¬ s.G.Reachable v y := by
  obtain ⟨y,z,u,v,w⟩ := s.frame h
  obtain ⟨c,t,n⟩ := s.bound w
  obtain ⟨a,b,d⟩ := s.separation w
  exact ⟨c,t,n,y,z,u,v,w,fun e => a ((s.reach u v).mpr e),
    fun e => b ((s.reach u y).mpr e),fun e => d ((s.reach v y).mpr e)⟩

#print axioms main412
#print axioms uniqueEight
#print axioms exactThree
end Scene
end E628.P81

/- Rafael Jerônimo with Codex. Rank to terminal coordinates for E628-412/413.
   The ambient finite set K need not contain c,t a priori. -/
namespace E628.P81
open Ink Finset
variable {V : Type} {G : SimpleGraph V}

def Good {α : Type} (G : SimpleGraph V) (K : Finset V) (f : V → α) :=
  ∀ i ∈ K, ∀ j ∈ K, G.Adj i j → f i ≠ f j

theorem domain (K : Finset V) {n : ℕ} (pos : 0 < n) :
    (G.induce (K : Set V)).Colorable n ↔ ∃ f : V → Fin n, Good G K f := by
  classical
  constructor
  · rintro ⟨c⟩
    refine ⟨fun i => if e : i ∈ K then c ⟨i,e⟩ else ⟨0,pos⟩, ?_⟩
    intro i hi j hj e
    simp only [dif_pos hi,dif_pos hj]
    exact c.valid (SimpleGraph.induce_adj.mpr e)
  · rintro ⟨f,h⟩
    exact ⟨SimpleGraph.Coloring.mk (fun i => f i.val)
      (fun {i j} e => h i i.property j j.property (SimpleGraph.induce_adj.mp e))⟩

theorem twoBits {K : Finset V} (h : (G.induce (K : Set V)).Colorable 2) :
    ∃ f : V → Bool, Good G K f := by
  obtain ⟨f,p⟩ := (domain K (by decide : 0 < 2)).mp h
  refine ⟨fun i => decide (f i = 0), ?_⟩
  intro i u j v e
  have t := p i u j v e
  simp only [ne_eq, decide_eq_decide]
  omega

def value : Ink → Fin 3
  | red => 0
  | blue => 1
  | gray => 2

def norm (a b i : Fin 3) : Ink :=
  if i = a then red else if i = b then blue else gray

theorem normInj : ∀ a b : Fin 3, a ≠ b → ∀ i j, i ≠ j → norm a b i ≠ norm a b j := by
  decide

variable [DecidableEq V] {K : Finset V} {a b c t : V}
structure Rect (G : SimpleGraph V) (K : Finset V) (a b c t : V) : Prop where
  ma : a ∈ K
  mb : b ∈ K
  ab : G.Adj a b
  bc : G.Adj b c
  ct : G.Adj c t
  ta : G.Adj t a
  ac : ¬ G.Adj a c
  bt : ¬ G.Adj b t
  neac : a ≠ c
  nebt : b ≠ t

namespace Rect
variable (r : Rect G K a b c t)
abbrev outside (K : Finset V) (a b c t : V) := K \ {a,b,c,t}

def Matches (G : SimpleGraph V) (K : Finset V) (a b c t : V)
    (s : Scene ↥(outside K a b c t)) : Prop :=
  s.G = G.induce (↑(outside K a b c t) : Set V) ∧
  (s.hasC ↔ c ∈ K) ∧ (s.hasT ↔ t ∈ K) ∧
  (∀ i, s.A i ↔ G.Adj a i) ∧ (∀ i, s.B i ↔ G.Adj b i) ∧
  (∀ i, s.C i ↔ c ∈ K ∧ G.Adj c i) ∧ (∀ i, s.T i ↔ t ∈ K ∧ G.Adj t i)

include r
theorem build (d : (G.induce (↑(K \ {a,b}) : Set V)).Colorable 2)
    (p : (G.induce (↑(insert a (outside K a b c t)) : Set V)).Colorable 2)
    (q : (G.induce (↑(insert b (outside K a b c t)) : Set V)).Colorable 2) :
    ∃ s, Matches G K a b c t s := by
  obtain ⟨f,hf⟩ := twoBits d
  obtain ⟨g,hg⟩ := twoBits p
  obtain ⟨k,hk⟩ := twoBits q
  let Y := outside K a b c t
  let l := if c ∈ K then f c else !(f t)
  have sub (i : ↥Y) : i.val ∈ K \ {a,b} := by
    have m := i.property
    simp only [Y,outside,mem_sdiff,mem_insert,mem_singleton] at m ⊢
    tauto
  have mc (h : c ∈ K) : c ∈ K \ {a,b} := by simp [h,r.neac.symm,r.bc.ne.symm]
  have mt (h : t ∈ K) : t ∈ K \ {a,b} := by simp [h,r.ta.ne,r.nebt.symm]
  have inj (x y z : Bool) (h : x ≠ y) : decide (x ≠ z) ≠ decide (y ≠ z) := by
    revert h; cases x <;> cases y <;> cases z <;> decide +revert
  refine ⟨⟨G.induce (↑Y : Set V), fun i => G.Adj a i, fun i => G.Adj b i,
    fun i => c ∈ K ∧ G.Adj c i, fun i => t ∈ K ∧ G.Adj t i,
    c ∈ K,t ∈ K,fun i => decide (f i ≠ l), fun i => decide (g i ≠ g a),
    fun i => decide (k i ≠ k b), ?_,?_,?_,?_,?_,?_,?_⟩,by simp [Matches,Y]⟩
  · intro i j e
    exact inj _ _ _ (hf i (sub i) j (sub j) e)
  · intro i j e
    exact inj _ _ _ (hg i (mem_insert_of_mem i.property) j (mem_insert_of_mem j.property) e)
  · intro i j e
    exact inj _ _ _ (hk i (mem_insert_of_mem i.property) j (mem_insert_of_mem j.property) e)
  · intro i e
    exact decide_eq_true (hg a (mem_insert_self ..) i (mem_insert_of_mem i.property) e).symm
  · intro i e
    exact decide_eq_true (hk b (mem_insert_self ..) i (mem_insert_of_mem i.property) e).symm
  · rintro i ⟨m,e⟩
    have z := (hf c (mc m) i (sub i) e).symm
    exact ⟨m,by simp [l,m,z]⟩
  · rintro i ⟨m,e⟩
    refine ⟨m,?_⟩
    have z := hf t (mt m) i (sub i) e
    by_cases h : c ∈ K
    · have w := hf c (mc h) t (mt m) r.ct
      simp [l,h]
      have a : ∀ i j k : Bool, i ≠ j → j ≠ k → k = i := by decide
      exact a _ _ _ w z
    · simp [l,h]
      cases hi : f i <;> cases ht : f t <;> grind

set_option maxHeartbeats 1200000 in
theorem high {s} (m : Matches G K a b c t s)
    (h : ¬(G.induce (K : Set V)).Colorable 3) : s.High := by
  rintro i j ci tj ij f ⟨fits,good⟩
  obtain ⟨e,_,_,ha,hb,hc,ht⟩ := m
  let Y := outside K a b c t
  let F := fun v => if hv : v ∈ Y then f ⟨v,hv⟩ else
    if v = a then red else if v = b then blue else if v = c then i else j
  have aux (v : V) (hv : v ∈ K) : (v = a ∧ F v = red) ∨ (v = b ∧ F v = blue) ∨
      (v = c ∧ F v = i) ∨ (v = t ∧ F v = j) ∨
      ∃ w : ↥Y, v = w.val ∧ F v = f w := by
    by_cases u : v ∈ Y
    · exact .inr (.inr (.inr (.inr ⟨⟨v,u⟩,rfl,by simp [F,u]⟩)))
    · simp only [F,dif_neg u]
      simp only [Y,outside,mem_sdiff,mem_insert,mem_singleton] at u
      split_ifs <;> grind
  have cross (v : V) (hv : v ∈ K) (w : ↥Y) (adj : G.Adj v w) : F v ≠ f w := by
    rcases aux v hv with a'|b'|c'|t'|⟨z,rfl,pz⟩
    · exact a'.2 ▸ ((fits w).1 ((ha w).mpr (a'.1 ▸ adj))).symm
    · rw [b'.2]; exact ((fits w).2.1 ((hb w).mpr (b'.1 ▸ adj))).symm
    · rw [c'.2]; exact ((fits w).2.2.1 ((hc w).mpr ⟨c'.1 ▸ hv,c'.1 ▸ adj⟩)).symm
    · rw [t'.2]; exact ((fits w).2.2.2 ((ht w).mpr ⟨t'.1 ▸ hv,t'.1 ▸ adj⟩)).symm
    · rw [pz]; exact good z w (by rw [e]; exact adj)
  apply h
  apply (domain K (by decide : 0 < 3)).mpr
  refine ⟨fun v => value (F v),?_⟩
  intro x hx y hy ed
  have inj : ∀ u v, value u = value v → u = v := by intro u v; cases u <;> cases v <;> decide
  intro ee
  have eq := inj _ _ ee
  have ne := ed.ne
  have ac := r.ac
  have bt := r.bt
  have se := ed.symm
  rcases aux x hx with p|p|p|p|⟨w,rfl,pw⟩
  all_goals first | exact cross y hy w se (eq.symm.trans pw) | skip
  all_goals rcases aux y hy with u|u|u|u|⟨w,rfl,pw⟩
  all_goals first | exact cross x hx w ed (eq.trans pw) | grind


theorem minimal {s} (m : Matches G K a b c t s) (highS : s.High)
    (crit : ∀ i ∈ K, (G.induce (↑(K.erase i) : Set V)).Colorable 3) : s.Minimal := by
  obtain ⟨eg,mc,mt,ha,hb,hc,ht⟩ := m
  obtain ⟨cp,tp,_⟩ := s.main412 highS
  intro i
  have oi := i.property
  simp only [outside,mem_sdiff,mem_insert,mem_singleton] at oi
  obtain ⟨f,p⟩ := (domain _ (by decide : 0 < 3)).mp (crit i oi.1)
  have ma : a ∈ K.erase i.val := mem_erase.mpr ⟨(show i.val ≠ a by tauto).symm,r.ma⟩
  have mb : b ∈ K.erase i.val := mem_erase.mpr ⟨(show i.val ≠ b by tauto).symm,r.mb⟩
  have mx : c ∈ K.erase i.val := mem_erase.mpr ⟨(show i.val ≠ c by tauto).symm,mc.mp cp⟩
  have my : t ∈ K.erase i.val := mem_erase.mpr ⟨(show i.val ≠ t by tauto).symm,mt.mp tp⟩
  let F := fun j => norm (f a) (f b) (f j)
  have ab := p a ma b mb r.ab
  have ok : Good G (K.erase i.val) F :=
    fun j u k v e => normInj _ _ ab _ _ (p j u k v e)
  have redA : F a = red := by simp [F,norm]
  have blueB : F b = blue := by simp [F,norm,ab.symm]
  have rest (j : ↥(outside K a b c t)) (n : j ≠ i) : j.val ∈ K.erase i.val :=
    mem_erase.mpr ⟨fun h => n (Subtype.ext h),(mem_sdiff.mp j.property).1⟩
  refine ⟨(F c,F t),fun j => F j,?_,?_,ok c mx t my r.ct,?_,?_⟩
  · exact blueB ▸ (ok b mb c mx r.bc).symm
  · exact redA ▸ ok t my a ma r.ta
  · intro j ne
    have v := rest j ne
    exact ⟨fun u => redA ▸ ok _ v a ma ((ha j).mp u).symm,
      fun u => blueB ▸ ok _ v b mb ((hb j).mp u).symm,
      fun u => ok _ v c mx ((hc j).mp u).2.symm,
      fun u => ok _ v t my ((ht j).mp u).2.symm⟩
  · intro j k u v e
    rw [eg] at e
    exact ok _ (rest j u) _ (rest k v) e

theorem fromGraph (rank : (G.induce (K : Set V)).chromaticNumber = 4)
    (crit : ∀ i ∈ K, (G.induce (↑(K.erase i) : Set V)).Colorable 3)
    (d : (G.induce (↑(K \ {a,b}) : Set V)).Colorable 2)
    (p : (G.induce (↑(insert a (outside K a b c t)) : Set V)).Colorable 2)
    (q : (G.induce (↑(insert b (outside K a b c t)) : Set V)).Colorable 2) :
    c ∈ K ∧ t ∈ K ∧ 8 ≤ K.card ∧ ∃ s, Matches G K a b c t s ∧ s.High ∧
      s.Minimal ∧ K.card = Fintype.card ↥(outside K a b c t) + 4 := by
  obtain ⟨s,m⟩ := r.build d p q
  have not3 : ¬(G.induce (K : Set V)).Colorable 3 := by
    intro k
    have le := k.chromaticNumber_le
    rw [rank] at le
    exact (by decide : ¬(4 : ℕ∞) ≤ ↑(3 : ℕ)) le
  have hs := r.high m not3
  obtain ⟨cp,tp,n,_⟩ := s.main412 hs
  have mc := m.2.1.mp cp
  have mt := m.2.2.1.mp tp
  have sub : ({a,b,c,t} : Finset V) ⊆ K := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact r.ma
    · exact r.mb
    · exact mc
    · exact mt
  have count : K.card = Fintype.card ↥(outside K a b c t) + 4 := by
    have four : ({a,b,c,t} : Finset V).card = 4 := by
      simp [card_insert_of_notMem,r.ab.ne,r.neac,r.ta.ne.symm,r.bc.ne,r.nebt,r.ct.ne]
    rw [Fintype.card_coe,← four]
    exact (card_sdiff_add_card_eq_card sub).symm
  exact ⟨mc,mt,by omega,s,m,hs,r.minimal m hs crit,count⟩
#print axioms fromGraph
end Rect
end E628.P81


namespace E628.P81.Eight
/- Vertices 0..7 = a,b,c,t,y,z,u,v. -/
def fits {n : ℕ} (f : Fin 8 → Fin n) : Prop :=
    f 0 ≠ f 1 ∧
    f 0 ≠ f 3 ∧
    f 2 ≠ f 1 ∧
    f 2 ≠ f 3 ∧
    f 7 ≠ f 0 ∧
    f 7 ≠ f 2 ∧
    f 7 ≠ f 1 ∧
    f 6 ≠ f 0 ∧
    f 6 ≠ f 1 ∧
    f 6 ≠ f 3 ∧
    f 4 ≠ f 5 ∧
    f 4 ≠ f 0 ∧
    f 4 ≠ f 3 ∧
    f 5 ≠ f 2 ∧
    f 5 ≠ f 1
def after (d : Fin 8) (f : Fin 8 → Fin 3) : Prop :=
    (d = 0 ∨ d = 1 ∨ f 0 ≠ f 1) ∧
    (d = 0 ∨ d = 3 ∨ f 0 ≠ f 3) ∧
    (d = 2 ∨ d = 1 ∨ f 2 ≠ f 1) ∧
    (d = 2 ∨ d = 3 ∨ f 2 ≠ f 3) ∧
    (d = 7 ∨ d = 0 ∨ f 7 ≠ f 0) ∧
    (d = 7 ∨ d = 2 ∨ f 7 ≠ f 2) ∧
    (d = 7 ∨ d = 1 ∨ f 7 ≠ f 1) ∧
    (d = 6 ∨ d = 0 ∨ f 6 ≠ f 0) ∧
    (d = 6 ∨ d = 1 ∨ f 6 ≠ f 1) ∧
    (d = 6 ∨ d = 3 ∨ f 6 ≠ f 3) ∧
    (d = 4 ∨ d = 5 ∨ f 4 ≠ f 5) ∧
    (d = 4 ∨ d = 0 ∨ f 4 ≠ f 0) ∧
    (d = 4 ∨ d = 3 ∨ f 4 ≠ f 3) ∧
    (d = 5 ∨ d = 2 ∨ f 5 ≠ f 2) ∧
    (d = 5 ∨ d = 1 ∨ f 5 ≠ f 1)
def paint {n : ℕ} (a b c t y z u v : Fin n) (i : Fin 8) : Fin n :=
  match i with
  | 0 => a | 1 => b | 2 => c | 3 => t | 4 => y | 5 => z | 6 => u | 7 => v
set_option maxHeartbeats 4000000 in
theorem four : (∃ f : Fin 8 → Fin 4, fits f) ∧ (¬ ∃ f : Fin 8 → Fin 3, fits f) ∧
    (∀ d, ∃ f, after d f) := by
  refine ⟨⟨paint 0 1 0 1 2 3 2 2 , by unfold fits; decide⟩,?_,?_⟩
  · rintro ⟨f,h⟩
    unfold fits at h
    omega
  · intro d
    have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨paint 0 0 1 0 1 2 1 2 , by unfold after; decide⟩
    · exact ⟨paint 0 0 0 1 2 1 2 1 , by unfold after; decide⟩
    · exact ⟨paint 0 1 0 1 2 0 2 2 , by unfold after; decide⟩
    · exact ⟨paint 0 1 0 0 1 2 2 2 , by unfold after; decide⟩
    · exact ⟨paint 0 1 0 1 0 2 2 2 , by unfold after; decide⟩
    · exact ⟨paint 0 1 0 1 2 0 2 2 , by unfold after; decide⟩
    · exact ⟨paint 0 1 0 2 1 2 0 2 , by unfold after; decide⟩
    · exact ⟨paint 0 1 2 1 2 0 2 0 , by unfold after; decide⟩
#print axioms four
end E628.P81.Eight

/- E628-415. Minimal obstruction, pinned witnesses, and odd path. -/
namespace E628.P81.Scene
open Finset Ink
variable {V : Type} (s : Scene V)

def sub (F : Finset V) : Scene ↥F where
  G := s.G.induce (F : Set V)
  A i := s.A i
  B i := s.B i
  C i := s.C i
  T i := s.T i
  hasC := s.hasC
  hasT := s.hasT
  leftBit i := s.leftBit i
  bitA i := s.bitA i
  bitB i := s.bitB i
  bip i j := s.bip i j
  bipA i j := s.bipA i j
  bipB i j := s.bipB i j
  na i := s.na i
  nb i := s.nb i
  nc i := s.nc i
  nt i := s.nt i

def Works (F : Finset V) (i j : Ink) (f : V → Ink) :=
  (∀ k ∈ F, s.Fits i j f k) ∧ Good s.G F f
def Blocked (F : Finset V) := ∀ f, ¬ s.Works F red blue f

theorem toSub {F : Finset V} {i j} {f : V → Ink} (p : s.Works F i j f) :
    (s.sub F).Ext i j (fun k => f k) :=
  ⟨fun k => p.1 k k.property,fun k l => p.2 k k.property l l.property⟩

theorem fromSub {F : Finset V} {i j} {f : ↥F → Ink} (p : (s.sub F).Ext i j f) :
    ∃ g, s.Works F i j g := by
  classical
  refine ⟨fun k => if e : k ∈ F then f ⟨k,e⟩ else gray,?_,?_⟩
  · intro k e
    have q := p.1 ⟨k,e⟩
    simpa only [Fits,sub,dif_pos e] using q
  · intro a u b v e
    simp only [dif_pos u,dif_pos v]
    exact p.2 ⟨a,u⟩ ⟨b,v⟩ e

theorem least [Fintype V] [DecidableEq V] (h : s.High) :
    ∃ F, s.Blocked F ∧ ∀ i ∈ F, ∃ f, s.Works (F.erase i) red blue f := by
  classical
  let U := (univ : Finset (Finset V)).filter s.Blocked
  have m : (univ : Finset V) ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact fun f p => h red blue (by decide) (by decide) (by decide) f
      ⟨fun i => p.1 i (mem_univ i),fun i j => p.2 i (mem_univ i) j (mem_univ j)⟩
  obtain ⟨F,w,b⟩ := exists_min_image U Finset.card ⟨_,m⟩
  refine ⟨F,(mem_filter.mp w).2,?_⟩
  intro i hi
  by_contra! bad
  exact (card_erase_lt_of_mem hi).not_ge (b _ (mem_filter.mpr ⟨mem_univ _,bad⟩))

variable [DecidableEq V] {F : Finset V}
theorem connected (blocked : s.Blocked F)
    (drop : ∀ i ∈ F, ∃ f, s.Works (F.erase i) red blue f)
    (a b : ↥F) : (s.sub F).Together a b := by
  classical
  obtain ⟨f,p⟩ := drop a a.property
  obtain ⟨g,q⟩ := drop b b.property
  intro D cl da
  by_contra nb
  let R := fun i => ∃ e : i ∈ F, D ⟨i,e⟩
  have la : R a := ⟨a.property,da⟩
  have rb : ¬ R b := fun ⟨_,w⟩ => nb w
  have left (i) (e : i ∈ F) (u : R i) : i ∈ F.erase b.val :=
    mem_erase.mpr ⟨fun eq => rb (eq ▸ u),e⟩
  have right (i) (e : i ∈ F) (u : ¬ R i) : i ∈ F.erase a.val :=
    mem_erase.mpr ⟨fun eq => u (eq.symm ▸ la),e⟩
  have edge (i) (e : i ∈ F) (j) (d : j ∈ F) (k : s.G.Adj i j) (z : R i) : R j := by
    obtain ⟨_,u⟩ := z
    exact ⟨d,cl ⟨i,e⟩ ⟨j,d⟩ k u⟩
  apply blocked (fun i => if R i then g i else f i)
  constructor
  · intro i e
    by_cases ri : R i
    · simpa only [Fits,if_pos ri] using q.1 i (left i e ri)
    · simpa only [Fits,if_neg ri] using p.1 i (right i e ri)
  · intro i e j d k
    by_cases ri : R i
    · have rj := edge i e j d k ri
      simp only [if_pos ri,if_pos rj]
      exact q.2 i (left i e ri) j (left j d rj) k
    · have rj : ¬ R j := fun z => ri (edge j d i e k.symm z)
      simp only [if_neg ri,if_neg rj]
      exact p.2 i (right i e ri) j (right j d rj) k

omit [DecidableEq V] in
theorem parWalk {i j : V} (p : s.G.Walk i j) :
    (s.leftBit i = s.leftBit j ↔ p.length % 2 = 0) := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    have ne := s.bip _ _ e
    rw [SimpleGraph.Walk.length_cons]
    have w : s.leftBit a = s.leftBit c ↔ ¬ s.leftBit b = s.leftBit c := by
      cases l : s.leftBit a <;> cases r : s.leftBit b <;> cases t : s.leftBit c <;> grind
    rw [w,ih]
    omega

structure Piece (F : Finset V) : Prop where
  block : s.Blocked F
  repair : ∀ i ∈ F, ∃ f, s.Works (F.erase i) red blue f
  conn : ∀ a b, (s.sub F).Together a b
  sep : ∀ i ∈ F, ∀ j, s.Joint j → ¬ s.Together i j
  odd : ∃ y z : ↥F, s.A y ∧ s.T y ∧ ¬ s.B y ∧ ¬ s.C y ∧
    s.B z ∧ s.C z ∧ ¬ s.A z ∧ ¬ s.T z ∧
    ∃ p : (s.sub F).G.Walk y z, p.IsPath ∧ p.length % 2 = 1

theorem piece [Fintype V] (h : s.High) : ∃ F, s.Piece F := by
  obtain ⟨U,b,d⟩ := s.least h
  have c := s.connected b d
  have no : ∀ f, ¬ (s.sub U).Ext red blue f := by
    intro f p
    obtain ⟨g,q⟩ := s.fromSub p
    exact b g q
  obtain ⟨y,z,l,r,p,a,t,b',c',b1,c1,a1,t1⟩ := (s.sub U).crossed01 no
  obtain ⟨w,hw⟩ := (((s.sub U).reach y z).mp p).exists_isPath
  have len := (s.sub U).parWalk w
  rw [l,r] at len
  refine ⟨U,b,d,c,?_,y,z,a,t,b',c',b1,c1,a1,t1,w,hw,?_⟩
  · intro i m j hj ij
    have get (k : ↥U) : s.Together k j := by
      intro D cl dk
      exact ij D cl (c k ⟨i,m⟩ (fun v => D v) (fun a b e => cl a b e) dk)
    have e := s.parity s.bitA s.bipA (get y) (s.na _ a) (s.na _ hj.1)
    have f := s.parity s.bitB s.bipB (get z) (s.nb _ b1) (s.nb _ hj.2)
    exact Bool.false_ne_true (l.symm.trans ((e.trans f.symm).trans r))
  · simp at len
    omega


variable {u v : V}
omit [DecidableEq V] in
theorem bypass (w : ∀ i ∈ F, ¬ s.Joint i) (d : Bool) :
    ∃ f, s.Works F (if d then gray else red) (if d then blue else gray) f := by
  classical
  let f := fun i => if s.leftBit i = d then (if s.A i then blue else red) else gray
  refine ⟨f,?_,?_⟩
  · intro i e
    have a := w i e
    have b := s.nt i
    have c := s.nc i
    unfold Joint at a
    simp only [Fits,f]
    cases d <;> cases l : s.leftBit i <;> split_ifs <;> grind
  · intro i _ j _ e
    have a := s.bip i j e
    simp only [f]
    cases d <;> cases x : s.leftBit i <;> cases y : s.leftBit j <;> split_ifs <;> grind

theorem addPin {f : V → Ink} {c t : Ink} (p : s.Works F c t f)
    (away : ∀ i ∈ F, ¬ s.G.Adj i u) (pin : s.Fits c t (fun _ => gray) u) :
    ∃ g, s.Works (insert u F) c t g := by
  refine ⟨fun i => if i = u then gray else f i,?_,?_⟩
  · intro i m
    by_cases e : i = u
    · subst i
      simpa only [Fits,if_true] using pin
    · simpa only [Fits,if_neg e] using p.1 _ (mem_of_mem_insert_of_ne m e)
  · intro i a j b e
    by_cases hi : i = u
    · subst i
      exact (away j (mem_of_mem_insert_of_ne b e.ne.symm) e.symm).elim
    by_cases hj : j = u
    · subst j
      exact (away i (mem_of_mem_insert_of_ne a hi) e).elim
    simp only [if_neg hi,if_neg hj]
    exact p.2 _ (mem_of_mem_insert_of_ne a hi) _ (mem_of_mem_insert_of_ne b hj) e

theorem pinned (w : s.Piece F) (ju : s.Joint u) (jv : s.Joint v)
    (tu : s.T u) (cv : s.C v) (uv : ¬ s.G.Adj u v) :
    (s.sub (insert u (insert v F))).High ∧
    (s.sub (insert u (insert v F))).Minimal := by
  classical
  let H := insert u (insert v F)
  have ui : u ∈ H := mem_insert_self ..
  have vi : v ∈ H := mem_insert_of_mem (mem_insert_self ..)
  have ne : u ≠ v := by
    have a := (s.nt u tu).2
    have b := (s.nc v cv).2
    grind
  have no : ∀ i ∈ F, ¬ s.Joint i := fun i m j => w.sep i m i j (fun _ _ h => h)
  have au : ∀ i ∈ F, ¬ s.G.Adj i u := fun i m e => w.sep i m u ju (s.across e)
  have av : ∀ i ∈ F, ¬ s.G.Adj i v := fun i m e => w.sep i m v jv (s.across e)
  have cu : ¬ s.C u := fun p => Bool.false_ne_true ((s.nt u tu).2.symm.trans (s.nc u p).2)
  have tv : ¬ s.T v := fun p => Bool.false_ne_true ((s.nt v p).2.symm.trans (s.nc v cv).2)
  constructor
  · intro c t a b e f p
    obtain ⟨g,z⟩ := s.fromSub p
    have gu := z.1 u ui
    have gv := z.1 v vi
    have ct : c = red ∧ t = blue := by
      have x := ju.1
      have y := ju.2
      have m := jv.1
      have n := jv.2
      unfold Fits at gu gv
      cases c <;> cases t <;> cases i : g u <;> cases j : g v <;> grind
    rw [ct.1,ct.2] at z
    have subF (i) (m : i ∈ F) : i ∈ H := mem_insert_of_mem (mem_insert_of_mem m)
    exact w.block g ⟨fun i m => z.1 i (subF i m),
      fun i m j n => z.2 i (subF i m) j (subF j n)⟩
  · intro i
    have mk (c t : Ink) (l : Legal (c,t)) (f) (p : s.Works (H.erase i.val) c t f) :
        ∃ q g, (s.sub H).Drop i q g := by
      have rest (j : ↥H) (e : j ≠ i) := mem_erase.mpr
        (show j.val ≠ i.val ∧ j.val ∈ H from ⟨fun q => e (Subtype.ext q),j.property⟩)
      exact ⟨(c,t),fun j => f j,l.1,l.2.1,l.2.2,fun j e => p.1 _ (rest j e),
        fun j k a b => p.2 _ (rest j a) _ (rest k b)⟩
    by_cases hu : i.val = u
    · obtain ⟨f,p⟩ := s.bypass no false
      obtain ⟨g,q⟩ := s.addPin p av (by simp [Fits,tv])
      have nu : u ∉ F := fun m => no _ m ju
      apply mk red gray (by unfold Legal; decide) g
      simpa [H,hu,ne,ne.symm,nu] using q
    by_cases hv : i.val = v
    · obtain ⟨f,p⟩ := s.bypass no true
      obtain ⟨g,q⟩ := s.addPin p au (by simp [Fits,cu])
      have nv : v ∉ F := fun m => no _ m jv
      apply mk gray blue (by unfold Legal; decide) g
      simpa [H,hv,ne,ne.symm,nv,erase_insert_of_ne] using q
    have mi := mem_of_mem_insert_of_ne (mem_of_mem_insert_of_ne i.property hu) hv
    obtain ⟨f,p⟩ := w.repair _ mi
    obtain ⟨g,q⟩ := s.addPin (u:=v) p (fun j d => av j (mem_of_mem_erase d)) (by simp [Fits])
    have free : ∀ j ∈ insert v (F.erase i.val), ¬ s.G.Adj j u := by
      intro j m e
      rcases mem_insert.mp m with rfl|d
      · exact uv e.symm
      · exact au _ (mem_of_mem_erase d) e
    obtain ⟨k,r⟩ := s.addPin q free (by simp [Fits])
    apply mk red blue (by unfold Legal; decide) k
    simpa [H,hu,hv,Ne.symm hu,Ne.symm hv,erase_insert_of_ne] using r

#print axioms piece
#print axioms pinned
end E628.P81.Scene


namespace E628.P81.Scene
open Ink
variable {V : Type} (s : Scene V)
/-- A certificate on all coordinates except one specified terminal.
    No constraints on the dummy ink assigned to the missing point. -/
def omitTip (d : Fin 4) (a b c t : Ink) (f : V → Ink) : Prop :=
  (d ≠ 0 → d ≠ 1 → a ≠ b) ∧ (d ≠ 1 → d ≠ 2 → b ≠ c) ∧
  (d ≠ 2 → d ≠ 3 → c ≠ t) ∧ (d ≠ 3 → d ≠ 0 → t ≠ a) ∧
  (∀ i, (d ≠ 0 → s.A i → f i ≠ a) ∧ (d ≠ 1 → s.B i → f i ≠ b) ∧
    (d ≠ 2 → s.C i → f i ≠ c) ∧ (d ≠ 3 → s.T i → f i ≠ t)) ∧
  ∀ i j, s.G.Adj i j → f i ≠ f j

theorem terminal (d : Fin 4) : ∃ a b c t f, s.omitTip d a b c t f := by
  let l := fun i => if s.leftBit i then blue else red
  have pc (i j) (e : s.G.Adj i j) : l i ≠ l j := by
    have h := s.bip i j e
    unfold l
    grind
  have C (i) (m : s.C i) : l i ≠ red := by simp [l,(s.nc i m).2]
  have T (i) (m : s.T i) : l i ≠ blue := by simp [l,(s.nt i m).2]
  have g (i) : l i ≠ gray := by unfold l; grind
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact ⟨gray,gray,red,blue,l,by decide,by decide,by decide,by decide,
      fun i => ⟨by simp,fun _ _ => g i,fun _ => C i,fun _ => T i⟩,pc⟩
  · exact ⟨gray,gray,red,blue,l,by decide,by decide,by decide,by decide,
      fun i => ⟨fun _ _ => g i,by simp,fun _ => C i,fun _ => T i⟩,pc⟩
  · refine ⟨red,blue,red,blue,(fun i => if s.bitA i then gray else red),
      by decide,by decide,by decide,by decide,?_,?_⟩
    · intro i
      have := s.na i
      grind
    · intro i j e
      have := s.bipA i j e
      grind
  · refine ⟨red,blue,red,blue,(fun i => if s.bitB i then gray else blue),
      by decide,by decide,by decide,by decide,?_,?_⟩
    · intro i
      have := s.nb i
      grind
    · intro i j e
      have := s.bipB i j e
      grind

/-- Each legal pattern is repaired on deletion in exactly one component. -/
theorem repaired (h : s.High) (m : s.Minimal) {p : Ink × Ink} (l : Legal p) :
    ∃ i f, s.Drop i p f ∧ ∀ j g, s.Drop j p g → s.Together i j := by
  obtain ⟨y,z,u,v,w⟩ := s.frame h
  obtain ⟨a,b,c⟩ := s.separation w
  obtain ⟨p₁,f,hp⟩ := m u
  obtain ⟨p₂,g,hq⟩ := m v
  obtain ⟨p₃,k,hr⟩ := m y
  have pq : p₁ ≠ p₂ := by rintro rfl; exact a (s.splice h hp hq)
  have pr : p₁ ≠ p₃ := by rintro rfl; exact b (s.splice h hp hr)
  have qr : p₂ ≠ p₃ := by rintro rfl; exact c (s.splice h hq hr)
  rcases threePatterns p₁ p₂ p₃ p ⟨hp.1,hp.2.1,hp.2.2.1⟩ ⟨hq.1,hq.2.1,hq.2.2.1⟩
      ⟨hr.1,hr.2.1,hr.2.2.1⟩ l pq pr qr with rfl|rfl|rfl
  · exact ⟨u,f,hp,fun _ _ => s.splice h hp⟩
  · exact ⟨v,g,hq,fun _ _ => s.splice h hq⟩
  · exact ⟨y,k,hr,fun _ _ => s.splice h hr⟩

#print axioms terminal
#print axioms repaired
end E628.P81.Scene

/- E628-414. The two copies are encoded by two functions and the apex by a color.
The proof includes the switch used in the P82 control. -/
namespace E628.Switch
variable {V : Type}
def Proper (R : V → V → Prop) {C : Type} (f : V → C) :=
  ∀ i j, R i j → f i ≠ f j

/-- The graph with original vertices, copies and apex. -/
inductive Lift (R : V → V → Prop) : Option (Bool × V) → Option (Bool × V) → Prop where
  | orig {i j} : R i j → Lift R (some (false,i)) (some (false,j))
  | one {i j} : R i j → Lift R (some (true,i)) (some (false,j))
  | two {i j} : R i j → Lift R (some (false,i)) (some (true,j))
  | tip (i) : Lift R none (some (true,i))
  | rev (i) : Lift R (some (true,i)) none

def Hard (R : V → V → Prop) (n : ℕ) := ∀ f : V → Fin n, ¬ Proper R f

theorem lift {n : ℕ} {R : V → V → Prop} (h : Hard R n) : Hard (Lift R) (n+1) := by
  intro f p
  let a := f none
  let g := fun i => if f (some (false,i)) = a then f (some (true,i)) else f (some (false,i))
  have miss (i) : g i ≠ a := by
    have t : f (some (true,i)) ≠ a := p _ _ (.rev i)
    simp only [g]
    split <;> assumption
  let z := fun i => if (g i).val < a.val then (g i).val else (g i).val - 1
  have bound (i) : z i < n := by
    have m := miss i
    unfold z
    split <;> omega
  apply h (fun i => ⟨z i,bound i⟩)
  intro i j e eq
  have val : z i = z j := congrArg Fin.val eq
  have equal : g i = g j := by
    have a1 := miss i
    have a2 := miss j
    unfold z at val
    split_ifs at val <;> omega
  have q := p _ _ (.orig e)
  have b := p _ _ (.one e)
  have c := p _ _ (.two e)
  simp only [g] at equal
  split_ifs at equal <;> grind

def atom (a b : Bool) := a ≠ b
theorem base : Hard atom 1 :=
  fun f p => p false true (by unfold atom; decide) (Subsingleton.elim _ _)

theorem six : Hard (Lift (Lift (Lift (Lift atom)))) 5 :=
  lift (lift (lift (lift base)))

variable {C : Type} {R : V → V → Prop}
def Broken (R : V → V → Prop) (p q : V) (f : V → C) :=
  ∀ i j, R i j → (i ≠ p ∨ j ≠ q) → (i ≠ q ∨ j ≠ p) → f i ≠ f j

theorem force {n : ℕ} {p q : V} {f : V → Fin n}
    (h : Hard R n) (b : Broken R p q f) : f p = f q := by
  by_contra ne
  apply h f
  intro i j e
  by_cases a : i = p ∧ j = q
  · rw [a.1,a.2]; exact ne
  by_cases c : i = q ∧ j = p
  · rw [c.1,c.2]; exact Ne.symm ne
  exact b i j e (by tauto) (by tauto)

theorem unequal {n : ℕ} {p q : V} {f : V → Fin n} {z : Fin n}
    (h : Hard R n) (b : Broken R p q f) (edge : f q ≠ z) : f p ≠ z :=
  (force h b).symm ▸ edge

def layer (f : V → C) (c : C) : Option (Bool × V) → C
  | none => c
  | some (_,i) => f i

theorem realise {f : V → C} (p : Proper R f) (t : V)
    (only : ∀ i, f i = f t → i = t) :
    Broken (Lift R) none (some (true,t)) (layer f (f t)) ∧
    layer f (f t) none = layer f (f t) (some (true,t)) := by
  refine ⟨?_,rfl⟩
  intro i j e a b
  cases e with
  | orig h | one h | two h => exact p _ _ h
  | tip k => exact fun u => a.elim (fun n => n rfl) (fun n => n (by rw [only k (Eq.symm u)]))
  | rev k => exact fun u => b.elim (fun n => n (by rw [only k u])) (fun n => n rfl)

theorem switchOff {f : V → C} {w : V} {c t : C}
    (d : ∀ i j, R i j → i ≠ w → j ≠ w → f i ≠ f j)
    (free : ∀ i, i ≠ w → f i ≠ c) (ne : t ≠ c) :
    ∃ g : Option (Bool × V) → C, g none = t ∧ (∀ i, g (some (true,i)) = c) ∧
      ∀ i j, Lift R i j → i ≠ some (false,w) → j ≠ some (false,w) → g i ≠ g j := by
  let g : Option (Bool × V) → C
    | none => t
    | some (true,_) => c
    | some (false,k) => f k
  refine ⟨g,rfl,fun _ => rfl,?_⟩
  intro i j e a b
  cases e with
  | orig h => exact d _ _ h (by grind) (by grind)
  | one _ => exact (free _ (by grind)).symm
  | two _ => exact free _ (by grind)
  | tip _ => exact ne
  | rev _ => exact ne.symm

#print axioms six
#print axioms force
#print axioms unequal
#print axioms realise
#print axioms switchOff
end E628.Switch


/- E628 P82. Identifying a pair means deleting q after its neighborhood
   has been transferred to p. All vertex sets are induced. -/
namespace E628.P82
open Finset E628.P81
variable {V : Type} {G : SimpleGraph V} {U S K : Finset V} {p q y : V}
def Can (G : SimpleGraph V) (U : Finset V) (n : ℕ) :=
  ∃ f : V → Fin n, Good G U f
def Rank (G : SimpleGraph V) (U : Finset V) (n : ℕ) :=
  (G.induce (↑U : Set V)).chromaticNumber = (n : ℕ∞)

theorem rankIff {n : ℕ} (pos : 0 < n) :
    Rank G U (n+1) ↔ Can G U (n+1) ∧ ¬ Can G U n := by
  unfold Rank Can
  rw [Nat.cast_add,Nat.cast_one,SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable,
    domain _ (Nat.succ_pos _),domain _ pos]

theorem down {n : ℕ} (h : Can G U n) (sub : K ⊆ U) : Can G K n := by
  obtain ⟨f,b⟩ := h
  exact ⟨f,fun i a j c => b i (sub a) j (sub c)⟩

theorem missing {n : ℕ} {f : V → Fin n} (card : S.card = n) (col : Fin n)
    (miss : ∀ i ∈ S, f i ≠ col) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ f p = f q := by
  have h := card_erase_lt_of_mem (mem_univ col)
  rw [card_univ,Fintype.card_fin] at h
  exact exists_ne_map_eq_of_card_lt_of_maps_to (h.trans_eq card.symm)
    (fun i hi => mem_erase.mpr ⟨miss i hi,mem_univ _⟩)

variable [DecidableEq V]
def fuse (p q i : V) := if i = q then p else i

def merge (G : SimpleGraph V) (p q : V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ∃ a b, fuse p q a = i ∧ fuse p q b = j ∧ G.Adj a b
  symm := ⟨by rintro i j ⟨n,a,b,e,d,h⟩; exact ⟨n.symm,b,a,d,e,h.symm⟩⟩
  loopless := ⟨fun _ e => e.1 rfl⟩

theorem projected (mp : p ∈ U) (mq : q ∈ U) (ne : p ≠ q) (non : ¬ G.Adj p q)
    {n : ℕ} :
    Can (merge G p q) (U.erase q) n ↔ ∃ f : V → Fin n, Good G U f ∧ f p = f q := by
  constructor
  · rintro ⟨f,h⟩
    have mem (i : V) (m : i ∈ U) : fuse p q i ∈ U.erase q := by
      unfold fuse
      split <;> simp_all
    refine ⟨fun i => f (fuse p q i),?_,by simp [fuse,ne]⟩
    intro i mi j mj e
    apply h _ (mem i mi) _ (mem j mj)
    refine ⟨?_,i,j,rfl,rfl,e⟩
    have r := e.symm
    have s := e.ne
    unfold fuse
    split_ifs <;> grind
  · rintro ⟨f,h,eq⟩
    refine ⟨f,?_⟩
    rintro i mi j mj ⟨_,a,b,rfl,rfl,e⟩
    have mem (v) (m : fuse p q v ∈ U.erase q) : v ∈ U := by
      have z := mem_of_mem_erase m
      unfold fuse at z
      split at z <;> grind
    have val (v) : f (fuse p q v) = f v := by unfold fuse; split <;> grind
    rw [val,val]
    exact h a (mem a mi) b (mem b mj) e

theorem extra {n : ℕ} (paint : Can G U n) (non : ¬ G.Adj p q) :
    ∃ f : V → Fin (n+1), Good G U f ∧ f p = f q := by
  obtain ⟨f,h⟩ := paint
  refine ⟨fun i => if i = p ∨ i = q then Fin.last n else (f i).castSucc,?_,by simp⟩
  intro i a j b e
  have d := e.ne
  have c := e.symm
  have w := h i a j b e
  dsimp only
  split_ifs
  · grind
  · exact (Fin.castSucc_ne_last _).symm
  · exact Fin.castSucc_ne_last _
  · exact fun eq => w (Fin.castSucc_injective _ eq)

def Critical (G : SimpleGraph V) (K : Finset V) (n : ℕ) :=
  Rank G K (n+1) ∧ ∀ y ∈ K, Can G (K.erase y) n

theorem core {n : ℕ} (pos : 0 < n) (h : Rank G U (n+1)) :
    ∃ K ⊆ U, Critical G K n := by
  classical
  obtain ⟨col,z⟩ := (rankIff pos).mp h
  let L := U.powerset.filter fun T => ¬ Can G T n
  have m : U ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),z⟩
  obtain ⟨K,k,a⟩ := exists_min_image L Finset.card ⟨_,m⟩
  obtain ⟨s,b⟩ := mem_filter.mp k
  have u := mem_powerset.mp s
  refine ⟨K,u,(rankIff pos).mpr ⟨down col u,b⟩,?_⟩
  intro v hv
  by_contra bad
  exact (card_erase_lt_of_mem hv).not_ge
    (a _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans u),bad⟩))

/-- The critical set is fixed before quantifying over all monochromatic deletions. -/
theorem group {n : ℕ} (pos : 0 < n) (mp : p ∈ U) (mq : q ∈ U)
    (ne : p ≠ q) (non : ¬ G.Adj p q) (paint : Can G U n)
    (force : ∀ f : V → Fin n, Good G U f → f p ≠ f q) :
    Rank (merge G p q) (U.erase q) (n+1) ∧
    (∃ K ⊆ U.erase q, Critical (merge G p q) K n) ∧
    ∀ K ⊆ U.erase q, ¬ Can (merge G p q) K n →
    ∀ y, y ≠ p → y ≠ q → ∀ f : V → Fin n, Good G (U.erase y) f → f p = f q → y ∈ K := by
  have h : Rank (merge G p q) (U.erase q) (n+1) := by
    apply (rankIff pos).mpr
    refine ⟨(projected mp mq ne non).mpr (extra paint non),?_⟩
    intro bad
    obtain ⟨f,b,c⟩ := (projected mp mq ne non).mp bad
    exact force f b c
  refine ⟨h,core pos h,?_⟩
  intro K s high w wp wq f good eq
  have a := mem_erase.mpr ⟨wp.symm,mp⟩
  have b := mem_erase.mpr ⟨wq.symm,mq⟩
  have use := (projected a b ne non).mpr ⟨f,good,eq⟩
  by_contra out
  apply high (down use ?_)
  intro i e
  have m := mem_erase.mp (s e)
  exact mem_erase.mpr ⟨m.1,mem_erase.mpr ⟨fun l => out (l ▸ e),m.2⟩⟩

#print axioms missing
#print axioms group
end E628.P82


/- E628 P82. Finite palette versions, compatible with TihanySeparator.Proper. -/
namespace E628.P82
open Finset E628.P81
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {W E D T I : Finset V} {k : ℕ} {f g : V → Fin k}

def Change (W E D : Finset V) (f g : V → Fin k) :=
  ((W \ E) \ D).filter (fun v => f v ≠ g v)
def Stable (G : SimpleGraph V) (I : Finset V) := ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b
def Covers (G : SimpleGraph V) (E D T : Finset V) (f g : V → Fin k) :=
  ∀ a ∈ E, ∀ b ∈ D, G.Adj a b → g a = f b → a ∈ T ∨ b ∈ T

theorem addColors {j : ℕ} (p : Can G (W \ I) k) (q : Can G I j) : Can G W (k+j) := by
  obtain ⟨a,p⟩ := p
  obtain ⟨b,q⟩ := q
  let u := fun v => (⟨(a v).val,by omega⟩ : Fin (k+j))
  let z := fun v => (⟨k+(b v).val,by omega⟩ : Fin (k+j))
  refine ⟨fun v => if v ∈ I then z v else u v,?_⟩
  intro v m w n e
  dsimp only
  have sep (i l) : z i ≠ u l := by
    intro eq
    have : k + (b i).val = (a l).val := congrArg Fin.val eq
    omega
  split_ifs with x y y
  · intro h
    have : k + (b v).val = k + (b w).val := congrArg Fin.val h
    exact q v x w y e (by omega)
  · exact sep _ _
  · exact (sep _ _).symm
  · intro h
    exact p v (mem_sdiff.mpr ⟨m,x⟩) w (mem_sdiff.mpr ⟨n,y⟩) e (Fin.ext (congrArg (@Fin.val (k+j)) h))

theorem twoStable (i : Stable G I) (t : Stable G T) : Can G (I ∪ T) 2 := by
  refine ⟨fun v => if v ∈ I then 0 else 1,?_⟩
  intro a ha b hb e
  dsimp only
  split_ifs with x y y
  · exact (i _ x _ y e).elim
  · decide
  · decide
  · exact (t _ ((mem_union.mp ha).resolve_left x) _ ((mem_union.mp hb).resolve_left y) e).elim

theorem paste (dj : Disjoint E D) (p : Good G (W \ E) f) (q : Good G (W \ D) g)
    (cover : Covers G E D T f g) : Can G (W \ (Change W E D f g ∪ T)) k := by
  let U := W \ (Change W E D f g ∪ T)
  have left (i) (m : i ∈ U) (a : i ∈ E) : i ∈ W \ D :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,fun b => disjoint_left.mp dj a b⟩
  have right (i) (m : i ∈ U) (a : i ∉ E) : i ∈ W \ E :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,a⟩
  have cross (i) (m : i ∈ U) (j) (n : j ∈ U) (e : G.Adj i j) (a : i ∈ E) (b : j ∉ E) :
      g i ≠ f j := by
    intro eq
    by_cases d : j ∈ D
    · rcases cover i a j d e eq with x|x
      · exact (mem_sdiff.mp m).2 (mem_union_right _ x)
      · exact (mem_sdiff.mp n).2 (mem_union_right _ x)
    have same : f j = g j := by
      by_contra bad
      exact (mem_sdiff.mp n).2 (mem_union_left _
        (mem_filter.mpr ⟨mem_sdiff.mpr ⟨right j n b,d⟩,bad⟩))
    exact q i (left i m a) j (mem_sdiff.mpr ⟨(mem_sdiff.mp n).1,d⟩) e (eq.trans same)
  refine ⟨fun v => if v ∈ E then g v else f v,?_⟩
  intro i m j n e
  dsimp only
  split_ifs with a b b
  · exact q _ (left i m a) _ (left j n b) e
  · exact cross _ m _ n e a b
  · exact (cross _ n _ m e.symm b a).symm
  · exact p _ (right i m a) _ (right j n b) e

theorem price (high : ¬ Can G W (k+2)) (dj : Disjoint E D)
    (p : Good G (W \ E) f) (q : Good G (W \ D) g)
    (cover : Covers G E D T f g) : ¬ Can G (Change W E D f g ∪ T) 2 :=
  fun c => high (addColors (paste dj p q cover) c)

def Common (G : SimpleGraph V) (E : Finset V) (v : V) := ∀ i ∈ E, G.Adj v i

/-- The usual common-color witness, via recoloring into three slots. -/
theorem allFive {a b c : V} (high : ¬ Can G W 7)
    (F : V → Fin 5) (col : Good G (W \ {a,b,c}) F) (i : Fin 5) :
    ∃ v ∈ W \ {a,b,c}, Common G {a,b,c} v ∧ F v = i := by
  classical
  by_contra no
  let old := fun v => (F v).castSucc.castSucc
  let d := i.castSucc.castSucc
  let A := fun v => v = a ∨ (v ∈ W \ {a,b,c} ∧ F v = i ∧ ¬ G.Adj v a)
  let B := fun v => v = b ∨ (v ∈ W \ {a,b,c} ∧ F v = i ∧ ¬ G.Adj v b)
  let C := fun v => v = c ∨ (v ∈ W \ {a,b,c} ∧ F v = i ∧ ¬ G.Adj v c)
  have stable (x : V) {v w : V} (e : G.Adj v w)
      (u : v = x ∨ (v ∈ W \ {a,b,c} ∧ F v = i ∧ ¬ G.Adj v x))
      (t : w = x ∨ (w ∈ W \ {a,b,c} ∧ F w = i ∧ ¬ G.Adj w x)) : False := by
    have l := e.ne
    have q := e.symm
    rcases u with u|⟨u,z,un⟩ <;> rcases t with t|⟨t,r,tn⟩ <;> first | exact col v u w t e (z.trans r.symm) | grind
  have rest (v) (m : v ∈ W) (x : ¬ A v) (y : ¬ B v) (z : ¬ C v) :
      v ∈ W \ {a,b,c} ∧ F v ≠ i := by
    have m' : v ∈ W \ {a,b,c} := by
      simp only [mem_sdiff,mem_insert,mem_singleton]
      exact ⟨m,fun h => h.elim (fun e => x (.inl e)) (fun e =>
        e.elim (fun h' => y (.inl h')) (fun h' => z (.inl h')))⟩
    refine ⟨m',fun eq => no ⟨v,m',?_,eq⟩⟩
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    unfold A at x
    unfold B at y
    unfold C at z
    grind
  have oldSmall (v) : (old v).val < 5 := (F v).isLt
  have eqOld (v w) (h : old v = old w) : F v = F w := Fin.ext (congrArg (@Fin.val 7) h)
  have diff (v) (m : v ∈ W) (x : ¬ A v) (y : ¬ B v) (z : ¬ C v) : old v ≠ d :=
    fun h => (rest v m x y z).2 (Fin.ext (congrArg (@Fin.val 7) h))
  apply high
  refine ⟨fun v => if A v then d else if B v then 5 else if C v then 6 else old v,?_⟩
  intro v m w n e
  have av := @stable a v w e
  have bv := @stable b v w e
  have cv := @stable c v w e
  change A v → A w → False at av
  change B v → B w → False at bv
  change C v → C w → False at cv
  have x := diff v m
  have y := diff w n
  have u := oldSmall v
  have t := oldSmall w
  have sd : d.val < 5 := i.isLt
  have vv := rest v m
  have ww := rest w n
  have both (p1 : ¬ A v) (p2 : ¬ B v) (p3 : ¬ C v) (r1 : ¬ A w) (r2 : ¬ B w) (r3 : ¬ C w) :
      old v ≠ old w :=
    fun h => col _ (vv p1 p2 p3).1 _ (ww r1 r2 r3).1 e (eqOld _ _ h)
  dsimp only
  split_ifs <;> first | omega | grind

/-- Every point of an odd hole sees the whole palette. Only the
bipartiteness of the graph left after its deletion is needed. -/
theorem hole {v : V} (high : ¬ Can G W (k+2)) (p : Good G (W \ E) f)
    (small : Can G (E.erase v) 2) (i : Fin k) :
    ∃ u ∈ W \ E, G.Adj v u ∧ f u = i := by
  by_contra bad
  refine high (addColors (I:=E.erase v) ?_ small)
  refine ⟨fun u => if u = v then i else f u,?_⟩
  intro a ma b mb e
  have sub (u) (m : u ∈ W \ E.erase v) (ne : u ≠ v) : u ∈ W \ E :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,fun h => (mem_sdiff.mp m).2 (mem_erase.mpr ⟨ne,h⟩)⟩
  dsimp only
  split_ifs with a' b' b'
  · exact (e.ne (a'.trans b'.symm)).elim
  · subst a; exact fun x => bad ⟨b,sub b mb b',e,x.symm⟩
  · subst b; exact fun x => bad ⟨a,sub a ma a',e.symm,x⟩
  · exact p _ (sub _ ma a') _ (sub _ mb b') e

#print axioms price
#print axioms allFive
#print axioms hole
end E628.P82


namespace E628.P82
open Finset E628.P81
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {W E D T : Finset V} {f g : V → Fin 5}

/-- Repaint all common neighbors carrying i simultaneously. Either the spectrum
is lost, or a directed disagreement edge reaches a color outside g(E). -/
theorem hit (p : Good G (W \ E) f) (q : Good G (W \ D) g)
    (ew : E ⊆ W) (dj : Disjoint E D)
    (avoid : ∀ w ∈ D, ¬ Common G E w)
    (matchCol : ∀ w ∈ D, ∃ a ∈ E, g a = f w)
    (spectrum : ∀ F : V → Fin 5, Good G (W \ E) F → ∀ i,
      ∃ w ∈ W \ E, Common G E w ∧ F w = i)
    (a : V) (ha : a ∈ E) :
    ∃ w ∈ Change W E D f g, ∃ v ∈ Change W E D f g,
      Common G E w ∧ f w = g a ∧ G.Adj w v ∧ g w = f v ∧ ∀ t ∈ E, f v ≠ g t := by
  classical
  let J := fun w => Common G E w ∧ f w = g a
  have out (w) (j : J w) : w ∉ D := fun d => avoid w d j.1
  have fresh (w) (m : w ∈ W \ E) (j : J w) (t) (e : t ∈ E) : g w ≠ g t :=
    q w (mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,out w j⟩) t
      (mem_sdiff.mpr ⟨ew e,disjoint_left.mp dj e⟩) (j.1 t e)
  have event : ∃ w ∈ W \ E, ∃ v ∈ W \ E, J w ∧ G.Adj w v ∧ g w = f v := by
    by_contra bad
    let F := fun w => if J w then g w else f w
    have ok : Good G (W \ E) F := by
      intro i m j n e
      unfold F
      split_ifs with x y y
      · exact q i (mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,out i x⟩)
          j (mem_sdiff.mpr ⟨(mem_sdiff.mp n).1,out j y⟩) e
      · exact fun eq => bad ⟨i,m,j,n,x,e,eq⟩
      · exact fun eq => bad ⟨j,n,i,m,y,e.symm,eq.symm⟩
      · exact p i m j n e
    obtain ⟨i,m,c,u⟩ := spectrum F ok (g a)
    unfold F at u
    split at u
    · exact fresh i m (by assumption) a ha u
    · exact (show ¬ J i by assumption) ⟨c,u⟩
  obtain ⟨w,m,v,n,j,e,eq⟩ := event
  have vn : v ∉ D := by
    intro d
    obtain ⟨k,hk,h⟩ := matchCol v d
    exact fresh w m j k hk (eq.trans h.symm)
  have vd : f v ≠ g v := fun u => q w (mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,out w j⟩)
    v (mem_sdiff.mpr ⟨(mem_sdiff.mp n).1,vn⟩) e (eq.trans u)
  have wd : f w ≠ g w := fun u => fresh w m j a ha (u.symm.trans j.2)
  exact ⟨w,mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,out w j⟩,wd⟩,
    v,mem_filter.mpr ⟨mem_sdiff.mpr ⟨n,vn⟩,vd⟩,j.1,j.2,e,eq,
    fun t h u => fresh w m j t h (eq.trans u)⟩

theorem pairStable {a b : V} (h : ¬ G.Adj a b) : Stable G {a,b} := by
  intro i m j n e
  have z := e.ne
  have u := e.symm
  simp only [mem_insert,mem_singleton] at m n
  grind

/- Excludes independent disagreements for both paintings and every relabeling,
including the matching with three color conflicts. -/
set_option maxHeartbeats 1800000 in
theorem forceEdge {a t y b c z : V}
    (he : E = {a,t,y}) (hd : D = {b,c,z}) (ew : E ⊆ W)
    (dj : Disjoint E D) (high : ¬ Can G W 7)
    (p : Good G (W \ E) f) (q : Good G (W \ D) g)
    (ac : ¬ G.Adj a c) (az : ¬ G.Adj a z)
    (tb : ¬ G.Adj t b) (tz : ¬ G.Adj t z)
    (yb : ¬ G.Adj y b) (yc : ¬ G.Adj y c) :
    ∃ w ∈ Change W E D f g, ∃ v ∈ Change W E D f g, G.Adj w v := by
  subst E D
  by_contra! no
  have st : Stable G (Change W {a,t,y} {b,c,z} f g) := no
  have forbid (T : Finset V) (u : Stable G T) (l : Covers G {a,t,y} {b,c,z} T f g) :=
    price (k:=5) high dj p q l (twoStable st u)
  have m1 : g a = f b := by
    by_contra bad
    apply forbid {t,z} (pairStable tz)
    intro i v j n e l
    simp only [mem_insert,mem_singleton] at v n ⊢
    grind
  have m2 : g t = f c := by
    by_contra bad
    apply forbid {a,z} (pairStable az)
    intro i v j n e l
    simp only [mem_insert,mem_singleton] at v n ⊢
    grind
  have m3 : g y = f z := by
    by_contra bad
    apply forbid {a,c} (pairStable ac)
    intro i v j n e l
    simp only [mem_insert,mem_singleton] at v n ⊢
    grind
  have avoid : ∀ w ∈ ({b,c,z} : Finset V), ¬ Common G {a,t,y} w := by
    intro w m k
    have s := (k a (by simp)).symm
    have r := (k t (by simp)).symm
    simp only [mem_insert,mem_singleton] at m
    grind
  have agree : ∀ w ∈ ({b,c,z} : Finset V), ∃ i ∈ ({a,t,y} : Finset V), g i = f w := by
    intro w m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨a,by simp,m1⟩
    · exact ⟨t,by simp,m2⟩
    · exact ⟨y,by simp,m3⟩
  obtain ⟨w,m,v,n,_,_,h,_⟩ :=
    hit p q ew dj avoid agree (fun F col i => allFive high F col i) a (by simp)
  exact st w m v n h

#print axioms hit
#print axioms forceEdge
end E628.P82


/- The whole complement of a bipartite region, with no change of graph.
   A deletion is cheap exactly when adjoining it breaks bipartiteness. -/
namespace E628.P82
open Finset E628.P81
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {W B J K : Finset V} {v : V}

def NoSplit (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∀ S ⊆ W, ¬ Can G S 2 → Can G (W \ S) 5

theorem barrier (hi : ¬ Can G W 7) (ns : NoSplit G W)
    (bw : B ⊆ W) (jw : J ⊆ W) :
    Can G ((W \ B) \ J) 5 ↔ ¬ Can G (B ∪ J) 2 := by
  rw [sdiff_sdiff_left]
  exact ⟨fun p q => hi (addColors p q),ns _ (union_subset bw jw)⟩

theorem deleted (hi : ¬ Can G W 7) (ns : NoSplit G W)
    (bw : B ⊆ W) (vw : v ∈ W) :
    Can G ((W \ B).erase v) 5 ↔ ¬ Can G (insert v B) 2 := by
  simpa [sdiff_singleton_eq_erase,union_comm] using
    (barrier hi ns bw (singleton_subset_iff.mpr vw))

theorem plusOne {k : ℕ} (a : Can G (K.erase v) k) : Can G K (k+1) := by
  obtain ⟨f,p⟩ := a
  refine ⟨fun w => if w = v then Fin.last k else (f w).castSucc,?_⟩
  intro i m j n e
  dsimp only
  split_ifs with x y y
  · exact (e.ne (x.trans y.symm)).elim
  · exact (Fin.castSucc_ne_last _).symm
  · exact Fin.castSucc_ne_last _
  · exact fun eq => p _ (mem_erase.mpr ⟨x,m⟩) _ (mem_erase.mpr ⟨y,n⟩)
      e (Fin.castSucc_injective _ eq)

theorem unified (hi : ¬ Can G W 7) (ns : NoSplit G W) (bw : B ⊆ W)
    (bi : Can G B 2) (vw : v ∈ W) (breaks : ¬ Can G (insert v B) 2) :
    Rank G (W \ B) 6 ∧ (∃ K ⊆ W \ B, Critical G K 5) ∧
    ∀ K ⊆ W \ B, ¬ Can G K 5 →
    ∀ y ∈ W, ¬ Can G (insert y B) 2 → y ∈ K ∧ Can G (K.erase y) 5 := by
  have r : Rank G (W \ B) 6 := (rankIff (n:=5) (by decide)).mpr
    ⟨plusOne ((deleted hi ns bw vw).mpr breaks),fun a => hi (addColors a bi)⟩
  refine ⟨r,core (n:=5) (by decide) r,?_⟩
  intro U sub above y yw odd
  have paint := (deleted hi ns bw yw).mpr odd
  constructor
  · by_contra e
    exact above (down paint (fun i m => mem_erase.mpr ⟨fun l => e (l ▸ m),sub m⟩))
  · exact down paint (erase_subset_erase y sub)

/-- A common color must have a witness locked against *all* other colors.
    Each vertex of the old color can be moved independently. -/
theorem locked {n : ℕ} {f : V → Fin n} {A : V → Prop} (p : Good G K f)
    (i : Fin n) (need : ∀ g : V → Fin n, Good G K g → ∃ w ∈ K, A w ∧ g w = i) :
    ∃ w ∈ K, A w ∧ f w = i ∧ ∀ j, j ≠ i → ∃ u ∈ K, G.Adj w u ∧ f u = j := by
  classical
  by_contra! bad
  let J := fun w => w ∈ K ∧ A w ∧ f w = i
  have move (w) : ∃ j, J w → j ≠ i ∧ ∀ u ∈ K, G.Adj w u → f u ≠ j := by
    by_cases h : J w
    · obtain ⟨j,a,b⟩ := bad w h.1 h.2.1 h.2.2
      exact ⟨j,fun _ => ⟨a,b⟩⟩
    exact ⟨i,fun a => (h a).elim⟩
  choose g hg using move
  let F := fun w => if J w then g w else f w
  have pr : Good G K F := by
    intro a m b l e
    unfold F
    split_ifs with x y y
    · exact (p a m b l e (x.2.2.trans y.2.2.symm)).elim
    · exact ((hg a x).2 b l e).symm
    · exact (hg b y).2 a m e.symm
    · exact p a m b l e
  obtain ⟨w,m,a,u⟩ := need F pr
  unfold F at u
  split at u
  · exact (hg w (by assumption)).1 u
  · exact (show ¬ J w by assumption) ⟨m,a,u⟩

#print axioms unified
#print axioms locked
end E628.P82

/- Adaptation of E628.Six79.multiGlue. Run within one fixed induced domain
   (in particular in the quotient, or in W minus any bipartite extension). -/
namespace E628.P82
open Finset E628.P81
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {K : Finset V}
    {v w : V} {n : ℕ} {f g : V → Fin n}

def step (G : SimpleGraph V) (K : Finset V) (v w : V) (f g : V → Fin n) (a b : V) :=
  a ∈ K ∧ b ∈ K ∧ a ≠ w ∧ b ≠ v ∧ G.Adj a b ∧ g a = f b ∧
  (a = v ∨ f a ≠ g a) ∧ (b = w ∨ f b ≠ g b)

theorem route (high : ¬ Can G K n)
    (p : Good G (K.erase v) f) (q : Good G (K.erase w) g) :
    Relation.ReflTransGen (step G K v w f g) v w := by
  classical
  by_contra bad
  let R := fun a => Relation.ReflTransGen (step G K v w f g) v a
  have left (i) (m : i ∈ K) (r : R i) : i ∈ K.erase w :=
    mem_erase.mpr ⟨fun h => bad (show R w from h ▸ r),m⟩
  have right (i) (m : i ∈ K) (r : ¬ R i) : i ∈ K.erase v :=
    mem_erase.mpr ⟨fun h => r (h ▸ Relation.ReflTransGen.refl),m⟩
  have cross (i) (a : i ∈ K) (j) (b : j ∈ K) (e : G.Adj i j)
      (s : R i) (t : ¬ R j) : g i ≠ f j := by
    intro eq
    have h := left i a s
    have l := right j b t
    apply t
    refine s.tail ⟨a,b,(mem_erase.mp h).1,(mem_erase.mp l).1,e,eq,?_,?_⟩
    · exact or_iff_not_imp_left.mpr fun out same =>
        p _ (mem_erase.mpr ⟨out,a⟩) _ l e (same.trans eq)
    · exact or_iff_not_imp_left.mpr fun out same =>
        q _ h _ (mem_erase.mpr ⟨out,b⟩) e (eq.trans same)
  refine high ⟨fun i => if R i then g i else f i,?_⟩
  intro i a j b e
  dsimp only
  split_ifs with s t t
  · exact q _ (left _ a s) _ (left _ b t) e
  · exact cross _ a _ b e s t
  · exact (cross _ b _ a e.symm t s).symm
  · exact p _ (right _ a s) _ (right _ b t) e

/-- In any one high subset with two nonadjacent defects, matching their
    labels forces an entire star on the four alternative f-labels. -/
theorem deepEdge (high : ¬ Can G K n)
    (p : Good G (K.erase v) f) (q : Good G (K.erase w) g)
    (gap : ¬ G.Adj v w) (eq : g v = f w) (m : v ∈ K) (vw : v ≠ w) :
    ∃ a ∈ K.erase v, G.Adj v a ∧ f a = g v ∧
      (∀ j, j ≠ g v → ∃ b ∈ K.erase v, G.Adj a b ∧ f b = j) ∧
      a ≠ w ∧ f a ≠ g a ∧ ∃ b ∈ K.erase v, b ≠ w ∧ f b ≠ g b ∧
        G.Adj a b ∧ g a = f b := by
  have need (F : V → Fin n) (col : Good G (K.erase v) F) :
      ∃ a ∈ K.erase v, G.Adj v a ∧ F a = g v := by
    by_contra bad
    refine high ⟨fun i => if i = v then g v else F i,?_⟩
    intro i mi j mj e
    dsimp only
    split_ifs with x y y
    · exact (e.ne (x.trans y.symm)).elim
    · subst i; exact fun u => bad ⟨j,mem_erase.mpr ⟨y,mj⟩,e,u.symm⟩
    · subst j; exact fun u => bad ⟨i,mem_erase.mpr ⟨x,mi⟩,e.symm,u⟩
    · exact col i (mem_erase.mpr ⟨x,mi⟩) j (mem_erase.mpr ⟨y,mj⟩) e
  obtain ⟨a,h,e,s,d⟩ := locked p _ need
  have aw : a ≠ w := fun u => gap (u ▸ e)
  have aux := mem_erase.mpr ⟨aw,mem_of_mem_erase h⟩
  have u := (q v (mem_erase.mpr ⟨vw,m⟩) a aux e).symm
  obtain ⟨b,k,l,r⟩ := d _ u
  have bw : b ≠ w := fun t => u ((t ▸ r.symm : g a = f w).trans eq.symm)
  exact ⟨a,h,e,s,d,aw,fun t => u (t.symm.trans s),b,k,bw,
    fun t => q _ aux _ (mem_erase.mpr ⟨bw,mem_of_mem_erase k⟩) l
      (r.symm.trans t),l,r.symm⟩

#print axioms route
#print axioms deepEdge
end E628.P82

/- No restriction to a cross matching. The union of two triangles in three
   stable strips has neither a complete 2-by-2 cross block nor a D-point
   seeing the whole opposite triangle. -/
namespace E628.P82
open Finset E628.P81
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {W E D : Finset V} {f g : V → Fin 5}

def Clash (G : SimpleGraph V) (E : Finset V) (f g : V → Fin 5) (d : V) :=
  ∃ i ∈ E, G.Adj i d ∧ g i = f d

def NoSquare (G : SimpleGraph V) (E D : Finset V) :=
  ∀ i ∈ E, ∀ j ∈ E, i ≠ j → ∀ b ∈ D, ∀ c ∈ D, b ≠ c →
    G.Adj i b → G.Adj j c → G.Adj i c → ¬ G.Adj j b

theorem twoEnds (no : NoSquare G E D)
    (injG : ∀ i ∈ E, ∀ j ∈ E, g i = g j → i = j)
    (injF : ∀ i ∈ D, ∀ j ∈ D, f i = f j → i = j)
    {b c : V} (bd : b ∈ D) (cd : c ∈ D) (bc : b ≠ c)
    (stop : ∀ d ∈ D, Clash G E f g d → d = b ∨ d = c) :
    ∃ T : Finset V, Stable G T ∧ Covers G E D T f g := by
  have one (x : V) : Stable G {x} := by
    intro i l j m e
    exact e.ne ((mem_singleton.mp l).trans (mem_singleton.mp m).symm)
  by_cases B : Clash G E f g b
  · by_cases C : Clash G E f g c
    · obtain ⟨i,a,e,h⟩ := B
      obtain ⟨j,s,r,k⟩ := C
      have ij : i ≠ j := fun z => bc (injF b bd c cd (h.symm.trans ((congrArg g z).trans k)))
      by_cases t : G.Adj i c
      · refine ⟨{j,b},pairStable (no i a j s ij b bd c cd bc e r t),?_⟩
        intro u m v n l d
        rcases stop v n ⟨u,m,l,d⟩ with z|z
        · exact .inr (by simp [z])
        · subst v; exact .inl (by simp [injG u m j s (d.trans k.symm)])
      · refine ⟨{i,c},pairStable t,?_⟩
        intro u m v n l d
        rcases stop v n ⟨u,m,l,d⟩ with z|z
        · subst v; exact .inl (by simp [injG u m i a (d.trans h.symm)])
        · exact .inr (by simp [z])
    · refine ⟨{b},one b,?_⟩
      intro u m v n l d
      have z : Clash G E f g v := ⟨u,m,l,d⟩
      exact .inr (mem_singleton.mpr ((stop v n z).resolve_right (fun t => C (t ▸ z))))
  · refine ⟨{c},one c,?_⟩
    intro u m v n l d
    have z : Clash G E f g v := ⟨u,m,l,d⟩
    exact .inr (mem_singleton.mpr ((stop v n z).resolve_left (fun t => B (t ▸ z))))

theorem strips {a t y b c z : V}
    (he : E = {a,t,y}) (hd : D = {b,c,z}) (ew : E ⊆ W)
    (bd : b ≠ c) (bz : b ≠ z) (cz : c ≠ z)
    (dj : Disjoint E D) (high : ¬ Can G W 7)
    (p : Good G (W \ E) f) (q : Good G (W \ D) g)
    (injG : ∀ i ∈ E, ∀ j ∈ E, g i = g j → i = j)
    (injF : ∀ i ∈ D, ∀ j ∈ D, f i = f j → i = j)
    (avoid : ∀ w ∈ D, ¬ Common G E w)
    (no : NoSquare G E D) :
    ∃ w ∈ Change W E D f g, ∃ v ∈ Change W E D f g, G.Adj w v := by
  by_contra! none
  have all : ∀ d ∈ D, Clash G E f g d := by
    have stop {i j} (mi : i ∈ D) (mj : j ∈ D) (d : i ≠ j)
        (h : ∀ w ∈ D, Clash G E f g w → w = i ∨ w = j) : False := by
      obtain ⟨T,s,l⟩ := twoEnds no injG injF mi mj d h
      exact price (k:=5) high dj p q l (twoStable none s)
    intro d m
    by_contra bad
    have mem (i) : i ∈ D ↔ i = b ∨ i = c ∨ i = z := by simp [hd]
    have mb := (mem b).mpr (.inl rfl)
    have mc := (mem c).mpr (.inr (.inl rfl))
    have mz := (mem z).mpr (.inr (.inr rfl))
    rcases (mem d).mp m with rfl|rfl|rfl
    · exact stop mc mz cz (fun w n l => ((mem w).mp n).resolve_left (fun h => bad (h ▸ l)))
    · apply stop mb mz bz
      intro w n l
      have := (mem w).mp n
      grind
    · apply stop mb mc bd
      intro w n l
      have := (mem w).mp n
      grind
  have matchCol (w) (m : w ∈ D) : ∃ i ∈ E, g i = f w := by
    obtain ⟨i,h,_,k⟩ := all w m
    exact ⟨i,h,k⟩
  subst E
  obtain ⟨w,m,v,n,_,_,e,_⟩ :=
    hit p q ew dj avoid matchCol (fun F col i => allFive high F col i) a (by simp)
  exact none w m v n e

#print axioms twoEnds
#print axioms strips
end E628.P82
#print axioms E628.P81.Scene.reach
#print axioms E628.P81.Scene.backwards
#print axioms E628.P81.Scene.across
#print axioms E628.P81.Scene.parity
#print axioms E628.P81.Scene.flagStep
#print axioms E628.P81.Scene.crossed01
#print axioms E628.P81.Scene.jointAt
#print axioms E628.P81.Scene.frame
#print axioms E628.P81.Scene.separation
#print axioms E628.P81.Scene.four
#print axioms E628.P81.Scene.bound
#print axioms E628.P81.Scene.uniqueEight
#print axioms E628.P81.Scene.splice
#print axioms E628.P81.Scene.threePatterns
#print axioms E628.P81.Scene.exactThree
#print axioms E628.P81.Scene.main412
#print axioms E628.P81.domain
#print axioms E628.P81.twoBits
#print axioms E628.P81.normInj
#print axioms E628.P81.Rect.build
#print axioms E628.P81.Rect.high
#print axioms E628.P81.Rect.minimal
#print axioms E628.P81.Rect.fromGraph
#print axioms E628.P81.Eight.four
#print axioms E628.P81.Scene.toSub
#print axioms E628.P81.Scene.fromSub
#print axioms E628.P81.Scene.least
#print axioms E628.P81.Scene.connected
#print axioms E628.P81.Scene.parWalk
#print axioms E628.P81.Scene.piece
#print axioms E628.P81.Scene.bypass
#print axioms E628.P81.Scene.addPin
#print axioms E628.P81.Scene.pinned
#print axioms E628.P81.Scene.terminal
#print axioms E628.P81.Scene.repaired
#print axioms E628.Switch.lift
#print axioms E628.Switch.base
#print axioms E628.Switch.six
#print axioms E628.Switch.force
#print axioms E628.Switch.unequal
#print axioms E628.Switch.realise
#print axioms E628.Switch.switchOff
#print axioms E628.P82.rankIff
#print axioms E628.P82.down
#print axioms E628.P82.missing
#print axioms E628.P82.projected
#print axioms E628.P82.extra
#print axioms E628.P82.core
#print axioms E628.P82.group
#print axioms E628.P82.addColors
#print axioms E628.P82.twoStable
#print axioms E628.P82.paste
#print axioms E628.P82.price
#print axioms E628.P82.allFive
#print axioms E628.P82.hole
#print axioms E628.P82.hit
#print axioms E628.P82.pairStable
#print axioms E628.P82.forceEdge
#print axioms E628.P82.barrier
#print axioms E628.P82.deleted
#print axioms E628.P82.plusOne
#print axioms E628.P82.unified
#print axioms E628.P82.locked
#print axioms E628.P82.route
#print axioms E628.P82.deepEdge
#print axioms E628.P82.twoEnds
#print axioms E628.P82.strips

/-
E628-419. Written construction, with separate finite checks. Use the old
join C9 + Mycielski(C9), with X[0..2] and X[3..5] at 0,3,6 on the two
original cycles. Add h adjacent to X and seven independent columns with
neighbors all of X except respectively 4,2,1,3,0,5,5 (column 4 also
misses 5). Put a,b,c,t at 1,3,2,4. Add yz, y adjacent to a,t and
z to b,c. Add x adjacent to h,X and the columns.
A link is the fourth Mycielski iterate on an edge, with the edge from
the new apex to the copy of the old apex removed. Its two ends are forced
equal in five colors by Switch.six and Switch.force. Identify its first
old vertex with a control. With this vertex deleted, use four colors on
the previous graph minus that vertex, the fifth on the copies and any
other label on the top. An intact link with equal ends can prescribe
any control color by permutation, allowing the control to take the apex
color when necessary. Chain links in series with private internal
terminals. An extra edge from the final end to the intended second point
instead enforces inequality. A missing control releases the constraint.
Use y,z as controls for every same-side inequality within X, and for
equalities from each column to its respective omitted coordinate.
This gives the 1202-point control, with all six rainbow rows and both
crossed deletions. It has a five-coloring off the rectangle.

For the stronger control, add two independent sets of five, each complete
to its own triangle aty or bcz. Impose pairwise inequalities separately
within each set using controls (x,b) and (x,a) respectively. This forces
the entire common spectrum in every five-painting off the corresponding
triangle. Finally add five new neighbors of x. Impose all their pairwise
inequalities using as controls all points other than x seeing both shores
of the rectangle. There are 32. No private point added in this last step
can see both shores. In the complement of the rectangle x would need
a sixth color. Deleting any of the 33 points including x permits five.
This graph on 17417 vertices with 91056 edges still admits seven colors.
The old join witnesses rank seven without h. After deleting a triangle
x,h,X[0] the join still has rank six. This is NOT a counterexample to
Tihany. It refutes the sufficiency of the listed local conditions, even
with the crossed spectra and the common rectangle core obligations.
The formal statements above cover the local mechanisms, not the entire
assembly or a classification of all profiles.
-/
