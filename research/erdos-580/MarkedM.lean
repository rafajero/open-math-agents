/- Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Auxiliary results for Erdos 580. Fixed columns, marked paths and
   incidence budgets. Uses Mathlib Hall as in the earlier HallH file. -/
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Marked Berge paths in incidence families. Part of Erdos 580.
   The common row need not be an admissible entry. -/
namespace E580.PetalM
variable {C R : Type}
def Path3 (A : C → R → Prop) (W : R → Prop) : Prop :=
  ∃ a b c : C, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    ∃ e u v : R, W e ∧ A a e ∧ A a u ∧ A b u ∧ A b v ∧ A c v ∧
      e ≠ u ∧ e ≠ v ∧ u ≠ v

def Strong (A : C → R → Prop) (W : R → Prop) (a : C) : Prop :=
  ∀ u v, ∃ e, W e ∧ A a e ∧ e ≠ u ∧ e ≠ v

def WeakPairs (A : C → R → Prop) (W : R → Prop) : Prop :=
  ∀ a b, a ≠ b → ¬Strong A W a → ¬Strong A W b →
    ∀ x, ∃ y, A a y ∧ A b y ∧ ¬W y ∧ x ≠ y

theorem start {A : C → R → Prop} {W : R → Prop} {a b c : C} {x y : R}
    (ha : Strong A W a) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (ax : A a x) (bx : A b x) (by' : A b y) (cy : A c y) (xy : x ≠ y) :
    Path3 A W := by
  obtain ⟨e,we,ae,ex,ey⟩ := ha x y
  exact ⟨a,b,c,ab,bc,ac,e,x,y,we,ae,ax,bx,by',cy,ex,ey,xy⟩

theorem twoWeak {A : C → R → Prop} {W : R → Prop} {a b c : C} {x : R}
    (mark : ∀ i, ∃ r, W r ∧ A i r) (pair : WeakPairs A W)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (ax : A a x) (bx : A b x)
    (wb : ¬Strong A W b) (wc : ¬Strong A W c) : Path3 A W := by
  by_cases ha : Strong A W a
  · obtain ⟨y,by',cy,_,xy⟩ := pair b c bc wb wc x
    exact start ha ab bc ac ax bx by' cy xy
  obtain ⟨u,au,bu,nu,_⟩ := pair a b ab ha wb x
  obtain ⟨v,bv,cv,nv,uv⟩ := pair b c bc wb wc u
  obtain ⟨e,we,ae⟩ := mark a
  exact ⟨a,b,c,ab,bc,ac,e,u,v,we,ae,au,bu,bv,cv,
    fun h => nu (h ▸ we),fun h => nv (h ▸ we),uv⟩

/-- In the absence of a marked path, any two petals of a triple
meeting at x have no second common row. -/
theorem petals {A : C → R → Prop} {W : R → Prop} {a b c : C} {x : R}
    (mark : ∀ i, ∃ r, W r ∧ A i r) (pair : WeakPairs A W) (fail : ¬Path3 A W)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (ax : A a x) (bx : A b x) (cx : A c x)
    (y : R) (ay' : A a y) (by' : A b y) : x = y := by
  apply Classical.byContradiction
  intro xy
  apply fail
  by_cases ha : Strong A W a
  · exact start ha ab bc ac ay' by' bx cx (Ne.symm xy)
  by_cases hb : Strong A W b
  · exact start hb (Ne.symm ab) ac bc by' ay' ax cx (Ne.symm xy)
  exact twoWeak mark pair (Ne.symm ac) ab (Ne.symm bc) cx ax ha hb

theorem exterior {A : C → R → Prop} {W : R → Prop} {a b c d : C} {x : R}
    (mark : ∀ i, ∃ r, W r ∧ A i r) (pair : WeakPairs A W) (fail : ¬Path3 A W)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (ax : A a x) (bx : A b x) (cx : A c x)
    (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d)
    (y : R) (ay' : A a y) (dy : A d y) : x = y := by
  apply Classical.byContradiction
  intro xy
  apply fail
  by_cases hb : Strong A W b
  · exact start hb (Ne.symm ab) ad bd bx ax ay' dy xy
  by_cases hc : Strong A W c
  · exact start hc (Ne.symm ac) ad cd cx ax ay' dy xy
  exact twoWeak mark pair ab bc ac ax bx hb hc
end E580.PetalM

open Finset
open scoped Classical
namespace E580.ChainM
variable {V I C : Type} [DecidableEq V]

/-- All contacts of a row are tested at once, also for branch vertices.
Use the allowed set to impose a mark or exclude occupied vertices. -/
theorem fixed (G : SimpleGraph V) (φ : C → V) (A : I → Finset V)
    (E : I → C → Prop) [Fintype I] :
    (∃ f : I → V, Function.Injective f ∧
      ∀ i, f i ∈ A i ∧ ∀ c, E i c → G.Adj (f i) (φ c)) ↔
    ∀ J : Finset I, J.card ≤ (J.biUnion fun i =>
      (A i).filter fun y => ∀ c, E i c → G.Adj y (φ c)).card := by
  classical
  rw [all_card_le_biUnion_card_iff_existsInjective']
  simp only [mem_filter]

omit [DecidableEq V] in
theorem glue (f : I → V) (g : C → V) (hf : Function.Injective f)
    (hg : Function.Injective g) (apart : ∀ i c, f i ≠ g c) :
    Function.Injective (Sum.elim f g) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (hf h)
  · exact (apart i j h).elim
  · exact (apart j i h.symm).elim
  · exact congrArg Sum.inr (hg h)

/-- Double counting with one budget per right vertex. -/
theorem mass (R : Finset V) (J : Finset C) (A : C → Finset V)
    (cap : V → ℕ) (sub : ∀ c ∈ J, A c ⊆ R)
    (cost : ∀ y ∈ R, (J.filter fun c => y ∈ A c).card ≤ cap y) :
    ∑ c ∈ J, (A c).card ≤ ∑ y ∈ R, cap y := by
  calc
    _ = ∑ c ∈ J, ∑ y ∈ R, if y ∈ A c then 1 else 0 := by
      refine sum_congr rfl fun c hc => ?_
      rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (sub c hc), Nat.cast_id]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun y hy => ?_
      rw [sum_boole]
      exact cost y hy

theorem crowded (R : Finset V) (J : Finset C) (A : C → Finset V)
    (k : ℕ) (sub : ∀ c ∈ J, A c ⊆ R)
    (large : R.card * k < ∑ c ∈ J, (A c).card) :
    ∃ y ∈ R, k < (J.filter fun c => y ∈ A c).card := by
  by_contra! h
  have t := mass R J A (fun _ => k) sub h
  simp only [sum_const, smul_eq_mul] at t
  exact Nat.not_le.mpr large t

/-- The last high has a free high exit, or a free low touches three
possible last highs. Here B lists the free lows at each possible end. -/
theorem terminal [DecidableEq C] (R : Finset V) (J : Finset C)
    (B : C → Finset V) (exit : C → Prop) (d : ℕ)
    (sub : ∀ c ∈ J, B c ⊆ R) (deg : ∀ c ∈ J, ¬exit c → d ≤ (B c).card)
    (enough : R.card * 2 < J.card * d) :
    (∃ c ∈ J, exit c) ∨
    ∃ y ∈ R, ∃ a ∈ J, ∃ b ∈ J, ∃ c ∈ J, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      y ∈ B a ∧ y ∈ B b ∧ y ∈ B c := by
  classical
  by_cases h : ∃ c ∈ J, exit c
  · exact Or.inl h
  right
  have l : J.card * d ≤ ∑ c ∈ J, (B c).card := by
    simpa using (sum_le_sum (s := J) (f := fun _ => d) (g := fun c => (B c).card)
      fun i hi => deg i hi fun e => h ⟨i,hi,e⟩)
  obtain ⟨y,hy,hc⟩ := crowded R J B 2 sub (enough.trans_le l)
  obtain ⟨a,ha,b,hb,c,cc,ab,ac,bc⟩ := two_lt_card.mp hc
  simp only [mem_filter] at ha hb cc
  exact ⟨y,hy,a,ha.1,b,hb.1,c,cc.1,ab,ac,bc,ha.2,hb.2,cc.2⟩
end E580.ChainM

namespace E580.ChainM
open E580.PetalM
variable {V C : Type} [DecidableEq V] [DecidableEq C]

omit [DecidableEq V] [DecidableEq C] in
/-- Any column among three meeting at x is private away from x,
unless a marked path is available. -/
theorem privateRow {A : C → V → Prop} {W : V → Prop} {a b c : C} {x : V}
    (mark : ∀ i, ∃ r, W r ∧ A i r) (pair : WeakPairs A W) (fail : ¬Path3 A W)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (ax : A a x) (bx : A b x) (cx : A c x)
    (d : C) (ad : a ≠ d) (y : V) (ay' : A a y) (dy : A d y) : x = y := by
  by_cases bd : b = d
  · subst d
    exact petals mark pair fail ab bc ac ax bx cx y ay' dy
  by_cases cd : c = d
  · subst d
    exact petals mark pair fail ac (Ne.symm bc) ab ax cx bx y ay' dy
  exact exterior mark pair fail ab bc ac ax bx cx ad bd cd y ay' dy

/-- A marked three-column path at any order. A column through an
overfull row is private elsewhere and can be removed at unit cost
per private incidence plus one. -/
theorem markedTriple (R : Finset V) (J : Finset C) (S : C → Finset V) (W : V → Prop)
    (sub : ∀ i ∈ J, S i ⊆ R) (mark : ∀ i, ∃ r, W r ∧ r ∈ S i)
    (pair : WeakPairs (fun i r => r ∈ S i) W)
    (size : ∀ i ∈ J, 2 ≤ (S i).card)
    (excess : R.card * 2 < ∑ i ∈ J, (S i).card) :
    Path3 (fun i r => r ∈ S i) W := by
  by_contra fail
  suffices upper : ∀ (K : Finset C) (T : Finset V), K ⊆ J →
      (∀ i ∈ K, S i ⊆ T) → (∑ i ∈ K, (S i).card) ≤ T.card * 2 from
    (Nat.not_le.mpr excess) (upper J R (fun _ h => h) sub)
  intro K
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    intro T kj sk
    by_contra! large
    obtain ⟨x,_,t⟩ := crowded T K S 2 sk large
    obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp t
    simp only [mem_filter] at ha hb hc
    have hp := privateRow (A := fun i r => r ∈ S i) mark pair fail ab bc ac ha.2 hb.2 hc.2
    have stay : ∀ i ∈ K.erase a, S i ⊆ T \ (S a).erase x := by
      intro i hi y hy
      obtain ⟨ia,hik⟩ := mem_erase.mp hi
      refine mem_sdiff.mpr ⟨sk i hik hy, ?_⟩
      intro h
      obtain ⟨yx,ya⟩ := mem_erase.mp h
      exact yx (hp i (Ne.symm ia) y ya hy).symm
    have smaller := ih (K.erase a) (erase_ssubset ha.1) _
      (fun _ h => kj (mem_erase.mp h).2) stay
    have space := card_sdiff_add_card_eq_card (show (S a).erase x ⊆ T from
      fun _ h => sk a ha.1 (mem_erase.mp h).2)
    have sz := size a (kj ha.1)
    rw [card_erase_of_mem ha.2] at space
    rw [← add_sum_erase K (fun i => (S i).card) ha.1] at large
    omega
end E580.ChainM

/- Low-first search. Extend the least-closed-set argument of
   E580.ReserveL.scanLow to an entire forest on a finite region. -/
namespace E580.ChainM
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

def Sep (S A : Finset V) : Prop :=
  ∀ y ∈ A, ∀ z ∈ S, G.Adj y z → z ∈ A

def Seeds (S : Finset V) (P : V → Prop) : Prop :=
  ∀ C : Finset V, C ⊆ S → C.Nonempty → Sep G S C → ∃ y ∈ C, P y

omit [DecidableEq V] in
/-- All components touched by a seed. -/
theorem region (S : Finset V) (P : V → Prop) :
    ∃ A : Finset V, A ⊆ S ∧ Sep G S A ∧ Seeds G A P ∧
      ∀ y ∈ S, P y → y ∈ A := by
  classical
  let good := fun A : Finset V => (∀ y ∈ S, P y → y ∈ A) ∧ Sep G S A
  let A := S.filter fun y => ∀ B, good B → y ∈ B
  have sub : A ⊆ S := filter_subset _ _
  have inc : ∀ y ∈ S, P y → y ∈ A := fun y hy p =>
    mem_filter.mpr ⟨hy,fun B b => b.1 y hy p⟩
  have cl : Sep G S A := by
    intro y hy z hz e
    exact mem_filter.mpr ⟨hz,fun B b => b.2 y ((mem_filter.mp hy).2 B b) z hz e⟩
  refine ⟨A,sub,cl,?_,inc⟩
  intro C ca ne cc
  by_contra! h
  have less : good (A \ C) := by
    constructor
    · intro y hy p
      exact mem_sdiff.mpr ⟨inc y hy p,fun t => h y t p⟩
    intro y hy z hz e
    exact mem_sdiff.mpr ⟨cl y (mem_sdiff.mp hy).1 z hz e,
      fun t => (mem_sdiff.mp hy).2 (cc z t y (mem_sdiff.mp hy).1 e.symm)⟩
  obtain ⟨y,hy⟩ := ne
  exact (mem_sdiff.mp ((mem_filter.mp (ca hy)).2 _ less)).2 hy

/-- Split into low-rooted children, high-rooted children and
other roots, in that order. The three regions have no cross edges. -/
inductive Forest (H : Finset V) : Finset V → (V → Prop) → Prop where
  | empty (P) : Forest H ∅ P
  | node {S : Finset V} {P : V → Prop} (x : V) (hx : x ∈ S) (root : P x)
      (B T : Finset V) (b : B ⊆ S.erase x) (t : T ⊆ S.erase x \ B)
      (bc : Sep G (S.erase x) B) (tc : Sep G (S.erase x \ B) T)
      (low : ∀ y ∈ S.erase x, y ∉ H → G.Adj x y → y ∈ B)
      (high : ∀ y ∈ S.erase x \ B, y ∈ H → G.Adj x y → y ∈ T)
      (first : Forest H B (fun y => y ∉ H ∧ G.Adj x y))
      (second : Forest H T (fun y => y ∈ H ∧ G.Adj x y))
      (rest : Forest H ((S.erase x \ B) \ T) P) : Forest H S P

theorem search (H S : Finset V) (P : V → Prop) (hit : Seeds G S P) :
    Forest G H S P := by
  induction S using Finset.strongInductionOn generalizing P with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨x,hx,px⟩ := hit S (fun _ h => h) ne (fun _ _ _ h _ => h)
      obtain ⟨B,b,bc,sb,lb⟩ := region G (S.erase x) (fun y => y ∉ H ∧ G.Adj x y)
      obtain ⟨T,t,tc,st,lt⟩ := region G (S.erase x \ B) (fun y => y ∈ H ∧ G.Adj x y)
      have sm (A : Finset V) (a : A ⊆ S.erase x) : A ⊂ S :=
        ⟨fun y h => (mem_erase.mp (a h)).2,fun bad => (mem_erase.mp (a (bad hx))).1 rfl⟩
      refine .node x hx px B T b t bc tc (fun y h l e => lb y h ⟨l,e⟩)
        (fun y h l e => lt y h ⟨l,e⟩) (ih B (sm B b) _ sb)
        (ih T (sm T (fun _ h => (mem_sdiff.mp (t h)).1)) _ st)
        (ih _ (sm _ (fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).1)) _ ?_)
      intro C cr cn cc
      apply hit C (fun y h => (mem_erase.mp (mem_sdiff.mp (mem_sdiff.mp (cr h)).1).1).2) cn
      intro y hy z hz e
      obtain ⟨yr,yt⟩ := mem_sdiff.mp (cr hy)
      obtain ⟨ys,yb⟩ := mem_sdiff.mp yr
      have zx : z ≠ x := by
        intro eq
        subst z
        by_cases l : y ∈ H
        · exact yt (lt y yr ⟨l,e.symm⟩)
        exact yb (lb y ys ⟨l,e.symm⟩)
      have zs := mem_erase.mpr ⟨zx,hz⟩
      have zr : z ∈ S.erase x \ B := mem_sdiff.mpr ⟨zs,fun h => yb (bc z h y ys e.symm)⟩
      exact cc y hy z (mem_sdiff.mpr ⟨zr,fun h => yt (tc z h y yr e.symm)⟩) e
    rw [not_nonempty_iff_eq_empty.mp ne]
    exact .empty _
end E580.ChainM

namespace E580.ChainM
open Finset
variable {V : Type} [DecidableEq V]

/-- A resource adjacent to a candidate and to two more free rows
suffices to place a branching centre after that candidate. -/
theorem branch (G : SimpleGraph V) (X Y : Finset V) (z : V)
    (out : z ∉ X) (y : V) (seed : y ∈ Y) (yz : G.Adj y z)
    (B : Finset V) (inX : B ⊆ X) (near : ∀ v ∈ B, G.Adj z v)
    (big : 3 ≤ B.card) :
    y ∈ Y ∧ ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ u ≠ y ∧ v ≠ y ∧ z ≠ u ∧ z ≠ v ∧
      G.Adj y z ∧ G.Adj z u ∧ G.Adj z v := by
  have h : 1 < (B.erase y).card := by
    by_cases b : y ∈ B
    · rw [card_erase_of_mem b]
      omega
    rw [erase_eq_of_notMem b]
    omega
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp h
  obtain ⟨uy,ub⟩ := mem_erase.mp hu
  obtain ⟨vy,vb⟩ := mem_erase.mp hv
  have a := inX ub
  have b := inX vb
  exact ⟨seed,u,a,v,b,uv,uy,vy,fun e => out (e.symm ▸ a),fun e => out (e.symm ▸ b),
    yz,near u ub,near v vb⟩

/-- The four outside-contact tests. The budget counts the resources
with one lost slot, including the case of exact equality. -/
theorem deficit (A : V → Finset V) (R J P : Finset V)
    (sub : ∀ i ∈ J, A i ⊆ R) (pr : P ⊆ R)
    (all : ∀ z ∈ R, (J.filter fun i => z ∈ A i).card ≤ 2)
    (cost : ∀ z ∈ P, (J.filter fun i => z ∈ A i).card ≤ 1) :
    (∑ i ∈ J, (A i).card) + P.card ≤ 2 * R.card := by
  have h := mass R J A (fun z => if z ∈ P then 1 else 2) sub (by
    intro z hz
    split
    · next h => exact cost z h
    · exact all z hz)
  have e : (∑ z ∈ R, if z ∈ P then 1 else 2) + P.card = 2 * R.card := by
    have e₁ : ∑ z ∈ R, (if z ∈ P then 1 else 0 : ℕ) = P.card := by
      rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr pr,Nat.cast_id]
    rw [← e₁,← sum_add_distrib]
    have e₂ : ∀ z : V, (if z ∈ P then 1 else 2 : ℕ) + (if z ∈ P then 1 else 0) = 2 := by
      intro z
      split <;> rfl
    simp only [e₂,sum_const,smul_eq_mul,Nat.mul_comm]
  omega

/-- In the normalized host, K ≥ 27. Linear consequences of the
incidence and deficit estimates, split according to the two thresholds.
n is the number of rows, j the number of marked rich columns,
m the number of unmarked rich columns and s the marked mass. -/
theorem uniform (n j m s : ℕ) (rows : 13 ≤ n)
    (cap : j ≤ 1 → s ≤ n)
    (clear : m = 0 →
      (2*n + 5*j ≤ s+5 ∨ (21 ≤ n ∧ n+1 ≤ 3*j+6 ∧ n+1+5*j ≤ s+6)))
    (hidden : 0 < m →
      (2*n+5*(j+m) ≤ s+47 ∧
       (3*n+5*j ≤ s+5+m ∧ (n ≤ 14 → 14*n ≤ s+5+m) ∨
        26 ≤ n ∧ 2*n+5*j ≤ s+5+m ∧ n+1 ≤ 4*j+m+7))) :
    2*n < s := by
  by_cases h : m = 0
  · specialize clear h
    omega
  specialize hidden (by omega)
  omega
end E580.ChainM
