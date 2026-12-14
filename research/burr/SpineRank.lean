import MixedBound
/- A version of directed path colouring with a demand at every vertex.
   Positive ranks trace paths. A zero-rank vertex sees restricted ranks
   among its positive predecessors. -/
namespace BurrP1.Twin.Spine
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} (A : V → V → Prop) (S : Finset V) (h : V → ℕ) (t : ℕ)

def Valid (f : V → ℕ) : Prop :=
  ∀ y, 0 < f y → y ∈ S ∧ t < h y + f y ∧
    (1 < f y → ∃ x, A x y ∧ f x + 1 = f y)

def Maximal [Fintype V] (f : V → ℕ) : Prop :=
  Valid A S h t f ∧ ∀ g, Valid A S h t g → (∑ x, g x) ≤ ∑ x, f x

def SpinePath (c : ℕ) :=
  ∃ p : Fin c → V, Function.Injective p ∧ (∀ i, p i ∈ S ∧ t ≤ h (p i) + i.val) ∧
    ∀ i j, i.val+1 = j.val → A (p i) (p j)

theorem traceRank {f : V → ℕ} (ok : Valid A S h t f) (n : ℕ) (y : V) (eq : f y=n+1) :
    ∃ p : ℕ → V, p n=y ∧ (∀ i, i ≤ n → f (p i) = i+1) ∧
      ∀ i, i < n → A (p i) (p (i+1)) := by
  induction n generalizing y with
  | zero =>
    exact ⟨fun _ => y,rfl,fun i hi => by simp [show i = 0 by omega,eq],fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨x,a,b⟩ := (ok y (by omega)).2.2 (by omega)
    obtain ⟨p,e,u,v⟩ := ih x (by omega)
    refine ⟨fun i => if i = n+1 then y else p i,if_pos rfl,?_,?_⟩
    · intro i hi
      dsimp only
      split
      · subst i;exact eq
      exact u _ (by omega)
    intro i hi
    by_cases z : i=n
    · subst i;simp [e,a]
    simp only [if_neg (show i ≠ n+1 by omega),if_neg (show i+1 ≠ n+1 by omega)]
    exact v i (by omega)

theorem bounded {c : ℕ} (hc : 0 < c) (no : ¬ SpinePath A S h t c)
    {f : V → ℕ} (ok : Valid A S h t f) (y : V) : f y < c := by
  by_contra! big
  obtain ⟨p,_,u,v⟩ := traceRank A S h t ok (f y-1) y (by omega)
  have z (i : Fin c) : f (p i.val) = i.val + 1 := u _ (by omega)
  apply no
  refine ⟨fun i => p i.val,?_,?_,?_⟩
  · intro i j e
    have eq := congrArg f e
    change f (p i.val) = f (p j.val) at eq
    rw [z,z] at eq
    exact Fin.ext (by omega)
  · intro i
    have := z i
    obtain ⟨s,b,_⟩ := ok (p i.val) (by omega)
    exact ⟨s,by dsimp only;omega⟩
  intro i j e
  dsimp only
  rw [← e];exact v _ (by omega)

variable [Fintype V]

theorem best {c : ℕ} (hc : 0 < c) (no : ¬ SpinePath A S h t c) :
    ∃ f, Maximal A S h t f := by
  classical
  let R := (univ : Finset (V → Fin c)).filter fun g => Valid A S h t (fun x => (g x).val)
  have nonempty : R.Nonempty :=
    ⟨fun _ => ⟨0,hc⟩,mem_filter.mpr ⟨mem_univ _,fun _ a => (lt_irrefl _ a).elim⟩⟩
  obtain ⟨g,hg,top⟩ := R.exists_max_image (fun k => ∑ x, (k x).val) nonempty
  refine ⟨fun x => (g x).val,(mem_filter.mp hg).2,?_⟩
  intro f ok
  exact top (fun y => ⟨f y,bounded A S h t hc no ok y⟩) (mem_filter.mpr ⟨mem_univ _,ok⟩)

theorem start {f : V → ℕ} (bestF : Maximal A S h t f) {y : V}
    (ys : y ∈ S) (zy : f y=0) : h y < t := by
  classical
  by_contra! many
  let g := fun v => if v = y then 1 else f v
  have ok : Valid A S h t g := by
    intro v pos
    by_cases e : v = y
    · subst v; simp [g,ys];omega
    have eq : g v = f v := if_neg e
    rw [eq] at pos ⊢
    obtain ⟨a,b,c⟩ := bestF.1 v pos
    refine ⟨a,b,fun big => ?_⟩
    obtain ⟨w,p,q⟩ := c big
    have ne : w ≠ y := by intro l;subst w;omega
    exact ⟨w,p,by rw [show g w = f w from if_neg ne];exact q⟩
  have strict : (∑ v, f v) < ∑ v, g v := by
    apply sum_lt_sum
    · intro v _
      unfold g;split
      · subst v;omega
      omega
    exact ⟨y,mem_univ _,by simp [g,zy]⟩
  exact strict.not_ge (bestF.2 g ok)

/-- Raise y along with the vertices reachable by steps of exactly one
    rank. This preserves the witnesses above y, even in a cyclic host. -/
theorem promote {f : V → ℕ} (bestF : Maximal A S h t f)
    {x y : V} (xy : A x y) (ne : x ≠ y) (pos : 0 < f x)
    (ys : y ∈ S) (tie : f y = 0 ∨ f y = f x) : h y + f x < t := by
  classical
  by_contra! enough
  let step := fun a b => A a b ∧ 0 < f a ∧ f a + 1 = f b
  let R := Relation.ReflTransGen step y
  have ry : R y := .refl
  have grows (v) (a : R v) : v=y ∨ f y < f v := by
    induction a with
    | refl => exact .inl rfl
    | @tail u v _ st ih =>
      right
      have := st.2.2
      rcases ih with e|e
      · subst u;omega
      omega
  have nx : ¬R x := by
    intro u
    rcases tie with z|z
    · rcases Relation.ReflTransGen.cases_head u with e|⟨w,st,_⟩
      · exact ne e.symm
      have := st.2.1
      omega
    exact ((grows x u).resolve_left ne).ne z
  let d := f x+1-f y
  have pd : 0 < d := by unfold d;omega
  let g := fun v => if R v then f v+d else f v
  have ok : Valid A S h t g := by
    intro v hv
    by_cases e : v=y
    · subst v
      have val : g y=f x+1 := by simp [g,ry,d];omega
      rw [val]
      exact ⟨ys,by omega,fun _ => ⟨x,xy,by simp [g,nx]⟩⟩
    by_cases u : R v
    · have gt := (grows v u).resolve_left e
      obtain ⟨a,b,_⟩ := bestF.1 v (by omega)
      obtain ⟨w,k,st⟩ := (Relation.ReflTransGen.cases_tail u).resolve_left e
      have := st.2.2
      simp only [g,if_pos u]
      exact ⟨a,by omega,fun _ => ⟨w,st.1,by rw [if_pos (show R w from k)];omega⟩⟩
    have val : g v = f v := if_neg u
    rw [val] at hv ⊢
    obtain ⟨a,b,c⟩ := bestF.1 v hv
    refine ⟨a,b,fun big => ?_⟩
    obtain ⟨w,p,q⟩ := c big
    have nw : ¬R w := fun k => u (Relation.ReflTransGen.tail k (show step w v from ⟨p,by omega,q⟩))
    exact ⟨w,p,by rw [show g w = f w from if_neg nw];exact q⟩
  have strict : (∑ v, f v) < ∑ v, g v := by
    apply sum_lt_sum
    · intro v _
      unfold g;split <;> omega
    exact ⟨y,mem_univ _,by simp [g,ry,pd]⟩
  exact strict.not_ge (bestF.2 g ok)
#print axioms traceRank
#print axioms bounded
#print axioms best
#print axioms start
#print axioms promote
end BurrP1.Twin.Spine
