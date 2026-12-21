import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.RingNF
/-!
# A finite degree threshold on directed graphs

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
An auxiliary result from work on the oriented tree conjecture of Burr.
For a relation with no odd directed closed walk and a fixed set, select exactly those
vertices whose outdegree into the enlarged set is at most m.
The finite fixed point argument uses the two colour classes separately.
When m is zero and the external set is empty this recovers Richardson's
kernel theorem. For context the existence statement is also an instance
of fixed point results for Boolean networks without negative cycles
(Aracena, see also the paper Fixed points and connections between
positive and negative cycles in Boolean networks).
The argument here is direct, via terminal components. No assertion about a general oriented tree is made here.
-/

namespace DegreeThreshold
open Finset
open scoped Classical
variable {V : Type} {E : V → V → Prop} {R : Finset V}
def Paint (A : V → V → Prop) (B : Finset V) (p : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ B, f x < p) ∧ ∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y
noncomputable def deg (A : V → V → Prop) (W : Finset V) (x : V) :=
  (W.filter (A x)).card
-- A finite fixed point for the composition of the two antitone maps.
theorem finiteFixed (P : Finset V) (f : Finset V → Finset V)
    (mono : ∀ B D, B ⊆ D → f B ⊆ f D) (bound : ∀ B, f B ⊆ P) :
    ∃ B, B = f B := by
  obtain ⟨B,hb,hi⟩ := exists_max_image (P.powerset.filter fun S => S ⊆ f S)
    Finset.card ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty_subset _⟩⟩
  have incl := (mem_filter.mp hb).2
  exact ⟨B,eq_of_subset_of_card_le incl
    (hi (f B) (mem_filter.mpr ⟨mem_powerset.mpr (bound B),mono _ _ incl⟩))⟩

theorem degreeCut (col : Paint E R 2) (U : Finset V) (m : ℕ) :
    ∃ K ⊆ R, ∀ x ∈ R, x ∈ K ↔ deg E (U ∪ K) x ≤ m := by
  obtain ⟨c,lt,p⟩ := col
  let P := R.filter fun x => c x = 0
  let Q := R.filter fun x => c x ≠ 0
  let F := fun (L B : Finset V) => L.filter fun x => deg E (U ∪ B) x ≤ m
  have anti (L B D : Finset V) (sub : B ⊆ D) : F L D ⊆ F L B := by
    intro x hx
    obtain ⟨xl,t⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xl,(card_le_card (filter_subset_filter _
      (union_subset_union Subset.rfl sub))).trans t⟩
  obtain ⟨B,same⟩ := finiteFixed P (fun S => F P (F Q S))
    (fun _ _ e => anti _ _ _ (anti _ _ _ e)) (fun _ => filter_subset _ _)
  let D := F Q B
  have bp : B ⊆ P := by rw [same]; exact filter_subset _ _
  have dq : D ⊆ Q := filter_subset _ _
  have br : B ⊆ R := bp.trans (filter_subset _ _)
  have dr : D ⊆ R := dq.trans (filter_subset _ _)
  refine ⟨B ∪ D,union_subset br dr,?_⟩
  intro x xr
  by_cases cx : c x = 0
  · have ns : x ∉ D := fun t => (mem_filter.mp (dq t)).2 cx
    have eq : deg E (U ∪ (B ∪ D)) x = deg E (U ∪ D) x := by
      unfold deg
      congr 1
      ext y
      have n (yb : y ∈ B) (xy : E x y) : False :=
        p x xr y (br yb) xy (cx.trans (mem_filter.mp (bp yb)).2.symm)
      simp only [mem_filter,mem_union]
      tauto
    have val : x ∈ B ↔ x ∈ F P D := Iff.of_eq (congrArg (fun S : Finset V => x ∈ S) same)
    rw [mem_union,or_iff_left ns,eq,val]
    simp only [F,P,mem_filter,xr,cx,true_and]
  have ns : x ∉ B := fun t => cx (mem_filter.mp (bp t)).2
  have eq : deg E (U ∪ (B ∪ D)) x = deg E (U ∪ B) x := by
    unfold deg
    congr 1
    ext y
    have n (yd : y ∈ D) (xy : E x y) : False := by
      have := (mem_filter.mp (dq yd)).2
      have := lt x xr
      have := lt y (dr yd)
      exact p x xr y (dr yd) xy (by omega)
    simp only [mem_filter,mem_union]
    tauto
  rw [mem_union,or_iff_right ns,eq]
  simp only [D,F,Q,mem_filter,xr,cx,ne_eq,not_false_eq_true,true_and]

variable {A : V → V → Prop} {U S : Finset V}
-- A directed walk. Repeated vertices are permitted.
inductive Steps (A : V → V → Prop) (U : Finset V) : V → V → ℕ → Prop
| stop {a} : a ∈ U → Steps A U a a 0
| more {a b c n} : a ∈ U → A a b → Steps A U b c n → Steps A U a c (n+1)

theorem joinSteps {a b c : V} {n m : ℕ} (h : Steps A U a b n) (q : Steps A U b c m) :
    Steps A U a c (m+n) := by
  induction h with
  | stop => exact q
  | more hx e _ ih => exact .more hx e (ih q)

theorem liftSteps {a b : V} {n : ℕ} (h : Steps A U a b n) (inc : U ⊆ S) :
    Steps A S a b n := by
  induction h with
  | stop h => exact .stop (inc h)
  | more hx e _ ih => exact .more (inc hx) e ih

-- Adapt the minimal reachable set in the proof of Richardson's theorem
-- (BurrPool.absorb). All its vertices can return to the same start.
theorem evenSink (ne : R.Nonempty)
    (even : ∀ x ∈ R, ∀ n, Steps E R x x n → n%2 = 0) :
    ∃ D ⊆ R, D.Nonempty ∧ Paint E D 2 ∧ ∀ x ∈ D, ∀ y ∈ R, E x y → y ∈ D := by
  let D := fun x => R.filter (fun y => ∃ n, Steps E R x y n)
  obtain ⟨v,vm,least⟩ := exists_min_image R (fun x => (D x).card) ne
  have stay (x) (hx : x ∈ D v) (y) (hy : y ∈ R) (e : E x y) : y ∈ D v := by
    obtain ⟨xm,n,w⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hy,_,joinSteps w (.more xm e (.stop hy))⟩
  have start : v ∈ D v := mem_filter.mpr ⟨vm,0,.stop vm⟩
  have back (x) (hx : x ∈ D v) : ∃ n, Steps E R x v n := by
    obtain ⟨xm,n,w⟩ := mem_filter.mp hx
    have sub : D x ⊆ D v := by
      intro y hy
      obtain ⟨ym,k,q⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨ym,_,joinSteps w q⟩
    have eq := eq_of_subset_of_card_le sub (least x xm)
    exact (mem_filter.mp (show v ∈ D x from eq.symm ▸ start)).2
  let d (x) := if m : x ∈ D v then (back x m).choose else 0
  have path (x) (hx : x ∈ D v) : Steps E R x v (d x) := by
    rw [show d x = (back x hx).choose from dif_pos hx]
    exact (back x hx).choose_spec
  refine ⟨D v,filter_subset _ _,⟨v,start⟩,⟨fun x => d x % 2,
    fun _ _ => Nat.mod_lt _ (by decide),?_⟩,stay⟩
  intro x hx y hy e
  obtain ⟨xm,n,w⟩ := mem_filter.mp hx
  have := even v vm _ (joinSteps w (path x hx))
  have := even v vm _ (joinSteps w (.more xm e (path y hy)))
  dsimp only
  omega

-- The fixed stock U is arbitrary. Solving a terminal component first
-- leaves its decisions invariant as the remaining vertices are added.
theorem evenDegreeCut (even : ∀ x ∈ R, ∀ n, Steps E R x x n → n%2 = 0)
    (U : Finset V) (m : ℕ) :
    ∃ K ⊆ R, ∀ x ∈ R, x ∈ K ↔ deg E (U ∪ K) x ≤ m := by
  induction R using Finset.strongInductionOn generalizing U with
  | _ R ih =>
    by_cases ne : R.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨∅,Subset.rfl,by simp⟩
    obtain ⟨D,dr,⟨v,vd⟩,col,closed⟩ := evenSink ne even
    obtain ⟨B,bd,fix⟩ := degreeCut col U m
    have sub : R \ D ⊂ R := ⟨sdiff_subset,fun z => (mem_sdiff.mp (z (dr vd))).2 vd⟩
    obtain ⟨L,ls,rest⟩ := ih _ sub
      (fun x xm n w => even x (sub.1 xm) n (liftSteps w sub.1)) (U ∪ B)
    refine ⟨B ∪ L,union_subset (bd.trans dr) (ls.trans sub.1),?_⟩
    intro x xr
    by_cases xd : x ∈ D
    · have xl : x ∉ L := fun t => (mem_sdiff.mp (ls t)).2 xd
      have eq : deg E (U ∪ (B ∪ L)) x = deg E (U ∪ B) x := by
        unfold deg
        congr 1
        ext y
        have no (yl : y ∈ L) (e : E x y) : False :=
          (mem_sdiff.mp (ls yl)).2 (closed x xd y (sub.1 (ls yl)) e)
        simp only [mem_filter,mem_union]
        tauto
      rw [mem_union,or_iff_left xl,eq]
      exact fix x xd
    have xb : x ∉ B := fun t => xd (bd t)
    rw [mem_union,or_iff_right xb,← union_assoc]
    exact rest x (mem_sdiff.mpr ⟨xr,xd⟩)

end DegreeThreshold
