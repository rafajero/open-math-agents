import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith

/-!
# Saturation in two independent sets and overlapping palettes
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Auxiliary results motivated by the Burr problem and Falcury's reduction.
The paths use the underlying undirected graph. Neither endpoint adjacency
nor an orientation of the connecting edges is assumed or proved.
-/
namespace BurrCross
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {D X : Finset V} {n : ℕ}

def Paint (A : V → V → Prop) (B : Finset V) (p : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ B, f x < p) ∧ ∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y

def Touch (A : V → V → Prop) (x y : V) := A x y ∨ A y x

def Full (A : V → V → Prop) (R : Finset V) (n : ℕ) (c : V → ℕ) (x : V) :=
  ∀ i < n, ∃ y ∈ R, Touch A x y ∧ c y = i

def Step (A : V → V → Prop) (X : Finset V) (x y : V) :=
  x ∈ X ∧ y ∈ X ∧ Touch A x y

/-- The two full vertices can be chosen in a single component. -/
theorem connectedBills (bad : ¬ Paint A D (n+1)) (_sub : X ⊆ D)
    (P : V → Prop) (bi : ∀ x ∈ X, ∀ y ∈ X, Touch A x y → (P x ↔ ¬ P y))
    (c : V → ℕ) (bound : ∀ x ∈ D \ X, c x < n)
    (proper : ∀ x ∈ D \ X, ∀ y ∈ D \ X, A x y → c x ≠ c y) :
    ∃ x ∈ X, ∃ y ∈ X, P x ∧ ¬ P y ∧ Full A (D \ X) n c x ∧
      Full A (D \ X) n c y ∧ Relation.ReflTransGen (Step A X) x y := by
  let R := D \ X
  let F := Full A R n c
  let L := fun y => ∃ x ∈ X, P x ∧ F x ∧ Relation.ReflTransGen (Step A X) x y
  by_contra no
  let M := X.filter fun x => ¬ (P x ↔ L x)
  have miss (x) (h : x ∈ M) : ∃ j < n, ∀ y ∈ R, Touch A x y → c y ≠ j := by
    obtain ⟨u,v⟩ := mem_filter.mp h
    have f : ¬ Full A R n c x := by
      intro fx
      apply v
      exact ⟨fun p => ⟨x,u,p,fx,.refl⟩,fun ⟨z,w,p,g,t⟩ => by
        by_contra b
        exact no ⟨z,w,x,u,p,b,g,fx,t⟩⟩
    unfold Full at f
    push Not at f
    exact f
  choose k small avoid using miss
  have swap (x) (u : x ∈ X) (y) (v : y ∈ X) (e : A x y) :
      (x ∈ M ↔ y ∉ M) := by
    have l : L x ↔ L y := by
      constructor
      · rintro ⟨z,h,p,f,t⟩
        exact ⟨z,h,p,f,t.tail ⟨u,v,.inl e⟩⟩
      · rintro ⟨z,h,p,f,t⟩
        exact ⟨z,h,p,f,t.tail ⟨v,u,.inr e⟩⟩
    have b := bi x u y v (.inl e)
    simp only [M,mem_filter,u,v,true_and,b,l]
    by_cases yy : P y <;> by_cases ll : L y <;> simp [yy,ll]
  let g := fun x => if h : x ∈ M then k x h else if x ∈ X then n else c x
  apply bad
  refine ⟨g,?_,?_⟩
  · intro x u
    unfold g
    split_ifs with h t
    · exact (small x h).trans (Nat.lt_succ_self n)
    · exact Nat.lt_succ_self n
    · exact (bound x (mem_sdiff.mpr ⟨u,t⟩)).trans (Nat.lt_succ_self n)
  intro x u y v e
  have mx : x ∈ M → x ∈ X := fun h => (mem_filter.mp h).1
  have my : y ∈ M → y ∈ X := fun h => (mem_filter.mp h).1
  unfold g
  split_ifs with a b d t j r s q
  · exact ((swap x (mx a) y (my b) e).mp a b).elim
  · exact (small x a).ne
  · exact (avoid x a y (mem_sdiff.mpr ⟨v,d⟩) (.inl e)).symm
  · exact (small y j).ne'
  · exact (a ((swap x t y r e).mpr j)).elim
  · exact (bound y (mem_sdiff.mpr ⟨v,r⟩)).ne'
  · exact avoid y s x (mem_sdiff.mpr ⟨u,t⟩) (.inr e)
  · exact (bound x (mem_sdiff.mpr ⟨u,t⟩)).ne
  · exact proper x (mem_sdiff.mpr ⟨u,t⟩) y (mem_sdiff.mpr ⟨v,q⟩) e

variable {U W : Finset V} {a b : ℕ}

def Good (A : V → V → Prop) (S : Finset V) (a : ℕ) (f : V → ℕ) :=
  (∀ x ∈ S, f x < a) ∧ ∀ x ∈ S, ∀ y ∈ S, A x y → f x ≠ f y

/-- Last colors are arbitrary up to independent permutations of the palettes. -/
theorem pairChain (bad : ¬ Paint A D (a+b+1)) (dis : Disjoint U W)
    (f g : V → ℕ) (u : Good A (D \ W) (a+1) f) (w : Good A (D \ U) (b+1) g) :
    ∃ X ⊆ D, ∃ c, Good A (D \ X) (a+b) c ∧
      (∀ x ∈ X, ∀ y ∈ X, Touch A x y →
        ((x ∈ U ∧ f x = a ∧ y ∈ W ∧ g y = b) ∨
         (y ∈ U ∧ f y = a ∧ x ∈ W ∧ g x = b))) ∧
      ∃ x ∈ X, ∃ y ∈ X, x ∈ U ∧ f x = a ∧ y ∈ W ∧ g y = b ∧
        Full A (D \ X) (a+b) c x ∧ Full A (D \ X) (a+b) c y ∧
        Relation.ReflTransGen (Step A X) x y := by
  let I := fun x => x ∉ W ∧ f x < a
  let J := fun x => x ∉ U ∧ g x < b
  let X := D.filter fun x => ¬ I x ∧ ¬ J x
  let c := fun x => if I x then f x else a + g x
  have side (x) (t : x ∈ D \ X) : I x ∨ J x := by
    obtain ⟨h,k⟩ := mem_sdiff.mp t
    exact or_iff_not_imp_left.mpr fun i => by
      by_contra j
      exact k (mem_filter.mpr ⟨h,i,j⟩)
  have col : Good A (D \ X) (a+b) c := by
    constructor
    · intro x t
      unfold c
      split
      next h => exact h.2.trans_le (Nat.le_add_right _ _)
      next h => exact Nat.add_lt_add_left ((side x t).resolve_left h).2 _
    intro x t y s e
    have dx := (mem_sdiff.mp t).1
    have dy := (mem_sdiff.mp s).1
    unfold c
    split_ifs with i j j
    · exact u.2 x (mem_sdiff.mpr ⟨dx,i.1⟩) y (mem_sdiff.mpr ⟨dy,j.1⟩) e
    · exact (i.2.trans_le (Nat.le_add_right _ _)).ne
    · exact (j.2.trans_le (Nat.le_add_right _ _)).ne'
    · exact fun h => w.2 x (mem_sdiff.mpr ⟨dx,((side x t).resolve_left i).1⟩)
        y (mem_sdiff.mpr ⟨dy,((side y s).resolve_left j).1⟩) e (Nat.add_left_cancel h)
  have left (x) (t : x ∈ X) (h : x ∉ W) : f x = a := by
    obtain ⟨d,i,_⟩ := mem_filter.mp t
    exact le_antisymm (Nat.le_of_lt_succ (u.1 x (mem_sdiff.mpr ⟨d,h⟩)))
      (le_of_not_gt fun l => i ⟨h,l⟩)
  have right (x) (t : x ∈ X) (h : x ∉ U) : g x = b := by
    obtain ⟨d,_,j⟩ := mem_filter.mp t
    exact le_antisymm (Nat.le_of_lt_succ (w.1 x (mem_sdiff.mpr ⟨d,h⟩)))
      (le_of_not_gt fun l => j ⟨h,l⟩)
  have sub : X ⊆ D := filter_subset _ _
  have edge (x) (t : x ∈ X) (y) (s : y ∈ X) (e : Touch A x y) :
      (x ∈ U ∧ f x = a ∧ y ∈ W ∧ g y = b) ∨ (y ∈ U ∧ f y = a ∧ x ∈ W ∧ g x = b) := by
    have l : x ∈ W ∨ y ∈ W := by
      by_contra! h
      have i := mem_sdiff.mpr ⟨sub t,h.1⟩
      have j := mem_sdiff.mpr ⟨sub s,h.2⟩
      have z := (left x t h.1).trans (left y s h.2).symm
      exact e.elim (fun k => u.2 _ i _ j k z) (fun k => u.2 _ j _ i k z.symm)
    have r : x ∈ U ∨ y ∈ U := by
      by_contra! h
      have i := mem_sdiff.mpr ⟨sub t,h.1⟩
      have j := mem_sdiff.mpr ⟨sub s,h.2⟩
      have z := (right x t h.1).trans (right y s h.2).symm
      exact e.elim (fun k => w.2 _ i _ j k z) (fun k => w.2 _ j _ i k z.symm)
    rcases r with h|h
    · have j := l.resolve_left (disjoint_left.mp dis h)
      exact .inl ⟨h,left x t (disjoint_left.mp dis h),j,right y s (disjoint_left.mp dis.symm j)⟩
    have j := l.resolve_right (disjoint_left.mp dis h)
    exact .inr ⟨h,left y s (disjoint_left.mp dis h),j,right x t (disjoint_left.mp dis.symm j)⟩
  have bi (x) (t : x ∈ X) (y) (s : y ∈ X) (e : Touch A x y) : x ∈ U ↔ y ∉ U := by
    rcases edge x t y s e with h|h
    · exact iff_of_true h.1 (disjoint_left.mp dis.symm h.2.2.1)
    exact iff_of_false (disjoint_left.mp dis.symm h.2.2.1) (not_not.mpr h.1)
  obtain ⟨x,t,y,s,i,j,p,q,path⟩ := connectedBills bad sub (fun x => x ∈ U) bi c col.1 col.2
  have endW : y ∈ W := by
    cases path with
    | refl => exact (j i).elim
    | tail _ h =>
      rcases edge _ h.1 _ h.2.1 h.2.2 with z|z
      · exact z.2.2.1
      exact (j z.1).elim
  exact ⟨X,sub,c,col,edge,x,t,y,s,i,left x t (disjoint_left.mp dis i),endW,
    right y s j,p,q,path⟩

/-- FC34 with the exterior parts already painted using disjoint palettes.
Only the groups outside the painted union are needed. -/
theorem groupChain {H G R : Finset V} (h : Paint A H 1) (g : Paint A G 1)
    (bad : ¬ Paint A (R ∪ (H ∪ G)) (n+1)) (c : V → ℕ) (col : Good A R n c) :
    ∃ x ∈ (H ∪ G) \ R, ∃ y ∈ (H ∪ G) \ R, x ∈ H ∧ y ∈ G ∧
      Full A R n c x ∧ Full A R n c y ∧
      Relation.ReflTransGen (Step A ((H ∪ G) \ R)) x y := by
  let X := (H ∪ G) \ R
  let S := R ∪ (H ∪ G)
  have sub : X ⊆ S := fun _ t => mem_union_right _ (mem_sdiff.mp t).1
  have eq : S \ X = R := by
    ext z
    simp only [S,X,mem_sdiff,mem_union]
    by_cases i : z ∈ R <;> simp [i]
    exact fun h k => h.resolve_left k
  have ind (B : Finset V) (b : Paint A B 1) (x y) (i : x ∈ B) (j : y ∈ B)
      (e : Touch A x y) : False := by
    obtain ⟨f,l,p⟩ := b
    have := l x i
    have := l y j
    exact e.elim (fun t => p x i y j t (by omega)) (fun t => p y j x i t (by omega))
  have bi (x) (u : x ∈ X) (y) (v : y ∈ X) (e : Touch A x y) : x ∈ H ↔ y ∉ H := by
    refine ⟨fun i j => ind H h x y i j e,fun j => ?_⟩
    by_contra i
    exact ind G g x y ((mem_union.mp (mem_sdiff.mp u).1).resolve_left i)
      ((mem_union.mp (mem_sdiff.mp v).1).resolve_left j) e
  have k := connectedBills bad sub (fun x => x ∈ H) bi c (by rw [eq]; exact col.1)
    (by rw [eq]; exact col.2)
  rw [eq] at k
  obtain ⟨x,t,y,s,i,j,p,q,l⟩ := k
  exact ⟨x,t,y,s,i,(mem_union.mp (mem_sdiff.mp s).1).resolve_left j,p,q,l⟩

def Linked (A : V → V → Prop) (D U W : Finset V) (a b : ℕ) :=
  ∀ f g, Good A (D \ W) (a+1) f → Good A (D \ U) (b+1) g →
    ∃ x ∈ U, ∃ y ∈ W, f x = a ∧ g y = b ∧ Touch A x y

theorem allPairs (bad : ¬ Paint A D (a+b+1)) (dis : Disjoint U W) :
    Linked A D U W a b := by
  intro f g i j
  obtain ⟨X,_,_,_,edges,x,_,y,_,hx,_,hy,_,_,_,p⟩ := pairChain bad dis f g i j
  cases p with
  | refl => exact (disjoint_left.mp dis hx hy).elim
  | tail _ h =>
    rcases edges _ h.1 _ h.2.1 h.2.2 with e|e
    · exact ⟨_,e.1,_,hy,e.2.1,e.2.2.2,h.2.2⟩
    exact (disjoint_left.mp dis e.1 hy).elim

end BurrCross
