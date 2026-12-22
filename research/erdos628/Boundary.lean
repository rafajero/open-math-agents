import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.SplitIfs

/- Rafael Jerônimo de Lima e Silva with Codex. Auxiliary results for Erdős 628.
The exact deletion boundary for mixing two colourings, one missing a vertex,
and a five-colour switch on two stable sets after one edge is suppressed.
Neither result guarantees a feasible deletion or a repair of the edge. -/
namespace E628.P101
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {W I J R Z A D E S T U H B : Finset V} {f g : V → ℕ} {P : Finset ℕ}
  {a b x y z r s t : V} {i j k d u v : ℕ}
variable {h : V → ℕ} {j : ℕ} {p q v : V}
def Paint (G : SimpleGraph V) (A : Finset V) (f : V → ℕ) (P : Finset ℕ) : Prop :=
  (∀ x ∈ A, f x ∈ P) ∧ (∀ x ∈ A, ∀ y ∈ A, G.Adj x y → f x ≠ f y)
def Stable (G : SimpleGraph V) (S : Finset V) := ∀ p ∈ S, ∀ q ∈ S, G.Adj p q → False
def cutEdge (G : SimpleGraph V) (z t : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ (u = z ∧ v = t ∨ u = t ∧ v = z)
  symm := by
    constructor
    rintro u v ⟨e,h⟩
    exact ⟨e.symm,by tauto⟩
  loopless := by
    constructor
    exact fun v h => h.1.ne rfl

/-- Crossing conflicts of a prescribed mixture. -/
noncomputable def boundary (G : SimpleGraph V) (U S : Finset V) (h f : V → ℕ) : Finset V := by
  classical
  exact (U \ S).filter fun v => ∃ r ∈ S, G.Adj r v ∧ h r = f v

omit [Fintype V] in
theorem boundarySpec {v' : V} : v' ∈ boundary G U S h f ↔
    v' ∈ U \ S ∧ ∃ r ∈ S, G.Adj r v' ∧ h r = f v' := by
  classical
  simp [boundary]

omit [Fintype V] in
theorem mixIff (sub : S ⊆ U) (zz : z ∈ S)
    (inside' : Paint G S h P) (outside' : Paint G (U.erase z) f P)
    (dis : Disjoint S E) :
    Paint G (U \ E) (fun v => if v ∈ S then h v else f v) P ↔ boundary G U S h f ⊆ E := by
  constructor
  · intro pa v vi
    obtain ⟨d,r,j,e,eq⟩ := boundarySpec.mp vi
    by_contra k
    have bad := pa.2 _ (mem_sdiff.mpr ⟨sub j,Finset.disjoint_left.mp dis j⟩)
      _ (mem_sdiff.mpr ⟨(mem_sdiff.mp d).1,k⟩) e
    simp only [if_pos j,if_neg (mem_sdiff.mp d).2] at bad
    exact bad eq
  intro incl
  have out (v) (i : v ∈ U \ E) (l : v ∉ S) : v ∈ U.erase z :=
    mem_erase.mpr ⟨fun b => l (b.symm ▸ zz),(mem_sdiff.mp i).1⟩
  have diff' (r) (j : r ∈ S) (v) (i : v ∈ U \ E) (l : v ∉ S) (e : G.Adj r v) : h r ≠ f v :=
    fun eq => (mem_sdiff.mp i).2 (incl (boundarySpec.mpr
      ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp i).1,l⟩,r,j,e,eq⟩))
  constructor
  · intro v i
    dsimp only
    split
    · exact inside'.1 _ ‹_›
    exact outside'.1 _ (out _ i ‹_›)
  intro r i v j e
  dsimp only
  split_ifs with a' b' b'
  · exact inside'.2 _ a' _ b' e
  · exact diff' _ a' _ j b' e
  · exact (diff' _ b' _ i a' e.symm).symm
  exact outside'.2 _ (out _ i a') _ (out _ j b') e

noncomputable def hits (G : SimpleGraph V) (A I : Finset V) (f : V → ℕ) (i : ℕ) := by
  classical
  exact A.filter fun v => f v = i ∧ ∃ w ∈ I, G.Adj w v

omit [Fintype V] [DecidableEq V] in
theorem hitsSpec : v ∈ hits G A I f i ↔ v ∈ A ∧ f v = i ∧ ∃ w ∈ I, G.Adj w v := by
  classical
  simp [hits]

omit [Fintype V] in
theorem mixMargins (cover : W ⊆ I ∪ J ∪ A) (si : Stable G I) (sj : Stable G J)
    (pa : Paint (cutEdge G z t) A f (range 5)) (fz : f z = i)
    (az : z ∈ A) (pz : p ∈ I) (zp : G.Adj p z)
    (ci : i ∈ range 5) (cj : j ∈ range 5) (dif : i ≠ j) :
    Paint G (W \ (hits G A I f i ∪ hits G A J f j))
      (fun u => if u ∈ I then i else if u ∈ J then j else f u) (range 5) := by
  have a (u) (h : u ∈ W \ (hits G A I f i ∪ hits G A J f j)) (m : u ∉ I) (n : u ∉ J) :
      u ∈ A := (mem_union.mp (cover (mem_sdiff.mp h).1)).resolve_left
        (fun l => (mem_union.mp l).elim m n)
  have no (u) (h : u ∈ W \ (hits G A I f i ∪ hits G A J f j)) :
      u ≠ z := by
    rintro rfl
    exact (mem_sdiff.mp h).2 (mem_union_left _ (hitsSpec.mpr ⟨az,fz,p,pz,zp⟩))
  constructor
  · intro u h
    dsimp only
    split
    · exact ci
    split
    · exact cj
    exact pa.1 u (a _ h ‹_› ‹_›)
  intro u h w k e
  dsimp only
  split <;> split
  · exact (si _ ‹_› _ ‹_› e).elim
  · split
    · exact dif
    intro d
    exact (mem_sdiff.mp k).2 (mem_union_left _ (hitsSpec.mpr ⟨a _ k ‹_› ‹_›,d.symm,u,‹_›,e⟩))
  · split
    · exact dif.symm
    split
    · exact (sj _ ‹_› _ ‹_› e).elim
    · intro d
      exact (mem_sdiff.mp k).2 (mem_union_right _ (hitsSpec.mpr ⟨a _ k ‹_› ‹_›,d.symm,u,‹_›,e⟩))
  split
  · intro d
    exact (mem_sdiff.mp h).2 (mem_union_left _ (hitsSpec.mpr ⟨a _ h ‹_› ‹_›,d,w,‹_›,e.symm⟩))
  split
  · intro d
    exact (mem_sdiff.mp h).2 (mem_union_right _ (hitsSpec.mpr ⟨a _ h ‹_› ‹_›,d,w,‹_›,e.symm⟩))
  exact pa.2 _ (a _ h ‹_› ‹_›) _ (a _ k ‹_› ‹_›) ⟨e,fun d =>
    d.elim (fun l => no _ h l.1) (fun l => no _ k l.2)⟩

omit [Fintype V] in
theorem reversedHits (dif : i ≠ j)
    (h : v ∈ hits G A {p} f i ∪ hits G A {q} f j)
    (k : v ∈ hits G A {q} f i ∪ hits G A {p} f j) :
    G.Adj v p ∧ G.Adj v q := by
  simp only [mem_union,hitsSpec,mem_singleton,exists_eq_left] at h k
  rcases h with ⟨_,a,b⟩|⟨_,a,b⟩ <;> rcases k with ⟨_,c,d⟩|⟨_,c,d⟩
  · exact ⟨b.symm,d.symm⟩
  · exact (dif (a.symm.trans c)).elim
  · exact (dif (c.symm.trans a)).elim
  exact ⟨d.symm,b.symm⟩

end E628.P101
