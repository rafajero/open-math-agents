import FreezeTogether
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628, P64. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Freeze
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]
variable {L₀ : Finset (Fin 5)}
variable {F L O : Finset ℕ} {r s₀ : ℕ}

/-- Inclusion maximality among three-colourable subsets of W. -/
def MaxThree (W X : Finset V) : Prop :=
  X ⊆ W ∧ rk G X ≤ 3 ∧ ∀ Y ⊆ W, X ⊆ Y → rk G Y ≤ 3 → Y ⊆ X

omit [Fintype V] in
theorem enlarge (sub : X ⊆ W) (low : rk G X ≤ 3) :
    ∃ Y, X ⊆ Y ∧ MaxThree G W Y := by
  classical
  let B := W.powerset.filter (fun Y => X ⊆ Y ∧ rk G Y ≤ 3)
  have i : X ∈ B := mem_filter.mpr ⟨mem_powerset.mpr sub,Subset.refl _,low⟩
  obtain ⟨Y,j,m⟩ := exists_max_image B Finset.card ⟨_,i⟩
  obtain ⟨a,b,c⟩ := mem_filter.mp j
  refine ⟨Y,b,mem_powerset.mp a,c,?_⟩
  intro Z w y l
  have n : Z ∈ B := mem_filter.mpr ⟨mem_powerset.mpr w,b.trans y,l⟩
  exact (eq_of_subset_of_card_le y (m Z n)).ge

/-- Even a single extra point leaves an odd obstruction after discarding
ANY independent subset of the maximal three-colourable domain. -/
theorem extra (mx : MaxThree G W X) (st : Stable G A) (u : x ∈ W \ X) :
    3 ≤ rk G (insert x (X \ A)) := by
  by_contra! small
  have cov : insert x X ⊆ A ∪ insert x (X \ A) := by
    intro y i
    simp only [mem_insert,mem_union,mem_sdiff] at *
    tauto
  have a := (rmono G cov).trans ((runion G _ _).trans
    (Nat.add_le_add (stableLow G st) (Nat.le_of_lt_succ small)))
  obtain ⟨m,n⟩ := mem_sdiff.mp u
  exact n (mx.2.2 _ (insert_subset m mx.1) (subset_insert _ _) a (mem_insert_self _ _))

/-- A concrete win, with no non-splitting assumption. -/
theorem omitWin (mx : MaxThree G W X) (st : Stable G A) (sub : A ⊆ X)
    (u : x ∈ W \ X) (high : 6 ≤ rk G (((W \ X) ∪ A).erase x)) :
    Split G W 6 3 := by
  have v : ((W \ X) ∪ A).erase x ⊆ W :=
    (erase_subset _ _).trans (union_subset sdiff_subset (sub.trans mx.1))
  refine ⟨_,v,high,(extra G mx st u).trans (rmono G ?_)⟩
  intro y i
  rcases mem_insert.mp i with rfl|b
  · exact mem_sdiff.mpr ⟨(mem_sdiff.mp u).1,notMem_erase _ _⟩
  obtain ⟨m,n⟩ := mem_sdiff.mp b
  exact mem_sdiff.mpr ⟨mx.1 m,fun k =>
    (mem_sdiff.mp ((mem_union.mp (mem_erase.mp k).2).resolve_right n)).2 m⟩

theorem commonCore (ns : ¬ Split G W 6 3) (mx : MaxThree G W X)
    (st : Stable G A) (sub : A ⊆ X)
    (inc : C ⊆ (W \ X) ∪ A) (high : 6 ≤ rk G C) : W \ X ⊆ C := by
  intro x i
  by_contra no
  apply ns
  apply omitWin G mx st sub i
  exact high.trans (rmono G (fun _ m => mem_erase.mpr ⟨fun e => no (e ▸ m),inc m⟩))

#print axioms enlarge
#print axioms extra
#print axioms omitWin
#print axioms commonCore
end E628.Freeze
