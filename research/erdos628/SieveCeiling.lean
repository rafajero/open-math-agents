import SieveFibre
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628, P65. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Sieve
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn E628.Freeze
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]
variable {L₀ : Finset (Fin 5)}
variable {F L O : Finset ℕ} {r s₀ : ℕ}

theorem ceiling (no : ∀ x ∈ I, ¬ G.Adj x a)
    (b₁ : b ∈ D) (u₁ : u ∈ D)
    (ab : G.Adj a b) (au : G.Adj a u) (bu : G.Adj b u) :
    (solos G (insert a D) I).card ≤ (ports G D I a).card * 3 := by
  classical
  have : Nonempty V := ⟨a⟩
  let R := solos G (insert a D) I
  have chooseP : ∀ r ∈ R, ∃ g x, Single G (insert a D) I g x ∧ trace (insert a D) g = r :=
    fun _ j => (mem_filter.mp j).2
  choose! p x s full using chooseP
  let t := fun r => trace D (p r)
  have into : (↑R : Set (Set (V × V))).MapsTo t (ports G D I a) := by
    intro r i
    obtain ⟨c,d⟩ := drop G no (s r i)
    exact mem_filter.mpr ⟨mem_univ _,p r,x r,c,d,rfl⟩
  have z : ∀ r ∈ ports G D I a, (R.filter fun q => t q = r).card ≤ 3 := by
    intro r i
    obtain ⟨_,g,v,j,_,rfl⟩ := mem_filter.mp i
    refine le_trans (fibreBound G (p:=p) no ?_ ?_ ?_) (span G b₁ u₁ ab au bu j)
    · exact fun y m => ⟨x y,s y (mem_filter.mp m).1⟩
    · exact fun _ m => (mem_filter.mp m).2
    exact fun _ m => full _ (mem_filter.mp m).1
  have l := sum_le_sum z
  rw [← card_eq_sum_card_fiberwise into,sum_const,smul_eq_mul] at l
  exact l

theorem portsLower (st : Stable G I) (ij : I ⊆ J) (high : 6 ≤ rk G J)
    (low : ∀ x ∈ I, rk G (J.erase x) ≤ 5)
    (no : ∀ x ∈ I, ¬ G.Adj x a) (ja : J \ I = insert a D) :
    I.card ≤ (ports G D I a).card := by
  classical
  have e : ∀ x ∈ I, ∃ g, Single G (insert a D) I g x := by
    rw [← ja]
    exact fun _ i => (singleCritical G i ij st high).mpr (low _ i)
  choose! p s using e
  apply card_le_card_of_injOn (fun x => trace D (p x))
  · intro x i
    obtain ⟨c,d⟩ := drop G no (s x i)
    exact mem_filter.mpr ⟨mem_univ _,p x,x,c,d,rfl⟩
  exact fun x i y j l => same G (drop G no (s x i)).1 (drop G no (s y j)).1 l

#print axioms ceiling
#print axioms portsLower
end E628.Sieve
