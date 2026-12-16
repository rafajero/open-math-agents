import SieveEight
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

noncomputable def reserved (D : Finset V) (a : V) : Finset (Set (V × V)) := by
  classical
  exact univ.filter fun t => ∃ g, Proper G D g ∧ (D.image g).card ≤ 5 ∧
    Stops G D g 5 a ∧ trace D g = t

theorem budget (D I : Finset V) (a : V) :
    (ports G D I a).card + (reserved G D a).card + (partitions G D 4).card ≤
      (partitions G D 5).card := by
  classical
  let L := ports G D I a
  let B := reserved G D a
  have dis : Disjoint L B := by
    apply disjoint_left.mpr
    intro r i j
    obtain ⟨_,g,_,_,no,rfl⟩ := mem_filter.mp i
    obtain ⟨_,h,_,_,m,e⟩ := mem_filter.mp j
    exact no ((invariant G e 5 a).mp m)
  have active : ∀ r ∈ L ∪ B, ∃ g, Proper G D g ∧ (D.image g).card = 5 ∧ trace D g = r := by
    intro r i
    rcases mem_union.mp i with j|j
    · obtain ⟨_,g,_,p,_,e⟩ := mem_filter.mp j
      exact ⟨g,p.1,five G p,e⟩
    obtain ⟨_,g,p,n,m,e⟩ := mem_filter.mp j
    exact ⟨g,p,le_antisymm n (le_trans m (card_le_card (image_subset_image (included G)))),e⟩
  have sub : L ∪ B ⊆ partitions G D 5 \ partitions G D 4 := by
    intro r i
    obtain ⟨g,p,n,rfl⟩ := active r i
    refine mem_sdiff.mpr ⟨canonical G _ _ g p n.le,?_⟩
    intro j
    obtain ⟨_,_,_,k,e⟩ := mem_filter.mp j
    have v := (traceBound e (Subset.refl D)).trans k
    omega
  have le : partitions G D 4 ⊆ partitions G D 5 := by
    intro r i
    obtain ⟨_,g,p,n,rfl⟩ := mem_filter.mp i
    exact canonical G _ _ g p (n.trans (by decide))
  have h := Nat.add_le_add_left (card_le_card sub) (partitions G D 4).card
  rw [card_union_of_disjoint dis] at h
  have e := card_sdiff_add_card_eq_card le
  unfold L B at h
  omega

omit [Fintype V] in
theorem uniqSignature (p : ∀ y ∈ W, Stops G D g 5 y ↔ y ∈ T)
    (r : ∀ y ∈ W, Stops G D h 5 y ↔ y ∈ Q)
    (tw : T ⊆ W) (qw : Q ⊆ W) (e : trace D g = trace D h) : T = Q := by
  ext y
  by_cases w : y ∈ W
  · rw [← p _ w,← r _ w,invariant G e]
  exact iff_of_false (fun j => w (tw j)) (fun j => w (qw j))

#print axioms budget
#print axioms uniqSignature
end E628.Sieve
