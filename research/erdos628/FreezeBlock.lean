import FreezeLaw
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

open OMA.R_Erdos628_erdos_628_R2 (color_minimum)

/-- A certificate can be tested on H minus a single point. -/
def CoversAll (D A : Finset V) :=
  ∀ g : V → ℕ, Proper G D g → (D.image g).card ≤ 5 → ∃ y ∈ A, Stops G D g 5 y

theorem coverIff (st : Stable G A) :
    CoversAll G D A ↔ 6 ≤ rk G (D ∪ A) := by
  constructor
  · intro all
    by_contra! sm
    obtain ⟨g,p,n⟩ := (color_minimum G (D ∪ A)).1
    change ((D ∪ A).image g).card = rk G (D ∪ A) at n
    have sz : ((D ∪ A).image g).card ≤ 5 := by omega
    have s : D ⊆ D ∪ A := subset_union_left
    obtain ⟨x,i,m⟩ := all g (fun _ i _ j => p _ (s i) _ (s j))
      ((card_le_card (image_subset_image s)).trans sz)
    exact slack G p sz s (mem_union_right _ i) m
  intro high g pg n
  have low : rk G D ≤ (D.image g).card := TihanyCompression.lower G pg
  have l := high.trans ((runion G D A).trans (Nat.add_le_add le_rfl (stableLow G st)))
  have eq : (D.image g).card = 5 := by omega
  by_contra! no
  have ex {x} (i : x ∈ (D ∪ A) \ D) : x ∈ A :=
    (mem_union.mp (mem_sdiff.mp i).1).resolve_left (mem_sdiff.mp i).2
  obtain ⟨h,p,t,_⟩ := extendFull G (X:=D ∪ A) pg eq
    (fun _ i _ j => st _ (ex i) _ (ex j)) (fun y i => no y (ex i))
  have b : rk G (D ∪ A) ≤ ((D ∪ A).image h).card := TihanyCompression.lower G p
  have := card_le_card t
  omega

theorem blockedWin (mx : MaxThree G W X) (st : Stable G A) (sub : A ⊆ X)
    (i : x ∈ W \ X) (cov : CoversAll G ((W \ X).erase x) A) : Split G W 6 3 := by
  have high := (coverIff G st).mp cov
  refine omitWin G mx st sub i (high.trans (rmono G ?_))
  intro y t
  rcases mem_union.mp t with a|a
  · exact mem_erase.mpr ⟨(mem_erase.mp a).1,mem_union_left _ (mem_erase.mp a).2⟩
  exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp i).2 (e ▸ sub a),mem_union_right _ a⟩

theorem avoids (ns : ¬ Split G W 6 3) (mx : MaxThree G W X)
    (st : Stable G A) (sub : A ⊆ X) (i : x ∈ W \ X) :
    let D := (W \ X).erase x
    ∃ g, Proper G D g ∧ (D.image g).card ≤ 5 ∧ ∀ v ∈ A, ¬ Stops G D g 5 v := by
  have h : ¬ CoversAll G ((W \ X).erase x) A := fun t => ns (blockedWin G mx st sub i t)
  unfold CoversAll at h
  push Not at h
  exact h

#print axioms coverIff
#print axioms blockedWin
#print axioms avoids
end E628.Freeze
