import SieveSides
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

theorem pinned (sys : System G W 5 3 P B₀) (q : Target G W 3 Q)
    (m : a ∈ common G W Q) :
    ∃ B ⊆ wing G W a Q, B.card = 4 ∧ common G W (insert a B) = Q := by
  classical
  let R := (B₀ Q).filter fun x => P Q x ≠ P Q a
  have j := ((commonMem G).mp m).1
  have e : R.image (P Q) = ((W \ Q).image (P Q)).erase (P Q a) := by
    rw [← sys.full Q q]
    ext v
    simp only [mem_image,mem_erase,mem_filter,R]
    constructor
    · rintro ⟨x,⟨b,h⟩,rfl⟩
      exact ⟨h,x,b,rfl⟩
    rintro ⟨h,x,b,rfl⟩
    exact ⟨x,⟨b,h⟩,rfl⟩
  have sub : R ⊆ wing G W a Q := by
    intro x k
    obtain ⟨b,h⟩ := mem_filter.mp k
    exact mem_erase.mpr ⟨fun t => h (congrArg _ t),sys.inside Q q b⟩
  have z : R.card = 4 := by
    have inj : Set.InjOn (P Q) (↑R : Set V) := fun _ b _ c =>
      Sync.inject G sys q (mem_filter.mp b).1 (mem_filter.mp c).1
    rw [← card_image_of_injOn inj,e,card_erase_of_mem (mem_image_of_mem _ j),sys.size Q q]
  refine ⟨R,sub,z,Cross.recover G q.1
    (insert_subset m (sub.trans (erase_subset _ _))) (sys.proper Q q) ?_⟩
  rw [image_insert,e,insert_erase (mem_image_of_mem _ j)]

theorem seven (sys : System G W 5 3 P B₀)
    (sde : Side G W K u f S a M) (big : 22 ≤ M.card) :
    7 ≤ (region G W a M).card := by
  classical
  have pick : ∀ Q ∈ M, ∃ B ⊆ wing G W a Q, B.card = 4 ∧
      common G W (insert a B) = Q := by
    intro Q i
    have j : a ∈ common G W Q ∩ K := by rw [(sde Q i).2.2];simp
    exact pinned G sys (sde Q i).1 (mem_inter.mp j).1
  choose! R sub n recov using pick
  have into : M.image R ⊆ powersetCard 4 (region G W a M) := by
    intro r i
    obtain ⟨Q,j,rfl⟩ := mem_image.mp i
    exact mem_powersetCard.mpr ⟨fun _ k => mem_biUnion.mpr ⟨Q,j,sub Q j k⟩,n Q j⟩
  have inj : Set.InjOn R (↑M : Set (Finset V)) := by
    intro Q i T j h
    exact (recov Q i).symm.trans ((congrArg (fun b => common G W (insert a b)) h).trans
      (recov T j))
  have l := card_le_card into
  rw [card_image_of_injOn inj,card_powersetCard] at l
  by_contra! small
  have t := Nat.choose_le_choose 4 (show (region G W a M).card ≤ 6 by omega)
  exact (by decide : ¬ 22 ≤ Nat.choose 6 4) (big.trans (l.trans t))

#print axioms pinned
#print axioms seven
end E628.Sieve
