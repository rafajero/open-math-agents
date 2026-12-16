import TrioTotal
/- Erdős 628, P62. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Trio
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]

/-- Count distinct obstruction sets, ignoring all multiplicities due to
different partitions inducing the same set. -/
noncomputable def signatures (W Z : Finset V) := by
  classical
  exact W.powerset.filter fun T => Target G W 3 T ∧
    ∃ g : V → ℕ, Proper G Z g ∧ (Z.image g).card = 5 ∧
      ∀ x ∈ W, Stops G Z g 5 x ↔ x ∈ T

theorem realized (sys : System G W 5 3 P B₀) (h : Target G W 3 T)
    (zt : Z ⊆ W \ T) (sub : common G W T ⊆ Z) : T ∈ signatures G W Z := by
  classical
  have inn := (sys.inside T h).trans sub
  have l := card_le_card (image_subset_image (f:=P T) inn)
  rw [sys.full T h,sys.size T h] at l
  exact mem_filter.mpr ⟨mem_powerset.mpr h.1,h,P T,
    fun _ i _ j => sys.proper _ h _ (zt i) _ (zt j),
    le_antisymm ((card_le_card (image_subset_image zt)).trans (sys.size _ h).le) l,
    fun _ i => exactStops G sys h zt inn i⟩

theorem signatureBound (W Z : Finset V) :
    (signatures G W Z).card + (partitions G Z 4).card ≤ (partitions G Z 5).card := by
  classical
  have sub : partitions G Z 4 ⊆ partitions G Z 5 := by
    intro r i
    obtain ⟨_,g,p,n,rfl⟩ := mem_filter.mp i
    exact canonical G _ _ _ p (n.trans (by decide))
  rw [← card_sdiff_add_card_eq_card sub]
  apply Nat.add_le_add_right
  have get : ∀ T ∈ signatures G W Z, ∃ g : V → ℕ, Proper G Z g ∧ (Z.image g).card = 5 ∧
      ∀ x ∈ W, Stops G Z g 5 x ↔ x ∈ T := fun _ i => (mem_filter.mp i).2.2
  choose! p hp n e using get
  apply card_le_card_of_injOn (fun T => trace Z (p T))
  · intro T i
    refine mem_sdiff.mpr ⟨canonical G _ _ _ (hp T i) (n T i).le,?_⟩
    intro b
    obtain ⟨_,_,_,k,eq⟩ := mem_filter.mp b
    have l := (traceBound eq (Subset.refl Z)).trans k
    rw [n T i] at l
    omega
  intro T i U j eq
  ext x
  by_cases h : x ∈ W
  · rw [← e T i x h,← e U j x h,invariant G eq]
  exact iff_of_false (fun m => h (mem_powerset.mp (mem_filter.mp i).1 m))
    (fun m => h (mem_powerset.mp (mem_filter.mp j).1 m))

#print axioms realized
#print axioms signatureBound
end E628.Trio
