import FreezeReduce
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

/-- The pivot is the only possible obstruction to this two-colouring. -/
structure Pivot (R : Finset V) (x : V) (g : V → ℕ) (L : Finset ℕ) : Prop where
  high : 3 ≤ rk G R
  proper : Proper G (R.erase x) g
  inc : (R.erase x).image g ⊆ L
  two : L.card = 2

theorem pivotRanks (h : Pivot G R x g L) :
    x ∈ R ∧ rk G R = 3 ∧ rk G (R.erase x) = 2 ∧ (R.erase x).image g = L := by
  have low : rk G (R.erase x) ≤ ((R.erase x).image g).card :=
    TihanyCompression.lower G h.proper
  have t := (card_le_card h.inc).trans h.two.le
  have q := h.high
  have m : x ∈ R := by
    by_contra no
    have d := low.trans t
    rw [erase_eq_of_notMem no] at d
    omega
  have st : Stable G {x} := by
    intro u i v j e
    exact e.ne ((mem_singleton.mp i).trans (mem_singleton.mp j).symm)
  have l := (runion G {x} (R.erase x)).trans (Nat.add_le_add (stableLow G st) le_rfl)
  rw [singleton_union,insert_erase m] at l
  exact ⟨m,by omega,by omega,eq_of_subset_of_card_le h.inc (h.two.le.trans (by omega))⟩

/-- A five-colouring off x leaves precisely the two unfrozen labels
on the forced subgraph off x. H and the three old labels are fixed. -/
theorem pair (st : Stable G A) (high : 6 ≤ rk G (H ∪ A))
    (xh : x ∉ H) (pg : Proper G ((H ∪ A).erase x) g)
    (im : ((H ∪ A).erase x).image g ⊆ H.image g) (n : (H.image g).card = 5)
    (inc : F ⊆ H.image g) (sz : F.card = 3) :
    Pivot G (rest G H A (band H g F) g) x g (H.image g \ F) := by
  let D := band H g F
  have sub : D ⊆ (H ∪ A).erase x := by
    intro v i
    have m := (mem_filter.mp i).1
    exact mem_erase.mpr ⟨fun e => xh (e ▸ m),mem_union_left _ m⟩
  have d : D.image g = F := bandImage inc
  have pc : Proper G D g := fun _ i _ j => pg _ (sub i) _ (sub j)
  have res : (rest G H A D g).erase x ⊆ (H ∪ A).erase x := by
    intro v i
    obtain ⟨a,b⟩ := mem_erase.mp i
    exact mem_erase.mpr ⟨a,(mem_union.mp b).elim
      (fun t => mem_union_left _ (mem_sdiff.mp t).1)
      (fun t => mem_union_right _ ((forcedMem G).mp t).1)⟩
  refine ⟨pressure G pc (d ▸ sz : (D.image g).card = 3) st high,
    fun _ i _ j => pg _ (res i) _ (res j),?_,by rw [card_sdiff_of_subset inc,n,sz]⟩
  intro t i
  obtain ⟨v,m,rfl⟩ := mem_image.mp i
  refine mem_sdiff.mpr ⟨im (mem_image_of_mem _ (res m)),fun vf => ?_⟩
  rcases mem_union.mp (mem_erase.mp m).2 with j|j
  · exact (mem_sdiff.mp j).2 (mem_filter.mpr ⟨(mem_sdiff.mp j).1,vf⟩)
  have b := ((forcedMem G).mp j).2
  have seen : (nb G D v).image g = D.image g :=
    eq_of_subset_of_card_le (image_subset_image (included G)) (by rw [d,sz];exact b)
  obtain ⟨w,l,e⟩ := mem_image.mp (show g v ∈ (nb G D v).image g by rw [seen,d];exact vf)
  obtain ⟨wd,vw⟩ := (nbMem G).mp l
  exact pg _ (res m) _ (sub wd) vw e.symm

#print axioms pivotRanks
#print axioms pair
end E628.Freeze
