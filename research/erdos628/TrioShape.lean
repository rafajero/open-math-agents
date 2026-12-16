import TrioWindow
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

/-- Each contact has one internal vertex, one external vertex
and one endpoint of the base edge. -/
structure Mark (W K T : Finset V) (x y a : V) : Prop where
  inner : x ∈ common G W K
  outer : y ∈ far G W K
  base : a ∈ K
  sees : G.Adj y a
  eq : T = {x,y,a}

theorem mark (ht : Hit G W K u T) : ∃ x y a, Mark G W K T x y a := by
  obtain ⟨_,x,m,y,l,a,p,_,_,ya,e⟩ := ht
  exact ⟨x,y,a,(mem_erase.mp m).2,l,p,ya,e⟩

theorem coord (m : Mark G W K T x y a) :
    (∀ z ∈ T, z ∈ common G W K → z = x) ∧
    (∀ z ∈ T, z ∈ far G W K → z = y) ∧
    (∀ z ∈ T, z ∈ K → z = a) := by
  have xk := (mem_sdiff.mp ((commonMem G).mp m.inner).1).2
  have yk := (mem_sdiff.mp (mem_sdiff.mp m.outer).1).2
  have yr := (mem_sdiff.mp m.outer).2
  have ar : a ∉ common G W K := fun k => (mem_sdiff.mp ((commonMem G).mp k).1).2 m.base
  have xf : x ∉ far G W K := fun k => (mem_sdiff.mp k).2 m.inner
  have af : a ∉ far G W K := fun k => (mem_sdiff.mp (mem_sdiff.mp k).1).2 m.base
  rw [m.eq]
  refine ⟨?_,?_,?_⟩ <;> intro z i l <;>
    simp only [mem_insert,mem_singleton] at i <;>
    rcases i with rfl|rfl|rfl <;> first | rfl | contradiction

theorem close (two : K.card = 2)
    (m : Mark G W K T x y a) (n : Mark G W K U v z b)
    (low : (T \ U).card ≤ 1) : a = b ∧ (x = v ∨ y = z) := by
  have xd (d : x ≠ v) : x ∈ T \ U := mem_sdiff.mpr
    ⟨by rw [m.eq];simp,fun q => d ((coord G n).1 x q m.inner)⟩
  have yd (d : y ≠ z) : y ∈ T \ U := mem_sdiff.mpr
    ⟨by rw [m.eq];simp,fun q => d ((coord G n).2.1 y q m.outer)⟩
  have xy : x ≠ y := fun e => (mem_sdiff.mp m.outer).2 (e ▸ m.inner)
  have ya := m.sees.ne
  have base : a = b := by
    by_contra ne
    have ad : a ∈ T \ U := mem_sdiff.mpr
      ⟨by rw [m.eq];simp,fun q => ne ((coord G n).2.2 a q m.base)⟩
    have same : y = z := Classical.byContradiction fun d => ya (card_le_one.mp low y (yd d) a ad)
    have eq := eq_of_subset_of_card_le (insert_subset m.base (singleton_subset_iff.mpr n.base))
      (by rw [card_pair ne,two])
    refine (mem_sdiff.mp m.outer).2 ((commonMem G).mpr ⟨(mem_sdiff.mp m.outer).1,?_⟩)
    rw [← eq]
    intro w j
    rcases mem_insert.mp j with rfl|l
    · exact m.sees
    rw [mem_singleton.mp l,same];exact n.sees
  exact ⟨base,or_iff_not_imp_left.mpr fun d => Classical.byContradiction
    fun e => xy (card_le_one.mp low x (xd d) y (yd e))⟩

#print axioms mark
#print axioms coord
#print axioms close
end E628.Trio
