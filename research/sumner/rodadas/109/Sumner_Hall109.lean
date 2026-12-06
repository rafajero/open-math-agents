import Sumner_TwoLeafPools
namespace SumnerLocal.Round109
open Finset
variable {V : Type*} [DecidableEq V]

/-- A two-row Hall condition with the destination vertices exhibited. -/
theorem two_destinations (A B : Finset V) (ha : A.Nonempty) (hb : B.Nonempty)
    (many : 2 ≤ (A∪B).card) : ∃ a ∈ A, ∃ b ∈ B, a ≠ b := by
  obtain ⟨a,aa⟩ := ha
  obtain ⟨b,bb⟩ := hb
  by_contra! fail
  have bound : (A∪B).card ≤ 1 := card_le_one.mpr (by
    intro x hx y hy
    have same : ∀ z ∈ A∪B, z=b := by
      intro z hz
      rcases mem_union.mp hz with za|zb
      · exact fail z za b bb
      · exact (fail a aa z zb).symm.trans (fail a aa b bb)
    exact (same x hx).trans (same y hy).symm)
  omega

theorem lift_pair (G : V → V → Prop) [DecidableRel G] (S P Z : Finset V)
    (zp : Z ⊆ P) (sz : 2 ≤ Z.card)
    (zero : ∀ x ∉ S, ∀ z ∈ P, G x z)
    (one : ∀ x ∈ S, x ∉ Z → (Z.filter (G x)).Nonempty)
    (two : ∀ x ∈ S, x ∉ Z → ∀ y ∈ S, y ∉ Z → x ≠ y →
      2 ≤ (Z.filter (G x) ∪ Z.filter (G y)).card)
    (x y : V) (hx : x ∉ Z) (hy : y ∉ Z) (ne : x≠y) :
    ∃ a ∈ Z, ∃ b ∈ Z, a ≠ b ∧ G x a ∧ G y b := by
  classical
  have full (w : V) (h : w ∉ S) : Z.filter (G w)=Z := by
    ext z
    exact ⟨fun hz => (mem_filter.mp hz).1,fun hz => mem_filter.mpr ⟨hz,zero w h z (zp hz)⟩⟩
  have nz : Z.Nonempty := card_pos.mp (by omega)
  have pos (w : V) (h : w ∉ Z) : (Z.filter (G w)).Nonempty := by
    by_cases hw : w ∈ S
    · exact one w hw h
    · rw [full w hw];exact nz
  have many : 2 ≤ (Z.filter (G x) ∪ Z.filter (G y)).card := by
    by_cases a : x ∈ S
    · by_cases b : y ∈ S
      · exact two x a hx y b hy ne
      · rw [full y b];exact sz.trans (card_le_card (subset_union_right _ _))
    · rw [full x a];exact sz.trans (card_le_card (subset_union_left _ _))
  obtain ⟨a,ha,b,hb,ab⟩ := two_destinations _ _ (pos x hx) (pos y hy) many
  exact ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,ab,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩

def rows := [22,44,88,49,98,69,11]
def check (g : List Nat) (z : Nat) : Bool :=
  let allRows := rows ++ g
  let ids := (List.range allRows.length).filter fun i => !(z.testBit i)
  let deg := fun a : Nat => ((List.range 7).filter a.testBit).length
  z<128 && deg z == 4 && ids.all (fun i => 0 < ((allRows.get! i) &&& z)) &&
    ids.all (fun i => ids.all fun j => i==j || 2 ≤ deg (((allRows.get! i) ||| (allRows.get! j)) &&& z))
set_option linter.hashCommand false
#print axioms two_destinations
#print axioms lift_pair
end SumnerLocal.Round109
