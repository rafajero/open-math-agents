import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Nodup
/-! A local obstruction in a tournament of order sixteen.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
The core is x → y ← z → c → b with z marked. A full extension needs
a marked predecessor of x and a successor of b, jointly injective.
Marks are entries below seven. The tournament is a nine-vertex source
joined to a Paley sink. At (7,0,3,5,2), the right leaf alone fits.
Even after arbitrary rematching, changing two positions cannot fit both.
If x stays 7, no marked predecessor exists. Otherwise at least three
of y,z,c,b are unchanged. Changing three positions suffices by two.
This limits an auxiliary local rule. It does not refute Burr. -/
namespace Critical13
abbrev V := Fin 16
abbrev mask (i : Nat) := [60,353,202,210,198,284,417,291,29][i-7]?.getD 0
abbrev edge (i j : V) := if i.val < 7 then j.val < 7 ∧
  ((j.val+7-i.val)%7=1 ∨ (j.val+7-i.val)%7=2 ∨ (j.val+7-i.val)%7=4)
  else j.val < 7 ∨ (mask j.val >>> (i.val-7)) % 2 = 1
abbrev core (x y z c b : V) :=
  [x,y,z,c,b].Nodup ∧ z.val < 7 ∧ edge x y ∧ edge z y ∧ edge z c ∧ edge c b
abbrev both (x y z c b : V) := ∃ i j : V,
  [x,y,z,c,b,i,j].Nodup ∧ i.val < 7 ∧ edge i x ∧ edge b j
set_option maxHeartbeats 2000000 in
theorem tournament : ∀ i j : V, (edge i j → ¬edge j i) ∧ (i ≠ j → edge i j ∨ edge j i) := by decide
theorem start : core 0 1 4 6 3 ∧ edge 5 0 ∧ edge 3 5 ∧ ¬both 0 1 4 6 3 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide
theorem moves :
    (∀ i, core i 1 4 6 3 ↔ i=0 ∨ 7 ≤ i.val) ∧
    (∀ i, core 0 i 4 6 3 → i=1) ∧
    (∀ i, core 0 1 i 6 3 → i=4) ∧
    (∀ i, core 0 1 4 i 3 → i=6) ∧
    (∀ i, core 0 1 4 6 i → i=3) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide
theorem first (x : V) (h : core x 1 4 6 3) : ¬both x 1 4 6 3 := by
  rcases (moves.1 x).mp h with rfl|hx
  · exact start.2.2.2
  rintro ⟨i,j,_,hi,he,_⟩
  unfold edge at he
  rw [if_pos hi] at he
  exact Nat.not_lt.mpr hx he.1
theorem route : core 7 1 4 6 3 ∧ core 7 5 4 6 3 ∧ core 7 5 4 6 0 ∧
    core 3 5 4 6 0 ∧ both 3 5 4 6 0 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide
theorem two : core 0 1 4 5 2 ∧ [(0 : V),1,4,5,2,3,6].Nodup ∧ edge 3 0 ∧ edge 2 6 ∧
    edge 7 3 ∧ edge 8 4 ∧ both 0 1 4 5 2 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide
/-! Pair moves with unrestricted rematching. Rafael Jerônimo de Lima e Silva and Codex. -/
theorem entry14 : core 6 0 3 5 2 ∧ ¬both 6 0 3 5 2 ∧ edge 2 4 ∧ edge 4 6 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide
theorem base14 : core 7 0 3 5 2 ∧ [(7 : V),0,3,5,2,4].Nodup ∧ edge 2 4 := by decide
set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 3000000 in
theorem rows14 :
    (∀ x t, core x t 3 5 2 → x.val < 7 → ¬both x t 3 5 2) ∧
    (∀ x t, core x 0 t 5 2 → x.val < 7 → ¬both x 0 t 5 2) ∧
    (∀ x t, core x 0 3 t 2 → x.val < 7 → ¬both x 0 3 t 2) ∧
    (∀ x t, core x 0 3 5 t → x.val < 7 → ¬both x 0 3 5 t) := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide
theorem noPair14 (x y z c b : V) (h : core x y z c b)
    (close : x=7 ∨ (z=3 ∧ c=5 ∧ b=2) ∨ (y=0 ∧ c=5 ∧ b=2) ∨
      (y=0 ∧ z=3 ∧ b=2) ∨ (y=0 ∧ z=3 ∧ c=5)) : ¬both x y z c b := by
  intro m
  have hx : x.val < 7 := by
    obtain ⟨i,j,_,hi,e,_⟩ := m
    unfold edge at e
    rw [if_pos hi] at e
    exact e.1
  obtain ⟨f,g,r,s⟩ := rows14
  rcases close with rfl|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact (by decide : ¬(7 : V).val < 7) hx
  · exact f _ _ h hx m
  · exact g _ _ h hx m
  · exact r _ _ h hx m
  · exact s _ _ h hx m
end Critical13
