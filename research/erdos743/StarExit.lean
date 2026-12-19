import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Basic

/-!
# Finding the edge that transfers a mark to a star
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
The graph argument supplying the neighbourhood hypotheses is separate.
-/
namespace E743.StarExit

variable {V : Type} [DecidableEq V]

theorem hit {D L W : Finset V} (sub : W ⊆ D)
    (room : (D \ L).card < W.card) : ∃ w ∈ W, w ∈ L := by
  by_contra h
  have s : W ⊆ D \ L := fun w hw =>
    Finset.mem_sdiff.mpr ⟨sub hw,fun e => h ⟨w,hw,e⟩⟩
  exact (Nat.not_le_of_lt room) (Finset.card_le_card s)

/-- S is the pruned image, Y the admissible parents, D the allowed neighbours of z,
L the current leaves of its star, U the ambient cycle. -/
def Exit (S Y L U : Finset V) (z : V) :=
  ∃ u ∈ Y, ∃ v ∈ U, v ∉ S ∧ ((v = z ∧ u ∈ L) ∨ (u = z ∧ v ∈ L))

theorem outside (S Y L U D : Finset V) (z : V) (zu : z ∈ U) (zs : z ∉ S)
    (sub : Y ⊆ D) (room : (D \ L).card < Y.card) : Exit S Y L U z := by
  obtain ⟨u,hu,ul⟩ := hit sub room
  exact ⟨u,hu,z,zu,zs,Or.inl ⟨rfl,ul⟩⟩

theorem starExit (S Y L U D : Finset V) (z : V) (zu : z ∈ U)
    (blockedOut : z ∉ S → Y ⊆ D) (blockedIn : z ∈ Y → U \ S ⊆ D)
    (admissible : z ∈ S → z ∈ Y)
    (small : (D \ L).card < Y.card) (spare : (D \ L).card < (U \ S).card) :
    Exit S Y L U z := by
  by_cases hz : z ∈ S
  · obtain ⟨v,hv,vl⟩ := hit (blockedIn (admissible hz)) spare
    obtain ⟨vu,vs⟩ := Finset.mem_sdiff.mp hv
    exact ⟨z,admissible hz,v,vu,vs,Or.inr ⟨rfl,vl⟩⟩
  · exact outside S Y L U D z zu hz (blockedOut hz) small

theorem forcedParent (S Y L U D : Finset V) (z : V) (zu : z ∈ U)
    (blockedOut : z ∉ S → Y ⊆ D) (blockedIn : z ∈ Y → U \ S ⊆ D)
    (admissible : z ∈ S → z ∈ Y)
    (two : 2 ≤ Y.card) (gap : 2 ≤ (U \ S).card)
    (slack : (D \ L).card ≤ 1) : Exit S Y L U z :=
  starExit S Y L U D z zu blockedOut blockedIn admissible (by omega) (by omega)

end E743.StarExit
