import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Logic.Relation

/- Rafael Jerônimo de Lima e Silva with Codex. Auxiliary lemma for Erdős 628.
Two partial colourings with different omitted vertices. If no colouring exists,
the directed conflicts connect the omissions. For nonadjacent omissions with
matching terminal colours the first and last internal contacts are distinct.
This does not assert the existence of any particular pair of partial colourings. -/
namespace E628.Detour
open Finset Relation
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {Q : Finset V}
  {z t r s : V} {P : Finset ℕ} {f g : V → ℕ}
def Paint (G : SimpleGraph V) (A : Finset V) (f : V → ℕ) (P : Finset ℕ) : Prop :=
  (∀ x ∈ A, f x ∈ P) ∧ (∀ x ∈ A, ∀ y ∈ A, G.Adj x y → f x ≠ f y)

def Shift (G : SimpleGraph V) (Q : Finset V) (z t : V) (f g : V → ℕ) (r s : V) :=
  r ∈ Q.erase t ∧ s ∈ Q.erase z ∧ G.Adj r s ∧ g r = f s

abbrev Flow (G : SimpleGraph V) (Q : Finset V) (z t : V) (f g : V → ℕ) :=
  ReflTransGen (Shift G Q z t f g)

theorem arrival (zi : z ∈ Q) (h : Flow G Q z t f g z s) : s ∈ Q := by
  rcases h.cases_tail with rfl|⟨_,_,a⟩
  · exact zi
  exact mem_of_mem_erase a.2.1

theorem changes (old : Paint G (Q.erase z) f P) (new : Paint G (Q.erase t) g P)
    (h : Shift G Q z t f g r s) :
    (r ≠ z → g r ≠ f r) ∧ (s ≠ t → g s ≠ f s) := by
  obtain ⟨i,j,e,k⟩ := h
  exact ⟨fun a b => old.2 _ (mem_erase.mpr ⟨a,mem_of_mem_erase i⟩) _ j e (b.symm.trans k),
    fun a b => new.2 _ i _ (mem_erase.mpr ⟨a,mem_of_mem_erase j⟩) e (k.trans b.symm)⟩

theorem forcedFlow (hi : ¬ ∃ h, Paint G Q h P) (zi : z ∈ Q)
    (old : Paint G (Q.erase z) f P) (new : Paint G (Q.erase t) g P) :
    Flow G Q z t f g z t := by
  classical
  by_contra n
  let A := Flow G Q z t f g z
  have left (u) (i : u ∈ Q) (a : A u) : u ∈ Q.erase t :=
    mem_erase.mpr ⟨by rintro rfl; exact n a,i⟩
  have right (u) (i : u ∈ Q) (a : ¬ A u) : u ∈ Q.erase z :=
    mem_erase.mpr ⟨by rintro rfl; exact a .refl,i⟩
  have cross (u) (i : u ∈ Q) (a : A u) (v) (j : v ∈ Q) (b : ¬ A v)
      (e : G.Adj u v) : g u ≠ f v :=
    fun k => b (a.tail ⟨left u i a,right v j b,e,k⟩)
  apply hi
  refine ⟨fun u => if A u then g u else f u,?_,?_⟩
  · intro u i
    dsimp only
    split
    · exact new.1 _ (left u i ‹_›)
    · exact old.1 _ (right u i ‹_›)
  intro u i v j e
  dsimp only
  split <;> split
  · exact new.2 _ (left u i ‹_›) _ (left v j ‹_›) e
  · exact cross u i ‹_› v j ‹_› e
  · exact (cross v j ‹_› u i ‹_› e.symm).symm
  · exact old.2 _ (right u i ‹_›) _ (right v j ‹_›) e

theorem distinctContacts (hi : ¬ ∃ h, Paint G Q h P) (zi : z ∈ Q)
    (ne : z ≠ t) (nonedge : ¬ G.Adj z t)
    (old : Paint G (Q.erase z) f P) (new : Paint G (Q.erase t) g P)
    (pin : g z = f t) :
    ∃ r ∈ Q.erase z, ∃ s ∈ Q.erase t, r ≠ t ∧ s ≠ z ∧ r ≠ s ∧
      G.Adj z r ∧ G.Adj s t ∧ f r = f t ∧ g s = g z ∧ Flow G Q z t f g r s := by
  obtain ⟨r,h,k⟩ := (forcedFlow hi zi old new).cases_head.resolve_left ne
  have rt : r ≠ t := fun e => nonedge (e ▸ h.2.2.1)
  obtain ⟨s,l,m⟩ := k.cases_tail.resolve_left rt.symm
  have sz : s ≠ z := fun e => nonedge (e ▸ m.2.2.1)
  have fr := h.2.2.2.symm.trans pin
  have n : r ≠ s := by
    rintro rfl
    exact (changes old new h).2 rt (m.2.2.2.trans fr.symm)
  exact ⟨r,h.2.1,s,m.1,rt,sz,n,h.2.2.1,m.2.2.1,fr,m.2.2.2.trans pin.symm,l⟩
end E628.Detour
