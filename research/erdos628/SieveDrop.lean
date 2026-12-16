import SieveSingle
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

noncomputable def solos (D I : Finset V) : Finset (Set (V × V)) := by
  classical
  exact univ.filter fun t => ∃ g x, Single G D I g x ∧ trace D g = t

noncomputable def ports (D I : Finset V) (a : V) : Finset (Set (V × V)) := by
  classical
  exact univ.filter fun t => ∃ g x, Single G D I g x ∧ ¬ Stops G D g 5 a ∧ trace D g = t

omit [Fintype V] in
theorem drop (no : ∀ x ∈ I, ¬ G.Adj x a)
    (s : Single G (insert a D) I g x) :
    Single G D I g x ∧ ¬ Stops G D g 5 a := by
  have sub : D ⊆ insert a D := subset_insert _ _
  refine ⟨⟨fun _ m _ j => s.1 _ (sub m) _ (sub j),
    (card_le_card (image_subset_image sub)).trans s.2.1,s.2.2.1,?_⟩,
    slack G s.1 s.2.1 sub (mem_insert_self _ _)⟩
  intro y i
  have eq : nb G D y = nb G (insert a D) y := by
    ext z
    rw [nbMem,nbMem,mem_insert]
    exact ⟨fun b => ⟨Or.inr b.1,b.2⟩,fun b =>
      ⟨b.1.resolve_left fun e => no y i (e ▸ b.2),b.2⟩⟩
  unfold Stops
  rw [eq]
  exact s.2.2.2 y i

omit [Fintype V] in
theorem back (e : trace D g = trace D h) (v₀ : v ∈ D) (l : g a = g v)
    (r : h a = h v) : trace (insert a D) g = trace (insert a D) h := by
  have both : ∀ x ∈ D, ∀ y ∈ D, g x = g y ↔ h x = h y :=
    fun _ i _ j => ⟨transport e i j,transport e.symm i j⟩
  ext ⟨x,y⟩
  change (x ∈ insert a D ∧ y ∈ insert a D ∧ g x = g y) ↔
    (x ∈ insert a D ∧ y ∈ insert a D ∧ h x = h y)
  refine and_congr_right fun i => and_congr_right fun j => ?_
  rcases mem_insert.mp i with ex|ix <;> rcases mem_insert.mp j with ey|iy
  · simp [ex,ey]
  · rw [ex,l,r]
    exact both _ v₀ _ iy
  · rw [ey,l,r]
    exact both _ ix _ v₀
  exact both _ ix _ iy

omit [Fintype V] in
theorem atAnchor (no : ∀ x ∈ I, ¬ G.Adj x a)
    (s : Single G (insert a D) I g x) : ∃ v ∈ D, g a = g v := by
  have t := (drop G no s).1
  have l := (t.2.2.2 x t.2.2.1).mpr rfl
  have sub : nb G D x ⊆ insert a D := (included G).trans (subset_insert _ _)
  have eq := eq_of_subset_of_card_le (image_subset_image (f:=g) sub) (s.2.1.trans l)
  obtain ⟨v,i,e⟩ := mem_image.mp (eq.symm ▸ mem_image_of_mem g
    (mem_insert_self a D) : g a ∈ (nb G D x).image g)
  exact ⟨v,((nbMem G).mp i).1,e.symm⟩

#print axioms drop
#print axioms back
#print axioms atAnchor
end E628.Sieve
