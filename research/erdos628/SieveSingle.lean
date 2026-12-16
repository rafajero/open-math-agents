import SieveExtract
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

def Single (D I : Finset V) (g : V → ℕ) (x : V) :=
  Proper G D g ∧ (D.image g).card ≤ 5 ∧ x ∈ I ∧
    ∀ y ∈ I, Stops G D g 5 y ↔ x = y

omit [Fintype V] [DecidableEq V] in
theorem five (s : Single G D I g x) : (D.image g).card = 5 := by
  have l : 5 ≤ ((nb G D x).image g).card := (s.2.2.2 x s.2.2.1).mpr rfl
  exact le_antisymm s.2.1 (l.trans (card_le_card (image_subset_image (included G))))

omit [Fintype V] in
theorem same (s : Single G D I g x) (r : Single G D I h y)
    (e : trace D g = trace D h) : x = y :=
  (s.2.2.2 y r.2.2.1).mp ((invariant G e 5 y).mpr ((r.2.2.2 y r.2.2.1).mpr rfl))

theorem singleIff (i : x ∈ I) (dis : Disjoint D I) (st : Stable G I)
    (p : Proper G D g) (n : (D.image g).card ≤ 5) :
    Single G D I g x ↔
      trace D g ∈ projected G ((D ∪ I).erase x) D 5 ∧
      trace D g ∉ projected G (D ∪ I) D 5 := by
  have sub : D ⊆ (D ∪ I).erase x := fun _ m => mem_erase.mpr
    ⟨fun e => disjoint_left.mp dis m (e.symm ▸ i),mem_union_left _ m⟩
  have l : (D ∪ I) \ D = I := by
    ext y
    exact ⟨fun k => (mem_union.mp (mem_sdiff.mp k).1).resolve_left (mem_sdiff.mp k).2,
      fun k => mem_sdiff.mpr ⟨mem_union_right _ k,fun j => disjoint_left.mp dis j k⟩⟩
  have r : (D ∪ I).erase x \ D = I.erase x := by
    rw [← l]
    ext y
    simp only [mem_sdiff,mem_erase,mem_union]
    tauto
  have a := Trio.test G p n sub (by rw [r];exact fun _ m _ j => st _ (mem_erase.mp m).2 _ (mem_erase.mp j).2)
  have b := Trio.test G p n (show D ⊆ D ∪ I from subset_union_left) (by rw [l];exact st)
  rw [r] at a
  rw [l] at b
  rw [a,b]
  constructor
  · intro h
    exact ⟨fun y j u => (mem_erase.mp j).1 ((h.2.2.2 y (mem_erase.mp j).2).mp u).symm,
      fun no => no x i ((h.2.2.2 x i).mpr rfl)⟩
  rintro ⟨ok,bad⟩
  push Not at bad
  obtain ⟨v,j,t⟩ := bad
  have vx : v = x := Classical.byContradiction fun e => ok v (mem_erase.mpr ⟨e,j⟩) t
  refine ⟨p,n,i,fun y k => ⟨fun m => ?_,fun e => (vx.trans e) ▸ t⟩⟩
  by_contra ne
  exact ok y (mem_erase.mpr ⟨Ne.symm ne,k⟩) m

theorem singleCritical (i : x ∈ I) (ij : I ⊆ J) (st : Stable G I)
    (high : 6 ≤ rk G J) :
    (∃ g, Single G (J \ I) I g x) ↔ rk G (J.erase x) ≤ 5 := by
  classical
  constructor
  · rintro ⟨g,p,n,_,e⟩
    have a := (singleIff G i sdiff_disjoint st p n).mp ⟨p,n,i,e⟩
    rw [sdiff_union_of_subset ij] at a
    obtain ⟨_,h,b,c,_⟩ := mem_filter.mp a.1
    exact (TihanyCompression.lower G b).trans c
  intro low
  obtain ⟨g,p,n,e⟩ := uniqueStop G st ij high i low
  exact ⟨g,p,n,i,e⟩

#print axioms five
#print axioms same
#print axioms singleIff
#print axioms singleCritical
end E628.Sieve
