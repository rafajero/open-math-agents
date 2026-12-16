import SieveEnd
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

noncomputable def region (W : Finset V) (a : V) (M : Finset (Finset V)) :=
  M.biUnion (wing G W a)

theorem location (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (sde : Side G W K u f S a M) (ur : u ∈ common G W K)
    (hf : TihanySeparator.Proper G ((W \ K).erase u) f) (n : S.card = 3)
    (i : x ∈ region G W a M) :
    x ∈ (W \ K).erase u ∧ f x ∉ S ∧ ¬ G.Adj x a ∧ x ≠ a ∧
      ∃ Q ∈ M, x ∈ common G W Q := by
  obtain ⟨Q,j,m⟩ := mem_biUnion.mp i
  obtain ⟨ne,p⟩ := mem_erase.mp m
  obtain ⟨q,qx,e⟩ := sde Q j
  have ia : a ∈ common G W Q ∩ K := by rw [e];simp
  obtain ⟨c,k⟩ := mem_inter.mp ia
  have non := Ink.stable G q.1 q.2.1 q.2.2 cap _ p _ c
  have xu : x ≠ u := by
    rintro rfl
    exact non (((commonMem G).mp ur).2 a k)
  have i₁ : x ∈ W \ K := mem_sdiff.mpr ⟨(mem_sdiff.mp ((commonMem G).mp p).1).1,fun v =>
    ne (mem_singleton.mp (e ▸ (mem_inter.mpr ⟨p,v⟩ : x ∈ common G W Q ∩ K)))⟩
  refine ⟨mem_erase.mpr ⟨xu,i₁⟩,?_,non,ne,Q,j,p⟩
  intro l
  have out := (mem_sdiff.mp (Turn.outside G q qx (stripRank G hf n) p)).2
  exact out (mem_sdiff.mpr ⟨i₁,fun j => ((mem_filter.mp j).2.resolve_left xu) l⟩)

omit [Fintype V] in
theorem twoSides (hf : TihanySeparator.Proper G ((W \ K).erase u) f) (n : S.card = 3)
    (ok : ∀ x ∈ U, x ∈ (W \ K).erase u ∧ f x ∉ S) :
    ∃ i : Fin 5, i ∉ S ∧ Stable G (U.filter fun x => f x = i) ∧
      Stable G (U \ (U.filter fun x => f x = i)) := by
  have w : ((univ : Finset (Fin 5)) \ S).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,n]
  obtain ⟨i,j,_,ij⟩ := card_eq_two.mp w
  have side : ∀ x ∈ U, f x = i ∨ f x = j := by
    intro x m
    have h := mem_sdiff.mpr ⟨mem_univ (f x),(ok x m).2⟩
    rw [ij] at h
    simpa using h
  have l : i ∈ (univ : Finset (Fin 5)) \ S := by rw [ij];simp
  refine ⟨i,(mem_sdiff.mp l).2,?_,?_⟩
  · intro x m y p e
    obtain ⟨a,b⟩ := mem_filter.mp m
    obtain ⟨c,d⟩ := mem_filter.mp p
    exact hf _ (ok x a).1 _ (ok y c).1 e (b.trans d.symm)
  intro x m y p e
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  obtain ⟨c,d⟩ := mem_sdiff.mp p
  have l₁ := (side x a).resolve_left (fun k => b (mem_filter.mpr ⟨a,k⟩))
  have l₂ := (side y c).resolve_left (fun k => d (mem_filter.mpr ⟨c,k⟩))
  exact hf _ (ok x a).1 _ (ok y c).1 e (l₁.trans l₂.symm)

#print axioms location
#print axioms twoSides
end E628.Sieve
