import SieveStrict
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

theorem layout (rank : rk G W = 8) (sys : System G W 5 3 P B₀)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (n : S.card = 3) (ak : a ∈ K) (sd : Side G W K u f S a M) (iS : i ∈ S)
    (sub : I ⊆ region G W a M) (st : Stable G I) :
    Account G W (cut f i (strip W K u f S)) I a (M.image (cut f i)) := by
  classical
  let Y := cut f i (strip W K u f S)
  have pair : ∃ b, a ≠ b ∧ K = {a,b} := by
    obtain ⟨x,y,ne,e⟩ := card_eq_two.mp two
    rw [e] at ak ⊢
    rcases mem_insert.mp ak with h|h
    · exact ⟨y,h.symm ▸ ne,by rw [h]⟩
    have p := mem_singleton.mp h
    exact ⟨x,p.symm ▸ ne.symm,by rw [p,pair_comm]⟩
  obtain ⟨b,ne,eq⟩ := pair
  have bk : b ∈ K := by rw [eq];simp
  obtain ⟨uw,all⟩ := (commonMem G).mp ur
  have loc := fun x (m : x ∈ I) => location G cap sd ur hf n (sub m)
  have y : ∀ x ∈ Y, x ∈ (W \ K).erase u ∧ f x ∈ S := by
    intro x m
    obtain ⟨w,q⟩ := mem_sdiff.mp (mem_filter.mp m).1
    exact ⟨mem_erase.mpr ⟨fun l => q (mem_filter.mpr ⟨w,Or.inl l⟩),w⟩,
      Classical.byContradiction fun e => q (mem_filter.mpr ⟨w,Or.inr e⟩)⟩
  have iw : I ⊆ W := fun x m => (mem_sdiff.mp (mem_erase.mp (loc x m).1).2).1
  have outside : ∀ x ∈ I, x ∉ Y := fun x m z => (loc x m).2.1 (y x z).2
  have no : ∀ x ∈ I, x ≠ a := fun x m => (loc x m).2.2.2.1
  have ind : Stable G (insert a I) := by
    intro x j z k h
    rcases mem_insert.mp j with rfl|m <;> rcases mem_insert.mp k with rfl|v
    · exact h.ne rfl
    · exact (loc _ v).2.2.1 h.symm
    · exact (loc _ m).2.2.1 h
    · exact st _ m _ v h
  have en : ∀ x ∈ Y ∪ I, x ∈ (W \ K).erase u :=
    fun x j => (mem_union.mp j).elim (fun l => (y x l).1) (fun l => (loc x l).1)
  have good : ∀ x ∈ W, x ≠ a → x ∉ (W \ K).erase u → x ∈ core W Y I a := by
    intro x w t absent
    refine mem_sdiff.mpr ⟨w,fun m => absent (en x ?_)⟩
    exact (mem_union.mp m).elim (fun j => mem_union_left _ j) fun l =>
      mem_union_right _ ((mem_insert.mp l).resolve_left t)
  have bd := good b (kw bk) ne.symm fun z => (mem_sdiff.mp (mem_erase.mp z).2).2 bk
  have ud := good u (mem_sdiff.mp uw).1 (all a ak).ne (notMem_erase _ _)
  obtain ⟨v,w⟩ := onStrip G (S:=S) hf
  refine account G rank sys cap (edges G sys cap hf n sd iS) (kw ak) iw
    (fun j => no _ j rfl) ind (disjoint_left.mpr (fun _ j k => outside _ k j))
    (sliced G v w n iS) bd ud (ck ak bk ne) (all a ak).symm (all b bk).symm
    (original G hf n iS eq ?_)
  intro x j
  exact mem_sdiff.mpr ⟨iw j,fun e => (mem_union.mp e).elim (outside x j)
    (fun h => no _ j (by simpa using h))⟩

#print axioms layout
end E628.Sieve
