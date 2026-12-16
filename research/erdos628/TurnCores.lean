import TurnCritical
/- Erdős 628, P63. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Turn
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]
variable {L₀ : Finset (Fin 5)}

/-- For one and the same family of at least 44 triangles, every vertex
is compulsory in every six-chromatic subset of its own restoration. -/
theorem cores (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    ∃ S : Finset (Fin 5), S.card = 3 ∧
      let X := strip W K u f S
      rk G X = 3 ∧ rk G (W \ X) = 5 ∧
      ∃ M : Finset (Finset V), 44 ≤ M.card ∧
        ∀ Q ∈ M, Target G W 3 Q ∧ Q ⊆ X ∧
        (∃ a ∈ K, common G W Q ∩ K = {a}) ∧
        ∀ x ∈ Q, let J := restore W X f {f x}
                 rk G J = 6 ∧ ∀ C ⊆ J, 6 ≤ rk G C → x ∈ C := by
  obtain ⟨P,B₀,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  obtain ⟨S,n,rx,rh,_,_,M,b,h⟩ := fortyFour G rank ns cap kw ck two ur hf
  let X := strip W K u f S
  have xs : X ⊆ W := sdiff_subset.trans sdiff_subset
  obtain ⟨xf,im⟩ := onStrip G (S:=S) hf
  refine ⟨S,n,rx,rh,M,b,?_⟩
  intro Q i
  obtain ⟨q,qx,p⟩ := h Q i
  refine ⟨q,qx,p,?_⟩
  intro x m
  have l : ({f x} : Finset (Fin 5)) ⊆ S := singleton_subset_iff.mpr
    (im (mem_image_of_mem f (qx m)))
  obtain ⟨r,_,e⟩ := essential G sys rank rh xs xf im n l q qx
  rw [card_singleton] at r
  refine ⟨r,?_⟩
  intro C cj big
  by_contra no
  have inc : C ⊆ (restore W X f {f x}).erase x := by
    intro v t
    exact mem_erase.mpr ⟨fun a => no (a ▸ t),cj t⟩
  have high := big.trans (rmono G inc)
  have drop := e x m (mem_singleton_self _)
  rw [r] at drop
  change rk G ((restore W X f {f x}).erase x) + 1 = 6 at drop
  omega

#print axioms cores
end E628.Turn
