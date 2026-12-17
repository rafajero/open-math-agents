import OverlapSlot
namespace E628.Trans78
open Finset E628.Block E628.Partners
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B C D E I P Q R S U X Y : Finset V} {x y v w z : V}
open E628.Faces76 E628.Cross E628.Mixed E628.Plateau E628.Global
variable {h : V} {T : Finset V}
variable (d : Frame G W Q A C)
include d
theorem pairImpossible (cap : ∀ B ⊆ W, G.IsClique (B : Set V) → B.card ≤ 4)
    (hc : h ∈ common G W Q) (m : z ∈ A) (s : T ⊆ W)
    (l : G.IsClique (T : Set V)) (t : x ∈ T) (q : x ∈ Q)
    (o : z ∉ T) (b : z ∉ common G W T)
    (tight : ∀ B ∈ pins G W Q h, z ∈ B →
      (T \ Q).card = (B \ common G W T).card)
    (sub : D ⊆ W \ insert z Q) (st : Stable G D)
    (mx : ∀ v ∈ D, ¬ G.Adj x v) (mz : ∀ v ∈ D, ¬ G.Adj z v) :
    5 ≤ rk G ((W \ insert z Q) \ D) := by
  by_contra! low
  have eq : W \ insert z Q = (C ∪ A).erase z := by
    rw [d.cut];ext; simp; tauto
  rw [eq] at sub low
  have a : D ⊆ C := by
    intro v r
    exact (mem_union.mp (mem_erase.mp (sub r)).2).resolve_right fun j =>
      mx _ r ((star G d q).2.2 _ j)
  have f : Slot G C (C ∪ A) {x} z D :=
    ⟨a,st,fun y h => (mem_singleton.mp h).symm ▸ mx,by omega⟩
  obtain ⟨v,k,r⟩ := blockedByOverlap G d cap hc m f s l t q o b tight
  exact mz v k r

theorem turnObstruction (m : z ∈ A) (q : y ∈ Q) (t : x ∈ Q) (n : x ≠ y)
    (block : ∀ D ⊆ W \ insert z Q, Stable G D → (∀ v ∈ D, ¬ G.Adj x v) →
      (∀ v ∈ D, ¬ G.Adj z v) → 5 ≤ rk G ((W \ insert z Q) \ D))
    (sub : U ⊆ W \ insert z (Q.erase y)) :
    ¬ Slot G U (W \ insert z (Q.erase y)) (insert z (Q.erase y)) y D := by
  rintro ⟨a,b,c,e⟩
  have eq : (W \ insert z (Q.erase y)).erase y = W \ insert z Q := by
    ext; simp only [mem_erase,mem_sdiff,mem_insert]; grind
  rw [eq] at e
  have i : D ⊆ W \ insert z Q := by
    intro v j
    rw [← eq]
    refine mem_erase.mpr ⟨?_,sub (a j)⟩
    intro h
    subst v
    exact c z (mem_insert_self _ _) _ j ((star G d q).2.2 _ m).symm
  have := block D i b (c _ (mem_insert_of_mem (mem_erase.mpr ⟨n,t⟩))) (c _ (mem_insert_self _ _))
  omega

#print axioms pairImpossible
#print axioms turnObstruction
end E628.Trans78
