import FreezeSpine
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628, P64. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Freeze
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]
variable {L₀ : Finset (Fin 5)}
variable {F L O : Finset ℕ} {r s₀ : ℕ}

/-- Every local obstruction lies in the same two retained colours
off the triangle. The common path may use more than one arm. -/
def Coupled (W X Q : Finset V) (f : V → Fin 5) (g : V → ℕ) :=
  let C := (W \ Q).image g
  (W \ X).image g = C ∧ C.card = 5 ∧ (powersetCard 3 C).card = 10 ∧
    ∀ F ∈ powersetCard 3 C, Shared G W Q g (C \ F) ∧
      ∀ x ∈ Q, let R := localPart G W X f x g F
               rk G R = 3 ∧ rk G (R.erase x) = 2 ∧ R.erase x ⊆ band (W \ Q) g (C \ F) ∧
               RingAt G R x ∧ ∀ v (p : G.Walk v v), Odd p.length →
                 (∀ y ∈ p.support, y ∈ R) → x ∈ p.support

/-- Only the particular deletion colouring is required. -/
theorem together (rank : rk G W = 8) (five : rk G (W \ X) = 5)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (xs : X ⊆ W) (hf : TihanySeparator.Proper G X f) (im : X.image f ⊆ S) (sz : S.card = 3)
    (q : Target G W 3 Q) (qx : Q ⊆ X)
    (pg : Proper G (W \ Q) g) (n : ((W \ Q).image g).card = 5) :
    Coupled G W X Q f g := by
  have sub : W \ X ⊆ W \ Q := sdiff_subset_sdiff (Subset.refl _) qx
  have low : rk G (W \ X) ≤ ((W \ X).image g).card :=
    TihanyCompression.lower G (c:=g) (fun _ i _ j => pg _ (sub i) _ (sub j))
  rw [five] at low
  have eq := eq_of_subset_of_card_le (image_subset_image sub) (n.le.trans low)
  refine ⟨eq,n,by rw [card_powersetCard,n];decide,?_⟩
  intro F i
  obtain ⟨inc,z⟩ := mem_powersetCard.mp i
  refine ⟨shared G rank q cap pg n sdiff_subset (by rw [card_sdiff_of_subset inc,n,z]),?_⟩
  intro x m
  obtain ⟨p,t⟩ := localPivot G rank five xs hf im sz q qx m pg eq n inc z
  obtain ⟨_,a,b,_⟩ := pivotRanks G p
  exact ⟨a,b,t,ring G p⟩

/-- A common family of 44 triangles. For each triangle the same
colouring works for all ten pairs and each of the three vertices. -/
theorem simultaneous (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    ∃ S : Finset (Fin 5), S.card = 3 ∧
      let X := strip W K u f S
      rk G X = 3 ∧ rk G (W \ X) = 5 ∧
      ∃ M : Finset (Finset V), 44 ≤ M.card ∧
        ∀ Q ∈ M, Target G W 3 Q ∧ Q ⊆ X ∧
        (∃ a ∈ K, common G W Q ∩ K = {a}) ∧
        ∃ g, Proper G (W \ Q) g ∧ Coupled G W X Q f g := by
  obtain ⟨P,B₀,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  obtain ⟨S,n,rx,rh,_,_,M,b,h⟩ := fortyFour G rank ns cap kw ck two ur hf
  have xs : strip W K u f S ⊆ W := sdiff_subset.trans sdiff_subset
  obtain ⟨xf,im⟩ := onStrip G (S:=S) hf
  refine ⟨S,n,rx,rh,M,b,?_⟩
  intro Q i
  obtain ⟨q,qx,p⟩ := h Q i
  exact ⟨q,qx,p,P Q,sys.proper Q q,together G rank rh cap xs xf im n q qx
    (sys.proper Q q) (sys.size Q q)⟩

#print axioms together
#print axioms simultaneous
end E628.Freeze
