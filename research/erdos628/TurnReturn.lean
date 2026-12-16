import TurnWindows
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

open OMA.R_Erdos628_erdos_628_R2 (color_minimum)

theorem aboveThree (sys : System G W 5 3 P B₀) (t : Target G W 3 T)
    (l : (B₀ T \ D).card ≤ 1) (small : (D.image g).card ≤ 3) :
    trace D (P T) ≠ trace D g := by
  intro e
  have k := (fourVisible G sys t l e).trans
    ((card_le_card (image_subset_image inter_subset_right)).trans small)
  omega

/-- Multiplicity m in a collision group forces m+2 distinct partitions
of the very same domain, without restoring the edge K. -/
theorem recovered (sys : System G W 5 3 P B₀) (two : K.card = 2)
    (lo : rk G ((W \ K) \ D) ≤ 3) (rkD : rk G D = 3)
    (big : 3 ≤ M.card) (fix : FixedEdge K M)
    (all : ∀ T ∈ M, Hit G W K u T ∧ D ⊆ W \ T ∧ (B₀ T \ D).card ≤ 1)
    (same : ∀ T ∈ M, trace D (P T) = trace D g)
    (pal : ∀ T ∈ M, ∀ U ∈ M, (B₀ T ∩ D).image g = (B₀ U ∩ D).image g) :
    M.card + 2 ≤ (partitions G D 5).card := by
  classical
  obtain ⟨A,i⟩ := card_pos.mp (show 0 < M.card by omega)
  obtain ⟨a,_,r,_,p,h⟩ := liftFamily G sys two lo big fix all same pal
  let F := fun T => trace D (P (rotate K T (r T)))
  let L := M.image F
  have size : L.card = M.card := card_image_of_injOn h
  have inc : L ⊆ partitions G D 5 := by
    intro w j
    obtain ⟨T,m,rfl⟩ := mem_image.mp j
    obtain ⟨_,_,_,q,d,_⟩ := p T m
    exact belongs G sys q d
  have old : trace D g ∈ partitions G D 5 := by
    rw [← same A i]
    exact belongs G sys (all A i).1.1 (all A i).2.1
  have absent : trace D g ∉ L := by
    intro j
    obtain ⟨T,m,e⟩ := mem_image.mp j
    exact (p T m).2.2.2.2.2.2 e
  obtain ⟨w,pw,n⟩ := (color_minimum G D).1
  change (D.image w).card = rk G D at n
  rw [rkD] at n
  have low : trace D w ∉ insert (trace D g) L := by
    intro j
    rcases mem_insert.mp j with e|m
    · exact aboveThree G sys (all A i).1.1 (all A i).2.2 n.le ((same A i).trans e.symm)
    obtain ⟨T,k,b⟩ := mem_image.mp m
    obtain ⟨_,_,_,q,_,l,_⟩ := p T k
    exact aboveThree G sys q l n.le b
  have bound := card_le_card (insert_subset (canonical G D 5 w pw (by omega))
    (insert_subset old inc))
  rw [card_insert_of_notMem low,card_insert_of_notMem absent,size] at bound
  exact bound

#print axioms aboveThree
#print axioms recovered
end E628.Turn
