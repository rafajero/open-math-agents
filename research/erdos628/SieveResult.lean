import SieveLayout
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

/-- Selected before counting partitions. I comes from just one of the
two unused labels and has many incidences with distinct projected edges. -/
def Test (W K : Finset V) (u : V) (f : V → Fin 5) (S : Finset (Fin 5))
    (a : V) (M : Finset (Finset V)) (i : Fin 5) (I : Finset V) :=
  S.card = 3 ∧ a ∈ K ∧ 22 ≤ M.card ∧ Side G W K u f S a M ∧ i ∈ S ∧
  8 ≤ (M.image (cut f i)).card ∧ I ⊆ region G W a M ∧ Stable G I ∧
  17 ≤ (marks G W I (M.image (cut f i))).card

theorem select (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    ∃ S a M i I, Test G W K u f S a M i I ∧
      ∃ j, j ∉ S ∧ (I = (region G W a M).filter (fun x => f x = j) ∨
        I = region G W a M \ (region G W a M).filter (fun x => f x = j)) := by
  obtain ⟨P,B₀,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  obtain ⟨S,n,a,z,M,b,sd⟩ := sideChoice G rank ns cap kw ck two ur hf
  obtain ⟨i,m,sz⟩ := eight f n b
  have ed := edges G sys cap hf n sd m
  have loc := fun x (p : x ∈ region G W a M) => location G cap sd ur hf n p
  obtain ⟨j,jS,l,r⟩ := twoSides G hf n fun x p => ⟨(loc x p).1,(loc x p).2.1⟩
  by_cases t : (M.image (cut f i)).card < M.card
  · obtain ⟨I,u₁,u₂,d,e⟩ := strictTotal G ed (collision G sys cap hf n sd m t) l r
      (filter_subset _ _)
    exact ⟨S,a,M,i,I,⟨n,z,b,sd,m,sz,u₁,u₂,by omega⟩,j,jS,e⟩
  obtain ⟨I,u₁,u₂,d,e⟩ := heavy G ed l r (filter_subset _ _)
  exact ⟨S,a,M,i,I,⟨n,z,b,sd,m,sz,u₁,u₂,by omega⟩,j,jS,e⟩

theorem twentySix (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (test : Test G W K u f S a M i I) :
    let D := core W (cut f i (strip W K u f S)) I a
    rk G D = 5 ∧ 17 ≤ (ports G D I a).card ∧ 9 ≤ (reserved G D a).card ∧
      (ports G D I a).card + 9 ≤ (partitions G D 5).card ∧ 26 ≤ (partitions G D 5).card ∧
      (solos G (insert a D) I).card ≤ 3 * ((partitions G D 5).card - 9) := by
  obtain ⟨P,B₀,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  obtain ⟨n,z,_,sd,m,sz,sub,st,d⟩ := test
  obtain ⟨l,h,v,c,w⟩ := layout G rank sys cap kw ck two ur hf n z sd m sub st
  intro D
  change rk G D = 5 at l
  change _ ≤ (ports G D I a).card at h
  change _ ≤ (reserved G D a).card at v
  change (ports G D I a).card + _ + 1 ≤ (partitions G D 5).card at c
  change (solos G (insert a D) I).card ≤ (ports G D I a).card * 3 at w
  exact ⟨l,d.trans h,by omega,by omega,by omega,by omega⟩

#print axioms select
#print axioms twentySix
end E628.Sieve
