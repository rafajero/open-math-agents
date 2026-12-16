import SieveAccount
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

theorem strictTotal (ed : Edges G W Y U a M)
    (large : ∃ R ∈ M, 5 ≤ (U ∩ common G W R).card)
    (l : Stable G B) (r : Stable G (U \ B)) (sub : B ⊆ U) :
    ∃ I ⊆ U, Stable G I ∧ 2*M.card < (marks G W I M).card ∧ (I = B ∨ I = U \ B) := by
  classical
  have b : ∀ R ∈ M, (U ∩ common G W R).card ≤
      (B ∩ common G W R).card + ((U \ B) ∩ common G W R).card := by
    intro R _
    have inc : U ∩ common G W R ⊆ (B ∩ common G W R) ∪ ((U \ B) ∩ common G W R) := by
      intro x i
      simp only [mem_inter,mem_sdiff,mem_union] at i ⊢
      tauto
    exact (card_le_card inc).trans (card_union_le _ _)
  have t := lt_of_lt_of_le (sum_lt_sum (fun R h => (ed R h).2.2.2) large) (sum_le_sum b)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at t
  by_cases h : 2*M.card < (marks G W B M).card
  · exact ⟨B,sub,l,h,Or.inl rfl⟩
  refine ⟨_,sdiff_subset,r,?_,Or.inr rfl⟩
  unfold marks at h ⊢
  rw [card_sigma] at h ⊢
  omega

theorem collision (sys : System G W 5 3 P B₀)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (hf : TihanySeparator.Proper G ((W \ K).erase u) f) (n : S.card = 3)
    (sd : Side G W K u f S a M) (iS : i ∈ S)
    (small : (M.image (cut f i)).card < M.card) :
    ∃ R ∈ M.image (cut f i), 5 ≤ (region G W a M ∩ common G W R).card := by
  classical
  have ni : ¬ Set.InjOn (cut f i) (M : Set (Finset V)) := fun k =>
    small.ne (card_image_of_injOn k)
  unfold Set.InjOn at ni
  push Not at ni
  obtain ⟨Q,q,T,t,e,ne⟩ := ni
  obtain ⟨_,cnt,inj⟩ := wings G sys cap sd
  obtain ⟨p,h⟩ := onStrip G (S:=S) hf
  have sub : ∀ R ∈ M, wing G W a R ⊆ region G W a M ∩ common G W (cut f i R) := by
    intro R j x m
    obtain ⟨k,b,_⟩ := sd R j
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨R,j,m⟩,
      (edgeOf G p h n iS k b).2.2 (mem_erase.mp m).2⟩
  refine ⟨_,mem_image_of_mem _ q,?_⟩
  by_contra! low
  have x := sub Q q
  have y := sub T t
  rw [← e] at y
  have l := Nat.le_of_lt_succ low
  exact ne (inj q t ((eq_of_subset_of_card_le x (l.trans (cnt Q q))).trans
    (eq_of_subset_of_card_le y (l.trans (cnt T t))).symm))

#print axioms strictTotal
#print axioms collision
end E628.Sieve
