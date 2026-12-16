import ExitGraph
/- Erdős 628 P58. Counting unordered exit pairs across small palettes.
   Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.ExitCount
open Finset E628.Block E628.Partners E628.EdgeHull E628.ExitGraph

theorem covering {α : Type} [DecidableEq α] {P : Finset α} {L : Finset (Finset α)} {m : ℕ}
    (hit : ∀ T ∈ P.powersetCard m, ∃ B ∈ L, B.card = 2 ∧ B ⊆ T) :
    P.card.choose m ≤ (P.card - 2).choose (m - 2) * L.card := by
  classical
  let F := P.powersetCard m
  choose! q h h2 sub using hit
  have inc : F.image q ⊆ L := by
    intro B b
    obtain ⟨T,t,rfl⟩ := mem_image.mp b
    exact h T t
  have lim := card_le_mul_card_image (f:=q) F ((P.card-2).choose (m-2)) (by
    intro B hb
    obtain ⟨D,d,rfl⟩ := mem_image.mp hb
    have inP := (sub D d).trans (mem_powersetCard.mp d).1
    let H := F.filter fun T => q T = q D
    have ht : ∀ T ∈ H, T ⊆ P ∧ T.card = m ∧ q D ⊆ T := by
      intro T t
      obtain ⟨a,b⟩ := mem_filter.mp t
      obtain ⟨j,k⟩ := mem_powersetCard.mp a
      exact ⟨j,k,b ▸ sub T a⟩
    have small : H.card ≤ ((P \ q D).powersetCard (m-2)).card := by
      apply card_le_card_of_injOn (fun T => T \ q D)
      · intro T t
        obtain ⟨i,j,k⟩ := ht T t
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff i (Subset.refl _),by
          rw [card_sdiff_of_subset k,j,h2 D d]⟩
      · intro S s T t e
        have ee : S \ q D = T \ q D := e
        exact (sdiff_union_of_subset (ht S s).2.2).symm.trans
          ((congrArg (fun U => U ∪ q D) ee).trans (sdiff_union_of_subset (ht T t).2.2))
    rw [card_powersetCard,card_sdiff_of_subset inP,h2 D d] at small
    exact small)
  rw [← card_powersetCard]
  exact lim.trans (Nat.mul_le_mul_left _ (card_le_card inc))

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W K R Y : Finset V} {f : V → Fin 5}

noncomputable def marks (R Y : Finset V) (f : V → Fin 5) : Finset (Finset (Fin 5)) :=
  (pairs G R Y f).image fun t => {t.1,t.2}

theorem count (rank : rk G W = 8) (two : K.card = 2)
    (hf : TihanySeparator.Proper G (far G W K) f)
    {m : ℕ} (low : rk G (common G W K) ≤ m) :
    Nat.choose 5 m ≤ Nat.choose 3 (m-2) *
      (marks G (common G W K) (far G W K) f).card := by
  have l := covering (P:=univ) (m:=m) (L:=marks G (common G W K) (far G W K) f) (by
    intro T ht
    have t := (mem_powersetCard.mp ht).2
    obtain ⟨a,ha,b,hb,n,h⟩ := hit G rank two hf T (by omega)
    exact ⟨{a,b},mem_image.mpr ⟨(a,b),h,rfl⟩,card_pair n,
      insert_subset ha (singleton_subset_iff.mpr hb)⟩)
  rw [card_univ,Fintype.card_fin] at l
  exact l

theorem four (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (hf : TihanySeparator.Proper G (far G W K) f) :
    4 ≤ (marks G (common G W K) (far G W K) f).card := by
  have a := count G rank two hf (EdgeThree.three G rank ns cap kw ck two).1
  rw [show Nat.choose 5 3 = 10 by decide, show Nat.choose 3 (3-2) = 3 by decide] at a
  omega

theorem ten (rank : rk G W = 8) (two : K.card = 2)
    (hf : TihanySeparator.Proper G (far G W K) f)
    (low : rk G (common G W K) ≤ 2) :
    10 ≤ (marks G (common G W K) (far G W K) f).card := by
  have a := count G rank two hf low
  rw [show Nat.choose 5 2 = 10 by decide,show Nat.choose 3 (2-2) = 1 by decide,one_mul] at a
  exact a
#print axioms covering
#print axioms count
#print axioms four
#print axioms ten
end E628.ExitCount
