import TrioPrivate
/- Erdős 628, P62. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Trio
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]


def Private (W D : Finset V) (M : Finset (Finset V)) :=
  ∃ r : Finset V → V, Set.InjOn r (↑M : Set (Finset V)) ∧
    ∀ T ∈ M, r T ∈ common G W T \ D ∧
      ∀ U ∈ M, U ≠ T → ∀ y ∈ U \ T, ¬ G.Adj (r T) y

theorem uniqueWitness (sys : System G W 5 3 P B₀)
    (big : 1 < M.card)
    (all : ∀ T ∈ M, Target G W 3 T ∧ D ⊆ W \ T ∧ (B₀ T \ D).card ≤ 1)
    (same : ∀ T ∈ M, trace D (P T) = trace D g)
    (pal : ∀ T ∈ M, ∀ U ∈ M, (B₀ T ∩ D).image g = (B₀ U ∩ D).image g) :
    Private G W D M := by
  have point : ∀ T ∈ M, ∃ x, x ∈ B₀ T \ D := by
    intro T i
    obtain ⟨U,j,n⟩ := exists_mem_ne big T
    have s := (fourExact G sys (all T i).1 (all U j).1 (all T i).2.2 (all U j).2.1
      ((same T i).trans (same U j).symm) (same T i) n.symm).1
    exact card_pos.mp (by omega)
  have : Nonempty V := by
    obtain ⟨A,a⟩ := card_pos.mp (show 0 < M.card by omega)
    obtain ⟨x,_⟩ := point A a
    exact ⟨x⟩
  choose! r hr using point
  have c (T) (i : T ∈ M) := sys.inside _ (all T i).1 (mem_sdiff.mp (hr T i)).1
  have away (T) (i : T ∈ M) (U) (j : U ∈ M) (y) (m : y ∈ U \ T) : ¬ G.Adj (r T) y := by
    intro e
    exact sys.proper _ (all T i).1 _ ((commonMem G).mp (c T i)).1 _
      (sdiff_subset_sdiff (all U j).1.1 (Subset.refl T) m) e
      (forced G sys (all T i).1 (all U j).1 (all T i).2.2 (all T i).2.1
        (same T i) (pal T i U j) (hr T i) m)
  refine ⟨r,?_,fun T i => ⟨mem_sdiff.mpr ⟨c T i,(mem_sdiff.mp (hr T i)).2⟩,
    fun U j _ => away T i U j⟩⟩
  intro T i U j e
  symm
  apply eq_of_subset_of_card_le _ (by rw [(all T i).1.2.2,(all U j).1.2.2])
  intro y l
  by_contra no
  exact away T i U j y (mem_sdiff.mpr ⟨l,no⟩) (by rw [e];exact ((commonMem G).mp (c U j)).2 _ l)

/-- A fibre breaks into at most five groups. Each group of size
at least two requires a different private representative per target. -/
theorem fibreCost (sys : System G W 5 3 P B₀)
    (all : ∀ T ∈ M, Target G W 3 T ∧ D ⊆ W \ T ∧ (B₀ T \ D).card ≤ 1)
    (same : ∀ T ∈ M, trace D (P T) = trace D g)
    (small : 4 ≤ (D.image g).card)
    {m : ℕ} (pos : 1 ≤ m)
    (lim : ∀ N ⊆ M, Private G W D N → N.card ≤ m) : M.card ≤ (D.image g).card.choose 4 * m := by
  classical
  by_cases b : M.card ≤ 1
  · have q := Nat.choose_le_choose 4 small
    rw [Nat.choose_self] at q
    exact b.trans (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
  let L := powersetCard 4 (D.image g)
  let col := fun T => (B₀ T ∩ D).image g
  let N := fun p => M.filter fun T => col T = p
  have sub : M ⊆ L.biUnion N := by
    intro T i
    obtain ⟨U,j,n⟩ := exists_mem_ne (lt_of_not_ge b) T
    have k := fourExact G sys (all T i).1 (all U j).1 (all T i).2.2 (all U j).2.1
      ((same T i).trans (same U j).symm) (same T i) n.symm
    exact mem_biUnion.mpr ⟨col T,mem_powersetCard.mpr
      ⟨image_subset_image inter_subset_right,k.2⟩,mem_filter.mpr ⟨i,rfl⟩⟩
  have cost (p) (_ : p ∈ L) : (N p).card ≤ m := by
    by_cases n : (N p).card ≤ 1
    · exact n.trans pos
    apply lim _ (filter_subset _ _)
    exact uniqueWitness G sys (lt_of_not_ge n)
      (fun T i => all T (mem_filter.mp i).1) (fun T i => same T (mem_filter.mp i).1)
      (fun _ i _ j => (mem_filter.mp i).2.trans (mem_filter.mp j).2.symm)
  have r := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum cost))
  rw [sum_const,smul_eq_mul] at r
  unfold L at r
  rw [card_powersetCard] at r
  exact r

#print axioms uniqueWitness
#print axioms fibreCost
end E628.Trio
