import SyncFull
/- Erdős 628 P61. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Sync
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

open E628.SameRow
open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
variable [Fintype V] {U Q H X L : Finset V} {s t : ℕ}
variable {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}

/-- The two orientations remove a full independent class and
only the exterior part of the other class, apart from the base. -/
def Both (W K A B C D : Finset V) := W \ ((A ∪ (D ∪ K)) ∪ (B ∪ (C ∪ K)))

theorem smallRegion (two : K.card = 2) (dy : D ⊆ far G W K)
    (sa : Stable G A) (sd : Stable G D) : rk G (A ∪ (D ∪ K)) ≤ 3 := by
  have b : rk G (D ∪ K) ≤ 2 := by
    obtain ⟨r,s,_,e⟩ := card_eq_two.mp two
    subst K
    apply Quiet.pairLow G sd
    intro z i zr zs
    apply (mem_sdiff.mp (dy i)).2
    apply (commonMem G).mpr
    refine ⟨(mem_sdiff.mp (dy i)).1,?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl|m
    · exact zr
    rwa [mem_singleton.mp m]
  exact (runion G _ _).trans (Nat.add_le_add (stableLow G sa) b)

theorem hidden (two : K.card = 2) (dy : D ⊆ far G W K) (ca : C ⊆ A)
    (db : D ⊆ B) (sa : Stable G A) (sb : Stable G B)
    (h : Target G W 3 T) (tq : T ⊆ A ∪ (D ∪ K))
    (zT : z ∈ common G W T) (out : z ∉ Both W K A B C D) :
    z ∈ B ∧ T ⊆ A ∪ K := by
  have sd : Stable G D := fun _ i _ j => sb _ (db i) _ (db j)
  have no : z ∈ W \ (A ∪ (D ∪ K)) := by
    apply beyond G (t:=3) _ tq h.2.1 h.2.2 zT
    intro X xq c
    rw [← clRank G c]
    exact (rmono G xq).trans (smallRegion G two dy sa sd)
  have zw := (mem_sdiff.mp no).1
  have n := (mem_sdiff.mp no).2
  have zb : z ∈ B := by
    by_contra nb'
    apply out
    refine mem_sdiff.mpr ⟨zw,fun m => ?_⟩
    rcases mem_union.mp m with q|l
    · exact n q
    rcases mem_union.mp ((mem_union.mp l).resolve_left nb') with c|k
    · exact n (mem_union_left _ (ca c))
    exact n (mem_union_right _ (mem_union_right _ k))
  refine ⟨zb,?_⟩
  intro x i
  rcases mem_union.mp (tq i) with a|d
  · exact mem_union_left _ a
  rcases mem_union.mp d with j|k
  · exact False.elim (sb z zb x (db j) (((commonMem G).mp zT).2 _ i))
  exact mem_union_right _ k

theorem spoke (two : K.card = 2) (aj : A ⊆ W \ K) (sa : Stable G A)
    (h : Target G W 3 T) (sub : T ⊆ A ∪ K) :
    ∃ x ∈ A ∩ common G W K, T = insert x K := by
  have n : ¬ T ⊆ K := fun q => by
    have m := card_le_card q
    rw [h.2.2,two] at m
    omega
  obtain ⟨x,i,j⟩ := not_subset.mp n
  have a := (mem_union.mp (sub i)).resolve_right j
  have inc : T ⊆ insert x K := by
    intro y yt
    by_cases e : y = x
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert_of_mem ((mem_union.mp (sub yt)).resolve_left
      (fun l => sa y l x a (h.2.1 yt i e)))
  have eq := eq_of_subset_of_card_le inc (by rw [card_insert_of_notMem j,two,h.2.2])
  refine ⟨x,mem_inter.mpr ⟨a,(commonMem G).mpr ⟨aj a,?_⟩⟩,eq⟩
  intro z zk
  exact h.2.1 i (by rw [eq];exact mem_insert_of_mem zk) (fun e => j (e.symm ▸ zk))

#print axioms smallRegion
#print axioms hidden
#print axioms spoke
end E628.Sync
