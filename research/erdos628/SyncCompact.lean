import SyncCore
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

variable {f : V → Fin 5} {i j : Fin 5}

/-- Discard all but the union of the fixed witnesses. The same family
continues to separate the two domains at every intermediate size. -/
theorem compress (sys : System G W s t P B₀) (M : Finset (Finset V))
    (data : ∀ T ∈ M, Target G W t T ∧ common G W T ⊆ X ∩ H ∧
      (Direction W X H T ∨ Direction W H X T)) :
    ∃ C ⊆ X ∩ H, C.card ≤ M.card * s ∧
      ∀ D, C ⊆ D → D ⊆ X ∩ H →
        ∀ A B, D ∪ (X \ H) ⊆ A → A ⊆ X → D ∪ (H \ X) ⊆ B → B ⊆ H →
          M.card ≤ (oneWay G D A B s).card := by
  classical
  let C := M.biUnion B₀
  have sub : C ⊆ X ∩ H := by
    intro x i
    obtain ⟨T,j,b⟩ := mem_biUnion.mp i
    exact (data T j).2.1 (sys.inside _ (data T j).1 b)
  have n : C.card ≤ M.card * s := by
    apply card_biUnion_le.trans
    rw [sum_congr rfl (fun T j => sys.count T (data T j).1),sum_const,smul_eq_mul]
  refine ⟨C,sub,n,?_⟩
  intro D cd dx A B l a r b
  have bd (T) (i : T ∈ M) : B₀ T ⊆ D :=
    fun _ m => cd (mem_biUnion.mpr ⟨T,i,m⟩)
  apply card_le_card_of_injOn (fun T => trace D (P T))
  · intro T i
    obtain ⟨h,_,d⟩ := data T i
    rcases d with d|d
    · exact mem_union_left _ (mem_sdiff.mpr
        (directionTest G sys h d (dx.trans inter_subset_left) (bd T i) a r))
    exact mem_union_right _ (mem_sdiff.mpr
      (directionTest G sys h d (dx.trans inter_subset_right) (bd T i) b l))
  intro T i U j e
  have du : D ⊆ W \ U := (data U j).2.2.elim
    (fun m => dx.trans (inter_subset_left.trans m.1))
    (fun m => dx.trans (inter_subset_right.trans m.1))
  exact visible G sys (data T i).1 (data U j).1 du e (bd T i)

theorem compactNineteen (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    ∃ i j, j ≠ i ∧
      let X := zone G W K u f i j
      let H := zone G W K u f j i
      rk G (X ∩ H) = 4 ∧
      ∃ C ⊆ X ∩ H, C.card ≤ 95 ∧
        ∀ D, C ⊆ D → D ⊆ X ∩ H →
          ∀ A B, D ∪ (X \ H) ⊆ A → A ⊆ X → D ∪ (H \ X) ⊆ B → B ⊆ H →
            19 ≤ (oneWay G D A B 5).card := by
  obtain ⟨i,j,ne,M,n,m⟩ := opposing G rank ns cap kw ck two ur hf
  obtain ⟨P,B₀,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  refine ⟨i,j,ne,rankFour G rank ck two ur hf ne,?_⟩
  have h := compress G sys M (X:=zone G W K u f i j) (H:=zone G W K u f j i) m
  rw [n] at h
  exact h

#print axioms compress
#print axioms compactNineteen
end E628.Sync
