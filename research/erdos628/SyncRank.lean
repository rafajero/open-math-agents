import SyncSpare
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

theorem rankFour (rank : rk G W = 8) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (ne : j ≠ i) :
    rk G (zone G W K u f i j ∩ zone G W K u f j i) = 4 := by
  let Z := zone G W K u f i j ∩ zone G W K u f j i
  let L := (W \ K).erase u
  let A := band L f i
  let B := band L f j
  have sub (c : Fin 5) : band (far G W K) f c ⊆ band L f c :=
    fun _ m => mem_filter.mpr ⟨farSub G ur (mem_filter.mp m).1,(mem_filter.mp m).2⟩
  have cov : W ⊆ Z ∪ ((A ∪ B) ∪ K) := by
    intro x h
    by_cases k : x ∈ (A ∪ B) ∪ K
    · exact mem_union_right _ k
    apply mem_union_left
    apply mem_inter.mpr
    constructor
    · refine mem_sdiff.mpr ⟨h,fun m => k ?_⟩
      rcases mem_union.mp m with a|b
      · exact mem_union_left _ (mem_union_left _ a)
      exact (mem_union.mp b).elim (fun d => mem_union_left _ (mem_union_right _ (sub j d)))
        (fun q => mem_union_right _ q)
    refine mem_sdiff.mpr ⟨h,fun m => k ?_⟩
    rcases mem_union.mp m with b|a
    · exact mem_union_left _ (mem_union_right _ b)
    exact (mem_union.mp a).elim (fun d => mem_union_left _ (mem_union_left _ (sub i d)))
      (fun q => mem_union_right _ q)
  have low := (rmono G cov).trans (runion G _ _)
  have ab := (runion G A B).trans (Nat.add_le_add
    (stableLow G (bandStable G hf (Subset.refl _))) (stableLow G (bandStable G hf (Subset.refl _))))
  have kk : rk G K ≤ 2 := by rw [clRank G ck,two]
  have rest := (runion G (A ∪ B) K).trans (Nat.add_le_add ab kk)
  have sl : Z.erase u ⊆ L := by
    intro x h
    obtain ⟨xu,m⟩ := mem_erase.mp h
    obtain ⟨w,n⟩ := mem_sdiff.mp (mem_inter.mp m).1
    exact mem_erase.mpr ⟨xu,mem_sdiff.mpr ⟨w,fun k => n (mem_union_right _ (mem_union_right _ k))⟩⟩
  have img : (Z.erase u).image f ⊆ (univ.erase i).erase j := by
    intro c h
    obtain ⟨x,xz,rfl⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_inter.mp (mem_erase.mp xz).2
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp b).2 (mem_union_left _ (mem_filter.mpr ⟨sl xz,e⟩)),
      mem_erase.mpr ⟨fun e => (mem_sdiff.mp a).2 (mem_union_left _ (mem_filter.mpr ⟨sl xz,e⟩)),mem_univ _⟩⟩
  have hi : rk G (Z.erase u) ≤ 3 := by
    have q : rk G (Z.erase u) ≤ ((Z.erase u).image f).card :=
      TihanyCompression.lower G (fun _ a _ b => hf _ (sl a) _ (sl b))
    apply (q.trans (card_le_card img)).trans
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,mem_univ _⟩),card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]
  have stay : Z ⊆ Z.erase u ∪ {u} := by
    intro x h
    by_cases e : x = u
    · exact mem_union_right _ (mem_singleton.mpr e)
    exact mem_union_left _ (mem_erase.mpr ⟨e,h⟩)
  have one : rk G {u} ≤ 1 := stableLow G (by
    intro x a y b e
    exact e.ne ((mem_singleton.mp a).trans (mem_singleton.mp b).symm))
  have d := (rmono G stay).trans ((runion G _ _).trans (Nat.add_le_add hi one))
  change rk G Z = 4
  omega

#print axioms rankFour
end E628.Sync
