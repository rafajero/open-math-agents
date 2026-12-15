import AXFull
namespace BurrP1.Twin.Spine.Side
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000

open Prefix Nine Reach
/-- Local prefix optimality suffices even at high ranks. -/
theorem anyLower (ori : ∀ x y,A x y → ¬ A y x) (good : Wide.Good A f)
    (full : Unified.Full A m f) (budget : c+d=m+2) (b : Frame A f r p w)
    (lex : Optimal A f r p w) (i : Fin c) (low : i.val<r.val) :
    d≤(inc A univ (p i) \ insert w (univ.image p)).card+1 := by
  by_contra! bad
  obtain ⟨q,cut,cert⟩ := full _ (b.pos i)
  have pos : 0<q := by
    by_contra! z
    let B := insert w (univ.image p)
    let I := inc A univ (p i)
    have sub : I ∩ B ⊆ B.erase (p i) := by
      intro x hx
      obtain ⟨h,g⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨by rintro rfl;have a := (mem_filter.mp h).2;exact ori _ _ a a,g⟩
    have card : B.card≤c+1 := (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans (by simp : (univ : Finset (Fin c)).card ≤ c)) _)
    have er := card_erase_add_one (show p i ∈ B from mem_insert_of_mem (mem_image_of_mem p (mem_univ i)))
    have eq := card_sdiff_add_card_inter I B
    have := card_le_card sub
    change (I \ B).card+1<d at bad
    have le : (inc A (pool f q) (p i)).card≤I.card :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    have := cert.1.1.1
    omega
  obtain ⟨L,dl,il,lt,hw,mx,_⟩ := longest good b i
  by_cases large : r.val≤L
  · have shorter : Down A f w (p i) (r.val-1) := by
      obtain ⟨Q,top,po,st,step,sep⟩ := dl
      let y (i : ℕ) := L-(r.val-1)+i
      refine ⟨Q ∘ y,?_,fun j h => po _ (by dsimp [y];omega),
        fun j k u v => st _ _ (by dsimp [y];omega) (by dsimp [y];omega),
        fun j h => step (y j) (by dsimp [y];omega),fun j h => sep _ (by dsimp [y];omega)⟩
      simpa [y,show L-(r.val-1)+(r.val-1)=L by omega] using top
    have a := highCount ori b lex shorter (by omega) (by omega) q
    dsimp only at a
    have ext : (inc A (pool f q) (p i) \ insert w (univ.image p)).card ≤
      (inc A univ (p i) \ insert w (univ.image p)).card :=
        card_le_card (sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
    have := ArmFree.ranks b cut
    have := discount b i q
    have := b.cap i
    have := cert.2 pos
    split at a <;> omega
  have a := highCount ori b lex dl (by omega) il q
  dsimp only at a
  have u := unionBound good b cut hw mx
  have h := discount b i q
  have e := external A f q (p i) (insert w (univ.image p))
  have charge := cert.2 pos
  by_cases tip : q<f w
  · rw [if_pos tip] at a u
    omega
  rw [if_neg tip] at a u
  omega
#print axioms anyLower

end BurrP1.Twin.Spine.Side
